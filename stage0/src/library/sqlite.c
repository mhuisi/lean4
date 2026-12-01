/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Marc Huisinga

SQLite binding for `Lean.Data.SQLite`.

This file includes the SQLite amalgamation, and the macros that follow configure it. The
amalgamation comes before the other includes, because it sets the feature macros for the system
headers.
*/
/* No SQLite symbol is visible outside of this translation unit, so other copies of SQLite in the
   same process, for example one that user code links, cannot clash with this one. */
#define SQLITE_API static
/* Serialized mode: each connection has a mutex. Lean code can share a connection between tasks,
   and the finalizer of a statement runs on the thread that drops its last reference. */
#define SQLITE_THREADSAFE 1
/* No SQL text and no API call can load a shared library into the process. The binding offers no
   extensions. */
#define SQLITE_OMIT_LOAD_EXTENSION 1
/* With memory statistics, each allocation of SQLite takes one global mutex, so threads with
   different connections wait for each other. The binding reads no statistics. */
#define SQLITE_DEFAULT_MEMSTATUS 0
/* Double quotes only quote identifiers. With the legacy behavior, a misspelled column name in
   double quotes becomes a string literal without an error. */
#define SQLITE_DQS 0
/* The symbol search of the reference index uses an FTS5 table with the trigram tokenizer. */
#define SQLITE_ENABLE_FTS5 1
/* The large-file macros make newer glibc headers redirect `fcntl` and `stat` to symbols of newer
   glibc versions (`fcntl64` needs glibc 2.28), which the glibc of the release toolchain lacks.
   `off_t` has 64 bits on the platforms that Lean supports anyway. */
#define SQLITE_DISABLE_LFS 1
/* A misuse of the API, for example a statement of a closed connection, gives `SQLITE_MISUSE`
   instead of undefined behavior. */
#define SQLITE_ENABLE_API_ARMOR 1

#if defined(__clang__)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunused-function"
#pragma clang diagnostic ignored "-Wunused-variable"
#elif defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-function"
#pragma GCC diagnostic ignored "-Wunused-variable"
#endif
#include "sqlite3.c"
#if defined(__clang__)
#pragma clang diagnostic pop
#elif defined(__GNUC__)
#pragma GCC diagnostic pop
#endif

#include <lean/lean.h>
#include <string.h>

/* Connections */

typedef struct {
    sqlite3 * m_db;
} lean_sqlite_connection;

typedef struct {
    sqlite3_stmt * m_stmt;
    /* Keeps the connection object alive while the statement exists. */
    lean_object * m_conn;
} lean_sqlite_statement;

static lean_external_class * g_sqlite_connection_class = NULL;
static lean_external_class * g_sqlite_statement_class = NULL;

static void lean_sqlite_connection_finalize(void * ptr) {
    lean_sqlite_connection * c = (lean_sqlite_connection *)ptr;
    if (c->m_db) {
        /* `sqlite3_close_v2` defers the close until all statements are finalized. */
        sqlite3_close_v2(c->m_db);
    }
    free(c);
}

static void lean_sqlite_statement_finalize(void * ptr) {
    lean_sqlite_statement * s = (lean_sqlite_statement *)ptr;
    if (s->m_stmt) {
        /* Safe on any thread: in serialized mode, SQLite holds the connection mutex. */
        sqlite3_finalize(s->m_stmt);
    }
    lean_dec(s->m_conn);
    free(s);
}

static void lean_sqlite_noop_foreach(void * ptr, b_lean_obj_arg f) {
    (void)ptr;
    (void)f;
}

#ifdef _WIN32
/*
SQLite's Windows VFS opens files without `FILE_SHARE_DELETE`. Without it, no other process can
delete or replace a file while a connection holds it open.
*/
static HANDLE WINAPI lean_sqlite_create_file_w(LPCWSTR name, DWORD access, DWORD share,
                                               LPSECURITY_ATTRIBUTES sa, DWORD disposition,
                                               DWORD flags, HANDLE templ) {
    return CreateFileW(name, access, share | FILE_SHARE_DELETE, sa, disposition, flags, templ);
}
#endif

static int g_sqlite_initialized = 0;

static int lean_sqlite_init_once(void) {
    int rc = sqlite3_initialize();
    if (rc != SQLITE_OK) {
        return rc;
    }
    sqlite3_mutex * mutex = sqlite3_mutex_alloc(SQLITE_MUTEX_STATIC_APP1);
    sqlite3_mutex_enter(mutex);
    if (!g_sqlite_initialized) {
        g_sqlite_connection_class =
            lean_register_external_class(lean_sqlite_connection_finalize, lean_sqlite_noop_foreach);
        g_sqlite_statement_class =
            lean_register_external_class(lean_sqlite_statement_finalize, lean_sqlite_noop_foreach);
#ifdef _WIN32
        sqlite3_vfs * vfs = sqlite3_vfs_find(NULL);
        if (vfs && vfs->iVersion >= 3 && vfs->xSetSystemCall) {
            vfs->xSetSystemCall(vfs, "CreateFileW", (sqlite3_syscall_ptr)lean_sqlite_create_file_w);
        }
#endif
        g_sqlite_initialized = 1;
    }
    sqlite3_mutex_leave(mutex);
    return SQLITE_OK;
}

static inline lean_sqlite_connection * lean_sqlite_to_connection(b_lean_obj_arg o) {
    return (lean_sqlite_connection *)lean_get_external_data(o);
}

static inline lean_sqlite_statement * lean_sqlite_to_statement(b_lean_obj_arg o) {
    return (lean_sqlite_statement *)lean_get_external_data(o);
}

/*
`IO` functions return an IO result object, and `BaseIO` functions return their value directly.
Errors are `IO.Error.otherError code msg`, with the extended SQLite result code.
*/
static lean_obj_res lean_sqlite_mk_error(int code, char const * msg) {
    return lean_io_result_mk_error(lean_mk_io_error_other_error((uint32_t)code, lean_mk_string(msg)));
}

static lean_obj_res lean_sqlite_db_error(sqlite3 * db, int code) {
    if (db) {
        return lean_sqlite_mk_error(sqlite3_extended_errcode(db), sqlite3_errmsg(db));
    }
    return lean_sqlite_mk_error(code, sqlite3_errstr(code));
}

/* An error of `stmt`. The message includes the SQL text of the statement, without bound values. */
static lean_obj_res lean_sqlite_stmt_error(sqlite3_stmt * stmt, int code) {
    sqlite3 * db = sqlite3_db_handle(stmt);
    char const * sql = sqlite3_sql(stmt);
    char * msg = sqlite3_mprintf("%s (in: %s)", sqlite3_errmsg(db), sql ? sql : "");
    lean_obj_res err = lean_sqlite_mk_error(sqlite3_extended_errcode(db), msg ? msg : sqlite3_errstr(code));
    sqlite3_free(msg);
    return err;
}

static lean_obj_res lean_sqlite_closed_error(void) {
    return lean_sqlite_mk_error(SQLITE_MISUSE, "SQLite connection is closed");
}

/* Whether `lean_sqlite_set_temp_directory` has set `sqlite3_temp_directory`. */
static int g_sqlite_temp_directory_set = 0;

LEAN_EXPORT lean_obj_res lean_sqlite_set_temp_directory(b_lean_obj_arg dir) {
    int rc = lean_sqlite_init_once();
    if (rc != SQLITE_OK) {
        return lean_sqlite_db_error(NULL, rc);
    }
    /* Only the first call sets the directory. When SQLite creates an `O_TMPFILE` file, it reads
       `sqlite3_temp_directory` without a lock (`unixOpen`), so a later change could race with it. */
    sqlite3_mutex * mutex = sqlite3MutexAlloc(SQLITE_MUTEX_STATIC_TEMPDIR);
    sqlite3_mutex_enter(mutex);
    rc = SQLITE_OK;
    if (!g_sqlite_temp_directory_set) {
        sqlite3_temp_directory = sqlite3_mprintf("%s", lean_string_cstr(dir));
        g_sqlite_temp_directory_set = sqlite3_temp_directory != NULL;
        rc = g_sqlite_temp_directory_set ? SQLITE_OK : SQLITE_NOMEM;
    }
    sqlite3_mutex_leave(mutex);
    if (rc != SQLITE_OK) {
        return lean_sqlite_db_error(NULL, rc);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_sqlite_open(b_lean_obj_arg uri, uint32_t flags) {
    int rc = lean_sqlite_init_once();
    if (rc != SQLITE_OK) {
        return lean_sqlite_db_error(NULL, rc);
    }
    sqlite3 * db = NULL;
    /* Each connection has its own mutex, so finalizers on other threads are safe. */
    int open_flags = (int)flags | SQLITE_OPEN_URI | SQLITE_OPEN_FULLMUTEX;
    rc = sqlite3_open_v2(lean_string_cstr(uri), &db, open_flags, NULL);
    if (rc != SQLITE_OK) {
        lean_obj_res err = lean_sqlite_db_error(db, rc);
        sqlite3_close_v2(db);
        return err;
    }
    sqlite3_extended_result_codes(db, 1);
    /* Index files can come from a download, so they never run code of their own. */
    sqlite3_db_config(db, SQLITE_DBCONFIG_DEFENSIVE, 1, (int *)NULL);
    sqlite3_db_config(db, SQLITE_DBCONFIG_TRUSTED_SCHEMA, 0, (int *)NULL);
    sqlite3_db_config(db, SQLITE_DBCONFIG_ENABLE_VIEW, 0, (int *)NULL);
    sqlite3_db_config(db, SQLITE_DBCONFIG_ENABLE_TRIGGER, 0, (int *)NULL);
    lean_sqlite_connection * c = (lean_sqlite_connection *)malloc(sizeof(lean_sqlite_connection));
    c->m_db = db;
    return lean_io_result_mk_ok(lean_alloc_external(g_sqlite_connection_class, c));
}

LEAN_EXPORT lean_obj_res lean_sqlite_close(b_lean_obj_arg conn) {
    lean_sqlite_connection * c = lean_sqlite_to_connection(conn);
    if (c->m_db) {
        sqlite3_close_v2(c->m_db);
        c->m_db = NULL;
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_sqlite_exec(b_lean_obj_arg conn, b_lean_obj_arg sql) {
    sqlite3 * db = lean_sqlite_to_connection(conn)->m_db;
    if (!db) {
        return lean_sqlite_closed_error();
    }
    char * errmsg = NULL;
    int rc = sqlite3_exec(db, lean_string_cstr(sql), NULL, NULL, &errmsg);
    if (rc != SQLITE_OK) {
        lean_obj_res err = lean_sqlite_mk_error(sqlite3_extended_errcode(db),
                                                errmsg ? errmsg : sqlite3_errstr(rc));
        sqlite3_free(errmsg);
        return err;
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_sqlite_prepare(b_lean_obj_arg conn, b_lean_obj_arg sql,
                                             uint8_t persistent) {
    sqlite3 * db = lean_sqlite_to_connection(conn)->m_db;
    if (!db) {
        return lean_sqlite_closed_error();
    }
    sqlite3_stmt * stmt = NULL;
    unsigned int prep_flags = persistent ? SQLITE_PREPARE_PERSISTENT : 0;
    int rc = sqlite3_prepare_v3(db, lean_string_cstr(sql), (int)(lean_string_size(sql) - 1),
                                prep_flags, &stmt, NULL);
    if (rc != SQLITE_OK) {
        return lean_sqlite_db_error(db, rc);
    }
    if (!stmt) {
        return lean_sqlite_mk_error(SQLITE_MISUSE, "SQL text contains no statement");
    }
    lean_sqlite_statement * s = (lean_sqlite_statement *)malloc(sizeof(lean_sqlite_statement));
    s->m_stmt = stmt;
    lean_inc(conn);
    s->m_conn = conn;
    return lean_io_result_mk_ok(lean_alloc_external(g_sqlite_statement_class, s));
}

LEAN_EXPORT lean_obj_res lean_sqlite_busy_timeout(b_lean_obj_arg conn, uint32_t ms) {
    sqlite3 * db = lean_sqlite_to_connection(conn)->m_db;
    if (!db) {
        return lean_sqlite_closed_error();
    }
    int rc = sqlite3_busy_timeout(db, (int)ms);
    if (rc != SQLITE_OK) {
        return lean_sqlite_db_error(db, rc);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_sqlite_interrupt(b_lean_obj_arg conn) {
    sqlite3 * db = lean_sqlite_to_connection(conn)->m_db;
    if (db) {
        sqlite3_interrupt(db);
    }
    return lean_box(0);
}

LEAN_EXPORT uint32_t lean_sqlite_limit(b_lean_obj_arg conn, uint32_t id, uint32_t value) {
    sqlite3 * db = lean_sqlite_to_connection(conn)->m_db;
    return db ? (uint32_t)sqlite3_limit(db, (int)id, (int)value) : 0;
}

LEAN_EXPORT uint32_t lean_sqlite_error_code(b_lean_obj_arg conn) {
    sqlite3 * db = lean_sqlite_to_connection(conn)->m_db;
    return db ? (uint32_t)(sqlite3_errcode(db) & 0xff) : 0;
}

LEAN_EXPORT uint64_t lean_sqlite_changes(b_lean_obj_arg conn) {
    sqlite3 * db = lean_sqlite_to_connection(conn)->m_db;
    return db ? (uint64_t)sqlite3_changes64(db) : 0;
}

LEAN_EXPORT uint64_t lean_sqlite_last_insert_rowid(b_lean_obj_arg conn) {
    sqlite3 * db = lean_sqlite_to_connection(conn)->m_db;
    return db ? (uint64_t)sqlite3_last_insert_rowid(db) : 0;
}

LEAN_EXPORT uint8_t lean_sqlite_get_autocommit(b_lean_obj_arg conn) {
    sqlite3 * db = lean_sqlite_to_connection(conn)->m_db;
    return db ? sqlite3_get_autocommit(db) != 0 : 1;
}

/* Statements */

static lean_obj_res lean_sqlite_bind_result(lean_sqlite_statement * s, int rc) {
    if (rc != SQLITE_OK) {
        return lean_sqlite_stmt_error(s->m_stmt, rc);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_sqlite_bind_int64(b_lean_obj_arg stmt, uint32_t idx, uint64_t v) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    return lean_sqlite_bind_result(s, sqlite3_bind_int64(s->m_stmt, (int)idx, (sqlite3_int64)v));
}

LEAN_EXPORT lean_obj_res lean_sqlite_bind_double(b_lean_obj_arg stmt, uint32_t idx, double v) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    return lean_sqlite_bind_result(s, sqlite3_bind_double(s->m_stmt, (int)idx, v));
}

LEAN_EXPORT lean_obj_res lean_sqlite_bind_text(b_lean_obj_arg stmt, uint32_t idx, b_lean_obj_arg v) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    return lean_sqlite_bind_result(
        s, sqlite3_bind_text64(s->m_stmt, (int)idx, lean_string_cstr(v), lean_string_size(v) - 1,
                               SQLITE_TRANSIENT, SQLITE_UTF8));
}

LEAN_EXPORT lean_obj_res lean_sqlite_bind_blob(b_lean_obj_arg stmt, uint32_t idx, b_lean_obj_arg v) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    return lean_sqlite_bind_result(
        s, sqlite3_bind_blob64(s->m_stmt, (int)idx, lean_sarray_cptr(v), lean_sarray_size(v),
                               SQLITE_TRANSIENT));
}

LEAN_EXPORT lean_obj_res lean_sqlite_bind_null(b_lean_obj_arg stmt, uint32_t idx) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    return lean_sqlite_bind_result(s, sqlite3_bind_null(s->m_stmt, (int)idx));
}

LEAN_EXPORT uint8_t lean_sqlite_stmt_readonly(b_lean_obj_arg stmt) {
    return sqlite3_stmt_readonly(lean_sqlite_to_statement(stmt)->m_stmt) != 0;
}

LEAN_EXPORT lean_obj_res lean_sqlite_clear_bindings(b_lean_obj_arg stmt) {
    sqlite3_clear_bindings(lean_sqlite_to_statement(stmt)->m_stmt);
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res lean_sqlite_step(b_lean_obj_arg stmt) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    int rc = sqlite3_step(s->m_stmt);
    if (rc == SQLITE_ROW) {
        return lean_io_result_mk_ok(lean_box(1));
    }
    if (rc == SQLITE_DONE) {
        return lean_io_result_mk_ok(lean_box(0));
    }
    lean_obj_res err = lean_sqlite_stmt_error(s->m_stmt, rc);
    /* Leave the statement ready for the next use after an error. */
    sqlite3_reset(s->m_stmt);
    return err;
}

LEAN_EXPORT lean_obj_res lean_sqlite_reset(b_lean_obj_arg stmt) {
    /* The result repeats the error of the last step, which `step` already reported. */
    sqlite3_reset(lean_sqlite_to_statement(stmt)->m_stmt);
    return lean_box(0);
}

LEAN_EXPORT uint32_t lean_sqlite_column_count(b_lean_obj_arg stmt) {
    return (uint32_t)sqlite3_column_count(lean_sqlite_to_statement(stmt)->m_stmt);
}

LEAN_EXPORT uint8_t lean_sqlite_column_type(b_lean_obj_arg stmt, uint32_t idx) {
    return (uint8_t)sqlite3_column_type(lean_sqlite_to_statement(stmt)->m_stmt, (int)idx);
}

LEAN_EXPORT uint64_t lean_sqlite_column_int64(b_lean_obj_arg stmt, uint32_t idx) {
    return (uint64_t)sqlite3_column_int64(lean_sqlite_to_statement(stmt)->m_stmt, (int)idx);
}

LEAN_EXPORT double lean_sqlite_column_double(b_lean_obj_arg stmt, uint32_t idx) {
    return sqlite3_column_double(lean_sqlite_to_statement(stmt)->m_stmt, (int)idx);
}

LEAN_EXPORT lean_obj_res lean_sqlite_column_text(b_lean_obj_arg stmt, uint32_t idx) {
    sqlite3_stmt * st = lean_sqlite_to_statement(stmt)->m_stmt;
    unsigned char const * txt = sqlite3_column_text(st, (int)idx);
    int n = sqlite3_column_bytes(st, (int)idx);
    if (!txt) {
        return lean_mk_string("");
    }
    /* Files can be damaged or hostile, so this replaces invalid UTF-8. */
    return lean_mk_string_from_bytes((char const *)txt, (size_t)n);
}

LEAN_EXPORT lean_obj_res lean_sqlite_column_blob(b_lean_obj_arg stmt, uint32_t idx) {
    sqlite3_stmt * st = lean_sqlite_to_statement(stmt)->m_stmt;
    void const * data = sqlite3_column_blob(st, (int)idx);
    int n = sqlite3_column_bytes(st, (int)idx);
    lean_object * arr = lean_alloc_sarray(1, (size_t)n, (size_t)n);
    if (n > 0 && data) {
        memcpy(lean_sarray_cptr(arr), data, (size_t)n);
    }
    return arr;
}

/* See `Statement.stepInt64Rows`. */
LEAN_EXPORT lean_obj_res lean_sqlite_step_int64_rows(b_lean_obj_arg stmt, uint32_t ncols,
                                                     uint32_t max_rows) {
    lean_sqlite_statement * s = lean_sqlite_to_statement(stmt);
    size_t row_bytes = (size_t)ncols * 8;
    size_t capacity = row_bytes * (max_rows < 64 ? max_rows : 64);
    lean_object * arr = lean_alloc_sarray(1, 0, capacity);
    size_t size = 0;
    for (uint32_t row = 0; row < max_rows; row++) {
        int rc = sqlite3_step(s->m_stmt);
        if (rc == SQLITE_DONE) {
            break;
        }
        if (rc != SQLITE_ROW) {
            lean_dec(arr);
            lean_obj_res err = lean_sqlite_stmt_error(s->m_stmt, rc);
            sqlite3_reset(s->m_stmt);
            return err;
        }
        if (size + row_bytes > capacity) {
            size_t new_capacity = capacity * 2 < size + row_bytes ? size + row_bytes : capacity * 2;
            lean_object * new_arr = lean_alloc_sarray(1, size, new_capacity);
            memcpy(lean_sarray_cptr(new_arr), lean_sarray_cptr(arr), size);
            lean_dec(arr);
            arr = new_arr;
            capacity = new_capacity;
        }
        uint8_t * out = lean_sarray_cptr(arr) + size;
        for (uint32_t col = 0; col < ncols; col++) {
            uint64_t v = (uint64_t)sqlite3_column_int64(s->m_stmt, (int)col);
            for (int b = 0; b < 8; b++) {
                out[col * 8 + b] = (uint8_t)(v >> (8 * b));
            }
        }
        size += row_bytes;
        lean_to_sarray(arr)->m_size = size;
    }
    return lean_io_result_mk_ok(arr);
}
