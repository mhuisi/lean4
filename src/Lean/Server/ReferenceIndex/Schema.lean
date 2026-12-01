/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Data.SQLite
import Init.Data.ToString.Macro
import Init.Data.Range
import Init.While

public section

/-!
# Schema of the reference index

The reference index consists of layers. Each layer is one SQLite file with the schema of this
module:

- **Base files** are read-only layers next to library directories, at
  `<libdir>/lean-index/core.db`. `lean --ilean-index` writes them.
- The **delta** is the mutable layer of one workspace copy. The watchdog writes it for the modules
  whose artifacts differ from the base files.
- The **live layer** is the mutable layer of one server session. File workers write the data of
  their open files into it.

In every layer, a `module` row means that the layer holds the module and its data. Ids are local
to one layer, so queries join layers by name text. Every data table has a primary key that starts
with `module_id`, so the rows of a module form one key range in each table. The FTS5 table
`symbol_trigram` is the only exception: `symbol` holds its row ids by module.

The lookup indexes (`ref_by_ident`, `module_import_by_imported_name`, `symbol_by_trigram_rowid`)
do not exist during the first build of a layer. A layer without them serves no queries.

`Schema.md` next to this file describes each table, column and index.
-/

namespace Lean.Server.ReferenceIndex
open Lean.SQLite

/-- `PRAGMA application_id` of all index files: `LEAN` in ASCII. -/
def applicationId : Int64 := 0x4C45414E

/--
`PRAGMA user_version` of all index files: the version of the index format, that is, of the schema
and of the rules of the indexer. Each change that gives other rows for the same artifact raises it.
-/
def formatVersion : Int64 := 1

/-- The kind of a layer. -/
inductive LayerKind where
  | base
  | delta
  | live
deriving Inhabited, BEq, Repr

/-- The tables that all layers share. -/
def coreSchema : String :=
  "\nCREATE TABLE name (\
    \n  id    INTEGER PRIMARY KEY,\
    \n  value TEXT NOT NULL UNIQUE\
    \n);\
    \nCREATE TABLE ident (\
    \n  id             INTEGER PRIMARY KEY,\
    \n  module_name_id INTEGER NOT NULL,\
    \n  name_id        INTEGER,\
    \n  local_number   INTEGER,\
    \n  UNIQUE (name_id, module_name_id, local_number)\
    \n);\
    \nCREATE TABLE ref (\
    \n  module_id      INTEGER NOT NULL,\
    \n  start_line     INTEGER NOT NULL,\
    \n  start_char     INTEGER NOT NULL,\
    \n  end_line       INTEGER NOT NULL,\
    \n  end_char       INTEGER NOT NULL,\
    \n  ident_id       INTEGER NOT NULL,\
    \n  is_def         INTEGER NOT NULL,\
    \n  parent_name_id INTEGER,\
    \n  PRIMARY KEY (module_id, start_line, start_char, end_line, end_char, ident_id)\
    \n) WITHOUT ROWID;\
    \nCREATE TABLE decl (\
    \n  module_id      INTEGER NOT NULL,\
    \n  name_id        INTEGER NOT NULL,\
    \n  start_line     INTEGER, start_char     INTEGER, end_line     INTEGER, end_char     INTEGER,\
    \n  sel_start_line INTEGER, sel_start_char INTEGER, sel_end_line INTEGER, sel_end_char INTEGER,\
    \n  PRIMARY KEY (module_id, name_id)\
    \n) WITHOUT ROWID;\
    \nCREATE TABLE module_import (\
    \n  module_id        INTEGER NOT NULL,\
    \n  imported_name_id INTEGER NOT NULL,\
    \n  is_private       INTEGER NOT NULL,\
    \n  is_all           INTEGER NOT NULL,\
    \n  meta_kind        INTEGER NOT NULL,\
    \n  PRIMARY KEY (module_id, imported_name_id)\
    \n) WITHOUT ROWID;\
    \nCREATE TABLE symbol (\
    \n  module_id     INTEGER NOT NULL,\
    \n  ident_id      INTEGER NOT NULL,\
    \n  trigram_rowid INTEGER NOT NULL,\
    \n  is_private    INTEGER NOT NULL,\
    \n  PRIMARY KEY (module_id, ident_id)\
    \n) WITHOUT ROWID;\
    \nCREATE VIRTUAL TABLE symbol_trigram USING fts5 (\
    \n  name, tokenize = 'trigram', detail = 'none', content = '', contentless_delete = 1\
    \n);\n"

/-- The `module` table, with the additional columns of the live layer. -/
def moduleTable (kind : LayerKind) : String :=
  let liveColumns :=
    if kind == .live then
      ",\
        \n  worker_id     INTEGER,\
        \n  doc_version   INTEGER,\
        \n  is_final      INTEGER NOT NULL DEFAULT 0"
    else
      ""
  s!"\nCREATE TABLE module (\
    \n  id            INTEGER PRIMARY KEY,\
    \n  name_id       INTEGER NOT NULL UNIQUE,\
    \n  content_hash  INTEGER,\
    \n  max_line_span INTEGER NOT NULL{liveColumns}\
    \n);\n"

/--
The table that only the live layer has: the last version that the worker of each module finalized.
It stays when the worker starts a newer version, and it also records versions whose header setup
failed, for which the worker writes no rows.
-/
def liveSchema : String :=
  "\nCREATE TABLE worker_final (\
    \n  module_name_id INTEGER PRIMARY KEY,\
    \n  worker_id      INTEGER NOT NULL,\
    \n  version        INTEGER NOT NULL\
    \n);\n"

/-- The tables that only the delta has. The stat scan uses `artifact` and `library_dir`. -/
def deltaSchema : String :=
  "\nCREATE TABLE artifact (\
    \n  library_dir_id INTEGER NOT NULL,\
    \n  module_name_id INTEGER NOT NULL,\
    \n  mtime_ns       INTEGER NOT NULL,\
    \n  size           INTEGER NOT NULL,\
    \n  inode          INTEGER NOT NULL,\
    \n  content_hash   INTEGER NOT NULL,\
    \n  PRIMARY KEY (library_dir_id, module_name_id)\
    \n) WITHOUT ROWID;\
    \nCREATE TABLE library_dir (\
    \n  id            INTEGER PRIMARY KEY,\
    \n  path          TEXT NOT NULL UNIQUE,\
    \n  last_scan_ns  INTEGER NOT NULL,\
    \n  base_inode    INTEGER,\
    \n  base_mtime_ns INTEGER,\
    \n  base_size     INTEGER\
    \n);\
    \nCREATE TABLE delta_state (\
    \n  rewrites            INTEGER NOT NULL,\
    \n  next_symbol_counter INTEGER NOT NULL\
    \n);\
    \nINSERT INTO delta_state VALUES (0, 0);\n"

/-- The lookup indexes. A first build creates them only at its end. -/
def lookupIndexes : String :=
  "\nCREATE INDEX IF NOT EXISTS ref_by_ident ON ref (ident_id, is_def);\
    \nCREATE INDEX IF NOT EXISTS module_import_by_imported_name ON module_import \
    (imported_name_id);\
    \nCREATE UNIQUE INDEX IF NOT EXISTS symbol_by_trigram_rowid ON symbol (trigram_rowid);\n"

/-- Reads the little-endian 64-bit integer at `pos` of a result of `Statement.stepInt64Rows`. -/
def int64At (b : ByteArray) (pos : Nat) : Int64 :=
  let byte (i : Nat) : UInt64 := b[pos + i]!.toUInt64 <<< (8 * i).toUInt64
  (byte 0 ||| byte 1 ||| byte 2 ||| byte 3 ||| byte 4 ||| byte 5 ||| byte 6 ||| byte 7).toInt64

/-- The row id of a symbol in `symbol_trigram`: the name length times `2^40` plus a counter. -/
def symbolRowId (nameLength : Nat) (counter : Nat) : Int64 :=
  Int64.ofNat (nameLength * 2 ^ 40 + counter % 2 ^ 40)

/-- Creates the schema of a new layer of kind `kind`. -/
def createSchema (db : Connection) (kind : LayerKind) : IO Unit := do
  db.withImmediateTransaction do
    db.exec coreSchema
    db.exec (moduleTable kind)
    if kind == .delta then
      db.exec deltaSchema
    -- The live layer is small and never has a first build.
    if kind == .live then
      db.exec liveSchema
      db.exec lookupIndexes
    db.exec s!"PRAGMA application_id = {applicationId}"
    db.exec s!"PRAGMA user_version = {formatVersion}"

/-- Whether the lookup indexes exist, that is, whether the first build of the layer is done. -/
def hasLookupIndexes (db : Connection) : IO Bool := do
  let n ←
    db.queryInt64? "SELECT count(*) FROM sqlite_schema WHERE type = 'index' AND name IN \
      ('ref_by_ident', 'module_import_by_imported_name', 'symbol_by_trigram_rowid')"
  return n == some 3

/-- Whether the file of `db` has a schema at all. -/
def hasSchema (db : Connection) : IO Bool := do
  let n ← db.queryInt64? "SELECT count(*) FROM sqlite_schema WHERE name = 'module'"
  return n.any (· > 0)

/-- Whether the header of the file of `db` marks it as an index file of this format. -/
def hasCurrentFormat (db : Connection) : IO Bool := do
  let app ← db.queryInt64? "PRAGMA application_id"
  let version ← db.queryInt64? "PRAGMA user_version"
  return app == some applicationId && version == some formatVersion

/--
Applies the settings of a connection to a mutable layer. `synchronous` is `NORMAL` for the delta
and `OFF` for the live layer, because a later watchdog deletes the live layer after a crash.
-/
def configureMutable (db : Connection) (kind : LayerKind) (cacheKiB : Nat := 512) : IO Unit := do
  db.setBusyTimeout 10000
  db.exec "PRAGMA journal_mode = WAL"
  db.exec (if kind == .live then "PRAGMA synchronous = OFF" else "PRAGMA synchronous = NORMAL")
  db.exec s!"PRAGMA cache_size = -{cacheKiB}"
  db.exec "PRAGMA mmap_size = 0"
  db.exec "PRAGMA foreign_keys = OFF"

/-- Applies the settings of a connection to a base file, which is read-only and may be untrusted. -/
def configureBase (db : Connection) (cacheKiB : Nat := 128) : IO Unit := do
  db.exec "PRAGMA cell_size_check = ON"
  db.exec "PRAGMA query_only = ON"
  db.exec s!"PRAGMA cache_size = -{cacheKiB}"
  db.exec "PRAGMA mmap_size = 0"

/--
Compares the size of the file at `path` with the page count in its SQLite header times the page
size. They differ for a truncated file, or one that something other than SQLite wrote to.
-/
def hasConsistentSize (db : Connection) (path : System.FilePath) : IO Bool := do
  let some pageCount ← db.queryInt64? "PRAGMA page_count"
    | return false
  let some pageSize ← db.queryInt64? "PRAGMA page_size"
    | return false
  let size := (← path.metadata).byteSize
  return size == (pageCount * pageSize).toUInt64

/--
The largest string, blob or row that a reader accepts from a base file, in bytes. Base files hold
names and short records, so a larger value comes from a damaged or hostile file.
-/
def baseValueLimit : UInt32 := 1048576

/-- Opens the base file at `path` read-only and checks its format and size. -/
def openBase (path : System.FilePath) : IO Connection := do
  let db ← Connection.open path (readOnly := true) (immutable := true)
  discard <| db.setLimit Limit.length baseValueLimit
  configureBase db
  unless ← hasCurrentFormat db do
    db.close
    throw <| .userError s!"{path} is not a reference index of format version {formatVersion}"
  unless ← hasConsistentSize db path do
    db.close
    throw <| .userError s!"{path} is damaged: its size does not match its page count"
  return db

end Lean.Server.ReferenceIndex
