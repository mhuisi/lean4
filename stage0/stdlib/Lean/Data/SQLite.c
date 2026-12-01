// Lean compiler output
// Module: Lean.Data.SQLite
// Imports: public import Init.System.IO public import Init.Data.ByteArray.Basic public import Init.Data.SInt.Basic public import Init.Data.Float public import Init.While import Init.Data.Range import Init.Data.String.Basic import Init.Data.String.Csimp import Init.System.Uri import Init.Data.ToString.Macro
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
uint64_t lean_int64_of_nat(lean_object*);
uint8_t lean_int64_dec_eq(uint64_t, uint64_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint32_t lean_uint32_of_nat(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_System_Uri_pathToUri(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
uint8_t l_System_FilePath_isAbsolute(lean_object*);
lean_object* lean_io_current_dir();
lean_object* l_System_FilePath_join(lean_object*, lean_object*);
uint32_t lean_uint32_lor(uint32_t, uint32_t);
lean_object* l_instMonadEIO___redArg();
lean_object* lean_array_get_size(lean_object*);
lean_object* l___private_Init_While_0__repeatM_erased___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_int64_to_int_sint(uint64_t);
lean_object* l_Int_toNat(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint32_t lean_uint32_add(uint32_t, uint32_t);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t lean_uint32_land(uint32_t, uint32_t);
LEAN_EXPORT uint32_t l_Lean_SQLite_ResultCode_error;
LEAN_EXPORT uint32_t l_Lean_SQLite_ResultCode_busy;
LEAN_EXPORT uint32_t l_Lean_SQLite_ResultCode_locked;
LEAN_EXPORT uint32_t l_Lean_SQLite_ResultCode_interrupt;
LEAN_EXPORT uint32_t l_Lean_SQLite_ResultCode_ioErr;
LEAN_EXPORT uint32_t l_Lean_SQLite_ResultCode_corrupt;
LEAN_EXPORT uint32_t l_Lean_SQLite_ResultCode_tooBig;
LEAN_EXPORT uint32_t l_Lean_SQLite_ResultCode_full;
LEAN_EXPORT uint32_t l_Lean_SQLite_ResultCode_cantOpen;
LEAN_EXPORT uint32_t l_Lean_SQLite_ResultCode_constraint;
LEAN_EXPORT uint32_t l_Lean_SQLite_ResultCode_notADb;
LEAN_EXPORT lean_object* l_Lean_SQLite_errorCode_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_errorCode_x3f___boxed(lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_SQLite_isErrorCode_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_SQLite_isErrorCode_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_SQLite_isErrorCode(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_isErrorCode___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_SQLite_isCorruptionError(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_isCorruptionError___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ConnectionImpl;
LEAN_EXPORT lean_object* l_Lean_SQLite_StatementImpl;
LEAN_EXPORT uint32_t l_Lean_SQLite_OpenFlags_readOnly;
LEAN_EXPORT uint32_t l_Lean_SQLite_OpenFlags_readWrite;
LEAN_EXPORT uint32_t l_Lean_SQLite_OpenFlags_create;
lean_object* lean_sqlite_open(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_openRaw___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_set_temp_directory(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_setTempDirectory___boxed(lean_object*, lean_object*);
lean_object* lean_sqlite_close(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_close___boxed(lean_object*, lean_object*);
lean_object* lean_sqlite_exec(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_exec___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_prepare(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_prepare___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_busy_timeout(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_setBusyTimeout___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Lean_SQLite_Limit_length;
uint32_t lean_sqlite_limit(lean_object*, uint32_t, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_setLimit___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_interrupt(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_interrupt___boxed(lean_object*, lean_object*);
uint32_t lean_sqlite_error_code(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_errorCode___boxed(lean_object*, lean_object*);
uint64_t lean_sqlite_changes(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_changes___boxed(lean_object*, lean_object*);
uint64_t lean_sqlite_last_insert_rowid(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_lastInsertRowid___boxed(lean_object*, lean_object*);
uint8_t lean_sqlite_get_autocommit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_isAutocommit___boxed(lean_object*, lean_object*);
lean_object* lean_sqlite_bind_int64(lean_object*, uint32_t, uint64_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindInt64___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_bind_double(lean_object*, uint32_t, double);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindFloat___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_bind_text(lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindText___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_bind_blob(lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindBlob___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_bind_null(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindNull___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_clear_bindings(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_clearBindings___boxed(lean_object*, lean_object*);
uint8_t lean_sqlite_stmt_readonly(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_isReadOnly___boxed(lean_object*, lean_object*);
lean_object* lean_sqlite_step(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_step___boxed(lean_object*, lean_object*);
lean_object* lean_sqlite_reset(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_reset___boxed(lean_object*, lean_object*);
uint32_t lean_sqlite_column_count(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnCount___boxed(lean_object*, lean_object*);
uint8_t lean_sqlite_column_type(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_SQLite_0__Lean_SQLite_Statement_columnTypeRaw___boxed(lean_object*, lean_object*, lean_object*);
uint64_t lean_sqlite_column_int64(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnInt64___boxed(lean_object*, lean_object*, lean_object*);
double lean_sqlite_column_double(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnFloat___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_column_text(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnText___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_column_blob(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnBlob___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_sqlite_step_int64_rows(lean_object*, uint32_t, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_stepInt64Rows___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_integer_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_integer_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_integer_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_integer_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_float_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_float_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_float_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_float_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_text_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_text_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_text_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_text_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_blob_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_blob_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_blob_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_blob_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_null_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_null_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_null_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_null_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_SQLite_instInhabitedColumnType_default;
LEAN_EXPORT uint8_t l_Lean_SQLite_instInhabitedColumnType;
LEAN_EXPORT uint8_t l_Lean_SQLite_instBEqColumnType_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_instBEqColumnType_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_SQLite_instBEqColumnType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SQLite_instBEqColumnType_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SQLite_instBEqColumnType___closed__0 = (const lean_object*)&l_Lean_SQLite_instBEqColumnType___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_SQLite_instBEqColumnType = (const lean_object*)&l_Lean_SQLite_instBEqColumnType___closed__0_value;
static const lean_string_object l_Lean_SQLite_instReprColumnType_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.SQLite.ColumnType.integer"};
static const lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__0 = (const lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__0_value;
static const lean_ctor_object l_Lean_SQLite_instReprColumnType_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__0_value)}};
static const lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__1 = (const lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__1_value;
static const lean_string_object l_Lean_SQLite_instReprColumnType_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.SQLite.ColumnType.float"};
static const lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__2 = (const lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__2_value;
static const lean_ctor_object l_Lean_SQLite_instReprColumnType_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__2_value)}};
static const lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__3 = (const lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__3_value;
static const lean_string_object l_Lean_SQLite_instReprColumnType_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.SQLite.ColumnType.text"};
static const lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__4 = (const lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__4_value;
static const lean_ctor_object l_Lean_SQLite_instReprColumnType_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__4_value)}};
static const lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__5 = (const lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__5_value;
static const lean_string_object l_Lean_SQLite_instReprColumnType_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.SQLite.ColumnType.blob"};
static const lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__6 = (const lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__6_value;
static const lean_ctor_object l_Lean_SQLite_instReprColumnType_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__6_value)}};
static const lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__7 = (const lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__7_value;
static const lean_string_object l_Lean_SQLite_instReprColumnType_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.SQLite.ColumnType.null"};
static const lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__8 = (const lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__8_value;
static const lean_ctor_object l_Lean_SQLite_instReprColumnType_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__8_value)}};
static const lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__9 = (const lean_object*)&l_Lean_SQLite_instReprColumnType_repr___closed__9_value;
static lean_once_cell_t l_Lean_SQLite_instReprColumnType_repr___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__10;
static lean_once_cell_t l_Lean_SQLite_instReprColumnType_repr___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SQLite_instReprColumnType_repr___closed__11;
LEAN_EXPORT lean_object* l_Lean_SQLite_instReprColumnType_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_instReprColumnType_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_SQLite_instReprColumnType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SQLite_instReprColumnType_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SQLite_instReprColumnType___closed__0 = (const lean_object*)&l_Lean_SQLite_instReprColumnType___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_SQLite_instReprColumnType = (const lean_object*)&l_Lean_SQLite_instReprColumnType___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_SQLite_Statement_columnType(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnType___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_SQLite_Statement_columnIsNull(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnIsNull___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnInt64_x3f(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnInt64_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnText_x3f(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnText_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnNat(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnNat___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_SQLite_Statement_columnBool___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l_Lean_SQLite_Statement_columnBool___closed__0;
LEAN_EXPORT uint8_t l_Lean_SQLite_Statement_columnBool(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnBool___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_SQLite_instResultColumnInt64___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SQLite_Statement_columnInt64___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SQLite_instResultColumnInt64___closed__0 = (const lean_object*)&l_Lean_SQLite_instResultColumnInt64___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_SQLite_instResultColumnInt64 = (const lean_object*)&l_Lean_SQLite_instResultColumnInt64___closed__0_value;
static const lean_closure_object l_Lean_SQLite_instResultColumnNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SQLite_Statement_columnNat___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SQLite_instResultColumnNat___closed__0 = (const lean_object*)&l_Lean_SQLite_instResultColumnNat___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_SQLite_instResultColumnNat = (const lean_object*)&l_Lean_SQLite_instResultColumnNat___closed__0_value;
static const lean_closure_object l_Lean_SQLite_instResultColumnBool___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SQLite_Statement_columnBool___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SQLite_instResultColumnBool___closed__0 = (const lean_object*)&l_Lean_SQLite_instResultColumnBool___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_SQLite_instResultColumnBool = (const lean_object*)&l_Lean_SQLite_instResultColumnBool___closed__0_value;
static const lean_closure_object l_Lean_SQLite_instResultColumnFloat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SQLite_Statement_columnFloat___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SQLite_instResultColumnFloat___closed__0 = (const lean_object*)&l_Lean_SQLite_instResultColumnFloat___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_SQLite_instResultColumnFloat = (const lean_object*)&l_Lean_SQLite_instResultColumnFloat___closed__0_value;
static const lean_closure_object l_Lean_SQLite_instResultColumnString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SQLite_Statement_columnText___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SQLite_instResultColumnString___closed__0 = (const lean_object*)&l_Lean_SQLite_instResultColumnString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_SQLite_instResultColumnString = (const lean_object*)&l_Lean_SQLite_instResultColumnString___closed__0_value;
static const lean_closure_object l_Lean_SQLite_instResultColumnByteArray___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SQLite_Statement_columnBlob___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SQLite_instResultColumnByteArray___closed__0 = (const lean_object*)&l_Lean_SQLite_instResultColumnByteArray___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_SQLite_instResultColumnByteArray = (const lean_object*)&l_Lean_SQLite_instResultColumnByteArray___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_SQLite_instResultColumnOption___redArg___lam__0(lean_object*, lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_instResultColumnOption___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_instResultColumnOption___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_instResultColumnOption(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowOfResultColumn___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowOfResultColumn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowProd___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowProd___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowProd___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowProd(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_row___redArg(lean_object*, lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_row___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_row(lean_object*, lean_object*, lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_row___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_null_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_null_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_int_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_int_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_float_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_float_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_text_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_text_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_blob_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_blob_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_instInhabitedValue_default;
LEAN_EXPORT lean_object* l_Lean_SQLite_instInhabitedValue;
LEAN_EXPORT lean_object* l_Lean_SQLite_instCoeStringValue___lam__0(lean_object*);
static const lean_closure_object l_Lean_SQLite_instCoeStringValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SQLite_instCoeStringValue___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SQLite_instCoeStringValue___closed__0 = (const lean_object*)&l_Lean_SQLite_instCoeStringValue___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_SQLite_instCoeStringValue = (const lean_object*)&l_Lean_SQLite_instCoeStringValue___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_SQLite_instCoeInt64Value___lam__0(uint64_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_instCoeInt64Value___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_SQLite_instCoeInt64Value___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SQLite_instCoeInt64Value___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SQLite_instCoeInt64Value___closed__0 = (const lean_object*)&l_Lean_SQLite_instCoeInt64Value___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_SQLite_instCoeInt64Value = (const lean_object*)&l_Lean_SQLite_instCoeInt64Value___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofNat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofNat___boxed(lean_object*);
static lean_once_cell_t l_Lean_SQLite_Value_ofBool___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SQLite_Value_ofBool___closed__0;
static lean_once_cell_t l_Lean_SQLite_Value_ofBool___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l_Lean_SQLite_Value_ofBool___closed__1;
static lean_once_cell_t l_Lean_SQLite_Value_ofBool___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SQLite_Value_ofBool___closed__2;
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofBool(uint8_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofBool___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofOption___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofOption(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bind(lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindAll(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindAll___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_run___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_run___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_run(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_run___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_forEachRow___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_forEachRow___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_SQLite_Statement_forEachRow___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SQLite_Statement_forEachRow___closed__0;
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_forEachRow(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_forEachRow___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_SQLite_Statement_firstRow_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_SQLite_Statement_firstRow_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_SQLite_Statement_firstRow_x3f___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_mapTR_loop___at___00Lean_SQLite_fileUri_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "="};
static const lean_object* l_List_mapTR_loop___at___00Lean_SQLite_fileUri_spec__0___closed__0 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_SQLite_fileUri_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_SQLite_fileUri_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_SQLite_fileUri___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\?"};
static const lean_object* l_Lean_SQLite_fileUri___closed__0 = (const lean_object*)&l_Lean_SQLite_fileUri___closed__0_value;
static const lean_string_object l_Lean_SQLite_fileUri___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "&"};
static const lean_object* l_Lean_SQLite_fileUri___closed__1 = (const lean_object*)&l_Lean_SQLite_fileUri___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_SQLite_fileUri(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_fileUri___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_SQLite_Connection_open___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "immutable"};
static const lean_object* l_Lean_SQLite_Connection_open___closed__0 = (const lean_object*)&l_Lean_SQLite_Connection_open___closed__0_value;
static const lean_string_object l_Lean_SQLite_Connection_open___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "1"};
static const lean_object* l_Lean_SQLite_Connection_open___closed__1 = (const lean_object*)&l_Lean_SQLite_Connection_open___closed__1_value;
static const lean_ctor_object l_Lean_SQLite_Connection_open___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_SQLite_Connection_open___closed__0_value),((lean_object*)&l_Lean_SQLite_Connection_open___closed__1_value)}};
static const lean_object* l_Lean_SQLite_Connection_open___closed__2 = (const lean_object*)&l_Lean_SQLite_Connection_open___closed__2_value;
static const lean_ctor_object l_Lean_SQLite_Connection_open___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_SQLite_Connection_open___closed__2_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_SQLite_Connection_open___closed__3 = (const lean_object*)&l_Lean_SQLite_Connection_open___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_open(lean_object*, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_open___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_SQLite_Connection_openMemory___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = ":memory:"};
static const lean_object* l_Lean_SQLite_Connection_openMemory___closed__0 = (const lean_object*)&l_Lean_SQLite_Connection_openMemory___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_openMemory();
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_openMemory___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_run(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_SQLite_Statement_firstRow_x3f___at___00Lean_SQLite_Connection_queryInt64_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_SQLite_Statement_firstRow_x3f___at___00Lean_SQLite_Connection_queryInt64_x3f_spec__0___closed__0 = (const lean_object*)&l_Lean_SQLite_Statement_firstRow_x3f___at___00Lean_SQLite_Connection_queryInt64_x3f_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f___at___00Lean_SQLite_Connection_queryInt64_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f___at___00Lean_SQLite_Connection_queryInt64_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_queryInt64_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_queryInt64_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "ROLLBACK"};
static const lean_object* l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__0 = (const lean_object*)&l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__0_value;
static const lean_string_object l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "BEGIN IMMEDIATE"};
static const lean_object* l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__1 = (const lean_object*)&l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__1_value;
static const lean_string_object l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "COMMIT"};
static const lean_object* l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__2 = (const lean_object*)&l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withImmediateTransaction___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withImmediateTransaction___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withImmediateTransaction(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withImmediateTransaction___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_SQLite_Connection_withReadTransaction___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "BEGIN"};
static const lean_object* l_Lean_SQLite_Connection_withReadTransaction___redArg___closed__0 = (const lean_object*)&l_Lean_SQLite_Connection_withReadTransaction___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static uint32_t _init_l_Lean_SQLite_ResultCode_error(void){
_start:
{
uint32_t v___x_1_; 
v___x_1_ = 1;
return v___x_1_;
}
}
static uint32_t _init_l_Lean_SQLite_ResultCode_busy(void){
_start:
{
uint32_t v___x_2_; 
v___x_2_ = 5;
return v___x_2_;
}
}
static uint32_t _init_l_Lean_SQLite_ResultCode_locked(void){
_start:
{
uint32_t v___x_3_; 
v___x_3_ = 6;
return v___x_3_;
}
}
static uint32_t _init_l_Lean_SQLite_ResultCode_interrupt(void){
_start:
{
uint32_t v___x_4_; 
v___x_4_ = 9;
return v___x_4_;
}
}
static uint32_t _init_l_Lean_SQLite_ResultCode_ioErr(void){
_start:
{
uint32_t v___x_5_; 
v___x_5_ = 10;
return v___x_5_;
}
}
static uint32_t _init_l_Lean_SQLite_ResultCode_corrupt(void){
_start:
{
uint32_t v___x_6_; 
v___x_6_ = 11;
return v___x_6_;
}
}
static uint32_t _init_l_Lean_SQLite_ResultCode_tooBig(void){
_start:
{
uint32_t v___x_7_; 
v___x_7_ = 18;
return v___x_7_;
}
}
static uint32_t _init_l_Lean_SQLite_ResultCode_full(void){
_start:
{
uint32_t v___x_8_; 
v___x_8_ = 13;
return v___x_8_;
}
}
static uint32_t _init_l_Lean_SQLite_ResultCode_cantOpen(void){
_start:
{
uint32_t v___x_9_; 
v___x_9_ = 14;
return v___x_9_;
}
}
static uint32_t _init_l_Lean_SQLite_ResultCode_constraint(void){
_start:
{
uint32_t v___x_10_; 
v___x_10_ = 19;
return v___x_10_;
}
}
static uint32_t _init_l_Lean_SQLite_ResultCode_notADb(void){
_start:
{
uint32_t v___x_11_; 
v___x_11_ = 26;
return v___x_11_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_errorCode_x3f(lean_object* v_x_12_){
_start:
{
if (lean_obj_tag(v_x_12_) == 1)
{
uint32_t v_osCode_13_; uint32_t v___x_14_; uint32_t v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; 
v_osCode_13_ = lean_ctor_get_uint32(v_x_12_, sizeof(void*)*1);
v___x_14_ = 255;
v___x_15_ = lean_uint32_land(v_osCode_13_, v___x_14_);
v___x_16_ = lean_box_uint32(v___x_15_);
v___x_17_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_17_, 0, v___x_16_);
return v___x_17_;
}
else
{
lean_object* v___x_18_; 
v___x_18_ = lean_box(0);
return v___x_18_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_errorCode_x3f___boxed(lean_object* v_x_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l_Lean_SQLite_errorCode_x3f(v_x_19_);
lean_dec(v_x_19_);
return v_res_20_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_SQLite_isErrorCode_spec__0(lean_object* v_x_21_, lean_object* v_x_22_){
_start:
{
if (lean_obj_tag(v_x_21_) == 0)
{
if (lean_obj_tag(v_x_22_) == 0)
{
uint8_t v___x_23_; 
v___x_23_ = 1;
return v___x_23_;
}
else
{
uint8_t v___x_24_; 
v___x_24_ = 0;
return v___x_24_;
}
}
else
{
if (lean_obj_tag(v_x_22_) == 0)
{
uint8_t v___x_25_; 
v___x_25_ = 0;
return v___x_25_;
}
else
{
lean_object* v_val_26_; lean_object* v_val_27_; uint32_t v___x_28_; uint32_t v___x_29_; uint8_t v___x_30_; 
v_val_26_ = lean_ctor_get(v_x_21_, 0);
v_val_27_ = lean_ctor_get(v_x_22_, 0);
v___x_28_ = lean_unbox_uint32(v_val_26_);
v___x_29_ = lean_unbox_uint32(v_val_27_);
v___x_30_ = lean_uint32_dec_eq(v___x_28_, v___x_29_);
return v___x_30_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_SQLite_isErrorCode_spec__0___boxed(lean_object* v_x_31_, lean_object* v_x_32_){
_start:
{
uint8_t v_res_33_; lean_object* v_r_34_; 
v_res_33_ = l_instBEqOption_beq___at___00Lean_SQLite_isErrorCode_spec__0(v_x_31_, v_x_32_);
lean_dec(v_x_32_);
lean_dec(v_x_31_);
v_r_34_ = lean_box(v_res_33_);
return v_r_34_;
}
}
LEAN_EXPORT uint8_t l_Lean_SQLite_isErrorCode(lean_object* v_e_35_, uint32_t v_code_36_){
_start:
{
lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; uint8_t v___x_40_; 
v___x_37_ = l_Lean_SQLite_errorCode_x3f(v_e_35_);
v___x_38_ = lean_box_uint32(v_code_36_);
v___x_39_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_39_, 0, v___x_38_);
v___x_40_ = l_instBEqOption_beq___at___00Lean_SQLite_isErrorCode_spec__0(v___x_37_, v___x_39_);
lean_dec_ref_known(v___x_39_, 1);
lean_dec(v___x_37_);
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_isErrorCode___boxed(lean_object* v_e_41_, lean_object* v_code_42_){
_start:
{
uint32_t v_code_boxed_43_; uint8_t v_res_44_; lean_object* v_r_45_; 
v_code_boxed_43_ = lean_unbox_uint32(v_code_42_);
lean_dec(v_code_42_);
v_res_44_ = l_Lean_SQLite_isErrorCode(v_e_41_, v_code_boxed_43_);
lean_dec(v_e_41_);
v_r_45_ = lean_box(v_res_44_);
return v_r_45_;
}
}
LEAN_EXPORT uint8_t l_Lean_SQLite_isCorruptionError(lean_object* v_e_46_){
_start:
{
uint32_t v___x_47_; uint8_t v___x_48_; 
v___x_47_ = 11;
v___x_48_ = l_Lean_SQLite_isErrorCode(v_e_46_, v___x_47_);
if (v___x_48_ == 0)
{
uint32_t v___x_49_; uint8_t v___x_50_; 
v___x_49_ = 26;
v___x_50_ = l_Lean_SQLite_isErrorCode(v_e_46_, v___x_49_);
return v___x_50_;
}
else
{
return v___x_48_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_isCorruptionError___boxed(lean_object* v_e_51_){
_start:
{
uint8_t v_res_52_; lean_object* v_r_53_; 
v_res_52_ = l_Lean_SQLite_isCorruptionError(v_e_51_);
lean_dec(v_e_51_);
v_r_53_ = lean_box(v_res_52_);
return v_r_53_;
}
}
static lean_object* _init_l_Lean_SQLite_ConnectionImpl(void){
_start:
{
lean_object* v___x_54_; 
v___x_54_ = lean_box(0);
return v___x_54_;
}
}
static lean_object* _init_l_Lean_SQLite_StatementImpl(void){
_start:
{
lean_object* v___x_55_; 
v___x_55_ = lean_box(0);
return v___x_55_;
}
}
static uint32_t _init_l_Lean_SQLite_OpenFlags_readOnly(void){
_start:
{
uint32_t v___x_56_; 
v___x_56_ = 1;
return v___x_56_;
}
}
static uint32_t _init_l_Lean_SQLite_OpenFlags_readWrite(void){
_start:
{
uint32_t v___x_57_; 
v___x_57_ = 2;
return v___x_57_;
}
}
static uint32_t _init_l_Lean_SQLite_OpenFlags_create(void){
_start:
{
uint32_t v___x_58_; 
v___x_58_ = 4;
return v___x_58_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_openRaw___boxed(lean_object* v_uri_62_, lean_object* v_flags_63_, lean_object* v_a_00___x40___internal___hyg_64_){
_start:
{
uint32_t v_flags_boxed_65_; lean_object* v_res_66_; 
v_flags_boxed_65_ = lean_unbox_uint32(v_flags_63_);
lean_dec(v_flags_63_);
v_res_66_ = lean_sqlite_open(v_uri_62_, v_flags_boxed_65_);
lean_dec_ref(v_uri_62_);
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_setTempDirectory___boxed(lean_object* v_dir_69_, lean_object* v_a_00___x40___internal___hyg_70_){
_start:
{
lean_object* v_res_71_; 
v_res_71_ = lean_sqlite_set_temp_directory(v_dir_69_);
lean_dec_ref(v_dir_69_);
return v_res_71_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_close___boxed(lean_object* v_db_74_, lean_object* v_a_00___x40___internal___hyg_75_){
_start:
{
lean_object* v_res_76_; 
v_res_76_ = lean_sqlite_close(v_db_74_);
lean_dec(v_db_74_);
return v_res_76_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_exec___boxed(lean_object* v_db_80_, lean_object* v_sql_81_, lean_object* v_a_00___x40___internal___hyg_82_){
_start:
{
lean_object* v_res_83_; 
v_res_83_ = lean_sqlite_exec(v_db_80_, v_sql_81_);
lean_dec_ref(v_sql_81_);
lean_dec(v_db_80_);
return v_res_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_prepare___boxed(lean_object* v_db_88_, lean_object* v_sql_89_, lean_object* v_persistent_90_, lean_object* v_a_00___x40___internal___hyg_91_){
_start:
{
uint8_t v_persistent_boxed_92_; lean_object* v_res_93_; 
v_persistent_boxed_92_ = lean_unbox(v_persistent_90_);
v_res_93_ = lean_sqlite_prepare(v_db_88_, v_sql_89_, v_persistent_boxed_92_);
lean_dec_ref(v_sql_89_);
lean_dec(v_db_88_);
return v_res_93_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_setBusyTimeout___boxed(lean_object* v_db_97_, lean_object* v_ms_98_, lean_object* v_a_00___x40___internal___hyg_99_){
_start:
{
uint32_t v_ms_boxed_100_; lean_object* v_res_101_; 
v_ms_boxed_100_ = lean_unbox_uint32(v_ms_98_);
lean_dec(v_ms_98_);
v_res_101_ = lean_sqlite_busy_timeout(v_db_97_, v_ms_boxed_100_);
lean_dec(v_db_97_);
return v_res_101_;
}
}
static uint32_t _init_l_Lean_SQLite_Limit_length(void){
_start:
{
uint32_t v___x_102_; 
v___x_102_ = 0;
return v___x_102_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_setLimit___boxed(lean_object* v_db_107_, lean_object* v_id_108_, lean_object* v_value_109_, lean_object* v_a_00___x40___internal___hyg_110_){
_start:
{
uint32_t v_id_boxed_111_; uint32_t v_value_boxed_112_; uint32_t v_res_113_; lean_object* v_r_114_; 
v_id_boxed_111_ = lean_unbox_uint32(v_id_108_);
lean_dec(v_id_108_);
v_value_boxed_112_ = lean_unbox_uint32(v_value_109_);
lean_dec(v_value_109_);
v_res_113_ = lean_sqlite_limit(v_db_107_, v_id_boxed_111_, v_value_boxed_112_);
lean_dec(v_db_107_);
v_r_114_ = lean_box_uint32(v_res_113_);
return v_r_114_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_interrupt___boxed(lean_object* v_db_117_, lean_object* v_a_00___x40___internal___hyg_118_){
_start:
{
lean_object* v_res_119_; 
v_res_119_ = lean_sqlite_interrupt(v_db_117_);
lean_dec(v_db_117_);
return v_res_119_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_errorCode___boxed(lean_object* v_db_122_, lean_object* v_a_00___x40___internal___hyg_123_){
_start:
{
uint32_t v_res_124_; lean_object* v_r_125_; 
v_res_124_ = lean_sqlite_error_code(v_db_122_);
lean_dec(v_db_122_);
v_r_125_ = lean_box_uint32(v_res_124_);
return v_r_125_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_changes___boxed(lean_object* v_db_128_, lean_object* v_a_00___x40___internal___hyg_129_){
_start:
{
uint64_t v_res_130_; lean_object* v_r_131_; 
v_res_130_ = lean_sqlite_changes(v_db_128_);
lean_dec(v_db_128_);
v_r_131_ = lean_box_uint64(v_res_130_);
return v_r_131_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_lastInsertRowid___boxed(lean_object* v_db_134_, lean_object* v_a_00___x40___internal___hyg_135_){
_start:
{
uint64_t v_res_136_; lean_object* v_r_137_; 
v_res_136_ = lean_sqlite_last_insert_rowid(v_db_134_);
lean_dec(v_db_134_);
v_r_137_ = lean_box_uint64(v_res_136_);
return v_r_137_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_isAutocommit___boxed(lean_object* v_db_140_, lean_object* v_a_00___x40___internal___hyg_141_){
_start:
{
uint8_t v_res_142_; lean_object* v_r_143_; 
v_res_142_ = lean_sqlite_get_autocommit(v_db_140_);
lean_dec(v_db_140_);
v_r_143_ = lean_box(v_res_142_);
return v_r_143_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindInt64___boxed(lean_object* v_stmt_148_, lean_object* v_idx_149_, lean_object* v_v_150_, lean_object* v_a_00___x40___internal___hyg_151_){
_start:
{
uint32_t v_idx_boxed_152_; uint64_t v_v_boxed_153_; lean_object* v_res_154_; 
v_idx_boxed_152_ = lean_unbox_uint32(v_idx_149_);
lean_dec(v_idx_149_);
v_v_boxed_153_ = lean_unbox_uint64(v_v_150_);
lean_dec_ref(v_v_150_);
v_res_154_ = lean_sqlite_bind_int64(v_stmt_148_, v_idx_boxed_152_, v_v_boxed_153_);
lean_dec(v_stmt_148_);
return v_res_154_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindFloat___boxed(lean_object* v_stmt_159_, lean_object* v_idx_160_, lean_object* v_v_161_, lean_object* v_a_00___x40___internal___hyg_162_){
_start:
{
uint32_t v_idx_boxed_163_; double v_v_boxed_164_; lean_object* v_res_165_; 
v_idx_boxed_163_ = lean_unbox_uint32(v_idx_160_);
lean_dec(v_idx_160_);
v_v_boxed_164_ = lean_unbox_float(v_v_161_);
lean_dec_ref(v_v_161_);
v_res_165_ = lean_sqlite_bind_double(v_stmt_159_, v_idx_boxed_163_, v_v_boxed_164_);
lean_dec(v_stmt_159_);
return v_res_165_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindText___boxed(lean_object* v_stmt_170_, lean_object* v_idx_171_, lean_object* v_v_172_, lean_object* v_a_00___x40___internal___hyg_173_){
_start:
{
uint32_t v_idx_boxed_174_; lean_object* v_res_175_; 
v_idx_boxed_174_ = lean_unbox_uint32(v_idx_171_);
lean_dec(v_idx_171_);
v_res_175_ = lean_sqlite_bind_text(v_stmt_170_, v_idx_boxed_174_, v_v_172_);
lean_dec_ref(v_v_172_);
lean_dec(v_stmt_170_);
return v_res_175_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindBlob___boxed(lean_object* v_stmt_180_, lean_object* v_idx_181_, lean_object* v_v_182_, lean_object* v_a_00___x40___internal___hyg_183_){
_start:
{
uint32_t v_idx_boxed_184_; lean_object* v_res_185_; 
v_idx_boxed_184_ = lean_unbox_uint32(v_idx_181_);
lean_dec(v_idx_181_);
v_res_185_ = lean_sqlite_bind_blob(v_stmt_180_, v_idx_boxed_184_, v_v_182_);
lean_dec_ref(v_v_182_);
lean_dec(v_stmt_180_);
return v_res_185_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindNull___boxed(lean_object* v_stmt_189_, lean_object* v_idx_190_, lean_object* v_a_00___x40___internal___hyg_191_){
_start:
{
uint32_t v_idx_boxed_192_; lean_object* v_res_193_; 
v_idx_boxed_192_ = lean_unbox_uint32(v_idx_190_);
lean_dec(v_idx_190_);
v_res_193_ = lean_sqlite_bind_null(v_stmt_189_, v_idx_boxed_192_);
lean_dec(v_stmt_189_);
return v_res_193_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_clearBindings___boxed(lean_object* v_stmt_196_, lean_object* v_a_00___x40___internal___hyg_197_){
_start:
{
lean_object* v_res_198_; 
v_res_198_ = lean_sqlite_clear_bindings(v_stmt_196_);
lean_dec(v_stmt_196_);
return v_res_198_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_isReadOnly___boxed(lean_object* v_stmt_201_, lean_object* v_a_00___x40___internal___hyg_202_){
_start:
{
uint8_t v_res_203_; lean_object* v_r_204_; 
v_res_203_ = lean_sqlite_stmt_readonly(v_stmt_201_);
lean_dec(v_stmt_201_);
v_r_204_ = lean_box(v_res_203_);
return v_r_204_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_step___boxed(lean_object* v_stmt_207_, lean_object* v_a_00___x40___internal___hyg_208_){
_start:
{
lean_object* v_res_209_; 
v_res_209_ = lean_sqlite_step(v_stmt_207_);
lean_dec(v_stmt_207_);
return v_res_209_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_reset___boxed(lean_object* v_stmt_212_, lean_object* v_a_00___x40___internal___hyg_213_){
_start:
{
lean_object* v_res_214_; 
v_res_214_ = lean_sqlite_reset(v_stmt_212_);
lean_dec(v_stmt_212_);
return v_res_214_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnCount___boxed(lean_object* v_stmt_217_, lean_object* v_a_00___x40___internal___hyg_218_){
_start:
{
uint32_t v_res_219_; lean_object* v_r_220_; 
v_res_219_ = lean_sqlite_column_count(v_stmt_217_);
lean_dec(v_stmt_217_);
v_r_220_ = lean_box_uint32(v_res_219_);
return v_r_220_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_SQLite_0__Lean_SQLite_Statement_columnTypeRaw___boxed(lean_object* v_stmt_224_, lean_object* v_idx_225_, lean_object* v_a_00___x40___internal___hyg_226_){
_start:
{
uint32_t v_idx_boxed_227_; uint8_t v_res_228_; lean_object* v_r_229_; 
v_idx_boxed_227_ = lean_unbox_uint32(v_idx_225_);
lean_dec(v_idx_225_);
v_res_228_ = lean_sqlite_column_type(v_stmt_224_, v_idx_boxed_227_);
lean_dec(v_stmt_224_);
v_r_229_ = lean_box(v_res_228_);
return v_r_229_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnInt64___boxed(lean_object* v_stmt_233_, lean_object* v_idx_234_, lean_object* v_a_00___x40___internal___hyg_235_){
_start:
{
uint32_t v_idx_boxed_236_; uint64_t v_res_237_; lean_object* v_r_238_; 
v_idx_boxed_236_ = lean_unbox_uint32(v_idx_234_);
lean_dec(v_idx_234_);
v_res_237_ = lean_sqlite_column_int64(v_stmt_233_, v_idx_boxed_236_);
lean_dec(v_stmt_233_);
v_r_238_ = lean_box_uint64(v_res_237_);
return v_r_238_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnFloat___boxed(lean_object* v_stmt_242_, lean_object* v_idx_243_, lean_object* v_a_00___x40___internal___hyg_244_){
_start:
{
uint32_t v_idx_boxed_245_; double v_res_246_; lean_object* v_r_247_; 
v_idx_boxed_245_ = lean_unbox_uint32(v_idx_243_);
lean_dec(v_idx_243_);
v_res_246_ = lean_sqlite_column_double(v_stmt_242_, v_idx_boxed_245_);
lean_dec(v_stmt_242_);
v_r_247_ = lean_box_float(v_res_246_);
return v_r_247_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnText___boxed(lean_object* v_stmt_251_, lean_object* v_idx_252_, lean_object* v_a_00___x40___internal___hyg_253_){
_start:
{
uint32_t v_idx_boxed_254_; lean_object* v_res_255_; 
v_idx_boxed_254_ = lean_unbox_uint32(v_idx_252_);
lean_dec(v_idx_252_);
v_res_255_ = lean_sqlite_column_text(v_stmt_251_, v_idx_boxed_254_);
lean_dec(v_stmt_251_);
return v_res_255_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnBlob___boxed(lean_object* v_stmt_259_, lean_object* v_idx_260_, lean_object* v_a_00___x40___internal___hyg_261_){
_start:
{
uint32_t v_idx_boxed_262_; lean_object* v_res_263_; 
v_idx_boxed_262_ = lean_unbox_uint32(v_idx_260_);
lean_dec(v_idx_260_);
v_res_263_ = lean_sqlite_column_blob(v_stmt_259_, v_idx_boxed_262_);
lean_dec(v_stmt_259_);
return v_res_263_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_stepInt64Rows___boxed(lean_object* v_stmt_268_, lean_object* v_ncols_269_, lean_object* v_maxRows_270_, lean_object* v_a_00___x40___internal___hyg_271_){
_start:
{
uint32_t v_ncols_boxed_272_; uint32_t v_maxRows_boxed_273_; lean_object* v_res_274_; 
v_ncols_boxed_272_ = lean_unbox_uint32(v_ncols_269_);
lean_dec(v_ncols_269_);
v_maxRows_boxed_273_ = lean_unbox_uint32(v_maxRows_270_);
lean_dec(v_maxRows_270_);
v_res_274_ = lean_sqlite_step_int64_rows(v_stmt_268_, v_ncols_boxed_272_, v_maxRows_boxed_273_);
lean_dec(v_stmt_268_);
return v_res_274_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorIdx___impl(uint8_t v_x_275_){
_start:
{
lean_object* v___x_276_; lean_object* v___x_277_; 
v___x_276_ = lean_box(v_x_275_);
v___x_277_ = lean_obj_tag_nat(v___x_276_);
lean_dec(v___x_276_);
return v___x_277_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorIdx___impl___boxed(lean_object* v_x_278_){
_start:
{
uint8_t v_x_4__boxed_279_; lean_object* v_res_280_; 
v_x_4__boxed_279_ = lean_unbox(v_x_278_);
v_res_280_ = l_Lean_SQLite_ColumnType_ctorIdx___impl(v_x_4__boxed_279_);
return v_res_280_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorElim___redArg(lean_object* v_k_281_){
_start:
{
lean_inc(v_k_281_);
return v_k_281_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorElim___redArg___boxed(lean_object* v_k_282_){
_start:
{
lean_object* v_res_283_; 
v_res_283_ = l_Lean_SQLite_ColumnType_ctorElim___redArg(v_k_282_);
lean_dec(v_k_282_);
return v_res_283_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorElim(lean_object* v_motive_284_, lean_object* v_ctorIdx_285_, uint8_t v_t_286_, lean_object* v_h_287_, lean_object* v_k_288_){
_start:
{
lean_inc(v_k_288_);
return v_k_288_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_ctorElim___boxed(lean_object* v_motive_289_, lean_object* v_ctorIdx_290_, lean_object* v_t_291_, lean_object* v_h_292_, lean_object* v_k_293_){
_start:
{
uint8_t v_t_boxed_294_; lean_object* v_res_295_; 
v_t_boxed_294_ = lean_unbox(v_t_291_);
v_res_295_ = l_Lean_SQLite_ColumnType_ctorElim(v_motive_289_, v_ctorIdx_290_, v_t_boxed_294_, v_h_292_, v_k_293_);
lean_dec(v_k_293_);
lean_dec(v_ctorIdx_290_);
return v_res_295_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_integer_elim___redArg(lean_object* v_integer_296_){
_start:
{
lean_inc(v_integer_296_);
return v_integer_296_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_integer_elim___redArg___boxed(lean_object* v_integer_297_){
_start:
{
lean_object* v_res_298_; 
v_res_298_ = l_Lean_SQLite_ColumnType_integer_elim___redArg(v_integer_297_);
lean_dec(v_integer_297_);
return v_res_298_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_integer_elim(lean_object* v_motive_299_, uint8_t v_t_300_, lean_object* v_h_301_, lean_object* v_integer_302_){
_start:
{
lean_inc(v_integer_302_);
return v_integer_302_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_integer_elim___boxed(lean_object* v_motive_303_, lean_object* v_t_304_, lean_object* v_h_305_, lean_object* v_integer_306_){
_start:
{
uint8_t v_t_boxed_307_; lean_object* v_res_308_; 
v_t_boxed_307_ = lean_unbox(v_t_304_);
v_res_308_ = l_Lean_SQLite_ColumnType_integer_elim(v_motive_303_, v_t_boxed_307_, v_h_305_, v_integer_306_);
lean_dec(v_integer_306_);
return v_res_308_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_float_elim___redArg(lean_object* v_float_309_){
_start:
{
lean_inc(v_float_309_);
return v_float_309_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_float_elim___redArg___boxed(lean_object* v_float_310_){
_start:
{
lean_object* v_res_311_; 
v_res_311_ = l_Lean_SQLite_ColumnType_float_elim___redArg(v_float_310_);
lean_dec(v_float_310_);
return v_res_311_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_float_elim(lean_object* v_motive_312_, uint8_t v_t_313_, lean_object* v_h_314_, lean_object* v_float_315_){
_start:
{
lean_inc(v_float_315_);
return v_float_315_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_float_elim___boxed(lean_object* v_motive_316_, lean_object* v_t_317_, lean_object* v_h_318_, lean_object* v_float_319_){
_start:
{
uint8_t v_t_boxed_320_; lean_object* v_res_321_; 
v_t_boxed_320_ = lean_unbox(v_t_317_);
v_res_321_ = l_Lean_SQLite_ColumnType_float_elim(v_motive_316_, v_t_boxed_320_, v_h_318_, v_float_319_);
lean_dec(v_float_319_);
return v_res_321_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_text_elim___redArg(lean_object* v_text_322_){
_start:
{
lean_inc(v_text_322_);
return v_text_322_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_text_elim___redArg___boxed(lean_object* v_text_323_){
_start:
{
lean_object* v_res_324_; 
v_res_324_ = l_Lean_SQLite_ColumnType_text_elim___redArg(v_text_323_);
lean_dec(v_text_323_);
return v_res_324_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_text_elim(lean_object* v_motive_325_, uint8_t v_t_326_, lean_object* v_h_327_, lean_object* v_text_328_){
_start:
{
lean_inc(v_text_328_);
return v_text_328_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_text_elim___boxed(lean_object* v_motive_329_, lean_object* v_t_330_, lean_object* v_h_331_, lean_object* v_text_332_){
_start:
{
uint8_t v_t_boxed_333_; lean_object* v_res_334_; 
v_t_boxed_333_ = lean_unbox(v_t_330_);
v_res_334_ = l_Lean_SQLite_ColumnType_text_elim(v_motive_329_, v_t_boxed_333_, v_h_331_, v_text_332_);
lean_dec(v_text_332_);
return v_res_334_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_blob_elim___redArg(lean_object* v_blob_335_){
_start:
{
lean_inc(v_blob_335_);
return v_blob_335_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_blob_elim___redArg___boxed(lean_object* v_blob_336_){
_start:
{
lean_object* v_res_337_; 
v_res_337_ = l_Lean_SQLite_ColumnType_blob_elim___redArg(v_blob_336_);
lean_dec(v_blob_336_);
return v_res_337_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_blob_elim(lean_object* v_motive_338_, uint8_t v_t_339_, lean_object* v_h_340_, lean_object* v_blob_341_){
_start:
{
lean_inc(v_blob_341_);
return v_blob_341_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_blob_elim___boxed(lean_object* v_motive_342_, lean_object* v_t_343_, lean_object* v_h_344_, lean_object* v_blob_345_){
_start:
{
uint8_t v_t_boxed_346_; lean_object* v_res_347_; 
v_t_boxed_346_ = lean_unbox(v_t_343_);
v_res_347_ = l_Lean_SQLite_ColumnType_blob_elim(v_motive_342_, v_t_boxed_346_, v_h_344_, v_blob_345_);
lean_dec(v_blob_345_);
return v_res_347_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_null_elim___redArg(lean_object* v_null_348_){
_start:
{
lean_inc(v_null_348_);
return v_null_348_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_null_elim___redArg___boxed(lean_object* v_null_349_){
_start:
{
lean_object* v_res_350_; 
v_res_350_ = l_Lean_SQLite_ColumnType_null_elim___redArg(v_null_349_);
lean_dec(v_null_349_);
return v_res_350_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_null_elim(lean_object* v_motive_351_, uint8_t v_t_352_, lean_object* v_h_353_, lean_object* v_null_354_){
_start:
{
lean_inc(v_null_354_);
return v_null_354_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_ColumnType_null_elim___boxed(lean_object* v_motive_355_, lean_object* v_t_356_, lean_object* v_h_357_, lean_object* v_null_358_){
_start:
{
uint8_t v_t_boxed_359_; lean_object* v_res_360_; 
v_t_boxed_359_ = lean_unbox(v_t_356_);
v_res_360_ = l_Lean_SQLite_ColumnType_null_elim(v_motive_355_, v_t_boxed_359_, v_h_357_, v_null_358_);
lean_dec(v_null_358_);
return v_res_360_;
}
}
static uint8_t _init_l_Lean_SQLite_instInhabitedColumnType_default(void){
_start:
{
uint8_t v___x_361_; 
v___x_361_ = 0;
return v___x_361_;
}
}
static uint8_t _init_l_Lean_SQLite_instInhabitedColumnType(void){
_start:
{
uint8_t v___x_362_; 
v___x_362_ = 0;
return v___x_362_;
}
}
LEAN_EXPORT uint8_t l_Lean_SQLite_instBEqColumnType_beq(uint8_t v_x_363_, uint8_t v_y_364_){
_start:
{
lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; uint8_t v___x_369_; 
v___x_365_ = lean_box(v_x_363_);
v___x_366_ = lean_obj_tag_nat(v___x_365_);
lean_dec(v___x_365_);
v___x_367_ = lean_box(v_y_364_);
v___x_368_ = lean_obj_tag_nat(v___x_367_);
lean_dec(v___x_367_);
v___x_369_ = lean_nat_dec_eq(v___x_366_, v___x_368_);
return v___x_369_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instBEqColumnType_beq___boxed(lean_object* v_x_370_, lean_object* v_y_371_){
_start:
{
uint8_t v_x_24__boxed_372_; uint8_t v_y_25__boxed_373_; uint8_t v_res_374_; lean_object* v_r_375_; 
v_x_24__boxed_372_ = lean_unbox(v_x_370_);
v_y_25__boxed_373_ = lean_unbox(v_y_371_);
v_res_374_ = l_Lean_SQLite_instBEqColumnType_beq(v_x_24__boxed_372_, v_y_25__boxed_373_);
v_r_375_ = lean_box(v_res_374_);
return v_r_375_;
}
}
static lean_object* _init_l_Lean_SQLite_instReprColumnType_repr___closed__10(void){
_start:
{
lean_object* v___x_393_; lean_object* v___x_394_; 
v___x_393_ = lean_unsigned_to_nat(2u);
v___x_394_ = lean_nat_to_int(v___x_393_);
return v___x_394_;
}
}
static lean_object* _init_l_Lean_SQLite_instReprColumnType_repr___closed__11(void){
_start:
{
lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_395_ = lean_unsigned_to_nat(1u);
v___x_396_ = lean_nat_to_int(v___x_395_);
return v___x_396_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instReprColumnType_repr(uint8_t v_x_397_, lean_object* v_prec_398_){
_start:
{
lean_object* v___y_400_; lean_object* v___y_407_; lean_object* v___y_414_; lean_object* v___y_421_; lean_object* v___y_428_; 
switch(v_x_397_)
{
case 0:
{
lean_object* v___x_434_; uint8_t v___x_435_; 
v___x_434_ = lean_unsigned_to_nat(1024u);
v___x_435_ = lean_nat_dec_le(v___x_434_, v_prec_398_);
if (v___x_435_ == 0)
{
lean_object* v___x_436_; 
v___x_436_ = lean_obj_once(&l_Lean_SQLite_instReprColumnType_repr___closed__10, &l_Lean_SQLite_instReprColumnType_repr___closed__10_once, _init_l_Lean_SQLite_instReprColumnType_repr___closed__10);
v___y_400_ = v___x_436_;
goto v___jp_399_;
}
else
{
lean_object* v___x_437_; 
v___x_437_ = lean_obj_once(&l_Lean_SQLite_instReprColumnType_repr___closed__11, &l_Lean_SQLite_instReprColumnType_repr___closed__11_once, _init_l_Lean_SQLite_instReprColumnType_repr___closed__11);
v___y_400_ = v___x_437_;
goto v___jp_399_;
}
}
case 1:
{
lean_object* v___x_438_; uint8_t v___x_439_; 
v___x_438_ = lean_unsigned_to_nat(1024u);
v___x_439_ = lean_nat_dec_le(v___x_438_, v_prec_398_);
if (v___x_439_ == 0)
{
lean_object* v___x_440_; 
v___x_440_ = lean_obj_once(&l_Lean_SQLite_instReprColumnType_repr___closed__10, &l_Lean_SQLite_instReprColumnType_repr___closed__10_once, _init_l_Lean_SQLite_instReprColumnType_repr___closed__10);
v___y_407_ = v___x_440_;
goto v___jp_406_;
}
else
{
lean_object* v___x_441_; 
v___x_441_ = lean_obj_once(&l_Lean_SQLite_instReprColumnType_repr___closed__11, &l_Lean_SQLite_instReprColumnType_repr___closed__11_once, _init_l_Lean_SQLite_instReprColumnType_repr___closed__11);
v___y_407_ = v___x_441_;
goto v___jp_406_;
}
}
case 2:
{
lean_object* v___x_442_; uint8_t v___x_443_; 
v___x_442_ = lean_unsigned_to_nat(1024u);
v___x_443_ = lean_nat_dec_le(v___x_442_, v_prec_398_);
if (v___x_443_ == 0)
{
lean_object* v___x_444_; 
v___x_444_ = lean_obj_once(&l_Lean_SQLite_instReprColumnType_repr___closed__10, &l_Lean_SQLite_instReprColumnType_repr___closed__10_once, _init_l_Lean_SQLite_instReprColumnType_repr___closed__10);
v___y_414_ = v___x_444_;
goto v___jp_413_;
}
else
{
lean_object* v___x_445_; 
v___x_445_ = lean_obj_once(&l_Lean_SQLite_instReprColumnType_repr___closed__11, &l_Lean_SQLite_instReprColumnType_repr___closed__11_once, _init_l_Lean_SQLite_instReprColumnType_repr___closed__11);
v___y_414_ = v___x_445_;
goto v___jp_413_;
}
}
case 3:
{
lean_object* v___x_446_; uint8_t v___x_447_; 
v___x_446_ = lean_unsigned_to_nat(1024u);
v___x_447_ = lean_nat_dec_le(v___x_446_, v_prec_398_);
if (v___x_447_ == 0)
{
lean_object* v___x_448_; 
v___x_448_ = lean_obj_once(&l_Lean_SQLite_instReprColumnType_repr___closed__10, &l_Lean_SQLite_instReprColumnType_repr___closed__10_once, _init_l_Lean_SQLite_instReprColumnType_repr___closed__10);
v___y_421_ = v___x_448_;
goto v___jp_420_;
}
else
{
lean_object* v___x_449_; 
v___x_449_ = lean_obj_once(&l_Lean_SQLite_instReprColumnType_repr___closed__11, &l_Lean_SQLite_instReprColumnType_repr___closed__11_once, _init_l_Lean_SQLite_instReprColumnType_repr___closed__11);
v___y_421_ = v___x_449_;
goto v___jp_420_;
}
}
default: 
{
lean_object* v___x_450_; uint8_t v___x_451_; 
v___x_450_ = lean_unsigned_to_nat(1024u);
v___x_451_ = lean_nat_dec_le(v___x_450_, v_prec_398_);
if (v___x_451_ == 0)
{
lean_object* v___x_452_; 
v___x_452_ = lean_obj_once(&l_Lean_SQLite_instReprColumnType_repr___closed__10, &l_Lean_SQLite_instReprColumnType_repr___closed__10_once, _init_l_Lean_SQLite_instReprColumnType_repr___closed__10);
v___y_428_ = v___x_452_;
goto v___jp_427_;
}
else
{
lean_object* v___x_453_; 
v___x_453_ = lean_obj_once(&l_Lean_SQLite_instReprColumnType_repr___closed__11, &l_Lean_SQLite_instReprColumnType_repr___closed__11_once, _init_l_Lean_SQLite_instReprColumnType_repr___closed__11);
v___y_428_ = v___x_453_;
goto v___jp_427_;
}
}
}
v___jp_399_:
{
lean_object* v___x_401_; lean_object* v___x_402_; uint8_t v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; 
v___x_401_ = ((lean_object*)(l_Lean_SQLite_instReprColumnType_repr___closed__1));
lean_inc(v___y_400_);
v___x_402_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_402_, 0, v___y_400_);
lean_ctor_set(v___x_402_, 1, v___x_401_);
v___x_403_ = 0;
v___x_404_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_404_, 0, v___x_402_);
lean_ctor_set_uint8(v___x_404_, sizeof(void*)*1, v___x_403_);
v___x_405_ = l_Repr_addAppParen(v___x_404_, v_prec_398_);
return v___x_405_;
}
v___jp_406_:
{
lean_object* v___x_408_; lean_object* v___x_409_; uint8_t v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; 
v___x_408_ = ((lean_object*)(l_Lean_SQLite_instReprColumnType_repr___closed__3));
lean_inc(v___y_407_);
v___x_409_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_409_, 0, v___y_407_);
lean_ctor_set(v___x_409_, 1, v___x_408_);
v___x_410_ = 0;
v___x_411_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_411_, 0, v___x_409_);
lean_ctor_set_uint8(v___x_411_, sizeof(void*)*1, v___x_410_);
v___x_412_ = l_Repr_addAppParen(v___x_411_, v_prec_398_);
return v___x_412_;
}
v___jp_413_:
{
lean_object* v___x_415_; lean_object* v___x_416_; uint8_t v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; 
v___x_415_ = ((lean_object*)(l_Lean_SQLite_instReprColumnType_repr___closed__5));
lean_inc(v___y_414_);
v___x_416_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_416_, 0, v___y_414_);
lean_ctor_set(v___x_416_, 1, v___x_415_);
v___x_417_ = 0;
v___x_418_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_418_, 0, v___x_416_);
lean_ctor_set_uint8(v___x_418_, sizeof(void*)*1, v___x_417_);
v___x_419_ = l_Repr_addAppParen(v___x_418_, v_prec_398_);
return v___x_419_;
}
v___jp_420_:
{
lean_object* v___x_422_; lean_object* v___x_423_; uint8_t v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; 
v___x_422_ = ((lean_object*)(l_Lean_SQLite_instReprColumnType_repr___closed__7));
lean_inc(v___y_421_);
v___x_423_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_423_, 0, v___y_421_);
lean_ctor_set(v___x_423_, 1, v___x_422_);
v___x_424_ = 0;
v___x_425_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_425_, 0, v___x_423_);
lean_ctor_set_uint8(v___x_425_, sizeof(void*)*1, v___x_424_);
v___x_426_ = l_Repr_addAppParen(v___x_425_, v_prec_398_);
return v___x_426_;
}
v___jp_427_:
{
lean_object* v___x_429_; lean_object* v___x_430_; uint8_t v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_429_ = ((lean_object*)(l_Lean_SQLite_instReprColumnType_repr___closed__9));
lean_inc(v___y_428_);
v___x_430_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_430_, 0, v___y_428_);
lean_ctor_set(v___x_430_, 1, v___x_429_);
v___x_431_ = 0;
v___x_432_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_432_, 0, v___x_430_);
lean_ctor_set_uint8(v___x_432_, sizeof(void*)*1, v___x_431_);
v___x_433_ = l_Repr_addAppParen(v___x_432_, v_prec_398_);
return v___x_433_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instReprColumnType_repr___boxed(lean_object* v_x_454_, lean_object* v_prec_455_){
_start:
{
uint8_t v_x_279__boxed_456_; lean_object* v_res_457_; 
v_x_279__boxed_456_ = lean_unbox(v_x_454_);
v_res_457_ = l_Lean_SQLite_instReprColumnType_repr(v_x_279__boxed_456_, v_prec_455_);
lean_dec(v_prec_455_);
return v_res_457_;
}
}
LEAN_EXPORT uint8_t l_Lean_SQLite_Statement_columnType(lean_object* v_stmt_460_, uint32_t v_idx_461_){
_start:
{
uint8_t v___x_463_; uint8_t v___x_464_; uint8_t v___x_465_; 
v___x_463_ = lean_sqlite_column_type(v_stmt_460_, v_idx_461_);
v___x_464_ = 1;
v___x_465_ = lean_uint8_dec_eq(v___x_463_, v___x_464_);
if (v___x_465_ == 0)
{
uint8_t v___x_466_; uint8_t v___x_467_; 
v___x_466_ = 2;
v___x_467_ = lean_uint8_dec_eq(v___x_463_, v___x_466_);
if (v___x_467_ == 0)
{
uint8_t v___x_468_; uint8_t v___x_469_; 
v___x_468_ = 3;
v___x_469_ = lean_uint8_dec_eq(v___x_463_, v___x_468_);
if (v___x_469_ == 0)
{
uint8_t v___x_470_; uint8_t v___x_471_; 
v___x_470_ = 4;
v___x_471_ = lean_uint8_dec_eq(v___x_463_, v___x_470_);
if (v___x_471_ == 0)
{
uint8_t v___x_472_; 
v___x_472_ = 4;
return v___x_472_;
}
else
{
uint8_t v___x_473_; 
v___x_473_ = 3;
return v___x_473_;
}
}
else
{
uint8_t v___x_474_; 
v___x_474_ = 2;
return v___x_474_;
}
}
else
{
uint8_t v___x_475_; 
v___x_475_ = 1;
return v___x_475_;
}
}
else
{
uint8_t v___x_476_; 
v___x_476_ = 0;
return v___x_476_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnType___boxed(lean_object* v_stmt_477_, lean_object* v_idx_478_, lean_object* v_a_479_){
_start:
{
uint32_t v_idx_boxed_480_; uint8_t v_res_481_; lean_object* v_r_482_; 
v_idx_boxed_480_ = lean_unbox_uint32(v_idx_478_);
lean_dec(v_idx_478_);
v_res_481_ = l_Lean_SQLite_Statement_columnType(v_stmt_477_, v_idx_boxed_480_);
lean_dec(v_stmt_477_);
v_r_482_ = lean_box(v_res_481_);
return v_r_482_;
}
}
LEAN_EXPORT uint8_t l_Lean_SQLite_Statement_columnIsNull(lean_object* v_stmt_483_, uint32_t v_idx_484_){
_start:
{
uint8_t v___x_486_; uint8_t v___x_487_; uint8_t v___x_488_; 
v___x_486_ = lean_sqlite_column_type(v_stmt_483_, v_idx_484_);
v___x_487_ = 5;
v___x_488_ = lean_uint8_dec_eq(v___x_486_, v___x_487_);
return v___x_488_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnIsNull___boxed(lean_object* v_stmt_489_, lean_object* v_idx_490_, lean_object* v_a_491_){
_start:
{
uint32_t v_idx_boxed_492_; uint8_t v_res_493_; lean_object* v_r_494_; 
v_idx_boxed_492_ = lean_unbox_uint32(v_idx_490_);
lean_dec(v_idx_490_);
v_res_493_ = l_Lean_SQLite_Statement_columnIsNull(v_stmt_489_, v_idx_boxed_492_);
lean_dec(v_stmt_489_);
v_r_494_ = lean_box(v_res_493_);
return v_r_494_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnInt64_x3f(lean_object* v_stmt_495_, uint32_t v_idx_496_){
_start:
{
uint8_t v___x_498_; 
v___x_498_ = l_Lean_SQLite_Statement_columnIsNull(v_stmt_495_, v_idx_496_);
if (v___x_498_ == 0)
{
uint64_t v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; 
v___x_499_ = lean_sqlite_column_int64(v_stmt_495_, v_idx_496_);
v___x_500_ = lean_box_uint64(v___x_499_);
v___x_501_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_501_, 0, v___x_500_);
return v___x_501_;
}
else
{
lean_object* v___x_502_; 
v___x_502_ = lean_box(0);
return v___x_502_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnInt64_x3f___boxed(lean_object* v_stmt_503_, lean_object* v_idx_504_, lean_object* v_a_505_){
_start:
{
uint32_t v_idx_boxed_506_; lean_object* v_res_507_; 
v_idx_boxed_506_ = lean_unbox_uint32(v_idx_504_);
lean_dec(v_idx_504_);
v_res_507_ = l_Lean_SQLite_Statement_columnInt64_x3f(v_stmt_503_, v_idx_boxed_506_);
lean_dec(v_stmt_503_);
return v_res_507_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnText_x3f(lean_object* v_stmt_508_, uint32_t v_idx_509_){
_start:
{
uint8_t v___x_511_; 
v___x_511_ = l_Lean_SQLite_Statement_columnIsNull(v_stmt_508_, v_idx_509_);
if (v___x_511_ == 0)
{
lean_object* v___x_512_; lean_object* v___x_513_; 
v___x_512_ = lean_sqlite_column_text(v_stmt_508_, v_idx_509_);
v___x_513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_513_, 0, v___x_512_);
return v___x_513_;
}
else
{
lean_object* v___x_514_; 
v___x_514_ = lean_box(0);
return v___x_514_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnText_x3f___boxed(lean_object* v_stmt_515_, lean_object* v_idx_516_, lean_object* v_a_517_){
_start:
{
uint32_t v_idx_boxed_518_; lean_object* v_res_519_; 
v_idx_boxed_518_ = lean_unbox_uint32(v_idx_516_);
lean_dec(v_idx_516_);
v_res_519_ = l_Lean_SQLite_Statement_columnText_x3f(v_stmt_515_, v_idx_boxed_518_);
lean_dec(v_stmt_515_);
return v_res_519_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnNat(lean_object* v_stmt_520_, uint32_t v_idx_521_){
_start:
{
uint64_t v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; 
v___x_523_ = lean_sqlite_column_int64(v_stmt_520_, v_idx_521_);
v___x_524_ = lean_int64_to_int_sint(v___x_523_);
v___x_525_ = l_Int_toNat(v___x_524_);
lean_dec(v___x_524_);
return v___x_525_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnNat___boxed(lean_object* v_stmt_526_, lean_object* v_idx_527_, lean_object* v_a_528_){
_start:
{
uint32_t v_idx_boxed_529_; lean_object* v_res_530_; 
v_idx_boxed_529_ = lean_unbox_uint32(v_idx_527_);
lean_dec(v_idx_527_);
v_res_530_ = l_Lean_SQLite_Statement_columnNat(v_stmt_526_, v_idx_boxed_529_);
lean_dec(v_stmt_526_);
return v_res_530_;
}
}
static uint64_t _init_l_Lean_SQLite_Statement_columnBool___closed__0(void){
_start:
{
lean_object* v___x_531_; uint64_t v___x_532_; 
v___x_531_ = lean_unsigned_to_nat(0u);
v___x_532_ = lean_int64_of_nat(v___x_531_);
return v___x_532_;
}
}
LEAN_EXPORT uint8_t l_Lean_SQLite_Statement_columnBool(lean_object* v_stmt_533_, uint32_t v_idx_534_){
_start:
{
uint64_t v___x_536_; uint64_t v___x_537_; uint8_t v___x_538_; 
v___x_536_ = lean_sqlite_column_int64(v_stmt_533_, v_idx_534_);
v___x_537_ = lean_uint64_once(&l_Lean_SQLite_Statement_columnBool___closed__0, &l_Lean_SQLite_Statement_columnBool___closed__0_once, _init_l_Lean_SQLite_Statement_columnBool___closed__0);
v___x_538_ = lean_int64_dec_eq(v___x_536_, v___x_537_);
if (v___x_538_ == 0)
{
uint8_t v___x_539_; 
v___x_539_ = 1;
return v___x_539_;
}
else
{
uint8_t v___x_540_; 
v___x_540_ = 0;
return v___x_540_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_columnBool___boxed(lean_object* v_stmt_541_, lean_object* v_idx_542_, lean_object* v_a_543_){
_start:
{
uint32_t v_idx_boxed_544_; uint8_t v_res_545_; lean_object* v_r_546_; 
v_idx_boxed_544_ = lean_unbox_uint32(v_idx_542_);
lean_dec(v_idx_542_);
v_res_545_ = l_Lean_SQLite_Statement_columnBool(v_stmt_541_, v_idx_boxed_544_);
lean_dec(v_stmt_541_);
v_r_546_ = lean_box(v_res_545_);
return v_r_546_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instResultColumnOption___redArg___lam__0(lean_object* v_inst_559_, lean_object* v_stmt_560_, uint32_t v_idx_561_){
_start:
{
uint8_t v___x_563_; 
v___x_563_ = l_Lean_SQLite_Statement_columnIsNull(v_stmt_560_, v_idx_561_);
if (v___x_563_ == 0)
{
lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; 
v___x_564_ = lean_box_uint32(v_idx_561_);
v___x_565_ = lean_apply_3(v_inst_559_, v_stmt_560_, v___x_564_, lean_box(0));
v___x_566_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_566_, 0, v___x_565_);
return v___x_566_;
}
else
{
lean_object* v___x_567_; 
lean_dec(v_stmt_560_);
lean_dec_ref(v_inst_559_);
v___x_567_ = lean_box(0);
return v___x_567_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instResultColumnOption___redArg___lam__0___boxed(lean_object* v_inst_568_, lean_object* v_stmt_569_, lean_object* v_idx_570_, lean_object* v___y_571_){
_start:
{
uint32_t v_idx_boxed_572_; lean_object* v_res_573_; 
v_idx_boxed_572_ = lean_unbox_uint32(v_idx_570_);
lean_dec(v_idx_570_);
v_res_573_ = l_Lean_SQLite_instResultColumnOption___redArg___lam__0(v_inst_568_, v_stmt_569_, v_idx_boxed_572_);
return v_res_573_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instResultColumnOption___redArg(lean_object* v_inst_574_){
_start:
{
lean_object* v___f_575_; 
v___f_575_ = lean_alloc_closure((void*)(l_Lean_SQLite_instResultColumnOption___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_575_, 0, v_inst_574_);
return v___f_575_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instResultColumnOption(lean_object* v_00_u03b1_576_, lean_object* v_inst_577_){
_start:
{
lean_object* v___f_578_; 
v___f_578_ = lean_alloc_closure((void*)(l_Lean_SQLite_instResultColumnOption___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_578_, 0, v_inst_577_);
return v___f_578_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowOfResultColumn___redArg(lean_object* v_inst_579_){
_start:
{
lean_object* v___x_580_; lean_object* v___x_581_; 
v___x_580_ = lean_unsigned_to_nat(1u);
v___x_581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_581_, 0, v___x_580_);
lean_ctor_set(v___x_581_, 1, v_inst_579_);
return v___x_581_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowOfResultColumn(lean_object* v_00_u03b1_582_, lean_object* v_inst_583_){
_start:
{
lean_object* v___x_584_; 
v___x_584_ = l_Lean_SQLite_instRowOfResultColumn___redArg(v_inst_583_);
return v___x_584_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowProd___redArg___lam__0(lean_object* v_read_585_, lean_object* v_width_586_, lean_object* v_read_587_, lean_object* v_stmt_588_, uint32_t v_idx_589_){
_start:
{
lean_object* v___x_591_; lean_object* v___x_592_; uint32_t v___x_593_; uint32_t v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; 
v___x_591_ = lean_box_uint32(v_idx_589_);
lean_inc(v_stmt_588_);
v___x_592_ = lean_apply_3(v_read_585_, v_stmt_588_, v___x_591_, lean_box(0));
v___x_593_ = lean_uint32_of_nat(v_width_586_);
v___x_594_ = lean_uint32_add(v_idx_589_, v___x_593_);
v___x_595_ = lean_box_uint32(v___x_594_);
v___x_596_ = lean_apply_3(v_read_587_, v_stmt_588_, v___x_595_, lean_box(0));
v___x_597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_597_, 0, v___x_592_);
lean_ctor_set(v___x_597_, 1, v___x_596_);
return v___x_597_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowProd___redArg___lam__0___boxed(lean_object* v_read_598_, lean_object* v_width_599_, lean_object* v_read_600_, lean_object* v_stmt_601_, lean_object* v_idx_602_, lean_object* v___y_603_){
_start:
{
uint32_t v_idx_boxed_604_; lean_object* v_res_605_; 
v_idx_boxed_604_ = lean_unbox_uint32(v_idx_602_);
lean_dec(v_idx_602_);
v_res_605_ = l_Lean_SQLite_instRowProd___redArg___lam__0(v_read_598_, v_width_599_, v_read_600_, v_stmt_601_, v_idx_boxed_604_);
lean_dec(v_width_599_);
return v_res_605_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowProd___redArg(lean_object* v_inst_606_, lean_object* v_inst_607_){
_start:
{
lean_object* v_width_608_; lean_object* v_read_609_; lean_object* v_width_610_; lean_object* v_read_611_; lean_object* v___x_613_; uint8_t v_isShared_614_; uint8_t v_isSharedCheck_620_; 
v_width_608_ = lean_ctor_get(v_inst_606_, 0);
lean_inc(v_width_608_);
v_read_609_ = lean_ctor_get(v_inst_606_, 1);
lean_inc_ref(v_read_609_);
lean_dec_ref(v_inst_606_);
v_width_610_ = lean_ctor_get(v_inst_607_, 0);
v_read_611_ = lean_ctor_get(v_inst_607_, 1);
v_isSharedCheck_620_ = !lean_is_exclusive(v_inst_607_);
if (v_isSharedCheck_620_ == 0)
{
v___x_613_ = v_inst_607_;
v_isShared_614_ = v_isSharedCheck_620_;
goto v_resetjp_612_;
}
else
{
lean_inc(v_read_611_);
lean_inc(v_width_610_);
lean_dec(v_inst_607_);
v___x_613_ = lean_box(0);
v_isShared_614_ = v_isSharedCheck_620_;
goto v_resetjp_612_;
}
v_resetjp_612_:
{
lean_object* v___f_615_; lean_object* v___x_616_; lean_object* v___x_618_; 
lean_inc(v_width_608_);
v___f_615_ = lean_alloc_closure((void*)(l_Lean_SQLite_instRowProd___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_615_, 0, v_read_609_);
lean_closure_set(v___f_615_, 1, v_width_608_);
lean_closure_set(v___f_615_, 2, v_read_611_);
v___x_616_ = lean_nat_add(v_width_608_, v_width_610_);
lean_dec(v_width_610_);
lean_dec(v_width_608_);
if (v_isShared_614_ == 0)
{
lean_ctor_set(v___x_613_, 1, v___f_615_);
lean_ctor_set(v___x_613_, 0, v___x_616_);
v___x_618_ = v___x_613_;
goto v_reusejp_617_;
}
else
{
lean_object* v_reuseFailAlloc_619_; 
v_reuseFailAlloc_619_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_619_, 0, v___x_616_);
lean_ctor_set(v_reuseFailAlloc_619_, 1, v___f_615_);
v___x_618_ = v_reuseFailAlloc_619_;
goto v_reusejp_617_;
}
v_reusejp_617_:
{
return v___x_618_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instRowProd(lean_object* v_00_u03b1_621_, lean_object* v_00_u03b2_622_, lean_object* v_inst_623_, lean_object* v_inst_624_){
_start:
{
lean_object* v___x_625_; 
v___x_625_ = l_Lean_SQLite_instRowProd___redArg(v_inst_623_, v_inst_624_);
return v___x_625_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_row___redArg(lean_object* v_stmt_626_, lean_object* v_inst_627_, uint32_t v_first_628_){
_start:
{
lean_object* v_read_630_; lean_object* v___x_631_; lean_object* v___x_632_; 
v_read_630_ = lean_ctor_get(v_inst_627_, 1);
lean_inc_ref(v_read_630_);
lean_dec_ref(v_inst_627_);
v___x_631_ = lean_box_uint32(v_first_628_);
v___x_632_ = lean_apply_3(v_read_630_, v_stmt_626_, v___x_631_, lean_box(0));
return v___x_632_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_row___redArg___boxed(lean_object* v_stmt_633_, lean_object* v_inst_634_, lean_object* v_first_635_, lean_object* v_a_636_){
_start:
{
uint32_t v_first_boxed_637_; lean_object* v_res_638_; 
v_first_boxed_637_ = lean_unbox_uint32(v_first_635_);
lean_dec(v_first_635_);
v_res_638_ = l_Lean_SQLite_Statement_row___redArg(v_stmt_633_, v_inst_634_, v_first_boxed_637_);
return v_res_638_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_row(lean_object* v_stmt_639_, lean_object* v_00_u03b1_640_, lean_object* v_inst_641_, uint32_t v_first_642_){
_start:
{
lean_object* v_read_644_; lean_object* v___x_645_; lean_object* v___x_646_; 
v_read_644_ = lean_ctor_get(v_inst_641_, 1);
lean_inc_ref(v_read_644_);
lean_dec_ref(v_inst_641_);
v___x_645_ = lean_box_uint32(v_first_642_);
v___x_646_ = lean_apply_3(v_read_644_, v_stmt_639_, v___x_645_, lean_box(0));
return v___x_646_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_row___boxed(lean_object* v_stmt_647_, lean_object* v_00_u03b1_648_, lean_object* v_inst_649_, lean_object* v_first_650_, lean_object* v_a_651_){
_start:
{
uint32_t v_first_boxed_652_; lean_object* v_res_653_; 
v_first_boxed_652_ = lean_unbox_uint32(v_first_650_);
lean_dec(v_first_650_);
v_res_653_ = l_Lean_SQLite_Statement_row(v_stmt_647_, v_00_u03b1_648_, v_inst_649_, v_first_boxed_652_);
return v_res_653_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ctorIdx___impl(lean_object* v_x_654_){
_start:
{
lean_object* v___x_655_; 
v___x_655_ = lean_obj_tag_nat(v_x_654_);
return v___x_655_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ctorIdx___impl___boxed(lean_object* v_x_656_){
_start:
{
lean_object* v_res_657_; 
v_res_657_ = l_Lean_SQLite_Value_ctorIdx___impl(v_x_656_);
lean_dec(v_x_656_);
return v_res_657_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ctorElim___redArg(lean_object* v_t_658_, lean_object* v_k_659_){
_start:
{
switch(lean_obj_tag(v_t_658_))
{
case 0:
{
return v_k_659_;
}
case 1:
{
uint64_t v_v_660_; lean_object* v___x_661_; lean_object* v___x_662_; 
v_v_660_ = lean_ctor_get_uint64(v_t_658_, 0);
lean_dec_ref_known(v_t_658_, 0);
v___x_661_ = lean_box_uint64(v_v_660_);
v___x_662_ = lean_apply_1(v_k_659_, v___x_661_);
return v___x_662_;
}
case 2:
{
double v_v_663_; lean_object* v___x_664_; lean_object* v___x_665_; 
v_v_663_ = lean_ctor_get_float(v_t_658_, 0);
lean_dec_ref_known(v_t_658_, 0);
v___x_664_ = lean_box_float(v_v_663_);
v___x_665_ = lean_apply_1(v_k_659_, v___x_664_);
return v___x_665_;
}
default: 
{
lean_object* v_v_666_; lean_object* v___x_667_; 
v_v_666_ = lean_ctor_get(v_t_658_, 0);
lean_inc_ref(v_v_666_);
lean_dec(v_t_658_);
v___x_667_ = lean_apply_1(v_k_659_, v_v_666_);
return v___x_667_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ctorElim(lean_object* v_motive_668_, lean_object* v_ctorIdx_669_, lean_object* v_t_670_, lean_object* v_h_671_, lean_object* v_k_672_){
_start:
{
lean_object* v___x_673_; 
v___x_673_ = l_Lean_SQLite_Value_ctorElim___redArg(v_t_670_, v_k_672_);
return v___x_673_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ctorElim___boxed(lean_object* v_motive_674_, lean_object* v_ctorIdx_675_, lean_object* v_t_676_, lean_object* v_h_677_, lean_object* v_k_678_){
_start:
{
lean_object* v_res_679_; 
v_res_679_ = l_Lean_SQLite_Value_ctorElim(v_motive_674_, v_ctorIdx_675_, v_t_676_, v_h_677_, v_k_678_);
lean_dec(v_ctorIdx_675_);
return v_res_679_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_null_elim___redArg(lean_object* v_t_680_, lean_object* v_null_681_){
_start:
{
lean_object* v___x_682_; 
v___x_682_ = l_Lean_SQLite_Value_ctorElim___redArg(v_t_680_, v_null_681_);
return v___x_682_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_null_elim(lean_object* v_motive_683_, lean_object* v_t_684_, lean_object* v_h_685_, lean_object* v_null_686_){
_start:
{
lean_object* v___x_687_; 
v___x_687_ = l_Lean_SQLite_Value_ctorElim___redArg(v_t_684_, v_null_686_);
return v___x_687_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_int_elim___redArg(lean_object* v_t_688_, lean_object* v_int_689_){
_start:
{
lean_object* v___x_690_; 
v___x_690_ = l_Lean_SQLite_Value_ctorElim___redArg(v_t_688_, v_int_689_);
return v___x_690_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_int_elim(lean_object* v_motive_691_, lean_object* v_t_692_, lean_object* v_h_693_, lean_object* v_int_694_){
_start:
{
lean_object* v___x_695_; 
v___x_695_ = l_Lean_SQLite_Value_ctorElim___redArg(v_t_692_, v_int_694_);
return v___x_695_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_float_elim___redArg(lean_object* v_t_696_, lean_object* v_float_697_){
_start:
{
lean_object* v___x_698_; 
v___x_698_ = l_Lean_SQLite_Value_ctorElim___redArg(v_t_696_, v_float_697_);
return v___x_698_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_float_elim(lean_object* v_motive_699_, lean_object* v_t_700_, lean_object* v_h_701_, lean_object* v_float_702_){
_start:
{
lean_object* v___x_703_; 
v___x_703_ = l_Lean_SQLite_Value_ctorElim___redArg(v_t_700_, v_float_702_);
return v___x_703_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_text_elim___redArg(lean_object* v_t_704_, lean_object* v_text_705_){
_start:
{
lean_object* v___x_706_; 
v___x_706_ = l_Lean_SQLite_Value_ctorElim___redArg(v_t_704_, v_text_705_);
return v___x_706_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_text_elim(lean_object* v_motive_707_, lean_object* v_t_708_, lean_object* v_h_709_, lean_object* v_text_710_){
_start:
{
lean_object* v___x_711_; 
v___x_711_ = l_Lean_SQLite_Value_ctorElim___redArg(v_t_708_, v_text_710_);
return v___x_711_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_blob_elim___redArg(lean_object* v_t_712_, lean_object* v_blob_713_){
_start:
{
lean_object* v___x_714_; 
v___x_714_ = l_Lean_SQLite_Value_ctorElim___redArg(v_t_712_, v_blob_713_);
return v___x_714_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_blob_elim(lean_object* v_motive_715_, lean_object* v_t_716_, lean_object* v_h_717_, lean_object* v_blob_718_){
_start:
{
lean_object* v___x_719_; 
v___x_719_ = l_Lean_SQLite_Value_ctorElim___redArg(v_t_716_, v_blob_718_);
return v___x_719_;
}
}
static lean_object* _init_l_Lean_SQLite_instInhabitedValue_default(void){
_start:
{
lean_object* v___x_720_; 
v___x_720_ = lean_box(0);
return v___x_720_;
}
}
static lean_object* _init_l_Lean_SQLite_instInhabitedValue(void){
_start:
{
lean_object* v___x_721_; 
v___x_721_ = lean_box(0);
return v___x_721_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instCoeStringValue___lam__0(lean_object* v_v_722_){
_start:
{
lean_object* v___x_723_; 
v___x_723_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_723_, 0, v_v_722_);
return v___x_723_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instCoeInt64Value___lam__0(uint64_t v_v_726_){
_start:
{
lean_object* v___x_727_; 
v___x_727_ = lean_alloc_ctor(1, 0, 8);
lean_ctor_set_uint64(v___x_727_, 0, v_v_726_);
return v___x_727_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_instCoeInt64Value___lam__0___boxed(lean_object* v_v_728_){
_start:
{
uint64_t v_v_boxed_729_; lean_object* v_res_730_; 
v_v_boxed_729_ = lean_unbox_uint64(v_v_728_);
lean_dec_ref(v_v_728_);
v_res_730_ = l_Lean_SQLite_instCoeInt64Value___lam__0(v_v_boxed_729_);
return v_res_730_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofNat(lean_object* v_n_733_){
_start:
{
uint64_t v___x_734_; lean_object* v___x_735_; 
v___x_734_ = lean_int64_of_nat(v_n_733_);
v___x_735_ = lean_alloc_ctor(1, 0, 8);
lean_ctor_set_uint64(v___x_735_, 0, v___x_734_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofNat___boxed(lean_object* v_n_736_){
_start:
{
lean_object* v_res_737_; 
v_res_737_ = l_Lean_SQLite_Value_ofNat(v_n_736_);
lean_dec(v_n_736_);
return v_res_737_;
}
}
static lean_object* _init_l_Lean_SQLite_Value_ofBool___closed__0(void){
_start:
{
uint64_t v___x_738_; lean_object* v___x_739_; 
v___x_738_ = lean_uint64_once(&l_Lean_SQLite_Statement_columnBool___closed__0, &l_Lean_SQLite_Statement_columnBool___closed__0_once, _init_l_Lean_SQLite_Statement_columnBool___closed__0);
v___x_739_ = lean_alloc_ctor(1, 0, 8);
lean_ctor_set_uint64(v___x_739_, 0, v___x_738_);
return v___x_739_;
}
}
static uint64_t _init_l_Lean_SQLite_Value_ofBool___closed__1(void){
_start:
{
lean_object* v___x_740_; uint64_t v___x_741_; 
v___x_740_ = lean_unsigned_to_nat(1u);
v___x_741_ = lean_int64_of_nat(v___x_740_);
return v___x_741_;
}
}
static lean_object* _init_l_Lean_SQLite_Value_ofBool___closed__2(void){
_start:
{
uint64_t v___x_742_; lean_object* v___x_743_; 
v___x_742_ = lean_uint64_once(&l_Lean_SQLite_Value_ofBool___closed__1, &l_Lean_SQLite_Value_ofBool___closed__1_once, _init_l_Lean_SQLite_Value_ofBool___closed__1);
v___x_743_ = lean_alloc_ctor(1, 0, 8);
lean_ctor_set_uint64(v___x_743_, 0, v___x_742_);
return v___x_743_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofBool(uint8_t v_b_744_){
_start:
{
if (v_b_744_ == 0)
{
lean_object* v___x_745_; 
v___x_745_ = lean_obj_once(&l_Lean_SQLite_Value_ofBool___closed__0, &l_Lean_SQLite_Value_ofBool___closed__0_once, _init_l_Lean_SQLite_Value_ofBool___closed__0);
return v___x_745_;
}
else
{
lean_object* v___x_746_; 
v___x_746_ = lean_obj_once(&l_Lean_SQLite_Value_ofBool___closed__2, &l_Lean_SQLite_Value_ofBool___closed__2_once, _init_l_Lean_SQLite_Value_ofBool___closed__2);
return v___x_746_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofBool___boxed(lean_object* v_b_747_){
_start:
{
uint8_t v_b_boxed_748_; lean_object* v_res_749_; 
v_b_boxed_748_ = lean_unbox(v_b_747_);
v_res_749_ = l_Lean_SQLite_Value_ofBool(v_b_boxed_748_);
return v_res_749_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofOption___redArg(lean_object* v_f_750_, lean_object* v_x_751_){
_start:
{
if (lean_obj_tag(v_x_751_) == 0)
{
lean_object* v___x_752_; 
lean_dec_ref(v_f_750_);
v___x_752_ = lean_box(0);
return v___x_752_;
}
else
{
lean_object* v_val_753_; lean_object* v___x_754_; 
v_val_753_ = lean_ctor_get(v_x_751_, 0);
lean_inc(v_val_753_);
lean_dec_ref_known(v_x_751_, 1);
v___x_754_ = lean_apply_1(v_f_750_, v_val_753_);
return v___x_754_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Value_ofOption(lean_object* v_00_u03b1_755_, lean_object* v_f_756_, lean_object* v_x_757_){
_start:
{
lean_object* v___x_758_; 
v___x_758_ = l_Lean_SQLite_Value_ofOption___redArg(v_f_756_, v_x_757_);
return v___x_758_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bind(lean_object* v_stmt_759_, uint32_t v_idx_760_, lean_object* v_x_761_){
_start:
{
switch(lean_obj_tag(v_x_761_))
{
case 0:
{
lean_object* v___x_763_; 
v___x_763_ = lean_sqlite_bind_null(v_stmt_759_, v_idx_760_);
return v___x_763_;
}
case 1:
{
uint64_t v_v_764_; lean_object* v___x_765_; 
v_v_764_ = lean_ctor_get_uint64(v_x_761_, 0);
v___x_765_ = lean_sqlite_bind_int64(v_stmt_759_, v_idx_760_, v_v_764_);
return v___x_765_;
}
case 2:
{
double v_v_766_; lean_object* v___x_767_; 
v_v_766_ = lean_ctor_get_float(v_x_761_, 0);
v___x_767_ = lean_sqlite_bind_double(v_stmt_759_, v_idx_760_, v_v_766_);
return v___x_767_;
}
case 3:
{
lean_object* v_v_768_; lean_object* v___x_769_; 
v_v_768_ = lean_ctor_get(v_x_761_, 0);
v___x_769_ = lean_sqlite_bind_text(v_stmt_759_, v_idx_760_, v_v_768_);
return v___x_769_;
}
default: 
{
lean_object* v_v_770_; lean_object* v___x_771_; 
v_v_770_ = lean_ctor_get(v_x_761_, 0);
v___x_771_ = lean_sqlite_bind_blob(v_stmt_759_, v_idx_760_, v_v_770_);
return v___x_771_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bind___boxed(lean_object* v_stmt_772_, lean_object* v_idx_773_, lean_object* v_x_774_, lean_object* v_a_775_){
_start:
{
uint32_t v_idx_boxed_776_; lean_object* v_res_777_; 
v_idx_boxed_776_ = lean_unbox_uint32(v_idx_773_);
lean_dec(v_idx_773_);
v_res_777_ = l_Lean_SQLite_Statement_bind(v_stmt_772_, v_idx_boxed_776_, v_x_774_);
lean_dec(v_x_774_);
lean_dec(v_stmt_772_);
return v_res_777_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0___redArg(lean_object* v_vs_778_, lean_object* v_stmt_779_, lean_object* v_range_780_, lean_object* v_b_781_, lean_object* v_i_782_){
_start:
{
lean_object* v_stop_784_; lean_object* v_step_785_; uint8_t v___x_786_; 
v_stop_784_ = lean_ctor_get(v_range_780_, 1);
v_step_785_ = lean_ctor_get(v_range_780_, 2);
v___x_786_ = lean_nat_dec_lt(v_i_782_, v_stop_784_);
if (v___x_786_ == 0)
{
lean_object* v___x_787_; 
lean_dec(v_i_782_);
v___x_787_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_787_, 0, v_b_781_);
return v___x_787_;
}
else
{
lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; uint32_t v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; 
v___x_788_ = lean_unsigned_to_nat(1u);
v___x_789_ = lean_box(0);
v___x_790_ = lean_nat_add(v_i_782_, v___x_788_);
v___x_791_ = lean_uint32_of_nat(v___x_790_);
lean_dec(v___x_790_);
v___x_792_ = lean_array_fget_borrowed(v_vs_778_, v_i_782_);
v___x_793_ = l_Lean_SQLite_Statement_bind(v_stmt_779_, v___x_791_, v___x_792_);
if (lean_obj_tag(v___x_793_) == 0)
{
lean_object* v___x_794_; 
lean_dec_ref_known(v___x_793_, 1);
v___x_794_ = lean_nat_add(v_i_782_, v_step_785_);
lean_dec(v_i_782_);
v_b_781_ = v___x_789_;
v_i_782_ = v___x_794_;
goto _start;
}
else
{
lean_dec(v_i_782_);
return v___x_793_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0___redArg___boxed(lean_object* v_vs_796_, lean_object* v_stmt_797_, lean_object* v_range_798_, lean_object* v_b_799_, lean_object* v_i_800_, lean_object* v___y_801_){
_start:
{
lean_object* v_res_802_; 
v_res_802_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0___redArg(v_vs_796_, v_stmt_797_, v_range_798_, v_b_799_, v_i_800_);
lean_dec_ref(v_range_798_);
lean_dec(v_stmt_797_);
lean_dec_ref(v_vs_796_);
return v_res_802_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindAll(lean_object* v_stmt_803_, lean_object* v_vs_804_){
_start:
{
lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; 
v___x_806_ = lean_unsigned_to_nat(0u);
v___x_807_ = lean_array_get_size(v_vs_804_);
v___x_808_ = lean_unsigned_to_nat(1u);
v___x_809_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_809_, 0, v___x_806_);
lean_ctor_set(v___x_809_, 1, v___x_807_);
lean_ctor_set(v___x_809_, 2, v___x_808_);
v___x_810_ = lean_box(0);
v___x_811_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0___redArg(v_vs_804_, v_stmt_803_, v___x_809_, v___x_810_, v___x_806_);
lean_dec_ref_known(v___x_809_, 3);
if (lean_obj_tag(v___x_811_) == 0)
{
lean_object* v___x_813_; uint8_t v_isShared_814_; uint8_t v_isSharedCheck_818_; 
v_isSharedCheck_818_ = !lean_is_exclusive(v___x_811_);
if (v_isSharedCheck_818_ == 0)
{
lean_object* v_unused_819_; 
v_unused_819_ = lean_ctor_get(v___x_811_, 0);
lean_dec(v_unused_819_);
v___x_813_ = v___x_811_;
v_isShared_814_ = v_isSharedCheck_818_;
goto v_resetjp_812_;
}
else
{
lean_dec(v___x_811_);
v___x_813_ = lean_box(0);
v_isShared_814_ = v_isSharedCheck_818_;
goto v_resetjp_812_;
}
v_resetjp_812_:
{
lean_object* v___x_816_; 
if (v_isShared_814_ == 0)
{
lean_ctor_set(v___x_813_, 0, v___x_810_);
v___x_816_ = v___x_813_;
goto v_reusejp_815_;
}
else
{
lean_object* v_reuseFailAlloc_817_; 
v_reuseFailAlloc_817_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_817_, 0, v___x_810_);
v___x_816_ = v_reuseFailAlloc_817_;
goto v_reusejp_815_;
}
v_reusejp_815_:
{
return v___x_816_;
}
}
}
else
{
return v___x_811_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_bindAll___boxed(lean_object* v_stmt_820_, lean_object* v_vs_821_, lean_object* v_a_822_){
_start:
{
lean_object* v_res_823_; 
v_res_823_ = l_Lean_SQLite_Statement_bindAll(v_stmt_820_, v_vs_821_);
lean_dec_ref(v_vs_821_);
lean_dec(v_stmt_820_);
return v_res_823_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0(lean_object* v_vs_824_, lean_object* v_stmt_825_, lean_object* v_range_826_, lean_object* v_b_827_, lean_object* v_i_828_, lean_object* v_hs_829_, lean_object* v_hl_830_){
_start:
{
lean_object* v___x_832_; 
v___x_832_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0___redArg(v_vs_824_, v_stmt_825_, v_range_826_, v_b_827_, v_i_828_);
return v___x_832_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0___boxed(lean_object* v_vs_833_, lean_object* v_stmt_834_, lean_object* v_range_835_, lean_object* v_b_836_, lean_object* v_i_837_, lean_object* v_hs_838_, lean_object* v_hl_839_, lean_object* v___y_840_){
_start:
{
lean_object* v_res_841_; 
v_res_841_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_SQLite_Statement_bindAll_spec__0(v_vs_833_, v_stmt_834_, v_range_835_, v_b_836_, v_i_837_, v_hs_838_, v_hl_839_);
lean_dec_ref(v_range_835_);
lean_dec(v_stmt_834_);
lean_dec_ref(v_vs_833_);
return v_res_841_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_run___lam__0(lean_object* v_stmt_842_){
_start:
{
lean_object* v___x_844_; lean_object* v___x_845_; 
v___x_844_ = lean_sqlite_reset(v_stmt_842_);
v___x_845_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_845_, 0, v___x_844_);
return v___x_845_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_run___lam__0___boxed(lean_object* v_stmt_846_, lean_object* v___y_847_){
_start:
{
lean_object* v_res_848_; 
v_res_848_ = l_Lean_SQLite_Statement_run___lam__0(v_stmt_846_);
lean_dec(v_stmt_846_);
return v_res_848_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0___redArg(lean_object* v_stmt_849_){
_start:
{
lean_object* v___x_851_; lean_object* v___x_852_; 
v___x_851_ = lean_box(0);
v___x_852_ = lean_sqlite_step(v_stmt_849_);
if (lean_obj_tag(v___x_852_) == 0)
{
lean_object* v_a_853_; lean_object* v___x_855_; uint8_t v_isShared_856_; uint8_t v_isSharedCheck_862_; 
v_a_853_ = lean_ctor_get(v___x_852_, 0);
v_isSharedCheck_862_ = !lean_is_exclusive(v___x_852_);
if (v_isSharedCheck_862_ == 0)
{
v___x_855_ = v___x_852_;
v_isShared_856_ = v_isSharedCheck_862_;
goto v_resetjp_854_;
}
else
{
lean_inc(v_a_853_);
lean_dec(v___x_852_);
v___x_855_ = lean_box(0);
v_isShared_856_ = v_isSharedCheck_862_;
goto v_resetjp_854_;
}
v_resetjp_854_:
{
uint8_t v___x_857_; 
v___x_857_ = lean_unbox(v_a_853_);
lean_dec(v_a_853_);
if (v___x_857_ == 0)
{
lean_object* v___x_859_; 
if (v_isShared_856_ == 0)
{
lean_ctor_set(v___x_855_, 0, v___x_851_);
v___x_859_ = v___x_855_;
goto v_reusejp_858_;
}
else
{
lean_object* v_reuseFailAlloc_860_; 
v_reuseFailAlloc_860_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_860_, 0, v___x_851_);
v___x_859_ = v_reuseFailAlloc_860_;
goto v_reusejp_858_;
}
v_reusejp_858_:
{
return v___x_859_;
}
}
else
{
lean_del_object(v___x_855_);
goto _start;
}
}
}
else
{
lean_object* v_a_863_; lean_object* v___x_865_; uint8_t v_isShared_866_; uint8_t v_isSharedCheck_870_; 
v_a_863_ = lean_ctor_get(v___x_852_, 0);
v_isSharedCheck_870_ = !lean_is_exclusive(v___x_852_);
if (v_isSharedCheck_870_ == 0)
{
v___x_865_ = v___x_852_;
v_isShared_866_ = v_isSharedCheck_870_;
goto v_resetjp_864_;
}
else
{
lean_inc(v_a_863_);
lean_dec(v___x_852_);
v___x_865_ = lean_box(0);
v_isShared_866_ = v_isSharedCheck_870_;
goto v_resetjp_864_;
}
v_resetjp_864_:
{
lean_object* v___x_868_; 
if (v_isShared_866_ == 0)
{
v___x_868_ = v___x_865_;
goto v_reusejp_867_;
}
else
{
lean_object* v_reuseFailAlloc_869_; 
v_reuseFailAlloc_869_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_869_, 0, v_a_863_);
v___x_868_ = v_reuseFailAlloc_869_;
goto v_reusejp_867_;
}
v_reusejp_867_:
{
return v___x_868_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0___redArg___boxed(lean_object* v_stmt_871_, lean_object* v___y_872_){
_start:
{
lean_object* v_res_873_; 
v_res_873_ = l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0___redArg(v_stmt_871_);
lean_dec(v_stmt_871_);
return v_res_873_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_run(lean_object* v_stmt_874_, lean_object* v_vs_875_){
_start:
{
lean_object* v___x_877_; lean_object* v___x_878_; 
v___x_877_ = l_Lean_SQLite_Statement_run___lam__0(v_stmt_874_);
lean_dec_ref(v___x_877_);
v___x_878_ = l_Lean_SQLite_Statement_bindAll(v_stmt_874_, v_vs_875_);
if (lean_obj_tag(v___x_878_) == 0)
{
lean_object* v___x_879_; lean_object* v___x_880_; 
lean_dec_ref_known(v___x_878_, 1);
v___x_879_ = lean_box(0);
v___x_880_ = l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0___redArg(v_stmt_874_);
if (lean_obj_tag(v___x_880_) == 0)
{
lean_object* v___x_882_; uint8_t v_isShared_883_; uint8_t v_isSharedCheck_888_; 
v_isSharedCheck_888_ = !lean_is_exclusive(v___x_880_);
if (v_isSharedCheck_888_ == 0)
{
lean_object* v_unused_889_; 
v_unused_889_ = lean_ctor_get(v___x_880_, 0);
lean_dec(v_unused_889_);
v___x_882_ = v___x_880_;
v_isShared_883_ = v_isSharedCheck_888_;
goto v_resetjp_881_;
}
else
{
lean_dec(v___x_880_);
v___x_882_ = lean_box(0);
v_isShared_883_ = v_isSharedCheck_888_;
goto v_resetjp_881_;
}
v_resetjp_881_:
{
lean_object* v___x_884_; lean_object* v___x_886_; 
v___x_884_ = lean_sqlite_reset(v_stmt_874_);
if (v_isShared_883_ == 0)
{
lean_ctor_set(v___x_882_, 0, v___x_879_);
v___x_886_ = v___x_882_;
goto v_reusejp_885_;
}
else
{
lean_object* v_reuseFailAlloc_887_; 
v_reuseFailAlloc_887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_887_, 0, v___x_879_);
v___x_886_ = v_reuseFailAlloc_887_;
goto v_reusejp_885_;
}
v_reusejp_885_:
{
return v___x_886_;
}
}
}
else
{
lean_object* v_a_890_; lean_object* v___x_891_; lean_object* v___x_893_; uint8_t v_isShared_894_; uint8_t v_isSharedCheck_898_; 
v_a_890_ = lean_ctor_get(v___x_880_, 0);
lean_inc(v_a_890_);
lean_dec_ref_known(v___x_880_, 1);
v___x_891_ = l_Lean_SQLite_Statement_run___lam__0(v_stmt_874_);
v_isSharedCheck_898_ = !lean_is_exclusive(v___x_891_);
if (v_isSharedCheck_898_ == 0)
{
lean_object* v_unused_899_; 
v_unused_899_ = lean_ctor_get(v___x_891_, 0);
lean_dec(v_unused_899_);
v___x_893_ = v___x_891_;
v_isShared_894_ = v_isSharedCheck_898_;
goto v_resetjp_892_;
}
else
{
lean_dec(v___x_891_);
v___x_893_ = lean_box(0);
v_isShared_894_ = v_isSharedCheck_898_;
goto v_resetjp_892_;
}
v_resetjp_892_:
{
lean_object* v___x_896_; 
if (v_isShared_894_ == 0)
{
lean_ctor_set_tag(v___x_893_, 1);
lean_ctor_set(v___x_893_, 0, v_a_890_);
v___x_896_ = v___x_893_;
goto v_reusejp_895_;
}
else
{
lean_object* v_reuseFailAlloc_897_; 
v_reuseFailAlloc_897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_897_, 0, v_a_890_);
v___x_896_ = v_reuseFailAlloc_897_;
goto v_reusejp_895_;
}
v_reusejp_895_:
{
return v___x_896_;
}
}
}
}
else
{
return v___x_878_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_run___boxed(lean_object* v_stmt_900_, lean_object* v_vs_901_, lean_object* v_a_902_){
_start:
{
lean_object* v_res_903_; 
v_res_903_ = l_Lean_SQLite_Statement_run(v_stmt_900_, v_vs_901_);
lean_dec_ref(v_vs_901_);
lean_dec(v_stmt_900_);
return v_res_903_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0(lean_object* v_stmt_904_, lean_object* v_inst_905_, lean_object* v_a_906_){
_start:
{
lean_object* v___x_908_; 
v___x_908_ = l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0___redArg(v_stmt_904_);
return v___x_908_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0___boxed(lean_object* v_stmt_909_, lean_object* v_inst_910_, lean_object* v_a_911_, lean_object* v___y_912_){
_start:
{
lean_object* v_res_913_; 
v_res_913_ = l___private_Init_While_0__repeatM_erased___at___00Lean_SQLite_Statement_run_spec__0(v_stmt_909_, v_inst_910_, v_a_911_);
lean_dec(v_stmt_909_);
return v_res_913_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_forEachRow___lam__1(lean_object* v_stmt_914_, lean_object* v___x_915_, lean_object* v_f_916_, lean_object* v_b_917_){
_start:
{
lean_object* v___x_919_; 
v___x_919_ = lean_sqlite_step(v_stmt_914_);
if (lean_obj_tag(v___x_919_) == 0)
{
lean_object* v_a_920_; lean_object* v___x_922_; uint8_t v_isShared_923_; uint8_t v_isSharedCheck_947_; 
v_a_920_ = lean_ctor_get(v___x_919_, 0);
v_isSharedCheck_947_ = !lean_is_exclusive(v___x_919_);
if (v_isSharedCheck_947_ == 0)
{
v___x_922_ = v___x_919_;
v_isShared_923_ = v_isSharedCheck_947_;
goto v_resetjp_921_;
}
else
{
lean_inc(v_a_920_);
lean_dec(v___x_919_);
v___x_922_ = lean_box(0);
v_isShared_923_ = v_isSharedCheck_947_;
goto v_resetjp_921_;
}
v_resetjp_921_:
{
uint8_t v___x_924_; 
v___x_924_ = lean_unbox(v_a_920_);
lean_dec(v_a_920_);
if (v___x_924_ == 0)
{
lean_object* v___x_925_; lean_object* v___x_927_; 
lean_dec_ref(v_f_916_);
lean_dec(v_stmt_914_);
v___x_925_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_925_, 0, v___x_915_);
if (v_isShared_923_ == 0)
{
lean_ctor_set(v___x_922_, 0, v___x_925_);
v___x_927_ = v___x_922_;
goto v_reusejp_926_;
}
else
{
lean_object* v_reuseFailAlloc_928_; 
v_reuseFailAlloc_928_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_928_, 0, v___x_925_);
v___x_927_ = v_reuseFailAlloc_928_;
goto v_reusejp_926_;
}
v_reusejp_926_:
{
return v___x_927_;
}
}
else
{
lean_object* v___x_929_; 
lean_del_object(v___x_922_);
v___x_929_ = lean_apply_2(v_f_916_, v_stmt_914_, lean_box(0));
if (lean_obj_tag(v___x_929_) == 0)
{
lean_object* v___x_931_; uint8_t v_isShared_932_; uint8_t v_isSharedCheck_937_; 
v_isSharedCheck_937_ = !lean_is_exclusive(v___x_929_);
if (v_isSharedCheck_937_ == 0)
{
lean_object* v_unused_938_; 
v_unused_938_ = lean_ctor_get(v___x_929_, 0);
lean_dec(v_unused_938_);
v___x_931_ = v___x_929_;
v_isShared_932_ = v_isSharedCheck_937_;
goto v_resetjp_930_;
}
else
{
lean_dec(v___x_929_);
v___x_931_ = lean_box(0);
v_isShared_932_ = v_isSharedCheck_937_;
goto v_resetjp_930_;
}
v_resetjp_930_:
{
lean_object* v___x_933_; lean_object* v___x_935_; 
v___x_933_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_933_, 0, v___x_915_);
if (v_isShared_932_ == 0)
{
lean_ctor_set(v___x_931_, 0, v___x_933_);
v___x_935_ = v___x_931_;
goto v_reusejp_934_;
}
else
{
lean_object* v_reuseFailAlloc_936_; 
v_reuseFailAlloc_936_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_936_, 0, v___x_933_);
v___x_935_ = v_reuseFailAlloc_936_;
goto v_reusejp_934_;
}
v_reusejp_934_:
{
return v___x_935_;
}
}
}
else
{
lean_object* v_a_939_; lean_object* v___x_941_; uint8_t v_isShared_942_; uint8_t v_isSharedCheck_946_; 
v_a_939_ = lean_ctor_get(v___x_929_, 0);
v_isSharedCheck_946_ = !lean_is_exclusive(v___x_929_);
if (v_isSharedCheck_946_ == 0)
{
v___x_941_ = v___x_929_;
v_isShared_942_ = v_isSharedCheck_946_;
goto v_resetjp_940_;
}
else
{
lean_inc(v_a_939_);
lean_dec(v___x_929_);
v___x_941_ = lean_box(0);
v_isShared_942_ = v_isSharedCheck_946_;
goto v_resetjp_940_;
}
v_resetjp_940_:
{
lean_object* v___x_944_; 
if (v_isShared_942_ == 0)
{
v___x_944_ = v___x_941_;
goto v_reusejp_943_;
}
else
{
lean_object* v_reuseFailAlloc_945_; 
v_reuseFailAlloc_945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_945_, 0, v_a_939_);
v___x_944_ = v_reuseFailAlloc_945_;
goto v_reusejp_943_;
}
v_reusejp_943_:
{
return v___x_944_;
}
}
}
}
}
}
else
{
lean_object* v_a_948_; lean_object* v___x_950_; uint8_t v_isShared_951_; uint8_t v_isSharedCheck_955_; 
lean_dec_ref(v_f_916_);
lean_dec(v_stmt_914_);
v_a_948_ = lean_ctor_get(v___x_919_, 0);
v_isSharedCheck_955_ = !lean_is_exclusive(v___x_919_);
if (v_isSharedCheck_955_ == 0)
{
v___x_950_ = v___x_919_;
v_isShared_951_ = v_isSharedCheck_955_;
goto v_resetjp_949_;
}
else
{
lean_inc(v_a_948_);
lean_dec(v___x_919_);
v___x_950_ = lean_box(0);
v_isShared_951_ = v_isSharedCheck_955_;
goto v_resetjp_949_;
}
v_resetjp_949_:
{
lean_object* v___x_953_; 
if (v_isShared_951_ == 0)
{
v___x_953_ = v___x_950_;
goto v_reusejp_952_;
}
else
{
lean_object* v_reuseFailAlloc_954_; 
v_reuseFailAlloc_954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_954_, 0, v_a_948_);
v___x_953_ = v_reuseFailAlloc_954_;
goto v_reusejp_952_;
}
v_reusejp_952_:
{
return v___x_953_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_forEachRow___lam__1___boxed(lean_object* v_stmt_956_, lean_object* v___x_957_, lean_object* v_f_958_, lean_object* v_b_959_, lean_object* v___y_960_){
_start:
{
lean_object* v_res_961_; 
v_res_961_ = l_Lean_SQLite_Statement_forEachRow___lam__1(v_stmt_956_, v___x_957_, v_f_958_, v_b_959_);
return v_res_961_;
}
}
static lean_object* _init_l_Lean_SQLite_Statement_forEachRow___closed__0(void){
_start:
{
lean_object* v___x_962_; 
v___x_962_ = l_instMonadEIO___redArg();
return v___x_962_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_forEachRow(lean_object* v_stmt_963_, lean_object* v_vs_964_, lean_object* v_f_965_){
_start:
{
lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; 
v___x_967_ = lean_obj_once(&l_Lean_SQLite_Statement_forEachRow___closed__0, &l_Lean_SQLite_Statement_forEachRow___closed__0_once, _init_l_Lean_SQLite_Statement_forEachRow___closed__0);
v___x_968_ = l_Lean_SQLite_Statement_run___lam__0(v_stmt_963_);
lean_dec_ref(v___x_968_);
v___x_969_ = l_Lean_SQLite_Statement_bindAll(v_stmt_963_, v_vs_964_);
if (lean_obj_tag(v___x_969_) == 0)
{
lean_object* v___x_970_; lean_object* v___f_971_; lean_object* v___x_658__overap_972_; lean_object* v___x_973_; 
lean_dec_ref_known(v___x_969_, 1);
v___x_970_ = lean_box(0);
lean_inc(v_stmt_963_);
v___f_971_ = lean_alloc_closure((void*)(l_Lean_SQLite_Statement_forEachRow___lam__1___boxed), 5, 3);
lean_closure_set(v___f_971_, 0, v_stmt_963_);
lean_closure_set(v___f_971_, 1, v___x_970_);
lean_closure_set(v___f_971_, 2, v_f_965_);
v___x_658__overap_972_ = l___private_Init_While_0__repeatM_erased___redArg(v___x_967_, v___f_971_, v___x_970_);
v___x_973_ = lean_apply_1(v___x_658__overap_972_, lean_box(0));
if (lean_obj_tag(v___x_973_) == 0)
{
lean_object* v___x_975_; uint8_t v_isShared_976_; uint8_t v_isSharedCheck_981_; 
v_isSharedCheck_981_ = !lean_is_exclusive(v___x_973_);
if (v_isSharedCheck_981_ == 0)
{
lean_object* v_unused_982_; 
v_unused_982_ = lean_ctor_get(v___x_973_, 0);
lean_dec(v_unused_982_);
v___x_975_ = v___x_973_;
v_isShared_976_ = v_isSharedCheck_981_;
goto v_resetjp_974_;
}
else
{
lean_dec(v___x_973_);
v___x_975_ = lean_box(0);
v_isShared_976_ = v_isSharedCheck_981_;
goto v_resetjp_974_;
}
v_resetjp_974_:
{
lean_object* v___x_977_; lean_object* v___x_979_; 
v___x_977_ = lean_sqlite_reset(v_stmt_963_);
lean_dec(v_stmt_963_);
if (v_isShared_976_ == 0)
{
lean_ctor_set(v___x_975_, 0, v___x_970_);
v___x_979_ = v___x_975_;
goto v_reusejp_978_;
}
else
{
lean_object* v_reuseFailAlloc_980_; 
v_reuseFailAlloc_980_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_980_, 0, v___x_970_);
v___x_979_ = v_reuseFailAlloc_980_;
goto v_reusejp_978_;
}
v_reusejp_978_:
{
return v___x_979_;
}
}
}
else
{
lean_object* v_a_983_; lean_object* v___x_984_; lean_object* v___x_986_; uint8_t v_isShared_987_; uint8_t v_isSharedCheck_991_; 
v_a_983_ = lean_ctor_get(v___x_973_, 0);
lean_inc(v_a_983_);
lean_dec_ref_known(v___x_973_, 1);
v___x_984_ = l_Lean_SQLite_Statement_run___lam__0(v_stmt_963_);
lean_dec(v_stmt_963_);
v_isSharedCheck_991_ = !lean_is_exclusive(v___x_984_);
if (v_isSharedCheck_991_ == 0)
{
lean_object* v_unused_992_; 
v_unused_992_ = lean_ctor_get(v___x_984_, 0);
lean_dec(v_unused_992_);
v___x_986_ = v___x_984_;
v_isShared_987_ = v_isSharedCheck_991_;
goto v_resetjp_985_;
}
else
{
lean_dec(v___x_984_);
v___x_986_ = lean_box(0);
v_isShared_987_ = v_isSharedCheck_991_;
goto v_resetjp_985_;
}
v_resetjp_985_:
{
lean_object* v___x_989_; 
if (v_isShared_987_ == 0)
{
lean_ctor_set_tag(v___x_986_, 1);
lean_ctor_set(v___x_986_, 0, v_a_983_);
v___x_989_ = v___x_986_;
goto v_reusejp_988_;
}
else
{
lean_object* v_reuseFailAlloc_990_; 
v_reuseFailAlloc_990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_990_, 0, v_a_983_);
v___x_989_ = v_reuseFailAlloc_990_;
goto v_reusejp_988_;
}
v_reusejp_988_:
{
return v___x_989_;
}
}
}
}
else
{
lean_dec_ref(v_f_965_);
lean_dec(v_stmt_963_);
return v___x_969_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_forEachRow___boxed(lean_object* v_stmt_993_, lean_object* v_vs_994_, lean_object* v_f_995_, lean_object* v_a_996_){
_start:
{
lean_object* v_res_997_; 
v_res_997_ = l_Lean_SQLite_Statement_forEachRow(v_stmt_993_, v_vs_994_, v_f_995_);
lean_dec_ref(v_vs_994_);
return v_res_997_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f___redArg(lean_object* v_stmt_1000_, lean_object* v_vs_1001_, lean_object* v_f_1002_){
_start:
{
lean_object* v_a_1005_; lean_object* v_a_1016_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
v___x_1026_ = l_Lean_SQLite_Statement_run___lam__0(v_stmt_1000_);
lean_dec_ref(v___x_1026_);
v___x_1027_ = l_Lean_SQLite_Statement_bindAll(v_stmt_1000_, v_vs_1001_);
if (lean_obj_tag(v___x_1027_) == 0)
{
lean_object* v___x_1028_; 
lean_dec_ref_known(v___x_1027_, 1);
v___x_1028_ = lean_sqlite_step(v_stmt_1000_);
if (lean_obj_tag(v___x_1028_) == 0)
{
lean_object* v_a_1029_; lean_object* v___x_1031_; uint8_t v_isShared_1032_; uint8_t v_isSharedCheck_1048_; 
v_a_1029_ = lean_ctor_get(v___x_1028_, 0);
v_isSharedCheck_1048_ = !lean_is_exclusive(v___x_1028_);
if (v_isSharedCheck_1048_ == 0)
{
v___x_1031_ = v___x_1028_;
v_isShared_1032_ = v_isSharedCheck_1048_;
goto v_resetjp_1030_;
}
else
{
lean_inc(v_a_1029_);
lean_dec(v___x_1028_);
v___x_1031_ = lean_box(0);
v_isShared_1032_ = v_isSharedCheck_1048_;
goto v_resetjp_1030_;
}
v_resetjp_1030_:
{
uint8_t v___x_1033_; 
v___x_1033_ = lean_unbox(v_a_1029_);
lean_dec(v_a_1029_);
if (v___x_1033_ == 0)
{
lean_object* v___x_1034_; 
lean_del_object(v___x_1031_);
lean_dec_ref(v_f_1002_);
v___x_1034_ = ((lean_object*)(l_Lean_SQLite_Statement_firstRow_x3f___redArg___closed__0));
v_a_1005_ = v___x_1034_;
goto v___jp_1004_;
}
else
{
lean_object* v___x_1035_; 
lean_inc(v_stmt_1000_);
v___x_1035_ = lean_apply_2(v_f_1002_, v_stmt_1000_, lean_box(0));
if (lean_obj_tag(v___x_1035_) == 0)
{
lean_object* v_a_1036_; lean_object* v___x_1038_; uint8_t v_isShared_1039_; uint8_t v_isSharedCheck_1046_; 
v_a_1036_ = lean_ctor_get(v___x_1035_, 0);
v_isSharedCheck_1046_ = !lean_is_exclusive(v___x_1035_);
if (v_isSharedCheck_1046_ == 0)
{
v___x_1038_ = v___x_1035_;
v_isShared_1039_ = v_isSharedCheck_1046_;
goto v_resetjp_1037_;
}
else
{
lean_inc(v_a_1036_);
lean_dec(v___x_1035_);
v___x_1038_ = lean_box(0);
v_isShared_1039_ = v_isSharedCheck_1046_;
goto v_resetjp_1037_;
}
v_resetjp_1037_:
{
lean_object* v___x_1041_; 
if (v_isShared_1039_ == 0)
{
lean_ctor_set_tag(v___x_1038_, 1);
v___x_1041_ = v___x_1038_;
goto v_reusejp_1040_;
}
else
{
lean_object* v_reuseFailAlloc_1045_; 
v_reuseFailAlloc_1045_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1045_, 0, v_a_1036_);
v___x_1041_ = v_reuseFailAlloc_1045_;
goto v_reusejp_1040_;
}
v_reusejp_1040_:
{
lean_object* v___x_1043_; 
if (v_isShared_1032_ == 0)
{
lean_ctor_set(v___x_1031_, 0, v___x_1041_);
v___x_1043_ = v___x_1031_;
goto v_reusejp_1042_;
}
else
{
lean_object* v_reuseFailAlloc_1044_; 
v_reuseFailAlloc_1044_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1044_, 0, v___x_1041_);
v___x_1043_ = v_reuseFailAlloc_1044_;
goto v_reusejp_1042_;
}
v_reusejp_1042_:
{
v_a_1005_ = v___x_1043_;
goto v___jp_1004_;
}
}
}
}
else
{
lean_object* v_a_1047_; 
lean_del_object(v___x_1031_);
v_a_1047_ = lean_ctor_get(v___x_1035_, 0);
lean_inc(v_a_1047_);
lean_dec_ref_known(v___x_1035_, 1);
v_a_1016_ = v_a_1047_;
goto v___jp_1015_;
}
}
}
}
else
{
lean_object* v_a_1049_; 
lean_dec_ref(v_f_1002_);
v_a_1049_ = lean_ctor_get(v___x_1028_, 0);
lean_inc(v_a_1049_);
lean_dec_ref_known(v___x_1028_, 1);
v_a_1016_ = v_a_1049_;
goto v___jp_1015_;
}
}
else
{
lean_object* v_a_1050_; lean_object* v___x_1052_; uint8_t v_isShared_1053_; uint8_t v_isSharedCheck_1057_; 
lean_dec_ref(v_f_1002_);
lean_dec(v_stmt_1000_);
v_a_1050_ = lean_ctor_get(v___x_1027_, 0);
v_isSharedCheck_1057_ = !lean_is_exclusive(v___x_1027_);
if (v_isSharedCheck_1057_ == 0)
{
v___x_1052_ = v___x_1027_;
v_isShared_1053_ = v_isSharedCheck_1057_;
goto v_resetjp_1051_;
}
else
{
lean_inc(v_a_1050_);
lean_dec(v___x_1027_);
v___x_1052_ = lean_box(0);
v_isShared_1053_ = v_isSharedCheck_1057_;
goto v_resetjp_1051_;
}
v_resetjp_1051_:
{
lean_object* v___x_1055_; 
if (v_isShared_1053_ == 0)
{
v___x_1055_ = v___x_1052_;
goto v_reusejp_1054_;
}
else
{
lean_object* v_reuseFailAlloc_1056_; 
v_reuseFailAlloc_1056_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1056_, 0, v_a_1050_);
v___x_1055_ = v_reuseFailAlloc_1056_;
goto v_reusejp_1054_;
}
v_reusejp_1054_:
{
return v___x_1055_;
}
}
}
v___jp_1004_:
{
lean_object* v___x_1006_; lean_object* v_a_1007_; lean_object* v___x_1009_; uint8_t v_isShared_1010_; uint8_t v_isSharedCheck_1014_; 
v___x_1006_ = lean_sqlite_reset(v_stmt_1000_);
lean_dec(v_stmt_1000_);
v_a_1007_ = lean_ctor_get(v_a_1005_, 0);
v_isSharedCheck_1014_ = !lean_is_exclusive(v_a_1005_);
if (v_isSharedCheck_1014_ == 0)
{
v___x_1009_ = v_a_1005_;
v_isShared_1010_ = v_isSharedCheck_1014_;
goto v_resetjp_1008_;
}
else
{
lean_inc(v_a_1007_);
lean_dec(v_a_1005_);
v___x_1009_ = lean_box(0);
v_isShared_1010_ = v_isSharedCheck_1014_;
goto v_resetjp_1008_;
}
v_resetjp_1008_:
{
lean_object* v___x_1012_; 
if (v_isShared_1010_ == 0)
{
v___x_1012_ = v___x_1009_;
goto v_reusejp_1011_;
}
else
{
lean_object* v_reuseFailAlloc_1013_; 
v_reuseFailAlloc_1013_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1013_, 0, v_a_1007_);
v___x_1012_ = v_reuseFailAlloc_1013_;
goto v_reusejp_1011_;
}
v_reusejp_1011_:
{
return v___x_1012_;
}
}
}
v___jp_1015_:
{
lean_object* v___x_1017_; lean_object* v___x_1019_; uint8_t v_isShared_1020_; uint8_t v_isSharedCheck_1024_; 
v___x_1017_ = l_Lean_SQLite_Statement_run___lam__0(v_stmt_1000_);
lean_dec(v_stmt_1000_);
v_isSharedCheck_1024_ = !lean_is_exclusive(v___x_1017_);
if (v_isSharedCheck_1024_ == 0)
{
lean_object* v_unused_1025_; 
v_unused_1025_ = lean_ctor_get(v___x_1017_, 0);
lean_dec(v_unused_1025_);
v___x_1019_ = v___x_1017_;
v_isShared_1020_ = v_isSharedCheck_1024_;
goto v_resetjp_1018_;
}
else
{
lean_dec(v___x_1017_);
v___x_1019_ = lean_box(0);
v_isShared_1020_ = v_isSharedCheck_1024_;
goto v_resetjp_1018_;
}
v_resetjp_1018_:
{
lean_object* v___x_1022_; 
if (v_isShared_1020_ == 0)
{
lean_ctor_set_tag(v___x_1019_, 1);
lean_ctor_set(v___x_1019_, 0, v_a_1016_);
v___x_1022_ = v___x_1019_;
goto v_reusejp_1021_;
}
else
{
lean_object* v_reuseFailAlloc_1023_; 
v_reuseFailAlloc_1023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1023_, 0, v_a_1016_);
v___x_1022_ = v_reuseFailAlloc_1023_;
goto v_reusejp_1021_;
}
v_reusejp_1021_:
{
return v___x_1022_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f___redArg___boxed(lean_object* v_stmt_1058_, lean_object* v_vs_1059_, lean_object* v_f_1060_, lean_object* v_a_1061_){
_start:
{
lean_object* v_res_1062_; 
v_res_1062_ = l_Lean_SQLite_Statement_firstRow_x3f___redArg(v_stmt_1058_, v_vs_1059_, v_f_1060_);
lean_dec_ref(v_vs_1059_);
return v_res_1062_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f(lean_object* v_00_u03b1_1063_, lean_object* v_stmt_1064_, lean_object* v_vs_1065_, lean_object* v_f_1066_){
_start:
{
lean_object* v___x_1068_; 
v___x_1068_ = l_Lean_SQLite_Statement_firstRow_x3f___redArg(v_stmt_1064_, v_vs_1065_, v_f_1066_);
return v___x_1068_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f___boxed(lean_object* v_00_u03b1_1069_, lean_object* v_stmt_1070_, lean_object* v_vs_1071_, lean_object* v_f_1072_, lean_object* v_a_1073_){
_start:
{
lean_object* v_res_1074_; 
v_res_1074_ = l_Lean_SQLite_Statement_firstRow_x3f(v_00_u03b1_1069_, v_stmt_1070_, v_vs_1071_, v_f_1072_);
lean_dec_ref(v_vs_1071_);
return v_res_1074_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_SQLite_fileUri_spec__0(lean_object* v_a_1076_, lean_object* v_a_1077_){
_start:
{
if (lean_obj_tag(v_a_1076_) == 0)
{
lean_object* v___x_1078_; 
v___x_1078_ = l_List_reverse___redArg(v_a_1077_);
return v___x_1078_;
}
else
{
lean_object* v_head_1079_; lean_object* v_tail_1080_; lean_object* v___x_1082_; uint8_t v_isShared_1083_; uint8_t v_isSharedCheck_1093_; 
v_head_1079_ = lean_ctor_get(v_a_1076_, 0);
v_tail_1080_ = lean_ctor_get(v_a_1076_, 1);
v_isSharedCheck_1093_ = !lean_is_exclusive(v_a_1076_);
if (v_isSharedCheck_1093_ == 0)
{
v___x_1082_ = v_a_1076_;
v_isShared_1083_ = v_isSharedCheck_1093_;
goto v_resetjp_1081_;
}
else
{
lean_inc(v_tail_1080_);
lean_inc(v_head_1079_);
lean_dec(v_a_1076_);
v___x_1082_ = lean_box(0);
v_isShared_1083_ = v_isSharedCheck_1093_;
goto v_resetjp_1081_;
}
v_resetjp_1081_:
{
lean_object* v_fst_1084_; lean_object* v_snd_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1090_; 
v_fst_1084_ = lean_ctor_get(v_head_1079_, 0);
lean_inc(v_fst_1084_);
v_snd_1085_ = lean_ctor_get(v_head_1079_, 1);
lean_inc(v_snd_1085_);
lean_dec(v_head_1079_);
v___x_1086_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_SQLite_fileUri_spec__0___closed__0));
v___x_1087_ = lean_string_append(v_fst_1084_, v___x_1086_);
v___x_1088_ = lean_string_append(v___x_1087_, v_snd_1085_);
lean_dec(v_snd_1085_);
if (v_isShared_1083_ == 0)
{
lean_ctor_set(v___x_1082_, 1, v_a_1077_);
lean_ctor_set(v___x_1082_, 0, v___x_1088_);
v___x_1090_ = v___x_1082_;
goto v_reusejp_1089_;
}
else
{
lean_object* v_reuseFailAlloc_1092_; 
v_reuseFailAlloc_1092_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1092_, 0, v___x_1088_);
lean_ctor_set(v_reuseFailAlloc_1092_, 1, v_a_1077_);
v___x_1090_ = v_reuseFailAlloc_1092_;
goto v_reusejp_1089_;
}
v_reusejp_1089_:
{
v_a_1076_ = v_tail_1080_;
v_a_1077_ = v___x_1090_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_fileUri(lean_object* v_path_1096_, lean_object* v_params_1097_){
_start:
{
lean_object* v_path_1100_; uint8_t v___x_1112_; 
lean_inc_ref(v_path_1096_);
v___x_1112_ = l_System_FilePath_isAbsolute(v_path_1096_);
if (v___x_1112_ == 0)
{
lean_object* v___x_1113_; 
v___x_1113_ = lean_io_current_dir();
if (lean_obj_tag(v___x_1113_) == 0)
{
lean_object* v_a_1114_; lean_object* v___x_1115_; 
v_a_1114_ = lean_ctor_get(v___x_1113_, 0);
lean_inc(v_a_1114_);
lean_dec_ref_known(v___x_1113_, 1);
v___x_1115_ = l_System_FilePath_join(v_a_1114_, v_path_1096_);
v_path_1100_ = v___x_1115_;
goto v___jp_1099_;
}
else
{
lean_object* v_a_1116_; lean_object* v___x_1118_; uint8_t v_isShared_1119_; uint8_t v_isSharedCheck_1123_; 
lean_dec(v_params_1097_);
lean_dec_ref(v_path_1096_);
v_a_1116_ = lean_ctor_get(v___x_1113_, 0);
v_isSharedCheck_1123_ = !lean_is_exclusive(v___x_1113_);
if (v_isSharedCheck_1123_ == 0)
{
v___x_1118_ = v___x_1113_;
v_isShared_1119_ = v_isSharedCheck_1123_;
goto v_resetjp_1117_;
}
else
{
lean_inc(v_a_1116_);
lean_dec(v___x_1113_);
v___x_1118_ = lean_box(0);
v_isShared_1119_ = v_isSharedCheck_1123_;
goto v_resetjp_1117_;
}
v_resetjp_1117_:
{
lean_object* v___x_1121_; 
if (v_isShared_1119_ == 0)
{
v___x_1121_ = v___x_1118_;
goto v_reusejp_1120_;
}
else
{
lean_object* v_reuseFailAlloc_1122_; 
v_reuseFailAlloc_1122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1122_, 0, v_a_1116_);
v___x_1121_ = v_reuseFailAlloc_1122_;
goto v_reusejp_1120_;
}
v_reusejp_1120_:
{
return v___x_1121_;
}
}
}
}
else
{
v_path_1100_ = v_path_1096_;
goto v___jp_1099_;
}
v___jp_1099_:
{
lean_object* v_uri_1101_; lean_object* v___x_1102_; lean_object* v_query_1103_; uint8_t v___x_1104_; 
v_uri_1101_ = l_System_Uri_pathToUri(v_path_1100_);
v___x_1102_ = lean_box(0);
v_query_1103_ = l_List_mapTR_loop___at___00Lean_SQLite_fileUri_spec__0(v_params_1097_, v___x_1102_);
v___x_1104_ = l_List_isEmpty___redArg(v_query_1103_);
if (v___x_1104_ == 0)
{
lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; 
v___x_1105_ = ((lean_object*)(l_Lean_SQLite_fileUri___closed__0));
v___x_1106_ = lean_string_append(v_uri_1101_, v___x_1105_);
v___x_1107_ = ((lean_object*)(l_Lean_SQLite_fileUri___closed__1));
v___x_1108_ = l_String_intercalate(v___x_1107_, v_query_1103_);
v___x_1109_ = lean_string_append(v___x_1106_, v___x_1108_);
lean_dec_ref(v___x_1108_);
v___x_1110_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1110_, 0, v___x_1109_);
return v___x_1110_;
}
else
{
lean_object* v___x_1111_; 
lean_dec(v_query_1103_);
v___x_1111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1111_, 0, v_uri_1101_);
return v___x_1111_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_fileUri___boxed(lean_object* v_path_1124_, lean_object* v_params_1125_, lean_object* v_a_1126_){
_start:
{
lean_object* v_res_1127_; 
v_res_1127_ = l_Lean_SQLite_fileUri(v_path_1124_, v_params_1125_);
return v_res_1127_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_open(lean_object* v_path_1136_, uint8_t v_readOnly_1137_, uint8_t v_create_1138_, uint8_t v_immutable_1139_){
_start:
{
uint32_t v___y_1142_; lean_object* v___y_1143_; uint32_t v___y_1156_; uint32_t v___y_1157_; uint32_t v___y_1162_; uint32_t v___y_1165_; 
if (v_readOnly_1137_ == 0)
{
uint32_t v___x_1167_; 
v___x_1167_ = 2;
v___y_1165_ = v___x_1167_;
goto v___jp_1164_;
}
else
{
uint32_t v___x_1168_; 
v___x_1168_ = 1;
v___y_1165_ = v___x_1168_;
goto v___jp_1164_;
}
v___jp_1141_:
{
lean_object* v___x_1144_; 
lean_inc(v___y_1143_);
v___x_1144_ = l_Lean_SQLite_fileUri(v_path_1136_, v___y_1143_);
if (lean_obj_tag(v___x_1144_) == 0)
{
lean_object* v_a_1145_; lean_object* v___x_1146_; 
v_a_1145_ = lean_ctor_get(v___x_1144_, 0);
lean_inc(v_a_1145_);
lean_dec_ref_known(v___x_1144_, 1);
v___x_1146_ = lean_sqlite_open(v_a_1145_, v___y_1142_);
lean_dec(v_a_1145_);
return v___x_1146_;
}
else
{
lean_object* v_a_1147_; lean_object* v___x_1149_; uint8_t v_isShared_1150_; uint8_t v_isSharedCheck_1154_; 
v_a_1147_ = lean_ctor_get(v___x_1144_, 0);
v_isSharedCheck_1154_ = !lean_is_exclusive(v___x_1144_);
if (v_isSharedCheck_1154_ == 0)
{
v___x_1149_ = v___x_1144_;
v_isShared_1150_ = v_isSharedCheck_1154_;
goto v_resetjp_1148_;
}
else
{
lean_inc(v_a_1147_);
lean_dec(v___x_1144_);
v___x_1149_ = lean_box(0);
v_isShared_1150_ = v_isSharedCheck_1154_;
goto v_resetjp_1148_;
}
v_resetjp_1148_:
{
lean_object* v___x_1152_; 
if (v_isShared_1150_ == 0)
{
v___x_1152_ = v___x_1149_;
goto v_reusejp_1151_;
}
else
{
lean_object* v_reuseFailAlloc_1153_; 
v_reuseFailAlloc_1153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1153_, 0, v_a_1147_);
v___x_1152_ = v_reuseFailAlloc_1153_;
goto v_reusejp_1151_;
}
v_reusejp_1151_:
{
return v___x_1152_;
}
}
}
}
v___jp_1155_:
{
uint32_t v_flags_1158_; 
v_flags_1158_ = lean_uint32_lor(v___y_1156_, v___y_1157_);
if (v_immutable_1139_ == 0)
{
lean_object* v___x_1159_; 
v___x_1159_ = lean_box(0);
v___y_1142_ = v_flags_1158_;
v___y_1143_ = v___x_1159_;
goto v___jp_1141_;
}
else
{
lean_object* v___x_1160_; 
v___x_1160_ = ((lean_object*)(l_Lean_SQLite_Connection_open___closed__3));
v___y_1142_ = v_flags_1158_;
v___y_1143_ = v___x_1160_;
goto v___jp_1141_;
}
}
v___jp_1161_:
{
uint32_t v___x_1163_; 
v___x_1163_ = 0;
v___y_1156_ = v___y_1162_;
v___y_1157_ = v___x_1163_;
goto v___jp_1155_;
}
v___jp_1164_:
{
if (v_create_1138_ == 0)
{
v___y_1162_ = v___y_1165_;
goto v___jp_1161_;
}
else
{
if (v_readOnly_1137_ == 0)
{
uint32_t v___x_1166_; 
v___x_1166_ = 4;
v___y_1156_ = v___y_1165_;
v___y_1157_ = v___x_1166_;
goto v___jp_1155_;
}
else
{
v___y_1162_ = v___y_1165_;
goto v___jp_1161_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_open___boxed(lean_object* v_path_1169_, lean_object* v_readOnly_1170_, lean_object* v_create_1171_, lean_object* v_immutable_1172_, lean_object* v_a_1173_){
_start:
{
uint8_t v_readOnly_boxed_1174_; uint8_t v_create_boxed_1175_; uint8_t v_immutable_boxed_1176_; lean_object* v_res_1177_; 
v_readOnly_boxed_1174_ = lean_unbox(v_readOnly_1170_);
v_create_boxed_1175_ = lean_unbox(v_create_1171_);
v_immutable_boxed_1176_ = lean_unbox(v_immutable_1172_);
v_res_1177_ = l_Lean_SQLite_Connection_open(v_path_1169_, v_readOnly_boxed_1174_, v_create_boxed_1175_, v_immutable_boxed_1176_);
return v_res_1177_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_openMemory(){
_start:
{
lean_object* v___x_1180_; uint32_t v___x_1181_; lean_object* v___x_1182_; 
v___x_1180_ = ((lean_object*)(l_Lean_SQLite_Connection_openMemory___closed__0));
v___x_1181_ = 6;
v___x_1182_ = lean_sqlite_open(v___x_1180_, v___x_1181_);
return v___x_1182_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_openMemory___boxed(lean_object* v_a_1183_){
_start:
{
lean_object* v_res_1184_; 
v_res_1184_ = l_Lean_SQLite_Connection_openMemory();
return v_res_1184_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_run(lean_object* v_db_1185_, lean_object* v_sql_1186_, lean_object* v_vs_1187_){
_start:
{
uint8_t v___x_1189_; lean_object* v___x_1190_; 
v___x_1189_ = 0;
v___x_1190_ = lean_sqlite_prepare(v_db_1185_, v_sql_1186_, v___x_1189_);
if (lean_obj_tag(v___x_1190_) == 0)
{
lean_object* v_a_1191_; lean_object* v___x_1192_; 
v_a_1191_ = lean_ctor_get(v___x_1190_, 0);
lean_inc(v_a_1191_);
lean_dec_ref_known(v___x_1190_, 1);
v___x_1192_ = l_Lean_SQLite_Statement_run(v_a_1191_, v_vs_1187_);
lean_dec(v_a_1191_);
return v___x_1192_;
}
else
{
lean_object* v_a_1193_; lean_object* v___x_1195_; uint8_t v_isShared_1196_; uint8_t v_isSharedCheck_1200_; 
v_a_1193_ = lean_ctor_get(v___x_1190_, 0);
v_isSharedCheck_1200_ = !lean_is_exclusive(v___x_1190_);
if (v_isSharedCheck_1200_ == 0)
{
v___x_1195_ = v___x_1190_;
v_isShared_1196_ = v_isSharedCheck_1200_;
goto v_resetjp_1194_;
}
else
{
lean_inc(v_a_1193_);
lean_dec(v___x_1190_);
v___x_1195_ = lean_box(0);
v_isShared_1196_ = v_isSharedCheck_1200_;
goto v_resetjp_1194_;
}
v_resetjp_1194_:
{
lean_object* v___x_1198_; 
if (v_isShared_1196_ == 0)
{
v___x_1198_ = v___x_1195_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v_a_1193_);
v___x_1198_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
return v___x_1198_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_run___boxed(lean_object* v_db_1201_, lean_object* v_sql_1202_, lean_object* v_vs_1203_, lean_object* v_a_1204_){
_start:
{
lean_object* v_res_1205_; 
v_res_1205_ = l_Lean_SQLite_Connection_run(v_db_1201_, v_sql_1202_, v_vs_1203_);
lean_dec_ref(v_vs_1203_);
lean_dec_ref(v_sql_1202_);
lean_dec(v_db_1201_);
return v_res_1205_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f___at___00Lean_SQLite_Connection_queryInt64_x3f_spec__0(lean_object* v_stmt_1208_, lean_object* v_vs_1209_){
_start:
{
lean_object* v_a_1212_; lean_object* v___x_1222_; lean_object* v___x_1224_; uint8_t v_isShared_1225_; uint8_t v_isSharedCheck_1262_; 
v___x_1222_ = l_Lean_SQLite_Statement_run___lam__0(v_stmt_1208_);
v_isSharedCheck_1262_ = !lean_is_exclusive(v___x_1222_);
if (v_isSharedCheck_1262_ == 0)
{
lean_object* v_unused_1263_; 
v_unused_1263_ = lean_ctor_get(v___x_1222_, 0);
lean_dec(v_unused_1263_);
v___x_1224_ = v___x_1222_;
v_isShared_1225_ = v_isSharedCheck_1262_;
goto v_resetjp_1223_;
}
else
{
lean_dec(v___x_1222_);
v___x_1224_ = lean_box(0);
v_isShared_1225_ = v_isSharedCheck_1262_;
goto v_resetjp_1223_;
}
v___jp_1211_:
{
lean_object* v___x_1213_; lean_object* v_a_1214_; lean_object* v___x_1216_; uint8_t v_isShared_1217_; uint8_t v_isSharedCheck_1221_; 
v___x_1213_ = lean_sqlite_reset(v_stmt_1208_);
v_a_1214_ = lean_ctor_get(v_a_1212_, 0);
v_isSharedCheck_1221_ = !lean_is_exclusive(v_a_1212_);
if (v_isSharedCheck_1221_ == 0)
{
v___x_1216_ = v_a_1212_;
v_isShared_1217_ = v_isSharedCheck_1221_;
goto v_resetjp_1215_;
}
else
{
lean_inc(v_a_1214_);
lean_dec(v_a_1212_);
v___x_1216_ = lean_box(0);
v_isShared_1217_ = v_isSharedCheck_1221_;
goto v_resetjp_1215_;
}
v_resetjp_1215_:
{
lean_object* v___x_1219_; 
if (v_isShared_1217_ == 0)
{
v___x_1219_ = v___x_1216_;
goto v_reusejp_1218_;
}
else
{
lean_object* v_reuseFailAlloc_1220_; 
v_reuseFailAlloc_1220_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1220_, 0, v_a_1214_);
v___x_1219_ = v_reuseFailAlloc_1220_;
goto v_reusejp_1218_;
}
v_reusejp_1218_:
{
return v___x_1219_;
}
}
}
v_resetjp_1223_:
{
lean_object* v___x_1226_; 
v___x_1226_ = l_Lean_SQLite_Statement_bindAll(v_stmt_1208_, v_vs_1209_);
if (lean_obj_tag(v___x_1226_) == 0)
{
lean_object* v___x_1227_; 
lean_dec_ref_known(v___x_1226_, 1);
v___x_1227_ = lean_sqlite_step(v_stmt_1208_);
if (lean_obj_tag(v___x_1227_) == 0)
{
lean_object* v_a_1228_; lean_object* v___x_1230_; uint8_t v_isShared_1231_; uint8_t v_isSharedCheck_1243_; 
v_a_1228_ = lean_ctor_get(v___x_1227_, 0);
v_isSharedCheck_1243_ = !lean_is_exclusive(v___x_1227_);
if (v_isSharedCheck_1243_ == 0)
{
v___x_1230_ = v___x_1227_;
v_isShared_1231_ = v_isSharedCheck_1243_;
goto v_resetjp_1229_;
}
else
{
lean_inc(v_a_1228_);
lean_dec(v___x_1227_);
v___x_1230_ = lean_box(0);
v_isShared_1231_ = v_isSharedCheck_1243_;
goto v_resetjp_1229_;
}
v_resetjp_1229_:
{
uint8_t v___x_1232_; 
v___x_1232_ = lean_unbox(v_a_1228_);
lean_dec(v_a_1228_);
if (v___x_1232_ == 0)
{
lean_object* v___x_1233_; 
lean_del_object(v___x_1230_);
lean_del_object(v___x_1224_);
v___x_1233_ = ((lean_object*)(l_Lean_SQLite_Statement_firstRow_x3f___at___00Lean_SQLite_Connection_queryInt64_x3f_spec__0___closed__0));
v_a_1212_ = v___x_1233_;
goto v___jp_1211_;
}
else
{
uint32_t v___x_1234_; uint64_t v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1238_; 
v___x_1234_ = 0;
v___x_1235_ = lean_sqlite_column_int64(v_stmt_1208_, v___x_1234_);
v___x_1236_ = lean_box_uint64(v___x_1235_);
if (v_isShared_1231_ == 0)
{
lean_ctor_set_tag(v___x_1230_, 1);
lean_ctor_set(v___x_1230_, 0, v___x_1236_);
v___x_1238_ = v___x_1230_;
goto v_reusejp_1237_;
}
else
{
lean_object* v_reuseFailAlloc_1242_; 
v_reuseFailAlloc_1242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1242_, 0, v___x_1236_);
v___x_1238_ = v_reuseFailAlloc_1242_;
goto v_reusejp_1237_;
}
v_reusejp_1237_:
{
lean_object* v___x_1240_; 
if (v_isShared_1225_ == 0)
{
lean_ctor_set(v___x_1224_, 0, v___x_1238_);
v___x_1240_ = v___x_1224_;
goto v_reusejp_1239_;
}
else
{
lean_object* v_reuseFailAlloc_1241_; 
v_reuseFailAlloc_1241_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1241_, 0, v___x_1238_);
v___x_1240_ = v_reuseFailAlloc_1241_;
goto v_reusejp_1239_;
}
v_reusejp_1239_:
{
v_a_1212_ = v___x_1240_;
goto v___jp_1211_;
}
}
}
}
}
else
{
lean_object* v_a_1244_; lean_object* v___x_1245_; lean_object* v___x_1247_; uint8_t v_isShared_1248_; uint8_t v_isSharedCheck_1252_; 
lean_del_object(v___x_1224_);
v_a_1244_ = lean_ctor_get(v___x_1227_, 0);
lean_inc(v_a_1244_);
lean_dec_ref_known(v___x_1227_, 1);
v___x_1245_ = l_Lean_SQLite_Statement_run___lam__0(v_stmt_1208_);
v_isSharedCheck_1252_ = !lean_is_exclusive(v___x_1245_);
if (v_isSharedCheck_1252_ == 0)
{
lean_object* v_unused_1253_; 
v_unused_1253_ = lean_ctor_get(v___x_1245_, 0);
lean_dec(v_unused_1253_);
v___x_1247_ = v___x_1245_;
v_isShared_1248_ = v_isSharedCheck_1252_;
goto v_resetjp_1246_;
}
else
{
lean_dec(v___x_1245_);
v___x_1247_ = lean_box(0);
v_isShared_1248_ = v_isSharedCheck_1252_;
goto v_resetjp_1246_;
}
v_resetjp_1246_:
{
lean_object* v___x_1250_; 
if (v_isShared_1248_ == 0)
{
lean_ctor_set_tag(v___x_1247_, 1);
lean_ctor_set(v___x_1247_, 0, v_a_1244_);
v___x_1250_ = v___x_1247_;
goto v_reusejp_1249_;
}
else
{
lean_object* v_reuseFailAlloc_1251_; 
v_reuseFailAlloc_1251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1251_, 0, v_a_1244_);
v___x_1250_ = v_reuseFailAlloc_1251_;
goto v_reusejp_1249_;
}
v_reusejp_1249_:
{
return v___x_1250_;
}
}
}
}
else
{
lean_object* v_a_1254_; lean_object* v___x_1256_; uint8_t v_isShared_1257_; uint8_t v_isSharedCheck_1261_; 
lean_del_object(v___x_1224_);
v_a_1254_ = lean_ctor_get(v___x_1226_, 0);
v_isSharedCheck_1261_ = !lean_is_exclusive(v___x_1226_);
if (v_isSharedCheck_1261_ == 0)
{
v___x_1256_ = v___x_1226_;
v_isShared_1257_ = v_isSharedCheck_1261_;
goto v_resetjp_1255_;
}
else
{
lean_inc(v_a_1254_);
lean_dec(v___x_1226_);
v___x_1256_ = lean_box(0);
v_isShared_1257_ = v_isSharedCheck_1261_;
goto v_resetjp_1255_;
}
v_resetjp_1255_:
{
lean_object* v___x_1259_; 
if (v_isShared_1257_ == 0)
{
v___x_1259_ = v___x_1256_;
goto v_reusejp_1258_;
}
else
{
lean_object* v_reuseFailAlloc_1260_; 
v_reuseFailAlloc_1260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1260_, 0, v_a_1254_);
v___x_1259_ = v_reuseFailAlloc_1260_;
goto v_reusejp_1258_;
}
v_reusejp_1258_:
{
return v___x_1259_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Statement_firstRow_x3f___at___00Lean_SQLite_Connection_queryInt64_x3f_spec__0___boxed(lean_object* v_stmt_1264_, lean_object* v_vs_1265_, lean_object* v_a_1266_){
_start:
{
lean_object* v_res_1267_; 
v_res_1267_ = l_Lean_SQLite_Statement_firstRow_x3f___at___00Lean_SQLite_Connection_queryInt64_x3f_spec__0(v_stmt_1264_, v_vs_1265_);
lean_dec_ref(v_vs_1265_);
lean_dec(v_stmt_1264_);
return v_res_1267_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_queryInt64_x3f(lean_object* v_db_1268_, lean_object* v_sql_1269_, lean_object* v_vs_1270_){
_start:
{
uint8_t v___x_1272_; lean_object* v___x_1273_; 
v___x_1272_ = 0;
v___x_1273_ = lean_sqlite_prepare(v_db_1268_, v_sql_1269_, v___x_1272_);
if (lean_obj_tag(v___x_1273_) == 0)
{
lean_object* v_a_1274_; lean_object* v___x_1275_; 
v_a_1274_ = lean_ctor_get(v___x_1273_, 0);
lean_inc(v_a_1274_);
lean_dec_ref_known(v___x_1273_, 1);
v___x_1275_ = l_Lean_SQLite_Statement_firstRow_x3f___at___00Lean_SQLite_Connection_queryInt64_x3f_spec__0(v_a_1274_, v_vs_1270_);
lean_dec(v_a_1274_);
return v___x_1275_;
}
else
{
lean_object* v_a_1276_; lean_object* v___x_1278_; uint8_t v_isShared_1279_; uint8_t v_isSharedCheck_1283_; 
v_a_1276_ = lean_ctor_get(v___x_1273_, 0);
v_isSharedCheck_1283_ = !lean_is_exclusive(v___x_1273_);
if (v_isSharedCheck_1283_ == 0)
{
v___x_1278_ = v___x_1273_;
v_isShared_1279_ = v_isSharedCheck_1283_;
goto v_resetjp_1277_;
}
else
{
lean_inc(v_a_1276_);
lean_dec(v___x_1273_);
v___x_1278_ = lean_box(0);
v_isShared_1279_ = v_isSharedCheck_1283_;
goto v_resetjp_1277_;
}
v_resetjp_1277_:
{
lean_object* v___x_1281_; 
if (v_isShared_1279_ == 0)
{
v___x_1281_ = v___x_1278_;
goto v_reusejp_1280_;
}
else
{
lean_object* v_reuseFailAlloc_1282_; 
v_reuseFailAlloc_1282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1282_, 0, v_a_1276_);
v___x_1281_ = v_reuseFailAlloc_1282_;
goto v_reusejp_1280_;
}
v_reusejp_1280_:
{
return v___x_1281_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_queryInt64_x3f___boxed(lean_object* v_db_1284_, lean_object* v_sql_1285_, lean_object* v_vs_1286_, lean_object* v_a_1287_){
_start:
{
lean_object* v_res_1288_; 
v_res_1288_ = l_Lean_SQLite_Connection_queryInt64_x3f(v_db_1284_, v_sql_1285_, v_vs_1286_);
lean_dec_ref(v_vs_1286_);
lean_dec_ref(v_sql_1285_);
lean_dec(v_db_1284_);
return v_res_1288_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withImmediateTransaction___redArg(lean_object* v_db_1292_, lean_object* v_act_1293_){
_start:
{
lean_object* v_a_1296_; lean_object* v___x_1317_; lean_object* v___x_1318_; 
v___x_1317_ = ((lean_object*)(l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__1));
v___x_1318_ = lean_sqlite_exec(v_db_1292_, v___x_1317_);
if (lean_obj_tag(v___x_1318_) == 0)
{
lean_object* v___x_1319_; 
lean_dec_ref_known(v___x_1318_, 1);
v___x_1319_ = lean_apply_1(v_act_1293_, lean_box(0));
if (lean_obj_tag(v___x_1319_) == 0)
{
lean_object* v_a_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; 
v_a_1320_ = lean_ctor_get(v___x_1319_, 0);
lean_inc(v_a_1320_);
lean_dec_ref_known(v___x_1319_, 1);
v___x_1321_ = ((lean_object*)(l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__2));
v___x_1322_ = lean_sqlite_exec(v_db_1292_, v___x_1321_);
if (lean_obj_tag(v___x_1322_) == 0)
{
lean_object* v___x_1324_; uint8_t v_isShared_1325_; uint8_t v_isSharedCheck_1329_; 
v_isSharedCheck_1329_ = !lean_is_exclusive(v___x_1322_);
if (v_isSharedCheck_1329_ == 0)
{
lean_object* v_unused_1330_; 
v_unused_1330_ = lean_ctor_get(v___x_1322_, 0);
lean_dec(v_unused_1330_);
v___x_1324_ = v___x_1322_;
v_isShared_1325_ = v_isSharedCheck_1329_;
goto v_resetjp_1323_;
}
else
{
lean_dec(v___x_1322_);
v___x_1324_ = lean_box(0);
v_isShared_1325_ = v_isSharedCheck_1329_;
goto v_resetjp_1323_;
}
v_resetjp_1323_:
{
lean_object* v___x_1327_; 
if (v_isShared_1325_ == 0)
{
lean_ctor_set(v___x_1324_, 0, v_a_1320_);
v___x_1327_ = v___x_1324_;
goto v_reusejp_1326_;
}
else
{
lean_object* v_reuseFailAlloc_1328_; 
v_reuseFailAlloc_1328_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1328_, 0, v_a_1320_);
v___x_1327_ = v_reuseFailAlloc_1328_;
goto v_reusejp_1326_;
}
v_reusejp_1326_:
{
return v___x_1327_;
}
}
}
else
{
lean_object* v_a_1331_; 
lean_dec(v_a_1320_);
v_a_1331_ = lean_ctor_get(v___x_1322_, 0);
lean_inc(v_a_1331_);
lean_dec_ref_known(v___x_1322_, 1);
v_a_1296_ = v_a_1331_;
goto v___jp_1295_;
}
}
else
{
lean_object* v_a_1332_; 
v_a_1332_ = lean_ctor_get(v___x_1319_, 0);
lean_inc(v_a_1332_);
lean_dec_ref_known(v___x_1319_, 1);
v_a_1296_ = v_a_1332_;
goto v___jp_1295_;
}
}
else
{
lean_object* v_a_1333_; lean_object* v___x_1335_; uint8_t v_isShared_1336_; uint8_t v_isSharedCheck_1340_; 
lean_dec_ref(v_act_1293_);
v_a_1333_ = lean_ctor_get(v___x_1318_, 0);
v_isSharedCheck_1340_ = !lean_is_exclusive(v___x_1318_);
if (v_isSharedCheck_1340_ == 0)
{
v___x_1335_ = v___x_1318_;
v_isShared_1336_ = v_isSharedCheck_1340_;
goto v_resetjp_1334_;
}
else
{
lean_inc(v_a_1333_);
lean_dec(v___x_1318_);
v___x_1335_ = lean_box(0);
v_isShared_1336_ = v_isSharedCheck_1340_;
goto v_resetjp_1334_;
}
v_resetjp_1334_:
{
lean_object* v___x_1338_; 
if (v_isShared_1336_ == 0)
{
v___x_1338_ = v___x_1335_;
goto v_reusejp_1337_;
}
else
{
lean_object* v_reuseFailAlloc_1339_; 
v_reuseFailAlloc_1339_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1339_, 0, v_a_1333_);
v___x_1338_ = v_reuseFailAlloc_1339_;
goto v_reusejp_1337_;
}
v_reusejp_1337_:
{
return v___x_1338_;
}
}
}
v___jp_1295_:
{
uint8_t v___x_1297_; 
v___x_1297_ = lean_sqlite_get_autocommit(v_db_1292_);
if (v___x_1297_ == 0)
{
lean_object* v___x_1298_; lean_object* v___x_1299_; 
v___x_1298_ = ((lean_object*)(l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__0));
v___x_1299_ = lean_sqlite_exec(v_db_1292_, v___x_1298_);
if (lean_obj_tag(v___x_1299_) == 0)
{
lean_object* v___x_1301_; uint8_t v_isShared_1302_; uint8_t v_isSharedCheck_1306_; 
v_isSharedCheck_1306_ = !lean_is_exclusive(v___x_1299_);
if (v_isSharedCheck_1306_ == 0)
{
lean_object* v_unused_1307_; 
v_unused_1307_ = lean_ctor_get(v___x_1299_, 0);
lean_dec(v_unused_1307_);
v___x_1301_ = v___x_1299_;
v_isShared_1302_ = v_isSharedCheck_1306_;
goto v_resetjp_1300_;
}
else
{
lean_dec(v___x_1299_);
v___x_1301_ = lean_box(0);
v_isShared_1302_ = v_isSharedCheck_1306_;
goto v_resetjp_1300_;
}
v_resetjp_1300_:
{
lean_object* v___x_1304_; 
if (v_isShared_1302_ == 0)
{
lean_ctor_set_tag(v___x_1301_, 1);
lean_ctor_set(v___x_1301_, 0, v_a_1296_);
v___x_1304_ = v___x_1301_;
goto v_reusejp_1303_;
}
else
{
lean_object* v_reuseFailAlloc_1305_; 
v_reuseFailAlloc_1305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1305_, 0, v_a_1296_);
v___x_1304_ = v_reuseFailAlloc_1305_;
goto v_reusejp_1303_;
}
v_reusejp_1303_:
{
return v___x_1304_;
}
}
}
else
{
lean_object* v___x_1309_; uint8_t v_isShared_1310_; uint8_t v_isSharedCheck_1314_; 
v_isSharedCheck_1314_ = !lean_is_exclusive(v___x_1299_);
if (v_isSharedCheck_1314_ == 0)
{
lean_object* v_unused_1315_; 
v_unused_1315_ = lean_ctor_get(v___x_1299_, 0);
lean_dec(v_unused_1315_);
v___x_1309_ = v___x_1299_;
v_isShared_1310_ = v_isSharedCheck_1314_;
goto v_resetjp_1308_;
}
else
{
lean_dec(v___x_1299_);
v___x_1309_ = lean_box(0);
v_isShared_1310_ = v_isSharedCheck_1314_;
goto v_resetjp_1308_;
}
v_resetjp_1308_:
{
lean_object* v___x_1312_; 
if (v_isShared_1310_ == 0)
{
lean_ctor_set(v___x_1309_, 0, v_a_1296_);
v___x_1312_ = v___x_1309_;
goto v_reusejp_1311_;
}
else
{
lean_object* v_reuseFailAlloc_1313_; 
v_reuseFailAlloc_1313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1313_, 0, v_a_1296_);
v___x_1312_ = v_reuseFailAlloc_1313_;
goto v_reusejp_1311_;
}
v_reusejp_1311_:
{
return v___x_1312_;
}
}
}
}
else
{
lean_object* v___x_1316_; 
v___x_1316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1316_, 0, v_a_1296_);
return v___x_1316_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withImmediateTransaction___redArg___boxed(lean_object* v_db_1341_, lean_object* v_act_1342_, lean_object* v_a_1343_){
_start:
{
lean_object* v_res_1344_; 
v_res_1344_ = l_Lean_SQLite_Connection_withImmediateTransaction___redArg(v_db_1341_, v_act_1342_);
lean_dec(v_db_1341_);
return v_res_1344_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withImmediateTransaction(lean_object* v_00_u03b1_1345_, lean_object* v_db_1346_, lean_object* v_act_1347_){
_start:
{
lean_object* v___x_1349_; 
v___x_1349_ = l_Lean_SQLite_Connection_withImmediateTransaction___redArg(v_db_1346_, v_act_1347_);
return v___x_1349_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withImmediateTransaction___boxed(lean_object* v_00_u03b1_1350_, lean_object* v_db_1351_, lean_object* v_act_1352_, lean_object* v_a_1353_){
_start:
{
lean_object* v_res_1354_; 
v_res_1354_ = l_Lean_SQLite_Connection_withImmediateTransaction(v_00_u03b1_1350_, v_db_1351_, v_act_1352_);
lean_dec(v_db_1351_);
return v_res_1354_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction___redArg___lam__0(lean_object* v_db_1355_, lean_object* v___x_1356_, lean_object* v_x_1357_){
_start:
{
lean_object* v___x_1359_; 
v___x_1359_ = lean_sqlite_exec(v_db_1355_, v___x_1356_);
if (lean_obj_tag(v___x_1359_) == 0)
{
return v___x_1359_;
}
else
{
lean_object* v___x_1361_; uint8_t v_isShared_1362_; uint8_t v_isSharedCheck_1367_; 
v_isSharedCheck_1367_ = !lean_is_exclusive(v___x_1359_);
if (v_isSharedCheck_1367_ == 0)
{
lean_object* v_unused_1368_; 
v_unused_1368_ = lean_ctor_get(v___x_1359_, 0);
lean_dec(v_unused_1368_);
v___x_1361_ = v___x_1359_;
v_isShared_1362_ = v_isSharedCheck_1367_;
goto v_resetjp_1360_;
}
else
{
lean_dec(v___x_1359_);
v___x_1361_ = lean_box(0);
v_isShared_1362_ = v_isSharedCheck_1367_;
goto v_resetjp_1360_;
}
v_resetjp_1360_:
{
lean_object* v___x_1363_; lean_object* v___x_1365_; 
v___x_1363_ = lean_box(0);
if (v_isShared_1362_ == 0)
{
lean_ctor_set_tag(v___x_1361_, 0);
lean_ctor_set(v___x_1361_, 0, v___x_1363_);
v___x_1365_ = v___x_1361_;
goto v_reusejp_1364_;
}
else
{
lean_object* v_reuseFailAlloc_1366_; 
v_reuseFailAlloc_1366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1366_, 0, v___x_1363_);
v___x_1365_ = v_reuseFailAlloc_1366_;
goto v_reusejp_1364_;
}
v_reusejp_1364_:
{
return v___x_1365_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction___redArg___lam__0___boxed(lean_object* v_db_1369_, lean_object* v___x_1370_, lean_object* v_x_1371_, lean_object* v___y_1372_){
_start:
{
lean_object* v_res_1373_; 
v_res_1373_ = l_Lean_SQLite_Connection_withReadTransaction___redArg___lam__0(v_db_1369_, v___x_1370_, v_x_1371_);
lean_dec(v_x_1371_);
lean_dec_ref(v___x_1370_);
lean_dec(v_db_1369_);
return v_res_1373_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction___redArg(lean_object* v_db_1375_, lean_object* v_act_1376_){
_start:
{
lean_object* v___x_1378_; lean_object* v___x_1379_; 
v___x_1378_ = ((lean_object*)(l_Lean_SQLite_Connection_withReadTransaction___redArg___closed__0));
v___x_1379_ = lean_sqlite_exec(v_db_1375_, v___x_1378_);
if (lean_obj_tag(v___x_1379_) == 0)
{
lean_object* v___x_1380_; lean_object* v_r_1381_; 
lean_dec_ref_known(v___x_1379_, 1);
v___x_1380_ = ((lean_object*)(l_Lean_SQLite_Connection_withImmediateTransaction___redArg___closed__2));
v_r_1381_ = lean_apply_1(v_act_1376_, lean_box(0));
if (lean_obj_tag(v_r_1381_) == 0)
{
lean_object* v_a_1382_; lean_object* v___x_1384_; uint8_t v_isShared_1385_; uint8_t v_isSharedCheck_1406_; 
v_a_1382_ = lean_ctor_get(v_r_1381_, 0);
v_isSharedCheck_1406_ = !lean_is_exclusive(v_r_1381_);
if (v_isSharedCheck_1406_ == 0)
{
v___x_1384_ = v_r_1381_;
v_isShared_1385_ = v_isSharedCheck_1406_;
goto v_resetjp_1383_;
}
else
{
lean_inc(v_a_1382_);
lean_dec(v_r_1381_);
v___x_1384_ = lean_box(0);
v_isShared_1385_ = v_isSharedCheck_1406_;
goto v_resetjp_1383_;
}
v_resetjp_1383_:
{
lean_object* v___x_1387_; 
lean_inc(v_a_1382_);
if (v_isShared_1385_ == 0)
{
lean_ctor_set_tag(v___x_1384_, 1);
v___x_1387_ = v___x_1384_;
goto v_reusejp_1386_;
}
else
{
lean_object* v_reuseFailAlloc_1405_; 
v_reuseFailAlloc_1405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1405_, 0, v_a_1382_);
v___x_1387_ = v_reuseFailAlloc_1405_;
goto v_reusejp_1386_;
}
v_reusejp_1386_:
{
lean_object* v___x_1388_; 
v___x_1388_ = l_Lean_SQLite_Connection_withReadTransaction___redArg___lam__0(v_db_1375_, v___x_1380_, v___x_1387_);
lean_dec_ref(v___x_1387_);
if (lean_obj_tag(v___x_1388_) == 0)
{
lean_object* v___x_1390_; uint8_t v_isShared_1391_; uint8_t v_isSharedCheck_1395_; 
v_isSharedCheck_1395_ = !lean_is_exclusive(v___x_1388_);
if (v_isSharedCheck_1395_ == 0)
{
lean_object* v_unused_1396_; 
v_unused_1396_ = lean_ctor_get(v___x_1388_, 0);
lean_dec(v_unused_1396_);
v___x_1390_ = v___x_1388_;
v_isShared_1391_ = v_isSharedCheck_1395_;
goto v_resetjp_1389_;
}
else
{
lean_dec(v___x_1388_);
v___x_1390_ = lean_box(0);
v_isShared_1391_ = v_isSharedCheck_1395_;
goto v_resetjp_1389_;
}
v_resetjp_1389_:
{
lean_object* v___x_1393_; 
if (v_isShared_1391_ == 0)
{
lean_ctor_set(v___x_1390_, 0, v_a_1382_);
v___x_1393_ = v___x_1390_;
goto v_reusejp_1392_;
}
else
{
lean_object* v_reuseFailAlloc_1394_; 
v_reuseFailAlloc_1394_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1394_, 0, v_a_1382_);
v___x_1393_ = v_reuseFailAlloc_1394_;
goto v_reusejp_1392_;
}
v_reusejp_1392_:
{
return v___x_1393_;
}
}
}
else
{
lean_object* v_a_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1404_; 
lean_dec(v_a_1382_);
v_a_1397_ = lean_ctor_get(v___x_1388_, 0);
v_isSharedCheck_1404_ = !lean_is_exclusive(v___x_1388_);
if (v_isSharedCheck_1404_ == 0)
{
v___x_1399_ = v___x_1388_;
v_isShared_1400_ = v_isSharedCheck_1404_;
goto v_resetjp_1398_;
}
else
{
lean_inc(v_a_1397_);
lean_dec(v___x_1388_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1404_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
lean_object* v___x_1402_; 
if (v_isShared_1400_ == 0)
{
v___x_1402_ = v___x_1399_;
goto v_reusejp_1401_;
}
else
{
lean_object* v_reuseFailAlloc_1403_; 
v_reuseFailAlloc_1403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1403_, 0, v_a_1397_);
v___x_1402_ = v_reuseFailAlloc_1403_;
goto v_reusejp_1401_;
}
v_reusejp_1401_:
{
return v___x_1402_;
}
}
}
}
}
}
else
{
lean_object* v_a_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; 
v_a_1407_ = lean_ctor_get(v_r_1381_, 0);
lean_inc(v_a_1407_);
lean_dec_ref_known(v_r_1381_, 1);
v___x_1408_ = lean_box(0);
v___x_1409_ = l_Lean_SQLite_Connection_withReadTransaction___redArg___lam__0(v_db_1375_, v___x_1380_, v___x_1408_);
if (lean_obj_tag(v___x_1409_) == 0)
{
lean_object* v___x_1411_; uint8_t v_isShared_1412_; uint8_t v_isSharedCheck_1416_; 
v_isSharedCheck_1416_ = !lean_is_exclusive(v___x_1409_);
if (v_isSharedCheck_1416_ == 0)
{
lean_object* v_unused_1417_; 
v_unused_1417_ = lean_ctor_get(v___x_1409_, 0);
lean_dec(v_unused_1417_);
v___x_1411_ = v___x_1409_;
v_isShared_1412_ = v_isSharedCheck_1416_;
goto v_resetjp_1410_;
}
else
{
lean_dec(v___x_1409_);
v___x_1411_ = lean_box(0);
v_isShared_1412_ = v_isSharedCheck_1416_;
goto v_resetjp_1410_;
}
v_resetjp_1410_:
{
lean_object* v___x_1414_; 
if (v_isShared_1412_ == 0)
{
lean_ctor_set_tag(v___x_1411_, 1);
lean_ctor_set(v___x_1411_, 0, v_a_1407_);
v___x_1414_ = v___x_1411_;
goto v_reusejp_1413_;
}
else
{
lean_object* v_reuseFailAlloc_1415_; 
v_reuseFailAlloc_1415_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1415_, 0, v_a_1407_);
v___x_1414_ = v_reuseFailAlloc_1415_;
goto v_reusejp_1413_;
}
v_reusejp_1413_:
{
return v___x_1414_;
}
}
}
else
{
lean_object* v_a_1418_; lean_object* v___x_1420_; uint8_t v_isShared_1421_; uint8_t v_isSharedCheck_1425_; 
lean_dec(v_a_1407_);
v_a_1418_ = lean_ctor_get(v___x_1409_, 0);
v_isSharedCheck_1425_ = !lean_is_exclusive(v___x_1409_);
if (v_isSharedCheck_1425_ == 0)
{
v___x_1420_ = v___x_1409_;
v_isShared_1421_ = v_isSharedCheck_1425_;
goto v_resetjp_1419_;
}
else
{
lean_inc(v_a_1418_);
lean_dec(v___x_1409_);
v___x_1420_ = lean_box(0);
v_isShared_1421_ = v_isSharedCheck_1425_;
goto v_resetjp_1419_;
}
v_resetjp_1419_:
{
lean_object* v___x_1423_; 
if (v_isShared_1421_ == 0)
{
v___x_1423_ = v___x_1420_;
goto v_reusejp_1422_;
}
else
{
lean_object* v_reuseFailAlloc_1424_; 
v_reuseFailAlloc_1424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1424_, 0, v_a_1418_);
v___x_1423_ = v_reuseFailAlloc_1424_;
goto v_reusejp_1422_;
}
v_reusejp_1422_:
{
return v___x_1423_;
}
}
}
}
}
else
{
lean_object* v_a_1426_; lean_object* v___x_1428_; uint8_t v_isShared_1429_; uint8_t v_isSharedCheck_1433_; 
lean_dec_ref(v_act_1376_);
v_a_1426_ = lean_ctor_get(v___x_1379_, 0);
v_isSharedCheck_1433_ = !lean_is_exclusive(v___x_1379_);
if (v_isSharedCheck_1433_ == 0)
{
v___x_1428_ = v___x_1379_;
v_isShared_1429_ = v_isSharedCheck_1433_;
goto v_resetjp_1427_;
}
else
{
lean_inc(v_a_1426_);
lean_dec(v___x_1379_);
v___x_1428_ = lean_box(0);
v_isShared_1429_ = v_isSharedCheck_1433_;
goto v_resetjp_1427_;
}
v_resetjp_1427_:
{
lean_object* v___x_1431_; 
if (v_isShared_1429_ == 0)
{
v___x_1431_ = v___x_1428_;
goto v_reusejp_1430_;
}
else
{
lean_object* v_reuseFailAlloc_1432_; 
v_reuseFailAlloc_1432_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1432_, 0, v_a_1426_);
v___x_1431_ = v_reuseFailAlloc_1432_;
goto v_reusejp_1430_;
}
v_reusejp_1430_:
{
return v___x_1431_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction___redArg___boxed(lean_object* v_db_1434_, lean_object* v_act_1435_, lean_object* v_a_1436_){
_start:
{
lean_object* v_res_1437_; 
v_res_1437_ = l_Lean_SQLite_Connection_withReadTransaction___redArg(v_db_1434_, v_act_1435_);
lean_dec(v_db_1434_);
return v_res_1437_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction(lean_object* v_00_u03b1_1438_, lean_object* v_db_1439_, lean_object* v_act_1440_){
_start:
{
lean_object* v___x_1442_; 
v___x_1442_ = l_Lean_SQLite_Connection_withReadTransaction___redArg(v_db_1439_, v_act_1440_);
return v___x_1442_;
}
}
LEAN_EXPORT lean_object* l_Lean_SQLite_Connection_withReadTransaction___boxed(lean_object* v_00_u03b1_1443_, lean_object* v_db_1444_, lean_object* v_act_1445_, lean_object* v_a_1446_){
_start:
{
lean_object* v_res_1447_; 
v_res_1447_ = l_Lean_SQLite_Connection_withReadTransaction(v_00_u03b1_1443_, v_db_1444_, v_act_1445_);
lean_dec(v_db_1444_);
return v_res_1447_;
}
}
lean_object* runtime_initialize_Init_System_IO(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ByteArray_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_SInt_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Float(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Csimp(uint8_t builtin);
lean_object* runtime_initialize_Init_System_Uri(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_SQLite(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ByteArray_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_SInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Float(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Csimp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_Uri(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_SQLite_ResultCode_error = _init_l_Lean_SQLite_ResultCode_error();
l_Lean_SQLite_ResultCode_busy = _init_l_Lean_SQLite_ResultCode_busy();
l_Lean_SQLite_ResultCode_locked = _init_l_Lean_SQLite_ResultCode_locked();
l_Lean_SQLite_ResultCode_interrupt = _init_l_Lean_SQLite_ResultCode_interrupt();
l_Lean_SQLite_ResultCode_ioErr = _init_l_Lean_SQLite_ResultCode_ioErr();
l_Lean_SQLite_ResultCode_corrupt = _init_l_Lean_SQLite_ResultCode_corrupt();
l_Lean_SQLite_ResultCode_tooBig = _init_l_Lean_SQLite_ResultCode_tooBig();
l_Lean_SQLite_ResultCode_full = _init_l_Lean_SQLite_ResultCode_full();
l_Lean_SQLite_ResultCode_cantOpen = _init_l_Lean_SQLite_ResultCode_cantOpen();
l_Lean_SQLite_ResultCode_constraint = _init_l_Lean_SQLite_ResultCode_constraint();
l_Lean_SQLite_ResultCode_notADb = _init_l_Lean_SQLite_ResultCode_notADb();
l_Lean_SQLite_ConnectionImpl = _init_l_Lean_SQLite_ConnectionImpl();
l_Lean_SQLite_StatementImpl = _init_l_Lean_SQLite_StatementImpl();
l_Lean_SQLite_OpenFlags_readOnly = _init_l_Lean_SQLite_OpenFlags_readOnly();
l_Lean_SQLite_OpenFlags_readWrite = _init_l_Lean_SQLite_OpenFlags_readWrite();
l_Lean_SQLite_OpenFlags_create = _init_l_Lean_SQLite_OpenFlags_create();
l_Lean_SQLite_Limit_length = _init_l_Lean_SQLite_Limit_length();
l_Lean_SQLite_instInhabitedColumnType_default = _init_l_Lean_SQLite_instInhabitedColumnType_default();
l_Lean_SQLite_instInhabitedColumnType = _init_l_Lean_SQLite_instInhabitedColumnType();
l_Lean_SQLite_instInhabitedValue_default = _init_l_Lean_SQLite_instInhabitedValue_default();
lean_mark_persistent(l_Lean_SQLite_instInhabitedValue_default);
l_Lean_SQLite_instInhabitedValue = _init_l_Lean_SQLite_instInhabitedValue();
lean_mark_persistent(l_Lean_SQLite_instInhabitedValue);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_SQLite(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_System_IO(uint8_t builtin);
lean_object* initialize_Init_Data_ByteArray_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_SInt_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Float(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Init_Data_Range(uint8_t builtin);
lean_object* initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_Csimp(uint8_t builtin);
lean_object* initialize_Init_System_Uri(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_SQLite(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ByteArray_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_SInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Float(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Csimp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_System_Uri(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_SQLite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_SQLite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_SQLite(builtin);
}
#ifdef __cplusplus
}
#endif
