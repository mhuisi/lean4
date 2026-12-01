// Lean compiler output
// Module: Lean.Server.Ilean
// Imports: public import Lean.Data.Lsp.Internal public import Lean.Data.Json.FromToJson.Basic import Std.Data.HashMap.Basic import Init.Data.ByteArray.Extra import Init.While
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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Lsp_RefIdent_fromJson_x3f(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Lean_Json_getNat_x3f(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Json_getStr_x3f(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
uint8_t l_Lean_Lsp_instOrdRefIdent_ord(lean_object*, lean_object*);
uint32_t lean_uint8_to_uint32(uint8_t);
uint32_t lean_uint32_shift_left(uint32_t, uint32_t);
uint32_t lean_uint32_lor(uint32_t, uint32_t);
uint64_t lean_uint32_to_uint64(uint32_t);
uint64_t lean_uint64_shift_left(uint64_t, uint64_t);
uint64_t lean_uint64_lor(uint64_t, uint64_t);
lean_object* lean_byte_array_size(lean_object*);
lean_object* lean_string_to_utf8(lean_object*);
lean_object* l_ByteArray_extract(lean_object*, lean_object*, lean_object*);
uint8_t lean_sarray_dec_eq(lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_add(uint64_t, uint64_t);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
uint64_t lean_byte_array_hash(lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_string_validate_utf8(lean_object*);
lean_object* lean_string_from_utf8_unchecked(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint32_t lean_uint32_land(uint32_t, uint32_t);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Lsp_RefInfo_Location_mk(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_compare(lean_object*, lean_object*);
lean_object* l_String_toName(lean_object*);
lean_object* lean_byte_array_push(lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint64_t lean_string_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint32_t lean_uint32_of_nat(lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* l_Lean_Json_getObj_x3f(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint32_t lean_uint64_to_uint32(uint64_t);
uint8_t lean_uint32_to_uint8(uint32_t);
uint32_t lean_uint32_shift_right(uint32_t, uint32_t);
lean_object* lean_string_length(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_uint64_to_nat(uint64_t);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Json_getBool_x3f(lean_object*);
lean_object* l_Lean_Lsp_RefInfo_Location_range(lean_object*);
uint32_t lean_uint32_add(uint32_t, uint32_t);
lean_object* l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* l_Lean_Name_fromJson_x3f(lean_object*);
lean_object* l_Lean_Json_getArr_x3f(lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* l_Lean_Lsp_DeclInfo_range(lean_object*);
lean_object* l_Lean_Lsp_DeclInfo_selectionRange(lean_object*);
extern lean_object* l_ByteArray_empty;
lean_object* lean_byte_array_copy_slice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_IO_FS_readBinFile(lean_object*);
uint32_t lean_io_process_get_pid();
lean_object* l_System_FilePath_addExtension(lean_object*, lean_object*);
lean_object* lean_io_remove_file(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_IO_FS_writeBinFile(lean_object*, lean_object*);
lean_object* lean_io_replace_file(lean_object*, lean_object*);
lean_object* lean_io_prim_handle_mk(lean_object*, uint8_t);
lean_object* lean_io_prim_handle_read(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Expected array, got other JSON type"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__0_value;
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__1 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__9___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Expected list of length 8, not length "};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Expected list"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__1_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__1_value)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__2_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__7_spec__14(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__7_spec__14___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__7(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__8(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6_spec__9___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6_spec__9___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6_spec__9(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Expected list of length 4 or 5, not "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "usages"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "definition"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected even-length array"};
static const lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___closed__0 = (const lean_object*)&l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___closed__0_value;
static const lean_ctor_object l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___closed__0_value)}};
static const lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___closed__1 = (const lean_object*)&l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "module"};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__0 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__0_value;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__1 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__1_value;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Server"};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__2 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__2_value;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Ilean"};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__3 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__3_value;
static const lean_ctor_object l_Lean_Server_instFromJsonIlean_fromJson___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Server_instFromJsonIlean_fromJson___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__4_value_aux_0),((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(251, 1, 140, 35, 91, 244, 83, 213)}};
static const lean_ctor_object l_Lean_Server_instFromJsonIlean_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__4_value_aux_1),((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__3_value),LEAN_SCALAR_PTR_LITERAL(244, 170, 53, 225, 48, 57, 13, 173)}};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__4 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__4_value;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__5;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__6 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__6_value;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__7;
static const lean_ctor_object l_Lean_Server_instFromJsonIlean_fromJson___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(119, 13, 181, 135, 119, 7, 66, 71)}};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__8 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__8_value;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__9;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__10;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__11 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__11_value;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__12;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "directImports"};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__13 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__13_value;
static const lean_ctor_object l_Lean_Server_instFromJsonIlean_fromJson___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__13_value),LEAN_SCALAR_PTR_LITERAL(113, 107, 65, 139, 239, 150, 173, 242)}};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__14 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__14_value;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__15;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__16;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__17;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "references"};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__18 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__18_value;
static const lean_ctor_object l_Lean_Server_instFromJsonIlean_fromJson___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__18_value),LEAN_SCALAR_PTR_LITERAL(52, 234, 189, 66, 81, 216, 208, 197)}};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__19 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__19_value;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__20;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__21;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__22;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "decls"};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__23 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__23_value;
static const lean_ctor_object l_Lean_Server_instFromJsonIlean_fromJson___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__23_value),LEAN_SCALAR_PTR_LITERAL(44, 160, 58, 0, 137, 124, 237, 95)}};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__24 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__24_value;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__25;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__26;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__27;
LEAN_EXPORT lean_object* l_Lean_Server_instFromJsonIlean_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_instFromJsonIlean___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_instFromJsonIlean_fromJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_instFromJsonIlean___closed__0 = (const lean_object*)&l_Lean_Server_instFromJsonIlean___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instFromJsonIlean = (const lean_object*)&l_Lean_Server_instFromJsonIlean___closed__0_value;
LEAN_EXPORT uint32_t l_Lean_Server_Ilean_formatVersion;
static const lean_string_object l_Lean_Server_Ilean_magic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "ileanbin"};
static const lean_object* l_Lean_Server_Ilean_magic___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_magic___closed__0_value;
static lean_once_cell_t l_Lean_Server_Ilean_magic___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_magic___closed__1;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_magic;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_headerSize;
static const lean_ctor_object l_Lean_Server_Ilean_instInhabitedHeader_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 24, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Server_Ilean_instInhabitedHeader_default___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_instInhabitedHeader_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_Ilean_instInhabitedHeader_default = (const lean_object*)&l_Lean_Server_Ilean_instInhabitedHeader_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_Ilean_instInhabitedHeader = (const lean_object*)&l_Lean_Server_Ilean_instInhabitedHeader_default___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Server_Ilean_instBEqHeader_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instBEqHeader_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_Ilean_instBEqHeader___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_Ilean_instBEqHeader_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_Ilean_instBEqHeader___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_instBEqHeader___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_Ilean_instBEqHeader = (const lean_object*)&l_Lean_Server_Ilean_instBEqHeader___closed__0_value;
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Server_Ilean_instReprHeader_repr_spec__0(lean_object*);
static const lean_string_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__0_value;
static const lean_string_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "version"};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__2 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__2_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__3 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__4 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__5 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__3_value),((lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__6 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__7;
static const lean_string_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__8 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__8_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__9 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__9_value;
static const lean_string_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "contentHash"};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__10 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__10_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__10_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__11 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__11_value;
static lean_once_cell_t l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__12;
static const lean_string_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "bodySize"};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__13 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__13_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__13_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__14 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__14_value;
static lean_once_cell_t l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__15;
static const lean_string_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__16 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__16_value;
static lean_once_cell_t l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__17;
static lean_once_cell_t l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__18;
static const lean_ctor_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__19 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__19_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__16_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__20 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__20_value;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprHeader_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprHeader_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_Ilean_instReprHeader___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_Ilean_instReprHeader_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_Ilean_instReprHeader___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_Ilean_instReprHeader = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_badMagic_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_badMagic_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_badVersion_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_badVersion_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_truncated_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_truncated_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_hashMismatch_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_hashMismatch_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_malformed_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_malformed_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instInhabitedReadError_default;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instInhabitedReadError;
LEAN_EXPORT uint8_t l_Lean_Server_Ilean_instBEqReadError_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instBEqReadError_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_Ilean_instBEqReadError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_Ilean_instBEqReadError_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_Ilean_instBEqReadError___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_instBEqReadError___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_Ilean_instBEqReadError = (const lean_object*)&l_Lean_Server_Ilean_instBEqReadError___closed__0_value;
static const lean_string_object l_Lean_Server_Ilean_instReprReadError_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Lean.Server.Ilean.ReadError.hashMismatch"};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__0_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprReadError_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__0_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__1 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__1_value;
static const lean_string_object l_Lean_Server_Ilean_instReprReadError_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Lean.Server.Ilean.ReadError.truncated"};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__2 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__2_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprReadError_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__2_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__3 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__3_value;
static const lean_string_object l_Lean_Server_Ilean_instReprReadError_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Lean.Server.Ilean.ReadError.badMagic"};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__4 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__4_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprReadError_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__4_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__5 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__5_value;
static lean_once_cell_t l_Lean_Server_Ilean_instReprReadError_repr___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__6;
static lean_once_cell_t l_Lean_Server_Ilean_instReprReadError_repr___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__7;
static const lean_string_object l_Lean_Server_Ilean_instReprReadError_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Lean.Server.Ilean.ReadError.badVersion"};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__8 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__8_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprReadError_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__8_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__9 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__9_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprReadError_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__10 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__10_value;
static const lean_string_object l_Lean_Server_Ilean_instReprReadError_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Lean.Server.Ilean.ReadError.malformed"};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__11 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__11_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprReadError_repr___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__11_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__12 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__12_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprReadError_repr___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__12_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__13 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__13_value;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprReadError_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprReadError_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_Ilean_instReprReadError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_Ilean_instReprReadError_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_Ilean_instReprReadError___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_Ilean_instReprReadError = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError___closed__0_value;
static const lean_string_object l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "not a binary .ilean file"};
static const lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__0_value;
static const lean_string_object l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "unsupported .ilean format version "};
static const lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__1 = (const lean_object*)&l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__1_value;
static const lean_string_object l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = " (expected "};
static const lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__2 = (const lean_object*)&l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__2_value;
static const lean_string_object l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "7"};
static const lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__3 = (const lean_object*)&l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__3_value;
static const lean_string_object l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__4 = (const lean_object*)&l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__4_value;
static const lean_string_object l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "truncated .ilean file"};
static const lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__5 = (const lean_object*)&l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__5_value;
static const lean_string_object l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = ".ilean content does not match its hash"};
static const lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__6 = (const lean_object*)&l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__6_value;
static const lean_string_object l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "malformed .ilean file: "};
static const lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__7 = (const lean_object*)&l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Server_Ilean_instToStringReadError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_Ilean_instToStringReadError___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_Ilean_instToStringReadError___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_instToStringReadError___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_Ilean_instToStringReadError = (const lean_object*)&l_Lean_Server_Ilean_instToStringReadError___closed__0_value;
LEAN_EXPORT uint32_t l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_clampU32(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_clampU32___boxed(lean_object*);
LEAN_EXPORT uint32_t l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_noString;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushU32(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushU32___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushU64(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushU64___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushNat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushNat___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushRange(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushRange___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encodeBody___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Ilean_encodeBody_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Ilean_encodeBody_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__1(uint32_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_Ilean_encodeBody_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Server_Ilean_encodeBody___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeBody___closed__0;
static lean_once_cell_t l_Lean_Server_Ilean_encodeBody___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeBody___closed__1;
static const lean_array_object l_Lean_Server_Ilean_encodeBody___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_Ilean_encodeBody___closed__2 = (const lean_object*)&l_Lean_Server_Ilean_encodeBody___closed__2_value;
static lean_once_cell_t l_Lean_Server_Ilean_encodeBody___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeBody___closed__3;
static const lean_closure_object l_Lean_Server_Ilean_encodeBody___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_Ilean_encodeBody___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_Ilean_encodeBody___closed__4 = (const lean_object*)&l_Lean_Server_Ilean_encodeBody___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encodeBody___closed__5___boxed__const__1;
static lean_once_cell_t l_Lean_Server_Ilean_encodeBody___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeBody___closed__5;
static lean_once_cell_t l_Lean_Server_Ilean_encodeBody___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeBody___closed__6;
static lean_once_cell_t l_Lean_Server_Ilean_encodeBody___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeBody___closed__7;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encodeBody(lean_object*);
static lean_once_cell_t l_Lean_Server_Ilean_encodeHeader___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeHeader___closed__0;
static lean_once_cell_t l_Lean_Server_Ilean_encodeHeader___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeHeader___closed__1;
static lean_once_cell_t l_Lean_Server_Ilean_encodeHeader___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeHeader___closed__2;
static lean_once_cell_t l_Lean_Server_Ilean_encodeHeader___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeHeader___closed__3;
static lean_once_cell_t l_Lean_Server_Ilean_encodeHeader___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeHeader___closed__4;
static lean_once_cell_t l_Lean_Server_Ilean_encodeHeader___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeHeader___closed__5;
static lean_once_cell_t l_Lean_Server_Ilean_encodeHeader___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeHeader___closed__6;
static lean_once_cell_t l_Lean_Server_Ilean_encodeHeader___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeHeader___closed__7;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encodeHeader(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encodeHeader___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encode(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint32_t l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU64(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU64___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Server_Ilean_decodeHeader___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Server_Ilean_decodeHeader___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_decodeHeader___closed__0_value;
static lean_once_cell_t l_Lean_Server_Ilean_decodeHeader___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_decodeHeader___closed__1;
static const lean_ctor_object l_Lean_Server_Ilean_decodeHeader___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Lean_Server_Ilean_decodeHeader___closed__2 = (const lean_object*)&l_Lean_Server_Ilean_decodeHeader___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_decodeHeader(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_decodeHeader___boxed(lean_object*);
static const lean_string_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = " extends past the end of the file"};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need___closed__0 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_count(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_count___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "range"};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange___closed__0 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange(lean_object*);
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = " has an invalid string index "};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___lam__0(lean_object*, uint32_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__0_value;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "ident has an invalid kind "};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5_spec__7___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "declaration"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5_spec__7___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5_spec__7___redArg___closed__0_value;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5_spec__7___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "declaration has an invalid string index "};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5_spec__7___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5_spec__7___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "reference"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___redArg___closed__0_value;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "reference has an invalid ident index "};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___redArg___closed__1_value;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "parent has an invalid string index "};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "string"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__0_value;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "string is not valid UTF-8"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__1_value)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__2_value)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__3 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__3_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "import"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1_spec__1___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1_spec__1___redArg___closed__0_value;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "import has an invalid string index "};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1_spec__1___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1_spec__1___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "string table"};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__0 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__0_value;
static const lean_string_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "module name"};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__1 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__1_value;
static const lean_string_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "module name has an invalid string index "};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__2 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__2_value;
static const lean_string_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "imports"};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__3 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__3_value;
static const lean_string_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "idents"};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__4 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__4_value;
static const lean_array_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__5 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__5_value;
static const lean_ctor_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__5_value)}};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__6 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__6_value;
static const lean_string_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "declarations"};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__7 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__7_value;
static const lean_string_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "unexpected data after the declarations"};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__8 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__8_value;
static const lean_ctor_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__8_value)}};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__9 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__9_value;
static const lean_ctor_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__9_value)}};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__10 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__10_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_decodeBody(lean_object*);
static const lean_ctor_object l_Lean_Server_Ilean_decode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Lean_Server_Ilean_decode___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_decode___closed__0_value;
static const lean_ctor_object l_Lean_Server_Ilean_decode___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l_Lean_Server_Ilean_decode___closed__1 = (const lean_object*)&l_Lean_Server_Ilean_decode___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_decode(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_decode___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_readHeader(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_readHeader___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_read(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_read___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_Ilean_write___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "tmp."};
static const lean_object* l_Lean_Server_Ilean_write___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_write___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_write(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_write___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0(lean_object* v_j_1_, lean_object* v_k_2_){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; 
v___x_3_ = l_Lean_Json_getObjValD(v_j_1_, v_k_2_);
v___x_4_ = l_Lean_Name_fromJson_x3f(v___x_3_);
return v___x_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0___boxed(lean_object* v_j_5_, lean_object* v_k_6_){
_start:
{
lean_object* v_res_7_; 
v_res_7_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0(v_j_5_, v_k_6_);
lean_dec_ref(v_k_6_);
return v_res_7_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2(size_t v_sz_11_, size_t v_i_12_, lean_object* v_bs_13_){
_start:
{
uint8_t v___x_16_; 
v___x_16_ = lean_usize_dec_lt(v_i_12_, v_sz_11_);
if (v___x_16_ == 0)
{
lean_object* v___x_17_; 
v___x_17_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_17_, 0, v_bs_13_);
return v___x_17_;
}
else
{
lean_object* v_v_18_; 
v_v_18_ = lean_array_uget_borrowed(v_bs_13_, v_i_12_);
if (lean_obj_tag(v_v_18_) == 4)
{
lean_object* v_elems_19_; lean_object* v___x_20_; lean_object* v___x_21_; uint8_t v___x_22_; 
v_elems_19_ = lean_ctor_get(v_v_18_, 0);
v___x_20_ = lean_array_get_size(v_elems_19_);
v___x_21_ = lean_unsigned_to_nat(4u);
v___x_22_ = lean_nat_dec_eq(v___x_20_, v___x_21_);
if (v___x_22_ == 0)
{
lean_dec_ref(v_bs_13_);
goto v___jp_14_;
}
else
{
lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; 
v___x_23_ = lean_unsigned_to_nat(0u);
v___x_24_ = lean_array_fget_borrowed(v_elems_19_, v___x_23_);
lean_inc(v___x_24_);
v___x_25_ = l_Lean_Json_getStr_x3f(v___x_24_);
if (lean_obj_tag(v___x_25_) == 0)
{
lean_object* v_a_26_; lean_object* v___x_28_; uint8_t v_isShared_29_; uint8_t v_isSharedCheck_33_; 
lean_dec_ref(v_bs_13_);
v_a_26_ = lean_ctor_get(v___x_25_, 0);
v_isSharedCheck_33_ = !lean_is_exclusive(v___x_25_);
if (v_isSharedCheck_33_ == 0)
{
v___x_28_ = v___x_25_;
v_isShared_29_ = v_isSharedCheck_33_;
goto v_resetjp_27_;
}
else
{
lean_inc(v_a_26_);
lean_dec(v___x_25_);
v___x_28_ = lean_box(0);
v_isShared_29_ = v_isSharedCheck_33_;
goto v_resetjp_27_;
}
v_resetjp_27_:
{
lean_object* v___x_31_; 
if (v_isShared_29_ == 0)
{
v___x_31_ = v___x_28_;
goto v_reusejp_30_;
}
else
{
lean_object* v_reuseFailAlloc_32_; 
v_reuseFailAlloc_32_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_32_, 0, v_a_26_);
v___x_31_ = v_reuseFailAlloc_32_;
goto v_reusejp_30_;
}
v_reusejp_30_:
{
return v___x_31_;
}
}
}
else
{
lean_object* v_a_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; 
v_a_34_ = lean_ctor_get(v___x_25_, 0);
lean_inc(v_a_34_);
lean_dec_ref_known(v___x_25_, 1);
v___x_35_ = lean_unsigned_to_nat(1u);
v___x_36_ = lean_array_fget_borrowed(v_elems_19_, v___x_35_);
v___x_37_ = l_Lean_Json_getBool_x3f(v___x_36_);
if (lean_obj_tag(v___x_37_) == 0)
{
lean_object* v_a_38_; lean_object* v___x_40_; uint8_t v_isShared_41_; uint8_t v_isSharedCheck_45_; 
lean_dec(v_a_34_);
lean_dec_ref(v_bs_13_);
v_a_38_ = lean_ctor_get(v___x_37_, 0);
v_isSharedCheck_45_ = !lean_is_exclusive(v___x_37_);
if (v_isSharedCheck_45_ == 0)
{
v___x_40_ = v___x_37_;
v_isShared_41_ = v_isSharedCheck_45_;
goto v_resetjp_39_;
}
else
{
lean_inc(v_a_38_);
lean_dec(v___x_37_);
v___x_40_ = lean_box(0);
v_isShared_41_ = v_isSharedCheck_45_;
goto v_resetjp_39_;
}
v_resetjp_39_:
{
lean_object* v___x_43_; 
if (v_isShared_41_ == 0)
{
v___x_43_ = v___x_40_;
goto v_reusejp_42_;
}
else
{
lean_object* v_reuseFailAlloc_44_; 
v_reuseFailAlloc_44_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_44_, 0, v_a_38_);
v___x_43_ = v_reuseFailAlloc_44_;
goto v_reusejp_42_;
}
v_reusejp_42_:
{
return v___x_43_;
}
}
}
else
{
lean_object* v_a_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; 
v_a_46_ = lean_ctor_get(v___x_37_, 0);
lean_inc(v_a_46_);
lean_dec_ref_known(v___x_37_, 1);
v___x_47_ = lean_unsigned_to_nat(2u);
v___x_48_ = lean_array_fget_borrowed(v_elems_19_, v___x_47_);
v___x_49_ = l_Lean_Json_getBool_x3f(v___x_48_);
if (lean_obj_tag(v___x_49_) == 0)
{
lean_object* v_a_50_; lean_object* v___x_52_; uint8_t v_isShared_53_; uint8_t v_isSharedCheck_57_; 
lean_dec(v_a_46_);
lean_dec(v_a_34_);
lean_dec_ref(v_bs_13_);
v_a_50_ = lean_ctor_get(v___x_49_, 0);
v_isSharedCheck_57_ = !lean_is_exclusive(v___x_49_);
if (v_isSharedCheck_57_ == 0)
{
v___x_52_ = v___x_49_;
v_isShared_53_ = v_isSharedCheck_57_;
goto v_resetjp_51_;
}
else
{
lean_inc(v_a_50_);
lean_dec(v___x_49_);
v___x_52_ = lean_box(0);
v_isShared_53_ = v_isSharedCheck_57_;
goto v_resetjp_51_;
}
v_resetjp_51_:
{
lean_object* v___x_55_; 
if (v_isShared_53_ == 0)
{
v___x_55_ = v___x_52_;
goto v_reusejp_54_;
}
else
{
lean_object* v_reuseFailAlloc_56_; 
v_reuseFailAlloc_56_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_56_, 0, v_a_50_);
v___x_55_ = v_reuseFailAlloc_56_;
goto v_reusejp_54_;
}
v_reusejp_54_:
{
return v___x_55_;
}
}
}
else
{
lean_object* v_a_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; 
v_a_58_ = lean_ctor_get(v___x_49_, 0);
lean_inc(v_a_58_);
lean_dec_ref_known(v___x_49_, 1);
v___x_59_ = lean_unsigned_to_nat(3u);
v___x_60_ = lean_array_fget_borrowed(v_elems_19_, v___x_59_);
v___x_61_ = l_Lean_Json_getBool_x3f(v___x_60_);
if (lean_obj_tag(v___x_61_) == 0)
{
lean_object* v_a_62_; lean_object* v___x_64_; uint8_t v_isShared_65_; uint8_t v_isSharedCheck_69_; 
lean_dec(v_a_58_);
lean_dec(v_a_46_);
lean_dec(v_a_34_);
lean_dec_ref(v_bs_13_);
v_a_62_ = lean_ctor_get(v___x_61_, 0);
v_isSharedCheck_69_ = !lean_is_exclusive(v___x_61_);
if (v_isSharedCheck_69_ == 0)
{
v___x_64_ = v___x_61_;
v_isShared_65_ = v_isSharedCheck_69_;
goto v_resetjp_63_;
}
else
{
lean_inc(v_a_62_);
lean_dec(v___x_61_);
v___x_64_ = lean_box(0);
v_isShared_65_ = v_isSharedCheck_69_;
goto v_resetjp_63_;
}
v_resetjp_63_:
{
lean_object* v___x_67_; 
if (v_isShared_65_ == 0)
{
v___x_67_ = v___x_64_;
goto v_reusejp_66_;
}
else
{
lean_object* v_reuseFailAlloc_68_; 
v_reuseFailAlloc_68_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_68_, 0, v_a_62_);
v___x_67_ = v_reuseFailAlloc_68_;
goto v_reusejp_66_;
}
v_reusejp_66_:
{
return v___x_67_;
}
}
}
else
{
lean_object* v_a_70_; lean_object* v_bs_x27_71_; lean_object* v___x_72_; uint8_t v___x_73_; uint8_t v___x_74_; uint8_t v___x_75_; size_t v___x_76_; size_t v___x_77_; lean_object* v___x_78_; 
v_a_70_ = lean_ctor_get(v___x_61_, 0);
lean_inc(v_a_70_);
lean_dec_ref_known(v___x_61_, 1);
v_bs_x27_71_ = lean_array_uset(v_bs_13_, v_i_12_, v___x_23_);
v___x_72_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_72_, 0, v_a_34_);
v___x_73_ = lean_unbox(v_a_46_);
lean_dec(v_a_46_);
lean_ctor_set_uint8(v___x_72_, sizeof(void*)*1, v___x_73_);
v___x_74_ = lean_unbox(v_a_58_);
lean_dec(v_a_58_);
lean_ctor_set_uint8(v___x_72_, sizeof(void*)*1 + 1, v___x_74_);
v___x_75_ = lean_unbox(v_a_70_);
lean_dec(v_a_70_);
lean_ctor_set_uint8(v___x_72_, sizeof(void*)*1 + 2, v___x_75_);
v___x_76_ = ((size_t)1ULL);
v___x_77_ = lean_usize_add(v_i_12_, v___x_76_);
v___x_78_ = lean_array_uset(v_bs_x27_71_, v_i_12_, v___x_72_);
v_i_12_ = v___x_77_;
v_bs_13_ = v___x_78_;
goto _start;
}
}
}
}
}
}
else
{
lean_dec_ref(v_bs_13_);
goto v___jp_14_;
}
}
v___jp_14_:
{
lean_object* v___x_15_; 
v___x_15_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2___closed__1));
return v___x_15_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2___boxed(lean_object* v_sz_80_, lean_object* v_i_81_, lean_object* v_bs_82_){
_start:
{
size_t v_sz_boxed_83_; size_t v_i_boxed_84_; lean_object* v_res_85_; 
v_sz_boxed_83_ = lean_unbox_usize(v_sz_80_);
lean_dec(v_sz_80_);
v_i_boxed_84_ = lean_unbox_usize(v_i_81_);
lean_dec(v_i_81_);
v_res_85_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2(v_sz_boxed_83_, v_i_boxed_84_, v_bs_82_);
return v_res_85_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1(lean_object* v_x_88_){
_start:
{
if (lean_obj_tag(v_x_88_) == 4)
{
lean_object* v_elems_89_; size_t v_sz_90_; size_t v___x_91_; lean_object* v___x_92_; 
v_elems_89_ = lean_ctor_get(v_x_88_, 0);
lean_inc_ref(v_elems_89_);
lean_dec_ref_known(v_x_88_, 1);
v_sz_90_ = lean_array_size(v_elems_89_);
v___x_91_ = ((size_t)0ULL);
v___x_92_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2(v_sz_90_, v___x_91_, v_elems_89_);
return v___x_92_;
}
else
{
lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_93_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__0));
v___x_94_ = lean_unsigned_to_nat(80u);
v___x_95_ = l_Lean_Json_pretty(v_x_88_, v___x_94_);
v___x_96_ = lean_string_append(v___x_93_, v___x_95_);
lean_dec_ref(v___x_95_);
v___x_97_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__1));
v___x_98_ = lean_string_append(v___x_96_, v___x_97_);
v___x_99_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_99_, 0, v___x_98_);
return v___x_99_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1(lean_object* v_j_100_, lean_object* v_k_101_){
_start:
{
lean_object* v___x_102_; lean_object* v___x_103_; 
v___x_102_ = l_Lean_Json_getObjValD(v_j_100_, v_k_101_);
v___x_103_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1(v___x_102_);
return v___x_103_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1___boxed(lean_object* v_j_104_, lean_object* v_k_105_){
_start:
{
lean_object* v_res_106_; 
v_res_106_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1(v_j_104_, v_k_105_);
lean_dec_ref(v_k_105_);
return v_res_106_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__9___redArg(lean_object* v_k_107_, lean_object* v_v_108_, lean_object* v_t_109_){
_start:
{
if (lean_obj_tag(v_t_109_) == 0)
{
lean_object* v_size_110_; lean_object* v_k_111_; lean_object* v_v_112_; lean_object* v_l_113_; lean_object* v_r_114_; lean_object* v___x_116_; uint8_t v_isShared_117_; uint8_t v_isSharedCheck_394_; 
v_size_110_ = lean_ctor_get(v_t_109_, 0);
v_k_111_ = lean_ctor_get(v_t_109_, 1);
v_v_112_ = lean_ctor_get(v_t_109_, 2);
v_l_113_ = lean_ctor_get(v_t_109_, 3);
v_r_114_ = lean_ctor_get(v_t_109_, 4);
v_isSharedCheck_394_ = !lean_is_exclusive(v_t_109_);
if (v_isSharedCheck_394_ == 0)
{
v___x_116_ = v_t_109_;
v_isShared_117_ = v_isSharedCheck_394_;
goto v_resetjp_115_;
}
else
{
lean_inc(v_r_114_);
lean_inc(v_l_113_);
lean_inc(v_v_112_);
lean_inc(v_k_111_);
lean_inc(v_size_110_);
lean_dec(v_t_109_);
v___x_116_ = lean_box(0);
v_isShared_117_ = v_isSharedCheck_394_;
goto v_resetjp_115_;
}
v_resetjp_115_:
{
uint8_t v___x_118_; 
v___x_118_ = lean_string_compare(v_k_107_, v_k_111_);
switch(v___x_118_)
{
case 0:
{
lean_object* v_impl_119_; lean_object* v___x_120_; 
lean_dec(v_size_110_);
v_impl_119_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__9___redArg(v_k_107_, v_v_108_, v_l_113_);
v___x_120_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_114_) == 0)
{
lean_object* v_size_121_; lean_object* v_size_122_; lean_object* v_k_123_; lean_object* v_v_124_; lean_object* v_l_125_; lean_object* v_r_126_; lean_object* v___x_127_; lean_object* v___x_128_; uint8_t v___x_129_; 
v_size_121_ = lean_ctor_get(v_r_114_, 0);
v_size_122_ = lean_ctor_get(v_impl_119_, 0);
v_k_123_ = lean_ctor_get(v_impl_119_, 1);
v_v_124_ = lean_ctor_get(v_impl_119_, 2);
v_l_125_ = lean_ctor_get(v_impl_119_, 3);
v_r_126_ = lean_ctor_get(v_impl_119_, 4);
lean_inc(v_r_126_);
v___x_127_ = lean_unsigned_to_nat(3u);
v___x_128_ = lean_nat_mul(v___x_127_, v_size_121_);
v___x_129_ = lean_nat_dec_lt(v___x_128_, v_size_122_);
lean_dec(v___x_128_);
if (v___x_129_ == 0)
{
lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_133_; 
lean_dec(v_r_126_);
v___x_130_ = lean_nat_add(v___x_120_, v_size_122_);
v___x_131_ = lean_nat_add(v___x_130_, v_size_121_);
lean_dec(v___x_130_);
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 3, v_impl_119_);
lean_ctor_set(v___x_116_, 0, v___x_131_);
v___x_133_ = v___x_116_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v___x_131_);
lean_ctor_set(v_reuseFailAlloc_134_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_134_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_134_, 3, v_impl_119_);
lean_ctor_set(v_reuseFailAlloc_134_, 4, v_r_114_);
v___x_133_ = v_reuseFailAlloc_134_;
goto v_reusejp_132_;
}
v_reusejp_132_:
{
return v___x_133_;
}
}
else
{
lean_object* v___x_136_; uint8_t v_isShared_137_; uint8_t v_isSharedCheck_200_; 
lean_inc(v_l_125_);
lean_inc(v_v_124_);
lean_inc(v_k_123_);
lean_inc(v_size_122_);
v_isSharedCheck_200_ = !lean_is_exclusive(v_impl_119_);
if (v_isSharedCheck_200_ == 0)
{
lean_object* v_unused_201_; lean_object* v_unused_202_; lean_object* v_unused_203_; lean_object* v_unused_204_; lean_object* v_unused_205_; 
v_unused_201_ = lean_ctor_get(v_impl_119_, 4);
lean_dec(v_unused_201_);
v_unused_202_ = lean_ctor_get(v_impl_119_, 3);
lean_dec(v_unused_202_);
v_unused_203_ = lean_ctor_get(v_impl_119_, 2);
lean_dec(v_unused_203_);
v_unused_204_ = lean_ctor_get(v_impl_119_, 1);
lean_dec(v_unused_204_);
v_unused_205_ = lean_ctor_get(v_impl_119_, 0);
lean_dec(v_unused_205_);
v___x_136_ = v_impl_119_;
v_isShared_137_ = v_isSharedCheck_200_;
goto v_resetjp_135_;
}
else
{
lean_dec(v_impl_119_);
v___x_136_ = lean_box(0);
v_isShared_137_ = v_isSharedCheck_200_;
goto v_resetjp_135_;
}
v_resetjp_135_:
{
lean_object* v_size_138_; lean_object* v_size_139_; lean_object* v_k_140_; lean_object* v_v_141_; lean_object* v_l_142_; lean_object* v_r_143_; lean_object* v___x_144_; lean_object* v___x_145_; uint8_t v___x_146_; 
v_size_138_ = lean_ctor_get(v_l_125_, 0);
v_size_139_ = lean_ctor_get(v_r_126_, 0);
v_k_140_ = lean_ctor_get(v_r_126_, 1);
v_v_141_ = lean_ctor_get(v_r_126_, 2);
v_l_142_ = lean_ctor_get(v_r_126_, 3);
v_r_143_ = lean_ctor_get(v_r_126_, 4);
v___x_144_ = lean_unsigned_to_nat(2u);
v___x_145_ = lean_nat_mul(v___x_144_, v_size_138_);
v___x_146_ = lean_nat_dec_lt(v_size_139_, v___x_145_);
lean_dec(v___x_145_);
if (v___x_146_ == 0)
{
lean_object* v___x_148_; uint8_t v_isShared_149_; uint8_t v_isSharedCheck_175_; 
lean_inc(v_r_143_);
lean_inc(v_l_142_);
lean_inc(v_v_141_);
lean_inc(v_k_140_);
v_isSharedCheck_175_ = !lean_is_exclusive(v_r_126_);
if (v_isSharedCheck_175_ == 0)
{
lean_object* v_unused_176_; lean_object* v_unused_177_; lean_object* v_unused_178_; lean_object* v_unused_179_; lean_object* v_unused_180_; 
v_unused_176_ = lean_ctor_get(v_r_126_, 4);
lean_dec(v_unused_176_);
v_unused_177_ = lean_ctor_get(v_r_126_, 3);
lean_dec(v_unused_177_);
v_unused_178_ = lean_ctor_get(v_r_126_, 2);
lean_dec(v_unused_178_);
v_unused_179_ = lean_ctor_get(v_r_126_, 1);
lean_dec(v_unused_179_);
v_unused_180_ = lean_ctor_get(v_r_126_, 0);
lean_dec(v_unused_180_);
v___x_148_ = v_r_126_;
v_isShared_149_ = v_isSharedCheck_175_;
goto v_resetjp_147_;
}
else
{
lean_dec(v_r_126_);
v___x_148_ = lean_box(0);
v_isShared_149_ = v_isSharedCheck_175_;
goto v_resetjp_147_;
}
v_resetjp_147_:
{
lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___y_153_; lean_object* v___y_154_; lean_object* v___y_155_; lean_object* v___x_163_; lean_object* v___y_165_; 
v___x_150_ = lean_nat_add(v___x_120_, v_size_122_);
lean_dec(v_size_122_);
v___x_151_ = lean_nat_add(v___x_150_, v_size_121_);
lean_dec(v___x_150_);
v___x_163_ = lean_nat_add(v___x_120_, v_size_138_);
if (lean_obj_tag(v_l_142_) == 0)
{
lean_object* v_size_173_; 
v_size_173_ = lean_ctor_get(v_l_142_, 0);
lean_inc(v_size_173_);
v___y_165_ = v_size_173_;
goto v___jp_164_;
}
else
{
lean_object* v___x_174_; 
v___x_174_ = lean_unsigned_to_nat(0u);
v___y_165_ = v___x_174_;
goto v___jp_164_;
}
v___jp_152_:
{
lean_object* v___x_156_; lean_object* v___x_158_; 
v___x_156_ = lean_nat_add(v___y_153_, v___y_155_);
lean_dec(v___y_155_);
lean_dec(v___y_153_);
if (v_isShared_149_ == 0)
{
lean_ctor_set(v___x_148_, 4, v_r_114_);
lean_ctor_set(v___x_148_, 3, v_r_143_);
lean_ctor_set(v___x_148_, 2, v_v_112_);
lean_ctor_set(v___x_148_, 1, v_k_111_);
lean_ctor_set(v___x_148_, 0, v___x_156_);
v___x_158_ = v___x_148_;
goto v_reusejp_157_;
}
else
{
lean_object* v_reuseFailAlloc_162_; 
v_reuseFailAlloc_162_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_162_, 0, v___x_156_);
lean_ctor_set(v_reuseFailAlloc_162_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_162_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_162_, 3, v_r_143_);
lean_ctor_set(v_reuseFailAlloc_162_, 4, v_r_114_);
v___x_158_ = v_reuseFailAlloc_162_;
goto v_reusejp_157_;
}
v_reusejp_157_:
{
lean_object* v___x_160_; 
if (v_isShared_137_ == 0)
{
lean_ctor_set(v___x_136_, 4, v___x_158_);
lean_ctor_set(v___x_136_, 3, v___y_154_);
lean_ctor_set(v___x_136_, 2, v_v_141_);
lean_ctor_set(v___x_136_, 1, v_k_140_);
lean_ctor_set(v___x_136_, 0, v___x_151_);
v___x_160_ = v___x_136_;
goto v_reusejp_159_;
}
else
{
lean_object* v_reuseFailAlloc_161_; 
v_reuseFailAlloc_161_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_161_, 0, v___x_151_);
lean_ctor_set(v_reuseFailAlloc_161_, 1, v_k_140_);
lean_ctor_set(v_reuseFailAlloc_161_, 2, v_v_141_);
lean_ctor_set(v_reuseFailAlloc_161_, 3, v___y_154_);
lean_ctor_set(v_reuseFailAlloc_161_, 4, v___x_158_);
v___x_160_ = v_reuseFailAlloc_161_;
goto v_reusejp_159_;
}
v_reusejp_159_:
{
return v___x_160_;
}
}
}
v___jp_164_:
{
lean_object* v___x_166_; lean_object* v___x_168_; 
v___x_166_ = lean_nat_add(v___x_163_, v___y_165_);
lean_dec(v___y_165_);
lean_dec(v___x_163_);
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 4, v_l_142_);
lean_ctor_set(v___x_116_, 3, v_l_125_);
lean_ctor_set(v___x_116_, 2, v_v_124_);
lean_ctor_set(v___x_116_, 1, v_k_123_);
lean_ctor_set(v___x_116_, 0, v___x_166_);
v___x_168_ = v___x_116_;
goto v_reusejp_167_;
}
else
{
lean_object* v_reuseFailAlloc_172_; 
v_reuseFailAlloc_172_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_172_, 0, v___x_166_);
lean_ctor_set(v_reuseFailAlloc_172_, 1, v_k_123_);
lean_ctor_set(v_reuseFailAlloc_172_, 2, v_v_124_);
lean_ctor_set(v_reuseFailAlloc_172_, 3, v_l_125_);
lean_ctor_set(v_reuseFailAlloc_172_, 4, v_l_142_);
v___x_168_ = v_reuseFailAlloc_172_;
goto v_reusejp_167_;
}
v_reusejp_167_:
{
lean_object* v___x_169_; 
v___x_169_ = lean_nat_add(v___x_120_, v_size_121_);
if (lean_obj_tag(v_r_143_) == 0)
{
lean_object* v_size_170_; 
v_size_170_ = lean_ctor_get(v_r_143_, 0);
lean_inc(v_size_170_);
v___y_153_ = v___x_169_;
v___y_154_ = v___x_168_;
v___y_155_ = v_size_170_;
goto v___jp_152_;
}
else
{
lean_object* v___x_171_; 
v___x_171_ = lean_unsigned_to_nat(0u);
v___y_153_ = v___x_169_;
v___y_154_ = v___x_168_;
v___y_155_ = v___x_171_;
goto v___jp_152_;
}
}
}
}
}
else
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_186_; 
lean_del_object(v___x_116_);
v___x_181_ = lean_nat_add(v___x_120_, v_size_122_);
lean_dec(v_size_122_);
v___x_182_ = lean_nat_add(v___x_181_, v_size_121_);
lean_dec(v___x_181_);
v___x_183_ = lean_nat_add(v___x_120_, v_size_121_);
v___x_184_ = lean_nat_add(v___x_183_, v_size_139_);
lean_dec(v___x_183_);
lean_inc_ref(v_r_114_);
if (v_isShared_137_ == 0)
{
lean_ctor_set(v___x_136_, 4, v_r_114_);
lean_ctor_set(v___x_136_, 3, v_r_126_);
lean_ctor_set(v___x_136_, 2, v_v_112_);
lean_ctor_set(v___x_136_, 1, v_k_111_);
lean_ctor_set(v___x_136_, 0, v___x_184_);
v___x_186_ = v___x_136_;
goto v_reusejp_185_;
}
else
{
lean_object* v_reuseFailAlloc_199_; 
v_reuseFailAlloc_199_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_199_, 0, v___x_184_);
lean_ctor_set(v_reuseFailAlloc_199_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_199_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_199_, 3, v_r_126_);
lean_ctor_set(v_reuseFailAlloc_199_, 4, v_r_114_);
v___x_186_ = v_reuseFailAlloc_199_;
goto v_reusejp_185_;
}
v_reusejp_185_:
{
lean_object* v___x_188_; uint8_t v_isShared_189_; uint8_t v_isSharedCheck_193_; 
v_isSharedCheck_193_ = !lean_is_exclusive(v_r_114_);
if (v_isSharedCheck_193_ == 0)
{
lean_object* v_unused_194_; lean_object* v_unused_195_; lean_object* v_unused_196_; lean_object* v_unused_197_; lean_object* v_unused_198_; 
v_unused_194_ = lean_ctor_get(v_r_114_, 4);
lean_dec(v_unused_194_);
v_unused_195_ = lean_ctor_get(v_r_114_, 3);
lean_dec(v_unused_195_);
v_unused_196_ = lean_ctor_get(v_r_114_, 2);
lean_dec(v_unused_196_);
v_unused_197_ = lean_ctor_get(v_r_114_, 1);
lean_dec(v_unused_197_);
v_unused_198_ = lean_ctor_get(v_r_114_, 0);
lean_dec(v_unused_198_);
v___x_188_ = v_r_114_;
v_isShared_189_ = v_isSharedCheck_193_;
goto v_resetjp_187_;
}
else
{
lean_dec(v_r_114_);
v___x_188_ = lean_box(0);
v_isShared_189_ = v_isSharedCheck_193_;
goto v_resetjp_187_;
}
v_resetjp_187_:
{
lean_object* v___x_191_; 
if (v_isShared_189_ == 0)
{
lean_ctor_set(v___x_188_, 4, v___x_186_);
lean_ctor_set(v___x_188_, 3, v_l_125_);
lean_ctor_set(v___x_188_, 2, v_v_124_);
lean_ctor_set(v___x_188_, 1, v_k_123_);
lean_ctor_set(v___x_188_, 0, v___x_182_);
v___x_191_ = v___x_188_;
goto v_reusejp_190_;
}
else
{
lean_object* v_reuseFailAlloc_192_; 
v_reuseFailAlloc_192_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_192_, 0, v___x_182_);
lean_ctor_set(v_reuseFailAlloc_192_, 1, v_k_123_);
lean_ctor_set(v_reuseFailAlloc_192_, 2, v_v_124_);
lean_ctor_set(v_reuseFailAlloc_192_, 3, v_l_125_);
lean_ctor_set(v_reuseFailAlloc_192_, 4, v___x_186_);
v___x_191_ = v_reuseFailAlloc_192_;
goto v_reusejp_190_;
}
v_reusejp_190_:
{
return v___x_191_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_206_; 
v_l_206_ = lean_ctor_get(v_impl_119_, 3);
if (lean_obj_tag(v_l_206_) == 0)
{
lean_object* v_r_207_; lean_object* v_k_208_; lean_object* v_v_209_; lean_object* v___x_211_; uint8_t v_isShared_212_; uint8_t v_isSharedCheck_220_; 
lean_inc_ref(v_l_206_);
v_r_207_ = lean_ctor_get(v_impl_119_, 4);
v_k_208_ = lean_ctor_get(v_impl_119_, 1);
v_v_209_ = lean_ctor_get(v_impl_119_, 2);
v_isSharedCheck_220_ = !lean_is_exclusive(v_impl_119_);
if (v_isSharedCheck_220_ == 0)
{
lean_object* v_unused_221_; lean_object* v_unused_222_; 
v_unused_221_ = lean_ctor_get(v_impl_119_, 3);
lean_dec(v_unused_221_);
v_unused_222_ = lean_ctor_get(v_impl_119_, 0);
lean_dec(v_unused_222_);
v___x_211_ = v_impl_119_;
v_isShared_212_ = v_isSharedCheck_220_;
goto v_resetjp_210_;
}
else
{
lean_inc(v_r_207_);
lean_inc(v_v_209_);
lean_inc(v_k_208_);
lean_dec(v_impl_119_);
v___x_211_ = lean_box(0);
v_isShared_212_ = v_isSharedCheck_220_;
goto v_resetjp_210_;
}
v_resetjp_210_:
{
lean_object* v___x_213_; lean_object* v___x_215_; 
v___x_213_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_207_);
if (v_isShared_212_ == 0)
{
lean_ctor_set(v___x_211_, 3, v_r_207_);
lean_ctor_set(v___x_211_, 2, v_v_112_);
lean_ctor_set(v___x_211_, 1, v_k_111_);
lean_ctor_set(v___x_211_, 0, v___x_120_);
v___x_215_ = v___x_211_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_219_; 
v_reuseFailAlloc_219_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_219_, 0, v___x_120_);
lean_ctor_set(v_reuseFailAlloc_219_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_219_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_219_, 3, v_r_207_);
lean_ctor_set(v_reuseFailAlloc_219_, 4, v_r_207_);
v___x_215_ = v_reuseFailAlloc_219_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
lean_object* v___x_217_; 
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 4, v___x_215_);
lean_ctor_set(v___x_116_, 3, v_l_206_);
lean_ctor_set(v___x_116_, 2, v_v_209_);
lean_ctor_set(v___x_116_, 1, v_k_208_);
lean_ctor_set(v___x_116_, 0, v___x_213_);
v___x_217_ = v___x_116_;
goto v_reusejp_216_;
}
else
{
lean_object* v_reuseFailAlloc_218_; 
v_reuseFailAlloc_218_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_218_, 0, v___x_213_);
lean_ctor_set(v_reuseFailAlloc_218_, 1, v_k_208_);
lean_ctor_set(v_reuseFailAlloc_218_, 2, v_v_209_);
lean_ctor_set(v_reuseFailAlloc_218_, 3, v_l_206_);
lean_ctor_set(v_reuseFailAlloc_218_, 4, v___x_215_);
v___x_217_ = v_reuseFailAlloc_218_;
goto v_reusejp_216_;
}
v_reusejp_216_:
{
return v___x_217_;
}
}
}
}
else
{
lean_object* v_r_223_; 
v_r_223_ = lean_ctor_get(v_impl_119_, 4);
lean_inc(v_r_223_);
if (lean_obj_tag(v_r_223_) == 0)
{
lean_object* v_k_224_; lean_object* v_v_225_; lean_object* v___x_227_; uint8_t v_isShared_228_; uint8_t v_isSharedCheck_248_; 
lean_inc(v_l_206_);
v_k_224_ = lean_ctor_get(v_impl_119_, 1);
v_v_225_ = lean_ctor_get(v_impl_119_, 2);
v_isSharedCheck_248_ = !lean_is_exclusive(v_impl_119_);
if (v_isSharedCheck_248_ == 0)
{
lean_object* v_unused_249_; lean_object* v_unused_250_; lean_object* v_unused_251_; 
v_unused_249_ = lean_ctor_get(v_impl_119_, 4);
lean_dec(v_unused_249_);
v_unused_250_ = lean_ctor_get(v_impl_119_, 3);
lean_dec(v_unused_250_);
v_unused_251_ = lean_ctor_get(v_impl_119_, 0);
lean_dec(v_unused_251_);
v___x_227_ = v_impl_119_;
v_isShared_228_ = v_isSharedCheck_248_;
goto v_resetjp_226_;
}
else
{
lean_inc(v_v_225_);
lean_inc(v_k_224_);
lean_dec(v_impl_119_);
v___x_227_ = lean_box(0);
v_isShared_228_ = v_isSharedCheck_248_;
goto v_resetjp_226_;
}
v_resetjp_226_:
{
lean_object* v_k_229_; lean_object* v_v_230_; lean_object* v___x_232_; uint8_t v_isShared_233_; uint8_t v_isSharedCheck_244_; 
v_k_229_ = lean_ctor_get(v_r_223_, 1);
v_v_230_ = lean_ctor_get(v_r_223_, 2);
v_isSharedCheck_244_ = !lean_is_exclusive(v_r_223_);
if (v_isSharedCheck_244_ == 0)
{
lean_object* v_unused_245_; lean_object* v_unused_246_; lean_object* v_unused_247_; 
v_unused_245_ = lean_ctor_get(v_r_223_, 4);
lean_dec(v_unused_245_);
v_unused_246_ = lean_ctor_get(v_r_223_, 3);
lean_dec(v_unused_246_);
v_unused_247_ = lean_ctor_get(v_r_223_, 0);
lean_dec(v_unused_247_);
v___x_232_ = v_r_223_;
v_isShared_233_ = v_isSharedCheck_244_;
goto v_resetjp_231_;
}
else
{
lean_inc(v_v_230_);
lean_inc(v_k_229_);
lean_dec(v_r_223_);
v___x_232_ = lean_box(0);
v_isShared_233_ = v_isSharedCheck_244_;
goto v_resetjp_231_;
}
v_resetjp_231_:
{
lean_object* v___x_234_; lean_object* v___x_236_; 
v___x_234_ = lean_unsigned_to_nat(3u);
if (v_isShared_233_ == 0)
{
lean_ctor_set(v___x_232_, 4, v_l_206_);
lean_ctor_set(v___x_232_, 3, v_l_206_);
lean_ctor_set(v___x_232_, 2, v_v_225_);
lean_ctor_set(v___x_232_, 1, v_k_224_);
lean_ctor_set(v___x_232_, 0, v___x_120_);
v___x_236_ = v___x_232_;
goto v_reusejp_235_;
}
else
{
lean_object* v_reuseFailAlloc_243_; 
v_reuseFailAlloc_243_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_243_, 0, v___x_120_);
lean_ctor_set(v_reuseFailAlloc_243_, 1, v_k_224_);
lean_ctor_set(v_reuseFailAlloc_243_, 2, v_v_225_);
lean_ctor_set(v_reuseFailAlloc_243_, 3, v_l_206_);
lean_ctor_set(v_reuseFailAlloc_243_, 4, v_l_206_);
v___x_236_ = v_reuseFailAlloc_243_;
goto v_reusejp_235_;
}
v_reusejp_235_:
{
lean_object* v___x_238_; 
if (v_isShared_228_ == 0)
{
lean_ctor_set(v___x_227_, 4, v_l_206_);
lean_ctor_set(v___x_227_, 2, v_v_112_);
lean_ctor_set(v___x_227_, 1, v_k_111_);
lean_ctor_set(v___x_227_, 0, v___x_120_);
v___x_238_ = v___x_227_;
goto v_reusejp_237_;
}
else
{
lean_object* v_reuseFailAlloc_242_; 
v_reuseFailAlloc_242_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_242_, 0, v___x_120_);
lean_ctor_set(v_reuseFailAlloc_242_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_242_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_242_, 3, v_l_206_);
lean_ctor_set(v_reuseFailAlloc_242_, 4, v_l_206_);
v___x_238_ = v_reuseFailAlloc_242_;
goto v_reusejp_237_;
}
v_reusejp_237_:
{
lean_object* v___x_240_; 
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 4, v___x_238_);
lean_ctor_set(v___x_116_, 3, v___x_236_);
lean_ctor_set(v___x_116_, 2, v_v_230_);
lean_ctor_set(v___x_116_, 1, v_k_229_);
lean_ctor_set(v___x_116_, 0, v___x_234_);
v___x_240_ = v___x_116_;
goto v_reusejp_239_;
}
else
{
lean_object* v_reuseFailAlloc_241_; 
v_reuseFailAlloc_241_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_241_, 0, v___x_234_);
lean_ctor_set(v_reuseFailAlloc_241_, 1, v_k_229_);
lean_ctor_set(v_reuseFailAlloc_241_, 2, v_v_230_);
lean_ctor_set(v_reuseFailAlloc_241_, 3, v___x_236_);
lean_ctor_set(v_reuseFailAlloc_241_, 4, v___x_238_);
v___x_240_ = v_reuseFailAlloc_241_;
goto v_reusejp_239_;
}
v_reusejp_239_:
{
return v___x_240_;
}
}
}
}
}
}
else
{
lean_object* v___x_252_; lean_object* v___x_254_; 
v___x_252_ = lean_unsigned_to_nat(2u);
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 4, v_r_223_);
lean_ctor_set(v___x_116_, 3, v_impl_119_);
lean_ctor_set(v___x_116_, 0, v___x_252_);
v___x_254_ = v___x_116_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v___x_252_);
lean_ctor_set(v_reuseFailAlloc_255_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_255_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_255_, 3, v_impl_119_);
lean_ctor_set(v_reuseFailAlloc_255_, 4, v_r_223_);
v___x_254_ = v_reuseFailAlloc_255_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
return v___x_254_;
}
}
}
}
}
case 1:
{
lean_object* v___x_257_; 
lean_dec(v_v_112_);
lean_dec(v_k_111_);
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 2, v_v_108_);
lean_ctor_set(v___x_116_, 1, v_k_107_);
v___x_257_ = v___x_116_;
goto v_reusejp_256_;
}
else
{
lean_object* v_reuseFailAlloc_258_; 
v_reuseFailAlloc_258_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_258_, 0, v_size_110_);
lean_ctor_set(v_reuseFailAlloc_258_, 1, v_k_107_);
lean_ctor_set(v_reuseFailAlloc_258_, 2, v_v_108_);
lean_ctor_set(v_reuseFailAlloc_258_, 3, v_l_113_);
lean_ctor_set(v_reuseFailAlloc_258_, 4, v_r_114_);
v___x_257_ = v_reuseFailAlloc_258_;
goto v_reusejp_256_;
}
v_reusejp_256_:
{
return v___x_257_;
}
}
default: 
{
lean_object* v_impl_259_; lean_object* v___x_260_; 
lean_dec(v_size_110_);
v_impl_259_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__9___redArg(v_k_107_, v_v_108_, v_r_114_);
v___x_260_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_113_) == 0)
{
lean_object* v_size_261_; lean_object* v_size_262_; lean_object* v_k_263_; lean_object* v_v_264_; lean_object* v_l_265_; lean_object* v_r_266_; lean_object* v___x_267_; lean_object* v___x_268_; uint8_t v___x_269_; 
v_size_261_ = lean_ctor_get(v_l_113_, 0);
v_size_262_ = lean_ctor_get(v_impl_259_, 0);
v_k_263_ = lean_ctor_get(v_impl_259_, 1);
v_v_264_ = lean_ctor_get(v_impl_259_, 2);
v_l_265_ = lean_ctor_get(v_impl_259_, 3);
lean_inc(v_l_265_);
v_r_266_ = lean_ctor_get(v_impl_259_, 4);
v___x_267_ = lean_unsigned_to_nat(3u);
v___x_268_ = lean_nat_mul(v___x_267_, v_size_261_);
v___x_269_ = lean_nat_dec_lt(v___x_268_, v_size_262_);
lean_dec(v___x_268_);
if (v___x_269_ == 0)
{
lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_273_; 
lean_dec(v_l_265_);
v___x_270_ = lean_nat_add(v___x_260_, v_size_261_);
v___x_271_ = lean_nat_add(v___x_270_, v_size_262_);
lean_dec(v___x_270_);
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 4, v_impl_259_);
lean_ctor_set(v___x_116_, 0, v___x_271_);
v___x_273_ = v___x_116_;
goto v_reusejp_272_;
}
else
{
lean_object* v_reuseFailAlloc_274_; 
v_reuseFailAlloc_274_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_274_, 0, v___x_271_);
lean_ctor_set(v_reuseFailAlloc_274_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_274_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_274_, 3, v_l_113_);
lean_ctor_set(v_reuseFailAlloc_274_, 4, v_impl_259_);
v___x_273_ = v_reuseFailAlloc_274_;
goto v_reusejp_272_;
}
v_reusejp_272_:
{
return v___x_273_;
}
}
else
{
lean_object* v___x_276_; uint8_t v_isShared_277_; uint8_t v_isSharedCheck_338_; 
lean_inc(v_r_266_);
lean_inc(v_v_264_);
lean_inc(v_k_263_);
lean_inc(v_size_262_);
v_isSharedCheck_338_ = !lean_is_exclusive(v_impl_259_);
if (v_isSharedCheck_338_ == 0)
{
lean_object* v_unused_339_; lean_object* v_unused_340_; lean_object* v_unused_341_; lean_object* v_unused_342_; lean_object* v_unused_343_; 
v_unused_339_ = lean_ctor_get(v_impl_259_, 4);
lean_dec(v_unused_339_);
v_unused_340_ = lean_ctor_get(v_impl_259_, 3);
lean_dec(v_unused_340_);
v_unused_341_ = lean_ctor_get(v_impl_259_, 2);
lean_dec(v_unused_341_);
v_unused_342_ = lean_ctor_get(v_impl_259_, 1);
lean_dec(v_unused_342_);
v_unused_343_ = lean_ctor_get(v_impl_259_, 0);
lean_dec(v_unused_343_);
v___x_276_ = v_impl_259_;
v_isShared_277_ = v_isSharedCheck_338_;
goto v_resetjp_275_;
}
else
{
lean_dec(v_impl_259_);
v___x_276_ = lean_box(0);
v_isShared_277_ = v_isSharedCheck_338_;
goto v_resetjp_275_;
}
v_resetjp_275_:
{
lean_object* v_size_278_; lean_object* v_k_279_; lean_object* v_v_280_; lean_object* v_l_281_; lean_object* v_r_282_; lean_object* v_size_283_; lean_object* v___x_284_; lean_object* v___x_285_; uint8_t v___x_286_; 
v_size_278_ = lean_ctor_get(v_l_265_, 0);
v_k_279_ = lean_ctor_get(v_l_265_, 1);
v_v_280_ = lean_ctor_get(v_l_265_, 2);
v_l_281_ = lean_ctor_get(v_l_265_, 3);
v_r_282_ = lean_ctor_get(v_l_265_, 4);
v_size_283_ = lean_ctor_get(v_r_266_, 0);
v___x_284_ = lean_unsigned_to_nat(2u);
v___x_285_ = lean_nat_mul(v___x_284_, v_size_283_);
v___x_286_ = lean_nat_dec_lt(v_size_278_, v___x_285_);
lean_dec(v___x_285_);
if (v___x_286_ == 0)
{
lean_object* v___x_288_; uint8_t v_isShared_289_; uint8_t v_isSharedCheck_314_; 
lean_inc(v_r_282_);
lean_inc(v_l_281_);
lean_inc(v_v_280_);
lean_inc(v_k_279_);
v_isSharedCheck_314_ = !lean_is_exclusive(v_l_265_);
if (v_isSharedCheck_314_ == 0)
{
lean_object* v_unused_315_; lean_object* v_unused_316_; lean_object* v_unused_317_; lean_object* v_unused_318_; lean_object* v_unused_319_; 
v_unused_315_ = lean_ctor_get(v_l_265_, 4);
lean_dec(v_unused_315_);
v_unused_316_ = lean_ctor_get(v_l_265_, 3);
lean_dec(v_unused_316_);
v_unused_317_ = lean_ctor_get(v_l_265_, 2);
lean_dec(v_unused_317_);
v_unused_318_ = lean_ctor_get(v_l_265_, 1);
lean_dec(v_unused_318_);
v_unused_319_ = lean_ctor_get(v_l_265_, 0);
lean_dec(v_unused_319_);
v___x_288_ = v_l_265_;
v_isShared_289_ = v_isSharedCheck_314_;
goto v_resetjp_287_;
}
else
{
lean_dec(v_l_265_);
v___x_288_ = lean_box(0);
v_isShared_289_ = v_isSharedCheck_314_;
goto v_resetjp_287_;
}
v_resetjp_287_:
{
lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___y_293_; lean_object* v___y_294_; lean_object* v___y_295_; lean_object* v___y_304_; 
v___x_290_ = lean_nat_add(v___x_260_, v_size_261_);
v___x_291_ = lean_nat_add(v___x_290_, v_size_262_);
lean_dec(v_size_262_);
if (lean_obj_tag(v_l_281_) == 0)
{
lean_object* v_size_312_; 
v_size_312_ = lean_ctor_get(v_l_281_, 0);
lean_inc(v_size_312_);
v___y_304_ = v_size_312_;
goto v___jp_303_;
}
else
{
lean_object* v___x_313_; 
v___x_313_ = lean_unsigned_to_nat(0u);
v___y_304_ = v___x_313_;
goto v___jp_303_;
}
v___jp_292_:
{
lean_object* v___x_296_; lean_object* v___x_298_; 
v___x_296_ = lean_nat_add(v___y_294_, v___y_295_);
lean_dec(v___y_295_);
lean_dec(v___y_294_);
if (v_isShared_289_ == 0)
{
lean_ctor_set(v___x_288_, 4, v_r_266_);
lean_ctor_set(v___x_288_, 3, v_r_282_);
lean_ctor_set(v___x_288_, 2, v_v_264_);
lean_ctor_set(v___x_288_, 1, v_k_263_);
lean_ctor_set(v___x_288_, 0, v___x_296_);
v___x_298_ = v___x_288_;
goto v_reusejp_297_;
}
else
{
lean_object* v_reuseFailAlloc_302_; 
v_reuseFailAlloc_302_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_302_, 0, v___x_296_);
lean_ctor_set(v_reuseFailAlloc_302_, 1, v_k_263_);
lean_ctor_set(v_reuseFailAlloc_302_, 2, v_v_264_);
lean_ctor_set(v_reuseFailAlloc_302_, 3, v_r_282_);
lean_ctor_set(v_reuseFailAlloc_302_, 4, v_r_266_);
v___x_298_ = v_reuseFailAlloc_302_;
goto v_reusejp_297_;
}
v_reusejp_297_:
{
lean_object* v___x_300_; 
if (v_isShared_277_ == 0)
{
lean_ctor_set(v___x_276_, 4, v___x_298_);
lean_ctor_set(v___x_276_, 3, v___y_293_);
lean_ctor_set(v___x_276_, 2, v_v_280_);
lean_ctor_set(v___x_276_, 1, v_k_279_);
lean_ctor_set(v___x_276_, 0, v___x_291_);
v___x_300_ = v___x_276_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_301_; 
v_reuseFailAlloc_301_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_301_, 0, v___x_291_);
lean_ctor_set(v_reuseFailAlloc_301_, 1, v_k_279_);
lean_ctor_set(v_reuseFailAlloc_301_, 2, v_v_280_);
lean_ctor_set(v_reuseFailAlloc_301_, 3, v___y_293_);
lean_ctor_set(v_reuseFailAlloc_301_, 4, v___x_298_);
v___x_300_ = v_reuseFailAlloc_301_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
return v___x_300_;
}
}
}
v___jp_303_:
{
lean_object* v___x_305_; lean_object* v___x_307_; 
v___x_305_ = lean_nat_add(v___x_290_, v___y_304_);
lean_dec(v___y_304_);
lean_dec(v___x_290_);
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 4, v_l_281_);
lean_ctor_set(v___x_116_, 0, v___x_305_);
v___x_307_ = v___x_116_;
goto v_reusejp_306_;
}
else
{
lean_object* v_reuseFailAlloc_311_; 
v_reuseFailAlloc_311_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_311_, 0, v___x_305_);
lean_ctor_set(v_reuseFailAlloc_311_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_311_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_311_, 3, v_l_113_);
lean_ctor_set(v_reuseFailAlloc_311_, 4, v_l_281_);
v___x_307_ = v_reuseFailAlloc_311_;
goto v_reusejp_306_;
}
v_reusejp_306_:
{
lean_object* v___x_308_; 
v___x_308_ = lean_nat_add(v___x_260_, v_size_283_);
if (lean_obj_tag(v_r_282_) == 0)
{
lean_object* v_size_309_; 
v_size_309_ = lean_ctor_get(v_r_282_, 0);
lean_inc(v_size_309_);
v___y_293_ = v___x_307_;
v___y_294_ = v___x_308_;
v___y_295_ = v_size_309_;
goto v___jp_292_;
}
else
{
lean_object* v___x_310_; 
v___x_310_ = lean_unsigned_to_nat(0u);
v___y_293_ = v___x_307_;
v___y_294_ = v___x_308_;
v___y_295_ = v___x_310_;
goto v___jp_292_;
}
}
}
}
}
else
{
lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_324_; 
lean_del_object(v___x_116_);
v___x_320_ = lean_nat_add(v___x_260_, v_size_261_);
v___x_321_ = lean_nat_add(v___x_320_, v_size_262_);
lean_dec(v_size_262_);
v___x_322_ = lean_nat_add(v___x_320_, v_size_278_);
lean_dec(v___x_320_);
lean_inc_ref(v_l_113_);
if (v_isShared_277_ == 0)
{
lean_ctor_set(v___x_276_, 4, v_l_265_);
lean_ctor_set(v___x_276_, 3, v_l_113_);
lean_ctor_set(v___x_276_, 2, v_v_112_);
lean_ctor_set(v___x_276_, 1, v_k_111_);
lean_ctor_set(v___x_276_, 0, v___x_322_);
v___x_324_ = v___x_276_;
goto v_reusejp_323_;
}
else
{
lean_object* v_reuseFailAlloc_337_; 
v_reuseFailAlloc_337_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_337_, 0, v___x_322_);
lean_ctor_set(v_reuseFailAlloc_337_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_337_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_337_, 3, v_l_113_);
lean_ctor_set(v_reuseFailAlloc_337_, 4, v_l_265_);
v___x_324_ = v_reuseFailAlloc_337_;
goto v_reusejp_323_;
}
v_reusejp_323_:
{
lean_object* v___x_326_; uint8_t v_isShared_327_; uint8_t v_isSharedCheck_331_; 
v_isSharedCheck_331_ = !lean_is_exclusive(v_l_113_);
if (v_isSharedCheck_331_ == 0)
{
lean_object* v_unused_332_; lean_object* v_unused_333_; lean_object* v_unused_334_; lean_object* v_unused_335_; lean_object* v_unused_336_; 
v_unused_332_ = lean_ctor_get(v_l_113_, 4);
lean_dec(v_unused_332_);
v_unused_333_ = lean_ctor_get(v_l_113_, 3);
lean_dec(v_unused_333_);
v_unused_334_ = lean_ctor_get(v_l_113_, 2);
lean_dec(v_unused_334_);
v_unused_335_ = lean_ctor_get(v_l_113_, 1);
lean_dec(v_unused_335_);
v_unused_336_ = lean_ctor_get(v_l_113_, 0);
lean_dec(v_unused_336_);
v___x_326_ = v_l_113_;
v_isShared_327_ = v_isSharedCheck_331_;
goto v_resetjp_325_;
}
else
{
lean_dec(v_l_113_);
v___x_326_ = lean_box(0);
v_isShared_327_ = v_isSharedCheck_331_;
goto v_resetjp_325_;
}
v_resetjp_325_:
{
lean_object* v___x_329_; 
if (v_isShared_327_ == 0)
{
lean_ctor_set(v___x_326_, 4, v_r_266_);
lean_ctor_set(v___x_326_, 3, v___x_324_);
lean_ctor_set(v___x_326_, 2, v_v_264_);
lean_ctor_set(v___x_326_, 1, v_k_263_);
lean_ctor_set(v___x_326_, 0, v___x_321_);
v___x_329_ = v___x_326_;
goto v_reusejp_328_;
}
else
{
lean_object* v_reuseFailAlloc_330_; 
v_reuseFailAlloc_330_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_330_, 0, v___x_321_);
lean_ctor_set(v_reuseFailAlloc_330_, 1, v_k_263_);
lean_ctor_set(v_reuseFailAlloc_330_, 2, v_v_264_);
lean_ctor_set(v_reuseFailAlloc_330_, 3, v___x_324_);
lean_ctor_set(v_reuseFailAlloc_330_, 4, v_r_266_);
v___x_329_ = v_reuseFailAlloc_330_;
goto v_reusejp_328_;
}
v_reusejp_328_:
{
return v___x_329_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_344_; 
v_l_344_ = lean_ctor_get(v_impl_259_, 3);
lean_inc(v_l_344_);
if (lean_obj_tag(v_l_344_) == 0)
{
lean_object* v_r_345_; lean_object* v_k_346_; lean_object* v_v_347_; lean_object* v___x_349_; uint8_t v_isShared_350_; uint8_t v_isSharedCheck_370_; 
v_r_345_ = lean_ctor_get(v_impl_259_, 4);
v_k_346_ = lean_ctor_get(v_impl_259_, 1);
v_v_347_ = lean_ctor_get(v_impl_259_, 2);
v_isSharedCheck_370_ = !lean_is_exclusive(v_impl_259_);
if (v_isSharedCheck_370_ == 0)
{
lean_object* v_unused_371_; lean_object* v_unused_372_; 
v_unused_371_ = lean_ctor_get(v_impl_259_, 3);
lean_dec(v_unused_371_);
v_unused_372_ = lean_ctor_get(v_impl_259_, 0);
lean_dec(v_unused_372_);
v___x_349_ = v_impl_259_;
v_isShared_350_ = v_isSharedCheck_370_;
goto v_resetjp_348_;
}
else
{
lean_inc(v_r_345_);
lean_inc(v_v_347_);
lean_inc(v_k_346_);
lean_dec(v_impl_259_);
v___x_349_ = lean_box(0);
v_isShared_350_ = v_isSharedCheck_370_;
goto v_resetjp_348_;
}
v_resetjp_348_:
{
lean_object* v_k_351_; lean_object* v_v_352_; lean_object* v___x_354_; uint8_t v_isShared_355_; uint8_t v_isSharedCheck_366_; 
v_k_351_ = lean_ctor_get(v_l_344_, 1);
v_v_352_ = lean_ctor_get(v_l_344_, 2);
v_isSharedCheck_366_ = !lean_is_exclusive(v_l_344_);
if (v_isSharedCheck_366_ == 0)
{
lean_object* v_unused_367_; lean_object* v_unused_368_; lean_object* v_unused_369_; 
v_unused_367_ = lean_ctor_get(v_l_344_, 4);
lean_dec(v_unused_367_);
v_unused_368_ = lean_ctor_get(v_l_344_, 3);
lean_dec(v_unused_368_);
v_unused_369_ = lean_ctor_get(v_l_344_, 0);
lean_dec(v_unused_369_);
v___x_354_ = v_l_344_;
v_isShared_355_ = v_isSharedCheck_366_;
goto v_resetjp_353_;
}
else
{
lean_inc(v_v_352_);
lean_inc(v_k_351_);
lean_dec(v_l_344_);
v___x_354_ = lean_box(0);
v_isShared_355_ = v_isSharedCheck_366_;
goto v_resetjp_353_;
}
v_resetjp_353_:
{
lean_object* v___x_356_; lean_object* v___x_358_; 
v___x_356_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_345_, 2);
if (v_isShared_355_ == 0)
{
lean_ctor_set(v___x_354_, 4, v_r_345_);
lean_ctor_set(v___x_354_, 3, v_r_345_);
lean_ctor_set(v___x_354_, 2, v_v_112_);
lean_ctor_set(v___x_354_, 1, v_k_111_);
lean_ctor_set(v___x_354_, 0, v___x_260_);
v___x_358_ = v___x_354_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_365_; 
v_reuseFailAlloc_365_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_365_, 0, v___x_260_);
lean_ctor_set(v_reuseFailAlloc_365_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_365_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_365_, 3, v_r_345_);
lean_ctor_set(v_reuseFailAlloc_365_, 4, v_r_345_);
v___x_358_ = v_reuseFailAlloc_365_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
lean_object* v___x_360_; 
lean_inc(v_r_345_);
if (v_isShared_350_ == 0)
{
lean_ctor_set(v___x_349_, 3, v_r_345_);
lean_ctor_set(v___x_349_, 0, v___x_260_);
v___x_360_ = v___x_349_;
goto v_reusejp_359_;
}
else
{
lean_object* v_reuseFailAlloc_364_; 
v_reuseFailAlloc_364_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_364_, 0, v___x_260_);
lean_ctor_set(v_reuseFailAlloc_364_, 1, v_k_346_);
lean_ctor_set(v_reuseFailAlloc_364_, 2, v_v_347_);
lean_ctor_set(v_reuseFailAlloc_364_, 3, v_r_345_);
lean_ctor_set(v_reuseFailAlloc_364_, 4, v_r_345_);
v___x_360_ = v_reuseFailAlloc_364_;
goto v_reusejp_359_;
}
v_reusejp_359_:
{
lean_object* v___x_362_; 
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 4, v___x_360_);
lean_ctor_set(v___x_116_, 3, v___x_358_);
lean_ctor_set(v___x_116_, 2, v_v_352_);
lean_ctor_set(v___x_116_, 1, v_k_351_);
lean_ctor_set(v___x_116_, 0, v___x_356_);
v___x_362_ = v___x_116_;
goto v_reusejp_361_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v___x_356_);
lean_ctor_set(v_reuseFailAlloc_363_, 1, v_k_351_);
lean_ctor_set(v_reuseFailAlloc_363_, 2, v_v_352_);
lean_ctor_set(v_reuseFailAlloc_363_, 3, v___x_358_);
lean_ctor_set(v_reuseFailAlloc_363_, 4, v___x_360_);
v___x_362_ = v_reuseFailAlloc_363_;
goto v_reusejp_361_;
}
v_reusejp_361_:
{
return v___x_362_;
}
}
}
}
}
}
else
{
lean_object* v_r_373_; 
v_r_373_ = lean_ctor_get(v_impl_259_, 4);
lean_inc(v_r_373_);
if (lean_obj_tag(v_r_373_) == 0)
{
lean_object* v_k_374_; lean_object* v_v_375_; lean_object* v___x_377_; uint8_t v_isShared_378_; uint8_t v_isSharedCheck_386_; 
v_k_374_ = lean_ctor_get(v_impl_259_, 1);
v_v_375_ = lean_ctor_get(v_impl_259_, 2);
v_isSharedCheck_386_ = !lean_is_exclusive(v_impl_259_);
if (v_isSharedCheck_386_ == 0)
{
lean_object* v_unused_387_; lean_object* v_unused_388_; lean_object* v_unused_389_; 
v_unused_387_ = lean_ctor_get(v_impl_259_, 4);
lean_dec(v_unused_387_);
v_unused_388_ = lean_ctor_get(v_impl_259_, 3);
lean_dec(v_unused_388_);
v_unused_389_ = lean_ctor_get(v_impl_259_, 0);
lean_dec(v_unused_389_);
v___x_377_ = v_impl_259_;
v_isShared_378_ = v_isSharedCheck_386_;
goto v_resetjp_376_;
}
else
{
lean_inc(v_v_375_);
lean_inc(v_k_374_);
lean_dec(v_impl_259_);
v___x_377_ = lean_box(0);
v_isShared_378_ = v_isSharedCheck_386_;
goto v_resetjp_376_;
}
v_resetjp_376_:
{
lean_object* v___x_379_; lean_object* v___x_381_; 
v___x_379_ = lean_unsigned_to_nat(3u);
if (v_isShared_378_ == 0)
{
lean_ctor_set(v___x_377_, 4, v_l_344_);
lean_ctor_set(v___x_377_, 2, v_v_112_);
lean_ctor_set(v___x_377_, 1, v_k_111_);
lean_ctor_set(v___x_377_, 0, v___x_260_);
v___x_381_ = v___x_377_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_385_; 
v_reuseFailAlloc_385_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_385_, 0, v___x_260_);
lean_ctor_set(v_reuseFailAlloc_385_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_385_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_385_, 3, v_l_344_);
lean_ctor_set(v_reuseFailAlloc_385_, 4, v_l_344_);
v___x_381_ = v_reuseFailAlloc_385_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
lean_object* v___x_383_; 
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 4, v_r_373_);
lean_ctor_set(v___x_116_, 3, v___x_381_);
lean_ctor_set(v___x_116_, 2, v_v_375_);
lean_ctor_set(v___x_116_, 1, v_k_374_);
lean_ctor_set(v___x_116_, 0, v___x_379_);
v___x_383_ = v___x_116_;
goto v_reusejp_382_;
}
else
{
lean_object* v_reuseFailAlloc_384_; 
v_reuseFailAlloc_384_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_384_, 0, v___x_379_);
lean_ctor_set(v_reuseFailAlloc_384_, 1, v_k_374_);
lean_ctor_set(v_reuseFailAlloc_384_, 2, v_v_375_);
lean_ctor_set(v_reuseFailAlloc_384_, 3, v___x_381_);
lean_ctor_set(v_reuseFailAlloc_384_, 4, v_r_373_);
v___x_383_ = v_reuseFailAlloc_384_;
goto v_reusejp_382_;
}
v_reusejp_382_:
{
return v___x_383_;
}
}
}
}
else
{
lean_object* v___x_390_; lean_object* v___x_392_; 
v___x_390_ = lean_unsigned_to_nat(2u);
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 4, v_impl_259_);
lean_ctor_set(v___x_116_, 3, v_r_373_);
lean_ctor_set(v___x_116_, 0, v___x_390_);
v___x_392_ = v___x_116_;
goto v_reusejp_391_;
}
else
{
lean_object* v_reuseFailAlloc_393_; 
v_reuseFailAlloc_393_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_393_, 0, v___x_390_);
lean_ctor_set(v_reuseFailAlloc_393_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_393_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_393_, 3, v_r_373_);
lean_ctor_set(v_reuseFailAlloc_393_, 4, v_impl_259_);
v___x_392_ = v_reuseFailAlloc_393_;
goto v_reusejp_391_;
}
v_reusejp_391_:
{
return v___x_392_;
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_395_ = lean_unsigned_to_nat(1u);
v___x_396_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_396_, 0, v___x_395_);
lean_ctor_set(v___x_396_, 1, v_k_107_);
lean_ctor_set(v___x_396_, 2, v_v_108_);
lean_ctor_set(v___x_396_, 3, v_t_109_);
lean_ctor_set(v___x_396_, 4, v_t_109_);
return v___x_396_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10(lean_object* v_init_401_, lean_object* v_x_402_){
_start:
{
if (lean_obj_tag(v_x_402_) == 0)
{
lean_object* v_k_403_; lean_object* v_v_404_; lean_object* v_l_405_; lean_object* v_r_406_; lean_object* v___x_407_; 
v_k_403_ = lean_ctor_get(v_x_402_, 1);
lean_inc(v_k_403_);
v_v_404_ = lean_ctor_get(v_x_402_, 2);
lean_inc(v_v_404_);
v_l_405_ = lean_ctor_get(v_x_402_, 3);
lean_inc(v_l_405_);
v_r_406_ = lean_ctor_get(v_x_402_, 4);
lean_inc(v_r_406_);
lean_dec_ref_known(v_x_402_, 5);
v___x_407_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10(v_init_401_, v_l_405_);
if (lean_obj_tag(v___x_407_) == 0)
{
lean_dec(v_r_406_);
lean_dec(v_v_404_);
lean_dec(v_k_403_);
return v___x_407_;
}
else
{
if (lean_obj_tag(v_v_404_) == 4)
{
lean_object* v_a_408_; lean_object* v___x_410_; uint8_t v_isShared_411_; uint8_t v_isSharedCheck_522_; 
v_a_408_ = lean_ctor_get(v___x_407_, 0);
v_isSharedCheck_522_ = !lean_is_exclusive(v___x_407_);
if (v_isSharedCheck_522_ == 0)
{
v___x_410_ = v___x_407_;
v_isShared_411_ = v_isSharedCheck_522_;
goto v_resetjp_409_;
}
else
{
lean_inc(v_a_408_);
lean_dec(v___x_407_);
v___x_410_ = lean_box(0);
v_isShared_411_ = v_isSharedCheck_522_;
goto v_resetjp_409_;
}
v_resetjp_409_:
{
lean_object* v_elems_412_; lean_object* v___x_413_; lean_object* v___x_414_; uint8_t v___x_415_; 
v_elems_412_ = lean_ctor_get(v_v_404_, 0);
lean_inc_ref(v_elems_412_);
lean_dec_ref_known(v_v_404_, 1);
v___x_413_ = lean_array_get_size(v_elems_412_);
v___x_414_ = lean_unsigned_to_nat(8u);
v___x_415_ = lean_nat_dec_eq(v___x_413_, v___x_414_);
if (v___x_415_ == 0)
{
lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_420_; 
lean_dec_ref(v_elems_412_);
lean_dec(v_a_408_);
lean_dec(v_r_406_);
lean_dec(v_k_403_);
v___x_416_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__0));
v___x_417_ = l_Nat_reprFast(v___x_413_);
v___x_418_ = lean_string_append(v___x_416_, v___x_417_);
lean_dec_ref(v___x_417_);
if (v_isShared_411_ == 0)
{
lean_ctor_set_tag(v___x_410_, 0);
lean_ctor_set(v___x_410_, 0, v___x_418_);
v___x_420_ = v___x_410_;
goto v_reusejp_419_;
}
else
{
lean_object* v_reuseFailAlloc_421_; 
v_reuseFailAlloc_421_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_421_, 0, v___x_418_);
v___x_420_ = v_reuseFailAlloc_421_;
goto v_reusejp_419_;
}
v_reusejp_419_:
{
return v___x_420_;
}
}
else
{
lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; 
lean_del_object(v___x_410_);
v___x_422_ = lean_box(0);
v___x_423_ = lean_unsigned_to_nat(0u);
v___x_424_ = lean_array_get_borrowed(v___x_422_, v_elems_412_, v___x_423_);
lean_inc(v___x_424_);
v___x_425_ = l_Lean_Json_getNat_x3f(v___x_424_);
if (lean_obj_tag(v___x_425_) == 0)
{
lean_object* v_a_426_; lean_object* v___x_428_; uint8_t v_isShared_429_; uint8_t v_isSharedCheck_433_; 
lean_dec_ref(v_elems_412_);
lean_dec(v_a_408_);
lean_dec(v_r_406_);
lean_dec(v_k_403_);
v_a_426_ = lean_ctor_get(v___x_425_, 0);
v_isSharedCheck_433_ = !lean_is_exclusive(v___x_425_);
if (v_isSharedCheck_433_ == 0)
{
v___x_428_ = v___x_425_;
v_isShared_429_ = v_isSharedCheck_433_;
goto v_resetjp_427_;
}
else
{
lean_inc(v_a_426_);
lean_dec(v___x_425_);
v___x_428_ = lean_box(0);
v_isShared_429_ = v_isSharedCheck_433_;
goto v_resetjp_427_;
}
v_resetjp_427_:
{
lean_object* v___x_431_; 
if (v_isShared_429_ == 0)
{
v___x_431_ = v___x_428_;
goto v_reusejp_430_;
}
else
{
lean_object* v_reuseFailAlloc_432_; 
v_reuseFailAlloc_432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_432_, 0, v_a_426_);
v___x_431_ = v_reuseFailAlloc_432_;
goto v_reusejp_430_;
}
v_reusejp_430_:
{
return v___x_431_;
}
}
}
else
{
lean_object* v_a_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; 
v_a_434_ = lean_ctor_get(v___x_425_, 0);
lean_inc(v_a_434_);
lean_dec_ref_known(v___x_425_, 1);
v___x_435_ = lean_unsigned_to_nat(1u);
v___x_436_ = lean_array_get_borrowed(v___x_422_, v_elems_412_, v___x_435_);
lean_inc(v___x_436_);
v___x_437_ = l_Lean_Json_getNat_x3f(v___x_436_);
if (lean_obj_tag(v___x_437_) == 0)
{
lean_object* v_a_438_; lean_object* v___x_440_; uint8_t v_isShared_441_; uint8_t v_isSharedCheck_445_; 
lean_dec(v_a_434_);
lean_dec_ref(v_elems_412_);
lean_dec(v_a_408_);
lean_dec(v_r_406_);
lean_dec(v_k_403_);
v_a_438_ = lean_ctor_get(v___x_437_, 0);
v_isSharedCheck_445_ = !lean_is_exclusive(v___x_437_);
if (v_isSharedCheck_445_ == 0)
{
v___x_440_ = v___x_437_;
v_isShared_441_ = v_isSharedCheck_445_;
goto v_resetjp_439_;
}
else
{
lean_inc(v_a_438_);
lean_dec(v___x_437_);
v___x_440_ = lean_box(0);
v_isShared_441_ = v_isSharedCheck_445_;
goto v_resetjp_439_;
}
v_resetjp_439_:
{
lean_object* v___x_443_; 
if (v_isShared_441_ == 0)
{
v___x_443_ = v___x_440_;
goto v_reusejp_442_;
}
else
{
lean_object* v_reuseFailAlloc_444_; 
v_reuseFailAlloc_444_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_444_, 0, v_a_438_);
v___x_443_ = v_reuseFailAlloc_444_;
goto v_reusejp_442_;
}
v_reusejp_442_:
{
return v___x_443_;
}
}
}
else
{
lean_object* v_a_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; 
v_a_446_ = lean_ctor_get(v___x_437_, 0);
lean_inc(v_a_446_);
lean_dec_ref_known(v___x_437_, 1);
v___x_447_ = lean_unsigned_to_nat(2u);
v___x_448_ = lean_array_get_borrowed(v___x_422_, v_elems_412_, v___x_447_);
lean_inc(v___x_448_);
v___x_449_ = l_Lean_Json_getNat_x3f(v___x_448_);
if (lean_obj_tag(v___x_449_) == 0)
{
lean_object* v_a_450_; lean_object* v___x_452_; uint8_t v_isShared_453_; uint8_t v_isSharedCheck_457_; 
lean_dec(v_a_446_);
lean_dec(v_a_434_);
lean_dec_ref(v_elems_412_);
lean_dec(v_a_408_);
lean_dec(v_r_406_);
lean_dec(v_k_403_);
v_a_450_ = lean_ctor_get(v___x_449_, 0);
v_isSharedCheck_457_ = !lean_is_exclusive(v___x_449_);
if (v_isSharedCheck_457_ == 0)
{
v___x_452_ = v___x_449_;
v_isShared_453_ = v_isSharedCheck_457_;
goto v_resetjp_451_;
}
else
{
lean_inc(v_a_450_);
lean_dec(v___x_449_);
v___x_452_ = lean_box(0);
v_isShared_453_ = v_isSharedCheck_457_;
goto v_resetjp_451_;
}
v_resetjp_451_:
{
lean_object* v___x_455_; 
if (v_isShared_453_ == 0)
{
v___x_455_ = v___x_452_;
goto v_reusejp_454_;
}
else
{
lean_object* v_reuseFailAlloc_456_; 
v_reuseFailAlloc_456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_456_, 0, v_a_450_);
v___x_455_ = v_reuseFailAlloc_456_;
goto v_reusejp_454_;
}
v_reusejp_454_:
{
return v___x_455_;
}
}
}
else
{
lean_object* v_a_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; 
v_a_458_ = lean_ctor_get(v___x_449_, 0);
lean_inc(v_a_458_);
lean_dec_ref_known(v___x_449_, 1);
v___x_459_ = lean_unsigned_to_nat(3u);
v___x_460_ = lean_array_get_borrowed(v___x_422_, v_elems_412_, v___x_459_);
lean_inc(v___x_460_);
v___x_461_ = l_Lean_Json_getNat_x3f(v___x_460_);
if (lean_obj_tag(v___x_461_) == 0)
{
lean_object* v_a_462_; lean_object* v___x_464_; uint8_t v_isShared_465_; uint8_t v_isSharedCheck_469_; 
lean_dec(v_a_458_);
lean_dec(v_a_446_);
lean_dec(v_a_434_);
lean_dec_ref(v_elems_412_);
lean_dec(v_a_408_);
lean_dec(v_r_406_);
lean_dec(v_k_403_);
v_a_462_ = lean_ctor_get(v___x_461_, 0);
v_isSharedCheck_469_ = !lean_is_exclusive(v___x_461_);
if (v_isSharedCheck_469_ == 0)
{
v___x_464_ = v___x_461_;
v_isShared_465_ = v_isSharedCheck_469_;
goto v_resetjp_463_;
}
else
{
lean_inc(v_a_462_);
lean_dec(v___x_461_);
v___x_464_ = lean_box(0);
v_isShared_465_ = v_isSharedCheck_469_;
goto v_resetjp_463_;
}
v_resetjp_463_:
{
lean_object* v___x_467_; 
if (v_isShared_465_ == 0)
{
v___x_467_ = v___x_464_;
goto v_reusejp_466_;
}
else
{
lean_object* v_reuseFailAlloc_468_; 
v_reuseFailAlloc_468_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_468_, 0, v_a_462_);
v___x_467_ = v_reuseFailAlloc_468_;
goto v_reusejp_466_;
}
v_reusejp_466_:
{
return v___x_467_;
}
}
}
else
{
lean_object* v_a_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; 
v_a_470_ = lean_ctor_get(v___x_461_, 0);
lean_inc(v_a_470_);
lean_dec_ref_known(v___x_461_, 1);
v___x_471_ = lean_unsigned_to_nat(4u);
v___x_472_ = lean_array_get_borrowed(v___x_422_, v_elems_412_, v___x_471_);
lean_inc(v___x_472_);
v___x_473_ = l_Lean_Json_getNat_x3f(v___x_472_);
if (lean_obj_tag(v___x_473_) == 0)
{
lean_object* v_a_474_; lean_object* v___x_476_; uint8_t v_isShared_477_; uint8_t v_isSharedCheck_481_; 
lean_dec(v_a_470_);
lean_dec(v_a_458_);
lean_dec(v_a_446_);
lean_dec(v_a_434_);
lean_dec_ref(v_elems_412_);
lean_dec(v_a_408_);
lean_dec(v_r_406_);
lean_dec(v_k_403_);
v_a_474_ = lean_ctor_get(v___x_473_, 0);
v_isSharedCheck_481_ = !lean_is_exclusive(v___x_473_);
if (v_isSharedCheck_481_ == 0)
{
v___x_476_ = v___x_473_;
v_isShared_477_ = v_isSharedCheck_481_;
goto v_resetjp_475_;
}
else
{
lean_inc(v_a_474_);
lean_dec(v___x_473_);
v___x_476_ = lean_box(0);
v_isShared_477_ = v_isSharedCheck_481_;
goto v_resetjp_475_;
}
v_resetjp_475_:
{
lean_object* v___x_479_; 
if (v_isShared_477_ == 0)
{
v___x_479_ = v___x_476_;
goto v_reusejp_478_;
}
else
{
lean_object* v_reuseFailAlloc_480_; 
v_reuseFailAlloc_480_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_480_, 0, v_a_474_);
v___x_479_ = v_reuseFailAlloc_480_;
goto v_reusejp_478_;
}
v_reusejp_478_:
{
return v___x_479_;
}
}
}
else
{
lean_object* v_a_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; 
v_a_482_ = lean_ctor_get(v___x_473_, 0);
lean_inc(v_a_482_);
lean_dec_ref_known(v___x_473_, 1);
v___x_483_ = lean_unsigned_to_nat(5u);
v___x_484_ = lean_array_get_borrowed(v___x_422_, v_elems_412_, v___x_483_);
lean_inc(v___x_484_);
v___x_485_ = l_Lean_Json_getNat_x3f(v___x_484_);
if (lean_obj_tag(v___x_485_) == 0)
{
lean_object* v_a_486_; lean_object* v___x_488_; uint8_t v_isShared_489_; uint8_t v_isSharedCheck_493_; 
lean_dec(v_a_482_);
lean_dec(v_a_470_);
lean_dec(v_a_458_);
lean_dec(v_a_446_);
lean_dec(v_a_434_);
lean_dec_ref(v_elems_412_);
lean_dec(v_a_408_);
lean_dec(v_r_406_);
lean_dec(v_k_403_);
v_a_486_ = lean_ctor_get(v___x_485_, 0);
v_isSharedCheck_493_ = !lean_is_exclusive(v___x_485_);
if (v_isSharedCheck_493_ == 0)
{
v___x_488_ = v___x_485_;
v_isShared_489_ = v_isSharedCheck_493_;
goto v_resetjp_487_;
}
else
{
lean_inc(v_a_486_);
lean_dec(v___x_485_);
v___x_488_ = lean_box(0);
v_isShared_489_ = v_isSharedCheck_493_;
goto v_resetjp_487_;
}
v_resetjp_487_:
{
lean_object* v___x_491_; 
if (v_isShared_489_ == 0)
{
v___x_491_ = v___x_488_;
goto v_reusejp_490_;
}
else
{
lean_object* v_reuseFailAlloc_492_; 
v_reuseFailAlloc_492_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_492_, 0, v_a_486_);
v___x_491_ = v_reuseFailAlloc_492_;
goto v_reusejp_490_;
}
v_reusejp_490_:
{
return v___x_491_;
}
}
}
else
{
lean_object* v_a_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; 
v_a_494_ = lean_ctor_get(v___x_485_, 0);
lean_inc(v_a_494_);
lean_dec_ref_known(v___x_485_, 1);
v___x_495_ = lean_unsigned_to_nat(6u);
v___x_496_ = lean_array_get_borrowed(v___x_422_, v_elems_412_, v___x_495_);
lean_inc(v___x_496_);
v___x_497_ = l_Lean_Json_getNat_x3f(v___x_496_);
if (lean_obj_tag(v___x_497_) == 0)
{
lean_object* v_a_498_; lean_object* v___x_500_; uint8_t v_isShared_501_; uint8_t v_isSharedCheck_505_; 
lean_dec(v_a_494_);
lean_dec(v_a_482_);
lean_dec(v_a_470_);
lean_dec(v_a_458_);
lean_dec(v_a_446_);
lean_dec(v_a_434_);
lean_dec_ref(v_elems_412_);
lean_dec(v_a_408_);
lean_dec(v_r_406_);
lean_dec(v_k_403_);
v_a_498_ = lean_ctor_get(v___x_497_, 0);
v_isSharedCheck_505_ = !lean_is_exclusive(v___x_497_);
if (v_isSharedCheck_505_ == 0)
{
v___x_500_ = v___x_497_;
v_isShared_501_ = v_isSharedCheck_505_;
goto v_resetjp_499_;
}
else
{
lean_inc(v_a_498_);
lean_dec(v___x_497_);
v___x_500_ = lean_box(0);
v_isShared_501_ = v_isSharedCheck_505_;
goto v_resetjp_499_;
}
v_resetjp_499_:
{
lean_object* v___x_503_; 
if (v_isShared_501_ == 0)
{
v___x_503_ = v___x_500_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v_a_498_);
v___x_503_ = v_reuseFailAlloc_504_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
return v___x_503_;
}
}
}
else
{
lean_object* v_a_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; 
v_a_506_ = lean_ctor_get(v___x_497_, 0);
lean_inc(v_a_506_);
lean_dec_ref_known(v___x_497_, 1);
v___x_507_ = lean_unsigned_to_nat(7u);
v___x_508_ = lean_array_get(v___x_422_, v_elems_412_, v___x_507_);
lean_dec_ref(v_elems_412_);
v___x_509_ = l_Lean_Json_getNat_x3f(v___x_508_);
if (lean_obj_tag(v___x_509_) == 0)
{
lean_object* v_a_510_; lean_object* v___x_512_; uint8_t v_isShared_513_; uint8_t v_isSharedCheck_517_; 
lean_dec(v_a_506_);
lean_dec(v_a_494_);
lean_dec(v_a_482_);
lean_dec(v_a_470_);
lean_dec(v_a_458_);
lean_dec(v_a_446_);
lean_dec(v_a_434_);
lean_dec(v_a_408_);
lean_dec(v_r_406_);
lean_dec(v_k_403_);
v_a_510_ = lean_ctor_get(v___x_509_, 0);
v_isSharedCheck_517_ = !lean_is_exclusive(v___x_509_);
if (v_isSharedCheck_517_ == 0)
{
v___x_512_ = v___x_509_;
v_isShared_513_ = v_isSharedCheck_517_;
goto v_resetjp_511_;
}
else
{
lean_inc(v_a_510_);
lean_dec(v___x_509_);
v___x_512_ = lean_box(0);
v_isShared_513_ = v_isSharedCheck_517_;
goto v_resetjp_511_;
}
v_resetjp_511_:
{
lean_object* v___x_515_; 
if (v_isShared_513_ == 0)
{
v___x_515_ = v___x_512_;
goto v_reusejp_514_;
}
else
{
lean_object* v_reuseFailAlloc_516_; 
v_reuseFailAlloc_516_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_516_, 0, v_a_510_);
v___x_515_ = v_reuseFailAlloc_516_;
goto v_reusejp_514_;
}
v_reusejp_514_:
{
return v___x_515_;
}
}
}
else
{
lean_object* v_a_518_; lean_object* v___x_519_; lean_object* v___x_520_; 
v_a_518_ = lean_ctor_get(v___x_509_, 0);
lean_inc(v_a_518_);
lean_dec_ref_known(v___x_509_, 1);
v___x_519_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_519_, 0, v_a_434_);
lean_ctor_set(v___x_519_, 1, v_a_446_);
lean_ctor_set(v___x_519_, 2, v_a_458_);
lean_ctor_set(v___x_519_, 3, v_a_470_);
lean_ctor_set(v___x_519_, 4, v_a_482_);
lean_ctor_set(v___x_519_, 5, v_a_494_);
lean_ctor_set(v___x_519_, 6, v_a_506_);
lean_ctor_set(v___x_519_, 7, v_a_518_);
v___x_520_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__9___redArg(v_k_403_, v___x_519_, v_a_408_);
v_init_401_ = v___x_520_;
v_x_402_ = v_r_406_;
goto _start;
}
}
}
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_523_; 
lean_dec_ref_known(v___x_407_, 1);
lean_dec(v_r_406_);
lean_dec(v_v_404_);
lean_dec(v_k_403_);
v___x_523_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__2));
return v___x_523_;
}
}
}
else
{
lean_object* v___x_524_; 
v___x_524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_524_, 0, v_init_401_);
return v___x_524_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3(lean_object* v_j_525_, lean_object* v_k_526_){
_start:
{
lean_object* v___x_527_; lean_object* v___x_528_; 
v___x_527_ = l_Lean_Json_getObjValD(v_j_525_, v_k_526_);
v___x_528_ = l_Lean_Json_getObj_x3f(v___x_527_);
if (lean_obj_tag(v___x_528_) == 0)
{
lean_object* v_a_529_; lean_object* v___x_531_; uint8_t v_isShared_532_; uint8_t v_isSharedCheck_536_; 
v_a_529_ = lean_ctor_get(v___x_528_, 0);
v_isSharedCheck_536_ = !lean_is_exclusive(v___x_528_);
if (v_isSharedCheck_536_ == 0)
{
v___x_531_ = v___x_528_;
v_isShared_532_ = v_isSharedCheck_536_;
goto v_resetjp_530_;
}
else
{
lean_inc(v_a_529_);
lean_dec(v___x_528_);
v___x_531_ = lean_box(0);
v_isShared_532_ = v_isSharedCheck_536_;
goto v_resetjp_530_;
}
v_resetjp_530_:
{
lean_object* v___x_534_; 
if (v_isShared_532_ == 0)
{
v___x_534_ = v___x_531_;
goto v_reusejp_533_;
}
else
{
lean_object* v_reuseFailAlloc_535_; 
v_reuseFailAlloc_535_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_535_, 0, v_a_529_);
v___x_534_ = v_reuseFailAlloc_535_;
goto v_reusejp_533_;
}
v_reusejp_533_:
{
return v___x_534_;
}
}
}
else
{
lean_object* v_a_537_; lean_object* v___x_538_; lean_object* v___x_539_; 
v_a_537_ = lean_ctor_get(v___x_528_, 0);
lean_inc(v_a_537_);
lean_dec_ref_known(v___x_528_, 1);
v___x_538_ = lean_box(1);
v___x_539_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10(v___x_538_, v_a_537_);
return v___x_539_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___boxed(lean_object* v_j_540_, lean_object* v_k_541_){
_start:
{
lean_object* v_res_542_; 
v_res_542_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3(v_j_540_, v_k_541_);
lean_dec_ref(v_k_541_);
return v_res_542_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__5___redArg(lean_object* v_k_543_, lean_object* v_v_544_, lean_object* v_t_545_){
_start:
{
if (lean_obj_tag(v_t_545_) == 0)
{
lean_object* v_size_546_; lean_object* v_k_547_; lean_object* v_v_548_; lean_object* v_l_549_; lean_object* v_r_550_; lean_object* v___x_552_; uint8_t v_isShared_553_; uint8_t v_isSharedCheck_830_; 
v_size_546_ = lean_ctor_get(v_t_545_, 0);
v_k_547_ = lean_ctor_get(v_t_545_, 1);
v_v_548_ = lean_ctor_get(v_t_545_, 2);
v_l_549_ = lean_ctor_get(v_t_545_, 3);
v_r_550_ = lean_ctor_get(v_t_545_, 4);
v_isSharedCheck_830_ = !lean_is_exclusive(v_t_545_);
if (v_isSharedCheck_830_ == 0)
{
v___x_552_ = v_t_545_;
v_isShared_553_ = v_isSharedCheck_830_;
goto v_resetjp_551_;
}
else
{
lean_inc(v_r_550_);
lean_inc(v_l_549_);
lean_inc(v_v_548_);
lean_inc(v_k_547_);
lean_inc(v_size_546_);
lean_dec(v_t_545_);
v___x_552_ = lean_box(0);
v_isShared_553_ = v_isSharedCheck_830_;
goto v_resetjp_551_;
}
v_resetjp_551_:
{
uint8_t v___x_554_; 
v___x_554_ = l_Lean_Lsp_instOrdRefIdent_ord(v_k_543_, v_k_547_);
switch(v___x_554_)
{
case 0:
{
lean_object* v_impl_555_; lean_object* v___x_556_; 
lean_dec(v_size_546_);
v_impl_555_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__5___redArg(v_k_543_, v_v_544_, v_l_549_);
v___x_556_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_550_) == 0)
{
lean_object* v_size_557_; lean_object* v_size_558_; lean_object* v_k_559_; lean_object* v_v_560_; lean_object* v_l_561_; lean_object* v_r_562_; lean_object* v___x_563_; lean_object* v___x_564_; uint8_t v___x_565_; 
v_size_557_ = lean_ctor_get(v_r_550_, 0);
v_size_558_ = lean_ctor_get(v_impl_555_, 0);
v_k_559_ = lean_ctor_get(v_impl_555_, 1);
v_v_560_ = lean_ctor_get(v_impl_555_, 2);
v_l_561_ = lean_ctor_get(v_impl_555_, 3);
v_r_562_ = lean_ctor_get(v_impl_555_, 4);
lean_inc(v_r_562_);
v___x_563_ = lean_unsigned_to_nat(3u);
v___x_564_ = lean_nat_mul(v___x_563_, v_size_557_);
v___x_565_ = lean_nat_dec_lt(v___x_564_, v_size_558_);
lean_dec(v___x_564_);
if (v___x_565_ == 0)
{
lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_569_; 
lean_dec(v_r_562_);
v___x_566_ = lean_nat_add(v___x_556_, v_size_558_);
v___x_567_ = lean_nat_add(v___x_566_, v_size_557_);
lean_dec(v___x_566_);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 3, v_impl_555_);
lean_ctor_set(v___x_552_, 0, v___x_567_);
v___x_569_ = v___x_552_;
goto v_reusejp_568_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v___x_567_);
lean_ctor_set(v_reuseFailAlloc_570_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_570_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_570_, 3, v_impl_555_);
lean_ctor_set(v_reuseFailAlloc_570_, 4, v_r_550_);
v___x_569_ = v_reuseFailAlloc_570_;
goto v_reusejp_568_;
}
v_reusejp_568_:
{
return v___x_569_;
}
}
else
{
lean_object* v___x_572_; uint8_t v_isShared_573_; uint8_t v_isSharedCheck_636_; 
lean_inc(v_l_561_);
lean_inc(v_v_560_);
lean_inc(v_k_559_);
lean_inc(v_size_558_);
v_isSharedCheck_636_ = !lean_is_exclusive(v_impl_555_);
if (v_isSharedCheck_636_ == 0)
{
lean_object* v_unused_637_; lean_object* v_unused_638_; lean_object* v_unused_639_; lean_object* v_unused_640_; lean_object* v_unused_641_; 
v_unused_637_ = lean_ctor_get(v_impl_555_, 4);
lean_dec(v_unused_637_);
v_unused_638_ = lean_ctor_get(v_impl_555_, 3);
lean_dec(v_unused_638_);
v_unused_639_ = lean_ctor_get(v_impl_555_, 2);
lean_dec(v_unused_639_);
v_unused_640_ = lean_ctor_get(v_impl_555_, 1);
lean_dec(v_unused_640_);
v_unused_641_ = lean_ctor_get(v_impl_555_, 0);
lean_dec(v_unused_641_);
v___x_572_ = v_impl_555_;
v_isShared_573_ = v_isSharedCheck_636_;
goto v_resetjp_571_;
}
else
{
lean_dec(v_impl_555_);
v___x_572_ = lean_box(0);
v_isShared_573_ = v_isSharedCheck_636_;
goto v_resetjp_571_;
}
v_resetjp_571_:
{
lean_object* v_size_574_; lean_object* v_size_575_; lean_object* v_k_576_; lean_object* v_v_577_; lean_object* v_l_578_; lean_object* v_r_579_; lean_object* v___x_580_; lean_object* v___x_581_; uint8_t v___x_582_; 
v_size_574_ = lean_ctor_get(v_l_561_, 0);
v_size_575_ = lean_ctor_get(v_r_562_, 0);
v_k_576_ = lean_ctor_get(v_r_562_, 1);
v_v_577_ = lean_ctor_get(v_r_562_, 2);
v_l_578_ = lean_ctor_get(v_r_562_, 3);
v_r_579_ = lean_ctor_get(v_r_562_, 4);
v___x_580_ = lean_unsigned_to_nat(2u);
v___x_581_ = lean_nat_mul(v___x_580_, v_size_574_);
v___x_582_ = lean_nat_dec_lt(v_size_575_, v___x_581_);
lean_dec(v___x_581_);
if (v___x_582_ == 0)
{
lean_object* v___x_584_; uint8_t v_isShared_585_; uint8_t v_isSharedCheck_611_; 
lean_inc(v_r_579_);
lean_inc(v_l_578_);
lean_inc(v_v_577_);
lean_inc(v_k_576_);
v_isSharedCheck_611_ = !lean_is_exclusive(v_r_562_);
if (v_isSharedCheck_611_ == 0)
{
lean_object* v_unused_612_; lean_object* v_unused_613_; lean_object* v_unused_614_; lean_object* v_unused_615_; lean_object* v_unused_616_; 
v_unused_612_ = lean_ctor_get(v_r_562_, 4);
lean_dec(v_unused_612_);
v_unused_613_ = lean_ctor_get(v_r_562_, 3);
lean_dec(v_unused_613_);
v_unused_614_ = lean_ctor_get(v_r_562_, 2);
lean_dec(v_unused_614_);
v_unused_615_ = lean_ctor_get(v_r_562_, 1);
lean_dec(v_unused_615_);
v_unused_616_ = lean_ctor_get(v_r_562_, 0);
lean_dec(v_unused_616_);
v___x_584_ = v_r_562_;
v_isShared_585_ = v_isSharedCheck_611_;
goto v_resetjp_583_;
}
else
{
lean_dec(v_r_562_);
v___x_584_ = lean_box(0);
v_isShared_585_ = v_isSharedCheck_611_;
goto v_resetjp_583_;
}
v_resetjp_583_:
{
lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___y_589_; lean_object* v___y_590_; lean_object* v___y_591_; lean_object* v___x_599_; lean_object* v___y_601_; 
v___x_586_ = lean_nat_add(v___x_556_, v_size_558_);
lean_dec(v_size_558_);
v___x_587_ = lean_nat_add(v___x_586_, v_size_557_);
lean_dec(v___x_586_);
v___x_599_ = lean_nat_add(v___x_556_, v_size_574_);
if (lean_obj_tag(v_l_578_) == 0)
{
lean_object* v_size_609_; 
v_size_609_ = lean_ctor_get(v_l_578_, 0);
lean_inc(v_size_609_);
v___y_601_ = v_size_609_;
goto v___jp_600_;
}
else
{
lean_object* v___x_610_; 
v___x_610_ = lean_unsigned_to_nat(0u);
v___y_601_ = v___x_610_;
goto v___jp_600_;
}
v___jp_588_:
{
lean_object* v___x_592_; lean_object* v___x_594_; 
v___x_592_ = lean_nat_add(v___y_589_, v___y_591_);
lean_dec(v___y_591_);
lean_dec(v___y_589_);
if (v_isShared_585_ == 0)
{
lean_ctor_set(v___x_584_, 4, v_r_550_);
lean_ctor_set(v___x_584_, 3, v_r_579_);
lean_ctor_set(v___x_584_, 2, v_v_548_);
lean_ctor_set(v___x_584_, 1, v_k_547_);
lean_ctor_set(v___x_584_, 0, v___x_592_);
v___x_594_ = v___x_584_;
goto v_reusejp_593_;
}
else
{
lean_object* v_reuseFailAlloc_598_; 
v_reuseFailAlloc_598_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_598_, 0, v___x_592_);
lean_ctor_set(v_reuseFailAlloc_598_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_598_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_598_, 3, v_r_579_);
lean_ctor_set(v_reuseFailAlloc_598_, 4, v_r_550_);
v___x_594_ = v_reuseFailAlloc_598_;
goto v_reusejp_593_;
}
v_reusejp_593_:
{
lean_object* v___x_596_; 
if (v_isShared_573_ == 0)
{
lean_ctor_set(v___x_572_, 4, v___x_594_);
lean_ctor_set(v___x_572_, 3, v___y_590_);
lean_ctor_set(v___x_572_, 2, v_v_577_);
lean_ctor_set(v___x_572_, 1, v_k_576_);
lean_ctor_set(v___x_572_, 0, v___x_587_);
v___x_596_ = v___x_572_;
goto v_reusejp_595_;
}
else
{
lean_object* v_reuseFailAlloc_597_; 
v_reuseFailAlloc_597_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_597_, 0, v___x_587_);
lean_ctor_set(v_reuseFailAlloc_597_, 1, v_k_576_);
lean_ctor_set(v_reuseFailAlloc_597_, 2, v_v_577_);
lean_ctor_set(v_reuseFailAlloc_597_, 3, v___y_590_);
lean_ctor_set(v_reuseFailAlloc_597_, 4, v___x_594_);
v___x_596_ = v_reuseFailAlloc_597_;
goto v_reusejp_595_;
}
v_reusejp_595_:
{
return v___x_596_;
}
}
}
v___jp_600_:
{
lean_object* v___x_602_; lean_object* v___x_604_; 
v___x_602_ = lean_nat_add(v___x_599_, v___y_601_);
lean_dec(v___y_601_);
lean_dec(v___x_599_);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 4, v_l_578_);
lean_ctor_set(v___x_552_, 3, v_l_561_);
lean_ctor_set(v___x_552_, 2, v_v_560_);
lean_ctor_set(v___x_552_, 1, v_k_559_);
lean_ctor_set(v___x_552_, 0, v___x_602_);
v___x_604_ = v___x_552_;
goto v_reusejp_603_;
}
else
{
lean_object* v_reuseFailAlloc_608_; 
v_reuseFailAlloc_608_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_608_, 0, v___x_602_);
lean_ctor_set(v_reuseFailAlloc_608_, 1, v_k_559_);
lean_ctor_set(v_reuseFailAlloc_608_, 2, v_v_560_);
lean_ctor_set(v_reuseFailAlloc_608_, 3, v_l_561_);
lean_ctor_set(v_reuseFailAlloc_608_, 4, v_l_578_);
v___x_604_ = v_reuseFailAlloc_608_;
goto v_reusejp_603_;
}
v_reusejp_603_:
{
lean_object* v___x_605_; 
v___x_605_ = lean_nat_add(v___x_556_, v_size_557_);
if (lean_obj_tag(v_r_579_) == 0)
{
lean_object* v_size_606_; 
v_size_606_ = lean_ctor_get(v_r_579_, 0);
lean_inc(v_size_606_);
v___y_589_ = v___x_605_;
v___y_590_ = v___x_604_;
v___y_591_ = v_size_606_;
goto v___jp_588_;
}
else
{
lean_object* v___x_607_; 
v___x_607_ = lean_unsigned_to_nat(0u);
v___y_589_ = v___x_605_;
v___y_590_ = v___x_604_;
v___y_591_ = v___x_607_;
goto v___jp_588_;
}
}
}
}
}
else
{
lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_622_; 
lean_del_object(v___x_552_);
v___x_617_ = lean_nat_add(v___x_556_, v_size_558_);
lean_dec(v_size_558_);
v___x_618_ = lean_nat_add(v___x_617_, v_size_557_);
lean_dec(v___x_617_);
v___x_619_ = lean_nat_add(v___x_556_, v_size_557_);
v___x_620_ = lean_nat_add(v___x_619_, v_size_575_);
lean_dec(v___x_619_);
lean_inc_ref(v_r_550_);
if (v_isShared_573_ == 0)
{
lean_ctor_set(v___x_572_, 4, v_r_550_);
lean_ctor_set(v___x_572_, 3, v_r_562_);
lean_ctor_set(v___x_572_, 2, v_v_548_);
lean_ctor_set(v___x_572_, 1, v_k_547_);
lean_ctor_set(v___x_572_, 0, v___x_620_);
v___x_622_ = v___x_572_;
goto v_reusejp_621_;
}
else
{
lean_object* v_reuseFailAlloc_635_; 
v_reuseFailAlloc_635_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_635_, 0, v___x_620_);
lean_ctor_set(v_reuseFailAlloc_635_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_635_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_635_, 3, v_r_562_);
lean_ctor_set(v_reuseFailAlloc_635_, 4, v_r_550_);
v___x_622_ = v_reuseFailAlloc_635_;
goto v_reusejp_621_;
}
v_reusejp_621_:
{
lean_object* v___x_624_; uint8_t v_isShared_625_; uint8_t v_isSharedCheck_629_; 
v_isSharedCheck_629_ = !lean_is_exclusive(v_r_550_);
if (v_isSharedCheck_629_ == 0)
{
lean_object* v_unused_630_; lean_object* v_unused_631_; lean_object* v_unused_632_; lean_object* v_unused_633_; lean_object* v_unused_634_; 
v_unused_630_ = lean_ctor_get(v_r_550_, 4);
lean_dec(v_unused_630_);
v_unused_631_ = lean_ctor_get(v_r_550_, 3);
lean_dec(v_unused_631_);
v_unused_632_ = lean_ctor_get(v_r_550_, 2);
lean_dec(v_unused_632_);
v_unused_633_ = lean_ctor_get(v_r_550_, 1);
lean_dec(v_unused_633_);
v_unused_634_ = lean_ctor_get(v_r_550_, 0);
lean_dec(v_unused_634_);
v___x_624_ = v_r_550_;
v_isShared_625_ = v_isSharedCheck_629_;
goto v_resetjp_623_;
}
else
{
lean_dec(v_r_550_);
v___x_624_ = lean_box(0);
v_isShared_625_ = v_isSharedCheck_629_;
goto v_resetjp_623_;
}
v_resetjp_623_:
{
lean_object* v___x_627_; 
if (v_isShared_625_ == 0)
{
lean_ctor_set(v___x_624_, 4, v___x_622_);
lean_ctor_set(v___x_624_, 3, v_l_561_);
lean_ctor_set(v___x_624_, 2, v_v_560_);
lean_ctor_set(v___x_624_, 1, v_k_559_);
lean_ctor_set(v___x_624_, 0, v___x_618_);
v___x_627_ = v___x_624_;
goto v_reusejp_626_;
}
else
{
lean_object* v_reuseFailAlloc_628_; 
v_reuseFailAlloc_628_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_628_, 0, v___x_618_);
lean_ctor_set(v_reuseFailAlloc_628_, 1, v_k_559_);
lean_ctor_set(v_reuseFailAlloc_628_, 2, v_v_560_);
lean_ctor_set(v_reuseFailAlloc_628_, 3, v_l_561_);
lean_ctor_set(v_reuseFailAlloc_628_, 4, v___x_622_);
v___x_627_ = v_reuseFailAlloc_628_;
goto v_reusejp_626_;
}
v_reusejp_626_:
{
return v___x_627_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_642_; 
v_l_642_ = lean_ctor_get(v_impl_555_, 3);
if (lean_obj_tag(v_l_642_) == 0)
{
lean_object* v_r_643_; lean_object* v_k_644_; lean_object* v_v_645_; lean_object* v___x_647_; uint8_t v_isShared_648_; uint8_t v_isSharedCheck_656_; 
lean_inc_ref(v_l_642_);
v_r_643_ = lean_ctor_get(v_impl_555_, 4);
v_k_644_ = lean_ctor_get(v_impl_555_, 1);
v_v_645_ = lean_ctor_get(v_impl_555_, 2);
v_isSharedCheck_656_ = !lean_is_exclusive(v_impl_555_);
if (v_isSharedCheck_656_ == 0)
{
lean_object* v_unused_657_; lean_object* v_unused_658_; 
v_unused_657_ = lean_ctor_get(v_impl_555_, 3);
lean_dec(v_unused_657_);
v_unused_658_ = lean_ctor_get(v_impl_555_, 0);
lean_dec(v_unused_658_);
v___x_647_ = v_impl_555_;
v_isShared_648_ = v_isSharedCheck_656_;
goto v_resetjp_646_;
}
else
{
lean_inc(v_r_643_);
lean_inc(v_v_645_);
lean_inc(v_k_644_);
lean_dec(v_impl_555_);
v___x_647_ = lean_box(0);
v_isShared_648_ = v_isSharedCheck_656_;
goto v_resetjp_646_;
}
v_resetjp_646_:
{
lean_object* v___x_649_; lean_object* v___x_651_; 
v___x_649_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_643_);
if (v_isShared_648_ == 0)
{
lean_ctor_set(v___x_647_, 3, v_r_643_);
lean_ctor_set(v___x_647_, 2, v_v_548_);
lean_ctor_set(v___x_647_, 1, v_k_547_);
lean_ctor_set(v___x_647_, 0, v___x_556_);
v___x_651_ = v___x_647_;
goto v_reusejp_650_;
}
else
{
lean_object* v_reuseFailAlloc_655_; 
v_reuseFailAlloc_655_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_655_, 0, v___x_556_);
lean_ctor_set(v_reuseFailAlloc_655_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_655_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_655_, 3, v_r_643_);
lean_ctor_set(v_reuseFailAlloc_655_, 4, v_r_643_);
v___x_651_ = v_reuseFailAlloc_655_;
goto v_reusejp_650_;
}
v_reusejp_650_:
{
lean_object* v___x_653_; 
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 4, v___x_651_);
lean_ctor_set(v___x_552_, 3, v_l_642_);
lean_ctor_set(v___x_552_, 2, v_v_645_);
lean_ctor_set(v___x_552_, 1, v_k_644_);
lean_ctor_set(v___x_552_, 0, v___x_649_);
v___x_653_ = v___x_552_;
goto v_reusejp_652_;
}
else
{
lean_object* v_reuseFailAlloc_654_; 
v_reuseFailAlloc_654_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_654_, 0, v___x_649_);
lean_ctor_set(v_reuseFailAlloc_654_, 1, v_k_644_);
lean_ctor_set(v_reuseFailAlloc_654_, 2, v_v_645_);
lean_ctor_set(v_reuseFailAlloc_654_, 3, v_l_642_);
lean_ctor_set(v_reuseFailAlloc_654_, 4, v___x_651_);
v___x_653_ = v_reuseFailAlloc_654_;
goto v_reusejp_652_;
}
v_reusejp_652_:
{
return v___x_653_;
}
}
}
}
else
{
lean_object* v_r_659_; 
v_r_659_ = lean_ctor_get(v_impl_555_, 4);
lean_inc(v_r_659_);
if (lean_obj_tag(v_r_659_) == 0)
{
lean_object* v_k_660_; lean_object* v_v_661_; lean_object* v___x_663_; uint8_t v_isShared_664_; uint8_t v_isSharedCheck_684_; 
lean_inc(v_l_642_);
v_k_660_ = lean_ctor_get(v_impl_555_, 1);
v_v_661_ = lean_ctor_get(v_impl_555_, 2);
v_isSharedCheck_684_ = !lean_is_exclusive(v_impl_555_);
if (v_isSharedCheck_684_ == 0)
{
lean_object* v_unused_685_; lean_object* v_unused_686_; lean_object* v_unused_687_; 
v_unused_685_ = lean_ctor_get(v_impl_555_, 4);
lean_dec(v_unused_685_);
v_unused_686_ = lean_ctor_get(v_impl_555_, 3);
lean_dec(v_unused_686_);
v_unused_687_ = lean_ctor_get(v_impl_555_, 0);
lean_dec(v_unused_687_);
v___x_663_ = v_impl_555_;
v_isShared_664_ = v_isSharedCheck_684_;
goto v_resetjp_662_;
}
else
{
lean_inc(v_v_661_);
lean_inc(v_k_660_);
lean_dec(v_impl_555_);
v___x_663_ = lean_box(0);
v_isShared_664_ = v_isSharedCheck_684_;
goto v_resetjp_662_;
}
v_resetjp_662_:
{
lean_object* v_k_665_; lean_object* v_v_666_; lean_object* v___x_668_; uint8_t v_isShared_669_; uint8_t v_isSharedCheck_680_; 
v_k_665_ = lean_ctor_get(v_r_659_, 1);
v_v_666_ = lean_ctor_get(v_r_659_, 2);
v_isSharedCheck_680_ = !lean_is_exclusive(v_r_659_);
if (v_isSharedCheck_680_ == 0)
{
lean_object* v_unused_681_; lean_object* v_unused_682_; lean_object* v_unused_683_; 
v_unused_681_ = lean_ctor_get(v_r_659_, 4);
lean_dec(v_unused_681_);
v_unused_682_ = lean_ctor_get(v_r_659_, 3);
lean_dec(v_unused_682_);
v_unused_683_ = lean_ctor_get(v_r_659_, 0);
lean_dec(v_unused_683_);
v___x_668_ = v_r_659_;
v_isShared_669_ = v_isSharedCheck_680_;
goto v_resetjp_667_;
}
else
{
lean_inc(v_v_666_);
lean_inc(v_k_665_);
lean_dec(v_r_659_);
v___x_668_ = lean_box(0);
v_isShared_669_ = v_isSharedCheck_680_;
goto v_resetjp_667_;
}
v_resetjp_667_:
{
lean_object* v___x_670_; lean_object* v___x_672_; 
v___x_670_ = lean_unsigned_to_nat(3u);
if (v_isShared_669_ == 0)
{
lean_ctor_set(v___x_668_, 4, v_l_642_);
lean_ctor_set(v___x_668_, 3, v_l_642_);
lean_ctor_set(v___x_668_, 2, v_v_661_);
lean_ctor_set(v___x_668_, 1, v_k_660_);
lean_ctor_set(v___x_668_, 0, v___x_556_);
v___x_672_ = v___x_668_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_679_; 
v_reuseFailAlloc_679_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_679_, 0, v___x_556_);
lean_ctor_set(v_reuseFailAlloc_679_, 1, v_k_660_);
lean_ctor_set(v_reuseFailAlloc_679_, 2, v_v_661_);
lean_ctor_set(v_reuseFailAlloc_679_, 3, v_l_642_);
lean_ctor_set(v_reuseFailAlloc_679_, 4, v_l_642_);
v___x_672_ = v_reuseFailAlloc_679_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
lean_object* v___x_674_; 
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 4, v_l_642_);
lean_ctor_set(v___x_663_, 2, v_v_548_);
lean_ctor_set(v___x_663_, 1, v_k_547_);
lean_ctor_set(v___x_663_, 0, v___x_556_);
v___x_674_ = v___x_663_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_678_; 
v_reuseFailAlloc_678_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_678_, 0, v___x_556_);
lean_ctor_set(v_reuseFailAlloc_678_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_678_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_678_, 3, v_l_642_);
lean_ctor_set(v_reuseFailAlloc_678_, 4, v_l_642_);
v___x_674_ = v_reuseFailAlloc_678_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
lean_object* v___x_676_; 
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 4, v___x_674_);
lean_ctor_set(v___x_552_, 3, v___x_672_);
lean_ctor_set(v___x_552_, 2, v_v_666_);
lean_ctor_set(v___x_552_, 1, v_k_665_);
lean_ctor_set(v___x_552_, 0, v___x_670_);
v___x_676_ = v___x_552_;
goto v_reusejp_675_;
}
else
{
lean_object* v_reuseFailAlloc_677_; 
v_reuseFailAlloc_677_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_677_, 0, v___x_670_);
lean_ctor_set(v_reuseFailAlloc_677_, 1, v_k_665_);
lean_ctor_set(v_reuseFailAlloc_677_, 2, v_v_666_);
lean_ctor_set(v_reuseFailAlloc_677_, 3, v___x_672_);
lean_ctor_set(v_reuseFailAlloc_677_, 4, v___x_674_);
v___x_676_ = v_reuseFailAlloc_677_;
goto v_reusejp_675_;
}
v_reusejp_675_:
{
return v___x_676_;
}
}
}
}
}
}
else
{
lean_object* v___x_688_; lean_object* v___x_690_; 
v___x_688_ = lean_unsigned_to_nat(2u);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 4, v_r_659_);
lean_ctor_set(v___x_552_, 3, v_impl_555_);
lean_ctor_set(v___x_552_, 0, v___x_688_);
v___x_690_ = v___x_552_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v___x_688_);
lean_ctor_set(v_reuseFailAlloc_691_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_691_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_691_, 3, v_impl_555_);
lean_ctor_set(v_reuseFailAlloc_691_, 4, v_r_659_);
v___x_690_ = v_reuseFailAlloc_691_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
return v___x_690_;
}
}
}
}
}
case 1:
{
lean_object* v___x_693_; 
lean_dec(v_v_548_);
lean_dec(v_k_547_);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 2, v_v_544_);
lean_ctor_set(v___x_552_, 1, v_k_543_);
v___x_693_ = v___x_552_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_694_; 
v_reuseFailAlloc_694_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_694_, 0, v_size_546_);
lean_ctor_set(v_reuseFailAlloc_694_, 1, v_k_543_);
lean_ctor_set(v_reuseFailAlloc_694_, 2, v_v_544_);
lean_ctor_set(v_reuseFailAlloc_694_, 3, v_l_549_);
lean_ctor_set(v_reuseFailAlloc_694_, 4, v_r_550_);
v___x_693_ = v_reuseFailAlloc_694_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
return v___x_693_;
}
}
default: 
{
lean_object* v_impl_695_; lean_object* v___x_696_; 
lean_dec(v_size_546_);
v_impl_695_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__5___redArg(v_k_543_, v_v_544_, v_r_550_);
v___x_696_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_549_) == 0)
{
lean_object* v_size_697_; lean_object* v_size_698_; lean_object* v_k_699_; lean_object* v_v_700_; lean_object* v_l_701_; lean_object* v_r_702_; lean_object* v___x_703_; lean_object* v___x_704_; uint8_t v___x_705_; 
v_size_697_ = lean_ctor_get(v_l_549_, 0);
v_size_698_ = lean_ctor_get(v_impl_695_, 0);
v_k_699_ = lean_ctor_get(v_impl_695_, 1);
v_v_700_ = lean_ctor_get(v_impl_695_, 2);
v_l_701_ = lean_ctor_get(v_impl_695_, 3);
lean_inc(v_l_701_);
v_r_702_ = lean_ctor_get(v_impl_695_, 4);
v___x_703_ = lean_unsigned_to_nat(3u);
v___x_704_ = lean_nat_mul(v___x_703_, v_size_697_);
v___x_705_ = lean_nat_dec_lt(v___x_704_, v_size_698_);
lean_dec(v___x_704_);
if (v___x_705_ == 0)
{
lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_709_; 
lean_dec(v_l_701_);
v___x_706_ = lean_nat_add(v___x_696_, v_size_697_);
v___x_707_ = lean_nat_add(v___x_706_, v_size_698_);
lean_dec(v___x_706_);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 4, v_impl_695_);
lean_ctor_set(v___x_552_, 0, v___x_707_);
v___x_709_ = v___x_552_;
goto v_reusejp_708_;
}
else
{
lean_object* v_reuseFailAlloc_710_; 
v_reuseFailAlloc_710_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_710_, 0, v___x_707_);
lean_ctor_set(v_reuseFailAlloc_710_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_710_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_710_, 3, v_l_549_);
lean_ctor_set(v_reuseFailAlloc_710_, 4, v_impl_695_);
v___x_709_ = v_reuseFailAlloc_710_;
goto v_reusejp_708_;
}
v_reusejp_708_:
{
return v___x_709_;
}
}
else
{
lean_object* v___x_712_; uint8_t v_isShared_713_; uint8_t v_isSharedCheck_774_; 
lean_inc(v_r_702_);
lean_inc(v_v_700_);
lean_inc(v_k_699_);
lean_inc(v_size_698_);
v_isSharedCheck_774_ = !lean_is_exclusive(v_impl_695_);
if (v_isSharedCheck_774_ == 0)
{
lean_object* v_unused_775_; lean_object* v_unused_776_; lean_object* v_unused_777_; lean_object* v_unused_778_; lean_object* v_unused_779_; 
v_unused_775_ = lean_ctor_get(v_impl_695_, 4);
lean_dec(v_unused_775_);
v_unused_776_ = lean_ctor_get(v_impl_695_, 3);
lean_dec(v_unused_776_);
v_unused_777_ = lean_ctor_get(v_impl_695_, 2);
lean_dec(v_unused_777_);
v_unused_778_ = lean_ctor_get(v_impl_695_, 1);
lean_dec(v_unused_778_);
v_unused_779_ = lean_ctor_get(v_impl_695_, 0);
lean_dec(v_unused_779_);
v___x_712_ = v_impl_695_;
v_isShared_713_ = v_isSharedCheck_774_;
goto v_resetjp_711_;
}
else
{
lean_dec(v_impl_695_);
v___x_712_ = lean_box(0);
v_isShared_713_ = v_isSharedCheck_774_;
goto v_resetjp_711_;
}
v_resetjp_711_:
{
lean_object* v_size_714_; lean_object* v_k_715_; lean_object* v_v_716_; lean_object* v_l_717_; lean_object* v_r_718_; lean_object* v_size_719_; lean_object* v___x_720_; lean_object* v___x_721_; uint8_t v___x_722_; 
v_size_714_ = lean_ctor_get(v_l_701_, 0);
v_k_715_ = lean_ctor_get(v_l_701_, 1);
v_v_716_ = lean_ctor_get(v_l_701_, 2);
v_l_717_ = lean_ctor_get(v_l_701_, 3);
v_r_718_ = lean_ctor_get(v_l_701_, 4);
v_size_719_ = lean_ctor_get(v_r_702_, 0);
v___x_720_ = lean_unsigned_to_nat(2u);
v___x_721_ = lean_nat_mul(v___x_720_, v_size_719_);
v___x_722_ = lean_nat_dec_lt(v_size_714_, v___x_721_);
lean_dec(v___x_721_);
if (v___x_722_ == 0)
{
lean_object* v___x_724_; uint8_t v_isShared_725_; uint8_t v_isSharedCheck_750_; 
lean_inc(v_r_718_);
lean_inc(v_l_717_);
lean_inc(v_v_716_);
lean_inc(v_k_715_);
v_isSharedCheck_750_ = !lean_is_exclusive(v_l_701_);
if (v_isSharedCheck_750_ == 0)
{
lean_object* v_unused_751_; lean_object* v_unused_752_; lean_object* v_unused_753_; lean_object* v_unused_754_; lean_object* v_unused_755_; 
v_unused_751_ = lean_ctor_get(v_l_701_, 4);
lean_dec(v_unused_751_);
v_unused_752_ = lean_ctor_get(v_l_701_, 3);
lean_dec(v_unused_752_);
v_unused_753_ = lean_ctor_get(v_l_701_, 2);
lean_dec(v_unused_753_);
v_unused_754_ = lean_ctor_get(v_l_701_, 1);
lean_dec(v_unused_754_);
v_unused_755_ = lean_ctor_get(v_l_701_, 0);
lean_dec(v_unused_755_);
v___x_724_ = v_l_701_;
v_isShared_725_ = v_isSharedCheck_750_;
goto v_resetjp_723_;
}
else
{
lean_dec(v_l_701_);
v___x_724_ = lean_box(0);
v_isShared_725_ = v_isSharedCheck_750_;
goto v_resetjp_723_;
}
v_resetjp_723_:
{
lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___y_729_; lean_object* v___y_730_; lean_object* v___y_731_; lean_object* v___y_740_; 
v___x_726_ = lean_nat_add(v___x_696_, v_size_697_);
v___x_727_ = lean_nat_add(v___x_726_, v_size_698_);
lean_dec(v_size_698_);
if (lean_obj_tag(v_l_717_) == 0)
{
lean_object* v_size_748_; 
v_size_748_ = lean_ctor_get(v_l_717_, 0);
lean_inc(v_size_748_);
v___y_740_ = v_size_748_;
goto v___jp_739_;
}
else
{
lean_object* v___x_749_; 
v___x_749_ = lean_unsigned_to_nat(0u);
v___y_740_ = v___x_749_;
goto v___jp_739_;
}
v___jp_728_:
{
lean_object* v___x_732_; lean_object* v___x_734_; 
v___x_732_ = lean_nat_add(v___y_729_, v___y_731_);
lean_dec(v___y_731_);
lean_dec(v___y_729_);
if (v_isShared_725_ == 0)
{
lean_ctor_set(v___x_724_, 4, v_r_702_);
lean_ctor_set(v___x_724_, 3, v_r_718_);
lean_ctor_set(v___x_724_, 2, v_v_700_);
lean_ctor_set(v___x_724_, 1, v_k_699_);
lean_ctor_set(v___x_724_, 0, v___x_732_);
v___x_734_ = v___x_724_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_738_; 
v_reuseFailAlloc_738_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_738_, 0, v___x_732_);
lean_ctor_set(v_reuseFailAlloc_738_, 1, v_k_699_);
lean_ctor_set(v_reuseFailAlloc_738_, 2, v_v_700_);
lean_ctor_set(v_reuseFailAlloc_738_, 3, v_r_718_);
lean_ctor_set(v_reuseFailAlloc_738_, 4, v_r_702_);
v___x_734_ = v_reuseFailAlloc_738_;
goto v_reusejp_733_;
}
v_reusejp_733_:
{
lean_object* v___x_736_; 
if (v_isShared_713_ == 0)
{
lean_ctor_set(v___x_712_, 4, v___x_734_);
lean_ctor_set(v___x_712_, 3, v___y_730_);
lean_ctor_set(v___x_712_, 2, v_v_716_);
lean_ctor_set(v___x_712_, 1, v_k_715_);
lean_ctor_set(v___x_712_, 0, v___x_727_);
v___x_736_ = v___x_712_;
goto v_reusejp_735_;
}
else
{
lean_object* v_reuseFailAlloc_737_; 
v_reuseFailAlloc_737_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_737_, 0, v___x_727_);
lean_ctor_set(v_reuseFailAlloc_737_, 1, v_k_715_);
lean_ctor_set(v_reuseFailAlloc_737_, 2, v_v_716_);
lean_ctor_set(v_reuseFailAlloc_737_, 3, v___y_730_);
lean_ctor_set(v_reuseFailAlloc_737_, 4, v___x_734_);
v___x_736_ = v_reuseFailAlloc_737_;
goto v_reusejp_735_;
}
v_reusejp_735_:
{
return v___x_736_;
}
}
}
v___jp_739_:
{
lean_object* v___x_741_; lean_object* v___x_743_; 
v___x_741_ = lean_nat_add(v___x_726_, v___y_740_);
lean_dec(v___y_740_);
lean_dec(v___x_726_);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 4, v_l_717_);
lean_ctor_set(v___x_552_, 0, v___x_741_);
v___x_743_ = v___x_552_;
goto v_reusejp_742_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v___x_741_);
lean_ctor_set(v_reuseFailAlloc_747_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_747_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_747_, 3, v_l_549_);
lean_ctor_set(v_reuseFailAlloc_747_, 4, v_l_717_);
v___x_743_ = v_reuseFailAlloc_747_;
goto v_reusejp_742_;
}
v_reusejp_742_:
{
lean_object* v___x_744_; 
v___x_744_ = lean_nat_add(v___x_696_, v_size_719_);
if (lean_obj_tag(v_r_718_) == 0)
{
lean_object* v_size_745_; 
v_size_745_ = lean_ctor_get(v_r_718_, 0);
lean_inc(v_size_745_);
v___y_729_ = v___x_744_;
v___y_730_ = v___x_743_;
v___y_731_ = v_size_745_;
goto v___jp_728_;
}
else
{
lean_object* v___x_746_; 
v___x_746_ = lean_unsigned_to_nat(0u);
v___y_729_ = v___x_744_;
v___y_730_ = v___x_743_;
v___y_731_ = v___x_746_;
goto v___jp_728_;
}
}
}
}
}
else
{
lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_760_; 
lean_del_object(v___x_552_);
v___x_756_ = lean_nat_add(v___x_696_, v_size_697_);
v___x_757_ = lean_nat_add(v___x_756_, v_size_698_);
lean_dec(v_size_698_);
v___x_758_ = lean_nat_add(v___x_756_, v_size_714_);
lean_dec(v___x_756_);
lean_inc_ref(v_l_549_);
if (v_isShared_713_ == 0)
{
lean_ctor_set(v___x_712_, 4, v_l_701_);
lean_ctor_set(v___x_712_, 3, v_l_549_);
lean_ctor_set(v___x_712_, 2, v_v_548_);
lean_ctor_set(v___x_712_, 1, v_k_547_);
lean_ctor_set(v___x_712_, 0, v___x_758_);
v___x_760_ = v___x_712_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v___x_758_);
lean_ctor_set(v_reuseFailAlloc_773_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_773_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_773_, 3, v_l_549_);
lean_ctor_set(v_reuseFailAlloc_773_, 4, v_l_701_);
v___x_760_ = v_reuseFailAlloc_773_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
lean_object* v___x_762_; uint8_t v_isShared_763_; uint8_t v_isSharedCheck_767_; 
v_isSharedCheck_767_ = !lean_is_exclusive(v_l_549_);
if (v_isSharedCheck_767_ == 0)
{
lean_object* v_unused_768_; lean_object* v_unused_769_; lean_object* v_unused_770_; lean_object* v_unused_771_; lean_object* v_unused_772_; 
v_unused_768_ = lean_ctor_get(v_l_549_, 4);
lean_dec(v_unused_768_);
v_unused_769_ = lean_ctor_get(v_l_549_, 3);
lean_dec(v_unused_769_);
v_unused_770_ = lean_ctor_get(v_l_549_, 2);
lean_dec(v_unused_770_);
v_unused_771_ = lean_ctor_get(v_l_549_, 1);
lean_dec(v_unused_771_);
v_unused_772_ = lean_ctor_get(v_l_549_, 0);
lean_dec(v_unused_772_);
v___x_762_ = v_l_549_;
v_isShared_763_ = v_isSharedCheck_767_;
goto v_resetjp_761_;
}
else
{
lean_dec(v_l_549_);
v___x_762_ = lean_box(0);
v_isShared_763_ = v_isSharedCheck_767_;
goto v_resetjp_761_;
}
v_resetjp_761_:
{
lean_object* v___x_765_; 
if (v_isShared_763_ == 0)
{
lean_ctor_set(v___x_762_, 4, v_r_702_);
lean_ctor_set(v___x_762_, 3, v___x_760_);
lean_ctor_set(v___x_762_, 2, v_v_700_);
lean_ctor_set(v___x_762_, 1, v_k_699_);
lean_ctor_set(v___x_762_, 0, v___x_757_);
v___x_765_ = v___x_762_;
goto v_reusejp_764_;
}
else
{
lean_object* v_reuseFailAlloc_766_; 
v_reuseFailAlloc_766_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_766_, 0, v___x_757_);
lean_ctor_set(v_reuseFailAlloc_766_, 1, v_k_699_);
lean_ctor_set(v_reuseFailAlloc_766_, 2, v_v_700_);
lean_ctor_set(v_reuseFailAlloc_766_, 3, v___x_760_);
lean_ctor_set(v_reuseFailAlloc_766_, 4, v_r_702_);
v___x_765_ = v_reuseFailAlloc_766_;
goto v_reusejp_764_;
}
v_reusejp_764_:
{
return v___x_765_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_780_; 
v_l_780_ = lean_ctor_get(v_impl_695_, 3);
lean_inc(v_l_780_);
if (lean_obj_tag(v_l_780_) == 0)
{
lean_object* v_r_781_; lean_object* v_k_782_; lean_object* v_v_783_; lean_object* v___x_785_; uint8_t v_isShared_786_; uint8_t v_isSharedCheck_806_; 
v_r_781_ = lean_ctor_get(v_impl_695_, 4);
v_k_782_ = lean_ctor_get(v_impl_695_, 1);
v_v_783_ = lean_ctor_get(v_impl_695_, 2);
v_isSharedCheck_806_ = !lean_is_exclusive(v_impl_695_);
if (v_isSharedCheck_806_ == 0)
{
lean_object* v_unused_807_; lean_object* v_unused_808_; 
v_unused_807_ = lean_ctor_get(v_impl_695_, 3);
lean_dec(v_unused_807_);
v_unused_808_ = lean_ctor_get(v_impl_695_, 0);
lean_dec(v_unused_808_);
v___x_785_ = v_impl_695_;
v_isShared_786_ = v_isSharedCheck_806_;
goto v_resetjp_784_;
}
else
{
lean_inc(v_r_781_);
lean_inc(v_v_783_);
lean_inc(v_k_782_);
lean_dec(v_impl_695_);
v___x_785_ = lean_box(0);
v_isShared_786_ = v_isSharedCheck_806_;
goto v_resetjp_784_;
}
v_resetjp_784_:
{
lean_object* v_k_787_; lean_object* v_v_788_; lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_802_; 
v_k_787_ = lean_ctor_get(v_l_780_, 1);
v_v_788_ = lean_ctor_get(v_l_780_, 2);
v_isSharedCheck_802_ = !lean_is_exclusive(v_l_780_);
if (v_isSharedCheck_802_ == 0)
{
lean_object* v_unused_803_; lean_object* v_unused_804_; lean_object* v_unused_805_; 
v_unused_803_ = lean_ctor_get(v_l_780_, 4);
lean_dec(v_unused_803_);
v_unused_804_ = lean_ctor_get(v_l_780_, 3);
lean_dec(v_unused_804_);
v_unused_805_ = lean_ctor_get(v_l_780_, 0);
lean_dec(v_unused_805_);
v___x_790_ = v_l_780_;
v_isShared_791_ = v_isSharedCheck_802_;
goto v_resetjp_789_;
}
else
{
lean_inc(v_v_788_);
lean_inc(v_k_787_);
lean_dec(v_l_780_);
v___x_790_ = lean_box(0);
v_isShared_791_ = v_isSharedCheck_802_;
goto v_resetjp_789_;
}
v_resetjp_789_:
{
lean_object* v___x_792_; lean_object* v___x_794_; 
v___x_792_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_781_, 2);
if (v_isShared_791_ == 0)
{
lean_ctor_set(v___x_790_, 4, v_r_781_);
lean_ctor_set(v___x_790_, 3, v_r_781_);
lean_ctor_set(v___x_790_, 2, v_v_548_);
lean_ctor_set(v___x_790_, 1, v_k_547_);
lean_ctor_set(v___x_790_, 0, v___x_696_);
v___x_794_ = v___x_790_;
goto v_reusejp_793_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v___x_696_);
lean_ctor_set(v_reuseFailAlloc_801_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_801_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_801_, 3, v_r_781_);
lean_ctor_set(v_reuseFailAlloc_801_, 4, v_r_781_);
v___x_794_ = v_reuseFailAlloc_801_;
goto v_reusejp_793_;
}
v_reusejp_793_:
{
lean_object* v___x_796_; 
lean_inc(v_r_781_);
if (v_isShared_786_ == 0)
{
lean_ctor_set(v___x_785_, 3, v_r_781_);
lean_ctor_set(v___x_785_, 0, v___x_696_);
v___x_796_ = v___x_785_;
goto v_reusejp_795_;
}
else
{
lean_object* v_reuseFailAlloc_800_; 
v_reuseFailAlloc_800_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_800_, 0, v___x_696_);
lean_ctor_set(v_reuseFailAlloc_800_, 1, v_k_782_);
lean_ctor_set(v_reuseFailAlloc_800_, 2, v_v_783_);
lean_ctor_set(v_reuseFailAlloc_800_, 3, v_r_781_);
lean_ctor_set(v_reuseFailAlloc_800_, 4, v_r_781_);
v___x_796_ = v_reuseFailAlloc_800_;
goto v_reusejp_795_;
}
v_reusejp_795_:
{
lean_object* v___x_798_; 
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 4, v___x_796_);
lean_ctor_set(v___x_552_, 3, v___x_794_);
lean_ctor_set(v___x_552_, 2, v_v_788_);
lean_ctor_set(v___x_552_, 1, v_k_787_);
lean_ctor_set(v___x_552_, 0, v___x_792_);
v___x_798_ = v___x_552_;
goto v_reusejp_797_;
}
else
{
lean_object* v_reuseFailAlloc_799_; 
v_reuseFailAlloc_799_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_799_, 0, v___x_792_);
lean_ctor_set(v_reuseFailAlloc_799_, 1, v_k_787_);
lean_ctor_set(v_reuseFailAlloc_799_, 2, v_v_788_);
lean_ctor_set(v_reuseFailAlloc_799_, 3, v___x_794_);
lean_ctor_set(v_reuseFailAlloc_799_, 4, v___x_796_);
v___x_798_ = v_reuseFailAlloc_799_;
goto v_reusejp_797_;
}
v_reusejp_797_:
{
return v___x_798_;
}
}
}
}
}
}
else
{
lean_object* v_r_809_; 
v_r_809_ = lean_ctor_get(v_impl_695_, 4);
lean_inc(v_r_809_);
if (lean_obj_tag(v_r_809_) == 0)
{
lean_object* v_k_810_; lean_object* v_v_811_; lean_object* v___x_813_; uint8_t v_isShared_814_; uint8_t v_isSharedCheck_822_; 
v_k_810_ = lean_ctor_get(v_impl_695_, 1);
v_v_811_ = lean_ctor_get(v_impl_695_, 2);
v_isSharedCheck_822_ = !lean_is_exclusive(v_impl_695_);
if (v_isSharedCheck_822_ == 0)
{
lean_object* v_unused_823_; lean_object* v_unused_824_; lean_object* v_unused_825_; 
v_unused_823_ = lean_ctor_get(v_impl_695_, 4);
lean_dec(v_unused_823_);
v_unused_824_ = lean_ctor_get(v_impl_695_, 3);
lean_dec(v_unused_824_);
v_unused_825_ = lean_ctor_get(v_impl_695_, 0);
lean_dec(v_unused_825_);
v___x_813_ = v_impl_695_;
v_isShared_814_ = v_isSharedCheck_822_;
goto v_resetjp_812_;
}
else
{
lean_inc(v_v_811_);
lean_inc(v_k_810_);
lean_dec(v_impl_695_);
v___x_813_ = lean_box(0);
v_isShared_814_ = v_isSharedCheck_822_;
goto v_resetjp_812_;
}
v_resetjp_812_:
{
lean_object* v___x_815_; lean_object* v___x_817_; 
v___x_815_ = lean_unsigned_to_nat(3u);
if (v_isShared_814_ == 0)
{
lean_ctor_set(v___x_813_, 4, v_l_780_);
lean_ctor_set(v___x_813_, 2, v_v_548_);
lean_ctor_set(v___x_813_, 1, v_k_547_);
lean_ctor_set(v___x_813_, 0, v___x_696_);
v___x_817_ = v___x_813_;
goto v_reusejp_816_;
}
else
{
lean_object* v_reuseFailAlloc_821_; 
v_reuseFailAlloc_821_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_821_, 0, v___x_696_);
lean_ctor_set(v_reuseFailAlloc_821_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_821_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_821_, 3, v_l_780_);
lean_ctor_set(v_reuseFailAlloc_821_, 4, v_l_780_);
v___x_817_ = v_reuseFailAlloc_821_;
goto v_reusejp_816_;
}
v_reusejp_816_:
{
lean_object* v___x_819_; 
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 4, v_r_809_);
lean_ctor_set(v___x_552_, 3, v___x_817_);
lean_ctor_set(v___x_552_, 2, v_v_811_);
lean_ctor_set(v___x_552_, 1, v_k_810_);
lean_ctor_set(v___x_552_, 0, v___x_815_);
v___x_819_ = v___x_552_;
goto v_reusejp_818_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v___x_815_);
lean_ctor_set(v_reuseFailAlloc_820_, 1, v_k_810_);
lean_ctor_set(v_reuseFailAlloc_820_, 2, v_v_811_);
lean_ctor_set(v_reuseFailAlloc_820_, 3, v___x_817_);
lean_ctor_set(v_reuseFailAlloc_820_, 4, v_r_809_);
v___x_819_ = v_reuseFailAlloc_820_;
goto v_reusejp_818_;
}
v_reusejp_818_:
{
return v___x_819_;
}
}
}
}
else
{
lean_object* v___x_826_; lean_object* v___x_828_; 
v___x_826_ = lean_unsigned_to_nat(2u);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 4, v_impl_695_);
lean_ctor_set(v___x_552_, 3, v_r_809_);
lean_ctor_set(v___x_552_, 0, v___x_826_);
v___x_828_ = v___x_552_;
goto v_reusejp_827_;
}
else
{
lean_object* v_reuseFailAlloc_829_; 
v_reuseFailAlloc_829_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_829_, 0, v___x_826_);
lean_ctor_set(v_reuseFailAlloc_829_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_829_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_829_, 3, v_r_809_);
lean_ctor_set(v_reuseFailAlloc_829_, 4, v_impl_695_);
v___x_828_ = v_reuseFailAlloc_829_;
goto v_reusejp_827_;
}
v_reusejp_827_:
{
return v___x_828_;
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_831_; lean_object* v___x_832_; 
v___x_831_ = lean_unsigned_to_nat(1u);
v___x_832_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_832_, 0, v___x_831_);
lean_ctor_set(v___x_832_, 1, v_k_543_);
lean_ctor_set(v___x_832_, 2, v_v_544_);
lean_ctor_set(v___x_832_, 3, v_t_545_);
lean_ctor_set(v___x_832_, 4, v_t_545_);
return v___x_832_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__7_spec__14(size_t v_sz_833_, size_t v_i_834_, lean_object* v_bs_835_){
_start:
{
uint8_t v___x_836_; 
v___x_836_ = lean_usize_dec_lt(v_i_834_, v_sz_833_);
if (v___x_836_ == 0)
{
lean_object* v___x_837_; 
v___x_837_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_837_, 0, v_bs_835_);
return v___x_837_;
}
else
{
lean_object* v_v_838_; lean_object* v___x_839_; lean_object* v_bs_x27_840_; size_t v___x_841_; size_t v___x_842_; lean_object* v___x_843_; 
v_v_838_ = lean_array_uget(v_bs_835_, v_i_834_);
v___x_839_ = lean_unsigned_to_nat(0u);
v_bs_x27_840_ = lean_array_uset(v_bs_835_, v_i_834_, v___x_839_);
v___x_841_ = ((size_t)1ULL);
v___x_842_ = lean_usize_add(v_i_834_, v___x_841_);
v___x_843_ = lean_array_uset(v_bs_x27_840_, v_i_834_, v_v_838_);
v_i_834_ = v___x_842_;
v_bs_835_ = v___x_843_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__7_spec__14___boxed(lean_object* v_sz_845_, lean_object* v_i_846_, lean_object* v_bs_847_){
_start:
{
size_t v_sz_boxed_848_; size_t v_i_boxed_849_; lean_object* v_res_850_; 
v_sz_boxed_848_ = lean_unbox_usize(v_sz_845_);
lean_dec(v_sz_845_);
v_i_boxed_849_ = lean_unbox_usize(v_i_846_);
lean_dec(v_i_846_);
v_res_850_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__7_spec__14(v_sz_boxed_848_, v_i_boxed_849_, v_bs_847_);
return v_res_850_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__7(lean_object* v_x_851_){
_start:
{
if (lean_obj_tag(v_x_851_) == 4)
{
lean_object* v_elems_852_; size_t v_sz_853_; size_t v___x_854_; lean_object* v___x_855_; 
v_elems_852_ = lean_ctor_get(v_x_851_, 0);
lean_inc_ref(v_elems_852_);
lean_dec_ref_known(v_x_851_, 1);
v_sz_853_ = lean_array_size(v_elems_852_);
v___x_854_ = ((size_t)0ULL);
v___x_855_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__7_spec__14(v_sz_853_, v___x_854_, v_elems_852_);
return v___x_855_;
}
else
{
lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; 
v___x_856_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__0));
v___x_857_ = lean_unsigned_to_nat(80u);
v___x_858_ = l_Lean_Json_pretty(v_x_851_, v___x_857_);
v___x_859_ = lean_string_append(v___x_856_, v___x_858_);
lean_dec_ref(v___x_858_);
v___x_860_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__1));
v___x_861_ = lean_string_append(v___x_859_, v___x_860_);
v___x_862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_862_, 0, v___x_861_);
return v___x_862_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__8(size_t v_sz_863_, size_t v_i_864_, lean_object* v_bs_865_){
_start:
{
uint8_t v___x_866_; 
v___x_866_ = lean_usize_dec_lt(v_i_864_, v_sz_863_);
if (v___x_866_ == 0)
{
lean_object* v___x_867_; 
v___x_867_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_867_, 0, v_bs_865_);
return v___x_867_;
}
else
{
lean_object* v_v_868_; lean_object* v___x_869_; 
v_v_868_ = lean_array_uget_borrowed(v_bs_865_, v_i_864_);
lean_inc(v_v_868_);
v___x_869_ = l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__7(v_v_868_);
if (lean_obj_tag(v___x_869_) == 0)
{
lean_object* v_a_870_; lean_object* v___x_872_; uint8_t v_isShared_873_; uint8_t v_isSharedCheck_877_; 
lean_dec_ref(v_bs_865_);
v_a_870_ = lean_ctor_get(v___x_869_, 0);
v_isSharedCheck_877_ = !lean_is_exclusive(v___x_869_);
if (v_isSharedCheck_877_ == 0)
{
v___x_872_ = v___x_869_;
v_isShared_873_ = v_isSharedCheck_877_;
goto v_resetjp_871_;
}
else
{
lean_inc(v_a_870_);
lean_dec(v___x_869_);
v___x_872_ = lean_box(0);
v_isShared_873_ = v_isSharedCheck_877_;
goto v_resetjp_871_;
}
v_resetjp_871_:
{
lean_object* v___x_875_; 
if (v_isShared_873_ == 0)
{
v___x_875_ = v___x_872_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_876_; 
v_reuseFailAlloc_876_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_876_, 0, v_a_870_);
v___x_875_ = v_reuseFailAlloc_876_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
return v___x_875_;
}
}
}
else
{
lean_object* v_a_878_; lean_object* v___x_879_; lean_object* v_bs_x27_880_; size_t v___x_881_; size_t v___x_882_; lean_object* v___x_883_; 
v_a_878_ = lean_ctor_get(v___x_869_, 0);
lean_inc(v_a_878_);
lean_dec_ref_known(v___x_869_, 1);
v___x_879_ = lean_unsigned_to_nat(0u);
v_bs_x27_880_ = lean_array_uset(v_bs_865_, v_i_864_, v___x_879_);
v___x_881_ = ((size_t)1ULL);
v___x_882_ = lean_usize_add(v_i_864_, v___x_881_);
v___x_883_ = lean_array_uset(v_bs_x27_880_, v_i_864_, v_a_878_);
v_i_864_ = v___x_882_;
v_bs_865_ = v___x_883_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__8___boxed(lean_object* v_sz_885_, lean_object* v_i_886_, lean_object* v_bs_887_){
_start:
{
size_t v_sz_boxed_888_; size_t v_i_boxed_889_; lean_object* v_res_890_; 
v_sz_boxed_888_ = lean_unbox_usize(v_sz_885_);
lean_dec(v_sz_885_);
v_i_boxed_889_ = lean_unbox_usize(v_i_886_);
lean_dec(v_i_886_);
v_res_890_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__8(v_sz_boxed_888_, v_i_boxed_889_, v_bs_887_);
return v_res_890_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5(lean_object* v_x_891_){
_start:
{
if (lean_obj_tag(v_x_891_) == 4)
{
lean_object* v_elems_892_; size_t v_sz_893_; size_t v___x_894_; lean_object* v___x_895_; 
v_elems_892_ = lean_ctor_get(v_x_891_, 0);
lean_inc_ref(v_elems_892_);
lean_dec_ref_known(v_x_891_, 1);
v_sz_893_ = lean_array_size(v_elems_892_);
v___x_894_ = ((size_t)0ULL);
v___x_895_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__8(v_sz_893_, v___x_894_, v_elems_892_);
return v___x_895_;
}
else
{
lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; 
v___x_896_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__0));
v___x_897_ = lean_unsigned_to_nat(80u);
v___x_898_ = l_Lean_Json_pretty(v_x_891_, v___x_897_);
v___x_899_ = lean_string_append(v___x_896_, v___x_898_);
lean_dec_ref(v___x_898_);
v___x_900_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__1));
v___x_901_ = lean_string_append(v___x_899_, v___x_900_);
v___x_902_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_902_, 0, v___x_901_);
return v___x_902_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3(lean_object* v_j_903_, lean_object* v_k_904_){
_start:
{
lean_object* v___x_905_; lean_object* v___x_906_; 
v___x_905_ = l_Lean_Json_getObjValD(v_j_903_, v_k_904_);
v___x_906_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5(v___x_905_);
return v___x_906_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3___boxed(lean_object* v_j_907_, lean_object* v_k_908_){
_start:
{
lean_object* v_res_909_; 
v_res_909_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3(v_j_907_, v_k_908_);
lean_dec_ref(v_k_908_);
return v_res_909_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6_spec__9(lean_object* v_x_912_){
_start:
{
if (lean_obj_tag(v_x_912_) == 0)
{
lean_object* v___x_913_; 
v___x_913_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6_spec__9___closed__0));
return v___x_913_;
}
else
{
lean_object* v___x_914_; 
v___x_914_ = l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__7(v_x_912_);
if (lean_obj_tag(v___x_914_) == 0)
{
lean_object* v_a_915_; lean_object* v___x_917_; uint8_t v_isShared_918_; uint8_t v_isSharedCheck_922_; 
v_a_915_ = lean_ctor_get(v___x_914_, 0);
v_isSharedCheck_922_ = !lean_is_exclusive(v___x_914_);
if (v_isSharedCheck_922_ == 0)
{
v___x_917_ = v___x_914_;
v_isShared_918_ = v_isSharedCheck_922_;
goto v_resetjp_916_;
}
else
{
lean_inc(v_a_915_);
lean_dec(v___x_914_);
v___x_917_ = lean_box(0);
v_isShared_918_ = v_isSharedCheck_922_;
goto v_resetjp_916_;
}
v_resetjp_916_:
{
lean_object* v___x_920_; 
if (v_isShared_918_ == 0)
{
v___x_920_ = v___x_917_;
goto v_reusejp_919_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v_a_915_);
v___x_920_ = v_reuseFailAlloc_921_;
goto v_reusejp_919_;
}
v_reusejp_919_:
{
return v___x_920_;
}
}
}
else
{
lean_object* v_a_923_; lean_object* v___x_925_; uint8_t v_isShared_926_; uint8_t v_isSharedCheck_931_; 
v_a_923_ = lean_ctor_get(v___x_914_, 0);
v_isSharedCheck_931_ = !lean_is_exclusive(v___x_914_);
if (v_isSharedCheck_931_ == 0)
{
v___x_925_ = v___x_914_;
v_isShared_926_ = v_isSharedCheck_931_;
goto v_resetjp_924_;
}
else
{
lean_inc(v_a_923_);
lean_dec(v___x_914_);
v___x_925_ = lean_box(0);
v_isShared_926_ = v_isSharedCheck_931_;
goto v_resetjp_924_;
}
v_resetjp_924_:
{
lean_object* v___x_927_; lean_object* v___x_929_; 
v___x_927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_927_, 0, v_a_923_);
if (v_isShared_926_ == 0)
{
lean_ctor_set(v___x_925_, 0, v___x_927_);
v___x_929_ = v___x_925_;
goto v_reusejp_928_;
}
else
{
lean_object* v_reuseFailAlloc_930_; 
v_reuseFailAlloc_930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_930_, 0, v___x_927_);
v___x_929_ = v_reuseFailAlloc_930_;
goto v_reusejp_928_;
}
v_reusejp_928_:
{
return v___x_929_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6(lean_object* v_j_932_, lean_object* v_k_933_){
_start:
{
lean_object* v___x_934_; lean_object* v___x_935_; 
v___x_934_ = l_Lean_Json_getObjValD(v_j_932_, v_k_933_);
v___x_935_ = l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6_spec__9(v___x_934_);
return v___x_935_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6___boxed(lean_object* v_j_936_, lean_object* v_k_937_){
_start:
{
lean_object* v_res_938_; 
v_res_938_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6(v_j_936_, v_k_937_);
lean_dec_ref(v_k_937_);
return v_res_938_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4(size_t v_sz_941_, size_t v_i_942_, lean_object* v_bs_943_){
_start:
{
uint8_t v___x_944_; 
v___x_944_ = lean_usize_dec_lt(v_i_942_, v_sz_941_);
if (v___x_944_ == 0)
{
lean_object* v___x_945_; 
v___x_945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_945_, 0, v_bs_943_);
return v___x_945_;
}
else
{
lean_object* v_v_946_; lean_object* v___x_947_; lean_object* v_bs_x27_948_; lean_object* v_a_950_; lean_object* v___x_955_; lean_object* v___x_956_; uint8_t v___x_1021_; 
v_v_946_ = lean_array_uget(v_bs_943_, v_i_942_);
v___x_947_ = lean_unsigned_to_nat(0u);
v_bs_x27_948_ = lean_array_uset(v_bs_943_, v_i_942_, v___x_947_);
v___x_955_ = lean_array_get_size(v_v_946_);
v___x_956_ = lean_unsigned_to_nat(4u);
v___x_1021_ = lean_nat_dec_eq(v___x_955_, v___x_956_);
if (v___x_1021_ == 0)
{
lean_object* v___x_1022_; uint8_t v___x_1023_; 
v___x_1022_ = lean_unsigned_to_nat(5u);
v___x_1023_ = lean_nat_dec_eq(v___x_955_, v___x_1022_);
if (v___x_1023_ == 0)
{
lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
lean_dec_ref(v_bs_x27_948_);
lean_dec(v_v_946_);
v___x_1024_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___closed__1));
v___x_1025_ = l_Nat_reprFast(v___x_955_);
v___x_1026_ = lean_string_append(v___x_1024_, v___x_1025_);
lean_dec_ref(v___x_1025_);
v___x_1027_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1027_, 0, v___x_1026_);
return v___x_1027_;
}
else
{
goto v___jp_957_;
}
}
else
{
goto v___jp_957_;
}
v___jp_949_:
{
size_t v___x_951_; size_t v___x_952_; lean_object* v___x_953_; 
v___x_951_ = ((size_t)1ULL);
v___x_952_ = lean_usize_add(v_i_942_, v___x_951_);
v___x_953_ = lean_array_uset(v_bs_x27_948_, v_i_942_, v_a_950_);
v_i_942_ = v___x_952_;
v_bs_943_ = v___x_953_;
goto _start;
}
v___jp_957_:
{
lean_object* v___x_958_; lean_object* v___x_959_; 
v___x_958_ = lean_array_fget_borrowed(v_v_946_, v___x_947_);
lean_inc(v___x_958_);
v___x_959_ = l_Lean_Json_getNat_x3f(v___x_958_);
if (lean_obj_tag(v___x_959_) == 0)
{
lean_object* v_a_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_967_; 
lean_dec_ref(v_bs_x27_948_);
lean_dec(v_v_946_);
v_a_960_ = lean_ctor_get(v___x_959_, 0);
v_isSharedCheck_967_ = !lean_is_exclusive(v___x_959_);
if (v_isSharedCheck_967_ == 0)
{
v___x_962_ = v___x_959_;
v_isShared_963_ = v_isSharedCheck_967_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_a_960_);
lean_dec(v___x_959_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_967_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
lean_object* v___x_965_; 
if (v_isShared_963_ == 0)
{
v___x_965_ = v___x_962_;
goto v_reusejp_964_;
}
else
{
lean_object* v_reuseFailAlloc_966_; 
v_reuseFailAlloc_966_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_966_, 0, v_a_960_);
v___x_965_ = v_reuseFailAlloc_966_;
goto v_reusejp_964_;
}
v_reusejp_964_:
{
return v___x_965_;
}
}
}
else
{
lean_object* v_a_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; 
v_a_968_ = lean_ctor_get(v___x_959_, 0);
lean_inc(v_a_968_);
lean_dec_ref_known(v___x_959_, 1);
v___x_969_ = lean_unsigned_to_nat(1u);
v___x_970_ = lean_array_fget_borrowed(v_v_946_, v___x_969_);
lean_inc(v___x_970_);
v___x_971_ = l_Lean_Json_getNat_x3f(v___x_970_);
if (lean_obj_tag(v___x_971_) == 0)
{
lean_object* v_a_972_; lean_object* v___x_974_; uint8_t v_isShared_975_; uint8_t v_isSharedCheck_979_; 
lean_dec(v_a_968_);
lean_dec_ref(v_bs_x27_948_);
lean_dec(v_v_946_);
v_a_972_ = lean_ctor_get(v___x_971_, 0);
v_isSharedCheck_979_ = !lean_is_exclusive(v___x_971_);
if (v_isSharedCheck_979_ == 0)
{
v___x_974_ = v___x_971_;
v_isShared_975_ = v_isSharedCheck_979_;
goto v_resetjp_973_;
}
else
{
lean_inc(v_a_972_);
lean_dec(v___x_971_);
v___x_974_ = lean_box(0);
v_isShared_975_ = v_isSharedCheck_979_;
goto v_resetjp_973_;
}
v_resetjp_973_:
{
lean_object* v___x_977_; 
if (v_isShared_975_ == 0)
{
v___x_977_ = v___x_974_;
goto v_reusejp_976_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v_a_972_);
v___x_977_ = v_reuseFailAlloc_978_;
goto v_reusejp_976_;
}
v_reusejp_976_:
{
return v___x_977_;
}
}
}
else
{
lean_object* v_a_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; 
v_a_980_ = lean_ctor_get(v___x_971_, 0);
lean_inc(v_a_980_);
lean_dec_ref_known(v___x_971_, 1);
v___x_981_ = lean_unsigned_to_nat(2u);
v___x_982_ = lean_array_fget_borrowed(v_v_946_, v___x_981_);
lean_inc(v___x_982_);
v___x_983_ = l_Lean_Json_getNat_x3f(v___x_982_);
if (lean_obj_tag(v___x_983_) == 0)
{
lean_object* v_a_984_; lean_object* v___x_986_; uint8_t v_isShared_987_; uint8_t v_isSharedCheck_991_; 
lean_dec(v_a_980_);
lean_dec(v_a_968_);
lean_dec_ref(v_bs_x27_948_);
lean_dec(v_v_946_);
v_a_984_ = lean_ctor_get(v___x_983_, 0);
v_isSharedCheck_991_ = !lean_is_exclusive(v___x_983_);
if (v_isSharedCheck_991_ == 0)
{
v___x_986_ = v___x_983_;
v_isShared_987_ = v_isSharedCheck_991_;
goto v_resetjp_985_;
}
else
{
lean_inc(v_a_984_);
lean_dec(v___x_983_);
v___x_986_ = lean_box(0);
v_isShared_987_ = v_isSharedCheck_991_;
goto v_resetjp_985_;
}
v_resetjp_985_:
{
lean_object* v___x_989_; 
if (v_isShared_987_ == 0)
{
v___x_989_ = v___x_986_;
goto v_reusejp_988_;
}
else
{
lean_object* v_reuseFailAlloc_990_; 
v_reuseFailAlloc_990_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_990_, 0, v_a_984_);
v___x_989_ = v_reuseFailAlloc_990_;
goto v_reusejp_988_;
}
v_reusejp_988_:
{
return v___x_989_;
}
}
}
else
{
lean_object* v_a_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; 
v_a_992_ = lean_ctor_get(v___x_983_, 0);
lean_inc(v_a_992_);
lean_dec_ref_known(v___x_983_, 1);
v___x_993_ = lean_unsigned_to_nat(3u);
v___x_994_ = lean_array_fget_borrowed(v_v_946_, v___x_993_);
lean_inc(v___x_994_);
v___x_995_ = l_Lean_Json_getNat_x3f(v___x_994_);
if (lean_obj_tag(v___x_995_) == 0)
{
lean_object* v_a_996_; lean_object* v___x_998_; uint8_t v_isShared_999_; uint8_t v_isSharedCheck_1003_; 
lean_dec(v_a_992_);
lean_dec(v_a_980_);
lean_dec(v_a_968_);
lean_dec_ref(v_bs_x27_948_);
lean_dec(v_v_946_);
v_a_996_ = lean_ctor_get(v___x_995_, 0);
v_isSharedCheck_1003_ = !lean_is_exclusive(v___x_995_);
if (v_isSharedCheck_1003_ == 0)
{
v___x_998_ = v___x_995_;
v_isShared_999_ = v_isSharedCheck_1003_;
goto v_resetjp_997_;
}
else
{
lean_inc(v_a_996_);
lean_dec(v___x_995_);
v___x_998_ = lean_box(0);
v_isShared_999_ = v_isSharedCheck_1003_;
goto v_resetjp_997_;
}
v_resetjp_997_:
{
lean_object* v___x_1001_; 
if (v_isShared_999_ == 0)
{
v___x_1001_ = v___x_998_;
goto v_reusejp_1000_;
}
else
{
lean_object* v_reuseFailAlloc_1002_; 
v_reuseFailAlloc_1002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1002_, 0, v_a_996_);
v___x_1001_ = v_reuseFailAlloc_1002_;
goto v_reusejp_1000_;
}
v_reusejp_1000_:
{
return v___x_1001_;
}
}
}
else
{
lean_object* v_a_1004_; lean_object* v___x_1005_; uint8_t v___x_1006_; 
v_a_1004_ = lean_ctor_get(v___x_995_, 0);
lean_inc(v_a_1004_);
lean_dec_ref_known(v___x_995_, 1);
v___x_1005_ = lean_unsigned_to_nat(5u);
v___x_1006_ = lean_nat_dec_eq(v___x_955_, v___x_1005_);
if (v___x_1006_ == 0)
{
lean_object* v___x_1007_; lean_object* v___x_1008_; 
lean_dec(v_v_946_);
v___x_1007_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___closed__0));
v___x_1008_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1008_, 0, v_a_968_);
lean_ctor_set(v___x_1008_, 1, v_a_980_);
lean_ctor_set(v___x_1008_, 2, v_a_992_);
lean_ctor_set(v___x_1008_, 3, v_a_1004_);
lean_ctor_set(v___x_1008_, 4, v___x_1007_);
v_a_950_ = v___x_1008_;
goto v___jp_949_;
}
else
{
lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1009_ = lean_array_fget(v_v_946_, v___x_956_);
lean_dec(v_v_946_);
v___x_1010_ = l_Lean_Json_getStr_x3f(v___x_1009_);
if (lean_obj_tag(v___x_1010_) == 0)
{
lean_object* v_a_1011_; lean_object* v___x_1013_; uint8_t v_isShared_1014_; uint8_t v_isSharedCheck_1018_; 
lean_dec(v_a_1004_);
lean_dec(v_a_992_);
lean_dec(v_a_980_);
lean_dec(v_a_968_);
lean_dec_ref(v_bs_x27_948_);
v_a_1011_ = lean_ctor_get(v___x_1010_, 0);
v_isSharedCheck_1018_ = !lean_is_exclusive(v___x_1010_);
if (v_isSharedCheck_1018_ == 0)
{
v___x_1013_ = v___x_1010_;
v_isShared_1014_ = v_isSharedCheck_1018_;
goto v_resetjp_1012_;
}
else
{
lean_inc(v_a_1011_);
lean_dec(v___x_1010_);
v___x_1013_ = lean_box(0);
v_isShared_1014_ = v_isSharedCheck_1018_;
goto v_resetjp_1012_;
}
v_resetjp_1012_:
{
lean_object* v___x_1016_; 
if (v_isShared_1014_ == 0)
{
v___x_1016_ = v___x_1013_;
goto v_reusejp_1015_;
}
else
{
lean_object* v_reuseFailAlloc_1017_; 
v_reuseFailAlloc_1017_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1017_, 0, v_a_1011_);
v___x_1016_ = v_reuseFailAlloc_1017_;
goto v_reusejp_1015_;
}
v_reusejp_1015_:
{
return v___x_1016_;
}
}
}
else
{
lean_object* v_a_1019_; lean_object* v___x_1020_; 
v_a_1019_ = lean_ctor_get(v___x_1010_, 0);
lean_inc(v_a_1019_);
lean_dec_ref_known(v___x_1010_, 1);
v___x_1020_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1020_, 0, v_a_968_);
lean_ctor_set(v___x_1020_, 1, v_a_980_);
lean_ctor_set(v___x_1020_, 2, v_a_992_);
lean_ctor_set(v___x_1020_, 3, v_a_1004_);
lean_ctor_set(v___x_1020_, 4, v_a_1019_);
v_a_950_ = v___x_1020_;
goto v___jp_949_;
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___boxed(lean_object* v_sz_1028_, lean_object* v_i_1029_, lean_object* v_bs_1030_){
_start:
{
size_t v_sz_boxed_1031_; size_t v_i_boxed_1032_; lean_object* v_res_1033_; 
v_sz_boxed_1031_ = lean_unbox_usize(v_sz_1028_);
lean_dec(v_sz_1028_);
v_i_boxed_1032_ = lean_unbox_usize(v_i_1029_);
lean_dec(v_i_1029_);
v_res_1033_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4(v_sz_boxed_1031_, v_i_boxed_1032_, v_bs_1030_);
return v_res_1033_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg(lean_object* v_upperBound_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_b_1039_){
_start:
{
uint8_t v___x_1040_; 
v___x_1040_ = lean_nat_dec_lt(v_a_1038_, v_upperBound_1036_);
if (v___x_1040_ == 0)
{
lean_object* v___x_1041_; 
lean_dec(v_a_1038_);
v___x_1041_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1041_, 0, v_b_1039_);
return v___x_1041_;
}
else
{
lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; 
v___x_1042_ = lean_unsigned_to_nat(2u);
v___x_1043_ = lean_nat_mul(v___x_1042_, v_a_1038_);
v___x_1044_ = lean_array_fget_borrowed(v_a_1037_, v___x_1043_);
lean_inc(v___x_1044_);
v___x_1045_ = l_Lean_Lsp_RefIdent_fromJson_x3f(v___x_1044_);
if (lean_obj_tag(v___x_1045_) == 0)
{
lean_object* v_a_1046_; lean_object* v___x_1048_; uint8_t v_isShared_1049_; uint8_t v_isSharedCheck_1053_; 
lean_dec(v___x_1043_);
lean_dec(v_b_1039_);
lean_dec(v_a_1038_);
v_a_1046_ = lean_ctor_get(v___x_1045_, 0);
v_isSharedCheck_1053_ = !lean_is_exclusive(v___x_1045_);
if (v_isSharedCheck_1053_ == 0)
{
v___x_1048_ = v___x_1045_;
v_isShared_1049_ = v_isSharedCheck_1053_;
goto v_resetjp_1047_;
}
else
{
lean_inc(v_a_1046_);
lean_dec(v___x_1045_);
v___x_1048_ = lean_box(0);
v_isShared_1049_ = v_isSharedCheck_1053_;
goto v_resetjp_1047_;
}
v_resetjp_1047_:
{
lean_object* v___x_1051_; 
if (v_isShared_1049_ == 0)
{
v___x_1051_ = v___x_1048_;
goto v_reusejp_1050_;
}
else
{
lean_object* v_reuseFailAlloc_1052_; 
v_reuseFailAlloc_1052_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1052_, 0, v_a_1046_);
v___x_1051_ = v_reuseFailAlloc_1052_;
goto v_reusejp_1050_;
}
v_reusejp_1050_:
{
return v___x_1051_;
}
}
}
else
{
lean_object* v_a_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v_definition_x3f_1059_; lean_object* v_a_1088_; lean_object* v___x_1090_; lean_object* v___x_1091_; 
v_a_1054_ = lean_ctor_get(v___x_1045_, 0);
lean_inc(v_a_1054_);
lean_dec_ref_known(v___x_1045_, 1);
v___x_1055_ = lean_unsigned_to_nat(1u);
v___x_1056_ = lean_nat_add(v___x_1043_, v___x_1055_);
lean_dec(v___x_1043_);
v___x_1057_ = lean_array_fget_borrowed(v_a_1037_, v___x_1056_);
lean_dec(v___x_1056_);
v___x_1090_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg___closed__1));
lean_inc(v___x_1057_);
v___x_1091_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6(v___x_1057_, v___x_1090_);
if (lean_obj_tag(v___x_1091_) == 0)
{
lean_object* v_a_1092_; lean_object* v___x_1094_; uint8_t v_isShared_1095_; uint8_t v_isSharedCheck_1099_; 
lean_dec(v_a_1054_);
lean_dec(v_b_1039_);
lean_dec(v_a_1038_);
v_a_1092_ = lean_ctor_get(v___x_1091_, 0);
v_isSharedCheck_1099_ = !lean_is_exclusive(v___x_1091_);
if (v_isSharedCheck_1099_ == 0)
{
v___x_1094_ = v___x_1091_;
v_isShared_1095_ = v_isSharedCheck_1099_;
goto v_resetjp_1093_;
}
else
{
lean_inc(v_a_1092_);
lean_dec(v___x_1091_);
v___x_1094_ = lean_box(0);
v_isShared_1095_ = v_isSharedCheck_1099_;
goto v_resetjp_1093_;
}
v_resetjp_1093_:
{
lean_object* v___x_1097_; 
if (v_isShared_1095_ == 0)
{
v___x_1097_ = v___x_1094_;
goto v_reusejp_1096_;
}
else
{
lean_object* v_reuseFailAlloc_1098_; 
v_reuseFailAlloc_1098_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1098_, 0, v_a_1092_);
v___x_1097_ = v_reuseFailAlloc_1098_;
goto v_reusejp_1096_;
}
v_reusejp_1096_:
{
return v___x_1097_;
}
}
}
else
{
lean_object* v_a_1100_; lean_object* v___x_1102_; uint8_t v_isShared_1103_; uint8_t v_isSharedCheck_1180_; 
v_a_1100_ = lean_ctor_get(v___x_1091_, 0);
v_isSharedCheck_1180_ = !lean_is_exclusive(v___x_1091_);
if (v_isSharedCheck_1180_ == 0)
{
v___x_1102_ = v___x_1091_;
v_isShared_1103_ = v_isSharedCheck_1180_;
goto v_resetjp_1101_;
}
else
{
lean_inc(v_a_1100_);
lean_dec(v___x_1091_);
v___x_1102_ = lean_box(0);
v_isShared_1103_ = v_isSharedCheck_1180_;
goto v_resetjp_1101_;
}
v_resetjp_1101_:
{
if (lean_obj_tag(v_a_1100_) == 0)
{
lean_object* v___x_1104_; 
lean_del_object(v___x_1102_);
v___x_1104_ = lean_box(0);
v_definition_x3f_1059_ = v___x_1104_;
goto v___jp_1058_;
}
else
{
lean_object* v_val_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; uint8_t v___x_1171_; 
v_val_1105_ = lean_ctor_get(v_a_1100_, 0);
lean_inc(v_val_1105_);
lean_dec_ref_known(v_a_1100_, 1);
v___x_1106_ = lean_unsigned_to_nat(0u);
v___x_1107_ = lean_array_get_size(v_val_1105_);
v___x_1108_ = lean_unsigned_to_nat(4u);
v___x_1171_ = lean_nat_dec_eq(v___x_1107_, v___x_1108_);
if (v___x_1171_ == 0)
{
lean_object* v___x_1172_; uint8_t v___x_1173_; 
v___x_1172_ = lean_unsigned_to_nat(5u);
v___x_1173_ = lean_nat_dec_eq(v___x_1107_, v___x_1172_);
if (v___x_1173_ == 0)
{
lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1178_; 
lean_dec(v_val_1105_);
lean_dec(v_a_1054_);
lean_dec(v_b_1039_);
lean_dec(v_a_1038_);
v___x_1174_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___closed__1));
v___x_1175_ = l_Nat_reprFast(v___x_1107_);
v___x_1176_ = lean_string_append(v___x_1174_, v___x_1175_);
lean_dec_ref(v___x_1175_);
if (v_isShared_1103_ == 0)
{
lean_ctor_set_tag(v___x_1102_, 0);
lean_ctor_set(v___x_1102_, 0, v___x_1176_);
v___x_1178_ = v___x_1102_;
goto v_reusejp_1177_;
}
else
{
lean_object* v_reuseFailAlloc_1179_; 
v_reuseFailAlloc_1179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1179_, 0, v___x_1176_);
v___x_1178_ = v_reuseFailAlloc_1179_;
goto v_reusejp_1177_;
}
v_reusejp_1177_:
{
return v___x_1178_;
}
}
else
{
lean_del_object(v___x_1102_);
goto v___jp_1109_;
}
}
else
{
lean_del_object(v___x_1102_);
goto v___jp_1109_;
}
v___jp_1109_:
{
lean_object* v___x_1110_; lean_object* v___x_1111_; 
v___x_1110_ = lean_array_fget_borrowed(v_val_1105_, v___x_1106_);
lean_inc(v___x_1110_);
v___x_1111_ = l_Lean_Json_getNat_x3f(v___x_1110_);
if (lean_obj_tag(v___x_1111_) == 0)
{
lean_object* v_a_1112_; lean_object* v___x_1114_; uint8_t v_isShared_1115_; uint8_t v_isSharedCheck_1119_; 
lean_dec(v_val_1105_);
lean_dec(v_a_1054_);
lean_dec(v_b_1039_);
lean_dec(v_a_1038_);
v_a_1112_ = lean_ctor_get(v___x_1111_, 0);
v_isSharedCheck_1119_ = !lean_is_exclusive(v___x_1111_);
if (v_isSharedCheck_1119_ == 0)
{
v___x_1114_ = v___x_1111_;
v_isShared_1115_ = v_isSharedCheck_1119_;
goto v_resetjp_1113_;
}
else
{
lean_inc(v_a_1112_);
lean_dec(v___x_1111_);
v___x_1114_ = lean_box(0);
v_isShared_1115_ = v_isSharedCheck_1119_;
goto v_resetjp_1113_;
}
v_resetjp_1113_:
{
lean_object* v___x_1117_; 
if (v_isShared_1115_ == 0)
{
v___x_1117_ = v___x_1114_;
goto v_reusejp_1116_;
}
else
{
lean_object* v_reuseFailAlloc_1118_; 
v_reuseFailAlloc_1118_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1118_, 0, v_a_1112_);
v___x_1117_ = v_reuseFailAlloc_1118_;
goto v_reusejp_1116_;
}
v_reusejp_1116_:
{
return v___x_1117_;
}
}
}
else
{
lean_object* v_a_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; 
v_a_1120_ = lean_ctor_get(v___x_1111_, 0);
lean_inc(v_a_1120_);
lean_dec_ref_known(v___x_1111_, 1);
v___x_1121_ = lean_array_fget_borrowed(v_val_1105_, v___x_1055_);
lean_inc(v___x_1121_);
v___x_1122_ = l_Lean_Json_getNat_x3f(v___x_1121_);
if (lean_obj_tag(v___x_1122_) == 0)
{
lean_object* v_a_1123_; lean_object* v___x_1125_; uint8_t v_isShared_1126_; uint8_t v_isSharedCheck_1130_; 
lean_dec(v_a_1120_);
lean_dec(v_val_1105_);
lean_dec(v_a_1054_);
lean_dec(v_b_1039_);
lean_dec(v_a_1038_);
v_a_1123_ = lean_ctor_get(v___x_1122_, 0);
v_isSharedCheck_1130_ = !lean_is_exclusive(v___x_1122_);
if (v_isSharedCheck_1130_ == 0)
{
v___x_1125_ = v___x_1122_;
v_isShared_1126_ = v_isSharedCheck_1130_;
goto v_resetjp_1124_;
}
else
{
lean_inc(v_a_1123_);
lean_dec(v___x_1122_);
v___x_1125_ = lean_box(0);
v_isShared_1126_ = v_isSharedCheck_1130_;
goto v_resetjp_1124_;
}
v_resetjp_1124_:
{
lean_object* v___x_1128_; 
if (v_isShared_1126_ == 0)
{
v___x_1128_ = v___x_1125_;
goto v_reusejp_1127_;
}
else
{
lean_object* v_reuseFailAlloc_1129_; 
v_reuseFailAlloc_1129_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1129_, 0, v_a_1123_);
v___x_1128_ = v_reuseFailAlloc_1129_;
goto v_reusejp_1127_;
}
v_reusejp_1127_:
{
return v___x_1128_;
}
}
}
else
{
lean_object* v_a_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; 
v_a_1131_ = lean_ctor_get(v___x_1122_, 0);
lean_inc(v_a_1131_);
lean_dec_ref_known(v___x_1122_, 1);
v___x_1132_ = lean_array_fget_borrowed(v_val_1105_, v___x_1042_);
lean_inc(v___x_1132_);
v___x_1133_ = l_Lean_Json_getNat_x3f(v___x_1132_);
if (lean_obj_tag(v___x_1133_) == 0)
{
lean_object* v_a_1134_; lean_object* v___x_1136_; uint8_t v_isShared_1137_; uint8_t v_isSharedCheck_1141_; 
lean_dec(v_a_1131_);
lean_dec(v_a_1120_);
lean_dec(v_val_1105_);
lean_dec(v_a_1054_);
lean_dec(v_b_1039_);
lean_dec(v_a_1038_);
v_a_1134_ = lean_ctor_get(v___x_1133_, 0);
v_isSharedCheck_1141_ = !lean_is_exclusive(v___x_1133_);
if (v_isSharedCheck_1141_ == 0)
{
v___x_1136_ = v___x_1133_;
v_isShared_1137_ = v_isSharedCheck_1141_;
goto v_resetjp_1135_;
}
else
{
lean_inc(v_a_1134_);
lean_dec(v___x_1133_);
v___x_1136_ = lean_box(0);
v_isShared_1137_ = v_isSharedCheck_1141_;
goto v_resetjp_1135_;
}
v_resetjp_1135_:
{
lean_object* v___x_1139_; 
if (v_isShared_1137_ == 0)
{
v___x_1139_ = v___x_1136_;
goto v_reusejp_1138_;
}
else
{
lean_object* v_reuseFailAlloc_1140_; 
v_reuseFailAlloc_1140_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1140_, 0, v_a_1134_);
v___x_1139_ = v_reuseFailAlloc_1140_;
goto v_reusejp_1138_;
}
v_reusejp_1138_:
{
return v___x_1139_;
}
}
}
else
{
lean_object* v_a_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; 
v_a_1142_ = lean_ctor_get(v___x_1133_, 0);
lean_inc(v_a_1142_);
lean_dec_ref_known(v___x_1133_, 1);
v___x_1143_ = lean_unsigned_to_nat(3u);
v___x_1144_ = lean_array_fget_borrowed(v_val_1105_, v___x_1143_);
lean_inc(v___x_1144_);
v___x_1145_ = l_Lean_Json_getNat_x3f(v___x_1144_);
if (lean_obj_tag(v___x_1145_) == 0)
{
lean_object* v_a_1146_; lean_object* v___x_1148_; uint8_t v_isShared_1149_; uint8_t v_isSharedCheck_1153_; 
lean_dec(v_a_1142_);
lean_dec(v_a_1131_);
lean_dec(v_a_1120_);
lean_dec(v_val_1105_);
lean_dec(v_a_1054_);
lean_dec(v_b_1039_);
lean_dec(v_a_1038_);
v_a_1146_ = lean_ctor_get(v___x_1145_, 0);
v_isSharedCheck_1153_ = !lean_is_exclusive(v___x_1145_);
if (v_isSharedCheck_1153_ == 0)
{
v___x_1148_ = v___x_1145_;
v_isShared_1149_ = v_isSharedCheck_1153_;
goto v_resetjp_1147_;
}
else
{
lean_inc(v_a_1146_);
lean_dec(v___x_1145_);
v___x_1148_ = lean_box(0);
v_isShared_1149_ = v_isSharedCheck_1153_;
goto v_resetjp_1147_;
}
v_resetjp_1147_:
{
lean_object* v___x_1151_; 
if (v_isShared_1149_ == 0)
{
v___x_1151_ = v___x_1148_;
goto v_reusejp_1150_;
}
else
{
lean_object* v_reuseFailAlloc_1152_; 
v_reuseFailAlloc_1152_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1152_, 0, v_a_1146_);
v___x_1151_ = v_reuseFailAlloc_1152_;
goto v_reusejp_1150_;
}
v_reusejp_1150_:
{
return v___x_1151_;
}
}
}
else
{
lean_object* v_a_1154_; lean_object* v___x_1155_; uint8_t v___x_1156_; 
v_a_1154_ = lean_ctor_get(v___x_1145_, 0);
lean_inc(v_a_1154_);
lean_dec_ref_known(v___x_1145_, 1);
v___x_1155_ = lean_unsigned_to_nat(5u);
v___x_1156_ = lean_nat_dec_eq(v___x_1107_, v___x_1155_);
if (v___x_1156_ == 0)
{
lean_object* v___x_1157_; lean_object* v___x_1158_; 
lean_dec(v_val_1105_);
v___x_1157_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___closed__0));
v___x_1158_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1158_, 0, v_a_1120_);
lean_ctor_set(v___x_1158_, 1, v_a_1131_);
lean_ctor_set(v___x_1158_, 2, v_a_1142_);
lean_ctor_set(v___x_1158_, 3, v_a_1154_);
lean_ctor_set(v___x_1158_, 4, v___x_1157_);
v_a_1088_ = v___x_1158_;
goto v___jp_1087_;
}
else
{
lean_object* v___x_1159_; lean_object* v___x_1160_; 
v___x_1159_ = lean_array_fget(v_val_1105_, v___x_1108_);
lean_dec(v_val_1105_);
v___x_1160_ = l_Lean_Json_getStr_x3f(v___x_1159_);
if (lean_obj_tag(v___x_1160_) == 0)
{
lean_object* v_a_1161_; lean_object* v___x_1163_; uint8_t v_isShared_1164_; uint8_t v_isSharedCheck_1168_; 
lean_dec(v_a_1154_);
lean_dec(v_a_1142_);
lean_dec(v_a_1131_);
lean_dec(v_a_1120_);
lean_dec(v_a_1054_);
lean_dec(v_b_1039_);
lean_dec(v_a_1038_);
v_a_1161_ = lean_ctor_get(v___x_1160_, 0);
v_isSharedCheck_1168_ = !lean_is_exclusive(v___x_1160_);
if (v_isSharedCheck_1168_ == 0)
{
v___x_1163_ = v___x_1160_;
v_isShared_1164_ = v_isSharedCheck_1168_;
goto v_resetjp_1162_;
}
else
{
lean_inc(v_a_1161_);
lean_dec(v___x_1160_);
v___x_1163_ = lean_box(0);
v_isShared_1164_ = v_isSharedCheck_1168_;
goto v_resetjp_1162_;
}
v_resetjp_1162_:
{
lean_object* v___x_1166_; 
if (v_isShared_1164_ == 0)
{
v___x_1166_ = v___x_1163_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v_a_1161_);
v___x_1166_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
return v___x_1166_;
}
}
}
else
{
lean_object* v_a_1169_; lean_object* v___x_1170_; 
v_a_1169_ = lean_ctor_get(v___x_1160_, 0);
lean_inc(v_a_1169_);
lean_dec_ref_known(v___x_1160_, 1);
v___x_1170_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1170_, 0, v_a_1120_);
lean_ctor_set(v___x_1170_, 1, v_a_1131_);
lean_ctor_set(v___x_1170_, 2, v_a_1142_);
lean_ctor_set(v___x_1170_, 3, v_a_1154_);
lean_ctor_set(v___x_1170_, 4, v_a_1169_);
v_a_1088_ = v___x_1170_;
goto v___jp_1087_;
}
}
}
}
}
}
}
}
}
}
v___jp_1058_:
{
lean_object* v___x_1060_; lean_object* v___x_1061_; 
v___x_1060_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg___closed__0));
lean_inc(v___x_1057_);
v___x_1061_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3(v___x_1057_, v___x_1060_);
if (lean_obj_tag(v___x_1061_) == 0)
{
lean_object* v_a_1062_; lean_object* v___x_1064_; uint8_t v_isShared_1065_; uint8_t v_isSharedCheck_1069_; 
lean_dec(v_definition_x3f_1059_);
lean_dec(v_a_1054_);
lean_dec(v_b_1039_);
lean_dec(v_a_1038_);
v_a_1062_ = lean_ctor_get(v___x_1061_, 0);
v_isSharedCheck_1069_ = !lean_is_exclusive(v___x_1061_);
if (v_isSharedCheck_1069_ == 0)
{
v___x_1064_ = v___x_1061_;
v_isShared_1065_ = v_isSharedCheck_1069_;
goto v_resetjp_1063_;
}
else
{
lean_inc(v_a_1062_);
lean_dec(v___x_1061_);
v___x_1064_ = lean_box(0);
v_isShared_1065_ = v_isSharedCheck_1069_;
goto v_resetjp_1063_;
}
v_resetjp_1063_:
{
lean_object* v___x_1067_; 
if (v_isShared_1065_ == 0)
{
v___x_1067_ = v___x_1064_;
goto v_reusejp_1066_;
}
else
{
lean_object* v_reuseFailAlloc_1068_; 
v_reuseFailAlloc_1068_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1068_, 0, v_a_1062_);
v___x_1067_ = v_reuseFailAlloc_1068_;
goto v_reusejp_1066_;
}
v_reusejp_1066_:
{
return v___x_1067_;
}
}
}
else
{
lean_object* v_a_1070_; size_t v_sz_1071_; size_t v___x_1072_; lean_object* v___x_1073_; 
v_a_1070_ = lean_ctor_get(v___x_1061_, 0);
lean_inc(v_a_1070_);
lean_dec_ref_known(v___x_1061_, 1);
v_sz_1071_ = lean_array_size(v_a_1070_);
v___x_1072_ = ((size_t)0ULL);
v___x_1073_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4(v_sz_1071_, v___x_1072_, v_a_1070_);
if (lean_obj_tag(v___x_1073_) == 0)
{
lean_object* v_a_1074_; lean_object* v___x_1076_; uint8_t v_isShared_1077_; uint8_t v_isSharedCheck_1081_; 
lean_dec(v_definition_x3f_1059_);
lean_dec(v_a_1054_);
lean_dec(v_b_1039_);
lean_dec(v_a_1038_);
v_a_1074_ = lean_ctor_get(v___x_1073_, 0);
v_isSharedCheck_1081_ = !lean_is_exclusive(v___x_1073_);
if (v_isSharedCheck_1081_ == 0)
{
v___x_1076_ = v___x_1073_;
v_isShared_1077_ = v_isSharedCheck_1081_;
goto v_resetjp_1075_;
}
else
{
lean_inc(v_a_1074_);
lean_dec(v___x_1073_);
v___x_1076_ = lean_box(0);
v_isShared_1077_ = v_isSharedCheck_1081_;
goto v_resetjp_1075_;
}
v_resetjp_1075_:
{
lean_object* v___x_1079_; 
if (v_isShared_1077_ == 0)
{
v___x_1079_ = v___x_1076_;
goto v_reusejp_1078_;
}
else
{
lean_object* v_reuseFailAlloc_1080_; 
v_reuseFailAlloc_1080_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1080_, 0, v_a_1074_);
v___x_1079_ = v_reuseFailAlloc_1080_;
goto v_reusejp_1078_;
}
v_reusejp_1078_:
{
return v___x_1079_;
}
}
}
else
{
lean_object* v_a_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; 
v_a_1082_ = lean_ctor_get(v___x_1073_, 0);
lean_inc(v_a_1082_);
lean_dec_ref_known(v___x_1073_, 1);
v___x_1083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1083_, 0, v_definition_x3f_1059_);
lean_ctor_set(v___x_1083_, 1, v_a_1082_);
v___x_1084_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__5___redArg(v_a_1054_, v___x_1083_, v_b_1039_);
v___x_1085_ = lean_nat_add(v_a_1038_, v___x_1055_);
lean_dec(v_a_1038_);
v_a_1038_ = v___x_1085_;
v_b_1039_ = v___x_1084_;
goto _start;
}
}
}
v___jp_1087_:
{
lean_object* v___x_1089_; 
v___x_1089_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1089_, 0, v_a_1088_);
v_definition_x3f_1059_ = v___x_1089_;
goto v___jp_1058_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg___boxed(lean_object* v_upperBound_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_b_1184_){
_start:
{
lean_object* v_res_1185_; 
v_res_1185_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg(v_upperBound_1181_, v_a_1182_, v_a_1183_, v_b_1184_);
lean_dec_ref(v_a_1182_);
lean_dec(v_upperBound_1181_);
return v_res_1185_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2(lean_object* v_j_1189_, lean_object* v_k_1190_){
_start:
{
lean_object* v___x_1191_; lean_object* v___x_1192_; 
v___x_1191_ = l_Lean_Json_getObjValD(v_j_1189_, v_k_1190_);
v___x_1192_ = l_Lean_Json_getArr_x3f(v___x_1191_);
if (lean_obj_tag(v___x_1192_) == 0)
{
lean_object* v_a_1193_; lean_object* v___x_1195_; uint8_t v_isShared_1196_; uint8_t v_isSharedCheck_1200_; 
v_a_1193_ = lean_ctor_get(v___x_1192_, 0);
v_isSharedCheck_1200_ = !lean_is_exclusive(v___x_1192_);
if (v_isSharedCheck_1200_ == 0)
{
v___x_1195_ = v___x_1192_;
v_isShared_1196_ = v_isSharedCheck_1200_;
goto v_resetjp_1194_;
}
else
{
lean_inc(v_a_1193_);
lean_dec(v___x_1192_);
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
v_reuseFailAlloc_1199_ = lean_alloc_ctor(0, 1, 0);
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
else
{
lean_object* v_a_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; uint8_t v___x_1206_; 
v_a_1201_ = lean_ctor_get(v___x_1192_, 0);
lean_inc(v_a_1201_);
lean_dec_ref_known(v___x_1192_, 1);
v___x_1202_ = lean_array_get_size(v_a_1201_);
v___x_1203_ = lean_unsigned_to_nat(2u);
v___x_1204_ = lean_nat_mod(v___x_1202_, v___x_1203_);
v___x_1205_ = lean_unsigned_to_nat(0u);
v___x_1206_ = lean_nat_dec_eq(v___x_1204_, v___x_1205_);
lean_dec(v___x_1204_);
if (v___x_1206_ == 0)
{
lean_object* v___x_1207_; 
lean_dec(v_a_1201_);
v___x_1207_ = ((lean_object*)(l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___closed__1));
return v___x_1207_;
}
else
{
lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; 
v___x_1208_ = lean_box(1);
v___x_1209_ = lean_unsigned_to_nat(1u);
v___x_1210_ = lean_nat_shiftr(v___x_1202_, v___x_1209_);
v___x_1211_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg(v___x_1210_, v_a_1201_, v___x_1205_, v___x_1208_);
lean_dec(v_a_1201_);
lean_dec(v___x_1210_);
return v___x_1211_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___boxed(lean_object* v_j_1212_, lean_object* v_k_1213_){
_start:
{
lean_object* v_res_1214_; 
v_res_1214_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2(v_j_1212_, v_k_1213_);
lean_dec_ref(v_k_1213_);
return v_res_1214_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__5(void){
_start:
{
uint8_t v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; 
v___x_1223_ = 1;
v___x_1224_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__4));
v___x_1225_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1224_, v___x_1223_);
return v___x_1225_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7(void){
_start:
{
lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; 
v___x_1227_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__6));
v___x_1228_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__5, &l_Lean_Server_instFromJsonIlean_fromJson___closed__5_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__5);
v___x_1229_ = lean_string_append(v___x_1228_, v___x_1227_);
return v___x_1229_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__9(void){
_start:
{
uint8_t v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; 
v___x_1232_ = 1;
v___x_1233_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__8));
v___x_1234_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1233_, v___x_1232_);
return v___x_1234_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__10(void){
_start:
{
lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; 
v___x_1235_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__9, &l_Lean_Server_instFromJsonIlean_fromJson___closed__9_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__9);
v___x_1236_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1237_ = lean_string_append(v___x_1236_, v___x_1235_);
return v___x_1237_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__12(void){
_start:
{
lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; 
v___x_1239_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1240_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__10, &l_Lean_Server_instFromJsonIlean_fromJson___closed__10_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__10);
v___x_1241_ = lean_string_append(v___x_1240_, v___x_1239_);
return v___x_1241_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__15(void){
_start:
{
uint8_t v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; 
v___x_1245_ = 1;
v___x_1246_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__14));
v___x_1247_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1246_, v___x_1245_);
return v___x_1247_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__16(void){
_start:
{
lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; 
v___x_1248_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__15, &l_Lean_Server_instFromJsonIlean_fromJson___closed__15_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__15);
v___x_1249_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1250_ = lean_string_append(v___x_1249_, v___x_1248_);
return v___x_1250_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__17(void){
_start:
{
lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; 
v___x_1251_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1252_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__16, &l_Lean_Server_instFromJsonIlean_fromJson___closed__16_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__16);
v___x_1253_ = lean_string_append(v___x_1252_, v___x_1251_);
return v___x_1253_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__20(void){
_start:
{
uint8_t v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; 
v___x_1257_ = 1;
v___x_1258_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__19));
v___x_1259_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1258_, v___x_1257_);
return v___x_1259_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__21(void){
_start:
{
lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; 
v___x_1260_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__20, &l_Lean_Server_instFromJsonIlean_fromJson___closed__20_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__20);
v___x_1261_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1262_ = lean_string_append(v___x_1261_, v___x_1260_);
return v___x_1262_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__22(void){
_start:
{
lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; 
v___x_1263_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1264_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__21, &l_Lean_Server_instFromJsonIlean_fromJson___closed__21_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__21);
v___x_1265_ = lean_string_append(v___x_1264_, v___x_1263_);
return v___x_1265_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__25(void){
_start:
{
uint8_t v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; 
v___x_1269_ = 1;
v___x_1270_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__24));
v___x_1271_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1270_, v___x_1269_);
return v___x_1271_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__26(void){
_start:
{
lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; 
v___x_1272_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__25, &l_Lean_Server_instFromJsonIlean_fromJson___closed__25_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__25);
v___x_1273_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1274_ = lean_string_append(v___x_1273_, v___x_1272_);
return v___x_1274_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__27(void){
_start:
{
lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; 
v___x_1275_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1276_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__26, &l_Lean_Server_instFromJsonIlean_fromJson___closed__26_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__26);
v___x_1277_ = lean_string_append(v___x_1276_, v___x_1275_);
return v___x_1277_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instFromJsonIlean_fromJson(lean_object* v_json_1278_){
_start:
{
lean_object* v___x_1279_; lean_object* v___x_1280_; 
v___x_1279_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__0));
lean_inc(v_json_1278_);
v___x_1280_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0(v_json_1278_, v___x_1279_);
if (lean_obj_tag(v___x_1280_) == 0)
{
lean_object* v_a_1281_; lean_object* v___x_1283_; uint8_t v_isShared_1284_; uint8_t v_isSharedCheck_1290_; 
lean_dec(v_json_1278_);
v_a_1281_ = lean_ctor_get(v___x_1280_, 0);
v_isSharedCheck_1290_ = !lean_is_exclusive(v___x_1280_);
if (v_isSharedCheck_1290_ == 0)
{
v___x_1283_ = v___x_1280_;
v_isShared_1284_ = v_isSharedCheck_1290_;
goto v_resetjp_1282_;
}
else
{
lean_inc(v_a_1281_);
lean_dec(v___x_1280_);
v___x_1283_ = lean_box(0);
v_isShared_1284_ = v_isSharedCheck_1290_;
goto v_resetjp_1282_;
}
v_resetjp_1282_:
{
lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1288_; 
v___x_1285_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__12, &l_Lean_Server_instFromJsonIlean_fromJson___closed__12_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__12);
v___x_1286_ = lean_string_append(v___x_1285_, v_a_1281_);
lean_dec(v_a_1281_);
if (v_isShared_1284_ == 0)
{
lean_ctor_set(v___x_1283_, 0, v___x_1286_);
v___x_1288_ = v___x_1283_;
goto v_reusejp_1287_;
}
else
{
lean_object* v_reuseFailAlloc_1289_; 
v_reuseFailAlloc_1289_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1289_, 0, v___x_1286_);
v___x_1288_ = v_reuseFailAlloc_1289_;
goto v_reusejp_1287_;
}
v_reusejp_1287_:
{
return v___x_1288_;
}
}
}
else
{
lean_object* v_a_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; 
v_a_1291_ = lean_ctor_get(v___x_1280_, 0);
lean_inc(v_a_1291_);
lean_dec_ref_known(v___x_1280_, 1);
v___x_1292_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__13));
lean_inc(v_json_1278_);
v___x_1293_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1(v_json_1278_, v___x_1292_);
if (lean_obj_tag(v___x_1293_) == 0)
{
lean_object* v_a_1294_; lean_object* v___x_1296_; uint8_t v_isShared_1297_; uint8_t v_isSharedCheck_1303_; 
lean_dec(v_a_1291_);
lean_dec(v_json_1278_);
v_a_1294_ = lean_ctor_get(v___x_1293_, 0);
v_isSharedCheck_1303_ = !lean_is_exclusive(v___x_1293_);
if (v_isSharedCheck_1303_ == 0)
{
v___x_1296_ = v___x_1293_;
v_isShared_1297_ = v_isSharedCheck_1303_;
goto v_resetjp_1295_;
}
else
{
lean_inc(v_a_1294_);
lean_dec(v___x_1293_);
v___x_1296_ = lean_box(0);
v_isShared_1297_ = v_isSharedCheck_1303_;
goto v_resetjp_1295_;
}
v_resetjp_1295_:
{
lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1301_; 
v___x_1298_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__17, &l_Lean_Server_instFromJsonIlean_fromJson___closed__17_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__17);
v___x_1299_ = lean_string_append(v___x_1298_, v_a_1294_);
lean_dec(v_a_1294_);
if (v_isShared_1297_ == 0)
{
lean_ctor_set(v___x_1296_, 0, v___x_1299_);
v___x_1301_ = v___x_1296_;
goto v_reusejp_1300_;
}
else
{
lean_object* v_reuseFailAlloc_1302_; 
v_reuseFailAlloc_1302_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1302_, 0, v___x_1299_);
v___x_1301_ = v_reuseFailAlloc_1302_;
goto v_reusejp_1300_;
}
v_reusejp_1300_:
{
return v___x_1301_;
}
}
}
else
{
lean_object* v_a_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; 
v_a_1304_ = lean_ctor_get(v___x_1293_, 0);
lean_inc(v_a_1304_);
lean_dec_ref_known(v___x_1293_, 1);
v___x_1305_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__18));
lean_inc(v_json_1278_);
v___x_1306_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2(v_json_1278_, v___x_1305_);
if (lean_obj_tag(v___x_1306_) == 0)
{
lean_object* v_a_1307_; lean_object* v___x_1309_; uint8_t v_isShared_1310_; uint8_t v_isSharedCheck_1316_; 
lean_dec(v_a_1304_);
lean_dec(v_a_1291_);
lean_dec(v_json_1278_);
v_a_1307_ = lean_ctor_get(v___x_1306_, 0);
v_isSharedCheck_1316_ = !lean_is_exclusive(v___x_1306_);
if (v_isSharedCheck_1316_ == 0)
{
v___x_1309_ = v___x_1306_;
v_isShared_1310_ = v_isSharedCheck_1316_;
goto v_resetjp_1308_;
}
else
{
lean_inc(v_a_1307_);
lean_dec(v___x_1306_);
v___x_1309_ = lean_box(0);
v_isShared_1310_ = v_isSharedCheck_1316_;
goto v_resetjp_1308_;
}
v_resetjp_1308_:
{
lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1314_; 
v___x_1311_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__22, &l_Lean_Server_instFromJsonIlean_fromJson___closed__22_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__22);
v___x_1312_ = lean_string_append(v___x_1311_, v_a_1307_);
lean_dec(v_a_1307_);
if (v_isShared_1310_ == 0)
{
lean_ctor_set(v___x_1309_, 0, v___x_1312_);
v___x_1314_ = v___x_1309_;
goto v_reusejp_1313_;
}
else
{
lean_object* v_reuseFailAlloc_1315_; 
v_reuseFailAlloc_1315_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1315_, 0, v___x_1312_);
v___x_1314_ = v_reuseFailAlloc_1315_;
goto v_reusejp_1313_;
}
v_reusejp_1313_:
{
return v___x_1314_;
}
}
}
else
{
lean_object* v_a_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; 
v_a_1317_ = lean_ctor_get(v___x_1306_, 0);
lean_inc(v_a_1317_);
lean_dec_ref_known(v___x_1306_, 1);
v___x_1318_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__23));
v___x_1319_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3(v_json_1278_, v___x_1318_);
if (lean_obj_tag(v___x_1319_) == 0)
{
lean_object* v_a_1320_; lean_object* v___x_1322_; uint8_t v_isShared_1323_; uint8_t v_isSharedCheck_1329_; 
lean_dec(v_a_1317_);
lean_dec(v_a_1304_);
lean_dec(v_a_1291_);
v_a_1320_ = lean_ctor_get(v___x_1319_, 0);
v_isSharedCheck_1329_ = !lean_is_exclusive(v___x_1319_);
if (v_isSharedCheck_1329_ == 0)
{
v___x_1322_ = v___x_1319_;
v_isShared_1323_ = v_isSharedCheck_1329_;
goto v_resetjp_1321_;
}
else
{
lean_inc(v_a_1320_);
lean_dec(v___x_1319_);
v___x_1322_ = lean_box(0);
v_isShared_1323_ = v_isSharedCheck_1329_;
goto v_resetjp_1321_;
}
v_resetjp_1321_:
{
lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1327_; 
v___x_1324_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__27, &l_Lean_Server_instFromJsonIlean_fromJson___closed__27_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__27);
v___x_1325_ = lean_string_append(v___x_1324_, v_a_1320_);
lean_dec(v_a_1320_);
if (v_isShared_1323_ == 0)
{
lean_ctor_set(v___x_1322_, 0, v___x_1325_);
v___x_1327_ = v___x_1322_;
goto v_reusejp_1326_;
}
else
{
lean_object* v_reuseFailAlloc_1328_; 
v_reuseFailAlloc_1328_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1328_, 0, v___x_1325_);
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
lean_object* v_a_1330_; lean_object* v___x_1332_; uint8_t v_isShared_1333_; uint8_t v_isSharedCheck_1338_; 
v_a_1330_ = lean_ctor_get(v___x_1319_, 0);
v_isSharedCheck_1338_ = !lean_is_exclusive(v___x_1319_);
if (v_isSharedCheck_1338_ == 0)
{
v___x_1332_ = v___x_1319_;
v_isShared_1333_ = v_isSharedCheck_1338_;
goto v_resetjp_1331_;
}
else
{
lean_inc(v_a_1330_);
lean_dec(v___x_1319_);
v___x_1332_ = lean_box(0);
v_isShared_1333_ = v_isSharedCheck_1338_;
goto v_resetjp_1331_;
}
v_resetjp_1331_:
{
lean_object* v___x_1334_; lean_object* v___x_1336_; 
v___x_1334_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1334_, 0, v_a_1291_);
lean_ctor_set(v___x_1334_, 1, v_a_1304_);
lean_ctor_set(v___x_1334_, 2, v_a_1317_);
lean_ctor_set(v___x_1334_, 3, v_a_1330_);
if (v_isShared_1333_ == 0)
{
lean_ctor_set(v___x_1332_, 0, v___x_1334_);
v___x_1336_ = v___x_1332_;
goto v_reusejp_1335_;
}
else
{
lean_object* v_reuseFailAlloc_1337_; 
v_reuseFailAlloc_1337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1337_, 0, v___x_1334_);
v___x_1336_ = v_reuseFailAlloc_1337_;
goto v_reusejp_1335_;
}
v_reusejp_1335_:
{
return v___x_1336_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__5(lean_object* v_00_u03b2_1339_, lean_object* v_k_1340_, lean_object* v_v_1341_, lean_object* v_t_1342_, lean_object* v_hl_1343_){
_start:
{
lean_object* v___x_1344_; 
v___x_1344_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__5___redArg(v_k_1340_, v_v_1341_, v_t_1342_);
return v___x_1344_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7(lean_object* v_upperBound_1345_, lean_object* v_a_1346_, lean_object* v_inst_1347_, lean_object* v_R_1348_, lean_object* v_a_1349_, lean_object* v_b_1350_, lean_object* v_c_1351_){
_start:
{
lean_object* v___x_1352_; 
v___x_1352_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg(v_upperBound_1345_, v_a_1346_, v_a_1349_, v_b_1350_);
return v___x_1352_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___boxed(lean_object* v_upperBound_1353_, lean_object* v_a_1354_, lean_object* v_inst_1355_, lean_object* v_R_1356_, lean_object* v_a_1357_, lean_object* v_b_1358_, lean_object* v_c_1359_){
_start:
{
lean_object* v_res_1360_; 
v_res_1360_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7(v_upperBound_1353_, v_a_1354_, v_inst_1355_, v_R_1356_, v_a_1357_, v_b_1358_, v_c_1359_);
lean_dec_ref(v_a_1354_);
lean_dec(v_upperBound_1353_);
return v_res_1360_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__9(lean_object* v_00_u03b2_1361_, lean_object* v_k_1362_, lean_object* v_v_1363_, lean_object* v_t_1364_, lean_object* v_hl_1365_){
_start:
{
lean_object* v___x_1366_; 
v___x_1366_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__9___redArg(v_k_1362_, v_v_1363_, v_t_1364_);
return v___x_1366_;
}
}
static uint32_t _init_l_Lean_Server_Ilean_formatVersion(void){
_start:
{
uint32_t v___x_1369_; 
v___x_1369_ = 7;
return v___x_1369_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_magic___closed__1(void){
_start:
{
lean_object* v___x_1371_; lean_object* v___x_1372_; 
v___x_1371_ = ((lean_object*)(l_Lean_Server_Ilean_magic___closed__0));
v___x_1372_ = lean_string_to_utf8(v___x_1371_);
return v___x_1372_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_magic(void){
_start:
{
lean_object* v___x_1373_; 
v___x_1373_ = lean_obj_once(&l_Lean_Server_Ilean_magic___closed__1, &l_Lean_Server_Ilean_magic___closed__1_once, _init_l_Lean_Server_Ilean_magic___closed__1);
return v___x_1373_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_headerSize(void){
_start:
{
lean_object* v___x_1374_; 
v___x_1374_ = lean_unsigned_to_nat(32u);
return v___x_1374_;
}
}
LEAN_EXPORT uint8_t l_Lean_Server_Ilean_instBEqHeader_beq(lean_object* v_x_1380_, lean_object* v_x_1381_){
_start:
{
uint32_t v_version_1382_; uint64_t v_contentHash_1383_; uint64_t v_bodySize_1384_; uint32_t v_version_1385_; uint64_t v_contentHash_1386_; uint64_t v_bodySize_1387_; uint8_t v___x_1388_; 
v_version_1382_ = lean_ctor_get_uint32(v_x_1380_, 16);
v_contentHash_1383_ = lean_ctor_get_uint64(v_x_1380_, 0);
v_bodySize_1384_ = lean_ctor_get_uint64(v_x_1380_, 8);
v_version_1385_ = lean_ctor_get_uint32(v_x_1381_, 16);
v_contentHash_1386_ = lean_ctor_get_uint64(v_x_1381_, 0);
v_bodySize_1387_ = lean_ctor_get_uint64(v_x_1381_, 8);
v___x_1388_ = lean_uint32_dec_eq(v_version_1382_, v_version_1385_);
if (v___x_1388_ == 0)
{
return v___x_1388_;
}
else
{
uint8_t v___x_1389_; 
v___x_1389_ = lean_uint64_dec_eq(v_contentHash_1383_, v_contentHash_1386_);
if (v___x_1389_ == 0)
{
return v___x_1389_;
}
else
{
uint8_t v___x_1390_; 
v___x_1390_ = lean_uint64_dec_eq(v_bodySize_1384_, v_bodySize_1387_);
return v___x_1390_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instBEqHeader_beq___boxed(lean_object* v_x_1391_, lean_object* v_x_1392_){
_start:
{
uint8_t v_res_1393_; lean_object* v_r_1394_; 
v_res_1393_ = l_Lean_Server_Ilean_instBEqHeader_beq(v_x_1391_, v_x_1392_);
lean_dec_ref(v_x_1392_);
lean_dec_ref(v_x_1391_);
v_r_1394_ = lean_box(v_res_1393_);
return v_r_1394_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Server_Ilean_instReprHeader_repr_spec__0(lean_object* v_a_1397_){
_start:
{
lean_object* v___x_1398_; 
v___x_1398_ = lean_nat_to_int(v_a_1397_);
return v___x_1398_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_1412_; lean_object* v___x_1413_; 
v___x_1412_ = lean_unsigned_to_nat(11u);
v___x_1413_ = lean_nat_to_int(v___x_1412_);
return v___x_1413_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__12(void){
_start:
{
lean_object* v___x_1420_; lean_object* v___x_1421_; 
v___x_1420_ = lean_unsigned_to_nat(15u);
v___x_1421_ = lean_nat_to_int(v___x_1420_);
return v___x_1421_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__15(void){
_start:
{
lean_object* v___x_1425_; lean_object* v___x_1426_; 
v___x_1425_ = lean_unsigned_to_nat(12u);
v___x_1426_ = lean_nat_to_int(v___x_1425_);
return v___x_1426_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__17(void){
_start:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; 
v___x_1428_ = ((lean_object*)(l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__0));
v___x_1429_ = lean_string_length(v___x_1428_);
return v___x_1429_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__18(void){
_start:
{
lean_object* v___x_1430_; lean_object* v___x_1431_; 
v___x_1430_ = lean_obj_once(&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__17, &l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__17_once, _init_l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__17);
v___x_1431_ = lean_nat_to_int(v___x_1430_);
return v___x_1431_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg(lean_object* v_x_1436_){
_start:
{
uint32_t v_version_1437_; uint64_t v_contentHash_1438_; uint64_t v_bodySize_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; uint8_t v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; 
v_version_1437_ = lean_ctor_get_uint32(v_x_1436_, 16);
v_contentHash_1438_ = lean_ctor_get_uint64(v_x_1436_, 0);
v_bodySize_1439_ = lean_ctor_get_uint64(v_x_1436_, 8);
v___x_1440_ = ((lean_object*)(l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__5));
v___x_1441_ = ((lean_object*)(l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__6));
v___x_1442_ = lean_obj_once(&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__7, &l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__7_once, _init_l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__7);
v___x_1443_ = lean_uint32_to_nat(v_version_1437_);
v___x_1444_ = l_Nat_reprFast(v___x_1443_);
v___x_1445_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1445_, 0, v___x_1444_);
v___x_1446_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1446_, 0, v___x_1442_);
lean_ctor_set(v___x_1446_, 1, v___x_1445_);
v___x_1447_ = 0;
v___x_1448_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1448_, 0, v___x_1446_);
lean_ctor_set_uint8(v___x_1448_, sizeof(void*)*1, v___x_1447_);
v___x_1449_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1449_, 0, v___x_1441_);
lean_ctor_set(v___x_1449_, 1, v___x_1448_);
v___x_1450_ = ((lean_object*)(l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__9));
v___x_1451_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1451_, 0, v___x_1449_);
lean_ctor_set(v___x_1451_, 1, v___x_1450_);
v___x_1452_ = lean_box(1);
v___x_1453_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1453_, 0, v___x_1451_);
lean_ctor_set(v___x_1453_, 1, v___x_1452_);
v___x_1454_ = ((lean_object*)(l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__11));
v___x_1455_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1455_, 0, v___x_1453_);
lean_ctor_set(v___x_1455_, 1, v___x_1454_);
v___x_1456_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1456_, 0, v___x_1455_);
lean_ctor_set(v___x_1456_, 1, v___x_1440_);
v___x_1457_ = lean_obj_once(&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__12, &l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__12_once, _init_l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__12);
v___x_1458_ = lean_uint64_to_nat(v_contentHash_1438_);
v___x_1459_ = l_Nat_reprFast(v___x_1458_);
v___x_1460_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1460_, 0, v___x_1459_);
v___x_1461_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1461_, 0, v___x_1457_);
lean_ctor_set(v___x_1461_, 1, v___x_1460_);
v___x_1462_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1462_, 0, v___x_1461_);
lean_ctor_set_uint8(v___x_1462_, sizeof(void*)*1, v___x_1447_);
v___x_1463_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1463_, 0, v___x_1456_);
lean_ctor_set(v___x_1463_, 1, v___x_1462_);
v___x_1464_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1464_, 0, v___x_1463_);
lean_ctor_set(v___x_1464_, 1, v___x_1450_);
v___x_1465_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1465_, 0, v___x_1464_);
lean_ctor_set(v___x_1465_, 1, v___x_1452_);
v___x_1466_ = ((lean_object*)(l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__14));
v___x_1467_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1467_, 0, v___x_1465_);
lean_ctor_set(v___x_1467_, 1, v___x_1466_);
v___x_1468_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1468_, 0, v___x_1467_);
lean_ctor_set(v___x_1468_, 1, v___x_1440_);
v___x_1469_ = lean_obj_once(&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__15, &l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__15_once, _init_l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__15);
v___x_1470_ = lean_uint64_to_nat(v_bodySize_1439_);
v___x_1471_ = l_Nat_reprFast(v___x_1470_);
v___x_1472_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1472_, 0, v___x_1471_);
v___x_1473_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1473_, 0, v___x_1469_);
lean_ctor_set(v___x_1473_, 1, v___x_1472_);
v___x_1474_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1474_, 0, v___x_1473_);
lean_ctor_set_uint8(v___x_1474_, sizeof(void*)*1, v___x_1447_);
v___x_1475_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1475_, 0, v___x_1468_);
lean_ctor_set(v___x_1475_, 1, v___x_1474_);
v___x_1476_ = lean_obj_once(&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__18, &l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__18_once, _init_l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__18);
v___x_1477_ = ((lean_object*)(l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__19));
v___x_1478_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1478_, 0, v___x_1477_);
lean_ctor_set(v___x_1478_, 1, v___x_1475_);
v___x_1479_ = ((lean_object*)(l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__20));
v___x_1480_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1480_, 0, v___x_1478_);
lean_ctor_set(v___x_1480_, 1, v___x_1479_);
v___x_1481_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1481_, 0, v___x_1476_);
lean_ctor_set(v___x_1481_, 1, v___x_1480_);
v___x_1482_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1482_, 0, v___x_1481_);
lean_ctor_set_uint8(v___x_1482_, sizeof(void*)*1, v___x_1447_);
return v___x_1482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___boxed(lean_object* v_x_1483_){
_start:
{
lean_object* v_res_1484_; 
v_res_1484_ = l_Lean_Server_Ilean_instReprHeader_repr___redArg(v_x_1483_);
lean_dec_ref(v_x_1483_);
return v_res_1484_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprHeader_repr(lean_object* v_x_1485_, lean_object* v_prec_1486_){
_start:
{
lean_object* v___x_1487_; 
v___x_1487_ = l_Lean_Server_Ilean_instReprHeader_repr___redArg(v_x_1485_);
return v___x_1487_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprHeader_repr___boxed(lean_object* v_x_1488_, lean_object* v_prec_1489_){
_start:
{
lean_object* v_res_1490_; 
v_res_1490_ = l_Lean_Server_Ilean_instReprHeader_repr(v_x_1488_, v_prec_1489_);
lean_dec(v_prec_1489_);
lean_dec_ref(v_x_1488_);
return v_res_1490_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_ctorIdx___impl(lean_object* v_x_1493_){
_start:
{
lean_object* v___x_1494_; 
v___x_1494_ = lean_obj_tag_nat(v_x_1493_);
return v___x_1494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_ctorIdx___impl___boxed(lean_object* v_x_1495_){
_start:
{
lean_object* v_res_1496_; 
v_res_1496_ = l_Lean_Server_Ilean_ReadError_ctorIdx___impl(v_x_1495_);
lean_dec(v_x_1495_);
return v_res_1496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_ctorElim___redArg(lean_object* v_t_1497_, lean_object* v_k_1498_){
_start:
{
switch(lean_obj_tag(v_t_1497_))
{
case 1:
{
uint32_t v_version_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; 
v_version_1499_ = lean_ctor_get_uint32(v_t_1497_, 0);
lean_dec_ref_known(v_t_1497_, 0);
v___x_1500_ = lean_box_uint32(v_version_1499_);
v___x_1501_ = lean_apply_1(v_k_1498_, v___x_1500_);
return v___x_1501_;
}
case 4:
{
lean_object* v_msg_1502_; lean_object* v___x_1503_; 
v_msg_1502_ = lean_ctor_get(v_t_1497_, 0);
lean_inc_ref(v_msg_1502_);
lean_dec_ref_known(v_t_1497_, 1);
v___x_1503_ = lean_apply_1(v_k_1498_, v_msg_1502_);
return v___x_1503_;
}
default: 
{
lean_dec(v_t_1497_);
return v_k_1498_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_ctorElim(lean_object* v_motive_1504_, lean_object* v_ctorIdx_1505_, lean_object* v_t_1506_, lean_object* v_h_1507_, lean_object* v_k_1508_){
_start:
{
lean_object* v___x_1509_; 
v___x_1509_ = l_Lean_Server_Ilean_ReadError_ctorElim___redArg(v_t_1506_, v_k_1508_);
return v___x_1509_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_ctorElim___boxed(lean_object* v_motive_1510_, lean_object* v_ctorIdx_1511_, lean_object* v_t_1512_, lean_object* v_h_1513_, lean_object* v_k_1514_){
_start:
{
lean_object* v_res_1515_; 
v_res_1515_ = l_Lean_Server_Ilean_ReadError_ctorElim(v_motive_1510_, v_ctorIdx_1511_, v_t_1512_, v_h_1513_, v_k_1514_);
lean_dec(v_ctorIdx_1511_);
return v_res_1515_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_badMagic_elim___redArg(lean_object* v_t_1516_, lean_object* v_badMagic_1517_){
_start:
{
lean_object* v___x_1518_; 
v___x_1518_ = l_Lean_Server_Ilean_ReadError_ctorElim___redArg(v_t_1516_, v_badMagic_1517_);
return v___x_1518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_badMagic_elim(lean_object* v_motive_1519_, lean_object* v_t_1520_, lean_object* v_h_1521_, lean_object* v_badMagic_1522_){
_start:
{
lean_object* v___x_1523_; 
v___x_1523_ = l_Lean_Server_Ilean_ReadError_ctorElim___redArg(v_t_1520_, v_badMagic_1522_);
return v___x_1523_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_badVersion_elim___redArg(lean_object* v_t_1524_, lean_object* v_badVersion_1525_){
_start:
{
lean_object* v___x_1526_; 
v___x_1526_ = l_Lean_Server_Ilean_ReadError_ctorElim___redArg(v_t_1524_, v_badVersion_1525_);
return v___x_1526_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_badVersion_elim(lean_object* v_motive_1527_, lean_object* v_t_1528_, lean_object* v_h_1529_, lean_object* v_badVersion_1530_){
_start:
{
lean_object* v___x_1531_; 
v___x_1531_ = l_Lean_Server_Ilean_ReadError_ctorElim___redArg(v_t_1528_, v_badVersion_1530_);
return v___x_1531_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_truncated_elim___redArg(lean_object* v_t_1532_, lean_object* v_truncated_1533_){
_start:
{
lean_object* v___x_1534_; 
v___x_1534_ = l_Lean_Server_Ilean_ReadError_ctorElim___redArg(v_t_1532_, v_truncated_1533_);
return v___x_1534_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_truncated_elim(lean_object* v_motive_1535_, lean_object* v_t_1536_, lean_object* v_h_1537_, lean_object* v_truncated_1538_){
_start:
{
lean_object* v___x_1539_; 
v___x_1539_ = l_Lean_Server_Ilean_ReadError_ctorElim___redArg(v_t_1536_, v_truncated_1538_);
return v___x_1539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_hashMismatch_elim___redArg(lean_object* v_t_1540_, lean_object* v_hashMismatch_1541_){
_start:
{
lean_object* v___x_1542_; 
v___x_1542_ = l_Lean_Server_Ilean_ReadError_ctorElim___redArg(v_t_1540_, v_hashMismatch_1541_);
return v___x_1542_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_hashMismatch_elim(lean_object* v_motive_1543_, lean_object* v_t_1544_, lean_object* v_h_1545_, lean_object* v_hashMismatch_1546_){
_start:
{
lean_object* v___x_1547_; 
v___x_1547_ = l_Lean_Server_Ilean_ReadError_ctorElim___redArg(v_t_1544_, v_hashMismatch_1546_);
return v___x_1547_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_malformed_elim___redArg(lean_object* v_t_1548_, lean_object* v_malformed_1549_){
_start:
{
lean_object* v___x_1550_; 
v___x_1550_ = l_Lean_Server_Ilean_ReadError_ctorElim___redArg(v_t_1548_, v_malformed_1549_);
return v___x_1550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_malformed_elim(lean_object* v_motive_1551_, lean_object* v_t_1552_, lean_object* v_h_1553_, lean_object* v_malformed_1554_){
_start:
{
lean_object* v___x_1555_; 
v___x_1555_ = l_Lean_Server_Ilean_ReadError_ctorElim___redArg(v_t_1552_, v_malformed_1554_);
return v___x_1555_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_instInhabitedReadError_default(void){
_start:
{
lean_object* v___x_1556_; 
v___x_1556_ = lean_box(0);
return v___x_1556_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_instInhabitedReadError(void){
_start:
{
lean_object* v___x_1557_; 
v___x_1557_ = lean_box(0);
return v___x_1557_;
}
}
LEAN_EXPORT uint8_t l_Lean_Server_Ilean_instBEqReadError_beq(lean_object* v_x_1558_, lean_object* v_x_1559_){
_start:
{
switch(lean_obj_tag(v_x_1558_))
{
case 0:
{
if (lean_obj_tag(v_x_1559_) == 0)
{
uint8_t v___x_1560_; 
v___x_1560_ = 1;
return v___x_1560_;
}
else
{
uint8_t v___x_1561_; 
v___x_1561_ = 0;
return v___x_1561_;
}
}
case 1:
{
if (lean_obj_tag(v_x_1559_) == 1)
{
uint32_t v_version_1562_; uint32_t v_version_1563_; uint8_t v___x_1564_; 
v_version_1562_ = lean_ctor_get_uint32(v_x_1558_, 0);
v_version_1563_ = lean_ctor_get_uint32(v_x_1559_, 0);
v___x_1564_ = lean_uint32_dec_eq(v_version_1562_, v_version_1563_);
return v___x_1564_;
}
else
{
uint8_t v___x_1565_; 
v___x_1565_ = 0;
return v___x_1565_;
}
}
case 2:
{
if (lean_obj_tag(v_x_1559_) == 2)
{
uint8_t v___x_1566_; 
v___x_1566_ = 1;
return v___x_1566_;
}
else
{
uint8_t v___x_1567_; 
v___x_1567_ = 0;
return v___x_1567_;
}
}
case 3:
{
if (lean_obj_tag(v_x_1559_) == 3)
{
uint8_t v___x_1568_; 
v___x_1568_ = 1;
return v___x_1568_;
}
else
{
uint8_t v___x_1569_; 
v___x_1569_ = 0;
return v___x_1569_;
}
}
default: 
{
if (lean_obj_tag(v_x_1559_) == 4)
{
lean_object* v_msg_1570_; lean_object* v_msg_1571_; uint8_t v___x_1572_; 
v_msg_1570_ = lean_ctor_get(v_x_1558_, 0);
v_msg_1571_ = lean_ctor_get(v_x_1559_, 0);
v___x_1572_ = lean_string_dec_eq(v_msg_1570_, v_msg_1571_);
return v___x_1572_;
}
else
{
uint8_t v___x_1573_; 
v___x_1573_ = 0;
return v___x_1573_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instBEqReadError_beq___boxed(lean_object* v_x_1574_, lean_object* v_x_1575_){
_start:
{
uint8_t v_res_1576_; lean_object* v_r_1577_; 
v_res_1576_ = l_Lean_Server_Ilean_instBEqReadError_beq(v_x_1574_, v_x_1575_);
lean_dec(v_x_1575_);
lean_dec(v_x_1574_);
v_r_1577_ = lean_box(v_res_1576_);
return v_r_1577_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__6(void){
_start:
{
lean_object* v___x_1589_; lean_object* v___x_1590_; 
v___x_1589_ = lean_unsigned_to_nat(2u);
v___x_1590_ = lean_nat_to_int(v___x_1589_);
return v___x_1590_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__7(void){
_start:
{
lean_object* v___x_1591_; lean_object* v___x_1592_; 
v___x_1591_ = lean_unsigned_to_nat(1u);
v___x_1592_ = lean_nat_to_int(v___x_1591_);
return v___x_1592_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprReadError_repr(lean_object* v_x_1605_, lean_object* v_prec_1606_){
_start:
{
lean_object* v___y_1608_; lean_object* v___y_1615_; lean_object* v___y_1622_; 
switch(lean_obj_tag(v_x_1605_))
{
case 0:
{
lean_object* v___x_1628_; uint8_t v___x_1629_; 
v___x_1628_ = lean_unsigned_to_nat(1024u);
v___x_1629_ = lean_nat_dec_le(v___x_1628_, v_prec_1606_);
if (v___x_1629_ == 0)
{
lean_object* v___x_1630_; 
v___x_1630_ = lean_obj_once(&l_Lean_Server_Ilean_instReprReadError_repr___closed__6, &l_Lean_Server_Ilean_instReprReadError_repr___closed__6_once, _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__6);
v___y_1622_ = v___x_1630_;
goto v___jp_1621_;
}
else
{
lean_object* v___x_1631_; 
v___x_1631_ = lean_obj_once(&l_Lean_Server_Ilean_instReprReadError_repr___closed__7, &l_Lean_Server_Ilean_instReprReadError_repr___closed__7_once, _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__7);
v___y_1622_ = v___x_1631_;
goto v___jp_1621_;
}
}
case 1:
{
uint32_t v_version_1632_; lean_object* v___y_1634_; lean_object* v___x_1644_; uint8_t v___x_1645_; 
v_version_1632_ = lean_ctor_get_uint32(v_x_1605_, 0);
lean_dec_ref_known(v_x_1605_, 0);
v___x_1644_ = lean_unsigned_to_nat(1024u);
v___x_1645_ = lean_nat_dec_le(v___x_1644_, v_prec_1606_);
if (v___x_1645_ == 0)
{
lean_object* v___x_1646_; 
v___x_1646_ = lean_obj_once(&l_Lean_Server_Ilean_instReprReadError_repr___closed__6, &l_Lean_Server_Ilean_instReprReadError_repr___closed__6_once, _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__6);
v___y_1634_ = v___x_1646_;
goto v___jp_1633_;
}
else
{
lean_object* v___x_1647_; 
v___x_1647_ = lean_obj_once(&l_Lean_Server_Ilean_instReprReadError_repr___closed__7, &l_Lean_Server_Ilean_instReprReadError_repr___closed__7_once, _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__7);
v___y_1634_ = v___x_1647_;
goto v___jp_1633_;
}
v___jp_1633_:
{
lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; uint8_t v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; 
v___x_1635_ = ((lean_object*)(l_Lean_Server_Ilean_instReprReadError_repr___closed__10));
v___x_1636_ = lean_uint32_to_nat(v_version_1632_);
v___x_1637_ = l_Nat_reprFast(v___x_1636_);
v___x_1638_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1638_, 0, v___x_1637_);
v___x_1639_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1639_, 0, v___x_1635_);
lean_ctor_set(v___x_1639_, 1, v___x_1638_);
lean_inc(v___y_1634_);
v___x_1640_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1640_, 0, v___y_1634_);
lean_ctor_set(v___x_1640_, 1, v___x_1639_);
v___x_1641_ = 0;
v___x_1642_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1642_, 0, v___x_1640_);
lean_ctor_set_uint8(v___x_1642_, sizeof(void*)*1, v___x_1641_);
v___x_1643_ = l_Repr_addAppParen(v___x_1642_, v_prec_1606_);
return v___x_1643_;
}
}
case 2:
{
lean_object* v___x_1648_; uint8_t v___x_1649_; 
v___x_1648_ = lean_unsigned_to_nat(1024u);
v___x_1649_ = lean_nat_dec_le(v___x_1648_, v_prec_1606_);
if (v___x_1649_ == 0)
{
lean_object* v___x_1650_; 
v___x_1650_ = lean_obj_once(&l_Lean_Server_Ilean_instReprReadError_repr___closed__6, &l_Lean_Server_Ilean_instReprReadError_repr___closed__6_once, _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__6);
v___y_1615_ = v___x_1650_;
goto v___jp_1614_;
}
else
{
lean_object* v___x_1651_; 
v___x_1651_ = lean_obj_once(&l_Lean_Server_Ilean_instReprReadError_repr___closed__7, &l_Lean_Server_Ilean_instReprReadError_repr___closed__7_once, _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__7);
v___y_1615_ = v___x_1651_;
goto v___jp_1614_;
}
}
case 3:
{
lean_object* v___x_1652_; uint8_t v___x_1653_; 
v___x_1652_ = lean_unsigned_to_nat(1024u);
v___x_1653_ = lean_nat_dec_le(v___x_1652_, v_prec_1606_);
if (v___x_1653_ == 0)
{
lean_object* v___x_1654_; 
v___x_1654_ = lean_obj_once(&l_Lean_Server_Ilean_instReprReadError_repr___closed__6, &l_Lean_Server_Ilean_instReprReadError_repr___closed__6_once, _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__6);
v___y_1608_ = v___x_1654_;
goto v___jp_1607_;
}
else
{
lean_object* v___x_1655_; 
v___x_1655_ = lean_obj_once(&l_Lean_Server_Ilean_instReprReadError_repr___closed__7, &l_Lean_Server_Ilean_instReprReadError_repr___closed__7_once, _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__7);
v___y_1608_ = v___x_1655_;
goto v___jp_1607_;
}
}
default: 
{
lean_object* v_msg_1656_; lean_object* v___x_1658_; uint8_t v_isShared_1659_; uint8_t v_isSharedCheck_1676_; 
v_msg_1656_ = lean_ctor_get(v_x_1605_, 0);
v_isSharedCheck_1676_ = !lean_is_exclusive(v_x_1605_);
if (v_isSharedCheck_1676_ == 0)
{
v___x_1658_ = v_x_1605_;
v_isShared_1659_ = v_isSharedCheck_1676_;
goto v_resetjp_1657_;
}
else
{
lean_inc(v_msg_1656_);
lean_dec(v_x_1605_);
v___x_1658_ = lean_box(0);
v_isShared_1659_ = v_isSharedCheck_1676_;
goto v_resetjp_1657_;
}
v_resetjp_1657_:
{
lean_object* v___y_1661_; lean_object* v___x_1672_; uint8_t v___x_1673_; 
v___x_1672_ = lean_unsigned_to_nat(1024u);
v___x_1673_ = lean_nat_dec_le(v___x_1672_, v_prec_1606_);
if (v___x_1673_ == 0)
{
lean_object* v___x_1674_; 
v___x_1674_ = lean_obj_once(&l_Lean_Server_Ilean_instReprReadError_repr___closed__6, &l_Lean_Server_Ilean_instReprReadError_repr___closed__6_once, _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__6);
v___y_1661_ = v___x_1674_;
goto v___jp_1660_;
}
else
{
lean_object* v___x_1675_; 
v___x_1675_ = lean_obj_once(&l_Lean_Server_Ilean_instReprReadError_repr___closed__7, &l_Lean_Server_Ilean_instReprReadError_repr___closed__7_once, _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__7);
v___y_1661_ = v___x_1675_;
goto v___jp_1660_;
}
v___jp_1660_:
{
lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1665_; 
v___x_1662_ = ((lean_object*)(l_Lean_Server_Ilean_instReprReadError_repr___closed__13));
v___x_1663_ = l_String_quote(v_msg_1656_);
if (v_isShared_1659_ == 0)
{
lean_ctor_set_tag(v___x_1658_, 3);
lean_ctor_set(v___x_1658_, 0, v___x_1663_);
v___x_1665_ = v___x_1658_;
goto v_reusejp_1664_;
}
else
{
lean_object* v_reuseFailAlloc_1671_; 
v_reuseFailAlloc_1671_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1671_, 0, v___x_1663_);
v___x_1665_ = v_reuseFailAlloc_1671_;
goto v_reusejp_1664_;
}
v_reusejp_1664_:
{
lean_object* v___x_1666_; lean_object* v___x_1667_; uint8_t v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; 
v___x_1666_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1666_, 0, v___x_1662_);
lean_ctor_set(v___x_1666_, 1, v___x_1665_);
lean_inc(v___y_1661_);
v___x_1667_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1667_, 0, v___y_1661_);
lean_ctor_set(v___x_1667_, 1, v___x_1666_);
v___x_1668_ = 0;
v___x_1669_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1669_, 0, v___x_1667_);
lean_ctor_set_uint8(v___x_1669_, sizeof(void*)*1, v___x_1668_);
v___x_1670_ = l_Repr_addAppParen(v___x_1669_, v_prec_1606_);
return v___x_1670_;
}
}
}
}
}
v___jp_1607_:
{
lean_object* v___x_1609_; lean_object* v___x_1610_; uint8_t v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; 
v___x_1609_ = ((lean_object*)(l_Lean_Server_Ilean_instReprReadError_repr___closed__1));
lean_inc(v___y_1608_);
v___x_1610_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1610_, 0, v___y_1608_);
lean_ctor_set(v___x_1610_, 1, v___x_1609_);
v___x_1611_ = 0;
v___x_1612_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1612_, 0, v___x_1610_);
lean_ctor_set_uint8(v___x_1612_, sizeof(void*)*1, v___x_1611_);
v___x_1613_ = l_Repr_addAppParen(v___x_1612_, v_prec_1606_);
return v___x_1613_;
}
v___jp_1614_:
{
lean_object* v___x_1616_; lean_object* v___x_1617_; uint8_t v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; 
v___x_1616_ = ((lean_object*)(l_Lean_Server_Ilean_instReprReadError_repr___closed__3));
lean_inc(v___y_1615_);
v___x_1617_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1617_, 0, v___y_1615_);
lean_ctor_set(v___x_1617_, 1, v___x_1616_);
v___x_1618_ = 0;
v___x_1619_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1619_, 0, v___x_1617_);
lean_ctor_set_uint8(v___x_1619_, sizeof(void*)*1, v___x_1618_);
v___x_1620_ = l_Repr_addAppParen(v___x_1619_, v_prec_1606_);
return v___x_1620_;
}
v___jp_1621_:
{
lean_object* v___x_1623_; lean_object* v___x_1624_; uint8_t v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; 
v___x_1623_ = ((lean_object*)(l_Lean_Server_Ilean_instReprReadError_repr___closed__5));
lean_inc(v___y_1622_);
v___x_1624_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1624_, 0, v___y_1622_);
lean_ctor_set(v___x_1624_, 1, v___x_1623_);
v___x_1625_ = 0;
v___x_1626_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1626_, 0, v___x_1624_);
lean_ctor_set_uint8(v___x_1626_, sizeof(void*)*1, v___x_1625_);
v___x_1627_ = l_Repr_addAppParen(v___x_1626_, v_prec_1606_);
return v___x_1627_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprReadError_repr___boxed(lean_object* v_x_1677_, lean_object* v_prec_1678_){
_start:
{
lean_object* v_res_1679_; 
v_res_1679_ = l_Lean_Server_Ilean_instReprReadError_repr(v_x_1677_, v_prec_1678_);
lean_dec(v_prec_1678_);
return v_res_1679_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0(lean_object* v_x_1690_){
_start:
{
switch(lean_obj_tag(v_x_1690_))
{
case 0:
{
lean_object* v___x_1691_; 
v___x_1691_ = ((lean_object*)(l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__0));
return v___x_1691_;
}
case 1:
{
uint32_t v_version_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; 
v_version_1692_ = lean_ctor_get_uint32(v_x_1690_, 0);
v___x_1693_ = ((lean_object*)(l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__1));
v___x_1694_ = lean_uint32_to_nat(v_version_1692_);
v___x_1695_ = l_Nat_reprFast(v___x_1694_);
v___x_1696_ = lean_string_append(v___x_1693_, v___x_1695_);
lean_dec_ref(v___x_1695_);
v___x_1697_ = ((lean_object*)(l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__2));
v___x_1698_ = lean_string_append(v___x_1696_, v___x_1697_);
v___x_1699_ = ((lean_object*)(l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__3));
v___x_1700_ = lean_string_append(v___x_1698_, v___x_1699_);
v___x_1701_ = ((lean_object*)(l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__4));
v___x_1702_ = lean_string_append(v___x_1700_, v___x_1701_);
return v___x_1702_;
}
case 2:
{
lean_object* v___x_1703_; 
v___x_1703_ = ((lean_object*)(l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__5));
return v___x_1703_;
}
case 3:
{
lean_object* v___x_1704_; 
v___x_1704_ = ((lean_object*)(l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__6));
return v___x_1704_;
}
default: 
{
lean_object* v_msg_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; 
v_msg_1705_ = lean_ctor_get(v_x_1690_, 0);
v___x_1706_ = ((lean_object*)(l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__7));
v___x_1707_ = lean_string_append(v___x_1706_, v_msg_1705_);
return v___x_1707_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0___boxed(lean_object* v_x_1708_){
_start:
{
lean_object* v_res_1709_; 
v_res_1709_ = l_Lean_Server_Ilean_instToStringReadError___lam__0(v_x_1708_);
lean_dec(v_x_1708_);
return v_res_1709_;
}
}
LEAN_EXPORT uint32_t l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_clampU32(lean_object* v_n_1712_){
_start:
{
lean_object* v___x_1713_; uint8_t v___x_1714_; 
v___x_1713_ = lean_unsigned_to_nat(4294967295u);
v___x_1714_ = lean_nat_dec_lt(v_n_1712_, v___x_1713_);
lean_dec(v___x_1713_);
if (v___x_1714_ == 0)
{
uint32_t v___x_1715_; 
v___x_1715_ = 4294967295;
return v___x_1715_;
}
else
{
uint32_t v___x_1716_; 
v___x_1716_ = lean_uint32_of_nat(v_n_1712_);
return v___x_1716_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_clampU32___boxed(lean_object* v_n_1717_){
_start:
{
uint32_t v_res_1718_; lean_object* v_r_1719_; 
v_res_1718_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_clampU32(v_n_1717_);
lean_dec(v_n_1717_);
v_r_1719_ = lean_box_uint32(v_res_1718_);
return v_r_1719_;
}
}
static uint32_t _init_l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_noString(void){
_start:
{
uint32_t v___x_1720_; 
v___x_1720_ = 4294967295;
return v___x_1720_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0_spec__0___redArg(lean_object* v_a_1721_, lean_object* v_x_1722_){
_start:
{
if (lean_obj_tag(v_x_1722_) == 0)
{
lean_object* v___x_1723_; 
v___x_1723_ = lean_box(0);
return v___x_1723_;
}
else
{
lean_object* v_key_1724_; lean_object* v_value_1725_; lean_object* v_tail_1726_; uint8_t v___x_1727_; 
v_key_1724_ = lean_ctor_get(v_x_1722_, 0);
v_value_1725_ = lean_ctor_get(v_x_1722_, 1);
v_tail_1726_ = lean_ctor_get(v_x_1722_, 2);
v___x_1727_ = lean_string_dec_eq(v_key_1724_, v_a_1721_);
if (v___x_1727_ == 0)
{
v_x_1722_ = v_tail_1726_;
goto _start;
}
else
{
lean_object* v___x_1729_; 
lean_inc(v_value_1725_);
v___x_1729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1729_, 0, v_value_1725_);
return v___x_1729_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0_spec__0___redArg___boxed(lean_object* v_a_1730_, lean_object* v_x_1731_){
_start:
{
lean_object* v_res_1732_; 
v_res_1732_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0_spec__0___redArg(v_a_1730_, v_x_1731_);
lean_dec(v_x_1731_);
lean_dec_ref(v_a_1730_);
return v_res_1732_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0___redArg(lean_object* v_m_1733_, lean_object* v_a_1734_){
_start:
{
lean_object* v_buckets_1735_; lean_object* v___x_1736_; uint64_t v___x_1737_; uint64_t v___x_1738_; uint64_t v___x_1739_; uint64_t v_fold_1740_; uint64_t v___x_1741_; uint64_t v___x_1742_; uint64_t v___x_1743_; size_t v___x_1744_; size_t v___x_1745_; size_t v___x_1746_; size_t v___x_1747_; size_t v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; 
v_buckets_1735_ = lean_ctor_get(v_m_1733_, 1);
v___x_1736_ = lean_array_get_size(v_buckets_1735_);
v___x_1737_ = lean_string_hash(v_a_1734_);
v___x_1738_ = 32ULL;
v___x_1739_ = lean_uint64_shift_right(v___x_1737_, v___x_1738_);
v_fold_1740_ = lean_uint64_xor(v___x_1737_, v___x_1739_);
v___x_1741_ = 16ULL;
v___x_1742_ = lean_uint64_shift_right(v_fold_1740_, v___x_1741_);
v___x_1743_ = lean_uint64_xor(v_fold_1740_, v___x_1742_);
v___x_1744_ = lean_uint64_to_usize(v___x_1743_);
v___x_1745_ = lean_usize_of_nat(v___x_1736_);
v___x_1746_ = ((size_t)1ULL);
v___x_1747_ = lean_usize_sub(v___x_1745_, v___x_1746_);
v___x_1748_ = lean_usize_land(v___x_1744_, v___x_1747_);
v___x_1749_ = lean_array_uget_borrowed(v_buckets_1735_, v___x_1748_);
v___x_1750_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0_spec__0___redArg(v_a_1734_, v___x_1749_);
return v___x_1750_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0___redArg___boxed(lean_object* v_m_1751_, lean_object* v_a_1752_){
_start:
{
lean_object* v_res_1753_; 
v_res_1753_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0___redArg(v_m_1751_, v_a_1752_);
lean_dec_ref(v_a_1752_);
lean_dec_ref(v_m_1751_);
return v_res_1753_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__4___redArg(lean_object* v_a_1754_, lean_object* v_b_1755_, lean_object* v_x_1756_){
_start:
{
if (lean_obj_tag(v_x_1756_) == 0)
{
lean_dec(v_b_1755_);
lean_dec_ref(v_a_1754_);
return v_x_1756_;
}
else
{
lean_object* v_key_1757_; lean_object* v_value_1758_; lean_object* v_tail_1759_; lean_object* v___x_1761_; uint8_t v_isShared_1762_; uint8_t v_isSharedCheck_1771_; 
v_key_1757_ = lean_ctor_get(v_x_1756_, 0);
v_value_1758_ = lean_ctor_get(v_x_1756_, 1);
v_tail_1759_ = lean_ctor_get(v_x_1756_, 2);
v_isSharedCheck_1771_ = !lean_is_exclusive(v_x_1756_);
if (v_isSharedCheck_1771_ == 0)
{
v___x_1761_ = v_x_1756_;
v_isShared_1762_ = v_isSharedCheck_1771_;
goto v_resetjp_1760_;
}
else
{
lean_inc(v_tail_1759_);
lean_inc(v_value_1758_);
lean_inc(v_key_1757_);
lean_dec(v_x_1756_);
v___x_1761_ = lean_box(0);
v_isShared_1762_ = v_isSharedCheck_1771_;
goto v_resetjp_1760_;
}
v_resetjp_1760_:
{
uint8_t v___x_1763_; 
v___x_1763_ = lean_string_dec_eq(v_key_1757_, v_a_1754_);
if (v___x_1763_ == 0)
{
lean_object* v___x_1764_; lean_object* v___x_1766_; 
v___x_1764_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__4___redArg(v_a_1754_, v_b_1755_, v_tail_1759_);
if (v_isShared_1762_ == 0)
{
lean_ctor_set(v___x_1761_, 2, v___x_1764_);
v___x_1766_ = v___x_1761_;
goto v_reusejp_1765_;
}
else
{
lean_object* v_reuseFailAlloc_1767_; 
v_reuseFailAlloc_1767_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1767_, 0, v_key_1757_);
lean_ctor_set(v_reuseFailAlloc_1767_, 1, v_value_1758_);
lean_ctor_set(v_reuseFailAlloc_1767_, 2, v___x_1764_);
v___x_1766_ = v_reuseFailAlloc_1767_;
goto v_reusejp_1765_;
}
v_reusejp_1765_:
{
return v___x_1766_;
}
}
else
{
lean_object* v___x_1769_; 
lean_dec(v_value_1758_);
lean_dec(v_key_1757_);
if (v_isShared_1762_ == 0)
{
lean_ctor_set(v___x_1761_, 1, v_b_1755_);
lean_ctor_set(v___x_1761_, 0, v_a_1754_);
v___x_1769_ = v___x_1761_;
goto v_reusejp_1768_;
}
else
{
lean_object* v_reuseFailAlloc_1770_; 
v_reuseFailAlloc_1770_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1770_, 0, v_a_1754_);
lean_ctor_set(v_reuseFailAlloc_1770_, 1, v_b_1755_);
lean_ctor_set(v_reuseFailAlloc_1770_, 2, v_tail_1759_);
v___x_1769_ = v_reuseFailAlloc_1770_;
goto v_reusejp_1768_;
}
v_reusejp_1768_:
{
return v___x_1769_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_x_1772_, lean_object* v_x_1773_){
_start:
{
if (lean_obj_tag(v_x_1773_) == 0)
{
return v_x_1772_;
}
else
{
lean_object* v_key_1774_; lean_object* v_value_1775_; lean_object* v_tail_1776_; lean_object* v___x_1778_; uint8_t v_isShared_1779_; uint8_t v_isSharedCheck_1799_; 
v_key_1774_ = lean_ctor_get(v_x_1773_, 0);
v_value_1775_ = lean_ctor_get(v_x_1773_, 1);
v_tail_1776_ = lean_ctor_get(v_x_1773_, 2);
v_isSharedCheck_1799_ = !lean_is_exclusive(v_x_1773_);
if (v_isSharedCheck_1799_ == 0)
{
v___x_1778_ = v_x_1773_;
v_isShared_1779_ = v_isSharedCheck_1799_;
goto v_resetjp_1777_;
}
else
{
lean_inc(v_tail_1776_);
lean_inc(v_value_1775_);
lean_inc(v_key_1774_);
lean_dec(v_x_1773_);
v___x_1778_ = lean_box(0);
v_isShared_1779_ = v_isSharedCheck_1799_;
goto v_resetjp_1777_;
}
v_resetjp_1777_:
{
lean_object* v___x_1780_; uint64_t v___x_1781_; uint64_t v___x_1782_; uint64_t v___x_1783_; uint64_t v_fold_1784_; uint64_t v___x_1785_; uint64_t v___x_1786_; uint64_t v___x_1787_; size_t v___x_1788_; size_t v___x_1789_; size_t v___x_1790_; size_t v___x_1791_; size_t v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1795_; 
v___x_1780_ = lean_array_get_size(v_x_1772_);
v___x_1781_ = lean_string_hash(v_key_1774_);
v___x_1782_ = 32ULL;
v___x_1783_ = lean_uint64_shift_right(v___x_1781_, v___x_1782_);
v_fold_1784_ = lean_uint64_xor(v___x_1781_, v___x_1783_);
v___x_1785_ = 16ULL;
v___x_1786_ = lean_uint64_shift_right(v_fold_1784_, v___x_1785_);
v___x_1787_ = lean_uint64_xor(v_fold_1784_, v___x_1786_);
v___x_1788_ = lean_uint64_to_usize(v___x_1787_);
v___x_1789_ = lean_usize_of_nat(v___x_1780_);
v___x_1790_ = ((size_t)1ULL);
v___x_1791_ = lean_usize_sub(v___x_1789_, v___x_1790_);
v___x_1792_ = lean_usize_land(v___x_1788_, v___x_1791_);
v___x_1793_ = lean_array_uget_borrowed(v_x_1772_, v___x_1792_);
lean_inc(v___x_1793_);
if (v_isShared_1779_ == 0)
{
lean_ctor_set(v___x_1778_, 2, v___x_1793_);
v___x_1795_ = v___x_1778_;
goto v_reusejp_1794_;
}
else
{
lean_object* v_reuseFailAlloc_1798_; 
v_reuseFailAlloc_1798_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1798_, 0, v_key_1774_);
lean_ctor_set(v_reuseFailAlloc_1798_, 1, v_value_1775_);
lean_ctor_set(v_reuseFailAlloc_1798_, 2, v___x_1793_);
v___x_1795_ = v_reuseFailAlloc_1798_;
goto v_reusejp_1794_;
}
v_reusejp_1794_:
{
lean_object* v___x_1796_; 
v___x_1796_ = lean_array_uset(v_x_1772_, v___x_1792_, v___x_1795_);
v_x_1772_ = v___x_1796_;
v_x_1773_ = v_tail_1776_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__3_spec__4___redArg(lean_object* v_i_1800_, lean_object* v_source_1801_, lean_object* v_target_1802_){
_start:
{
lean_object* v___x_1803_; uint8_t v___x_1804_; 
v___x_1803_ = lean_array_get_size(v_source_1801_);
v___x_1804_ = lean_nat_dec_lt(v_i_1800_, v___x_1803_);
if (v___x_1804_ == 0)
{
lean_dec_ref(v_source_1801_);
lean_dec(v_i_1800_);
return v_target_1802_;
}
else
{
lean_object* v_es_1805_; lean_object* v___x_1806_; lean_object* v_source_1807_; lean_object* v_target_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; 
v_es_1805_ = lean_array_fget(v_source_1801_, v_i_1800_);
v___x_1806_ = lean_box(0);
v_source_1807_ = lean_array_fset(v_source_1801_, v_i_1800_, v___x_1806_);
v_target_1808_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__3_spec__4_spec__5___redArg(v_target_1802_, v_es_1805_);
v___x_1809_ = lean_unsigned_to_nat(1u);
v___x_1810_ = lean_nat_add(v_i_1800_, v___x_1809_);
lean_dec(v_i_1800_);
v_i_1800_ = v___x_1810_;
v_source_1801_ = v_source_1807_;
v_target_1802_ = v_target_1808_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__3___redArg(lean_object* v_data_1812_){
_start:
{
lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v_nbuckets_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; 
v___x_1813_ = lean_array_get_size(v_data_1812_);
v___x_1814_ = lean_unsigned_to_nat(2u);
v_nbuckets_1815_ = lean_nat_mul(v___x_1813_, v___x_1814_);
v___x_1816_ = lean_unsigned_to_nat(0u);
v___x_1817_ = lean_box(0);
v___x_1818_ = lean_mk_array(v_nbuckets_1815_, v___x_1817_);
v___x_1819_ = lean_array_propagate_mark(v_data_1812_, v___x_1818_);
v___x_1820_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__3_spec__4___redArg(v___x_1816_, v_data_1812_, v___x_1819_);
return v___x_1820_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__2___redArg(lean_object* v_a_1821_, lean_object* v_x_1822_){
_start:
{
if (lean_obj_tag(v_x_1822_) == 0)
{
uint8_t v___x_1823_; 
v___x_1823_ = 0;
return v___x_1823_;
}
else
{
lean_object* v_key_1824_; lean_object* v_tail_1825_; uint8_t v___x_1826_; 
v_key_1824_ = lean_ctor_get(v_x_1822_, 0);
v_tail_1825_ = lean_ctor_get(v_x_1822_, 2);
v___x_1826_ = lean_string_dec_eq(v_key_1824_, v_a_1821_);
if (v___x_1826_ == 0)
{
v_x_1822_ = v_tail_1825_;
goto _start;
}
else
{
return v___x_1826_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__2___redArg___boxed(lean_object* v_a_1828_, lean_object* v_x_1829_){
_start:
{
uint8_t v_res_1830_; lean_object* v_r_1831_; 
v_res_1830_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__2___redArg(v_a_1828_, v_x_1829_);
lean_dec(v_x_1829_);
lean_dec_ref(v_a_1828_);
v_r_1831_ = lean_box(v_res_1830_);
return v_r_1831_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1___redArg(lean_object* v_m_1832_, lean_object* v_a_1833_, lean_object* v_b_1834_){
_start:
{
lean_object* v_size_1835_; lean_object* v_buckets_1836_; lean_object* v___x_1838_; uint8_t v_isShared_1839_; uint8_t v_isSharedCheck_1879_; 
v_size_1835_ = lean_ctor_get(v_m_1832_, 0);
v_buckets_1836_ = lean_ctor_get(v_m_1832_, 1);
v_isSharedCheck_1879_ = !lean_is_exclusive(v_m_1832_);
if (v_isSharedCheck_1879_ == 0)
{
v___x_1838_ = v_m_1832_;
v_isShared_1839_ = v_isSharedCheck_1879_;
goto v_resetjp_1837_;
}
else
{
lean_inc(v_buckets_1836_);
lean_inc(v_size_1835_);
lean_dec(v_m_1832_);
v___x_1838_ = lean_box(0);
v_isShared_1839_ = v_isSharedCheck_1879_;
goto v_resetjp_1837_;
}
v_resetjp_1837_:
{
lean_object* v___x_1840_; uint64_t v___x_1841_; uint64_t v___x_1842_; uint64_t v___x_1843_; uint64_t v_fold_1844_; uint64_t v___x_1845_; uint64_t v___x_1846_; uint64_t v___x_1847_; size_t v___x_1848_; size_t v___x_1849_; size_t v___x_1850_; size_t v___x_1851_; size_t v___x_1852_; lean_object* v_bkt_1853_; uint8_t v___x_1854_; 
v___x_1840_ = lean_array_get_size(v_buckets_1836_);
v___x_1841_ = lean_string_hash(v_a_1833_);
v___x_1842_ = 32ULL;
v___x_1843_ = lean_uint64_shift_right(v___x_1841_, v___x_1842_);
v_fold_1844_ = lean_uint64_xor(v___x_1841_, v___x_1843_);
v___x_1845_ = 16ULL;
v___x_1846_ = lean_uint64_shift_right(v_fold_1844_, v___x_1845_);
v___x_1847_ = lean_uint64_xor(v_fold_1844_, v___x_1846_);
v___x_1848_ = lean_uint64_to_usize(v___x_1847_);
v___x_1849_ = lean_usize_of_nat(v___x_1840_);
v___x_1850_ = ((size_t)1ULL);
v___x_1851_ = lean_usize_sub(v___x_1849_, v___x_1850_);
v___x_1852_ = lean_usize_land(v___x_1848_, v___x_1851_);
v_bkt_1853_ = lean_array_uget_borrowed(v_buckets_1836_, v___x_1852_);
v___x_1854_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__2___redArg(v_a_1833_, v_bkt_1853_);
if (v___x_1854_ == 0)
{
lean_object* v___x_1855_; lean_object* v_size_x27_1856_; lean_object* v___x_1857_; lean_object* v_buckets_x27_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; uint8_t v___x_1864_; 
v___x_1855_ = lean_unsigned_to_nat(1u);
v_size_x27_1856_ = lean_nat_add(v_size_1835_, v___x_1855_);
lean_dec(v_size_1835_);
lean_inc(v_bkt_1853_);
v___x_1857_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1857_, 0, v_a_1833_);
lean_ctor_set(v___x_1857_, 1, v_b_1834_);
lean_ctor_set(v___x_1857_, 2, v_bkt_1853_);
v_buckets_x27_1858_ = lean_array_uset(v_buckets_1836_, v___x_1852_, v___x_1857_);
v___x_1859_ = lean_unsigned_to_nat(4u);
v___x_1860_ = lean_nat_mul(v_size_x27_1856_, v___x_1859_);
v___x_1861_ = lean_unsigned_to_nat(3u);
v___x_1862_ = lean_nat_div(v___x_1860_, v___x_1861_);
lean_dec(v___x_1860_);
v___x_1863_ = lean_array_get_size(v_buckets_x27_1858_);
v___x_1864_ = lean_nat_dec_le(v___x_1862_, v___x_1863_);
lean_dec(v___x_1862_);
if (v___x_1864_ == 0)
{
lean_object* v_val_1865_; lean_object* v___x_1867_; 
v_val_1865_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__3___redArg(v_buckets_x27_1858_);
if (v_isShared_1839_ == 0)
{
lean_ctor_set(v___x_1838_, 1, v_val_1865_);
lean_ctor_set(v___x_1838_, 0, v_size_x27_1856_);
v___x_1867_ = v___x_1838_;
goto v_reusejp_1866_;
}
else
{
lean_object* v_reuseFailAlloc_1868_; 
v_reuseFailAlloc_1868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1868_, 0, v_size_x27_1856_);
lean_ctor_set(v_reuseFailAlloc_1868_, 1, v_val_1865_);
v___x_1867_ = v_reuseFailAlloc_1868_;
goto v_reusejp_1866_;
}
v_reusejp_1866_:
{
return v___x_1867_;
}
}
else
{
lean_object* v___x_1870_; 
if (v_isShared_1839_ == 0)
{
lean_ctor_set(v___x_1838_, 1, v_buckets_x27_1858_);
lean_ctor_set(v___x_1838_, 0, v_size_x27_1856_);
v___x_1870_ = v___x_1838_;
goto v_reusejp_1869_;
}
else
{
lean_object* v_reuseFailAlloc_1871_; 
v_reuseFailAlloc_1871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1871_, 0, v_size_x27_1856_);
lean_ctor_set(v_reuseFailAlloc_1871_, 1, v_buckets_x27_1858_);
v___x_1870_ = v_reuseFailAlloc_1871_;
goto v_reusejp_1869_;
}
v_reusejp_1869_:
{
return v___x_1870_;
}
}
}
else
{
lean_object* v___x_1872_; lean_object* v_buckets_x27_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1877_; 
lean_inc(v_bkt_1853_);
v___x_1872_ = lean_box(0);
v_buckets_x27_1873_ = lean_array_uset(v_buckets_1836_, v___x_1852_, v___x_1872_);
v___x_1874_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__4___redArg(v_a_1833_, v_b_1834_, v_bkt_1853_);
v___x_1875_ = lean_array_uset(v_buckets_x27_1873_, v___x_1852_, v___x_1874_);
if (v_isShared_1839_ == 0)
{
lean_ctor_set(v___x_1838_, 1, v___x_1875_);
v___x_1877_ = v___x_1838_;
goto v_reusejp_1876_;
}
else
{
lean_object* v_reuseFailAlloc_1878_; 
v_reuseFailAlloc_1878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1878_, 0, v_size_1835_);
lean_ctor_set(v_reuseFailAlloc_1878_, 1, v___x_1875_);
v___x_1877_ = v_reuseFailAlloc_1878_;
goto v_reusejp_1876_;
}
v_reusejp_1876_:
{
return v___x_1877_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern(lean_object* v_enc_1880_, lean_object* v_s_1881_){
_start:
{
lean_object* v_strings_1882_; lean_object* v_table_1883_; lean_object* v___x_1884_; 
v_strings_1882_ = lean_ctor_get(v_enc_1880_, 0);
v_table_1883_ = lean_ctor_get(v_enc_1880_, 1);
v___x_1884_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0___redArg(v_strings_1882_, v_s_1881_);
if (lean_obj_tag(v___x_1884_) == 0)
{
lean_object* v___x_1886_; uint8_t v_isShared_1887_; uint8_t v_isSharedCheck_1898_; 
lean_inc_ref(v_table_1883_);
lean_inc_ref(v_strings_1882_);
v_isSharedCheck_1898_ = !lean_is_exclusive(v_enc_1880_);
if (v_isSharedCheck_1898_ == 0)
{
lean_object* v_unused_1899_; lean_object* v_unused_1900_; 
v_unused_1899_ = lean_ctor_get(v_enc_1880_, 1);
lean_dec(v_unused_1899_);
v_unused_1900_ = lean_ctor_get(v_enc_1880_, 0);
lean_dec(v_unused_1900_);
v___x_1886_ = v_enc_1880_;
v_isShared_1887_ = v_isSharedCheck_1898_;
goto v_resetjp_1885_;
}
else
{
lean_dec(v_enc_1880_);
v___x_1886_ = lean_box(0);
v_isShared_1887_ = v_isSharedCheck_1898_;
goto v_resetjp_1885_;
}
v_resetjp_1885_:
{
lean_object* v___x_1888_; uint32_t v_i_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1894_; 
v___x_1888_ = lean_array_get_size(v_table_1883_);
v_i_1889_ = lean_uint32_of_nat(v___x_1888_);
v___x_1890_ = lean_box_uint32(v_i_1889_);
lean_inc_ref(v_s_1881_);
v___x_1891_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1___redArg(v_strings_1882_, v_s_1881_, v___x_1890_);
v___x_1892_ = lean_array_push(v_table_1883_, v_s_1881_);
if (v_isShared_1887_ == 0)
{
lean_ctor_set(v___x_1886_, 1, v___x_1892_);
lean_ctor_set(v___x_1886_, 0, v___x_1891_);
v___x_1894_ = v___x_1886_;
goto v_reusejp_1893_;
}
else
{
lean_object* v_reuseFailAlloc_1897_; 
v_reuseFailAlloc_1897_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1897_, 0, v___x_1891_);
lean_ctor_set(v_reuseFailAlloc_1897_, 1, v___x_1892_);
v___x_1894_ = v_reuseFailAlloc_1897_;
goto v_reusejp_1893_;
}
v_reusejp_1893_:
{
lean_object* v___x_1895_; lean_object* v___x_1896_; 
v___x_1895_ = lean_box_uint32(v_i_1889_);
v___x_1896_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1896_, 0, v___x_1895_);
lean_ctor_set(v___x_1896_, 1, v___x_1894_);
return v___x_1896_;
}
}
}
else
{
lean_object* v_val_1901_; lean_object* v___x_1902_; 
lean_dec_ref(v_s_1881_);
v_val_1901_ = lean_ctor_get(v___x_1884_, 0);
lean_inc(v_val_1901_);
lean_dec_ref_known(v___x_1884_, 1);
v___x_1902_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1902_, 0, v_val_1901_);
lean_ctor_set(v___x_1902_, 1, v_enc_1880_);
return v___x_1902_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0(lean_object* v_00_u03b2_1903_, lean_object* v_m_1904_, lean_object* v_a_1905_){
_start:
{
lean_object* v___x_1906_; 
v___x_1906_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0___redArg(v_m_1904_, v_a_1905_);
return v___x_1906_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0___boxed(lean_object* v_00_u03b2_1907_, lean_object* v_m_1908_, lean_object* v_a_1909_){
_start:
{
lean_object* v_res_1910_; 
v_res_1910_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0(v_00_u03b2_1907_, v_m_1908_, v_a_1909_);
lean_dec_ref(v_a_1909_);
lean_dec_ref(v_m_1908_);
return v_res_1910_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1(lean_object* v_00_u03b2_1911_, lean_object* v_m_1912_, lean_object* v_a_1913_, lean_object* v_b_1914_){
_start:
{
lean_object* v___x_1915_; 
v___x_1915_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1___redArg(v_m_1912_, v_a_1913_, v_b_1914_);
return v___x_1915_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0_spec__0(lean_object* v_00_u03b2_1916_, lean_object* v_a_1917_, lean_object* v_x_1918_){
_start:
{
lean_object* v___x_1919_; 
v___x_1919_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0_spec__0___redArg(v_a_1917_, v_x_1918_);
return v___x_1919_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1920_, lean_object* v_a_1921_, lean_object* v_x_1922_){
_start:
{
lean_object* v_res_1923_; 
v_res_1923_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__0_spec__0(v_00_u03b2_1920_, v_a_1921_, v_x_1922_);
lean_dec(v_x_1922_);
lean_dec_ref(v_a_1921_);
return v_res_1923_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__2(lean_object* v_00_u03b2_1924_, lean_object* v_a_1925_, lean_object* v_x_1926_){
_start:
{
uint8_t v___x_1927_; 
v___x_1927_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__2___redArg(v_a_1925_, v_x_1926_);
return v___x_1927_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1928_, lean_object* v_a_1929_, lean_object* v_x_1930_){
_start:
{
uint8_t v_res_1931_; lean_object* v_r_1932_; 
v_res_1931_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__2(v_00_u03b2_1928_, v_a_1929_, v_x_1930_);
lean_dec(v_x_1930_);
lean_dec_ref(v_a_1929_);
v_r_1932_ = lean_box(v_res_1931_);
return v_r_1932_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__3(lean_object* v_00_u03b2_1933_, lean_object* v_data_1934_){
_start:
{
lean_object* v___x_1935_; 
v___x_1935_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__3___redArg(v_data_1934_);
return v___x_1935_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__4(lean_object* v_00_u03b2_1936_, lean_object* v_a_1937_, lean_object* v_b_1938_, lean_object* v_x_1939_){
_start:
{
lean_object* v___x_1940_; 
v___x_1940_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__4___redArg(v_a_1937_, v_b_1938_, v_x_1939_);
return v___x_1940_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_1941_, lean_object* v_i_1942_, lean_object* v_source_1943_, lean_object* v_target_1944_){
_start:
{
lean_object* v___x_1945_; 
v___x_1945_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__3_spec__4___redArg(v_i_1942_, v_source_1943_, v_target_1944_);
return v___x_1945_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_1946_, lean_object* v_x_1947_, lean_object* v_x_1948_){
_start:
{
lean_object* v___x_1949_; 
v___x_1949_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern_spec__1_spec__3_spec__4_spec__5___redArg(v_x_1947_, v_x_1948_);
return v___x_1949_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushU32(lean_object* v_b_1950_, uint32_t v_v_1951_){
_start:
{
uint8_t v___x_1952_; lean_object* v___x_1953_; uint32_t v___x_1954_; uint32_t v___x_1955_; uint8_t v___x_1956_; lean_object* v___x_1957_; uint32_t v___x_1958_; uint32_t v___x_1959_; uint8_t v___x_1960_; lean_object* v___x_1961_; uint32_t v___x_1962_; uint32_t v___x_1963_; uint8_t v___x_1964_; lean_object* v___x_1965_; 
v___x_1952_ = lean_uint32_to_uint8(v_v_1951_);
v___x_1953_ = lean_byte_array_push(v_b_1950_, v___x_1952_);
v___x_1954_ = 8;
v___x_1955_ = lean_uint32_shift_right(v_v_1951_, v___x_1954_);
v___x_1956_ = lean_uint32_to_uint8(v___x_1955_);
v___x_1957_ = lean_byte_array_push(v___x_1953_, v___x_1956_);
v___x_1958_ = 16;
v___x_1959_ = lean_uint32_shift_right(v_v_1951_, v___x_1958_);
v___x_1960_ = lean_uint32_to_uint8(v___x_1959_);
v___x_1961_ = lean_byte_array_push(v___x_1957_, v___x_1960_);
v___x_1962_ = 24;
v___x_1963_ = lean_uint32_shift_right(v_v_1951_, v___x_1962_);
v___x_1964_ = lean_uint32_to_uint8(v___x_1963_);
v___x_1965_ = lean_byte_array_push(v___x_1961_, v___x_1964_);
return v___x_1965_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushU32___boxed(lean_object* v_b_1966_, lean_object* v_v_1967_){
_start:
{
uint32_t v_v_boxed_1968_; lean_object* v_res_1969_; 
v_v_boxed_1968_ = lean_unbox_uint32(v_v_1967_);
lean_dec(v_v_1967_);
v_res_1969_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushU32(v_b_1966_, v_v_boxed_1968_);
return v_res_1969_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushU64(lean_object* v_b_1970_, uint64_t v_v_1971_){
_start:
{
uint32_t v___x_1972_; uint8_t v___x_1973_; lean_object* v___x_1974_; uint32_t v___x_1975_; uint32_t v___x_1976_; uint8_t v___x_1977_; lean_object* v___x_1978_; uint32_t v___x_1979_; uint32_t v___x_1980_; uint8_t v___x_1981_; lean_object* v___x_1982_; uint32_t v___x_1983_; uint32_t v___x_1984_; uint8_t v___x_1985_; lean_object* v___x_1986_; uint64_t v___x_1987_; uint64_t v___x_1988_; uint32_t v___x_1989_; uint8_t v___x_1990_; lean_object* v___x_1991_; uint32_t v___x_1992_; uint8_t v___x_1993_; lean_object* v___x_1994_; uint32_t v___x_1995_; uint8_t v___x_1996_; lean_object* v___x_1997_; uint32_t v___x_1998_; uint8_t v___x_1999_; lean_object* v___x_2000_; 
v___x_1972_ = lean_uint64_to_uint32(v_v_1971_);
v___x_1973_ = lean_uint32_to_uint8(v___x_1972_);
v___x_1974_ = lean_byte_array_push(v_b_1970_, v___x_1973_);
v___x_1975_ = 8;
v___x_1976_ = lean_uint32_shift_right(v___x_1972_, v___x_1975_);
v___x_1977_ = lean_uint32_to_uint8(v___x_1976_);
v___x_1978_ = lean_byte_array_push(v___x_1974_, v___x_1977_);
v___x_1979_ = 16;
v___x_1980_ = lean_uint32_shift_right(v___x_1972_, v___x_1979_);
v___x_1981_ = lean_uint32_to_uint8(v___x_1980_);
v___x_1982_ = lean_byte_array_push(v___x_1978_, v___x_1981_);
v___x_1983_ = 24;
v___x_1984_ = lean_uint32_shift_right(v___x_1972_, v___x_1983_);
v___x_1985_ = lean_uint32_to_uint8(v___x_1984_);
v___x_1986_ = lean_byte_array_push(v___x_1982_, v___x_1985_);
v___x_1987_ = 32ULL;
v___x_1988_ = lean_uint64_shift_right(v_v_1971_, v___x_1987_);
v___x_1989_ = lean_uint64_to_uint32(v___x_1988_);
v___x_1990_ = lean_uint32_to_uint8(v___x_1989_);
v___x_1991_ = lean_byte_array_push(v___x_1986_, v___x_1990_);
v___x_1992_ = lean_uint32_shift_right(v___x_1989_, v___x_1975_);
v___x_1993_ = lean_uint32_to_uint8(v___x_1992_);
v___x_1994_ = lean_byte_array_push(v___x_1991_, v___x_1993_);
v___x_1995_ = lean_uint32_shift_right(v___x_1989_, v___x_1979_);
v___x_1996_ = lean_uint32_to_uint8(v___x_1995_);
v___x_1997_ = lean_byte_array_push(v___x_1994_, v___x_1996_);
v___x_1998_ = lean_uint32_shift_right(v___x_1989_, v___x_1983_);
v___x_1999_ = lean_uint32_to_uint8(v___x_1998_);
v___x_2000_ = lean_byte_array_push(v___x_1997_, v___x_1999_);
return v___x_2000_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushU64___boxed(lean_object* v_b_2001_, lean_object* v_v_2002_){
_start:
{
uint64_t v_v_boxed_2003_; lean_object* v_res_2004_; 
v_v_boxed_2003_ = lean_unbox_uint64(v_v_2002_);
lean_dec_ref(v_v_2002_);
v_res_2004_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushU64(v_b_2001_, v_v_boxed_2003_);
return v_res_2004_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushNat(lean_object* v_b_2005_, lean_object* v_n_2006_){
_start:
{
uint32_t v___x_2007_; uint8_t v___x_2008_; lean_object* v___x_2009_; uint32_t v___x_2010_; uint32_t v___x_2011_; uint8_t v___x_2012_; lean_object* v___x_2013_; uint32_t v___x_2014_; uint32_t v___x_2015_; uint8_t v___x_2016_; lean_object* v___x_2017_; uint32_t v___x_2018_; uint32_t v___x_2019_; uint8_t v___x_2020_; lean_object* v___x_2021_; 
v___x_2007_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_clampU32(v_n_2006_);
v___x_2008_ = lean_uint32_to_uint8(v___x_2007_);
v___x_2009_ = lean_byte_array_push(v_b_2005_, v___x_2008_);
v___x_2010_ = 8;
v___x_2011_ = lean_uint32_shift_right(v___x_2007_, v___x_2010_);
v___x_2012_ = lean_uint32_to_uint8(v___x_2011_);
v___x_2013_ = lean_byte_array_push(v___x_2009_, v___x_2012_);
v___x_2014_ = 16;
v___x_2015_ = lean_uint32_shift_right(v___x_2007_, v___x_2014_);
v___x_2016_ = lean_uint32_to_uint8(v___x_2015_);
v___x_2017_ = lean_byte_array_push(v___x_2013_, v___x_2016_);
v___x_2018_ = 24;
v___x_2019_ = lean_uint32_shift_right(v___x_2007_, v___x_2018_);
v___x_2020_ = lean_uint32_to_uint8(v___x_2019_);
v___x_2021_ = lean_byte_array_push(v___x_2017_, v___x_2020_);
return v___x_2021_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushNat___boxed(lean_object* v_b_2022_, lean_object* v_n_2023_){
_start:
{
lean_object* v_res_2024_; 
v_res_2024_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushNat(v_b_2022_, v_n_2023_);
lean_dec(v_n_2023_);
return v_res_2024_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushRange(lean_object* v_b_2025_, lean_object* v_r_2026_){
_start:
{
lean_object* v_start_2027_; lean_object* v_end_2028_; lean_object* v_line_2029_; lean_object* v_character_2030_; uint32_t v___x_2031_; uint8_t v___x_2032_; uint32_t v___x_2033_; uint32_t v___x_2034_; uint32_t v___x_2035_; uint32_t v___x_2036_; uint32_t v___x_2037_; uint8_t v___x_2038_; uint32_t v___x_2039_; lean_object* v_line_2040_; lean_object* v_character_2041_; uint32_t v___x_2042_; uint32_t v___x_2043_; uint32_t v___x_2044_; lean_object* v___x_2045_; uint8_t v___x_2046_; lean_object* v___x_2047_; uint8_t v___x_2048_; lean_object* v___x_2049_; uint8_t v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; uint8_t v___x_2053_; lean_object* v___x_2054_; uint8_t v___x_2055_; lean_object* v___x_2056_; uint32_t v___x_2057_; uint8_t v___x_2058_; lean_object* v___x_2059_; uint32_t v___x_2060_; uint8_t v___x_2061_; lean_object* v___x_2062_; uint32_t v___x_2063_; uint8_t v___x_2064_; lean_object* v___x_2065_; uint32_t v___x_2066_; uint8_t v___x_2067_; lean_object* v___x_2068_; uint32_t v___x_2069_; uint8_t v___x_2070_; lean_object* v___x_2071_; uint32_t v___x_2072_; uint8_t v___x_2073_; lean_object* v___x_2074_; uint32_t v___x_2075_; uint8_t v___x_2076_; lean_object* v___x_2077_; uint32_t v___x_2078_; uint8_t v___x_2079_; lean_object* v___x_2080_; uint32_t v___x_2081_; uint8_t v___x_2082_; lean_object* v___x_2083_; 
v_start_2027_ = lean_ctor_get(v_r_2026_, 0);
v_end_2028_ = lean_ctor_get(v_r_2026_, 1);
v_line_2029_ = lean_ctor_get(v_start_2027_, 0);
v_character_2030_ = lean_ctor_get(v_start_2027_, 1);
v___x_2031_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_clampU32(v_line_2029_);
v___x_2032_ = lean_uint32_to_uint8(v___x_2031_);
v___x_2033_ = 8;
v___x_2034_ = lean_uint32_shift_right(v___x_2031_, v___x_2033_);
v___x_2035_ = 16;
v___x_2036_ = lean_uint32_shift_right(v___x_2031_, v___x_2035_);
v___x_2037_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_clampU32(v_character_2030_);
v___x_2038_ = lean_uint32_to_uint8(v___x_2037_);
v___x_2039_ = lean_uint32_shift_right(v___x_2037_, v___x_2033_);
v_line_2040_ = lean_ctor_get(v_end_2028_, 0);
v_character_2041_ = lean_ctor_get(v_end_2028_, 1);
v___x_2042_ = 24;
v___x_2043_ = lean_uint32_shift_right(v___x_2031_, v___x_2042_);
v___x_2044_ = lean_uint32_shift_right(v___x_2037_, v___x_2035_);
v___x_2045_ = lean_byte_array_push(v_b_2025_, v___x_2032_);
v___x_2046_ = lean_uint32_to_uint8(v___x_2034_);
v___x_2047_ = lean_byte_array_push(v___x_2045_, v___x_2046_);
v___x_2048_ = lean_uint32_to_uint8(v___x_2036_);
v___x_2049_ = lean_byte_array_push(v___x_2047_, v___x_2048_);
v___x_2050_ = lean_uint32_to_uint8(v___x_2043_);
v___x_2051_ = lean_byte_array_push(v___x_2049_, v___x_2050_);
v___x_2052_ = lean_byte_array_push(v___x_2051_, v___x_2038_);
v___x_2053_ = lean_uint32_to_uint8(v___x_2039_);
v___x_2054_ = lean_byte_array_push(v___x_2052_, v___x_2053_);
v___x_2055_ = lean_uint32_to_uint8(v___x_2044_);
v___x_2056_ = lean_byte_array_push(v___x_2054_, v___x_2055_);
v___x_2057_ = lean_uint32_shift_right(v___x_2037_, v___x_2042_);
v___x_2058_ = lean_uint32_to_uint8(v___x_2057_);
v___x_2059_ = lean_byte_array_push(v___x_2056_, v___x_2058_);
v___x_2060_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_clampU32(v_line_2040_);
v___x_2061_ = lean_uint32_to_uint8(v___x_2060_);
v___x_2062_ = lean_byte_array_push(v___x_2059_, v___x_2061_);
v___x_2063_ = lean_uint32_shift_right(v___x_2060_, v___x_2033_);
v___x_2064_ = lean_uint32_to_uint8(v___x_2063_);
v___x_2065_ = lean_byte_array_push(v___x_2062_, v___x_2064_);
v___x_2066_ = lean_uint32_shift_right(v___x_2060_, v___x_2035_);
v___x_2067_ = lean_uint32_to_uint8(v___x_2066_);
v___x_2068_ = lean_byte_array_push(v___x_2065_, v___x_2067_);
v___x_2069_ = lean_uint32_shift_right(v___x_2060_, v___x_2042_);
v___x_2070_ = lean_uint32_to_uint8(v___x_2069_);
v___x_2071_ = lean_byte_array_push(v___x_2068_, v___x_2070_);
v___x_2072_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_clampU32(v_character_2041_);
v___x_2073_ = lean_uint32_to_uint8(v___x_2072_);
v___x_2074_ = lean_byte_array_push(v___x_2071_, v___x_2073_);
v___x_2075_ = lean_uint32_shift_right(v___x_2072_, v___x_2033_);
v___x_2076_ = lean_uint32_to_uint8(v___x_2075_);
v___x_2077_ = lean_byte_array_push(v___x_2074_, v___x_2076_);
v___x_2078_ = lean_uint32_shift_right(v___x_2072_, v___x_2035_);
v___x_2079_ = lean_uint32_to_uint8(v___x_2078_);
v___x_2080_ = lean_byte_array_push(v___x_2077_, v___x_2079_);
v___x_2081_ = lean_uint32_shift_right(v___x_2072_, v___x_2042_);
v___x_2082_ = lean_uint32_to_uint8(v___x_2081_);
v___x_2083_ = lean_byte_array_push(v___x_2080_, v___x_2082_);
return v___x_2083_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushRange___boxed(lean_object* v_b_2084_, lean_object* v_r_2085_){
_start:
{
lean_object* v_res_2086_; 
v_res_2086_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushRange(v_b_2084_, v_r_2085_);
lean_dec_ref(v_r_2085_);
return v_res_2086_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encodeBody___lam__0(lean_object* v_x_2087_, lean_object* v_____s_2088_){
_start:
{
lean_object* v_fst_2089_; lean_object* v_snd_2090_; lean_object* v_fst_2091_; lean_object* v_snd_2092_; lean_object* v___x_2093_; lean_object* v_fst_2094_; lean_object* v_snd_2095_; lean_object* v___x_2097_; uint8_t v_isShared_2098_; uint8_t v_isSharedCheck_2138_; 
v_fst_2089_ = lean_ctor_get(v_x_2087_, 0);
lean_inc(v_fst_2089_);
v_snd_2090_ = lean_ctor_get(v_x_2087_, 1);
lean_inc(v_snd_2090_);
lean_dec_ref(v_x_2087_);
v_fst_2091_ = lean_ctor_get(v_____s_2088_, 0);
lean_inc(v_fst_2091_);
v_snd_2092_ = lean_ctor_get(v_____s_2088_, 1);
lean_inc(v_snd_2092_);
lean_dec_ref(v_____s_2088_);
v___x_2093_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern(v_fst_2091_, v_fst_2089_);
v_fst_2094_ = lean_ctor_get(v___x_2093_, 0);
v_snd_2095_ = lean_ctor_get(v___x_2093_, 1);
v_isSharedCheck_2138_ = !lean_is_exclusive(v___x_2093_);
if (v_isSharedCheck_2138_ == 0)
{
v___x_2097_ = v___x_2093_;
v_isShared_2098_ = v_isSharedCheck_2138_;
goto v_resetjp_2096_;
}
else
{
lean_inc(v_snd_2095_);
lean_inc(v_fst_2094_);
lean_dec(v___x_2093_);
v___x_2097_ = lean_box(0);
v_isShared_2098_ = v_isSharedCheck_2138_;
goto v_resetjp_2096_;
}
v_resetjp_2096_:
{
lean_object* v_fst_2099_; lean_object* v_snd_2100_; lean_object* v___x_2102_; uint8_t v_isShared_2103_; uint8_t v_isSharedCheck_2137_; 
v_fst_2099_ = lean_ctor_get(v_snd_2092_, 0);
v_snd_2100_ = lean_ctor_get(v_snd_2092_, 1);
v_isSharedCheck_2137_ = !lean_is_exclusive(v_snd_2092_);
if (v_isSharedCheck_2137_ == 0)
{
v___x_2102_ = v_snd_2092_;
v_isShared_2103_ = v_isSharedCheck_2137_;
goto v_resetjp_2101_;
}
else
{
lean_inc(v_snd_2100_);
lean_inc(v_fst_2099_);
lean_dec(v_snd_2092_);
v___x_2102_ = lean_box(0);
v_isShared_2103_ = v_isSharedCheck_2137_;
goto v_resetjp_2101_;
}
v_resetjp_2101_:
{
uint32_t v___x_2104_; uint8_t v___x_2105_; lean_object* v___x_2106_; uint32_t v___x_2107_; uint32_t v___x_2108_; uint32_t v___x_2109_; uint8_t v___x_2110_; lean_object* v___x_2111_; uint32_t v___x_2112_; uint32_t v___x_2113_; uint32_t v___x_2114_; uint8_t v___x_2115_; lean_object* v___x_2116_; uint32_t v___x_2117_; uint32_t v___x_2118_; uint32_t v___x_2119_; uint8_t v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; uint32_t v___x_2126_; uint32_t v___x_2127_; uint32_t v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2131_; 
v___x_2104_ = lean_unbox_uint32(v_fst_2094_);
v___x_2105_ = lean_uint32_to_uint8(v___x_2104_);
v___x_2106_ = lean_byte_array_push(v_fst_2099_, v___x_2105_);
v___x_2107_ = 8;
v___x_2108_ = lean_unbox_uint32(v_fst_2094_);
v___x_2109_ = lean_uint32_shift_right(v___x_2108_, v___x_2107_);
v___x_2110_ = lean_uint32_to_uint8(v___x_2109_);
v___x_2111_ = lean_byte_array_push(v___x_2106_, v___x_2110_);
v___x_2112_ = 16;
v___x_2113_ = lean_unbox_uint32(v_fst_2094_);
v___x_2114_ = lean_uint32_shift_right(v___x_2113_, v___x_2112_);
v___x_2115_ = lean_uint32_to_uint8(v___x_2114_);
v___x_2116_ = lean_byte_array_push(v___x_2111_, v___x_2115_);
v___x_2117_ = 24;
v___x_2118_ = lean_unbox_uint32(v_fst_2094_);
lean_dec(v_fst_2094_);
v___x_2119_ = lean_uint32_shift_right(v___x_2118_, v___x_2117_);
v___x_2120_ = lean_uint32_to_uint8(v___x_2119_);
v___x_2121_ = lean_byte_array_push(v___x_2116_, v___x_2120_);
v___x_2122_ = l_Lean_Lsp_DeclInfo_range(v_snd_2090_);
v___x_2123_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushRange(v___x_2121_, v___x_2122_);
lean_dec_ref(v___x_2122_);
v___x_2124_ = l_Lean_Lsp_DeclInfo_selectionRange(v_snd_2090_);
lean_dec(v_snd_2090_);
v___x_2125_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushRange(v___x_2123_, v___x_2124_);
lean_dec_ref(v___x_2124_);
v___x_2126_ = 1;
v___x_2127_ = lean_unbox_uint32(v_snd_2100_);
lean_dec(v_snd_2100_);
v___x_2128_ = lean_uint32_add(v___x_2127_, v___x_2126_);
v___x_2129_ = lean_box_uint32(v___x_2128_);
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 1, v___x_2129_);
lean_ctor_set(v___x_2102_, 0, v___x_2125_);
v___x_2131_ = v___x_2102_;
goto v_reusejp_2130_;
}
else
{
lean_object* v_reuseFailAlloc_2136_; 
v_reuseFailAlloc_2136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2136_, 0, v___x_2125_);
lean_ctor_set(v_reuseFailAlloc_2136_, 1, v___x_2129_);
v___x_2131_ = v_reuseFailAlloc_2136_;
goto v_reusejp_2130_;
}
v_reusejp_2130_:
{
lean_object* v___x_2133_; 
if (v_isShared_2098_ == 0)
{
lean_ctor_set(v___x_2097_, 1, v___x_2131_);
lean_ctor_set(v___x_2097_, 0, v_snd_2095_);
v___x_2133_ = v___x_2097_;
goto v_reusejp_2132_;
}
else
{
lean_object* v_reuseFailAlloc_2135_; 
v_reuseFailAlloc_2135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2135_, 0, v_snd_2095_);
lean_ctor_set(v_reuseFailAlloc_2135_, 1, v___x_2131_);
v___x_2133_ = v_reuseFailAlloc_2135_;
goto v_reusejp_2132_;
}
v_reusejp_2132_:
{
lean_object* v___x_2134_; 
v___x_2134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2134_, 0, v___x_2133_);
return v___x_2134_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__3(lean_object* v_as_2139_, size_t v_sz_2140_, size_t v_i_2141_, lean_object* v_b_2142_){
_start:
{
uint8_t v___x_2143_; 
v___x_2143_ = lean_usize_dec_lt(v_i_2141_, v_sz_2140_);
if (v___x_2143_ == 0)
{
return v_b_2142_;
}
else
{
lean_object* v_a_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; uint32_t v___x_2147_; uint8_t v___x_2148_; lean_object* v___x_2149_; uint32_t v___x_2150_; uint32_t v___x_2151_; uint8_t v___x_2152_; lean_object* v___x_2153_; uint32_t v___x_2154_; uint32_t v___x_2155_; uint8_t v___x_2156_; lean_object* v___x_2157_; uint32_t v___x_2158_; uint32_t v___x_2159_; uint8_t v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; uint8_t v___x_2164_; lean_object* v___x_2165_; size_t v___x_2166_; size_t v___x_2167_; 
v_a_2144_ = lean_array_uget_borrowed(v_as_2139_, v_i_2141_);
lean_inc(v_a_2144_);
v___x_2145_ = lean_string_to_utf8(v_a_2144_);
v___x_2146_ = lean_byte_array_size(v___x_2145_);
v___x_2147_ = lean_uint32_of_nat(v___x_2146_);
v___x_2148_ = lean_uint32_to_uint8(v___x_2147_);
v___x_2149_ = lean_byte_array_push(v_b_2142_, v___x_2148_);
v___x_2150_ = 8;
v___x_2151_ = lean_uint32_shift_right(v___x_2147_, v___x_2150_);
v___x_2152_ = lean_uint32_to_uint8(v___x_2151_);
v___x_2153_ = lean_byte_array_push(v___x_2149_, v___x_2152_);
v___x_2154_ = 16;
v___x_2155_ = lean_uint32_shift_right(v___x_2147_, v___x_2154_);
v___x_2156_ = lean_uint32_to_uint8(v___x_2155_);
v___x_2157_ = lean_byte_array_push(v___x_2153_, v___x_2156_);
v___x_2158_ = 24;
v___x_2159_ = lean_uint32_shift_right(v___x_2147_, v___x_2158_);
v___x_2160_ = lean_uint32_to_uint8(v___x_2159_);
v___x_2161_ = lean_byte_array_push(v___x_2157_, v___x_2160_);
v___x_2162_ = lean_unsigned_to_nat(0u);
v___x_2163_ = lean_byte_array_size(v___x_2161_);
v___x_2164_ = 0;
v___x_2165_ = lean_byte_array_copy_slice(v___x_2145_, v___x_2162_, v___x_2161_, v___x_2163_, v___x_2146_, v___x_2164_);
lean_dec_ref(v___x_2145_);
v___x_2166_ = ((size_t)1ULL);
v___x_2167_ = lean_usize_add(v_i_2141_, v___x_2166_);
v_i_2141_ = v___x_2167_;
v_b_2142_ = v___x_2165_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__3___boxed(lean_object* v_as_2169_, lean_object* v_sz_2170_, lean_object* v_i_2171_, lean_object* v_b_2172_){
_start:
{
size_t v_sz_boxed_2173_; size_t v_i_boxed_2174_; lean_object* v_res_2175_; 
v_sz_boxed_2173_ = lean_unbox_usize(v_sz_2170_);
lean_dec(v_sz_2170_);
v_i_boxed_2174_ = lean_unbox_usize(v_i_2171_);
lean_dec(v_i_2171_);
v_res_2175_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__3(v_as_2169_, v_sz_boxed_2173_, v_i_boxed_2174_, v_b_2172_);
lean_dec_ref(v_as_2169_);
return v_res_2175_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Ilean_encodeBody_spec__2(size_t v_sz_2176_, size_t v_i_2177_, lean_object* v_bs_2178_){
_start:
{
uint8_t v___x_2179_; 
v___x_2179_ = lean_usize_dec_lt(v_i_2177_, v_sz_2176_);
if (v___x_2179_ == 0)
{
return v_bs_2178_;
}
else
{
lean_object* v_v_2180_; lean_object* v___x_2181_; lean_object* v_bs_x27_2182_; uint8_t v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; size_t v___x_2186_; size_t v___x_2187_; lean_object* v___x_2188_; 
v_v_2180_ = lean_array_uget(v_bs_2178_, v_i_2177_);
v___x_2181_ = lean_unsigned_to_nat(0u);
v_bs_x27_2182_ = lean_array_uset(v_bs_2178_, v_i_2177_, v___x_2181_);
v___x_2183_ = 0;
v___x_2184_ = lean_box(v___x_2183_);
v___x_2185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2185_, 0, v_v_2180_);
lean_ctor_set(v___x_2185_, 1, v___x_2184_);
v___x_2186_ = ((size_t)1ULL);
v___x_2187_ = lean_usize_add(v_i_2177_, v___x_2186_);
v___x_2188_ = lean_array_uset(v_bs_x27_2182_, v_i_2177_, v___x_2185_);
v_i_2177_ = v___x_2187_;
v_bs_2178_ = v___x_2188_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Ilean_encodeBody_spec__2___boxed(lean_object* v_sz_2190_, lean_object* v_i_2191_, lean_object* v_bs_2192_){
_start:
{
size_t v_sz_boxed_2193_; size_t v_i_boxed_2194_; lean_object* v_res_2195_; 
v_sz_boxed_2193_ = lean_unbox_usize(v_sz_2190_);
lean_dec(v_sz_2190_);
v_i_boxed_2194_ = lean_unbox_usize(v_i_2191_);
lean_dec(v_i_2191_);
v_res_2195_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Ilean_encodeBody_spec__2(v_sz_boxed_2193_, v_i_boxed_2194_, v_bs_2192_);
return v_res_2195_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__1(uint32_t v___x_2196_, lean_object* v_as_2197_, size_t v_sz_2198_, size_t v_i_2199_, lean_object* v_b_2200_){
_start:
{
uint8_t v___x_2201_; 
v___x_2201_ = lean_usize_dec_lt(v_i_2199_, v_sz_2198_);
if (v___x_2201_ == 0)
{
return v_b_2200_;
}
else
{
lean_object* v_a_2202_; lean_object* v_snd_2203_; lean_object* v_fst_2204_; lean_object* v_snd_2205_; lean_object* v_fst_2206_; lean_object* v___x_2208_; uint8_t v_isShared_2209_; uint8_t v_isSharedCheck_2288_; 
v_a_2202_ = lean_array_uget_borrowed(v_as_2197_, v_i_2199_);
v_snd_2203_ = lean_ctor_get(v_b_2200_, 1);
lean_inc(v_snd_2203_);
v_fst_2204_ = lean_ctor_get(v_a_2202_, 0);
v_snd_2205_ = lean_ctor_get(v_a_2202_, 1);
v_fst_2206_ = lean_ctor_get(v_b_2200_, 0);
v_isSharedCheck_2288_ = !lean_is_exclusive(v_b_2200_);
if (v_isSharedCheck_2288_ == 0)
{
lean_object* v_unused_2289_; 
v_unused_2289_ = lean_ctor_get(v_b_2200_, 1);
lean_dec(v_unused_2289_);
v___x_2208_ = v_b_2200_;
v_isShared_2209_ = v_isSharedCheck_2288_;
goto v_resetjp_2207_;
}
else
{
lean_inc(v_fst_2206_);
lean_dec(v_b_2200_);
v___x_2208_ = lean_box(0);
v_isShared_2209_ = v_isSharedCheck_2288_;
goto v_resetjp_2207_;
}
v_resetjp_2207_:
{
lean_object* v_fst_2210_; lean_object* v_snd_2211_; lean_object* v___x_2213_; uint8_t v_isShared_2214_; uint8_t v_isSharedCheck_2287_; 
v_fst_2210_ = lean_ctor_get(v_snd_2203_, 0);
v_snd_2211_ = lean_ctor_get(v_snd_2203_, 1);
v_isSharedCheck_2287_ = !lean_is_exclusive(v_snd_2203_);
if (v_isSharedCheck_2287_ == 0)
{
v___x_2213_ = v_snd_2203_;
v_isShared_2214_ = v_isSharedCheck_2287_;
goto v_resetjp_2212_;
}
else
{
lean_inc(v_snd_2211_);
lean_inc(v_fst_2210_);
lean_dec(v_snd_2203_);
v___x_2213_ = lean_box(0);
v_isShared_2214_ = v_isSharedCheck_2287_;
goto v_resetjp_2212_;
}
v_resetjp_2212_:
{
uint32_t v___y_2216_; lean_object* v___y_2217_; uint32_t v___y_2218_; uint32_t v___y_2219_; lean_object* v___y_2220_; uint32_t v___y_2221_; uint32_t v___y_2222_; uint32_t v___x_2260_; lean_object* v_enc_2262_; uint32_t v_parent_2263_; lean_object* v___x_2280_; 
v___x_2260_ = 0;
v___x_2280_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_fst_2204_);
if (lean_obj_tag(v___x_2280_) == 1)
{
lean_object* v_val_2281_; lean_object* v___x_2282_; lean_object* v_fst_2283_; lean_object* v_snd_2284_; uint32_t v___x_2285_; 
v_val_2281_ = lean_ctor_get(v___x_2280_, 0);
lean_inc(v_val_2281_);
lean_dec_ref_known(v___x_2280_, 1);
v___x_2282_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern(v_fst_2206_, v_val_2281_);
v_fst_2283_ = lean_ctor_get(v___x_2282_, 0);
lean_inc(v_fst_2283_);
v_snd_2284_ = lean_ctor_get(v___x_2282_, 1);
lean_inc(v_snd_2284_);
lean_dec_ref(v___x_2282_);
v___x_2285_ = lean_unbox_uint32(v_fst_2283_);
lean_dec(v_fst_2283_);
v_enc_2262_ = v_snd_2284_;
v_parent_2263_ = v___x_2285_;
goto v___jp_2261_;
}
else
{
uint32_t v___x_2286_; 
lean_dec(v___x_2280_);
v___x_2286_ = 4294967295;
v_enc_2262_ = v_fst_2206_;
v_parent_2263_ = v___x_2286_;
goto v___jp_2261_;
}
v___jp_2215_:
{
uint8_t v___x_2223_; lean_object* v___x_2224_; uint32_t v___x_2225_; uint8_t v___x_2226_; lean_object* v___x_2227_; uint32_t v___x_2228_; uint8_t v___x_2229_; lean_object* v___x_2230_; uint32_t v___x_2231_; uint8_t v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; uint8_t v___x_2236_; lean_object* v___x_2237_; uint32_t v___x_2238_; uint8_t v___x_2239_; lean_object* v___x_2240_; uint32_t v___x_2241_; uint8_t v___x_2242_; lean_object* v___x_2243_; uint32_t v___x_2244_; uint8_t v___x_2245_; lean_object* v___x_2246_; uint32_t v___x_2247_; uint32_t v___x_2248_; uint32_t v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2252_; 
v___x_2223_ = lean_uint32_to_uint8(v___y_2222_);
v___x_2224_ = lean_byte_array_push(v___y_2217_, v___x_2223_);
v___x_2225_ = lean_uint32_shift_right(v___y_2222_, v___y_2219_);
v___x_2226_ = lean_uint32_to_uint8(v___x_2225_);
v___x_2227_ = lean_byte_array_push(v___x_2224_, v___x_2226_);
v___x_2228_ = lean_uint32_shift_right(v___y_2222_, v___y_2216_);
v___x_2229_ = lean_uint32_to_uint8(v___x_2228_);
v___x_2230_ = lean_byte_array_push(v___x_2227_, v___x_2229_);
v___x_2231_ = lean_uint32_shift_right(v___y_2222_, v___y_2218_);
v___x_2232_ = lean_uint32_to_uint8(v___x_2231_);
v___x_2233_ = lean_byte_array_push(v___x_2230_, v___x_2232_);
v___x_2234_ = l_Lean_Lsp_RefInfo_Location_range(v_fst_2204_);
v___x_2235_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushRange(v___x_2233_, v___x_2234_);
lean_dec_ref(v___x_2234_);
v___x_2236_ = lean_uint32_to_uint8(v___y_2221_);
v___x_2237_ = lean_byte_array_push(v___x_2235_, v___x_2236_);
v___x_2238_ = lean_uint32_shift_right(v___y_2221_, v___y_2219_);
v___x_2239_ = lean_uint32_to_uint8(v___x_2238_);
v___x_2240_ = lean_byte_array_push(v___x_2237_, v___x_2239_);
v___x_2241_ = lean_uint32_shift_right(v___y_2221_, v___y_2216_);
v___x_2242_ = lean_uint32_to_uint8(v___x_2241_);
v___x_2243_ = lean_byte_array_push(v___x_2240_, v___x_2242_);
v___x_2244_ = lean_uint32_shift_right(v___y_2221_, v___y_2218_);
v___x_2245_ = lean_uint32_to_uint8(v___x_2244_);
v___x_2246_ = lean_byte_array_push(v___x_2243_, v___x_2245_);
v___x_2247_ = 1;
v___x_2248_ = lean_unbox_uint32(v_snd_2211_);
lean_dec(v_snd_2211_);
v___x_2249_ = lean_uint32_add(v___x_2248_, v___x_2247_);
v___x_2250_ = lean_box_uint32(v___x_2249_);
if (v_isShared_2214_ == 0)
{
lean_ctor_set(v___x_2213_, 1, v___x_2250_);
lean_ctor_set(v___x_2213_, 0, v___x_2246_);
v___x_2252_ = v___x_2213_;
goto v_reusejp_2251_;
}
else
{
lean_object* v_reuseFailAlloc_2259_; 
v_reuseFailAlloc_2259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2259_, 0, v___x_2246_);
lean_ctor_set(v_reuseFailAlloc_2259_, 1, v___x_2250_);
v___x_2252_ = v_reuseFailAlloc_2259_;
goto v_reusejp_2251_;
}
v_reusejp_2251_:
{
lean_object* v___x_2254_; 
if (v_isShared_2209_ == 0)
{
lean_ctor_set(v___x_2208_, 1, v___x_2252_);
lean_ctor_set(v___x_2208_, 0, v___y_2220_);
v___x_2254_ = v___x_2208_;
goto v_reusejp_2253_;
}
else
{
lean_object* v_reuseFailAlloc_2258_; 
v_reuseFailAlloc_2258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2258_, 0, v___y_2220_);
lean_ctor_set(v_reuseFailAlloc_2258_, 1, v___x_2252_);
v___x_2254_ = v_reuseFailAlloc_2258_;
goto v_reusejp_2253_;
}
v_reusejp_2253_:
{
size_t v___x_2255_; size_t v___x_2256_; 
v___x_2255_ = ((size_t)1ULL);
v___x_2256_ = lean_usize_add(v_i_2199_, v___x_2255_);
v_i_2199_ = v___x_2256_;
v_b_2200_ = v___x_2254_;
goto _start;
}
}
}
v___jp_2261_:
{
uint8_t v___x_2264_; lean_object* v___x_2265_; uint32_t v___x_2266_; uint32_t v___x_2267_; uint8_t v___x_2268_; lean_object* v___x_2269_; uint32_t v___x_2270_; uint32_t v___x_2271_; uint8_t v___x_2272_; lean_object* v___x_2273_; uint32_t v___x_2274_; uint32_t v___x_2275_; uint8_t v___x_2276_; lean_object* v___x_2277_; uint8_t v___x_2278_; 
v___x_2264_ = lean_uint32_to_uint8(v___x_2196_);
v___x_2265_ = lean_byte_array_push(v_fst_2210_, v___x_2264_);
v___x_2266_ = 8;
v___x_2267_ = lean_uint32_shift_right(v___x_2196_, v___x_2266_);
v___x_2268_ = lean_uint32_to_uint8(v___x_2267_);
v___x_2269_ = lean_byte_array_push(v___x_2265_, v___x_2268_);
v___x_2270_ = 16;
v___x_2271_ = lean_uint32_shift_right(v___x_2196_, v___x_2270_);
v___x_2272_ = lean_uint32_to_uint8(v___x_2271_);
v___x_2273_ = lean_byte_array_push(v___x_2269_, v___x_2272_);
v___x_2274_ = 24;
v___x_2275_ = lean_uint32_shift_right(v___x_2196_, v___x_2274_);
v___x_2276_ = lean_uint32_to_uint8(v___x_2275_);
v___x_2277_ = lean_byte_array_push(v___x_2273_, v___x_2276_);
v___x_2278_ = lean_unbox(v_snd_2205_);
if (v___x_2278_ == 0)
{
v___y_2216_ = v___x_2270_;
v___y_2217_ = v___x_2277_;
v___y_2218_ = v___x_2274_;
v___y_2219_ = v___x_2266_;
v___y_2220_ = v_enc_2262_;
v___y_2221_ = v_parent_2263_;
v___y_2222_ = v___x_2260_;
goto v___jp_2215_;
}
else
{
uint32_t v___x_2279_; 
v___x_2279_ = 1;
v___y_2216_ = v___x_2270_;
v___y_2217_ = v___x_2277_;
v___y_2218_ = v___x_2274_;
v___y_2219_ = v___x_2266_;
v___y_2220_ = v_enc_2262_;
v___y_2221_ = v_parent_2263_;
v___y_2222_ = v___x_2279_;
goto v___jp_2215_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__1___boxed(lean_object* v___x_2290_, lean_object* v_as_2291_, lean_object* v_sz_2292_, lean_object* v_i_2293_, lean_object* v_b_2294_){
_start:
{
uint32_t v___x_5813__boxed_2295_; size_t v_sz_boxed_2296_; size_t v_i_boxed_2297_; lean_object* v_res_2298_; 
v___x_5813__boxed_2295_ = lean_unbox_uint32(v___x_2290_);
lean_dec(v___x_2290_);
v_sz_boxed_2296_ = lean_unbox_usize(v_sz_2292_);
lean_dec(v_sz_2292_);
v_i_boxed_2297_ = lean_unbox_usize(v_i_2293_);
lean_dec(v_i_2293_);
v_res_2298_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__1(v___x_5813__boxed_2295_, v_as_2291_, v_sz_boxed_2296_, v_i_boxed_2297_, v_b_2294_);
lean_dec_ref(v_as_2291_);
return v_res_2298_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_Ilean_encodeBody_spec__4(lean_object* v_init_2299_, lean_object* v_x_2300_){
_start:
{
if (lean_obj_tag(v_x_2300_) == 0)
{
lean_object* v_k_2301_; lean_object* v_v_2302_; lean_object* v_l_2303_; lean_object* v_r_2304_; lean_object* v___x_2305_; lean_object* v_a_2306_; lean_object* v_snd_2307_; lean_object* v_snd_2308_; lean_object* v_snd_2309_; lean_object* v_fst_2310_; lean_object* v___x_2312_; uint8_t v_isShared_2313_; uint8_t v_isSharedCheck_2457_; 
v_k_2301_ = lean_ctor_get(v_x_2300_, 1);
lean_inc(v_k_2301_);
v_v_2302_ = lean_ctor_get(v_x_2300_, 2);
lean_inc(v_v_2302_);
v_l_2303_ = lean_ctor_get(v_x_2300_, 3);
lean_inc(v_l_2303_);
v_r_2304_ = lean_ctor_get(v_x_2300_, 4);
lean_inc(v_r_2304_);
lean_dec_ref_known(v_x_2300_, 5);
v___x_2305_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_Ilean_encodeBody_spec__4(v_init_2299_, v_l_2303_);
v_a_2306_ = lean_ctor_get(v___x_2305_, 0);
lean_inc(v_a_2306_);
lean_dec_ref(v___x_2305_);
v_snd_2307_ = lean_ctor_get(v_a_2306_, 1);
lean_inc(v_snd_2307_);
v_snd_2308_ = lean_ctor_get(v_snd_2307_, 1);
lean_inc(v_snd_2308_);
v_snd_2309_ = lean_ctor_get(v_snd_2308_, 1);
lean_inc(v_snd_2309_);
v_fst_2310_ = lean_ctor_get(v_a_2306_, 0);
v_isSharedCheck_2457_ = !lean_is_exclusive(v_a_2306_);
if (v_isSharedCheck_2457_ == 0)
{
lean_object* v_unused_2458_; 
v_unused_2458_ = lean_ctor_get(v_a_2306_, 1);
lean_dec(v_unused_2458_);
v___x_2312_ = v_a_2306_;
v_isShared_2313_ = v_isSharedCheck_2457_;
goto v_resetjp_2311_;
}
else
{
lean_inc(v_fst_2310_);
lean_dec(v_a_2306_);
v___x_2312_ = lean_box(0);
v_isShared_2313_ = v_isSharedCheck_2457_;
goto v_resetjp_2311_;
}
v_resetjp_2311_:
{
lean_object* v_fst_2314_; lean_object* v___x_2316_; uint8_t v_isShared_2317_; uint8_t v_isSharedCheck_2455_; 
v_fst_2314_ = lean_ctor_get(v_snd_2307_, 0);
v_isSharedCheck_2455_ = !lean_is_exclusive(v_snd_2307_);
if (v_isSharedCheck_2455_ == 0)
{
lean_object* v_unused_2456_; 
v_unused_2456_ = lean_ctor_get(v_snd_2307_, 1);
lean_dec(v_unused_2456_);
v___x_2316_ = v_snd_2307_;
v_isShared_2317_ = v_isSharedCheck_2455_;
goto v_resetjp_2315_;
}
else
{
lean_inc(v_fst_2314_);
lean_dec(v_snd_2307_);
v___x_2316_ = lean_box(0);
v_isShared_2317_ = v_isSharedCheck_2455_;
goto v_resetjp_2315_;
}
v_resetjp_2315_:
{
lean_object* v_fst_2318_; lean_object* v___x_2320_; uint8_t v_isShared_2321_; uint8_t v_isSharedCheck_2453_; 
v_fst_2318_ = lean_ctor_get(v_snd_2308_, 0);
v_isSharedCheck_2453_ = !lean_is_exclusive(v_snd_2308_);
if (v_isSharedCheck_2453_ == 0)
{
lean_object* v_unused_2454_; 
v_unused_2454_ = lean_ctor_get(v_snd_2308_, 1);
lean_dec(v_unused_2454_);
v___x_2320_ = v_snd_2308_;
v_isShared_2321_ = v_isSharedCheck_2453_;
goto v_resetjp_2319_;
}
else
{
lean_inc(v_fst_2318_);
lean_dec(v_snd_2308_);
v___x_2320_ = lean_box(0);
v_isShared_2321_ = v_isSharedCheck_2453_;
goto v_resetjp_2319_;
}
v_resetjp_2319_:
{
lean_object* v_fst_2322_; lean_object* v_snd_2323_; lean_object* v___x_2325_; uint8_t v_isShared_2326_; uint8_t v_isSharedCheck_2452_; 
v_fst_2322_ = lean_ctor_get(v_snd_2309_, 0);
v_snd_2323_ = lean_ctor_get(v_snd_2309_, 1);
v_isSharedCheck_2452_ = !lean_is_exclusive(v_snd_2309_);
if (v_isSharedCheck_2452_ == 0)
{
v___x_2325_ = v_snd_2309_;
v_isShared_2326_ = v_isSharedCheck_2452_;
goto v_resetjp_2324_;
}
else
{
lean_inc(v_snd_2323_);
lean_inc(v_fst_2322_);
lean_dec(v_snd_2309_);
v___x_2325_ = lean_box(0);
v_isShared_2326_ = v_isSharedCheck_2452_;
goto v_resetjp_2324_;
}
v_resetjp_2324_:
{
lean_object* v___y_2328_; lean_object* v___y_2329_; lean_object* v___y_2330_; uint32_t v_fst_2371_; lean_object* v_fst_2372_; lean_object* v_snd_2373_; 
if (lean_obj_tag(v_k_2301_) == 0)
{
lean_object* v_moduleName_2446_; lean_object* v_identName_2447_; uint32_t v___x_2448_; 
v_moduleName_2446_ = lean_ctor_get(v_k_2301_, 0);
lean_inc_ref(v_moduleName_2446_);
v_identName_2447_ = lean_ctor_get(v_k_2301_, 1);
lean_inc_ref(v_identName_2447_);
lean_dec_ref_known(v_k_2301_, 2);
v___x_2448_ = 0;
v_fst_2371_ = v___x_2448_;
v_fst_2372_ = v_moduleName_2446_;
v_snd_2373_ = v_identName_2447_;
goto v___jp_2370_;
}
else
{
lean_object* v_moduleName_2449_; lean_object* v_id_2450_; uint32_t v___x_2451_; 
v_moduleName_2449_ = lean_ctor_get(v_k_2301_, 0);
lean_inc_ref(v_moduleName_2449_);
v_id_2450_ = lean_ctor_get(v_k_2301_, 1);
lean_inc_ref(v_id_2450_);
lean_dec_ref_known(v_k_2301_, 2);
v___x_2451_ = 1;
v_fst_2371_ = v___x_2451_;
v_fst_2372_ = v_moduleName_2449_;
v_snd_2373_ = v_id_2450_;
goto v___jp_2370_;
}
v___jp_2327_:
{
lean_object* v___x_2332_; 
if (v_isShared_2326_ == 0)
{
v___x_2332_ = v___x_2325_;
goto v_reusejp_2331_;
}
else
{
lean_object* v_reuseFailAlloc_2369_; 
v_reuseFailAlloc_2369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2369_, 0, v_fst_2322_);
lean_ctor_set(v_reuseFailAlloc_2369_, 1, v_snd_2323_);
v___x_2332_ = v_reuseFailAlloc_2369_;
goto v_reusejp_2331_;
}
v_reusejp_2331_:
{
lean_object* v___x_2334_; 
if (v_isShared_2321_ == 0)
{
lean_ctor_set(v___x_2320_, 1, v___x_2332_);
lean_ctor_set(v___x_2320_, 0, v___y_2328_);
v___x_2334_ = v___x_2320_;
goto v_reusejp_2333_;
}
else
{
lean_object* v_reuseFailAlloc_2368_; 
v_reuseFailAlloc_2368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2368_, 0, v___y_2328_);
lean_ctor_set(v_reuseFailAlloc_2368_, 1, v___x_2332_);
v___x_2334_ = v_reuseFailAlloc_2368_;
goto v_reusejp_2333_;
}
v_reusejp_2333_:
{
size_t v_sz_2335_; size_t v___x_2336_; uint32_t v___x_2337_; lean_object* v___x_2338_; lean_object* v_snd_2339_; lean_object* v_fst_2340_; lean_object* v___x_2342_; uint8_t v_isShared_2343_; uint8_t v_isSharedCheck_2367_; 
v_sz_2335_ = lean_array_size(v___y_2330_);
v___x_2336_ = ((size_t)0ULL);
v___x_2337_ = lean_unbox_uint32(v_fst_2318_);
v___x_2338_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__1(v___x_2337_, v___y_2330_, v_sz_2335_, v___x_2336_, v___x_2334_);
lean_dec_ref(v___y_2330_);
v_snd_2339_ = lean_ctor_get(v___x_2338_, 1);
v_fst_2340_ = lean_ctor_get(v___x_2338_, 0);
v_isSharedCheck_2367_ = !lean_is_exclusive(v___x_2338_);
if (v_isSharedCheck_2367_ == 0)
{
v___x_2342_ = v___x_2338_;
v_isShared_2343_ = v_isSharedCheck_2367_;
goto v_resetjp_2341_;
}
else
{
lean_inc(v_snd_2339_);
lean_inc(v_fst_2340_);
lean_dec(v___x_2338_);
v___x_2342_ = lean_box(0);
v_isShared_2343_ = v_isSharedCheck_2367_;
goto v_resetjp_2341_;
}
v_resetjp_2341_:
{
lean_object* v_fst_2344_; lean_object* v_snd_2345_; lean_object* v___x_2347_; uint8_t v_isShared_2348_; uint8_t v_isSharedCheck_2366_; 
v_fst_2344_ = lean_ctor_get(v_snd_2339_, 0);
v_snd_2345_ = lean_ctor_get(v_snd_2339_, 1);
v_isSharedCheck_2366_ = !lean_is_exclusive(v_snd_2339_);
if (v_isSharedCheck_2366_ == 0)
{
v___x_2347_ = v_snd_2339_;
v_isShared_2348_ = v_isSharedCheck_2366_;
goto v_resetjp_2346_;
}
else
{
lean_inc(v_snd_2345_);
lean_inc(v_fst_2344_);
lean_dec(v_snd_2339_);
v___x_2347_ = lean_box(0);
v_isShared_2348_ = v_isSharedCheck_2366_;
goto v_resetjp_2346_;
}
v_resetjp_2346_:
{
uint32_t v___x_2349_; uint32_t v___x_2350_; uint32_t v___x_2351_; lean_object* v___x_2353_; 
v___x_2349_ = 1;
v___x_2350_ = lean_unbox_uint32(v_fst_2318_);
lean_dec(v_fst_2318_);
v___x_2351_ = lean_uint32_add(v___x_2350_, v___x_2349_);
if (v_isShared_2348_ == 0)
{
v___x_2353_ = v___x_2347_;
goto v_reusejp_2352_;
}
else
{
lean_object* v_reuseFailAlloc_2365_; 
v_reuseFailAlloc_2365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2365_, 0, v_fst_2344_);
lean_ctor_set(v_reuseFailAlloc_2365_, 1, v_snd_2345_);
v___x_2353_ = v_reuseFailAlloc_2365_;
goto v_reusejp_2352_;
}
v_reusejp_2352_:
{
lean_object* v___x_2354_; lean_object* v___x_2356_; 
v___x_2354_ = lean_box_uint32(v___x_2351_);
if (v_isShared_2343_ == 0)
{
lean_ctor_set(v___x_2342_, 1, v___x_2353_);
lean_ctor_set(v___x_2342_, 0, v___x_2354_);
v___x_2356_ = v___x_2342_;
goto v_reusejp_2355_;
}
else
{
lean_object* v_reuseFailAlloc_2364_; 
v_reuseFailAlloc_2364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2364_, 0, v___x_2354_);
lean_ctor_set(v_reuseFailAlloc_2364_, 1, v___x_2353_);
v___x_2356_ = v_reuseFailAlloc_2364_;
goto v_reusejp_2355_;
}
v_reusejp_2355_:
{
lean_object* v___x_2358_; 
if (v_isShared_2317_ == 0)
{
lean_ctor_set(v___x_2316_, 1, v___x_2356_);
lean_ctor_set(v___x_2316_, 0, v___y_2329_);
v___x_2358_ = v___x_2316_;
goto v_reusejp_2357_;
}
else
{
lean_object* v_reuseFailAlloc_2363_; 
v_reuseFailAlloc_2363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2363_, 0, v___y_2329_);
lean_ctor_set(v_reuseFailAlloc_2363_, 1, v___x_2356_);
v___x_2358_ = v_reuseFailAlloc_2363_;
goto v_reusejp_2357_;
}
v_reusejp_2357_:
{
lean_object* v___x_2360_; 
if (v_isShared_2313_ == 0)
{
lean_ctor_set(v___x_2312_, 1, v___x_2358_);
lean_ctor_set(v___x_2312_, 0, v_fst_2340_);
v___x_2360_ = v___x_2312_;
goto v_reusejp_2359_;
}
else
{
lean_object* v_reuseFailAlloc_2362_; 
v_reuseFailAlloc_2362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2362_, 0, v_fst_2340_);
lean_ctor_set(v_reuseFailAlloc_2362_, 1, v___x_2358_);
v___x_2360_ = v_reuseFailAlloc_2362_;
goto v_reusejp_2359_;
}
v_reusejp_2359_:
{
v_init_2299_ = v___x_2360_;
v_x_2300_ = v_r_2304_;
goto _start;
}
}
}
}
}
}
}
}
}
v___jp_2370_:
{
lean_object* v___x_2374_; lean_object* v_fst_2375_; lean_object* v_snd_2376_; lean_object* v___x_2377_; lean_object* v_fst_2378_; lean_object* v_snd_2379_; lean_object* v___x_2381_; uint8_t v_isShared_2382_; uint8_t v_isSharedCheck_2445_; 
v___x_2374_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern(v_fst_2310_, v_fst_2372_);
v_fst_2375_ = lean_ctor_get(v___x_2374_, 0);
lean_inc(v_fst_2375_);
v_snd_2376_ = lean_ctor_get(v___x_2374_, 1);
lean_inc(v_snd_2376_);
lean_dec_ref(v___x_2374_);
v___x_2377_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern(v_snd_2376_, v_snd_2373_);
v_fst_2378_ = lean_ctor_get(v___x_2377_, 0);
v_snd_2379_ = lean_ctor_get(v___x_2377_, 1);
v_isSharedCheck_2445_ = !lean_is_exclusive(v___x_2377_);
if (v_isSharedCheck_2445_ == 0)
{
v___x_2381_ = v___x_2377_;
v_isShared_2382_ = v_isSharedCheck_2445_;
goto v_resetjp_2380_;
}
else
{
lean_inc(v_snd_2379_);
lean_inc(v_fst_2378_);
lean_dec(v___x_2377_);
v___x_2381_ = lean_box(0);
v_isShared_2382_ = v_isSharedCheck_2445_;
goto v_resetjp_2380_;
}
v_resetjp_2380_:
{
uint8_t v___x_2383_; uint32_t v___x_2384_; uint32_t v___x_2385_; uint32_t v___x_2386_; uint32_t v___x_2387_; uint32_t v___x_2388_; uint32_t v___x_2389_; uint32_t v___x_2390_; uint8_t v___x_2391_; uint32_t v___x_2392_; uint32_t v___x_2393_; uint32_t v___x_2394_; uint32_t v___x_2395_; uint32_t v___x_2396_; uint8_t v___x_2397_; uint32_t v___x_2398_; uint32_t v___x_2399_; lean_object* v_definition_x3f_2400_; lean_object* v_usages_2401_; uint32_t v___x_2402_; uint32_t v___x_2403_; uint32_t v___x_2404_; uint32_t v___x_2405_; lean_object* v___x_2406_; uint8_t v___x_2407_; lean_object* v___x_2408_; uint8_t v___x_2409_; lean_object* v___x_2410_; uint8_t v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; uint8_t v___x_2414_; lean_object* v___x_2415_; uint8_t v___x_2416_; lean_object* v___x_2417_; uint8_t v___x_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; uint8_t v___x_2421_; lean_object* v___x_2422_; uint8_t v___x_2423_; lean_object* v___x_2424_; uint32_t v___x_2425_; uint32_t v___x_2426_; uint8_t v___x_2427_; lean_object* v___x_2428_; 
v___x_2383_ = lean_uint32_to_uint8(v_fst_2371_);
v___x_2384_ = 8;
v___x_2385_ = lean_uint32_shift_right(v_fst_2371_, v___x_2384_);
v___x_2386_ = 16;
v___x_2387_ = lean_uint32_shift_right(v_fst_2371_, v___x_2386_);
v___x_2388_ = 24;
v___x_2389_ = lean_uint32_shift_right(v_fst_2371_, v___x_2388_);
v___x_2390_ = lean_unbox_uint32(v_fst_2375_);
v___x_2391_ = lean_uint32_to_uint8(v___x_2390_);
v___x_2392_ = lean_unbox_uint32(v_fst_2375_);
v___x_2393_ = lean_uint32_shift_right(v___x_2392_, v___x_2384_);
v___x_2394_ = lean_unbox_uint32(v_fst_2375_);
v___x_2395_ = lean_uint32_shift_right(v___x_2394_, v___x_2386_);
v___x_2396_ = lean_unbox_uint32(v_fst_2378_);
v___x_2397_ = lean_uint32_to_uint8(v___x_2396_);
v___x_2398_ = lean_unbox_uint32(v_fst_2378_);
v___x_2399_ = lean_uint32_shift_right(v___x_2398_, v___x_2384_);
v_definition_x3f_2400_ = lean_ctor_get(v_v_2302_, 0);
lean_inc(v_definition_x3f_2400_);
v_usages_2401_ = lean_ctor_get(v_v_2302_, 1);
lean_inc_ref(v_usages_2401_);
lean_dec(v_v_2302_);
v___x_2402_ = lean_unbox_uint32(v_fst_2375_);
lean_dec(v_fst_2375_);
v___x_2403_ = lean_uint32_shift_right(v___x_2402_, v___x_2388_);
v___x_2404_ = lean_unbox_uint32(v_fst_2378_);
v___x_2405_ = lean_uint32_shift_right(v___x_2404_, v___x_2386_);
v___x_2406_ = lean_byte_array_push(v_fst_2314_, v___x_2383_);
v___x_2407_ = lean_uint32_to_uint8(v___x_2385_);
v___x_2408_ = lean_byte_array_push(v___x_2406_, v___x_2407_);
v___x_2409_ = lean_uint32_to_uint8(v___x_2387_);
v___x_2410_ = lean_byte_array_push(v___x_2408_, v___x_2409_);
v___x_2411_ = lean_uint32_to_uint8(v___x_2389_);
v___x_2412_ = lean_byte_array_push(v___x_2410_, v___x_2411_);
v___x_2413_ = lean_byte_array_push(v___x_2412_, v___x_2391_);
v___x_2414_ = lean_uint32_to_uint8(v___x_2393_);
v___x_2415_ = lean_byte_array_push(v___x_2413_, v___x_2414_);
v___x_2416_ = lean_uint32_to_uint8(v___x_2395_);
v___x_2417_ = lean_byte_array_push(v___x_2415_, v___x_2416_);
v___x_2418_ = lean_uint32_to_uint8(v___x_2403_);
v___x_2419_ = lean_byte_array_push(v___x_2417_, v___x_2418_);
v___x_2420_ = lean_byte_array_push(v___x_2419_, v___x_2397_);
v___x_2421_ = lean_uint32_to_uint8(v___x_2399_);
v___x_2422_ = lean_byte_array_push(v___x_2420_, v___x_2421_);
v___x_2423_ = lean_uint32_to_uint8(v___x_2405_);
v___x_2424_ = lean_byte_array_push(v___x_2422_, v___x_2423_);
v___x_2425_ = lean_unbox_uint32(v_fst_2378_);
lean_dec(v_fst_2378_);
v___x_2426_ = lean_uint32_shift_right(v___x_2425_, v___x_2388_);
v___x_2427_ = lean_uint32_to_uint8(v___x_2426_);
v___x_2428_ = lean_byte_array_push(v___x_2424_, v___x_2427_);
if (lean_obj_tag(v_definition_x3f_2400_) == 0)
{
size_t v_sz_2429_; size_t v___x_2430_; lean_object* v___x_2431_; 
lean_del_object(v___x_2381_);
v_sz_2429_ = lean_array_size(v_usages_2401_);
v___x_2430_ = ((size_t)0ULL);
v___x_2431_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Ilean_encodeBody_spec__2(v_sz_2429_, v___x_2430_, v_usages_2401_);
v___y_2328_ = v_snd_2379_;
v___y_2329_ = v___x_2428_;
v___y_2330_ = v___x_2431_;
goto v___jp_2327_;
}
else
{
lean_object* v_val_2432_; uint8_t v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2436_; 
v_val_2432_ = lean_ctor_get(v_definition_x3f_2400_, 0);
lean_inc(v_val_2432_);
lean_dec_ref_known(v_definition_x3f_2400_, 1);
v___x_2433_ = 1;
v___x_2434_ = lean_box(v___x_2433_);
if (v_isShared_2382_ == 0)
{
lean_ctor_set(v___x_2381_, 1, v___x_2434_);
lean_ctor_set(v___x_2381_, 0, v_val_2432_);
v___x_2436_ = v___x_2381_;
goto v_reusejp_2435_;
}
else
{
lean_object* v_reuseFailAlloc_2444_; 
v_reuseFailAlloc_2444_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2444_, 0, v_val_2432_);
lean_ctor_set(v_reuseFailAlloc_2444_, 1, v___x_2434_);
v___x_2436_ = v_reuseFailAlloc_2444_;
goto v_reusejp_2435_;
}
v_reusejp_2435_:
{
lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; size_t v_sz_2440_; size_t v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; 
v___x_2437_ = lean_unsigned_to_nat(1u);
v___x_2438_ = lean_mk_empty_array_with_capacity(v___x_2437_);
v___x_2439_ = lean_array_push(v___x_2438_, v___x_2436_);
v_sz_2440_ = lean_array_size(v_usages_2401_);
v___x_2441_ = ((size_t)0ULL);
v___x_2442_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Ilean_encodeBody_spec__2(v_sz_2440_, v___x_2441_, v_usages_2401_);
v___x_2443_ = l_Array_append___redArg(v___x_2439_, v___x_2442_);
lean_dec_ref(v___x_2442_);
v___y_2328_ = v_snd_2379_;
v___y_2329_ = v___x_2428_;
v___y_2330_ = v___x_2443_;
goto v___jp_2327_;
}
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_2459_; 
v___x_2459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2459_, 0, v_init_2299_);
return v___x_2459_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__0(lean_object* v_as_2460_, size_t v_sz_2461_, size_t v_i_2462_, lean_object* v_b_2463_){
_start:
{
uint8_t v___x_2464_; 
v___x_2464_ = lean_usize_dec_lt(v_i_2462_, v_sz_2461_);
if (v___x_2464_ == 0)
{
return v_b_2463_;
}
else
{
lean_object* v_fst_2465_; lean_object* v_snd_2466_; lean_object* v_a_2467_; lean_object* v_module_2468_; uint8_t v_isPrivate_2469_; uint8_t v_isAll_2470_; uint8_t v_isMeta_2471_; lean_object* v___x_2472_; lean_object* v_fst_2473_; lean_object* v_snd_2474_; lean_object* v___x_2476_; uint8_t v_isShared_2477_; uint8_t v_isSharedCheck_2529_; 
v_fst_2465_ = lean_ctor_get(v_b_2463_, 0);
lean_inc(v_fst_2465_);
v_snd_2466_ = lean_ctor_get(v_b_2463_, 1);
lean_inc(v_snd_2466_);
lean_dec_ref(v_b_2463_);
v_a_2467_ = lean_array_uget_borrowed(v_as_2460_, v_i_2462_);
v_module_2468_ = lean_ctor_get(v_a_2467_, 0);
v_isPrivate_2469_ = lean_ctor_get_uint8(v_a_2467_, sizeof(void*)*1);
v_isAll_2470_ = lean_ctor_get_uint8(v_a_2467_, sizeof(void*)*1 + 1);
v_isMeta_2471_ = lean_ctor_get_uint8(v_a_2467_, sizeof(void*)*1 + 2);
lean_inc_ref(v_module_2468_);
v___x_2472_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern(v_fst_2465_, v_module_2468_);
v_fst_2473_ = lean_ctor_get(v___x_2472_, 0);
v_snd_2474_ = lean_ctor_get(v___x_2472_, 1);
v_isSharedCheck_2529_ = !lean_is_exclusive(v___x_2472_);
if (v_isSharedCheck_2529_ == 0)
{
v___x_2476_ = v___x_2472_;
v_isShared_2477_ = v_isSharedCheck_2529_;
goto v_resetjp_2475_;
}
else
{
lean_inc(v_snd_2474_);
lean_inc(v_fst_2473_);
lean_dec(v___x_2472_);
v___x_2476_ = lean_box(0);
v_isShared_2477_ = v_isSharedCheck_2529_;
goto v_resetjp_2475_;
}
v_resetjp_2475_:
{
uint32_t v___y_2479_; uint32_t v___y_2480_; uint32_t v___y_2518_; uint32_t v___y_2519_; uint32_t v___y_2524_; 
if (v_isPrivate_2469_ == 0)
{
uint32_t v___x_2527_; 
v___x_2527_ = 0;
v___y_2524_ = v___x_2527_;
goto v___jp_2523_;
}
else
{
uint32_t v___x_2528_; 
v___x_2528_ = 1;
v___y_2524_ = v___x_2528_;
goto v___jp_2523_;
}
v___jp_2478_:
{
uint32_t v___x_2481_; uint32_t v___x_2482_; uint8_t v___x_2483_; lean_object* v___x_2484_; uint32_t v___x_2485_; uint32_t v___x_2486_; uint32_t v___x_2487_; uint8_t v___x_2488_; lean_object* v___x_2489_; uint32_t v___x_2490_; uint32_t v___x_2491_; uint32_t v___x_2492_; uint8_t v___x_2493_; lean_object* v___x_2494_; uint32_t v___x_2495_; uint32_t v___x_2496_; uint32_t v___x_2497_; uint8_t v___x_2498_; lean_object* v___x_2499_; uint8_t v___x_2500_; lean_object* v___x_2501_; uint32_t v___x_2502_; uint8_t v___x_2503_; lean_object* v___x_2504_; uint32_t v___x_2505_; uint8_t v___x_2506_; lean_object* v___x_2507_; uint32_t v___x_2508_; uint8_t v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2512_; 
v___x_2481_ = lean_uint32_lor(v___y_2479_, v___y_2480_);
v___x_2482_ = lean_unbox_uint32(v_fst_2473_);
v___x_2483_ = lean_uint32_to_uint8(v___x_2482_);
v___x_2484_ = lean_byte_array_push(v_snd_2466_, v___x_2483_);
v___x_2485_ = 8;
v___x_2486_ = lean_unbox_uint32(v_fst_2473_);
v___x_2487_ = lean_uint32_shift_right(v___x_2486_, v___x_2485_);
v___x_2488_ = lean_uint32_to_uint8(v___x_2487_);
v___x_2489_ = lean_byte_array_push(v___x_2484_, v___x_2488_);
v___x_2490_ = 16;
v___x_2491_ = lean_unbox_uint32(v_fst_2473_);
v___x_2492_ = lean_uint32_shift_right(v___x_2491_, v___x_2490_);
v___x_2493_ = lean_uint32_to_uint8(v___x_2492_);
v___x_2494_ = lean_byte_array_push(v___x_2489_, v___x_2493_);
v___x_2495_ = 24;
v___x_2496_ = lean_unbox_uint32(v_fst_2473_);
lean_dec(v_fst_2473_);
v___x_2497_ = lean_uint32_shift_right(v___x_2496_, v___x_2495_);
v___x_2498_ = lean_uint32_to_uint8(v___x_2497_);
v___x_2499_ = lean_byte_array_push(v___x_2494_, v___x_2498_);
v___x_2500_ = lean_uint32_to_uint8(v___x_2481_);
v___x_2501_ = lean_byte_array_push(v___x_2499_, v___x_2500_);
v___x_2502_ = lean_uint32_shift_right(v___x_2481_, v___x_2485_);
v___x_2503_ = lean_uint32_to_uint8(v___x_2502_);
v___x_2504_ = lean_byte_array_push(v___x_2501_, v___x_2503_);
v___x_2505_ = lean_uint32_shift_right(v___x_2481_, v___x_2490_);
v___x_2506_ = lean_uint32_to_uint8(v___x_2505_);
v___x_2507_ = lean_byte_array_push(v___x_2504_, v___x_2506_);
v___x_2508_ = lean_uint32_shift_right(v___x_2481_, v___x_2495_);
v___x_2509_ = lean_uint32_to_uint8(v___x_2508_);
v___x_2510_ = lean_byte_array_push(v___x_2507_, v___x_2509_);
if (v_isShared_2477_ == 0)
{
lean_ctor_set(v___x_2476_, 1, v___x_2510_);
lean_ctor_set(v___x_2476_, 0, v_snd_2474_);
v___x_2512_ = v___x_2476_;
goto v_reusejp_2511_;
}
else
{
lean_object* v_reuseFailAlloc_2516_; 
v_reuseFailAlloc_2516_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2516_, 0, v_snd_2474_);
lean_ctor_set(v_reuseFailAlloc_2516_, 1, v___x_2510_);
v___x_2512_ = v_reuseFailAlloc_2516_;
goto v_reusejp_2511_;
}
v_reusejp_2511_:
{
size_t v___x_2513_; size_t v___x_2514_; 
v___x_2513_ = ((size_t)1ULL);
v___x_2514_ = lean_usize_add(v_i_2462_, v___x_2513_);
v_i_2462_ = v___x_2514_;
v_b_2463_ = v___x_2512_;
goto _start;
}
}
v___jp_2517_:
{
uint32_t v___x_2520_; 
v___x_2520_ = lean_uint32_lor(v___y_2518_, v___y_2519_);
if (v_isMeta_2471_ == 0)
{
uint32_t v___x_2521_; 
v___x_2521_ = 0;
v___y_2479_ = v___x_2520_;
v___y_2480_ = v___x_2521_;
goto v___jp_2478_;
}
else
{
uint32_t v___x_2522_; 
v___x_2522_ = 4;
v___y_2479_ = v___x_2520_;
v___y_2480_ = v___x_2522_;
goto v___jp_2478_;
}
}
v___jp_2523_:
{
if (v_isAll_2470_ == 0)
{
uint32_t v___x_2525_; 
v___x_2525_ = 0;
v___y_2518_ = v___y_2524_;
v___y_2519_ = v___x_2525_;
goto v___jp_2517_;
}
else
{
uint32_t v___x_2526_; 
v___x_2526_ = 2;
v___y_2518_ = v___y_2524_;
v___y_2519_ = v___x_2526_;
goto v___jp_2517_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__0___boxed(lean_object* v_as_2530_, lean_object* v_sz_2531_, lean_object* v_i_2532_, lean_object* v_b_2533_){
_start:
{
size_t v_sz_boxed_2534_; size_t v_i_boxed_2535_; lean_object* v_res_2536_; 
v_sz_boxed_2534_ = lean_unbox_usize(v_sz_2531_);
lean_dec(v_sz_2531_);
v_i_boxed_2535_ = lean_unbox_usize(v_i_2532_);
lean_dec(v_i_2532_);
v_res_2536_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__0(v_as_2530_, v_sz_boxed_2534_, v_i_boxed_2535_, v_b_2533_);
lean_dec_ref(v_as_2530_);
return v_res_2536_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeBody___closed__0(void){
_start:
{
lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; 
v___x_2537_ = lean_box(0);
v___x_2538_ = lean_unsigned_to_nat(16u);
v___x_2539_ = lean_mk_array(v___x_2538_, v___x_2537_);
return v___x_2539_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeBody___closed__1(void){
_start:
{
lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; 
v___x_2540_ = lean_obj_once(&l_Lean_Server_Ilean_encodeBody___closed__0, &l_Lean_Server_Ilean_encodeBody___closed__0_once, _init_l_Lean_Server_Ilean_encodeBody___closed__0);
v___x_2541_ = lean_unsigned_to_nat(0u);
v___x_2542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2542_, 0, v___x_2541_);
lean_ctor_set(v___x_2542_, 1, v___x_2540_);
return v___x_2542_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeBody___closed__3(void){
_start:
{
lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v_enc_2547_; 
v___x_2545_ = ((lean_object*)(l_Lean_Server_Ilean_encodeBody___closed__2));
v___x_2546_ = lean_obj_once(&l_Lean_Server_Ilean_encodeBody___closed__1, &l_Lean_Server_Ilean_encodeBody___closed__1_once, _init_l_Lean_Server_Ilean_encodeBody___closed__1);
v_enc_2547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_enc_2547_, 0, v___x_2546_);
lean_ctor_set(v_enc_2547_, 1, v___x_2545_);
return v_enc_2547_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeBody___closed__5___boxed__const__1(void){
_start:
{
uint32_t v___x_2549_; lean_object* v___x_2550_; 
v___x_2549_ = 0;
v___x_2550_ = lean_box_uint32(v___x_2549_);
return v___x_2550_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeBody___closed__5(void){
_start:
{
lean_object* v_imports_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; 
v_imports_2551_ = l_ByteArray_empty;
v___x_2552_ = l_Lean_Server_Ilean_encodeBody___closed__5___boxed__const__1;
v___x_2553_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2553_, 0, v_imports_2551_);
lean_ctor_set(v___x_2553_, 1, v___x_2552_);
return v___x_2553_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeBody___closed__6(void){
_start:
{
lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; 
v___x_2554_ = lean_obj_once(&l_Lean_Server_Ilean_encodeBody___closed__5, &l_Lean_Server_Ilean_encodeBody___closed__5_once, _init_l_Lean_Server_Ilean_encodeBody___closed__5);
v___x_2555_ = l_Lean_Server_Ilean_encodeBody___closed__5___boxed__const__1;
v___x_2556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2556_, 0, v___x_2555_);
lean_ctor_set(v___x_2556_, 1, v___x_2554_);
return v___x_2556_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeBody___closed__7(void){
_start:
{
lean_object* v___x_2557_; lean_object* v_imports_2558_; lean_object* v___x_2559_; 
v___x_2557_ = lean_obj_once(&l_Lean_Server_Ilean_encodeBody___closed__6, &l_Lean_Server_Ilean_encodeBody___closed__6_once, _init_l_Lean_Server_Ilean_encodeBody___closed__6);
v_imports_2558_ = l_ByteArray_empty;
v___x_2559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2559_, 0, v_imports_2558_);
lean_ctor_set(v___x_2559_, 1, v___x_2557_);
return v___x_2559_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encodeBody(lean_object* v_ilean_2560_){
_start:
{
lean_object* v_module_2561_; lean_object* v_directImports_2562_; lean_object* v_references_2563_; lean_object* v_decls_2564_; lean_object* v___x_2565_; lean_object* v_enc_2566_; uint8_t v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v_fst_2570_; lean_object* v_snd_2571_; lean_object* v___x_2573_; uint8_t v_isShared_2574_; uint8_t v_isSharedCheck_2723_; 
v_module_2561_ = lean_ctor_get(v_ilean_2560_, 0);
lean_inc(v_module_2561_);
v_directImports_2562_ = lean_ctor_get(v_ilean_2560_, 1);
lean_inc_ref(v_directImports_2562_);
v_references_2563_ = lean_ctor_get(v_ilean_2560_, 2);
lean_inc(v_references_2563_);
v_decls_2564_ = lean_ctor_get(v_ilean_2560_, 3);
lean_inc(v_decls_2564_);
lean_dec_ref(v_ilean_2560_);
v___x_2565_ = lean_unsigned_to_nat(0u);
v_enc_2566_ = lean_obj_once(&l_Lean_Server_Ilean_encodeBody___closed__3, &l_Lean_Server_Ilean_encodeBody___closed__3_once, _init_l_Lean_Server_Ilean_encodeBody___closed__3);
v___x_2567_ = 1;
v___x_2568_ = l_Lean_Name_toString(v_module_2561_, v___x_2567_);
v___x_2569_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern(v_enc_2566_, v___x_2568_);
v_fst_2570_ = lean_ctor_get(v___x_2569_, 0);
v_snd_2571_ = lean_ctor_get(v___x_2569_, 1);
v_isSharedCheck_2723_ = !lean_is_exclusive(v___x_2569_);
if (v_isSharedCheck_2723_ == 0)
{
v___x_2573_ = v___x_2569_;
v_isShared_2574_ = v_isSharedCheck_2723_;
goto v_resetjp_2572_;
}
else
{
lean_inc(v_snd_2571_);
lean_inc(v_fst_2570_);
lean_dec(v___x_2569_);
v___x_2573_ = lean_box(0);
v_isShared_2574_ = v_isSharedCheck_2723_;
goto v_resetjp_2572_;
}
v_resetjp_2572_:
{
lean_object* v_imports_2575_; lean_object* v___x_2577_; 
v_imports_2575_ = l_ByteArray_empty;
if (v_isShared_2574_ == 0)
{
lean_ctor_set(v___x_2573_, 1, v_imports_2575_);
lean_ctor_set(v___x_2573_, 0, v_snd_2571_);
v___x_2577_ = v___x_2573_;
goto v_reusejp_2576_;
}
else
{
lean_object* v_reuseFailAlloc_2722_; 
v_reuseFailAlloc_2722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2722_, 0, v_snd_2571_);
lean_ctor_set(v_reuseFailAlloc_2722_, 1, v_imports_2575_);
v___x_2577_ = v_reuseFailAlloc_2722_;
goto v_reusejp_2576_;
}
v_reusejp_2576_:
{
size_t v_sz_2578_; size_t v___x_2579_; lean_object* v___x_2580_; lean_object* v_fst_2581_; lean_object* v_snd_2582_; lean_object* v___x_2584_; uint8_t v_isShared_2585_; uint8_t v_isSharedCheck_2721_; 
v_sz_2578_ = lean_array_size(v_directImports_2562_);
v___x_2579_ = ((size_t)0ULL);
v___x_2580_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__0(v_directImports_2562_, v_sz_2578_, v___x_2579_, v___x_2577_);
v_fst_2581_ = lean_ctor_get(v___x_2580_, 0);
v_snd_2582_ = lean_ctor_get(v___x_2580_, 1);
v_isSharedCheck_2721_ = !lean_is_exclusive(v___x_2580_);
if (v_isSharedCheck_2721_ == 0)
{
v___x_2584_ = v___x_2580_;
v_isShared_2585_ = v_isSharedCheck_2721_;
goto v_resetjp_2583_;
}
else
{
lean_inc(v_snd_2582_);
lean_inc(v_fst_2581_);
lean_dec(v___x_2580_);
v___x_2584_ = lean_box(0);
v_isShared_2585_ = v_isSharedCheck_2721_;
goto v_resetjp_2583_;
}
v_resetjp_2583_:
{
lean_object* v___f_2586_; lean_object* v___x_2587_; lean_object* v___y_2589_; lean_object* v___x_2715_; lean_object* v___x_2717_; 
v___f_2586_ = ((lean_object*)(l_Lean_Server_Ilean_encodeBody___closed__4));
v___x_2587_ = lean_obj_once(&l_Lean_Server_Ilean_encodeBody___closed__5, &l_Lean_Server_Ilean_encodeBody___closed__5_once, _init_l_Lean_Server_Ilean_encodeBody___closed__5);
v___x_2715_ = lean_obj_once(&l_Lean_Server_Ilean_encodeBody___closed__7, &l_Lean_Server_Ilean_encodeBody___closed__7_once, _init_l_Lean_Server_Ilean_encodeBody___closed__7);
if (v_isShared_2585_ == 0)
{
lean_ctor_set(v___x_2584_, 1, v___x_2715_);
v___x_2717_ = v___x_2584_;
goto v_reusejp_2716_;
}
else
{
lean_object* v_reuseFailAlloc_2720_; 
v_reuseFailAlloc_2720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2720_, 0, v_fst_2581_);
lean_ctor_set(v_reuseFailAlloc_2720_, 1, v___x_2715_);
v___x_2717_ = v_reuseFailAlloc_2720_;
goto v_reusejp_2716_;
}
v___jp_2588_:
{
lean_object* v_snd_2590_; lean_object* v_snd_2591_; lean_object* v_snd_2592_; lean_object* v_fst_2593_; lean_object* v_fst_2594_; lean_object* v_fst_2595_; lean_object* v_fst_2596_; lean_object* v_snd_2597_; lean_object* v___x_2599_; uint8_t v_isShared_2600_; uint8_t v_isSharedCheck_2714_; 
v_snd_2590_ = lean_ctor_get(v___y_2589_, 1);
lean_inc(v_snd_2590_);
v_snd_2591_ = lean_ctor_get(v_snd_2590_, 1);
lean_inc(v_snd_2591_);
v_snd_2592_ = lean_ctor_get(v_snd_2591_, 1);
lean_inc(v_snd_2592_);
v_fst_2593_ = lean_ctor_get(v___y_2589_, 0);
lean_inc(v_fst_2593_);
lean_dec_ref(v___y_2589_);
v_fst_2594_ = lean_ctor_get(v_snd_2590_, 0);
lean_inc(v_fst_2594_);
lean_dec(v_snd_2590_);
v_fst_2595_ = lean_ctor_get(v_snd_2591_, 0);
lean_inc(v_fst_2595_);
lean_dec(v_snd_2591_);
v_fst_2596_ = lean_ctor_get(v_snd_2592_, 0);
v_snd_2597_ = lean_ctor_get(v_snd_2592_, 1);
v_isSharedCheck_2714_ = !lean_is_exclusive(v_snd_2592_);
if (v_isSharedCheck_2714_ == 0)
{
v___x_2599_ = v_snd_2592_;
v_isShared_2600_ = v_isSharedCheck_2714_;
goto v_resetjp_2598_;
}
else
{
lean_inc(v_snd_2597_);
lean_inc(v_fst_2596_);
lean_dec(v_snd_2592_);
v___x_2599_ = lean_box(0);
v_isShared_2600_ = v_isSharedCheck_2714_;
goto v_resetjp_2598_;
}
v_resetjp_2598_:
{
lean_object* v___x_2602_; 
if (v_isShared_2600_ == 0)
{
lean_ctor_set(v___x_2599_, 1, v___x_2587_);
lean_ctor_set(v___x_2599_, 0, v_fst_2593_);
v___x_2602_ = v___x_2599_;
goto v_reusejp_2601_;
}
else
{
lean_object* v_reuseFailAlloc_2713_; 
v_reuseFailAlloc_2713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2713_, 0, v_fst_2593_);
lean_ctor_set(v_reuseFailAlloc_2713_, 1, v___x_2587_);
v___x_2602_ = v_reuseFailAlloc_2713_;
goto v_reusejp_2601_;
}
v_reusejp_2601_:
{
lean_object* v___x_2603_; lean_object* v_snd_2604_; lean_object* v_fst_2605_; lean_object* v_fst_2606_; lean_object* v_snd_2607_; lean_object* v_table_2608_; lean_object* v___x_2609_; uint32_t v___x_2610_; uint8_t v___x_2611_; lean_object* v___x_2612_; uint32_t v___x_2613_; uint32_t v___x_2614_; uint8_t v___x_2615_; lean_object* v___x_2616_; uint32_t v___x_2617_; uint32_t v___x_2618_; uint8_t v___x_2619_; lean_object* v___x_2620_; uint32_t v___x_2621_; uint32_t v___x_2622_; uint8_t v___x_2623_; lean_object* v___x_2624_; size_t v_sz_2625_; lean_object* v___x_2626_; uint32_t v___x_2627_; uint8_t v___x_2628_; lean_object* v___x_2629_; uint32_t v___x_2630_; uint32_t v___x_2631_; uint8_t v___x_2632_; lean_object* v___x_2633_; uint32_t v___x_2634_; uint32_t v___x_2635_; uint8_t v___x_2636_; lean_object* v___x_2637_; uint32_t v___x_2638_; uint32_t v___x_2639_; uint8_t v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; uint32_t v___x_2643_; uint8_t v___x_2644_; lean_object* v___x_2645_; uint32_t v___x_2646_; uint8_t v___x_2647_; lean_object* v___x_2648_; uint32_t v___x_2649_; uint8_t v___x_2650_; lean_object* v___x_2651_; uint32_t v___x_2652_; uint8_t v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; uint8_t v___x_2657_; lean_object* v___x_2658_; uint32_t v___x_2659_; uint8_t v___x_2660_; lean_object* v___x_2661_; uint32_t v___x_2662_; uint32_t v___x_2663_; uint8_t v___x_2664_; lean_object* v___x_2665_; uint32_t v___x_2666_; uint32_t v___x_2667_; uint8_t v___x_2668_; lean_object* v___x_2669_; uint32_t v___x_2670_; uint32_t v___x_2671_; uint8_t v___x_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; uint32_t v___x_2677_; uint8_t v___x_2678_; lean_object* v___x_2679_; uint32_t v___x_2680_; uint32_t v___x_2681_; uint8_t v___x_2682_; lean_object* v___x_2683_; uint32_t v___x_2684_; uint32_t v___x_2685_; uint8_t v___x_2686_; lean_object* v___x_2687_; uint32_t v___x_2688_; uint32_t v___x_2689_; uint8_t v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; uint32_t v___x_2695_; uint8_t v___x_2696_; lean_object* v___x_2697_; uint32_t v___x_2698_; uint32_t v___x_2699_; uint8_t v___x_2700_; lean_object* v___x_2701_; uint32_t v___x_2702_; uint32_t v___x_2703_; uint8_t v___x_2704_; lean_object* v___x_2705_; uint32_t v___x_2706_; uint32_t v___x_2707_; uint8_t v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; 
v___x_2603_ = l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___lam__0(lean_box(0), v_decls_2564_, v___x_2602_, v___f_2586_);
lean_dec(v_decls_2564_);
v_snd_2604_ = lean_ctor_get(v___x_2603_, 1);
lean_inc(v_snd_2604_);
v_fst_2605_ = lean_ctor_get(v___x_2603_, 0);
lean_inc(v_fst_2605_);
lean_dec(v___x_2603_);
v_fst_2606_ = lean_ctor_get(v_snd_2604_, 0);
lean_inc(v_fst_2606_);
v_snd_2607_ = lean_ctor_get(v_snd_2604_, 1);
lean_inc(v_snd_2607_);
lean_dec(v_snd_2604_);
v_table_2608_ = lean_ctor_get(v_fst_2605_, 1);
lean_inc_ref(v_table_2608_);
lean_dec(v_fst_2605_);
v___x_2609_ = lean_array_get_size(v_table_2608_);
v___x_2610_ = lean_uint32_of_nat(v___x_2609_);
v___x_2611_ = lean_uint32_to_uint8(v___x_2610_);
v___x_2612_ = lean_byte_array_push(v_imports_2575_, v___x_2611_);
v___x_2613_ = 8;
v___x_2614_ = lean_uint32_shift_right(v___x_2610_, v___x_2613_);
v___x_2615_ = lean_uint32_to_uint8(v___x_2614_);
v___x_2616_ = lean_byte_array_push(v___x_2612_, v___x_2615_);
v___x_2617_ = 16;
v___x_2618_ = lean_uint32_shift_right(v___x_2610_, v___x_2617_);
v___x_2619_ = lean_uint32_to_uint8(v___x_2618_);
v___x_2620_ = lean_byte_array_push(v___x_2616_, v___x_2619_);
v___x_2621_ = 24;
v___x_2622_ = lean_uint32_shift_right(v___x_2610_, v___x_2621_);
v___x_2623_ = lean_uint32_to_uint8(v___x_2622_);
v___x_2624_ = lean_byte_array_push(v___x_2620_, v___x_2623_);
v_sz_2625_ = lean_array_size(v_table_2608_);
v___x_2626_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__3(v_table_2608_, v_sz_2625_, v___x_2579_, v___x_2624_);
lean_dec_ref(v_table_2608_);
v___x_2627_ = lean_unbox_uint32(v_fst_2570_);
v___x_2628_ = lean_uint32_to_uint8(v___x_2627_);
v___x_2629_ = lean_byte_array_push(v___x_2626_, v___x_2628_);
v___x_2630_ = lean_unbox_uint32(v_fst_2570_);
v___x_2631_ = lean_uint32_shift_right(v___x_2630_, v___x_2613_);
v___x_2632_ = lean_uint32_to_uint8(v___x_2631_);
v___x_2633_ = lean_byte_array_push(v___x_2629_, v___x_2632_);
v___x_2634_ = lean_unbox_uint32(v_fst_2570_);
v___x_2635_ = lean_uint32_shift_right(v___x_2634_, v___x_2617_);
v___x_2636_ = lean_uint32_to_uint8(v___x_2635_);
v___x_2637_ = lean_byte_array_push(v___x_2633_, v___x_2636_);
v___x_2638_ = lean_unbox_uint32(v_fst_2570_);
lean_dec(v_fst_2570_);
v___x_2639_ = lean_uint32_shift_right(v___x_2638_, v___x_2621_);
v___x_2640_ = lean_uint32_to_uint8(v___x_2639_);
v___x_2641_ = lean_byte_array_push(v___x_2637_, v___x_2640_);
v___x_2642_ = lean_array_get_size(v_directImports_2562_);
lean_dec_ref(v_directImports_2562_);
v___x_2643_ = lean_uint32_of_nat(v___x_2642_);
v___x_2644_ = lean_uint32_to_uint8(v___x_2643_);
v___x_2645_ = lean_byte_array_push(v___x_2641_, v___x_2644_);
v___x_2646_ = lean_uint32_shift_right(v___x_2643_, v___x_2613_);
v___x_2647_ = lean_uint32_to_uint8(v___x_2646_);
v___x_2648_ = lean_byte_array_push(v___x_2645_, v___x_2647_);
v___x_2649_ = lean_uint32_shift_right(v___x_2643_, v___x_2617_);
v___x_2650_ = lean_uint32_to_uint8(v___x_2649_);
v___x_2651_ = lean_byte_array_push(v___x_2648_, v___x_2650_);
v___x_2652_ = lean_uint32_shift_right(v___x_2643_, v___x_2621_);
v___x_2653_ = lean_uint32_to_uint8(v___x_2652_);
v___x_2654_ = lean_byte_array_push(v___x_2651_, v___x_2653_);
v___x_2655_ = lean_byte_array_size(v___x_2654_);
v___x_2656_ = lean_byte_array_size(v_snd_2582_);
v___x_2657_ = 0;
v___x_2658_ = lean_byte_array_copy_slice(v_snd_2582_, v___x_2565_, v___x_2654_, v___x_2655_, v___x_2656_, v___x_2657_);
lean_dec(v_snd_2582_);
v___x_2659_ = lean_unbox_uint32(v_fst_2595_);
v___x_2660_ = lean_uint32_to_uint8(v___x_2659_);
v___x_2661_ = lean_byte_array_push(v___x_2658_, v___x_2660_);
v___x_2662_ = lean_unbox_uint32(v_fst_2595_);
v___x_2663_ = lean_uint32_shift_right(v___x_2662_, v___x_2613_);
v___x_2664_ = lean_uint32_to_uint8(v___x_2663_);
v___x_2665_ = lean_byte_array_push(v___x_2661_, v___x_2664_);
v___x_2666_ = lean_unbox_uint32(v_fst_2595_);
v___x_2667_ = lean_uint32_shift_right(v___x_2666_, v___x_2617_);
v___x_2668_ = lean_uint32_to_uint8(v___x_2667_);
v___x_2669_ = lean_byte_array_push(v___x_2665_, v___x_2668_);
v___x_2670_ = lean_unbox_uint32(v_fst_2595_);
lean_dec(v_fst_2595_);
v___x_2671_ = lean_uint32_shift_right(v___x_2670_, v___x_2621_);
v___x_2672_ = lean_uint32_to_uint8(v___x_2671_);
v___x_2673_ = lean_byte_array_push(v___x_2669_, v___x_2672_);
v___x_2674_ = lean_byte_array_size(v___x_2673_);
v___x_2675_ = lean_byte_array_size(v_fst_2594_);
v___x_2676_ = lean_byte_array_copy_slice(v_fst_2594_, v___x_2565_, v___x_2673_, v___x_2674_, v___x_2675_, v___x_2657_);
lean_dec(v_fst_2594_);
v___x_2677_ = lean_unbox_uint32(v_snd_2597_);
v___x_2678_ = lean_uint32_to_uint8(v___x_2677_);
v___x_2679_ = lean_byte_array_push(v___x_2676_, v___x_2678_);
v___x_2680_ = lean_unbox_uint32(v_snd_2597_);
v___x_2681_ = lean_uint32_shift_right(v___x_2680_, v___x_2613_);
v___x_2682_ = lean_uint32_to_uint8(v___x_2681_);
v___x_2683_ = lean_byte_array_push(v___x_2679_, v___x_2682_);
v___x_2684_ = lean_unbox_uint32(v_snd_2597_);
v___x_2685_ = lean_uint32_shift_right(v___x_2684_, v___x_2617_);
v___x_2686_ = lean_uint32_to_uint8(v___x_2685_);
v___x_2687_ = lean_byte_array_push(v___x_2683_, v___x_2686_);
v___x_2688_ = lean_unbox_uint32(v_snd_2597_);
lean_dec(v_snd_2597_);
v___x_2689_ = lean_uint32_shift_right(v___x_2688_, v___x_2621_);
v___x_2690_ = lean_uint32_to_uint8(v___x_2689_);
v___x_2691_ = lean_byte_array_push(v___x_2687_, v___x_2690_);
v___x_2692_ = lean_byte_array_size(v___x_2691_);
v___x_2693_ = lean_byte_array_size(v_fst_2596_);
v___x_2694_ = lean_byte_array_copy_slice(v_fst_2596_, v___x_2565_, v___x_2691_, v___x_2692_, v___x_2693_, v___x_2657_);
lean_dec(v_fst_2596_);
v___x_2695_ = lean_unbox_uint32(v_snd_2607_);
v___x_2696_ = lean_uint32_to_uint8(v___x_2695_);
v___x_2697_ = lean_byte_array_push(v___x_2694_, v___x_2696_);
v___x_2698_ = lean_unbox_uint32(v_snd_2607_);
v___x_2699_ = lean_uint32_shift_right(v___x_2698_, v___x_2613_);
v___x_2700_ = lean_uint32_to_uint8(v___x_2699_);
v___x_2701_ = lean_byte_array_push(v___x_2697_, v___x_2700_);
v___x_2702_ = lean_unbox_uint32(v_snd_2607_);
v___x_2703_ = lean_uint32_shift_right(v___x_2702_, v___x_2617_);
v___x_2704_ = lean_uint32_to_uint8(v___x_2703_);
v___x_2705_ = lean_byte_array_push(v___x_2701_, v___x_2704_);
v___x_2706_ = lean_unbox_uint32(v_snd_2607_);
lean_dec(v_snd_2607_);
v___x_2707_ = lean_uint32_shift_right(v___x_2706_, v___x_2621_);
v___x_2708_ = lean_uint32_to_uint8(v___x_2707_);
v___x_2709_ = lean_byte_array_push(v___x_2705_, v___x_2708_);
v___x_2710_ = lean_byte_array_size(v___x_2709_);
v___x_2711_ = lean_byte_array_size(v_fst_2606_);
v___x_2712_ = lean_byte_array_copy_slice(v_fst_2606_, v___x_2565_, v___x_2709_, v___x_2710_, v___x_2711_, v___x_2657_);
lean_dec(v_fst_2606_);
return v___x_2712_;
}
}
}
v_reusejp_2716_:
{
lean_object* v___x_2718_; lean_object* v_a_2719_; 
v___x_2718_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_Ilean_encodeBody_spec__4(v___x_2717_, v_references_2563_);
v_a_2719_ = lean_ctor_get(v___x_2718_, 0);
lean_inc(v_a_2719_);
lean_dec_ref(v___x_2718_);
v___y_2589_ = v_a_2719_;
goto v___jp_2588_;
}
}
}
}
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeHeader___closed__0(void){
_start:
{
uint8_t v___x_2724_; lean_object* v_b_2725_; lean_object* v___x_2726_; 
v___x_2724_ = 7;
v_b_2725_ = l_Lean_Server_Ilean_magic;
v___x_2726_ = lean_byte_array_push(v_b_2725_, v___x_2724_);
return v___x_2726_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeHeader___closed__1(void){
_start:
{
uint8_t v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; 
v___x_2727_ = 0;
v___x_2728_ = lean_obj_once(&l_Lean_Server_Ilean_encodeHeader___closed__0, &l_Lean_Server_Ilean_encodeHeader___closed__0_once, _init_l_Lean_Server_Ilean_encodeHeader___closed__0);
v___x_2729_ = lean_byte_array_push(v___x_2728_, v___x_2727_);
return v___x_2729_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeHeader___closed__2(void){
_start:
{
uint8_t v___x_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; 
v___x_2730_ = 0;
v___x_2731_ = lean_obj_once(&l_Lean_Server_Ilean_encodeHeader___closed__1, &l_Lean_Server_Ilean_encodeHeader___closed__1_once, _init_l_Lean_Server_Ilean_encodeHeader___closed__1);
v___x_2732_ = lean_byte_array_push(v___x_2731_, v___x_2730_);
return v___x_2732_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeHeader___closed__3(void){
_start:
{
uint8_t v___x_2733_; lean_object* v___x_2734_; lean_object* v_b_2735_; 
v___x_2733_ = 0;
v___x_2734_ = lean_obj_once(&l_Lean_Server_Ilean_encodeHeader___closed__2, &l_Lean_Server_Ilean_encodeHeader___closed__2_once, _init_l_Lean_Server_Ilean_encodeHeader___closed__2);
v_b_2735_ = lean_byte_array_push(v___x_2734_, v___x_2733_);
return v_b_2735_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeHeader___closed__4(void){
_start:
{
uint8_t v___x_2736_; lean_object* v_b_2737_; lean_object* v___x_2738_; 
v___x_2736_ = 0;
v_b_2737_ = lean_obj_once(&l_Lean_Server_Ilean_encodeHeader___closed__3, &l_Lean_Server_Ilean_encodeHeader___closed__3_once, _init_l_Lean_Server_Ilean_encodeHeader___closed__3);
v___x_2738_ = lean_byte_array_push(v_b_2737_, v___x_2736_);
return v___x_2738_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeHeader___closed__5(void){
_start:
{
uint8_t v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; 
v___x_2739_ = 0;
v___x_2740_ = lean_obj_once(&l_Lean_Server_Ilean_encodeHeader___closed__4, &l_Lean_Server_Ilean_encodeHeader___closed__4_once, _init_l_Lean_Server_Ilean_encodeHeader___closed__4);
v___x_2741_ = lean_byte_array_push(v___x_2740_, v___x_2739_);
return v___x_2741_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeHeader___closed__6(void){
_start:
{
uint8_t v___x_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; 
v___x_2742_ = 0;
v___x_2743_ = lean_obj_once(&l_Lean_Server_Ilean_encodeHeader___closed__5, &l_Lean_Server_Ilean_encodeHeader___closed__5_once, _init_l_Lean_Server_Ilean_encodeHeader___closed__5);
v___x_2744_ = lean_byte_array_push(v___x_2743_, v___x_2742_);
return v___x_2744_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeHeader___closed__7(void){
_start:
{
uint8_t v___x_2745_; lean_object* v___x_2746_; lean_object* v_b_2747_; 
v___x_2745_ = 0;
v___x_2746_ = lean_obj_once(&l_Lean_Server_Ilean_encodeHeader___closed__6, &l_Lean_Server_Ilean_encodeHeader___closed__6_once, _init_l_Lean_Server_Ilean_encodeHeader___closed__6);
v_b_2747_ = lean_byte_array_push(v___x_2746_, v___x_2745_);
return v_b_2747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encodeHeader(lean_object* v_body_2748_){
_start:
{
lean_object* v_b_2749_; uint64_t v___x_2750_; uint32_t v___x_2751_; uint8_t v___x_2752_; lean_object* v___x_2753_; uint32_t v___x_2754_; uint32_t v___x_2755_; uint8_t v___x_2756_; lean_object* v___x_2757_; uint32_t v___x_2758_; uint32_t v___x_2759_; uint8_t v___x_2760_; lean_object* v___x_2761_; uint32_t v___x_2762_; uint32_t v___x_2763_; uint8_t v___x_2764_; lean_object* v___x_2765_; uint64_t v___x_2766_; uint64_t v___x_2767_; uint32_t v___x_2768_; uint8_t v___x_2769_; lean_object* v___x_2770_; uint32_t v___x_2771_; uint8_t v___x_2772_; lean_object* v___x_2773_; uint32_t v___x_2774_; uint8_t v___x_2775_; lean_object* v___x_2776_; uint32_t v___x_2777_; uint8_t v___x_2778_; lean_object* v_b_2779_; lean_object* v___x_2780_; uint64_t v___x_2781_; uint32_t v___x_2782_; uint8_t v___x_2783_; lean_object* v___x_2784_; uint32_t v___x_2785_; uint8_t v___x_2786_; lean_object* v___x_2787_; uint32_t v___x_2788_; uint8_t v___x_2789_; lean_object* v___x_2790_; uint32_t v___x_2791_; uint8_t v___x_2792_; lean_object* v___x_2793_; uint64_t v___x_2794_; uint32_t v___x_2795_; uint8_t v___x_2796_; lean_object* v___x_2797_; uint32_t v___x_2798_; uint8_t v___x_2799_; lean_object* v___x_2800_; uint32_t v___x_2801_; uint8_t v___x_2802_; lean_object* v___x_2803_; uint32_t v___x_2804_; uint8_t v___x_2805_; lean_object* v___x_2806_; 
v_b_2749_ = lean_obj_once(&l_Lean_Server_Ilean_encodeHeader___closed__7, &l_Lean_Server_Ilean_encodeHeader___closed__7_once, _init_l_Lean_Server_Ilean_encodeHeader___closed__7);
v___x_2750_ = lean_byte_array_hash(v_body_2748_);
v___x_2751_ = lean_uint64_to_uint32(v___x_2750_);
v___x_2752_ = lean_uint32_to_uint8(v___x_2751_);
v___x_2753_ = lean_byte_array_push(v_b_2749_, v___x_2752_);
v___x_2754_ = 8;
v___x_2755_ = lean_uint32_shift_right(v___x_2751_, v___x_2754_);
v___x_2756_ = lean_uint32_to_uint8(v___x_2755_);
v___x_2757_ = lean_byte_array_push(v___x_2753_, v___x_2756_);
v___x_2758_ = 16;
v___x_2759_ = lean_uint32_shift_right(v___x_2751_, v___x_2758_);
v___x_2760_ = lean_uint32_to_uint8(v___x_2759_);
v___x_2761_ = lean_byte_array_push(v___x_2757_, v___x_2760_);
v___x_2762_ = 24;
v___x_2763_ = lean_uint32_shift_right(v___x_2751_, v___x_2762_);
v___x_2764_ = lean_uint32_to_uint8(v___x_2763_);
v___x_2765_ = lean_byte_array_push(v___x_2761_, v___x_2764_);
v___x_2766_ = 32ULL;
v___x_2767_ = lean_uint64_shift_right(v___x_2750_, v___x_2766_);
v___x_2768_ = lean_uint64_to_uint32(v___x_2767_);
v___x_2769_ = lean_uint32_to_uint8(v___x_2768_);
v___x_2770_ = lean_byte_array_push(v___x_2765_, v___x_2769_);
v___x_2771_ = lean_uint32_shift_right(v___x_2768_, v___x_2754_);
v___x_2772_ = lean_uint32_to_uint8(v___x_2771_);
v___x_2773_ = lean_byte_array_push(v___x_2770_, v___x_2772_);
v___x_2774_ = lean_uint32_shift_right(v___x_2768_, v___x_2758_);
v___x_2775_ = lean_uint32_to_uint8(v___x_2774_);
v___x_2776_ = lean_byte_array_push(v___x_2773_, v___x_2775_);
v___x_2777_ = lean_uint32_shift_right(v___x_2768_, v___x_2762_);
v___x_2778_ = lean_uint32_to_uint8(v___x_2777_);
v_b_2779_ = lean_byte_array_push(v___x_2776_, v___x_2778_);
v___x_2780_ = lean_byte_array_size(v_body_2748_);
v___x_2781_ = lean_uint64_of_nat(v___x_2780_);
v___x_2782_ = lean_uint64_to_uint32(v___x_2781_);
v___x_2783_ = lean_uint32_to_uint8(v___x_2782_);
v___x_2784_ = lean_byte_array_push(v_b_2779_, v___x_2783_);
v___x_2785_ = lean_uint32_shift_right(v___x_2782_, v___x_2754_);
v___x_2786_ = lean_uint32_to_uint8(v___x_2785_);
v___x_2787_ = lean_byte_array_push(v___x_2784_, v___x_2786_);
v___x_2788_ = lean_uint32_shift_right(v___x_2782_, v___x_2758_);
v___x_2789_ = lean_uint32_to_uint8(v___x_2788_);
v___x_2790_ = lean_byte_array_push(v___x_2787_, v___x_2789_);
v___x_2791_ = lean_uint32_shift_right(v___x_2782_, v___x_2762_);
v___x_2792_ = lean_uint32_to_uint8(v___x_2791_);
v___x_2793_ = lean_byte_array_push(v___x_2790_, v___x_2792_);
v___x_2794_ = lean_uint64_shift_right(v___x_2781_, v___x_2766_);
v___x_2795_ = lean_uint64_to_uint32(v___x_2794_);
v___x_2796_ = lean_uint32_to_uint8(v___x_2795_);
v___x_2797_ = lean_byte_array_push(v___x_2793_, v___x_2796_);
v___x_2798_ = lean_uint32_shift_right(v___x_2795_, v___x_2754_);
v___x_2799_ = lean_uint32_to_uint8(v___x_2798_);
v___x_2800_ = lean_byte_array_push(v___x_2797_, v___x_2799_);
v___x_2801_ = lean_uint32_shift_right(v___x_2795_, v___x_2758_);
v___x_2802_ = lean_uint32_to_uint8(v___x_2801_);
v___x_2803_ = lean_byte_array_push(v___x_2800_, v___x_2802_);
v___x_2804_ = lean_uint32_shift_right(v___x_2795_, v___x_2762_);
v___x_2805_ = lean_uint32_to_uint8(v___x_2804_);
v___x_2806_ = lean_byte_array_push(v___x_2803_, v___x_2805_);
return v___x_2806_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encodeHeader___boxed(lean_object* v_body_2807_){
_start:
{
lean_object* v_res_2808_; 
v_res_2808_ = l_Lean_Server_Ilean_encodeHeader(v_body_2807_);
lean_dec_ref(v_body_2807_);
return v_res_2808_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encode(lean_object* v_ilean_2809_){
_start:
{
lean_object* v_body_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; uint8_t v___x_2815_; lean_object* v___x_2816_; 
v_body_2810_ = l_Lean_Server_Ilean_encodeBody(v_ilean_2809_);
v___x_2811_ = l_Lean_Server_Ilean_encodeHeader(v_body_2810_);
v___x_2812_ = lean_unsigned_to_nat(0u);
v___x_2813_ = lean_byte_array_size(v___x_2811_);
v___x_2814_ = lean_byte_array_size(v_body_2810_);
v___x_2815_ = 0;
v___x_2816_ = lean_byte_array_copy_slice(v_body_2810_, v___x_2812_, v___x_2811_, v___x_2813_, v___x_2814_, v___x_2815_);
lean_dec_ref(v_body_2810_);
return v___x_2816_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(lean_object* v_xs_2817_, lean_object* v_i_2818_){
_start:
{
lean_object* v___x_2819_; uint8_t v___x_2820_; 
v___x_2819_ = lean_byte_array_size(v_xs_2817_);
v___x_2820_ = lean_nat_dec_lt(v_i_2818_, v___x_2819_);
return v___x_2820_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0___boxed(lean_object* v_xs_2821_, lean_object* v_i_2822_){
_start:
{
uint8_t v_res_2823_; lean_object* v_r_2824_; 
v_res_2823_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_xs_2821_, v_i_2822_);
lean_dec(v_i_2822_);
lean_dec_ref(v_xs_2821_);
v_r_2824_ = lean_box(v_res_2823_);
return v_r_2824_;
}
}
LEAN_EXPORT uint32_t l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32(lean_object* v_b_2825_, lean_object* v_pos_2826_){
_start:
{
uint32_t v___y_2828_; uint8_t v___y_2829_; uint8_t v___x_2834_; uint32_t v___y_2836_; uint8_t v___y_2837_; uint32_t v___y_2850_; uint8_t v___y_2851_; uint8_t v___y_2864_; uint8_t v___x_2873_; 
v___x_2834_ = 0;
v___x_2873_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_2825_, v_pos_2826_);
if (v___x_2873_ == 0)
{
lean_object* v___x_2874_; lean_object* v___x_2875_; uint8_t v___x_2876_; 
v___x_2874_ = lean_box(v___x_2834_);
v___x_2875_ = l_outOfBounds___redArg(v___x_2874_);
lean_dec(v___x_2874_);
v___x_2876_ = lean_unbox(v___x_2875_);
lean_dec(v___x_2875_);
v___y_2864_ = v___x_2876_;
goto v___jp_2863_;
}
else
{
uint8_t v___x_2877_; 
v___x_2877_ = lean_byte_array_fget(v_b_2825_, v_pos_2826_);
v___y_2864_ = v___x_2877_;
goto v___jp_2863_;
}
v___jp_2827_:
{
uint32_t v___x_2830_; uint32_t v___x_2831_; uint32_t v___x_2832_; uint32_t v___x_2833_; 
v___x_2830_ = lean_uint8_to_uint32(v___y_2829_);
v___x_2831_ = 24;
v___x_2832_ = lean_uint32_shift_left(v___x_2830_, v___x_2831_);
v___x_2833_ = lean_uint32_lor(v___y_2828_, v___x_2832_);
return v___x_2833_;
}
v___jp_2835_:
{
uint32_t v___x_2838_; uint32_t v___x_2839_; uint32_t v___x_2840_; uint32_t v___x_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; uint8_t v___x_2844_; 
v___x_2838_ = lean_uint8_to_uint32(v___y_2837_);
v___x_2839_ = 16;
v___x_2840_ = lean_uint32_shift_left(v___x_2838_, v___x_2839_);
v___x_2841_ = lean_uint32_lor(v___y_2836_, v___x_2840_);
v___x_2842_ = lean_unsigned_to_nat(3u);
v___x_2843_ = lean_nat_add(v_pos_2826_, v___x_2842_);
v___x_2844_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_2825_, v___x_2843_);
if (v___x_2844_ == 0)
{
lean_object* v___x_2845_; lean_object* v___x_2846_; uint8_t v___x_2847_; 
lean_dec(v___x_2843_);
v___x_2845_ = lean_box(v___x_2834_);
v___x_2846_ = l_outOfBounds___redArg(v___x_2845_);
lean_dec(v___x_2845_);
v___x_2847_ = lean_unbox(v___x_2846_);
lean_dec(v___x_2846_);
v___y_2828_ = v___x_2841_;
v___y_2829_ = v___x_2847_;
goto v___jp_2827_;
}
else
{
uint8_t v___x_2848_; 
v___x_2848_ = lean_byte_array_fget(v_b_2825_, v___x_2843_);
lean_dec(v___x_2843_);
v___y_2828_ = v___x_2841_;
v___y_2829_ = v___x_2848_;
goto v___jp_2827_;
}
}
v___jp_2849_:
{
uint32_t v___x_2852_; uint32_t v___x_2853_; uint32_t v___x_2854_; uint32_t v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; uint8_t v___x_2858_; 
v___x_2852_ = lean_uint8_to_uint32(v___y_2851_);
v___x_2853_ = 8;
v___x_2854_ = lean_uint32_shift_left(v___x_2852_, v___x_2853_);
v___x_2855_ = lean_uint32_lor(v___y_2850_, v___x_2854_);
v___x_2856_ = lean_unsigned_to_nat(2u);
v___x_2857_ = lean_nat_add(v_pos_2826_, v___x_2856_);
v___x_2858_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_2825_, v___x_2857_);
if (v___x_2858_ == 0)
{
lean_object* v___x_2859_; lean_object* v___x_2860_; uint8_t v___x_2861_; 
lean_dec(v___x_2857_);
v___x_2859_ = lean_box(v___x_2834_);
v___x_2860_ = l_outOfBounds___redArg(v___x_2859_);
lean_dec(v___x_2859_);
v___x_2861_ = lean_unbox(v___x_2860_);
lean_dec(v___x_2860_);
v___y_2836_ = v___x_2855_;
v___y_2837_ = v___x_2861_;
goto v___jp_2835_;
}
else
{
uint8_t v___x_2862_; 
v___x_2862_ = lean_byte_array_fget(v_b_2825_, v___x_2857_);
lean_dec(v___x_2857_);
v___y_2836_ = v___x_2855_;
v___y_2837_ = v___x_2862_;
goto v___jp_2835_;
}
}
v___jp_2863_:
{
uint32_t v___x_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; uint8_t v___x_2868_; 
v___x_2865_ = lean_uint8_to_uint32(v___y_2864_);
v___x_2866_ = lean_unsigned_to_nat(1u);
v___x_2867_ = lean_nat_add(v_pos_2826_, v___x_2866_);
v___x_2868_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_2825_, v___x_2867_);
if (v___x_2868_ == 0)
{
lean_object* v___x_2869_; lean_object* v___x_2870_; uint8_t v___x_2871_; 
lean_dec(v___x_2867_);
v___x_2869_ = lean_box(v___x_2834_);
v___x_2870_ = l_outOfBounds___redArg(v___x_2869_);
lean_dec(v___x_2869_);
v___x_2871_ = lean_unbox(v___x_2870_);
lean_dec(v___x_2870_);
v___y_2850_ = v___x_2865_;
v___y_2851_ = v___x_2871_;
goto v___jp_2849_;
}
else
{
uint8_t v___x_2872_; 
v___x_2872_ = lean_byte_array_fget(v_b_2825_, v___x_2867_);
lean_dec(v___x_2867_);
v___y_2850_ = v___x_2865_;
v___y_2851_ = v___x_2872_;
goto v___jp_2849_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___boxed(lean_object* v_b_2878_, lean_object* v_pos_2879_){
_start:
{
uint32_t v_res_2880_; lean_object* v_r_2881_; 
v_res_2880_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32(v_b_2878_, v_pos_2879_);
lean_dec(v_pos_2879_);
lean_dec_ref(v_b_2878_);
v_r_2881_ = lean_box_uint32(v_res_2880_);
return v_r_2881_;
}
}
LEAN_EXPORT uint64_t l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU64(lean_object* v_b_2882_, lean_object* v_pos_2883_){
_start:
{
uint64_t v___y_2885_; uint32_t v___y_2886_; uint32_t v___y_2887_; uint8_t v___y_2888_; uint8_t v___x_2896_; uint64_t v___y_2898_; lean_object* v___y_2899_; uint32_t v___y_2900_; uint32_t v___y_2901_; uint32_t v___y_2902_; uint8_t v___y_2903_; uint64_t v___y_2915_; uint32_t v___y_2916_; uint32_t v___y_2917_; lean_object* v___y_2918_; uint32_t v___y_2919_; uint32_t v___y_2920_; uint8_t v___y_2921_; uint64_t v___y_2933_; lean_object* v___y_2934_; uint32_t v___y_2935_; uint32_t v___y_2936_; uint32_t v___y_2937_; uint8_t v___y_2938_; uint32_t v___y_2948_; uint32_t v___y_2949_; uint32_t v___y_2950_; uint8_t v___y_2951_; uint32_t v___y_2965_; uint32_t v___y_2966_; uint8_t v___y_2967_; uint32_t v___y_2980_; uint8_t v___y_2981_; uint8_t v___y_2994_; uint8_t v___x_3003_; 
v___x_2896_ = 0;
v___x_3003_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_2882_, v_pos_2883_);
if (v___x_3003_ == 0)
{
lean_object* v___x_3004_; lean_object* v___x_3005_; uint8_t v___x_3006_; 
v___x_3004_ = lean_box(v___x_2896_);
v___x_3005_ = l_outOfBounds___redArg(v___x_3004_);
lean_dec(v___x_3004_);
v___x_3006_ = lean_unbox(v___x_3005_);
lean_dec(v___x_3005_);
v___y_2994_ = v___x_3006_;
goto v___jp_2993_;
}
else
{
uint8_t v___x_3007_; 
v___x_3007_ = lean_byte_array_fget(v_b_2882_, v_pos_2883_);
v___y_2994_ = v___x_3007_;
goto v___jp_2993_;
}
v___jp_2884_:
{
uint32_t v___x_2889_; uint32_t v___x_2890_; uint32_t v___x_2891_; uint64_t v___x_2892_; uint64_t v___x_2893_; uint64_t v___x_2894_; uint64_t v___x_2895_; 
v___x_2889_ = lean_uint8_to_uint32(v___y_2888_);
v___x_2890_ = lean_uint32_shift_left(v___x_2889_, v___y_2886_);
v___x_2891_ = lean_uint32_lor(v___y_2887_, v___x_2890_);
v___x_2892_ = lean_uint32_to_uint64(v___x_2891_);
v___x_2893_ = 32ULL;
v___x_2894_ = lean_uint64_shift_left(v___x_2892_, v___x_2893_);
v___x_2895_ = lean_uint64_lor(v___y_2885_, v___x_2894_);
return v___x_2895_;
}
v___jp_2897_:
{
uint32_t v___x_2904_; uint32_t v___x_2905_; uint32_t v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; uint8_t v___x_2909_; 
v___x_2904_ = lean_uint8_to_uint32(v___y_2903_);
v___x_2905_ = lean_uint32_shift_left(v___x_2904_, v___y_2900_);
v___x_2906_ = lean_uint32_lor(v___y_2902_, v___x_2905_);
v___x_2907_ = lean_unsigned_to_nat(3u);
v___x_2908_ = lean_nat_add(v___y_2899_, v___x_2907_);
lean_dec(v___y_2899_);
v___x_2909_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_2882_, v___x_2908_);
if (v___x_2909_ == 0)
{
lean_object* v___x_2910_; lean_object* v___x_2911_; uint8_t v___x_2912_; 
lean_dec(v___x_2908_);
v___x_2910_ = lean_box(v___x_2896_);
v___x_2911_ = l_outOfBounds___redArg(v___x_2910_);
lean_dec(v___x_2910_);
v___x_2912_ = lean_unbox(v___x_2911_);
lean_dec(v___x_2911_);
v___y_2885_ = v___y_2898_;
v___y_2886_ = v___y_2901_;
v___y_2887_ = v___x_2906_;
v___y_2888_ = v___x_2912_;
goto v___jp_2884_;
}
else
{
uint8_t v___x_2913_; 
v___x_2913_ = lean_byte_array_fget(v_b_2882_, v___x_2908_);
lean_dec(v___x_2908_);
v___y_2885_ = v___y_2898_;
v___y_2886_ = v___y_2901_;
v___y_2887_ = v___x_2906_;
v___y_2888_ = v___x_2913_;
goto v___jp_2884_;
}
}
v___jp_2914_:
{
uint32_t v___x_2922_; uint32_t v___x_2923_; uint32_t v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; uint8_t v___x_2927_; 
v___x_2922_ = lean_uint8_to_uint32(v___y_2921_);
v___x_2923_ = lean_uint32_shift_left(v___x_2922_, v___y_2919_);
v___x_2924_ = lean_uint32_lor(v___y_2916_, v___x_2923_);
v___x_2925_ = lean_unsigned_to_nat(2u);
v___x_2926_ = lean_nat_add(v___y_2918_, v___x_2925_);
v___x_2927_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_2882_, v___x_2926_);
if (v___x_2927_ == 0)
{
lean_object* v___x_2928_; lean_object* v___x_2929_; uint8_t v___x_2930_; 
lean_dec(v___x_2926_);
v___x_2928_ = lean_box(v___x_2896_);
v___x_2929_ = l_outOfBounds___redArg(v___x_2928_);
lean_dec(v___x_2928_);
v___x_2930_ = lean_unbox(v___x_2929_);
lean_dec(v___x_2929_);
v___y_2898_ = v___y_2915_;
v___y_2899_ = v___y_2918_;
v___y_2900_ = v___y_2917_;
v___y_2901_ = v___y_2920_;
v___y_2902_ = v___x_2924_;
v___y_2903_ = v___x_2930_;
goto v___jp_2897_;
}
else
{
uint8_t v___x_2931_; 
v___x_2931_ = lean_byte_array_fget(v_b_2882_, v___x_2926_);
lean_dec(v___x_2926_);
v___y_2898_ = v___y_2915_;
v___y_2899_ = v___y_2918_;
v___y_2900_ = v___y_2917_;
v___y_2901_ = v___y_2920_;
v___y_2902_ = v___x_2924_;
v___y_2903_ = v___x_2931_;
goto v___jp_2897_;
}
}
v___jp_2932_:
{
uint32_t v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; uint8_t v___x_2942_; 
v___x_2939_ = lean_uint8_to_uint32(v___y_2938_);
v___x_2940_ = lean_unsigned_to_nat(1u);
v___x_2941_ = lean_nat_add(v___y_2934_, v___x_2940_);
v___x_2942_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_2882_, v___x_2941_);
if (v___x_2942_ == 0)
{
lean_object* v___x_2943_; lean_object* v___x_2944_; uint8_t v___x_2945_; 
lean_dec(v___x_2941_);
v___x_2943_ = lean_box(v___x_2896_);
v___x_2944_ = l_outOfBounds___redArg(v___x_2943_);
lean_dec(v___x_2943_);
v___x_2945_ = lean_unbox(v___x_2944_);
lean_dec(v___x_2944_);
v___y_2915_ = v___y_2933_;
v___y_2916_ = v___x_2939_;
v___y_2917_ = v___y_2935_;
v___y_2918_ = v___y_2934_;
v___y_2919_ = v___y_2936_;
v___y_2920_ = v___y_2937_;
v___y_2921_ = v___x_2945_;
goto v___jp_2914_;
}
else
{
uint8_t v___x_2946_; 
v___x_2946_ = lean_byte_array_fget(v_b_2882_, v___x_2941_);
lean_dec(v___x_2941_);
v___y_2915_ = v___y_2933_;
v___y_2916_ = v___x_2939_;
v___y_2917_ = v___y_2935_;
v___y_2918_ = v___y_2934_;
v___y_2919_ = v___y_2936_;
v___y_2920_ = v___y_2937_;
v___y_2921_ = v___x_2946_;
goto v___jp_2914_;
}
}
v___jp_2947_:
{
uint32_t v___x_2952_; uint32_t v___x_2953_; uint32_t v___x_2954_; uint32_t v___x_2955_; uint64_t v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; uint8_t v___x_2959_; 
v___x_2952_ = lean_uint8_to_uint32(v___y_2951_);
v___x_2953_ = 24;
v___x_2954_ = lean_uint32_shift_left(v___x_2952_, v___x_2953_);
v___x_2955_ = lean_uint32_lor(v___y_2950_, v___x_2954_);
v___x_2956_ = lean_uint32_to_uint64(v___x_2955_);
v___x_2957_ = lean_unsigned_to_nat(4u);
v___x_2958_ = lean_nat_add(v_pos_2883_, v___x_2957_);
v___x_2959_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_2882_, v___x_2958_);
if (v___x_2959_ == 0)
{
lean_object* v___x_2960_; lean_object* v___x_2961_; uint8_t v___x_2962_; 
v___x_2960_ = lean_box(v___x_2896_);
v___x_2961_ = l_outOfBounds___redArg(v___x_2960_);
lean_dec(v___x_2960_);
v___x_2962_ = lean_unbox(v___x_2961_);
lean_dec(v___x_2961_);
v___y_2933_ = v___x_2956_;
v___y_2934_ = v___x_2958_;
v___y_2935_ = v___y_2948_;
v___y_2936_ = v___y_2949_;
v___y_2937_ = v___x_2953_;
v___y_2938_ = v___x_2962_;
goto v___jp_2932_;
}
else
{
uint8_t v___x_2963_; 
v___x_2963_ = lean_byte_array_fget(v_b_2882_, v___x_2958_);
v___y_2933_ = v___x_2956_;
v___y_2934_ = v___x_2958_;
v___y_2935_ = v___y_2948_;
v___y_2936_ = v___y_2949_;
v___y_2937_ = v___x_2953_;
v___y_2938_ = v___x_2963_;
goto v___jp_2932_;
}
}
v___jp_2964_:
{
uint32_t v___x_2968_; uint32_t v___x_2969_; uint32_t v___x_2970_; uint32_t v___x_2971_; lean_object* v___x_2972_; lean_object* v___x_2973_; uint8_t v___x_2974_; 
v___x_2968_ = lean_uint8_to_uint32(v___y_2967_);
v___x_2969_ = 16;
v___x_2970_ = lean_uint32_shift_left(v___x_2968_, v___x_2969_);
v___x_2971_ = lean_uint32_lor(v___y_2965_, v___x_2970_);
v___x_2972_ = lean_unsigned_to_nat(3u);
v___x_2973_ = lean_nat_add(v_pos_2883_, v___x_2972_);
v___x_2974_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_2882_, v___x_2973_);
if (v___x_2974_ == 0)
{
lean_object* v___x_2975_; lean_object* v___x_2976_; uint8_t v___x_2977_; 
lean_dec(v___x_2973_);
v___x_2975_ = lean_box(v___x_2896_);
v___x_2976_ = l_outOfBounds___redArg(v___x_2975_);
lean_dec(v___x_2975_);
v___x_2977_ = lean_unbox(v___x_2976_);
lean_dec(v___x_2976_);
v___y_2948_ = v___x_2969_;
v___y_2949_ = v___y_2966_;
v___y_2950_ = v___x_2971_;
v___y_2951_ = v___x_2977_;
goto v___jp_2947_;
}
else
{
uint8_t v___x_2978_; 
v___x_2978_ = lean_byte_array_fget(v_b_2882_, v___x_2973_);
lean_dec(v___x_2973_);
v___y_2948_ = v___x_2969_;
v___y_2949_ = v___y_2966_;
v___y_2950_ = v___x_2971_;
v___y_2951_ = v___x_2978_;
goto v___jp_2947_;
}
}
v___jp_2979_:
{
uint32_t v___x_2982_; uint32_t v___x_2983_; uint32_t v___x_2984_; uint32_t v___x_2985_; lean_object* v___x_2986_; lean_object* v___x_2987_; uint8_t v___x_2988_; 
v___x_2982_ = lean_uint8_to_uint32(v___y_2981_);
v___x_2983_ = 8;
v___x_2984_ = lean_uint32_shift_left(v___x_2982_, v___x_2983_);
v___x_2985_ = lean_uint32_lor(v___y_2980_, v___x_2984_);
v___x_2986_ = lean_unsigned_to_nat(2u);
v___x_2987_ = lean_nat_add(v_pos_2883_, v___x_2986_);
v___x_2988_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_2882_, v___x_2987_);
if (v___x_2988_ == 0)
{
lean_object* v___x_2989_; lean_object* v___x_2990_; uint8_t v___x_2991_; 
lean_dec(v___x_2987_);
v___x_2989_ = lean_box(v___x_2896_);
v___x_2990_ = l_outOfBounds___redArg(v___x_2989_);
lean_dec(v___x_2989_);
v___x_2991_ = lean_unbox(v___x_2990_);
lean_dec(v___x_2990_);
v___y_2965_ = v___x_2985_;
v___y_2966_ = v___x_2983_;
v___y_2967_ = v___x_2991_;
goto v___jp_2964_;
}
else
{
uint8_t v___x_2992_; 
v___x_2992_ = lean_byte_array_fget(v_b_2882_, v___x_2987_);
lean_dec(v___x_2987_);
v___y_2965_ = v___x_2985_;
v___y_2966_ = v___x_2983_;
v___y_2967_ = v___x_2992_;
goto v___jp_2964_;
}
}
v___jp_2993_:
{
uint32_t v___x_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; uint8_t v___x_2998_; 
v___x_2995_ = lean_uint8_to_uint32(v___y_2994_);
v___x_2996_ = lean_unsigned_to_nat(1u);
v___x_2997_ = lean_nat_add(v_pos_2883_, v___x_2996_);
v___x_2998_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_2882_, v___x_2997_);
if (v___x_2998_ == 0)
{
lean_object* v___x_2999_; lean_object* v___x_3000_; uint8_t v___x_3001_; 
lean_dec(v___x_2997_);
v___x_2999_ = lean_box(v___x_2896_);
v___x_3000_ = l_outOfBounds___redArg(v___x_2999_);
lean_dec(v___x_2999_);
v___x_3001_ = lean_unbox(v___x_3000_);
lean_dec(v___x_3000_);
v___y_2980_ = v___x_2995_;
v___y_2981_ = v___x_3001_;
goto v___jp_2979_;
}
else
{
uint8_t v___x_3002_; 
v___x_3002_ = lean_byte_array_fget(v_b_2882_, v___x_2997_);
lean_dec(v___x_2997_);
v___y_2980_ = v___x_2995_;
v___y_2981_ = v___x_3002_;
goto v___jp_2979_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU64___boxed(lean_object* v_b_3008_, lean_object* v_pos_3009_){
_start:
{
uint64_t v_res_3010_; lean_object* v_r_3011_; 
v_res_3010_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU64(v_b_3008_, v_pos_3009_);
lean_dec(v_pos_3009_);
lean_dec_ref(v_b_3008_);
v_r_3011_ = lean_box_uint64(v_res_3010_);
return v_r_3011_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_decodeHeader___closed__1(void){
_start:
{
lean_object* v___x_3014_; lean_object* v___x_3015_; 
v___x_3014_ = l_Lean_Server_Ilean_magic;
v___x_3015_ = lean_byte_array_size(v___x_3014_);
return v___x_3015_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_decodeHeader(lean_object* v_b_3018_){
_start:
{
uint64_t v___y_3020_; uint32_t v___y_3021_; uint64_t v___y_3022_; uint32_t v___y_3023_; uint64_t v___y_3024_; uint32_t v___y_3025_; uint8_t v___y_3026_; lean_object* v___x_3037_; lean_object* v___x_3038_; uint8_t v___x_3039_; 
v___x_3037_ = lean_byte_array_size(v_b_3018_);
v___x_3038_ = lean_unsigned_to_nat(32u);
v___x_3039_ = lean_nat_dec_lt(v___x_3037_, v___x_3038_);
if (v___x_3039_ == 0)
{
lean_object* v___x_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; uint8_t v___x_3044_; 
v___x_3040_ = lean_unsigned_to_nat(0u);
v___x_3041_ = l_Lean_Server_Ilean_magic;
v___x_3042_ = lean_obj_once(&l_Lean_Server_Ilean_decodeHeader___closed__1, &l_Lean_Server_Ilean_decodeHeader___closed__1_once, _init_l_Lean_Server_Ilean_decodeHeader___closed__1);
v___x_3043_ = l_ByteArray_extract(v_b_3018_, v___x_3040_, v___x_3042_);
v___x_3044_ = lean_sarray_dec_eq(v___x_3043_, v___x_3041_);
lean_dec_ref(v___x_3043_);
if (v___x_3044_ == 0)
{
lean_object* v___x_3045_; 
v___x_3045_ = ((lean_object*)(l_Lean_Server_Ilean_decodeHeader___closed__0));
return v___x_3045_;
}
else
{
lean_object* v___x_3046_; uint8_t v___x_3047_; uint64_t v___y_3049_; uint32_t v___y_3050_; uint64_t v___y_3051_; uint32_t v___y_3052_; uint64_t v___y_3053_; uint32_t v___y_3054_; uint32_t v___y_3055_; uint8_t v___y_3056_; uint32_t v___y_3067_; uint64_t v___y_3068_; uint32_t v___y_3069_; uint32_t v___y_3070_; uint64_t v___y_3071_; uint64_t v___y_3072_; uint32_t v___y_3073_; uint32_t v___y_3074_; uint8_t v___y_3075_; uint32_t v___y_3086_; uint64_t v___y_3087_; uint32_t v___y_3088_; uint64_t v___y_3089_; uint64_t v___y_3090_; uint32_t v___y_3091_; uint32_t v___y_3092_; uint8_t v___y_3093_; uint32_t v___y_3102_; uint32_t v___y_3103_; uint32_t v___y_3104_; uint64_t v___y_3105_; uint64_t v___y_3106_; uint32_t v___y_3107_; uint32_t v___y_3108_; uint8_t v___y_3109_; uint32_t v___y_3121_; uint32_t v___y_3122_; uint64_t v___y_3123_; uint64_t v___y_3124_; uint32_t v___y_3125_; uint32_t v___y_3126_; uint32_t v___y_3127_; uint8_t v___y_3128_; uint32_t v___y_3139_; uint32_t v___y_3140_; uint64_t v___y_3141_; uint64_t v___y_3142_; uint32_t v___y_3143_; uint32_t v___y_3144_; uint32_t v___y_3145_; uint8_t v___y_3146_; uint32_t v___y_3157_; uint32_t v___y_3158_; uint64_t v___y_3159_; uint64_t v___y_3160_; uint32_t v___y_3161_; uint32_t v___y_3162_; uint8_t v___y_3163_; uint32_t v___y_3172_; uint32_t v___y_3173_; uint64_t v___y_3174_; uint32_t v___y_3175_; uint32_t v___y_3176_; uint32_t v___y_3177_; uint8_t v___y_3178_; uint32_t v___y_3193_; uint64_t v___y_3194_; uint32_t v___y_3195_; uint32_t v___y_3196_; uint32_t v___y_3197_; uint32_t v___y_3198_; uint8_t v___y_3199_; uint32_t v___y_3210_; uint64_t v___y_3211_; uint32_t v___y_3212_; uint32_t v___y_3213_; uint32_t v___y_3214_; uint32_t v___y_3215_; uint8_t v___y_3216_; uint32_t v___y_3227_; uint64_t v___y_3228_; uint32_t v___y_3229_; uint32_t v___y_3230_; uint32_t v___y_3231_; uint8_t v___y_3232_; uint32_t v___y_3241_; uint32_t v___y_3242_; uint32_t v___y_3243_; uint32_t v___y_3244_; uint32_t v___y_3245_; uint8_t v___y_3246_; uint32_t v___y_3258_; uint32_t v___y_3259_; uint32_t v___y_3260_; uint32_t v___y_3261_; uint32_t v___y_3262_; uint8_t v___y_3263_; uint32_t v___y_3274_; uint32_t v___y_3275_; uint32_t v___y_3276_; uint32_t v___y_3277_; uint32_t v___y_3278_; uint8_t v___y_3279_; uint32_t v___y_3290_; uint32_t v___y_3291_; uint32_t v___y_3292_; uint32_t v___y_3293_; uint8_t v___y_3294_; uint32_t v___y_3303_; uint32_t v___y_3304_; uint32_t v___y_3305_; uint8_t v___y_3306_; uint32_t v___y_3322_; uint32_t v___y_3323_; uint8_t v___y_3324_; uint32_t v___y_3336_; uint8_t v___y_3337_; uint8_t v___y_3349_; uint8_t v___x_3357_; 
v___x_3046_ = lean_unsigned_to_nat(8u);
v___x_3047_ = 0;
v___x_3357_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3018_, v___x_3046_);
if (v___x_3357_ == 0)
{
lean_object* v___x_3358_; lean_object* v___x_3359_; uint8_t v___x_3360_; 
v___x_3358_ = lean_box(v___x_3047_);
v___x_3359_ = l_outOfBounds___redArg(v___x_3358_);
lean_dec(v___x_3358_);
v___x_3360_ = lean_unbox(v___x_3359_);
lean_dec(v___x_3359_);
v___y_3349_ = v___x_3360_;
goto v___jp_3348_;
}
else
{
uint8_t v___x_3361_; 
v___x_3361_ = lean_byte_array_fget(v_b_3018_, v___x_3046_);
v___y_3349_ = v___x_3361_;
goto v___jp_3348_;
}
v___jp_3048_:
{
uint32_t v___x_3057_; uint32_t v___x_3058_; uint32_t v___x_3059_; lean_object* v___x_3060_; uint8_t v___x_3061_; 
v___x_3057_ = lean_uint8_to_uint32(v___y_3056_);
v___x_3058_ = lean_uint32_shift_left(v___x_3057_, v___y_3055_);
v___x_3059_ = lean_uint32_lor(v___y_3052_, v___x_3058_);
v___x_3060_ = lean_unsigned_to_nat(31u);
v___x_3061_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3018_, v___x_3060_);
if (v___x_3061_ == 0)
{
lean_object* v___x_3062_; lean_object* v___x_3063_; uint8_t v___x_3064_; 
v___x_3062_ = lean_box(v___x_3047_);
v___x_3063_ = l_outOfBounds___redArg(v___x_3062_);
lean_dec(v___x_3062_);
v___x_3064_ = lean_unbox(v___x_3063_);
lean_dec(v___x_3063_);
v___y_3020_ = v___y_3049_;
v___y_3021_ = v___y_3050_;
v___y_3022_ = v___y_3051_;
v___y_3023_ = v___x_3059_;
v___y_3024_ = v___y_3053_;
v___y_3025_ = v___y_3054_;
v___y_3026_ = v___x_3064_;
goto v___jp_3019_;
}
else
{
uint8_t v___x_3065_; 
v___x_3065_ = lean_byte_array_fget(v_b_3018_, v___x_3060_);
v___y_3020_ = v___y_3049_;
v___y_3021_ = v___y_3050_;
v___y_3022_ = v___y_3051_;
v___y_3023_ = v___x_3059_;
v___y_3024_ = v___y_3053_;
v___y_3025_ = v___y_3054_;
v___y_3026_ = v___x_3065_;
goto v___jp_3019_;
}
}
v___jp_3066_:
{
uint32_t v___x_3076_; uint32_t v___x_3077_; uint32_t v___x_3078_; lean_object* v___x_3079_; uint8_t v___x_3080_; 
v___x_3076_ = lean_uint8_to_uint32(v___y_3075_);
v___x_3077_ = lean_uint32_shift_left(v___x_3076_, v___y_3067_);
v___x_3078_ = lean_uint32_lor(v___y_3069_, v___x_3077_);
v___x_3079_ = lean_unsigned_to_nat(30u);
v___x_3080_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3018_, v___x_3079_);
if (v___x_3080_ == 0)
{
lean_object* v___x_3081_; lean_object* v___x_3082_; uint8_t v___x_3083_; 
v___x_3081_ = lean_box(v___x_3047_);
v___x_3082_ = l_outOfBounds___redArg(v___x_3081_);
lean_dec(v___x_3081_);
v___x_3083_ = lean_unbox(v___x_3082_);
lean_dec(v___x_3082_);
v___y_3049_ = v___y_3068_;
v___y_3050_ = v___y_3070_;
v___y_3051_ = v___y_3071_;
v___y_3052_ = v___x_3078_;
v___y_3053_ = v___y_3072_;
v___y_3054_ = v___y_3073_;
v___y_3055_ = v___y_3074_;
v___y_3056_ = v___x_3083_;
goto v___jp_3048_;
}
else
{
uint8_t v___x_3084_; 
v___x_3084_ = lean_byte_array_fget(v_b_3018_, v___x_3079_);
v___y_3049_ = v___y_3068_;
v___y_3050_ = v___y_3070_;
v___y_3051_ = v___y_3071_;
v___y_3052_ = v___x_3078_;
v___y_3053_ = v___y_3072_;
v___y_3054_ = v___y_3073_;
v___y_3055_ = v___y_3074_;
v___y_3056_ = v___x_3084_;
goto v___jp_3048_;
}
}
v___jp_3085_:
{
uint32_t v___x_3094_; lean_object* v___x_3095_; uint8_t v___x_3096_; 
v___x_3094_ = lean_uint8_to_uint32(v___y_3093_);
v___x_3095_ = lean_unsigned_to_nat(29u);
v___x_3096_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3018_, v___x_3095_);
if (v___x_3096_ == 0)
{
lean_object* v___x_3097_; lean_object* v___x_3098_; uint8_t v___x_3099_; 
v___x_3097_ = lean_box(v___x_3047_);
v___x_3098_ = l_outOfBounds___redArg(v___x_3097_);
lean_dec(v___x_3097_);
v___x_3099_ = lean_unbox(v___x_3098_);
lean_dec(v___x_3098_);
v___y_3067_ = v___y_3086_;
v___y_3068_ = v___y_3087_;
v___y_3069_ = v___x_3094_;
v___y_3070_ = v___y_3088_;
v___y_3071_ = v___y_3089_;
v___y_3072_ = v___y_3090_;
v___y_3073_ = v___y_3091_;
v___y_3074_ = v___y_3092_;
v___y_3075_ = v___x_3099_;
goto v___jp_3066_;
}
else
{
uint8_t v___x_3100_; 
v___x_3100_ = lean_byte_array_fget(v_b_3018_, v___x_3095_);
v___y_3067_ = v___y_3086_;
v___y_3068_ = v___y_3087_;
v___y_3069_ = v___x_3094_;
v___y_3070_ = v___y_3088_;
v___y_3071_ = v___y_3089_;
v___y_3072_ = v___y_3090_;
v___y_3073_ = v___y_3091_;
v___y_3074_ = v___y_3092_;
v___y_3075_ = v___x_3100_;
goto v___jp_3066_;
}
}
v___jp_3101_:
{
uint32_t v___x_3110_; uint32_t v___x_3111_; uint32_t v___x_3112_; uint64_t v___x_3113_; lean_object* v___x_3114_; uint8_t v___x_3115_; 
v___x_3110_ = lean_uint8_to_uint32(v___y_3109_);
v___x_3111_ = lean_uint32_shift_left(v___x_3110_, v___y_3107_);
v___x_3112_ = lean_uint32_lor(v___y_3103_, v___x_3111_);
v___x_3113_ = lean_uint32_to_uint64(v___x_3112_);
v___x_3114_ = lean_unsigned_to_nat(28u);
v___x_3115_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3018_, v___x_3114_);
if (v___x_3115_ == 0)
{
lean_object* v___x_3116_; lean_object* v___x_3117_; uint8_t v___x_3118_; 
v___x_3116_ = lean_box(v___x_3047_);
v___x_3117_ = l_outOfBounds___redArg(v___x_3116_);
lean_dec(v___x_3116_);
v___x_3118_ = lean_unbox(v___x_3117_);
lean_dec(v___x_3117_);
v___y_3086_ = v___y_3102_;
v___y_3087_ = v___x_3113_;
v___y_3088_ = v___y_3104_;
v___y_3089_ = v___y_3105_;
v___y_3090_ = v___y_3106_;
v___y_3091_ = v___y_3107_;
v___y_3092_ = v___y_3108_;
v___y_3093_ = v___x_3118_;
goto v___jp_3085_;
}
else
{
uint8_t v___x_3119_; 
v___x_3119_ = lean_byte_array_fget(v_b_3018_, v___x_3114_);
v___y_3086_ = v___y_3102_;
v___y_3087_ = v___x_3113_;
v___y_3088_ = v___y_3104_;
v___y_3089_ = v___y_3105_;
v___y_3090_ = v___y_3106_;
v___y_3091_ = v___y_3107_;
v___y_3092_ = v___y_3108_;
v___y_3093_ = v___x_3119_;
goto v___jp_3085_;
}
}
v___jp_3120_:
{
uint32_t v___x_3129_; uint32_t v___x_3130_; uint32_t v___x_3131_; lean_object* v___x_3132_; uint8_t v___x_3133_; 
v___x_3129_ = lean_uint8_to_uint32(v___y_3128_);
v___x_3130_ = lean_uint32_shift_left(v___x_3129_, v___y_3127_);
v___x_3131_ = lean_uint32_lor(v___y_3125_, v___x_3130_);
v___x_3132_ = lean_unsigned_to_nat(27u);
v___x_3133_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3018_, v___x_3132_);
if (v___x_3133_ == 0)
{
lean_object* v___x_3134_; lean_object* v___x_3135_; uint8_t v___x_3136_; 
v___x_3134_ = lean_box(v___x_3047_);
v___x_3135_ = l_outOfBounds___redArg(v___x_3134_);
lean_dec(v___x_3134_);
v___x_3136_ = lean_unbox(v___x_3135_);
lean_dec(v___x_3135_);
v___y_3102_ = v___y_3121_;
v___y_3103_ = v___x_3131_;
v___y_3104_ = v___y_3122_;
v___y_3105_ = v___y_3123_;
v___y_3106_ = v___y_3124_;
v___y_3107_ = v___y_3126_;
v___y_3108_ = v___y_3127_;
v___y_3109_ = v___x_3136_;
goto v___jp_3101_;
}
else
{
uint8_t v___x_3137_; 
v___x_3137_ = lean_byte_array_fget(v_b_3018_, v___x_3132_);
v___y_3102_ = v___y_3121_;
v___y_3103_ = v___x_3131_;
v___y_3104_ = v___y_3122_;
v___y_3105_ = v___y_3123_;
v___y_3106_ = v___y_3124_;
v___y_3107_ = v___y_3126_;
v___y_3108_ = v___y_3127_;
v___y_3109_ = v___x_3137_;
goto v___jp_3101_;
}
}
v___jp_3138_:
{
uint32_t v___x_3147_; uint32_t v___x_3148_; uint32_t v___x_3149_; lean_object* v___x_3150_; uint8_t v___x_3151_; 
v___x_3147_ = lean_uint8_to_uint32(v___y_3146_);
v___x_3148_ = lean_uint32_shift_left(v___x_3147_, v___y_3139_);
v___x_3149_ = lean_uint32_lor(v___y_3143_, v___x_3148_);
v___x_3150_ = lean_unsigned_to_nat(26u);
v___x_3151_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3018_, v___x_3150_);
if (v___x_3151_ == 0)
{
lean_object* v___x_3152_; lean_object* v___x_3153_; uint8_t v___x_3154_; 
v___x_3152_ = lean_box(v___x_3047_);
v___x_3153_ = l_outOfBounds___redArg(v___x_3152_);
lean_dec(v___x_3152_);
v___x_3154_ = lean_unbox(v___x_3153_);
lean_dec(v___x_3153_);
v___y_3121_ = v___y_3139_;
v___y_3122_ = v___y_3140_;
v___y_3123_ = v___y_3141_;
v___y_3124_ = v___y_3142_;
v___y_3125_ = v___x_3149_;
v___y_3126_ = v___y_3144_;
v___y_3127_ = v___y_3145_;
v___y_3128_ = v___x_3154_;
goto v___jp_3120_;
}
else
{
uint8_t v___x_3155_; 
v___x_3155_ = lean_byte_array_fget(v_b_3018_, v___x_3150_);
v___y_3121_ = v___y_3139_;
v___y_3122_ = v___y_3140_;
v___y_3123_ = v___y_3141_;
v___y_3124_ = v___y_3142_;
v___y_3125_ = v___x_3149_;
v___y_3126_ = v___y_3144_;
v___y_3127_ = v___y_3145_;
v___y_3128_ = v___x_3155_;
goto v___jp_3120_;
}
}
v___jp_3156_:
{
uint32_t v___x_3164_; lean_object* v___x_3165_; uint8_t v___x_3166_; 
v___x_3164_ = lean_uint8_to_uint32(v___y_3163_);
v___x_3165_ = lean_unsigned_to_nat(25u);
v___x_3166_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3018_, v___x_3165_);
if (v___x_3166_ == 0)
{
lean_object* v___x_3167_; lean_object* v___x_3168_; uint8_t v___x_3169_; 
v___x_3167_ = lean_box(v___x_3047_);
v___x_3168_ = l_outOfBounds___redArg(v___x_3167_);
lean_dec(v___x_3167_);
v___x_3169_ = lean_unbox(v___x_3168_);
lean_dec(v___x_3168_);
v___y_3139_ = v___y_3157_;
v___y_3140_ = v___y_3158_;
v___y_3141_ = v___y_3159_;
v___y_3142_ = v___y_3160_;
v___y_3143_ = v___x_3164_;
v___y_3144_ = v___y_3161_;
v___y_3145_ = v___y_3162_;
v___y_3146_ = v___x_3169_;
goto v___jp_3138_;
}
else
{
uint8_t v___x_3170_; 
v___x_3170_ = lean_byte_array_fget(v_b_3018_, v___x_3165_);
v___y_3139_ = v___y_3157_;
v___y_3140_ = v___y_3158_;
v___y_3141_ = v___y_3159_;
v___y_3142_ = v___y_3160_;
v___y_3143_ = v___x_3164_;
v___y_3144_ = v___y_3161_;
v___y_3145_ = v___y_3162_;
v___y_3146_ = v___x_3170_;
goto v___jp_3138_;
}
}
v___jp_3171_:
{
uint32_t v___x_3179_; uint32_t v___x_3180_; uint32_t v___x_3181_; uint64_t v___x_3182_; uint64_t v___x_3183_; uint64_t v___x_3184_; uint64_t v___x_3185_; lean_object* v___x_3186_; uint8_t v___x_3187_; 
v___x_3179_ = lean_uint8_to_uint32(v___y_3178_);
v___x_3180_ = lean_uint32_shift_left(v___x_3179_, v___y_3176_);
v___x_3181_ = lean_uint32_lor(v___y_3173_, v___x_3180_);
v___x_3182_ = lean_uint32_to_uint64(v___x_3181_);
v___x_3183_ = 32ULL;
v___x_3184_ = lean_uint64_shift_left(v___x_3182_, v___x_3183_);
v___x_3185_ = lean_uint64_lor(v___y_3174_, v___x_3184_);
v___x_3186_ = lean_unsigned_to_nat(24u);
v___x_3187_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3018_, v___x_3186_);
if (v___x_3187_ == 0)
{
lean_object* v___x_3188_; lean_object* v___x_3189_; uint8_t v___x_3190_; 
v___x_3188_ = lean_box(v___x_3047_);
v___x_3189_ = l_outOfBounds___redArg(v___x_3188_);
lean_dec(v___x_3188_);
v___x_3190_ = lean_unbox(v___x_3189_);
lean_dec(v___x_3189_);
v___y_3157_ = v___y_3172_;
v___y_3158_ = v___y_3175_;
v___y_3159_ = v___x_3185_;
v___y_3160_ = v___x_3183_;
v___y_3161_ = v___y_3176_;
v___y_3162_ = v___y_3177_;
v___y_3163_ = v___x_3190_;
goto v___jp_3156_;
}
else
{
uint8_t v___x_3191_; 
v___x_3191_ = lean_byte_array_fget(v_b_3018_, v___x_3186_);
v___y_3157_ = v___y_3172_;
v___y_3158_ = v___y_3175_;
v___y_3159_ = v___x_3185_;
v___y_3160_ = v___x_3183_;
v___y_3161_ = v___y_3176_;
v___y_3162_ = v___y_3177_;
v___y_3163_ = v___x_3191_;
goto v___jp_3156_;
}
}
v___jp_3192_:
{
uint32_t v___x_3200_; uint32_t v___x_3201_; uint32_t v___x_3202_; lean_object* v___x_3203_; uint8_t v___x_3204_; 
v___x_3200_ = lean_uint8_to_uint32(v___y_3199_);
v___x_3201_ = lean_uint32_shift_left(v___x_3200_, v___y_3198_);
v___x_3202_ = lean_uint32_lor(v___y_3197_, v___x_3201_);
v___x_3203_ = lean_unsigned_to_nat(23u);
v___x_3204_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3018_, v___x_3203_);
if (v___x_3204_ == 0)
{
lean_object* v___x_3205_; lean_object* v___x_3206_; uint8_t v___x_3207_; 
v___x_3205_ = lean_box(v___x_3047_);
v___x_3206_ = l_outOfBounds___redArg(v___x_3205_);
lean_dec(v___x_3205_);
v___x_3207_ = lean_unbox(v___x_3206_);
lean_dec(v___x_3206_);
v___y_3172_ = v___y_3193_;
v___y_3173_ = v___x_3202_;
v___y_3174_ = v___y_3194_;
v___y_3175_ = v___y_3195_;
v___y_3176_ = v___y_3196_;
v___y_3177_ = v___y_3198_;
v___y_3178_ = v___x_3207_;
goto v___jp_3171_;
}
else
{
uint8_t v___x_3208_; 
v___x_3208_ = lean_byte_array_fget(v_b_3018_, v___x_3203_);
v___y_3172_ = v___y_3193_;
v___y_3173_ = v___x_3202_;
v___y_3174_ = v___y_3194_;
v___y_3175_ = v___y_3195_;
v___y_3176_ = v___y_3196_;
v___y_3177_ = v___y_3198_;
v___y_3178_ = v___x_3208_;
goto v___jp_3171_;
}
}
v___jp_3209_:
{
uint32_t v___x_3217_; uint32_t v___x_3218_; uint32_t v___x_3219_; lean_object* v___x_3220_; uint8_t v___x_3221_; 
v___x_3217_ = lean_uint8_to_uint32(v___y_3216_);
v___x_3218_ = lean_uint32_shift_left(v___x_3217_, v___y_3210_);
v___x_3219_ = lean_uint32_lor(v___y_3213_, v___x_3218_);
v___x_3220_ = lean_unsigned_to_nat(22u);
v___x_3221_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3018_, v___x_3220_);
if (v___x_3221_ == 0)
{
lean_object* v___x_3222_; lean_object* v___x_3223_; uint8_t v___x_3224_; 
v___x_3222_ = lean_box(v___x_3047_);
v___x_3223_ = l_outOfBounds___redArg(v___x_3222_);
lean_dec(v___x_3222_);
v___x_3224_ = lean_unbox(v___x_3223_);
lean_dec(v___x_3223_);
v___y_3193_ = v___y_3210_;
v___y_3194_ = v___y_3211_;
v___y_3195_ = v___y_3212_;
v___y_3196_ = v___y_3214_;
v___y_3197_ = v___x_3219_;
v___y_3198_ = v___y_3215_;
v___y_3199_ = v___x_3224_;
goto v___jp_3192_;
}
else
{
uint8_t v___x_3225_; 
v___x_3225_ = lean_byte_array_fget(v_b_3018_, v___x_3220_);
v___y_3193_ = v___y_3210_;
v___y_3194_ = v___y_3211_;
v___y_3195_ = v___y_3212_;
v___y_3196_ = v___y_3214_;
v___y_3197_ = v___x_3219_;
v___y_3198_ = v___y_3215_;
v___y_3199_ = v___x_3225_;
goto v___jp_3192_;
}
}
v___jp_3226_:
{
uint32_t v___x_3233_; lean_object* v___x_3234_; uint8_t v___x_3235_; 
v___x_3233_ = lean_uint8_to_uint32(v___y_3232_);
v___x_3234_ = lean_unsigned_to_nat(21u);
v___x_3235_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3018_, v___x_3234_);
if (v___x_3235_ == 0)
{
lean_object* v___x_3236_; lean_object* v___x_3237_; uint8_t v___x_3238_; 
v___x_3236_ = lean_box(v___x_3047_);
v___x_3237_ = l_outOfBounds___redArg(v___x_3236_);
lean_dec(v___x_3236_);
v___x_3238_ = lean_unbox(v___x_3237_);
lean_dec(v___x_3237_);
v___y_3210_ = v___y_3227_;
v___y_3211_ = v___y_3228_;
v___y_3212_ = v___y_3229_;
v___y_3213_ = v___x_3233_;
v___y_3214_ = v___y_3230_;
v___y_3215_ = v___y_3231_;
v___y_3216_ = v___x_3238_;
goto v___jp_3209_;
}
else
{
uint8_t v___x_3239_; 
v___x_3239_ = lean_byte_array_fget(v_b_3018_, v___x_3234_);
v___y_3210_ = v___y_3227_;
v___y_3211_ = v___y_3228_;
v___y_3212_ = v___y_3229_;
v___y_3213_ = v___x_3233_;
v___y_3214_ = v___y_3230_;
v___y_3215_ = v___y_3231_;
v___y_3216_ = v___x_3239_;
goto v___jp_3209_;
}
}
v___jp_3240_:
{
uint32_t v___x_3247_; uint32_t v___x_3248_; uint32_t v___x_3249_; uint64_t v___x_3250_; lean_object* v___x_3251_; uint8_t v___x_3252_; 
v___x_3247_ = lean_uint8_to_uint32(v___y_3246_);
v___x_3248_ = lean_uint32_shift_left(v___x_3247_, v___y_3244_);
v___x_3249_ = lean_uint32_lor(v___y_3243_, v___x_3248_);
v___x_3250_ = lean_uint32_to_uint64(v___x_3249_);
v___x_3251_ = lean_unsigned_to_nat(20u);
v___x_3252_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3018_, v___x_3251_);
if (v___x_3252_ == 0)
{
lean_object* v___x_3253_; lean_object* v___x_3254_; uint8_t v___x_3255_; 
v___x_3253_ = lean_box(v___x_3047_);
v___x_3254_ = l_outOfBounds___redArg(v___x_3253_);
lean_dec(v___x_3253_);
v___x_3255_ = lean_unbox(v___x_3254_);
lean_dec(v___x_3254_);
v___y_3227_ = v___y_3241_;
v___y_3228_ = v___x_3250_;
v___y_3229_ = v___y_3242_;
v___y_3230_ = v___y_3244_;
v___y_3231_ = v___y_3245_;
v___y_3232_ = v___x_3255_;
goto v___jp_3226_;
}
else
{
uint8_t v___x_3256_; 
v___x_3256_ = lean_byte_array_fget(v_b_3018_, v___x_3251_);
v___y_3227_ = v___y_3241_;
v___y_3228_ = v___x_3250_;
v___y_3229_ = v___y_3242_;
v___y_3230_ = v___y_3244_;
v___y_3231_ = v___y_3245_;
v___y_3232_ = v___x_3256_;
goto v___jp_3226_;
}
}
v___jp_3257_:
{
uint32_t v___x_3264_; uint32_t v___x_3265_; uint32_t v___x_3266_; lean_object* v___x_3267_; uint8_t v___x_3268_; 
v___x_3264_ = lean_uint8_to_uint32(v___y_3263_);
v___x_3265_ = lean_uint32_shift_left(v___x_3264_, v___y_3262_);
v___x_3266_ = lean_uint32_lor(v___y_3260_, v___x_3265_);
v___x_3267_ = lean_unsigned_to_nat(19u);
v___x_3268_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3018_, v___x_3267_);
if (v___x_3268_ == 0)
{
lean_object* v___x_3269_; lean_object* v___x_3270_; uint8_t v___x_3271_; 
v___x_3269_ = lean_box(v___x_3047_);
v___x_3270_ = l_outOfBounds___redArg(v___x_3269_);
lean_dec(v___x_3269_);
v___x_3271_ = lean_unbox(v___x_3270_);
lean_dec(v___x_3270_);
v___y_3241_ = v___y_3258_;
v___y_3242_ = v___y_3259_;
v___y_3243_ = v___x_3266_;
v___y_3244_ = v___y_3261_;
v___y_3245_ = v___y_3262_;
v___y_3246_ = v___x_3271_;
goto v___jp_3240_;
}
else
{
uint8_t v___x_3272_; 
v___x_3272_ = lean_byte_array_fget(v_b_3018_, v___x_3267_);
v___y_3241_ = v___y_3258_;
v___y_3242_ = v___y_3259_;
v___y_3243_ = v___x_3266_;
v___y_3244_ = v___y_3261_;
v___y_3245_ = v___y_3262_;
v___y_3246_ = v___x_3272_;
goto v___jp_3240_;
}
}
v___jp_3273_:
{
uint32_t v___x_3280_; uint32_t v___x_3281_; uint32_t v___x_3282_; lean_object* v___x_3283_; uint8_t v___x_3284_; 
v___x_3280_ = lean_uint8_to_uint32(v___y_3279_);
v___x_3281_ = lean_uint32_shift_left(v___x_3280_, v___y_3274_);
v___x_3282_ = lean_uint32_lor(v___y_3275_, v___x_3281_);
v___x_3283_ = lean_unsigned_to_nat(18u);
v___x_3284_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3018_, v___x_3283_);
if (v___x_3284_ == 0)
{
lean_object* v___x_3285_; lean_object* v___x_3286_; uint8_t v___x_3287_; 
v___x_3285_ = lean_box(v___x_3047_);
v___x_3286_ = l_outOfBounds___redArg(v___x_3285_);
lean_dec(v___x_3285_);
v___x_3287_ = lean_unbox(v___x_3286_);
lean_dec(v___x_3286_);
v___y_3258_ = v___y_3274_;
v___y_3259_ = v___y_3276_;
v___y_3260_ = v___x_3282_;
v___y_3261_ = v___y_3277_;
v___y_3262_ = v___y_3278_;
v___y_3263_ = v___x_3287_;
goto v___jp_3257_;
}
else
{
uint8_t v___x_3288_; 
v___x_3288_ = lean_byte_array_fget(v_b_3018_, v___x_3283_);
v___y_3258_ = v___y_3274_;
v___y_3259_ = v___y_3276_;
v___y_3260_ = v___x_3282_;
v___y_3261_ = v___y_3277_;
v___y_3262_ = v___y_3278_;
v___y_3263_ = v___x_3288_;
goto v___jp_3257_;
}
}
v___jp_3289_:
{
uint32_t v___x_3295_; lean_object* v___x_3296_; uint8_t v___x_3297_; 
v___x_3295_ = lean_uint8_to_uint32(v___y_3294_);
v___x_3296_ = lean_unsigned_to_nat(17u);
v___x_3297_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3018_, v___x_3296_);
if (v___x_3297_ == 0)
{
lean_object* v___x_3298_; lean_object* v___x_3299_; uint8_t v___x_3300_; 
v___x_3298_ = lean_box(v___x_3047_);
v___x_3299_ = l_outOfBounds___redArg(v___x_3298_);
lean_dec(v___x_3298_);
v___x_3300_ = lean_unbox(v___x_3299_);
lean_dec(v___x_3299_);
v___y_3274_ = v___y_3290_;
v___y_3275_ = v___x_3295_;
v___y_3276_ = v___y_3291_;
v___y_3277_ = v___y_3292_;
v___y_3278_ = v___y_3293_;
v___y_3279_ = v___x_3300_;
goto v___jp_3273_;
}
else
{
uint8_t v___x_3301_; 
v___x_3301_ = lean_byte_array_fget(v_b_3018_, v___x_3296_);
v___y_3274_ = v___y_3290_;
v___y_3275_ = v___x_3295_;
v___y_3276_ = v___y_3291_;
v___y_3277_ = v___y_3292_;
v___y_3278_ = v___y_3293_;
v___y_3279_ = v___x_3301_;
goto v___jp_3273_;
}
}
v___jp_3302_:
{
uint32_t v___x_3307_; uint32_t v___x_3308_; uint32_t v___x_3309_; uint32_t v___x_3310_; uint32_t v___x_3311_; uint8_t v___x_3312_; 
v___x_3307_ = lean_uint8_to_uint32(v___y_3306_);
v___x_3308_ = 24;
v___x_3309_ = lean_uint32_shift_left(v___x_3307_, v___x_3308_);
v___x_3310_ = lean_uint32_lor(v___y_3305_, v___x_3309_);
v___x_3311_ = 7;
v___x_3312_ = lean_uint32_dec_eq(v___x_3310_, v___x_3311_);
if (v___x_3312_ == 0)
{
lean_object* v___x_3313_; lean_object* v___x_3314_; 
v___x_3313_ = lean_alloc_ctor(1, 0, 4);
lean_ctor_set_uint32(v___x_3313_, 0, v___x_3310_);
v___x_3314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3314_, 0, v___x_3313_);
return v___x_3314_;
}
else
{
lean_object* v___x_3315_; uint8_t v___x_3316_; 
v___x_3315_ = lean_unsigned_to_nat(16u);
v___x_3316_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3018_, v___x_3315_);
if (v___x_3316_ == 0)
{
lean_object* v___x_3317_; lean_object* v___x_3318_; uint8_t v___x_3319_; 
v___x_3317_ = lean_box(v___x_3047_);
v___x_3318_ = l_outOfBounds___redArg(v___x_3317_);
lean_dec(v___x_3317_);
v___x_3319_ = lean_unbox(v___x_3318_);
lean_dec(v___x_3318_);
v___y_3290_ = v___y_3303_;
v___y_3291_ = v___x_3310_;
v___y_3292_ = v___x_3308_;
v___y_3293_ = v___y_3304_;
v___y_3294_ = v___x_3319_;
goto v___jp_3289_;
}
else
{
uint8_t v___x_3320_; 
v___x_3320_ = lean_byte_array_fget(v_b_3018_, v___x_3315_);
v___y_3290_ = v___y_3303_;
v___y_3291_ = v___x_3310_;
v___y_3292_ = v___x_3308_;
v___y_3293_ = v___y_3304_;
v___y_3294_ = v___x_3320_;
goto v___jp_3289_;
}
}
}
v___jp_3321_:
{
uint32_t v___x_3325_; uint32_t v___x_3326_; uint32_t v___x_3327_; uint32_t v___x_3328_; lean_object* v___x_3329_; uint8_t v___x_3330_; 
v___x_3325_ = lean_uint8_to_uint32(v___y_3324_);
v___x_3326_ = 16;
v___x_3327_ = lean_uint32_shift_left(v___x_3325_, v___x_3326_);
v___x_3328_ = lean_uint32_lor(v___y_3323_, v___x_3327_);
v___x_3329_ = lean_unsigned_to_nat(11u);
v___x_3330_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3018_, v___x_3329_);
if (v___x_3330_ == 0)
{
lean_object* v___x_3331_; lean_object* v___x_3332_; uint8_t v___x_3333_; 
v___x_3331_ = lean_box(v___x_3047_);
v___x_3332_ = l_outOfBounds___redArg(v___x_3331_);
lean_dec(v___x_3331_);
v___x_3333_ = lean_unbox(v___x_3332_);
lean_dec(v___x_3332_);
v___y_3303_ = v___y_3322_;
v___y_3304_ = v___x_3326_;
v___y_3305_ = v___x_3328_;
v___y_3306_ = v___x_3333_;
goto v___jp_3302_;
}
else
{
uint8_t v___x_3334_; 
v___x_3334_ = lean_byte_array_fget(v_b_3018_, v___x_3329_);
v___y_3303_ = v___y_3322_;
v___y_3304_ = v___x_3326_;
v___y_3305_ = v___x_3328_;
v___y_3306_ = v___x_3334_;
goto v___jp_3302_;
}
}
v___jp_3335_:
{
uint32_t v___x_3338_; uint32_t v___x_3339_; uint32_t v___x_3340_; uint32_t v___x_3341_; lean_object* v___x_3342_; uint8_t v___x_3343_; 
v___x_3338_ = lean_uint8_to_uint32(v___y_3337_);
v___x_3339_ = 8;
v___x_3340_ = lean_uint32_shift_left(v___x_3338_, v___x_3339_);
v___x_3341_ = lean_uint32_lor(v___y_3336_, v___x_3340_);
v___x_3342_ = lean_unsigned_to_nat(10u);
v___x_3343_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3018_, v___x_3342_);
if (v___x_3343_ == 0)
{
lean_object* v___x_3344_; lean_object* v___x_3345_; uint8_t v___x_3346_; 
v___x_3344_ = lean_box(v___x_3047_);
v___x_3345_ = l_outOfBounds___redArg(v___x_3344_);
lean_dec(v___x_3344_);
v___x_3346_ = lean_unbox(v___x_3345_);
lean_dec(v___x_3345_);
v___y_3322_ = v___x_3339_;
v___y_3323_ = v___x_3341_;
v___y_3324_ = v___x_3346_;
goto v___jp_3321_;
}
else
{
uint8_t v___x_3347_; 
v___x_3347_ = lean_byte_array_fget(v_b_3018_, v___x_3342_);
v___y_3322_ = v___x_3339_;
v___y_3323_ = v___x_3341_;
v___y_3324_ = v___x_3347_;
goto v___jp_3321_;
}
}
v___jp_3348_:
{
uint32_t v___x_3350_; lean_object* v___x_3351_; uint8_t v___x_3352_; 
v___x_3350_ = lean_uint8_to_uint32(v___y_3349_);
v___x_3351_ = lean_unsigned_to_nat(9u);
v___x_3352_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3018_, v___x_3351_);
if (v___x_3352_ == 0)
{
lean_object* v___x_3353_; lean_object* v___x_3354_; uint8_t v___x_3355_; 
v___x_3353_ = lean_box(v___x_3047_);
v___x_3354_ = l_outOfBounds___redArg(v___x_3353_);
lean_dec(v___x_3353_);
v___x_3355_ = lean_unbox(v___x_3354_);
lean_dec(v___x_3354_);
v___y_3336_ = v___x_3350_;
v___y_3337_ = v___x_3355_;
goto v___jp_3335_;
}
else
{
uint8_t v___x_3356_; 
v___x_3356_ = lean_byte_array_fget(v_b_3018_, v___x_3351_);
v___y_3336_ = v___x_3350_;
v___y_3337_ = v___x_3356_;
goto v___jp_3335_;
}
}
}
}
else
{
lean_object* v___x_3362_; lean_object* v___x_3363_; uint8_t v___x_3364_; 
v___x_3362_ = l_Lean_Server_Ilean_magic;
v___x_3363_ = lean_obj_once(&l_Lean_Server_Ilean_decodeHeader___closed__1, &l_Lean_Server_Ilean_decodeHeader___closed__1_once, _init_l_Lean_Server_Ilean_decodeHeader___closed__1);
v___x_3364_ = lean_nat_dec_lt(v___x_3037_, v___x_3363_);
if (v___x_3364_ == 0)
{
lean_object* v___x_3365_; lean_object* v___x_3366_; uint8_t v___x_3367_; 
v___x_3365_ = lean_unsigned_to_nat(0u);
v___x_3366_ = l_ByteArray_extract(v_b_3018_, v___x_3365_, v___x_3363_);
v___x_3367_ = lean_sarray_dec_eq(v___x_3366_, v___x_3362_);
lean_dec_ref(v___x_3366_);
if (v___x_3367_ == 0)
{
goto v___jp_3035_;
}
else
{
lean_object* v___x_3368_; 
v___x_3368_ = ((lean_object*)(l_Lean_Server_Ilean_decodeHeader___closed__2));
return v___x_3368_;
}
}
else
{
goto v___jp_3035_;
}
}
v___jp_3019_:
{
uint32_t v___x_3027_; uint32_t v___x_3028_; uint32_t v___x_3029_; uint64_t v___x_3030_; uint64_t v___x_3031_; uint64_t v___x_3032_; lean_object* v___x_3033_; lean_object* v___x_3034_; 
v___x_3027_ = lean_uint8_to_uint32(v___y_3026_);
v___x_3028_ = lean_uint32_shift_left(v___x_3027_, v___y_3025_);
v___x_3029_ = lean_uint32_lor(v___y_3023_, v___x_3028_);
v___x_3030_ = lean_uint32_to_uint64(v___x_3029_);
v___x_3031_ = lean_uint64_shift_left(v___x_3030_, v___y_3024_);
v___x_3032_ = lean_uint64_lor(v___y_3020_, v___x_3031_);
v___x_3033_ = lean_alloc_ctor(0, 0, 20);
lean_ctor_set_uint32(v___x_3033_, 16, v___y_3021_);
lean_ctor_set_uint64(v___x_3033_, 0, v___y_3022_);
lean_ctor_set_uint64(v___x_3033_, 8, v___x_3032_);
v___x_3034_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3034_, 0, v___x_3033_);
return v___x_3034_;
}
v___jp_3035_:
{
lean_object* v___x_3036_; 
v___x_3036_ = ((lean_object*)(l_Lean_Server_Ilean_decodeHeader___closed__0));
return v___x_3036_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_decodeHeader___boxed(lean_object* v_b_3369_){
_start:
{
lean_object* v_res_3370_; 
v_res_3370_ = l_Lean_Server_Ilean_decodeHeader(v_b_3369_);
lean_dec_ref(v_b_3369_);
return v_res_3370_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need(lean_object* v_n_3372_, lean_object* v_what_3373_, lean_object* v_a_3374_){
_start:
{
lean_object* v_b_3375_; lean_object* v_pos_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; uint8_t v___x_3379_; 
v_b_3375_ = lean_ctor_get(v_a_3374_, 0);
v_pos_3376_ = lean_ctor_get(v_a_3374_, 1);
v___x_3377_ = lean_byte_array_size(v_b_3375_);
v___x_3378_ = lean_nat_add(v_pos_3376_, v_n_3372_);
v___x_3379_ = lean_nat_dec_lt(v___x_3377_, v___x_3378_);
lean_dec(v___x_3378_);
if (v___x_3379_ == 0)
{
lean_object* v___x_3380_; lean_object* v___x_3381_; lean_object* v___x_3382_; 
lean_dec_ref(v_what_3373_);
v___x_3380_ = lean_box(0);
v___x_3381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3381_, 0, v___x_3380_);
lean_ctor_set(v___x_3381_, 1, v_a_3374_);
v___x_3382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3382_, 0, v___x_3381_);
return v___x_3382_;
}
else
{
lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; 
lean_dec_ref(v_a_3374_);
v___x_3383_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need___closed__0));
v___x_3384_ = lean_string_append(v_what_3373_, v___x_3383_);
v___x_3385_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3385_, 0, v___x_3384_);
v___x_3386_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3386_, 0, v___x_3385_);
return v___x_3386_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need___boxed(lean_object* v_n_3387_, lean_object* v_what_3388_, lean_object* v_a_3389_){
_start:
{
lean_object* v_res_3390_; 
v_res_3390_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need(v_n_3387_, v_what_3388_, v_a_3389_);
lean_dec(v_n_3387_);
return v_res_3390_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(lean_object* v_what_3391_, lean_object* v_a_3392_){
_start:
{
lean_object* v___x_3393_; lean_object* v___x_3394_; 
v___x_3393_ = lean_unsigned_to_nat(4u);
v___x_3394_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need(v___x_3393_, v_what_3391_, v_a_3392_);
if (lean_obj_tag(v___x_3394_) == 0)
{
lean_object* v_a_3395_; lean_object* v___x_3397_; uint8_t v_isShared_3398_; uint8_t v_isSharedCheck_3402_; 
v_a_3395_ = lean_ctor_get(v___x_3394_, 0);
v_isSharedCheck_3402_ = !lean_is_exclusive(v___x_3394_);
if (v_isSharedCheck_3402_ == 0)
{
v___x_3397_ = v___x_3394_;
v_isShared_3398_ = v_isSharedCheck_3402_;
goto v_resetjp_3396_;
}
else
{
lean_inc(v_a_3395_);
lean_dec(v___x_3394_);
v___x_3397_ = lean_box(0);
v_isShared_3398_ = v_isSharedCheck_3402_;
goto v_resetjp_3396_;
}
v_resetjp_3396_:
{
lean_object* v___x_3400_; 
if (v_isShared_3398_ == 0)
{
v___x_3400_ = v___x_3397_;
goto v_reusejp_3399_;
}
else
{
lean_object* v_reuseFailAlloc_3401_; 
v_reuseFailAlloc_3401_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3401_, 0, v_a_3395_);
v___x_3400_ = v_reuseFailAlloc_3401_;
goto v_reusejp_3399_;
}
v_reusejp_3399_:
{
return v___x_3400_;
}
}
}
else
{
lean_object* v_a_3403_; lean_object* v___x_3405_; uint8_t v_isShared_3406_; uint8_t v_isSharedCheck_3481_; 
v_a_3403_ = lean_ctor_get(v___x_3394_, 0);
v_isSharedCheck_3481_ = !lean_is_exclusive(v___x_3394_);
if (v_isSharedCheck_3481_ == 0)
{
v___x_3405_ = v___x_3394_;
v_isShared_3406_ = v_isSharedCheck_3481_;
goto v_resetjp_3404_;
}
else
{
lean_inc(v_a_3403_);
lean_dec(v___x_3394_);
v___x_3405_ = lean_box(0);
v_isShared_3406_ = v_isSharedCheck_3481_;
goto v_resetjp_3404_;
}
v_resetjp_3404_:
{
lean_object* v_snd_3407_; lean_object* v___x_3409_; uint8_t v_isShared_3410_; uint8_t v_isSharedCheck_3479_; 
v_snd_3407_ = lean_ctor_get(v_a_3403_, 1);
v_isSharedCheck_3479_ = !lean_is_exclusive(v_a_3403_);
if (v_isSharedCheck_3479_ == 0)
{
lean_object* v_unused_3480_; 
v_unused_3480_ = lean_ctor_get(v_a_3403_, 0);
lean_dec(v_unused_3480_);
v___x_3409_ = v_a_3403_;
v_isShared_3410_ = v_isSharedCheck_3479_;
goto v_resetjp_3408_;
}
else
{
lean_inc(v_snd_3407_);
lean_dec(v_a_3403_);
v___x_3409_ = lean_box(0);
v_isShared_3410_ = v_isSharedCheck_3479_;
goto v_resetjp_3408_;
}
v_resetjp_3408_:
{
lean_object* v_b_3411_; lean_object* v_pos_3412_; lean_object* v___x_3414_; uint8_t v_isShared_3415_; uint8_t v_isSharedCheck_3478_; 
v_b_3411_ = lean_ctor_get(v_snd_3407_, 0);
v_pos_3412_ = lean_ctor_get(v_snd_3407_, 1);
v_isSharedCheck_3478_ = !lean_is_exclusive(v_snd_3407_);
if (v_isSharedCheck_3478_ == 0)
{
v___x_3414_ = v_snd_3407_;
v_isShared_3415_ = v_isSharedCheck_3478_;
goto v_resetjp_3413_;
}
else
{
lean_inc(v_pos_3412_);
lean_inc(v_b_3411_);
lean_dec(v_snd_3407_);
v___x_3414_ = lean_box(0);
v_isShared_3415_ = v_isSharedCheck_3478_;
goto v_resetjp_3413_;
}
v_resetjp_3413_:
{
lean_object* v___x_3416_; lean_object* v___x_3418_; 
v___x_3416_ = lean_nat_add(v_pos_3412_, v___x_3393_);
lean_inc_ref(v_b_3411_);
if (v_isShared_3415_ == 0)
{
lean_ctor_set(v___x_3414_, 1, v___x_3416_);
v___x_3418_ = v___x_3414_;
goto v_reusejp_3417_;
}
else
{
lean_object* v_reuseFailAlloc_3477_; 
v_reuseFailAlloc_3477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3477_, 0, v_b_3411_);
lean_ctor_set(v_reuseFailAlloc_3477_, 1, v___x_3416_);
v___x_3418_ = v_reuseFailAlloc_3477_;
goto v_reusejp_3417_;
}
v_reusejp_3417_:
{
uint32_t v___y_3420_; uint8_t v___y_3421_; uint8_t v___x_3433_; uint32_t v___y_3435_; uint8_t v___y_3436_; uint32_t v___y_3449_; uint8_t v___y_3450_; uint8_t v___y_3463_; uint8_t v___x_3472_; 
v___x_3433_ = 0;
v___x_3472_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3411_, v_pos_3412_);
if (v___x_3472_ == 0)
{
lean_object* v___x_3473_; lean_object* v___x_3474_; uint8_t v___x_3475_; 
v___x_3473_ = lean_box(v___x_3433_);
v___x_3474_ = l_outOfBounds___redArg(v___x_3473_);
lean_dec(v___x_3473_);
v___x_3475_ = lean_unbox(v___x_3474_);
lean_dec(v___x_3474_);
v___y_3463_ = v___x_3475_;
goto v___jp_3462_;
}
else
{
uint8_t v___x_3476_; 
v___x_3476_ = lean_byte_array_fget(v_b_3411_, v_pos_3412_);
v___y_3463_ = v___x_3476_;
goto v___jp_3462_;
}
v___jp_3419_:
{
uint32_t v___x_3422_; uint32_t v___x_3423_; uint32_t v___x_3424_; uint32_t v___x_3425_; lean_object* v___x_3426_; lean_object* v___x_3428_; 
v___x_3422_ = lean_uint8_to_uint32(v___y_3421_);
v___x_3423_ = 24;
v___x_3424_ = lean_uint32_shift_left(v___x_3422_, v___x_3423_);
v___x_3425_ = lean_uint32_lor(v___y_3420_, v___x_3424_);
v___x_3426_ = lean_box_uint32(v___x_3425_);
if (v_isShared_3410_ == 0)
{
lean_ctor_set(v___x_3409_, 1, v___x_3418_);
lean_ctor_set(v___x_3409_, 0, v___x_3426_);
v___x_3428_ = v___x_3409_;
goto v_reusejp_3427_;
}
else
{
lean_object* v_reuseFailAlloc_3432_; 
v_reuseFailAlloc_3432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3432_, 0, v___x_3426_);
lean_ctor_set(v_reuseFailAlloc_3432_, 1, v___x_3418_);
v___x_3428_ = v_reuseFailAlloc_3432_;
goto v_reusejp_3427_;
}
v_reusejp_3427_:
{
lean_object* v___x_3430_; 
if (v_isShared_3406_ == 0)
{
lean_ctor_set(v___x_3405_, 0, v___x_3428_);
v___x_3430_ = v___x_3405_;
goto v_reusejp_3429_;
}
else
{
lean_object* v_reuseFailAlloc_3431_; 
v_reuseFailAlloc_3431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3431_, 0, v___x_3428_);
v___x_3430_ = v_reuseFailAlloc_3431_;
goto v_reusejp_3429_;
}
v_reusejp_3429_:
{
return v___x_3430_;
}
}
}
v___jp_3434_:
{
uint32_t v___x_3437_; uint32_t v___x_3438_; uint32_t v___x_3439_; uint32_t v___x_3440_; lean_object* v___x_3441_; lean_object* v___x_3442_; uint8_t v___x_3443_; 
v___x_3437_ = lean_uint8_to_uint32(v___y_3436_);
v___x_3438_ = 16;
v___x_3439_ = lean_uint32_shift_left(v___x_3437_, v___x_3438_);
v___x_3440_ = lean_uint32_lor(v___y_3435_, v___x_3439_);
v___x_3441_ = lean_unsigned_to_nat(3u);
v___x_3442_ = lean_nat_add(v_pos_3412_, v___x_3441_);
lean_dec(v_pos_3412_);
v___x_3443_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3411_, v___x_3442_);
if (v___x_3443_ == 0)
{
lean_object* v___x_3444_; lean_object* v___x_3445_; uint8_t v___x_3446_; 
lean_dec(v___x_3442_);
lean_dec_ref(v_b_3411_);
v___x_3444_ = lean_box(v___x_3433_);
v___x_3445_ = l_outOfBounds___redArg(v___x_3444_);
lean_dec(v___x_3444_);
v___x_3446_ = lean_unbox(v___x_3445_);
lean_dec(v___x_3445_);
v___y_3420_ = v___x_3440_;
v___y_3421_ = v___x_3446_;
goto v___jp_3419_;
}
else
{
uint8_t v___x_3447_; 
v___x_3447_ = lean_byte_array_fget(v_b_3411_, v___x_3442_);
lean_dec(v___x_3442_);
lean_dec_ref(v_b_3411_);
v___y_3420_ = v___x_3440_;
v___y_3421_ = v___x_3447_;
goto v___jp_3419_;
}
}
v___jp_3448_:
{
uint32_t v___x_3451_; uint32_t v___x_3452_; uint32_t v___x_3453_; uint32_t v___x_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; uint8_t v___x_3457_; 
v___x_3451_ = lean_uint8_to_uint32(v___y_3450_);
v___x_3452_ = 8;
v___x_3453_ = lean_uint32_shift_left(v___x_3451_, v___x_3452_);
v___x_3454_ = lean_uint32_lor(v___y_3449_, v___x_3453_);
v___x_3455_ = lean_unsigned_to_nat(2u);
v___x_3456_ = lean_nat_add(v_pos_3412_, v___x_3455_);
v___x_3457_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3411_, v___x_3456_);
if (v___x_3457_ == 0)
{
lean_object* v___x_3458_; lean_object* v___x_3459_; uint8_t v___x_3460_; 
lean_dec(v___x_3456_);
v___x_3458_ = lean_box(v___x_3433_);
v___x_3459_ = l_outOfBounds___redArg(v___x_3458_);
lean_dec(v___x_3458_);
v___x_3460_ = lean_unbox(v___x_3459_);
lean_dec(v___x_3459_);
v___y_3435_ = v___x_3454_;
v___y_3436_ = v___x_3460_;
goto v___jp_3434_;
}
else
{
uint8_t v___x_3461_; 
v___x_3461_ = lean_byte_array_fget(v_b_3411_, v___x_3456_);
lean_dec(v___x_3456_);
v___y_3435_ = v___x_3454_;
v___y_3436_ = v___x_3461_;
goto v___jp_3434_;
}
}
v___jp_3462_:
{
uint32_t v___x_3464_; lean_object* v___x_3465_; lean_object* v___x_3466_; uint8_t v___x_3467_; 
v___x_3464_ = lean_uint8_to_uint32(v___y_3463_);
v___x_3465_ = lean_unsigned_to_nat(1u);
v___x_3466_ = lean_nat_add(v_pos_3412_, v___x_3465_);
v___x_3467_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3411_, v___x_3466_);
if (v___x_3467_ == 0)
{
lean_object* v___x_3468_; lean_object* v___x_3469_; uint8_t v___x_3470_; 
lean_dec(v___x_3466_);
v___x_3468_ = lean_box(v___x_3433_);
v___x_3469_ = l_outOfBounds___redArg(v___x_3468_);
lean_dec(v___x_3468_);
v___x_3470_ = lean_unbox(v___x_3469_);
lean_dec(v___x_3469_);
v___y_3449_ = v___x_3464_;
v___y_3450_ = v___x_3470_;
goto v___jp_3448_;
}
else
{
uint8_t v___x_3471_; 
v___x_3471_ = lean_byte_array_fget(v_b_3411_, v___x_3466_);
lean_dec(v___x_3466_);
v___y_3449_ = v___x_3464_;
v___y_3450_ = v___x_3471_;
goto v___jp_3448_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_count(lean_object* v_recordSize_3482_, lean_object* v_what_3483_, lean_object* v_a_3484_){
_start:
{
lean_object* v___x_3485_; 
lean_inc_ref(v_what_3483_);
v___x_3485_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(v_what_3483_, v_a_3484_);
if (lean_obj_tag(v___x_3485_) == 0)
{
lean_object* v_a_3486_; lean_object* v___x_3488_; uint8_t v_isShared_3489_; uint8_t v_isSharedCheck_3493_; 
lean_dec_ref(v_what_3483_);
v_a_3486_ = lean_ctor_get(v___x_3485_, 0);
v_isSharedCheck_3493_ = !lean_is_exclusive(v___x_3485_);
if (v_isSharedCheck_3493_ == 0)
{
v___x_3488_ = v___x_3485_;
v_isShared_3489_ = v_isSharedCheck_3493_;
goto v_resetjp_3487_;
}
else
{
lean_inc(v_a_3486_);
lean_dec(v___x_3485_);
v___x_3488_ = lean_box(0);
v_isShared_3489_ = v_isSharedCheck_3493_;
goto v_resetjp_3487_;
}
v_resetjp_3487_:
{
lean_object* v___x_3491_; 
if (v_isShared_3489_ == 0)
{
v___x_3491_ = v___x_3488_;
goto v_reusejp_3490_;
}
else
{
lean_object* v_reuseFailAlloc_3492_; 
v_reuseFailAlloc_3492_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3492_, 0, v_a_3486_);
v___x_3491_ = v_reuseFailAlloc_3492_;
goto v_reusejp_3490_;
}
v_reusejp_3490_:
{
return v___x_3491_;
}
}
}
else
{
lean_object* v_a_3494_; lean_object* v_fst_3495_; lean_object* v_snd_3496_; uint32_t v___x_3497_; lean_object* v___x_3498_; lean_object* v___x_3499_; lean_object* v___x_3500_; 
v_a_3494_ = lean_ctor_get(v___x_3485_, 0);
lean_inc(v_a_3494_);
lean_dec_ref_known(v___x_3485_, 1);
v_fst_3495_ = lean_ctor_get(v_a_3494_, 0);
lean_inc(v_fst_3495_);
v_snd_3496_ = lean_ctor_get(v_a_3494_, 1);
lean_inc(v_snd_3496_);
lean_dec(v_a_3494_);
v___x_3497_ = lean_unbox_uint32(v_fst_3495_);
lean_dec(v_fst_3495_);
v___x_3498_ = lean_uint32_to_nat(v___x_3497_);
v___x_3499_ = lean_nat_mul(v___x_3498_, v_recordSize_3482_);
v___x_3500_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need(v___x_3499_, v_what_3483_, v_snd_3496_);
lean_dec(v___x_3499_);
if (lean_obj_tag(v___x_3500_) == 0)
{
lean_object* v_a_3501_; lean_object* v___x_3503_; uint8_t v_isShared_3504_; uint8_t v_isSharedCheck_3508_; 
lean_dec(v___x_3498_);
v_a_3501_ = lean_ctor_get(v___x_3500_, 0);
v_isSharedCheck_3508_ = !lean_is_exclusive(v___x_3500_);
if (v_isSharedCheck_3508_ == 0)
{
v___x_3503_ = v___x_3500_;
v_isShared_3504_ = v_isSharedCheck_3508_;
goto v_resetjp_3502_;
}
else
{
lean_inc(v_a_3501_);
lean_dec(v___x_3500_);
v___x_3503_ = lean_box(0);
v_isShared_3504_ = v_isSharedCheck_3508_;
goto v_resetjp_3502_;
}
v_resetjp_3502_:
{
lean_object* v___x_3506_; 
if (v_isShared_3504_ == 0)
{
v___x_3506_ = v___x_3503_;
goto v_reusejp_3505_;
}
else
{
lean_object* v_reuseFailAlloc_3507_; 
v_reuseFailAlloc_3507_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3507_, 0, v_a_3501_);
v___x_3506_ = v_reuseFailAlloc_3507_;
goto v_reusejp_3505_;
}
v_reusejp_3505_:
{
return v___x_3506_;
}
}
}
else
{
lean_object* v_a_3509_; lean_object* v___x_3511_; uint8_t v_isShared_3512_; uint8_t v_isSharedCheck_3525_; 
v_a_3509_ = lean_ctor_get(v___x_3500_, 0);
v_isSharedCheck_3525_ = !lean_is_exclusive(v___x_3500_);
if (v_isSharedCheck_3525_ == 0)
{
v___x_3511_ = v___x_3500_;
v_isShared_3512_ = v_isSharedCheck_3525_;
goto v_resetjp_3510_;
}
else
{
lean_inc(v_a_3509_);
lean_dec(v___x_3500_);
v___x_3511_ = lean_box(0);
v_isShared_3512_ = v_isSharedCheck_3525_;
goto v_resetjp_3510_;
}
v_resetjp_3510_:
{
lean_object* v_snd_3513_; lean_object* v___x_3515_; uint8_t v_isShared_3516_; uint8_t v_isSharedCheck_3523_; 
v_snd_3513_ = lean_ctor_get(v_a_3509_, 1);
v_isSharedCheck_3523_ = !lean_is_exclusive(v_a_3509_);
if (v_isSharedCheck_3523_ == 0)
{
lean_object* v_unused_3524_; 
v_unused_3524_ = lean_ctor_get(v_a_3509_, 0);
lean_dec(v_unused_3524_);
v___x_3515_ = v_a_3509_;
v_isShared_3516_ = v_isSharedCheck_3523_;
goto v_resetjp_3514_;
}
else
{
lean_inc(v_snd_3513_);
lean_dec(v_a_3509_);
v___x_3515_ = lean_box(0);
v_isShared_3516_ = v_isSharedCheck_3523_;
goto v_resetjp_3514_;
}
v_resetjp_3514_:
{
lean_object* v___x_3518_; 
if (v_isShared_3516_ == 0)
{
lean_ctor_set(v___x_3515_, 0, v___x_3498_);
v___x_3518_ = v___x_3515_;
goto v_reusejp_3517_;
}
else
{
lean_object* v_reuseFailAlloc_3522_; 
v_reuseFailAlloc_3522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3522_, 0, v___x_3498_);
lean_ctor_set(v_reuseFailAlloc_3522_, 1, v_snd_3513_);
v___x_3518_ = v_reuseFailAlloc_3522_;
goto v_reusejp_3517_;
}
v_reusejp_3517_:
{
lean_object* v___x_3520_; 
if (v_isShared_3512_ == 0)
{
lean_ctor_set(v___x_3511_, 0, v___x_3518_);
v___x_3520_ = v___x_3511_;
goto v_reusejp_3519_;
}
else
{
lean_object* v_reuseFailAlloc_3521_; 
v_reuseFailAlloc_3521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3521_, 0, v___x_3518_);
v___x_3520_ = v_reuseFailAlloc_3521_;
goto v_reusejp_3519_;
}
v_reusejp_3519_:
{
return v___x_3520_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_count___boxed(lean_object* v_recordSize_3526_, lean_object* v_what_3527_, lean_object* v_a_3528_){
_start:
{
lean_object* v_res_3529_; 
v_res_3529_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_count(v_recordSize_3526_, v_what_3527_, v_a_3528_);
lean_dec(v_recordSize_3526_);
return v_res_3529_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange(lean_object* v_a_3531_){
_start:
{
lean_object* v___x_3532_; lean_object* v___x_3533_; 
v___x_3532_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange___closed__0));
v___x_3533_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(v___x_3532_, v_a_3531_);
if (lean_obj_tag(v___x_3533_) == 0)
{
lean_object* v_a_3534_; lean_object* v___x_3536_; uint8_t v_isShared_3537_; uint8_t v_isSharedCheck_3541_; 
v_a_3534_ = lean_ctor_get(v___x_3533_, 0);
v_isSharedCheck_3541_ = !lean_is_exclusive(v___x_3533_);
if (v_isSharedCheck_3541_ == 0)
{
v___x_3536_ = v___x_3533_;
v_isShared_3537_ = v_isSharedCheck_3541_;
goto v_resetjp_3535_;
}
else
{
lean_inc(v_a_3534_);
lean_dec(v___x_3533_);
v___x_3536_ = lean_box(0);
v_isShared_3537_ = v_isSharedCheck_3541_;
goto v_resetjp_3535_;
}
v_resetjp_3535_:
{
lean_object* v___x_3539_; 
if (v_isShared_3537_ == 0)
{
v___x_3539_ = v___x_3536_;
goto v_reusejp_3538_;
}
else
{
lean_object* v_reuseFailAlloc_3540_; 
v_reuseFailAlloc_3540_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3540_, 0, v_a_3534_);
v___x_3539_ = v_reuseFailAlloc_3540_;
goto v_reusejp_3538_;
}
v_reusejp_3538_:
{
return v___x_3539_;
}
}
}
else
{
lean_object* v_a_3542_; lean_object* v_fst_3543_; lean_object* v_snd_3544_; lean_object* v___x_3546_; uint8_t v_isShared_3547_; uint8_t v_isSharedCheck_3623_; 
v_a_3542_ = lean_ctor_get(v___x_3533_, 0);
lean_inc(v_a_3542_);
lean_dec_ref_known(v___x_3533_, 1);
v_fst_3543_ = lean_ctor_get(v_a_3542_, 0);
v_snd_3544_ = lean_ctor_get(v_a_3542_, 1);
v_isSharedCheck_3623_ = !lean_is_exclusive(v_a_3542_);
if (v_isSharedCheck_3623_ == 0)
{
v___x_3546_ = v_a_3542_;
v_isShared_3547_ = v_isSharedCheck_3623_;
goto v_resetjp_3545_;
}
else
{
lean_inc(v_snd_3544_);
lean_inc(v_fst_3543_);
lean_dec(v_a_3542_);
v___x_3546_ = lean_box(0);
v_isShared_3547_ = v_isSharedCheck_3623_;
goto v_resetjp_3545_;
}
v_resetjp_3545_:
{
lean_object* v___x_3548_; 
v___x_3548_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(v___x_3532_, v_snd_3544_);
if (lean_obj_tag(v___x_3548_) == 0)
{
lean_object* v_a_3549_; lean_object* v___x_3551_; uint8_t v_isShared_3552_; uint8_t v_isSharedCheck_3556_; 
lean_del_object(v___x_3546_);
lean_dec(v_fst_3543_);
v_a_3549_ = lean_ctor_get(v___x_3548_, 0);
v_isSharedCheck_3556_ = !lean_is_exclusive(v___x_3548_);
if (v_isSharedCheck_3556_ == 0)
{
v___x_3551_ = v___x_3548_;
v_isShared_3552_ = v_isSharedCheck_3556_;
goto v_resetjp_3550_;
}
else
{
lean_inc(v_a_3549_);
lean_dec(v___x_3548_);
v___x_3551_ = lean_box(0);
v_isShared_3552_ = v_isSharedCheck_3556_;
goto v_resetjp_3550_;
}
v_resetjp_3550_:
{
lean_object* v___x_3554_; 
if (v_isShared_3552_ == 0)
{
v___x_3554_ = v___x_3551_;
goto v_reusejp_3553_;
}
else
{
lean_object* v_reuseFailAlloc_3555_; 
v_reuseFailAlloc_3555_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3555_, 0, v_a_3549_);
v___x_3554_ = v_reuseFailAlloc_3555_;
goto v_reusejp_3553_;
}
v_reusejp_3553_:
{
return v___x_3554_;
}
}
}
else
{
lean_object* v_a_3557_; lean_object* v_fst_3558_; lean_object* v_snd_3559_; lean_object* v___x_3561_; uint8_t v_isShared_3562_; uint8_t v_isSharedCheck_3622_; 
v_a_3557_ = lean_ctor_get(v___x_3548_, 0);
lean_inc(v_a_3557_);
lean_dec_ref_known(v___x_3548_, 1);
v_fst_3558_ = lean_ctor_get(v_a_3557_, 0);
v_snd_3559_ = lean_ctor_get(v_a_3557_, 1);
v_isSharedCheck_3622_ = !lean_is_exclusive(v_a_3557_);
if (v_isSharedCheck_3622_ == 0)
{
v___x_3561_ = v_a_3557_;
v_isShared_3562_ = v_isSharedCheck_3622_;
goto v_resetjp_3560_;
}
else
{
lean_inc(v_snd_3559_);
lean_inc(v_fst_3558_);
lean_dec(v_a_3557_);
v___x_3561_ = lean_box(0);
v_isShared_3562_ = v_isSharedCheck_3622_;
goto v_resetjp_3560_;
}
v_resetjp_3560_:
{
lean_object* v___x_3563_; 
v___x_3563_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(v___x_3532_, v_snd_3559_);
if (lean_obj_tag(v___x_3563_) == 0)
{
lean_object* v_a_3564_; lean_object* v___x_3566_; uint8_t v_isShared_3567_; uint8_t v_isSharedCheck_3571_; 
lean_del_object(v___x_3561_);
lean_dec(v_fst_3558_);
lean_del_object(v___x_3546_);
lean_dec(v_fst_3543_);
v_a_3564_ = lean_ctor_get(v___x_3563_, 0);
v_isSharedCheck_3571_ = !lean_is_exclusive(v___x_3563_);
if (v_isSharedCheck_3571_ == 0)
{
v___x_3566_ = v___x_3563_;
v_isShared_3567_ = v_isSharedCheck_3571_;
goto v_resetjp_3565_;
}
else
{
lean_inc(v_a_3564_);
lean_dec(v___x_3563_);
v___x_3566_ = lean_box(0);
v_isShared_3567_ = v_isSharedCheck_3571_;
goto v_resetjp_3565_;
}
v_resetjp_3565_:
{
lean_object* v___x_3569_; 
if (v_isShared_3567_ == 0)
{
v___x_3569_ = v___x_3566_;
goto v_reusejp_3568_;
}
else
{
lean_object* v_reuseFailAlloc_3570_; 
v_reuseFailAlloc_3570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3570_, 0, v_a_3564_);
v___x_3569_ = v_reuseFailAlloc_3570_;
goto v_reusejp_3568_;
}
v_reusejp_3568_:
{
return v___x_3569_;
}
}
}
else
{
lean_object* v_a_3572_; lean_object* v_fst_3573_; lean_object* v_snd_3574_; lean_object* v___x_3576_; uint8_t v_isShared_3577_; uint8_t v_isSharedCheck_3621_; 
v_a_3572_ = lean_ctor_get(v___x_3563_, 0);
lean_inc(v_a_3572_);
lean_dec_ref_known(v___x_3563_, 1);
v_fst_3573_ = lean_ctor_get(v_a_3572_, 0);
v_snd_3574_ = lean_ctor_get(v_a_3572_, 1);
v_isSharedCheck_3621_ = !lean_is_exclusive(v_a_3572_);
if (v_isSharedCheck_3621_ == 0)
{
v___x_3576_ = v_a_3572_;
v_isShared_3577_ = v_isSharedCheck_3621_;
goto v_resetjp_3575_;
}
else
{
lean_inc(v_snd_3574_);
lean_inc(v_fst_3573_);
lean_dec(v_a_3572_);
v___x_3576_ = lean_box(0);
v_isShared_3577_ = v_isSharedCheck_3621_;
goto v_resetjp_3575_;
}
v_resetjp_3575_:
{
lean_object* v___x_3578_; 
v___x_3578_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(v___x_3532_, v_snd_3574_);
if (lean_obj_tag(v___x_3578_) == 0)
{
lean_object* v_a_3579_; lean_object* v___x_3581_; uint8_t v_isShared_3582_; uint8_t v_isSharedCheck_3586_; 
lean_del_object(v___x_3576_);
lean_dec(v_fst_3573_);
lean_del_object(v___x_3561_);
lean_dec(v_fst_3558_);
lean_del_object(v___x_3546_);
lean_dec(v_fst_3543_);
v_a_3579_ = lean_ctor_get(v___x_3578_, 0);
v_isSharedCheck_3586_ = !lean_is_exclusive(v___x_3578_);
if (v_isSharedCheck_3586_ == 0)
{
v___x_3581_ = v___x_3578_;
v_isShared_3582_ = v_isSharedCheck_3586_;
goto v_resetjp_3580_;
}
else
{
lean_inc(v_a_3579_);
lean_dec(v___x_3578_);
v___x_3581_ = lean_box(0);
v_isShared_3582_ = v_isSharedCheck_3586_;
goto v_resetjp_3580_;
}
v_resetjp_3580_:
{
lean_object* v___x_3584_; 
if (v_isShared_3582_ == 0)
{
v___x_3584_ = v___x_3581_;
goto v_reusejp_3583_;
}
else
{
lean_object* v_reuseFailAlloc_3585_; 
v_reuseFailAlloc_3585_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3585_, 0, v_a_3579_);
v___x_3584_ = v_reuseFailAlloc_3585_;
goto v_reusejp_3583_;
}
v_reusejp_3583_:
{
return v___x_3584_;
}
}
}
else
{
lean_object* v_a_3587_; lean_object* v___x_3589_; uint8_t v_isShared_3590_; uint8_t v_isSharedCheck_3620_; 
v_a_3587_ = lean_ctor_get(v___x_3578_, 0);
v_isSharedCheck_3620_ = !lean_is_exclusive(v___x_3578_);
if (v_isSharedCheck_3620_ == 0)
{
v___x_3589_ = v___x_3578_;
v_isShared_3590_ = v_isSharedCheck_3620_;
goto v_resetjp_3588_;
}
else
{
lean_inc(v_a_3587_);
lean_dec(v___x_3578_);
v___x_3589_ = lean_box(0);
v_isShared_3590_ = v_isSharedCheck_3620_;
goto v_resetjp_3588_;
}
v_resetjp_3588_:
{
lean_object* v_fst_3591_; lean_object* v_snd_3592_; lean_object* v___x_3594_; uint8_t v_isShared_3595_; uint8_t v_isSharedCheck_3619_; 
v_fst_3591_ = lean_ctor_get(v_a_3587_, 0);
v_snd_3592_ = lean_ctor_get(v_a_3587_, 1);
v_isSharedCheck_3619_ = !lean_is_exclusive(v_a_3587_);
if (v_isSharedCheck_3619_ == 0)
{
v___x_3594_ = v_a_3587_;
v_isShared_3595_ = v_isSharedCheck_3619_;
goto v_resetjp_3593_;
}
else
{
lean_inc(v_snd_3592_);
lean_inc(v_fst_3591_);
lean_dec(v_a_3587_);
v___x_3594_ = lean_box(0);
v_isShared_3595_ = v_isSharedCheck_3619_;
goto v_resetjp_3593_;
}
v_resetjp_3593_:
{
uint32_t v___x_3596_; lean_object* v___x_3597_; uint32_t v___x_3598_; lean_object* v___x_3599_; lean_object* v___x_3601_; 
v___x_3596_ = lean_unbox_uint32(v_fst_3543_);
lean_dec(v_fst_3543_);
v___x_3597_ = lean_uint32_to_nat(v___x_3596_);
v___x_3598_ = lean_unbox_uint32(v_fst_3558_);
lean_dec(v_fst_3558_);
v___x_3599_ = lean_uint32_to_nat(v___x_3598_);
if (v_isShared_3577_ == 0)
{
lean_ctor_set(v___x_3576_, 1, v___x_3599_);
lean_ctor_set(v___x_3576_, 0, v___x_3597_);
v___x_3601_ = v___x_3576_;
goto v_reusejp_3600_;
}
else
{
lean_object* v_reuseFailAlloc_3618_; 
v_reuseFailAlloc_3618_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3618_, 0, v___x_3597_);
lean_ctor_set(v_reuseFailAlloc_3618_, 1, v___x_3599_);
v___x_3601_ = v_reuseFailAlloc_3618_;
goto v_reusejp_3600_;
}
v_reusejp_3600_:
{
uint32_t v___x_3602_; lean_object* v___x_3603_; uint32_t v___x_3604_; lean_object* v___x_3605_; lean_object* v___x_3607_; 
v___x_3602_ = lean_unbox_uint32(v_fst_3573_);
lean_dec(v_fst_3573_);
v___x_3603_ = lean_uint32_to_nat(v___x_3602_);
v___x_3604_ = lean_unbox_uint32(v_fst_3591_);
lean_dec(v_fst_3591_);
v___x_3605_ = lean_uint32_to_nat(v___x_3604_);
if (v_isShared_3562_ == 0)
{
lean_ctor_set(v___x_3561_, 1, v___x_3605_);
lean_ctor_set(v___x_3561_, 0, v___x_3603_);
v___x_3607_ = v___x_3561_;
goto v_reusejp_3606_;
}
else
{
lean_object* v_reuseFailAlloc_3617_; 
v_reuseFailAlloc_3617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3617_, 0, v___x_3603_);
lean_ctor_set(v_reuseFailAlloc_3617_, 1, v___x_3605_);
v___x_3607_ = v_reuseFailAlloc_3617_;
goto v_reusejp_3606_;
}
v_reusejp_3606_:
{
lean_object* v___x_3609_; 
if (v_isShared_3547_ == 0)
{
lean_ctor_set(v___x_3546_, 1, v___x_3607_);
lean_ctor_set(v___x_3546_, 0, v___x_3601_);
v___x_3609_ = v___x_3546_;
goto v_reusejp_3608_;
}
else
{
lean_object* v_reuseFailAlloc_3616_; 
v_reuseFailAlloc_3616_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3616_, 0, v___x_3601_);
lean_ctor_set(v_reuseFailAlloc_3616_, 1, v___x_3607_);
v___x_3609_ = v_reuseFailAlloc_3616_;
goto v_reusejp_3608_;
}
v_reusejp_3608_:
{
lean_object* v___x_3611_; 
if (v_isShared_3595_ == 0)
{
lean_ctor_set(v___x_3594_, 0, v___x_3609_);
v___x_3611_ = v___x_3594_;
goto v_reusejp_3610_;
}
else
{
lean_object* v_reuseFailAlloc_3615_; 
v_reuseFailAlloc_3615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3615_, 0, v___x_3609_);
lean_ctor_set(v_reuseFailAlloc_3615_, 1, v_snd_3592_);
v___x_3611_ = v_reuseFailAlloc_3615_;
goto v_reusejp_3610_;
}
v_reusejp_3610_:
{
lean_object* v___x_3613_; 
if (v_isShared_3590_ == 0)
{
lean_ctor_set(v___x_3589_, 0, v___x_3611_);
v___x_3613_ = v___x_3589_;
goto v_reusejp_3612_;
}
else
{
lean_object* v_reuseFailAlloc_3614_; 
v_reuseFailAlloc_3614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3614_, 0, v___x_3611_);
v___x_3613_ = v_reuseFailAlloc_3614_;
goto v_reusejp_3612_;
}
v_reusejp_3612_:
{
return v___x_3613_;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___lam__0(lean_object* v_fst_3625_, uint32_t v_i_3626_, lean_object* v_what_3627_, lean_object* v___y_3628_){
_start:
{
lean_object* v___x_3629_; lean_object* v___x_3630_; uint8_t v___x_3631_; 
v___x_3629_ = lean_uint32_to_nat(v_i_3626_);
v___x_3630_ = lean_array_get_size(v_fst_3625_);
v___x_3631_ = lean_nat_dec_lt(v___x_3629_, v___x_3630_);
if (v___x_3631_ == 0)
{
lean_object* v___x_3632_; lean_object* v___x_3633_; lean_object* v___x_3634_; lean_object* v___x_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; 
lean_dec_ref(v___y_3628_);
v___x_3632_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___lam__0___closed__0));
v___x_3633_ = lean_string_append(v_what_3627_, v___x_3632_);
v___x_3634_ = l_Nat_reprFast(v___x_3629_);
v___x_3635_ = lean_string_append(v___x_3633_, v___x_3634_);
lean_dec_ref(v___x_3634_);
v___x_3636_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3636_, 0, v___x_3635_);
v___x_3637_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3637_, 0, v___x_3636_);
return v___x_3637_;
}
else
{
lean_object* v___x_3638_; lean_object* v___x_3639_; lean_object* v___x_3640_; 
lean_dec_ref(v_what_3627_);
v___x_3638_ = lean_array_fget_borrowed(v_fst_3625_, v___x_3629_);
lean_dec(v___x_3629_);
lean_inc(v___x_3638_);
v___x_3639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3639_, 0, v___x_3638_);
lean_ctor_set(v___x_3639_, 1, v___y_3628_);
v___x_3640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3640_, 0, v___x_3639_);
return v___x_3640_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___lam__0___boxed(lean_object* v_fst_3641_, lean_object* v_i_3642_, lean_object* v_what_3643_, lean_object* v___y_3644_){
_start:
{
uint32_t v_i_boxed_3645_; lean_object* v_res_3646_; 
v_i_boxed_3645_ = lean_unbox_uint32(v_i_3642_);
lean_dec(v_i_3642_);
v_res_3646_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___lam__0(v_fst_3641_, v_i_boxed_3645_, v_what_3643_, v___y_3644_);
lean_dec_ref(v_fst_3641_);
return v_res_3646_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg(lean_object* v_fst_3649_, lean_object* v_range_3650_, lean_object* v_b_3651_, lean_object* v_i_3652_, lean_object* v___y_3653_){
_start:
{
lean_object* v_stop_3654_; lean_object* v_step_3655_; uint8_t v___x_3656_; 
v_stop_3654_ = lean_ctor_get(v_range_3650_, 1);
v_step_3655_ = lean_ctor_get(v_range_3650_, 2);
v___x_3656_ = lean_nat_dec_lt(v_i_3652_, v_stop_3654_);
if (v___x_3656_ == 0)
{
lean_object* v___x_3657_; lean_object* v___x_3658_; 
lean_dec(v_i_3652_);
v___x_3657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3657_, 0, v_b_3651_);
lean_ctor_set(v___x_3657_, 1, v___y_3653_);
v___x_3658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3658_, 0, v___x_3657_);
return v___x_3658_;
}
else
{
lean_object* v___x_3659_; lean_object* v___x_3660_; 
v___x_3659_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__0));
v___x_3660_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(v___x_3659_, v___y_3653_);
if (lean_obj_tag(v___x_3660_) == 0)
{
lean_object* v_a_3661_; lean_object* v___x_3663_; uint8_t v_isShared_3664_; uint8_t v_isSharedCheck_3668_; 
lean_dec(v_i_3652_);
lean_dec_ref(v_b_3651_);
v_a_3661_ = lean_ctor_get(v___x_3660_, 0);
v_isSharedCheck_3668_ = !lean_is_exclusive(v___x_3660_);
if (v_isSharedCheck_3668_ == 0)
{
v___x_3663_ = v___x_3660_;
v_isShared_3664_ = v_isSharedCheck_3668_;
goto v_resetjp_3662_;
}
else
{
lean_inc(v_a_3661_);
lean_dec(v___x_3660_);
v___x_3663_ = lean_box(0);
v_isShared_3664_ = v_isSharedCheck_3668_;
goto v_resetjp_3662_;
}
v_resetjp_3662_:
{
lean_object* v___x_3666_; 
if (v_isShared_3664_ == 0)
{
v___x_3666_ = v___x_3663_;
goto v_reusejp_3665_;
}
else
{
lean_object* v_reuseFailAlloc_3667_; 
v_reuseFailAlloc_3667_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3667_, 0, v_a_3661_);
v___x_3666_ = v_reuseFailAlloc_3667_;
goto v_reusejp_3665_;
}
v_reusejp_3665_:
{
return v___x_3666_;
}
}
}
else
{
lean_object* v_a_3669_; lean_object* v_fst_3670_; lean_object* v_snd_3671_; lean_object* v___x_3672_; 
v_a_3669_ = lean_ctor_get(v___x_3660_, 0);
lean_inc(v_a_3669_);
lean_dec_ref_known(v___x_3660_, 1);
v_fst_3670_ = lean_ctor_get(v_a_3669_, 0);
lean_inc(v_fst_3670_);
v_snd_3671_ = lean_ctor_get(v_a_3669_, 1);
lean_inc(v_snd_3671_);
lean_dec(v_a_3669_);
v___x_3672_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(v___x_3659_, v_snd_3671_);
if (lean_obj_tag(v___x_3672_) == 0)
{
lean_object* v_a_3673_; lean_object* v___x_3675_; uint8_t v_isShared_3676_; uint8_t v_isSharedCheck_3680_; 
lean_dec(v_fst_3670_);
lean_dec(v_i_3652_);
lean_dec_ref(v_b_3651_);
v_a_3673_ = lean_ctor_get(v___x_3672_, 0);
v_isSharedCheck_3680_ = !lean_is_exclusive(v___x_3672_);
if (v_isSharedCheck_3680_ == 0)
{
v___x_3675_ = v___x_3672_;
v_isShared_3676_ = v_isSharedCheck_3680_;
goto v_resetjp_3674_;
}
else
{
lean_inc(v_a_3673_);
lean_dec(v___x_3672_);
v___x_3675_ = lean_box(0);
v_isShared_3676_ = v_isSharedCheck_3680_;
goto v_resetjp_3674_;
}
v_resetjp_3674_:
{
lean_object* v___x_3678_; 
if (v_isShared_3676_ == 0)
{
v___x_3678_ = v___x_3675_;
goto v_reusejp_3677_;
}
else
{
lean_object* v_reuseFailAlloc_3679_; 
v_reuseFailAlloc_3679_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3679_, 0, v_a_3673_);
v___x_3678_ = v_reuseFailAlloc_3679_;
goto v_reusejp_3677_;
}
v_reusejp_3677_:
{
return v___x_3678_;
}
}
}
else
{
lean_object* v_a_3681_; lean_object* v_fst_3682_; lean_object* v_snd_3683_; uint32_t v___x_3684_; lean_object* v___x_3685_; 
v_a_3681_ = lean_ctor_get(v___x_3672_, 0);
lean_inc(v_a_3681_);
lean_dec_ref_known(v___x_3672_, 1);
v_fst_3682_ = lean_ctor_get(v_a_3681_, 0);
lean_inc(v_fst_3682_);
v_snd_3683_ = lean_ctor_get(v_a_3681_, 1);
lean_inc(v_snd_3683_);
lean_dec(v_a_3681_);
v___x_3684_ = lean_unbox_uint32(v_fst_3682_);
lean_dec(v_fst_3682_);
v___x_3685_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___lam__0(v_fst_3649_, v___x_3684_, v___x_3659_, v_snd_3683_);
if (lean_obj_tag(v___x_3685_) == 0)
{
lean_object* v_a_3686_; lean_object* v___x_3688_; uint8_t v_isShared_3689_; uint8_t v_isSharedCheck_3693_; 
lean_dec(v_fst_3670_);
lean_dec(v_i_3652_);
lean_dec_ref(v_b_3651_);
v_a_3686_ = lean_ctor_get(v___x_3685_, 0);
v_isSharedCheck_3693_ = !lean_is_exclusive(v___x_3685_);
if (v_isSharedCheck_3693_ == 0)
{
v___x_3688_ = v___x_3685_;
v_isShared_3689_ = v_isSharedCheck_3693_;
goto v_resetjp_3687_;
}
else
{
lean_inc(v_a_3686_);
lean_dec(v___x_3685_);
v___x_3688_ = lean_box(0);
v_isShared_3689_ = v_isSharedCheck_3693_;
goto v_resetjp_3687_;
}
v_resetjp_3687_:
{
lean_object* v___x_3691_; 
if (v_isShared_3689_ == 0)
{
v___x_3691_ = v___x_3688_;
goto v_reusejp_3690_;
}
else
{
lean_object* v_reuseFailAlloc_3692_; 
v_reuseFailAlloc_3692_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3692_, 0, v_a_3686_);
v___x_3691_ = v_reuseFailAlloc_3692_;
goto v_reusejp_3690_;
}
v_reusejp_3690_:
{
return v___x_3691_;
}
}
}
else
{
lean_object* v_a_3694_; lean_object* v_fst_3695_; lean_object* v_snd_3696_; lean_object* v___x_3697_; 
v_a_3694_ = lean_ctor_get(v___x_3685_, 0);
lean_inc(v_a_3694_);
lean_dec_ref_known(v___x_3685_, 1);
v_fst_3695_ = lean_ctor_get(v_a_3694_, 0);
lean_inc(v_fst_3695_);
v_snd_3696_ = lean_ctor_get(v_a_3694_, 1);
lean_inc(v_snd_3696_);
lean_dec(v_a_3694_);
v___x_3697_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(v___x_3659_, v_snd_3696_);
if (lean_obj_tag(v___x_3697_) == 0)
{
lean_object* v_a_3698_; lean_object* v___x_3700_; uint8_t v_isShared_3701_; uint8_t v_isSharedCheck_3705_; 
lean_dec(v_fst_3695_);
lean_dec(v_fst_3670_);
lean_dec(v_i_3652_);
lean_dec_ref(v_b_3651_);
v_a_3698_ = lean_ctor_get(v___x_3697_, 0);
v_isSharedCheck_3705_ = !lean_is_exclusive(v___x_3697_);
if (v_isSharedCheck_3705_ == 0)
{
v___x_3700_ = v___x_3697_;
v_isShared_3701_ = v_isSharedCheck_3705_;
goto v_resetjp_3699_;
}
else
{
lean_inc(v_a_3698_);
lean_dec(v___x_3697_);
v___x_3700_ = lean_box(0);
v_isShared_3701_ = v_isSharedCheck_3705_;
goto v_resetjp_3699_;
}
v_resetjp_3699_:
{
lean_object* v___x_3703_; 
if (v_isShared_3701_ == 0)
{
v___x_3703_ = v___x_3700_;
goto v_reusejp_3702_;
}
else
{
lean_object* v_reuseFailAlloc_3704_; 
v_reuseFailAlloc_3704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3704_, 0, v_a_3698_);
v___x_3703_ = v_reuseFailAlloc_3704_;
goto v_reusejp_3702_;
}
v_reusejp_3702_:
{
return v___x_3703_;
}
}
}
else
{
lean_object* v_a_3706_; lean_object* v_fst_3707_; lean_object* v_snd_3708_; uint32_t v___x_3709_; lean_object* v___x_3710_; 
v_a_3706_ = lean_ctor_get(v___x_3697_, 0);
lean_inc(v_a_3706_);
lean_dec_ref_known(v___x_3697_, 1);
v_fst_3707_ = lean_ctor_get(v_a_3706_, 0);
lean_inc(v_fst_3707_);
v_snd_3708_ = lean_ctor_get(v_a_3706_, 1);
lean_inc(v_snd_3708_);
lean_dec(v_a_3706_);
v___x_3709_ = lean_unbox_uint32(v_fst_3707_);
lean_dec(v_fst_3707_);
v___x_3710_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___lam__0(v_fst_3649_, v___x_3709_, v___x_3659_, v_snd_3708_);
if (lean_obj_tag(v___x_3710_) == 0)
{
lean_object* v_a_3711_; lean_object* v___x_3713_; uint8_t v_isShared_3714_; uint8_t v_isSharedCheck_3718_; 
lean_dec(v_fst_3695_);
lean_dec(v_fst_3670_);
lean_dec(v_i_3652_);
lean_dec_ref(v_b_3651_);
v_a_3711_ = lean_ctor_get(v___x_3710_, 0);
v_isSharedCheck_3718_ = !lean_is_exclusive(v___x_3710_);
if (v_isSharedCheck_3718_ == 0)
{
v___x_3713_ = v___x_3710_;
v_isShared_3714_ = v_isSharedCheck_3718_;
goto v_resetjp_3712_;
}
else
{
lean_inc(v_a_3711_);
lean_dec(v___x_3710_);
v___x_3713_ = lean_box(0);
v_isShared_3714_ = v_isSharedCheck_3718_;
goto v_resetjp_3712_;
}
v_resetjp_3712_:
{
lean_object* v___x_3716_; 
if (v_isShared_3714_ == 0)
{
v___x_3716_ = v___x_3713_;
goto v_reusejp_3715_;
}
else
{
lean_object* v_reuseFailAlloc_3717_; 
v_reuseFailAlloc_3717_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3717_, 0, v_a_3711_);
v___x_3716_ = v_reuseFailAlloc_3717_;
goto v_reusejp_3715_;
}
v_reusejp_3715_:
{
return v___x_3716_;
}
}
}
else
{
lean_object* v_a_3719_; lean_object* v___x_3721_; uint8_t v_isShared_3722_; uint8_t v_isSharedCheck_3756_; 
v_a_3719_ = lean_ctor_get(v___x_3710_, 0);
v_isSharedCheck_3756_ = !lean_is_exclusive(v___x_3710_);
if (v_isSharedCheck_3756_ == 0)
{
v___x_3721_ = v___x_3710_;
v_isShared_3722_ = v_isSharedCheck_3756_;
goto v_resetjp_3720_;
}
else
{
lean_inc(v_a_3719_);
lean_dec(v___x_3710_);
v___x_3721_ = lean_box(0);
v_isShared_3722_ = v_isSharedCheck_3756_;
goto v_resetjp_3720_;
}
v_resetjp_3720_:
{
lean_object* v_fst_3723_; lean_object* v_snd_3724_; lean_object* v___x_3726_; uint8_t v_isShared_3727_; uint8_t v_isSharedCheck_3755_; 
v_fst_3723_ = lean_ctor_get(v_a_3719_, 0);
v_snd_3724_ = lean_ctor_get(v_a_3719_, 1);
v_isSharedCheck_3755_ = !lean_is_exclusive(v_a_3719_);
if (v_isSharedCheck_3755_ == 0)
{
v___x_3726_ = v_a_3719_;
v_isShared_3727_ = v_isSharedCheck_3755_;
goto v_resetjp_3725_;
}
else
{
lean_inc(v_snd_3724_);
lean_inc(v_fst_3723_);
lean_dec(v_a_3719_);
v___x_3726_ = lean_box(0);
v_isShared_3727_ = v_isSharedCheck_3755_;
goto v_resetjp_3725_;
}
v_resetjp_3725_:
{
lean_object* v_a_3729_; uint32_t v___x_3732_; uint32_t v___x_3733_; uint8_t v___x_3734_; 
v___x_3732_ = 0;
v___x_3733_ = lean_unbox_uint32(v_fst_3670_);
v___x_3734_ = lean_uint32_dec_eq(v___x_3733_, v___x_3732_);
if (v___x_3734_ == 0)
{
uint32_t v___x_3735_; uint32_t v___x_3736_; uint8_t v___x_3737_; 
v___x_3735_ = 1;
v___x_3736_ = lean_unbox_uint32(v_fst_3670_);
v___x_3737_ = lean_uint32_dec_eq(v___x_3736_, v___x_3735_);
if (v___x_3737_ == 0)
{
lean_object* v___x_3738_; uint32_t v___x_3739_; lean_object* v___x_3740_; lean_object* v___x_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; lean_object* v___x_3745_; 
lean_del_object(v___x_3726_);
lean_dec(v_snd_3724_);
lean_dec(v_fst_3723_);
lean_dec(v_fst_3695_);
lean_dec(v_i_3652_);
lean_dec_ref(v_b_3651_);
v___x_3738_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__1));
v___x_3739_ = lean_unbox_uint32(v_fst_3670_);
lean_dec(v_fst_3670_);
v___x_3740_ = lean_uint32_to_nat(v___x_3739_);
v___x_3741_ = l_Nat_reprFast(v___x_3740_);
v___x_3742_ = lean_string_append(v___x_3738_, v___x_3741_);
lean_dec_ref(v___x_3741_);
v___x_3743_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3743_, 0, v___x_3742_);
if (v_isShared_3722_ == 0)
{
lean_ctor_set_tag(v___x_3721_, 0);
lean_ctor_set(v___x_3721_, 0, v___x_3743_);
v___x_3745_ = v___x_3721_;
goto v_reusejp_3744_;
}
else
{
lean_object* v_reuseFailAlloc_3746_; 
v_reuseFailAlloc_3746_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3746_, 0, v___x_3743_);
v___x_3745_ = v_reuseFailAlloc_3746_;
goto v_reusejp_3744_;
}
v_reusejp_3744_:
{
return v___x_3745_;
}
}
else
{
lean_object* v___x_3748_; 
lean_del_object(v___x_3721_);
lean_dec(v_fst_3670_);
if (v_isShared_3727_ == 0)
{
lean_ctor_set_tag(v___x_3726_, 1);
lean_ctor_set(v___x_3726_, 1, v_fst_3723_);
lean_ctor_set(v___x_3726_, 0, v_fst_3695_);
v___x_3748_ = v___x_3726_;
goto v_reusejp_3747_;
}
else
{
lean_object* v_reuseFailAlloc_3750_; 
v_reuseFailAlloc_3750_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3750_, 0, v_fst_3695_);
lean_ctor_set(v_reuseFailAlloc_3750_, 1, v_fst_3723_);
v___x_3748_ = v_reuseFailAlloc_3750_;
goto v_reusejp_3747_;
}
v_reusejp_3747_:
{
lean_object* v___x_3749_; 
v___x_3749_ = lean_array_push(v_b_3651_, v___x_3748_);
v_a_3729_ = v___x_3749_;
goto v___jp_3728_;
}
}
}
else
{
lean_object* v___x_3752_; 
lean_del_object(v___x_3721_);
lean_dec(v_fst_3670_);
if (v_isShared_3727_ == 0)
{
lean_ctor_set(v___x_3726_, 1, v_fst_3723_);
lean_ctor_set(v___x_3726_, 0, v_fst_3695_);
v___x_3752_ = v___x_3726_;
goto v_reusejp_3751_;
}
else
{
lean_object* v_reuseFailAlloc_3754_; 
v_reuseFailAlloc_3754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3754_, 0, v_fst_3695_);
lean_ctor_set(v_reuseFailAlloc_3754_, 1, v_fst_3723_);
v___x_3752_ = v_reuseFailAlloc_3754_;
goto v_reusejp_3751_;
}
v_reusejp_3751_:
{
lean_object* v___x_3753_; 
v___x_3753_ = lean_array_push(v_b_3651_, v___x_3752_);
v_a_3729_ = v___x_3753_;
goto v___jp_3728_;
}
}
v___jp_3728_:
{
lean_object* v___x_3730_; 
v___x_3730_ = lean_nat_add(v_i_3652_, v_step_3655_);
lean_dec(v_i_3652_);
v_b_3651_ = v_a_3729_;
v_i_3652_ = v___x_3730_;
v___y_3653_ = v_snd_3724_;
goto _start;
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___boxed(lean_object* v_fst_3757_, lean_object* v_range_3758_, lean_object* v_b_3759_, lean_object* v_i_3760_, lean_object* v___y_3761_){
_start:
{
lean_object* v_res_3762_; 
v_res_3762_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg(v_fst_3757_, v_range_3758_, v_b_3759_, v_i_3760_, v___y_3761_);
lean_dec_ref(v_range_3758_);
lean_dec_ref(v_fst_3757_);
return v_res_3762_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5_spec__7___redArg(lean_object* v_fst_3765_, lean_object* v_range_3766_, lean_object* v_b_3767_, lean_object* v_i_3768_, lean_object* v___y_3769_){
_start:
{
lean_object* v_stop_3770_; lean_object* v_step_3771_; uint8_t v___x_3772_; 
v_stop_3770_ = lean_ctor_get(v_range_3766_, 1);
v_step_3771_ = lean_ctor_get(v_range_3766_, 2);
v___x_3772_ = lean_nat_dec_lt(v_i_3768_, v_stop_3770_);
if (v___x_3772_ == 0)
{
lean_object* v___x_3773_; lean_object* v___x_3774_; 
lean_dec(v_i_3768_);
v___x_3773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3773_, 0, v_b_3767_);
lean_ctor_set(v___x_3773_, 1, v___y_3769_);
v___x_3774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3774_, 0, v___x_3773_);
return v___x_3774_;
}
else
{
lean_object* v___x_3775_; lean_object* v___x_3776_; 
v___x_3775_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5_spec__7___redArg___closed__0));
v___x_3776_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(v___x_3775_, v___y_3769_);
if (lean_obj_tag(v___x_3776_) == 0)
{
lean_object* v_a_3777_; lean_object* v___x_3779_; uint8_t v_isShared_3780_; uint8_t v_isSharedCheck_3784_; 
lean_dec(v_i_3768_);
lean_dec(v_b_3767_);
v_a_3777_ = lean_ctor_get(v___x_3776_, 0);
v_isSharedCheck_3784_ = !lean_is_exclusive(v___x_3776_);
if (v_isSharedCheck_3784_ == 0)
{
v___x_3779_ = v___x_3776_;
v_isShared_3780_ = v_isSharedCheck_3784_;
goto v_resetjp_3778_;
}
else
{
lean_inc(v_a_3777_);
lean_dec(v___x_3776_);
v___x_3779_ = lean_box(0);
v_isShared_3780_ = v_isSharedCheck_3784_;
goto v_resetjp_3778_;
}
v_resetjp_3778_:
{
lean_object* v___x_3782_; 
if (v_isShared_3780_ == 0)
{
v___x_3782_ = v___x_3779_;
goto v_reusejp_3781_;
}
else
{
lean_object* v_reuseFailAlloc_3783_; 
v_reuseFailAlloc_3783_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3783_, 0, v_a_3777_);
v___x_3782_ = v_reuseFailAlloc_3783_;
goto v_reusejp_3781_;
}
v_reusejp_3781_:
{
return v___x_3782_;
}
}
}
else
{
lean_object* v_a_3785_; lean_object* v___x_3787_; uint8_t v_isShared_3788_; uint8_t v_isSharedCheck_3843_; 
v_a_3785_ = lean_ctor_get(v___x_3776_, 0);
v_isSharedCheck_3843_ = !lean_is_exclusive(v___x_3776_);
if (v_isSharedCheck_3843_ == 0)
{
v___x_3787_ = v___x_3776_;
v_isShared_3788_ = v_isSharedCheck_3843_;
goto v_resetjp_3786_;
}
else
{
lean_inc(v_a_3785_);
lean_dec(v___x_3776_);
v___x_3787_ = lean_box(0);
v_isShared_3788_ = v_isSharedCheck_3843_;
goto v_resetjp_3786_;
}
v_resetjp_3786_:
{
lean_object* v_fst_3789_; lean_object* v_snd_3790_; uint32_t v___x_3791_; lean_object* v___x_3792_; lean_object* v___x_3793_; uint8_t v___x_3794_; 
v_fst_3789_ = lean_ctor_get(v_a_3785_, 0);
lean_inc(v_fst_3789_);
v_snd_3790_ = lean_ctor_get(v_a_3785_, 1);
lean_inc(v_snd_3790_);
lean_dec(v_a_3785_);
v___x_3791_ = lean_unbox_uint32(v_fst_3789_);
lean_dec(v_fst_3789_);
v___x_3792_ = lean_uint32_to_nat(v___x_3791_);
v___x_3793_ = lean_array_get_size(v_fst_3765_);
v___x_3794_ = lean_nat_dec_lt(v___x_3792_, v___x_3793_);
if (v___x_3794_ == 0)
{
lean_object* v___x_3795_; lean_object* v___x_3796_; lean_object* v___x_3797_; lean_object* v___x_3798_; lean_object* v___x_3800_; 
lean_dec(v_snd_3790_);
lean_dec(v_i_3768_);
lean_dec(v_b_3767_);
v___x_3795_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5_spec__7___redArg___closed__1));
v___x_3796_ = l_Nat_reprFast(v___x_3792_);
v___x_3797_ = lean_string_append(v___x_3795_, v___x_3796_);
lean_dec_ref(v___x_3796_);
v___x_3798_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3798_, 0, v___x_3797_);
if (v_isShared_3788_ == 0)
{
lean_ctor_set_tag(v___x_3787_, 0);
lean_ctor_set(v___x_3787_, 0, v___x_3798_);
v___x_3800_ = v___x_3787_;
goto v_reusejp_3799_;
}
else
{
lean_object* v_reuseFailAlloc_3801_; 
v_reuseFailAlloc_3801_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3801_, 0, v___x_3798_);
v___x_3800_ = v_reuseFailAlloc_3801_;
goto v_reusejp_3799_;
}
v_reusejp_3799_:
{
return v___x_3800_;
}
}
else
{
lean_object* v___x_3802_; 
lean_del_object(v___x_3787_);
v___x_3802_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange(v_snd_3790_);
if (lean_obj_tag(v___x_3802_) == 0)
{
lean_object* v_a_3803_; lean_object* v___x_3805_; uint8_t v_isShared_3806_; uint8_t v_isSharedCheck_3810_; 
lean_dec(v___x_3792_);
lean_dec(v_i_3768_);
lean_dec(v_b_3767_);
v_a_3803_ = lean_ctor_get(v___x_3802_, 0);
v_isSharedCheck_3810_ = !lean_is_exclusive(v___x_3802_);
if (v_isSharedCheck_3810_ == 0)
{
v___x_3805_ = v___x_3802_;
v_isShared_3806_ = v_isSharedCheck_3810_;
goto v_resetjp_3804_;
}
else
{
lean_inc(v_a_3803_);
lean_dec(v___x_3802_);
v___x_3805_ = lean_box(0);
v_isShared_3806_ = v_isSharedCheck_3810_;
goto v_resetjp_3804_;
}
v_resetjp_3804_:
{
lean_object* v___x_3808_; 
if (v_isShared_3806_ == 0)
{
v___x_3808_ = v___x_3805_;
goto v_reusejp_3807_;
}
else
{
lean_object* v_reuseFailAlloc_3809_; 
v_reuseFailAlloc_3809_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3809_, 0, v_a_3803_);
v___x_3808_ = v_reuseFailAlloc_3809_;
goto v_reusejp_3807_;
}
v_reusejp_3807_:
{
return v___x_3808_;
}
}
}
else
{
lean_object* v_a_3811_; lean_object* v_fst_3812_; lean_object* v_snd_3813_; lean_object* v___x_3814_; 
v_a_3811_ = lean_ctor_get(v___x_3802_, 0);
lean_inc(v_a_3811_);
lean_dec_ref_known(v___x_3802_, 1);
v_fst_3812_ = lean_ctor_get(v_a_3811_, 0);
lean_inc(v_fst_3812_);
v_snd_3813_ = lean_ctor_get(v_a_3811_, 1);
lean_inc(v_snd_3813_);
lean_dec(v_a_3811_);
v___x_3814_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange(v_snd_3813_);
if (lean_obj_tag(v___x_3814_) == 0)
{
lean_object* v_a_3815_; lean_object* v___x_3817_; uint8_t v_isShared_3818_; uint8_t v_isSharedCheck_3822_; 
lean_dec(v_fst_3812_);
lean_dec(v___x_3792_);
lean_dec(v_i_3768_);
lean_dec(v_b_3767_);
v_a_3815_ = lean_ctor_get(v___x_3814_, 0);
v_isSharedCheck_3822_ = !lean_is_exclusive(v___x_3814_);
if (v_isSharedCheck_3822_ == 0)
{
v___x_3817_ = v___x_3814_;
v_isShared_3818_ = v_isSharedCheck_3822_;
goto v_resetjp_3816_;
}
else
{
lean_inc(v_a_3815_);
lean_dec(v___x_3814_);
v___x_3817_ = lean_box(0);
v_isShared_3818_ = v_isSharedCheck_3822_;
goto v_resetjp_3816_;
}
v_resetjp_3816_:
{
lean_object* v___x_3820_; 
if (v_isShared_3818_ == 0)
{
v___x_3820_ = v___x_3817_;
goto v_reusejp_3819_;
}
else
{
lean_object* v_reuseFailAlloc_3821_; 
v_reuseFailAlloc_3821_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3821_, 0, v_a_3815_);
v___x_3820_ = v_reuseFailAlloc_3821_;
goto v_reusejp_3819_;
}
v_reusejp_3819_:
{
return v___x_3820_;
}
}
}
else
{
lean_object* v_a_3823_; lean_object* v_start_3824_; lean_object* v_end_3825_; lean_object* v_fst_3826_; lean_object* v_start_3827_; lean_object* v_end_3828_; lean_object* v_snd_3829_; lean_object* v_line_3830_; lean_object* v_character_3831_; lean_object* v_line_3832_; lean_object* v_character_3833_; lean_object* v_line_3834_; lean_object* v_character_3835_; lean_object* v_line_3836_; lean_object* v_character_3837_; lean_object* v___x_3838_; lean_object* v___x_3839_; lean_object* v___x_3840_; lean_object* v___x_3841_; 
v_a_3823_ = lean_ctor_get(v___x_3814_, 0);
lean_inc(v_a_3823_);
lean_dec_ref_known(v___x_3814_, 1);
v_start_3824_ = lean_ctor_get(v_fst_3812_, 0);
lean_inc_ref(v_start_3824_);
v_end_3825_ = lean_ctor_get(v_fst_3812_, 1);
lean_inc_ref(v_end_3825_);
lean_dec(v_fst_3812_);
v_fst_3826_ = lean_ctor_get(v_a_3823_, 0);
v_start_3827_ = lean_ctor_get(v_fst_3826_, 0);
lean_inc_ref(v_start_3827_);
v_end_3828_ = lean_ctor_get(v_fst_3826_, 1);
lean_inc_ref(v_end_3828_);
v_snd_3829_ = lean_ctor_get(v_a_3823_, 1);
lean_inc(v_snd_3829_);
lean_dec(v_a_3823_);
v_line_3830_ = lean_ctor_get(v_start_3824_, 0);
lean_inc(v_line_3830_);
v_character_3831_ = lean_ctor_get(v_start_3824_, 1);
lean_inc(v_character_3831_);
lean_dec_ref(v_start_3824_);
v_line_3832_ = lean_ctor_get(v_end_3825_, 0);
lean_inc(v_line_3832_);
v_character_3833_ = lean_ctor_get(v_end_3825_, 1);
lean_inc(v_character_3833_);
lean_dec_ref(v_end_3825_);
v_line_3834_ = lean_ctor_get(v_start_3827_, 0);
lean_inc(v_line_3834_);
v_character_3835_ = lean_ctor_get(v_start_3827_, 1);
lean_inc(v_character_3835_);
lean_dec_ref(v_start_3827_);
v_line_3836_ = lean_ctor_get(v_end_3828_, 0);
lean_inc(v_line_3836_);
v_character_3837_ = lean_ctor_get(v_end_3828_, 1);
lean_inc(v_character_3837_);
lean_dec_ref(v_end_3828_);
v___x_3838_ = lean_array_fget_borrowed(v_fst_3765_, v___x_3792_);
lean_dec(v___x_3792_);
v___x_3839_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_3839_, 0, v_line_3830_);
lean_ctor_set(v___x_3839_, 1, v_character_3831_);
lean_ctor_set(v___x_3839_, 2, v_line_3832_);
lean_ctor_set(v___x_3839_, 3, v_character_3833_);
lean_ctor_set(v___x_3839_, 4, v_line_3834_);
lean_ctor_set(v___x_3839_, 5, v_character_3835_);
lean_ctor_set(v___x_3839_, 6, v_line_3836_);
lean_ctor_set(v___x_3839_, 7, v_character_3837_);
lean_inc(v___x_3838_);
v___x_3840_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__9___redArg(v___x_3838_, v___x_3839_, v_b_3767_);
v___x_3841_ = lean_nat_add(v_i_3768_, v_step_3771_);
lean_dec(v_i_3768_);
v_b_3767_ = v___x_3840_;
v_i_3768_ = v___x_3841_;
v___y_3769_ = v_snd_3829_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5_spec__7___redArg___boxed(lean_object* v_fst_3844_, lean_object* v_range_3845_, lean_object* v_b_3846_, lean_object* v_i_3847_, lean_object* v___y_3848_){
_start:
{
lean_object* v_res_3849_; 
v_res_3849_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5_spec__7___redArg(v_fst_3844_, v_range_3845_, v_b_3846_, v_i_3847_, v___y_3848_);
lean_dec_ref(v_range_3845_);
lean_dec_ref(v_fst_3844_);
return v_res_3849_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg(lean_object* v_fst_3850_, lean_object* v_range_3851_, lean_object* v_b_3852_, lean_object* v_i_3853_, lean_object* v___y_3854_){
_start:
{
lean_object* v_stop_3855_; lean_object* v_step_3856_; uint8_t v___x_3857_; 
v_stop_3855_ = lean_ctor_get(v_range_3851_, 1);
v_step_3856_ = lean_ctor_get(v_range_3851_, 2);
v___x_3857_ = lean_nat_dec_lt(v_i_3853_, v_stop_3855_);
if (v___x_3857_ == 0)
{
lean_object* v___x_3858_; lean_object* v___x_3859_; 
v___x_3858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3858_, 0, v_b_3852_);
lean_ctor_set(v___x_3858_, 1, v___y_3854_);
v___x_3859_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3859_, 0, v___x_3858_);
return v___x_3859_;
}
else
{
lean_object* v___x_3860_; lean_object* v___x_3861_; 
v___x_3860_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5_spec__7___redArg___closed__0));
v___x_3861_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(v___x_3860_, v___y_3854_);
if (lean_obj_tag(v___x_3861_) == 0)
{
lean_object* v_a_3862_; lean_object* v___x_3864_; uint8_t v_isShared_3865_; uint8_t v_isSharedCheck_3869_; 
lean_dec(v_b_3852_);
v_a_3862_ = lean_ctor_get(v___x_3861_, 0);
v_isSharedCheck_3869_ = !lean_is_exclusive(v___x_3861_);
if (v_isSharedCheck_3869_ == 0)
{
v___x_3864_ = v___x_3861_;
v_isShared_3865_ = v_isSharedCheck_3869_;
goto v_resetjp_3863_;
}
else
{
lean_inc(v_a_3862_);
lean_dec(v___x_3861_);
v___x_3864_ = lean_box(0);
v_isShared_3865_ = v_isSharedCheck_3869_;
goto v_resetjp_3863_;
}
v_resetjp_3863_:
{
lean_object* v___x_3867_; 
if (v_isShared_3865_ == 0)
{
v___x_3867_ = v___x_3864_;
goto v_reusejp_3866_;
}
else
{
lean_object* v_reuseFailAlloc_3868_; 
v_reuseFailAlloc_3868_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3868_, 0, v_a_3862_);
v___x_3867_ = v_reuseFailAlloc_3868_;
goto v_reusejp_3866_;
}
v_reusejp_3866_:
{
return v___x_3867_;
}
}
}
else
{
lean_object* v_a_3870_; lean_object* v___x_3872_; uint8_t v_isShared_3873_; uint8_t v_isSharedCheck_3928_; 
v_a_3870_ = lean_ctor_get(v___x_3861_, 0);
v_isSharedCheck_3928_ = !lean_is_exclusive(v___x_3861_);
if (v_isSharedCheck_3928_ == 0)
{
v___x_3872_ = v___x_3861_;
v_isShared_3873_ = v_isSharedCheck_3928_;
goto v_resetjp_3871_;
}
else
{
lean_inc(v_a_3870_);
lean_dec(v___x_3861_);
v___x_3872_ = lean_box(0);
v_isShared_3873_ = v_isSharedCheck_3928_;
goto v_resetjp_3871_;
}
v_resetjp_3871_:
{
lean_object* v_fst_3874_; lean_object* v_snd_3875_; uint32_t v___x_3876_; lean_object* v___x_3877_; lean_object* v___x_3878_; uint8_t v___x_3879_; 
v_fst_3874_ = lean_ctor_get(v_a_3870_, 0);
lean_inc(v_fst_3874_);
v_snd_3875_ = lean_ctor_get(v_a_3870_, 1);
lean_inc(v_snd_3875_);
lean_dec(v_a_3870_);
v___x_3876_ = lean_unbox_uint32(v_fst_3874_);
lean_dec(v_fst_3874_);
v___x_3877_ = lean_uint32_to_nat(v___x_3876_);
v___x_3878_ = lean_array_get_size(v_fst_3850_);
v___x_3879_ = lean_nat_dec_lt(v___x_3877_, v___x_3878_);
if (v___x_3879_ == 0)
{
lean_object* v___x_3880_; lean_object* v___x_3881_; lean_object* v___x_3882_; lean_object* v___x_3883_; lean_object* v___x_3885_; 
lean_dec(v_snd_3875_);
lean_dec(v_b_3852_);
v___x_3880_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5_spec__7___redArg___closed__1));
v___x_3881_ = l_Nat_reprFast(v___x_3877_);
v___x_3882_ = lean_string_append(v___x_3880_, v___x_3881_);
lean_dec_ref(v___x_3881_);
v___x_3883_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3883_, 0, v___x_3882_);
if (v_isShared_3873_ == 0)
{
lean_ctor_set_tag(v___x_3872_, 0);
lean_ctor_set(v___x_3872_, 0, v___x_3883_);
v___x_3885_ = v___x_3872_;
goto v_reusejp_3884_;
}
else
{
lean_object* v_reuseFailAlloc_3886_; 
v_reuseFailAlloc_3886_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3886_, 0, v___x_3883_);
v___x_3885_ = v_reuseFailAlloc_3886_;
goto v_reusejp_3884_;
}
v_reusejp_3884_:
{
return v___x_3885_;
}
}
else
{
lean_object* v___x_3887_; 
lean_del_object(v___x_3872_);
v___x_3887_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange(v_snd_3875_);
if (lean_obj_tag(v___x_3887_) == 0)
{
lean_object* v_a_3888_; lean_object* v___x_3890_; uint8_t v_isShared_3891_; uint8_t v_isSharedCheck_3895_; 
lean_dec(v___x_3877_);
lean_dec(v_b_3852_);
v_a_3888_ = lean_ctor_get(v___x_3887_, 0);
v_isSharedCheck_3895_ = !lean_is_exclusive(v___x_3887_);
if (v_isSharedCheck_3895_ == 0)
{
v___x_3890_ = v___x_3887_;
v_isShared_3891_ = v_isSharedCheck_3895_;
goto v_resetjp_3889_;
}
else
{
lean_inc(v_a_3888_);
lean_dec(v___x_3887_);
v___x_3890_ = lean_box(0);
v_isShared_3891_ = v_isSharedCheck_3895_;
goto v_resetjp_3889_;
}
v_resetjp_3889_:
{
lean_object* v___x_3893_; 
if (v_isShared_3891_ == 0)
{
v___x_3893_ = v___x_3890_;
goto v_reusejp_3892_;
}
else
{
lean_object* v_reuseFailAlloc_3894_; 
v_reuseFailAlloc_3894_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3894_, 0, v_a_3888_);
v___x_3893_ = v_reuseFailAlloc_3894_;
goto v_reusejp_3892_;
}
v_reusejp_3892_:
{
return v___x_3893_;
}
}
}
else
{
lean_object* v_a_3896_; lean_object* v_fst_3897_; lean_object* v_snd_3898_; lean_object* v___x_3899_; 
v_a_3896_ = lean_ctor_get(v___x_3887_, 0);
lean_inc(v_a_3896_);
lean_dec_ref_known(v___x_3887_, 1);
v_fst_3897_ = lean_ctor_get(v_a_3896_, 0);
lean_inc(v_fst_3897_);
v_snd_3898_ = lean_ctor_get(v_a_3896_, 1);
lean_inc(v_snd_3898_);
lean_dec(v_a_3896_);
v___x_3899_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange(v_snd_3898_);
if (lean_obj_tag(v___x_3899_) == 0)
{
lean_object* v_a_3900_; lean_object* v___x_3902_; uint8_t v_isShared_3903_; uint8_t v_isSharedCheck_3907_; 
lean_dec(v_fst_3897_);
lean_dec(v___x_3877_);
lean_dec(v_b_3852_);
v_a_3900_ = lean_ctor_get(v___x_3899_, 0);
v_isSharedCheck_3907_ = !lean_is_exclusive(v___x_3899_);
if (v_isSharedCheck_3907_ == 0)
{
v___x_3902_ = v___x_3899_;
v_isShared_3903_ = v_isSharedCheck_3907_;
goto v_resetjp_3901_;
}
else
{
lean_inc(v_a_3900_);
lean_dec(v___x_3899_);
v___x_3902_ = lean_box(0);
v_isShared_3903_ = v_isSharedCheck_3907_;
goto v_resetjp_3901_;
}
v_resetjp_3901_:
{
lean_object* v___x_3905_; 
if (v_isShared_3903_ == 0)
{
v___x_3905_ = v___x_3902_;
goto v_reusejp_3904_;
}
else
{
lean_object* v_reuseFailAlloc_3906_; 
v_reuseFailAlloc_3906_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3906_, 0, v_a_3900_);
v___x_3905_ = v_reuseFailAlloc_3906_;
goto v_reusejp_3904_;
}
v_reusejp_3904_:
{
return v___x_3905_;
}
}
}
else
{
lean_object* v_a_3908_; lean_object* v_start_3909_; lean_object* v_end_3910_; lean_object* v_fst_3911_; lean_object* v_start_3912_; lean_object* v_end_3913_; lean_object* v_snd_3914_; lean_object* v_line_3915_; lean_object* v_character_3916_; lean_object* v_line_3917_; lean_object* v_character_3918_; lean_object* v_line_3919_; lean_object* v_character_3920_; lean_object* v_line_3921_; lean_object* v_character_3922_; lean_object* v___x_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; lean_object* v___x_3926_; lean_object* v___x_3927_; 
v_a_3908_ = lean_ctor_get(v___x_3899_, 0);
lean_inc(v_a_3908_);
lean_dec_ref_known(v___x_3899_, 1);
v_start_3909_ = lean_ctor_get(v_fst_3897_, 0);
lean_inc_ref(v_start_3909_);
v_end_3910_ = lean_ctor_get(v_fst_3897_, 1);
lean_inc_ref(v_end_3910_);
lean_dec(v_fst_3897_);
v_fst_3911_ = lean_ctor_get(v_a_3908_, 0);
v_start_3912_ = lean_ctor_get(v_fst_3911_, 0);
lean_inc_ref(v_start_3912_);
v_end_3913_ = lean_ctor_get(v_fst_3911_, 1);
lean_inc_ref(v_end_3913_);
v_snd_3914_ = lean_ctor_get(v_a_3908_, 1);
lean_inc(v_snd_3914_);
lean_dec(v_a_3908_);
v_line_3915_ = lean_ctor_get(v_start_3909_, 0);
lean_inc(v_line_3915_);
v_character_3916_ = lean_ctor_get(v_start_3909_, 1);
lean_inc(v_character_3916_);
lean_dec_ref(v_start_3909_);
v_line_3917_ = lean_ctor_get(v_end_3910_, 0);
lean_inc(v_line_3917_);
v_character_3918_ = lean_ctor_get(v_end_3910_, 1);
lean_inc(v_character_3918_);
lean_dec_ref(v_end_3910_);
v_line_3919_ = lean_ctor_get(v_start_3912_, 0);
lean_inc(v_line_3919_);
v_character_3920_ = lean_ctor_get(v_start_3912_, 1);
lean_inc(v_character_3920_);
lean_dec_ref(v_start_3912_);
v_line_3921_ = lean_ctor_get(v_end_3913_, 0);
lean_inc(v_line_3921_);
v_character_3922_ = lean_ctor_get(v_end_3913_, 1);
lean_inc(v_character_3922_);
lean_dec_ref(v_end_3913_);
v___x_3923_ = lean_array_fget_borrowed(v_fst_3850_, v___x_3877_);
lean_dec(v___x_3877_);
v___x_3924_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_3924_, 0, v_line_3915_);
lean_ctor_set(v___x_3924_, 1, v_character_3916_);
lean_ctor_set(v___x_3924_, 2, v_line_3917_);
lean_ctor_set(v___x_3924_, 3, v_character_3918_);
lean_ctor_set(v___x_3924_, 4, v_line_3919_);
lean_ctor_set(v___x_3924_, 5, v_character_3920_);
lean_ctor_set(v___x_3924_, 6, v_line_3921_);
lean_ctor_set(v___x_3924_, 7, v_character_3922_);
lean_inc(v___x_3923_);
v___x_3925_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__9___redArg(v___x_3923_, v___x_3924_, v_b_3852_);
v___x_3926_ = lean_nat_add(v_i_3853_, v_step_3856_);
v___x_3927_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5_spec__7___redArg(v_fst_3850_, v_range_3851_, v___x_3925_, v___x_3926_, v_snd_3914_);
return v___x_3927_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___boxed(lean_object* v_fst_3929_, lean_object* v_range_3930_, lean_object* v_b_3931_, lean_object* v_i_3932_, lean_object* v___y_3933_){
_start:
{
lean_object* v_res_3934_; 
v_res_3934_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg(v_fst_3929_, v_range_3930_, v_b_3931_, v_i_3932_, v___y_3933_);
lean_dec(v_i_3932_);
lean_dec_ref(v_range_3930_);
lean_dec_ref(v_fst_3929_);
return v_res_3934_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___redArg(lean_object* v_fst_3938_, lean_object* v_fst_3939_, lean_object* v_range_3940_, lean_object* v_b_3941_, lean_object* v_i_3942_, lean_object* v___y_3943_){
_start:
{
lean_object* v_stop_3944_; lean_object* v_step_3945_; lean_object* v_a_3947_; lean_object* v_snd_3948_; uint8_t v___x_3951_; 
v_stop_3944_ = lean_ctor_get(v_range_3940_, 1);
v_step_3945_ = lean_ctor_get(v_range_3940_, 2);
v___x_3951_ = lean_nat_dec_lt(v_i_3942_, v_stop_3944_);
if (v___x_3951_ == 0)
{
lean_object* v___x_3952_; lean_object* v___x_3953_; 
lean_dec(v_i_3942_);
v___x_3952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3952_, 0, v_b_3941_);
lean_ctor_set(v___x_3952_, 1, v___y_3943_);
v___x_3953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3953_, 0, v___x_3952_);
return v___x_3953_;
}
else
{
lean_object* v___x_3954_; lean_object* v___x_3955_; 
v___x_3954_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___redArg___closed__0));
v___x_3955_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(v___x_3954_, v___y_3943_);
if (lean_obj_tag(v___x_3955_) == 0)
{
lean_object* v_a_3956_; lean_object* v___x_3958_; uint8_t v_isShared_3959_; uint8_t v_isSharedCheck_3963_; 
lean_dec(v_i_3942_);
lean_dec_ref(v_b_3941_);
v_a_3956_ = lean_ctor_get(v___x_3955_, 0);
v_isSharedCheck_3963_ = !lean_is_exclusive(v___x_3955_);
if (v_isSharedCheck_3963_ == 0)
{
v___x_3958_ = v___x_3955_;
v_isShared_3959_ = v_isSharedCheck_3963_;
goto v_resetjp_3957_;
}
else
{
lean_inc(v_a_3956_);
lean_dec(v___x_3955_);
v___x_3958_ = lean_box(0);
v_isShared_3959_ = v_isSharedCheck_3963_;
goto v_resetjp_3957_;
}
v_resetjp_3957_:
{
lean_object* v___x_3961_; 
if (v_isShared_3959_ == 0)
{
v___x_3961_ = v___x_3958_;
goto v_reusejp_3960_;
}
else
{
lean_object* v_reuseFailAlloc_3962_; 
v_reuseFailAlloc_3962_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3962_, 0, v_a_3956_);
v___x_3961_ = v_reuseFailAlloc_3962_;
goto v_reusejp_3960_;
}
v_reusejp_3960_:
{
return v___x_3961_;
}
}
}
else
{
lean_object* v_a_3964_; lean_object* v_fst_3965_; lean_object* v_snd_3966_; lean_object* v___x_3967_; 
v_a_3964_ = lean_ctor_get(v___x_3955_, 0);
lean_inc(v_a_3964_);
lean_dec_ref_known(v___x_3955_, 1);
v_fst_3965_ = lean_ctor_get(v_a_3964_, 0);
lean_inc(v_fst_3965_);
v_snd_3966_ = lean_ctor_get(v_a_3964_, 1);
lean_inc(v_snd_3966_);
lean_dec(v_a_3964_);
v___x_3967_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(v___x_3954_, v_snd_3966_);
if (lean_obj_tag(v___x_3967_) == 0)
{
lean_object* v_a_3968_; lean_object* v___x_3970_; uint8_t v_isShared_3971_; uint8_t v_isSharedCheck_3975_; 
lean_dec(v_fst_3965_);
lean_dec(v_i_3942_);
lean_dec_ref(v_b_3941_);
v_a_3968_ = lean_ctor_get(v___x_3967_, 0);
v_isSharedCheck_3975_ = !lean_is_exclusive(v___x_3967_);
if (v_isSharedCheck_3975_ == 0)
{
v___x_3970_ = v___x_3967_;
v_isShared_3971_ = v_isSharedCheck_3975_;
goto v_resetjp_3969_;
}
else
{
lean_inc(v_a_3968_);
lean_dec(v___x_3967_);
v___x_3970_ = lean_box(0);
v_isShared_3971_ = v_isSharedCheck_3975_;
goto v_resetjp_3969_;
}
v_resetjp_3969_:
{
lean_object* v___x_3973_; 
if (v_isShared_3971_ == 0)
{
v___x_3973_ = v___x_3970_;
goto v_reusejp_3972_;
}
else
{
lean_object* v_reuseFailAlloc_3974_; 
v_reuseFailAlloc_3974_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3974_, 0, v_a_3968_);
v___x_3973_ = v_reuseFailAlloc_3974_;
goto v_reusejp_3972_;
}
v_reusejp_3972_:
{
return v___x_3973_;
}
}
}
else
{
lean_object* v_a_3976_; lean_object* v_fst_3977_; lean_object* v_snd_3978_; lean_object* v___x_3979_; 
v_a_3976_ = lean_ctor_get(v___x_3967_, 0);
lean_inc(v_a_3976_);
lean_dec_ref_known(v___x_3967_, 1);
v_fst_3977_ = lean_ctor_get(v_a_3976_, 0);
lean_inc(v_fst_3977_);
v_snd_3978_ = lean_ctor_get(v_a_3976_, 1);
lean_inc(v_snd_3978_);
lean_dec(v_a_3976_);
v___x_3979_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange(v_snd_3978_);
if (lean_obj_tag(v___x_3979_) == 0)
{
lean_object* v_a_3980_; lean_object* v___x_3982_; uint8_t v_isShared_3983_; uint8_t v_isSharedCheck_3987_; 
lean_dec(v_fst_3977_);
lean_dec(v_fst_3965_);
lean_dec(v_i_3942_);
lean_dec_ref(v_b_3941_);
v_a_3980_ = lean_ctor_get(v___x_3979_, 0);
v_isSharedCheck_3987_ = !lean_is_exclusive(v___x_3979_);
if (v_isSharedCheck_3987_ == 0)
{
v___x_3982_ = v___x_3979_;
v_isShared_3983_ = v_isSharedCheck_3987_;
goto v_resetjp_3981_;
}
else
{
lean_inc(v_a_3980_);
lean_dec(v___x_3979_);
v___x_3982_ = lean_box(0);
v_isShared_3983_ = v_isSharedCheck_3987_;
goto v_resetjp_3981_;
}
v_resetjp_3981_:
{
lean_object* v___x_3985_; 
if (v_isShared_3983_ == 0)
{
v___x_3985_ = v___x_3982_;
goto v_reusejp_3984_;
}
else
{
lean_object* v_reuseFailAlloc_3986_; 
v_reuseFailAlloc_3986_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3986_, 0, v_a_3980_);
v___x_3985_ = v_reuseFailAlloc_3986_;
goto v_reusejp_3984_;
}
v_reusejp_3984_:
{
return v___x_3985_;
}
}
}
else
{
lean_object* v_a_3988_; lean_object* v___x_3990_; uint8_t v_isShared_3991_; uint8_t v_isSharedCheck_4075_; 
v_a_3988_ = lean_ctor_get(v___x_3979_, 0);
v_isSharedCheck_4075_ = !lean_is_exclusive(v___x_3979_);
if (v_isSharedCheck_4075_ == 0)
{
v___x_3990_ = v___x_3979_;
v_isShared_3991_ = v_isSharedCheck_4075_;
goto v_resetjp_3989_;
}
else
{
lean_inc(v_a_3988_);
lean_dec(v___x_3979_);
v___x_3990_ = lean_box(0);
v_isShared_3991_ = v_isSharedCheck_4075_;
goto v_resetjp_3989_;
}
v_resetjp_3989_:
{
lean_object* v_fst_3992_; lean_object* v_snd_3993_; lean_object* v___x_3994_; 
v_fst_3992_ = lean_ctor_get(v_a_3988_, 0);
lean_inc(v_fst_3992_);
v_snd_3993_ = lean_ctor_get(v_a_3988_, 1);
lean_inc(v_snd_3993_);
lean_dec(v_a_3988_);
v___x_3994_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(v___x_3954_, v_snd_3993_);
if (lean_obj_tag(v___x_3994_) == 0)
{
lean_object* v_a_3995_; lean_object* v___x_3997_; uint8_t v_isShared_3998_; uint8_t v_isSharedCheck_4002_; 
lean_dec(v_fst_3992_);
lean_del_object(v___x_3990_);
lean_dec(v_fst_3977_);
lean_dec(v_fst_3965_);
lean_dec(v_i_3942_);
lean_dec_ref(v_b_3941_);
v_a_3995_ = lean_ctor_get(v___x_3994_, 0);
v_isSharedCheck_4002_ = !lean_is_exclusive(v___x_3994_);
if (v_isSharedCheck_4002_ == 0)
{
v___x_3997_ = v___x_3994_;
v_isShared_3998_ = v_isSharedCheck_4002_;
goto v_resetjp_3996_;
}
else
{
lean_inc(v_a_3995_);
lean_dec(v___x_3994_);
v___x_3997_ = lean_box(0);
v_isShared_3998_ = v_isSharedCheck_4002_;
goto v_resetjp_3996_;
}
v_resetjp_3996_:
{
lean_object* v___x_4000_; 
if (v_isShared_3998_ == 0)
{
v___x_4000_ = v___x_3997_;
goto v_reusejp_3999_;
}
else
{
lean_object* v_reuseFailAlloc_4001_; 
v_reuseFailAlloc_4001_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4001_, 0, v_a_3995_);
v___x_4000_ = v_reuseFailAlloc_4001_;
goto v_reusejp_3999_;
}
v_reusejp_3999_:
{
return v___x_4000_;
}
}
}
else
{
lean_object* v_a_4003_; lean_object* v___x_4005_; uint8_t v_isShared_4006_; uint8_t v_isSharedCheck_4074_; 
v_a_4003_ = lean_ctor_get(v___x_3994_, 0);
v_isSharedCheck_4074_ = !lean_is_exclusive(v___x_3994_);
if (v_isSharedCheck_4074_ == 0)
{
v___x_4005_ = v___x_3994_;
v_isShared_4006_ = v_isSharedCheck_4074_;
goto v_resetjp_4004_;
}
else
{
lean_inc(v_a_4003_);
lean_dec(v___x_3994_);
v___x_4005_ = lean_box(0);
v_isShared_4006_ = v_isSharedCheck_4074_;
goto v_resetjp_4004_;
}
v_resetjp_4004_:
{
lean_object* v_fst_4007_; lean_object* v_snd_4008_; uint32_t v___x_4009_; lean_object* v___x_4010_; lean_object* v___y_4012_; lean_object* v___y_4013_; lean_object* v___y_4014_; lean_object* v_parent_x3f_4017_; uint32_t v___x_4057_; uint32_t v___x_4058_; uint8_t v___x_4059_; 
v_fst_4007_ = lean_ctor_get(v_a_4003_, 0);
lean_inc(v_fst_4007_);
v_snd_4008_ = lean_ctor_get(v_a_4003_, 1);
lean_inc(v_snd_4008_);
lean_dec(v_a_4003_);
v___x_4009_ = lean_unbox_uint32(v_fst_3965_);
lean_dec(v_fst_3965_);
v___x_4010_ = lean_uint32_to_nat(v___x_4009_);
v___x_4057_ = 4294967295;
v___x_4058_ = lean_unbox_uint32(v_fst_4007_);
v___x_4059_ = lean_uint32_dec_eq(v___x_4058_, v___x_4057_);
if (v___x_4059_ == 0)
{
uint32_t v___x_4060_; lean_object* v___x_4061_; lean_object* v___x_4062_; uint8_t v___x_4063_; 
v___x_4060_ = lean_unbox_uint32(v_fst_4007_);
lean_dec(v_fst_4007_);
v___x_4061_ = lean_uint32_to_nat(v___x_4060_);
v___x_4062_ = lean_array_get_size(v_fst_3939_);
v___x_4063_ = lean_nat_dec_lt(v___x_4061_, v___x_4062_);
if (v___x_4063_ == 0)
{
lean_object* v___x_4064_; lean_object* v___x_4065_; lean_object* v___x_4066_; lean_object* v___x_4067_; lean_object* v___x_4069_; 
lean_dec(v___x_4010_);
lean_dec(v_snd_4008_);
lean_del_object(v___x_4005_);
lean_dec(v_fst_3992_);
lean_dec(v_fst_3977_);
lean_dec(v_i_3942_);
lean_dec_ref(v_b_3941_);
v___x_4064_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___redArg___closed__2));
v___x_4065_ = l_Nat_reprFast(v___x_4061_);
v___x_4066_ = lean_string_append(v___x_4064_, v___x_4065_);
lean_dec_ref(v___x_4065_);
v___x_4067_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_4067_, 0, v___x_4066_);
if (v_isShared_3991_ == 0)
{
lean_ctor_set_tag(v___x_3990_, 0);
lean_ctor_set(v___x_3990_, 0, v___x_4067_);
v___x_4069_ = v___x_3990_;
goto v_reusejp_4068_;
}
else
{
lean_object* v_reuseFailAlloc_4070_; 
v_reuseFailAlloc_4070_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4070_, 0, v___x_4067_);
v___x_4069_ = v_reuseFailAlloc_4070_;
goto v_reusejp_4068_;
}
v_reusejp_4068_:
{
return v___x_4069_;
}
}
else
{
lean_object* v___x_4071_; lean_object* v___x_4072_; 
lean_del_object(v___x_3990_);
v___x_4071_ = lean_array_fget_borrowed(v_fst_3939_, v___x_4061_);
lean_dec(v___x_4061_);
lean_inc(v___x_4071_);
v___x_4072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4072_, 0, v___x_4071_);
v_parent_x3f_4017_ = v___x_4072_;
goto v___jp_4016_;
}
}
else
{
lean_object* v___x_4073_; 
lean_dec(v_fst_4007_);
lean_del_object(v___x_3990_);
v___x_4073_ = lean_box(0);
v_parent_x3f_4017_ = v___x_4073_;
goto v___jp_4016_;
}
v___jp_4011_:
{
lean_object* v___x_4015_; 
v___x_4015_ = lean_array_fset(v___y_4013_, v___x_4010_, v___y_4014_);
lean_dec(v___x_4010_);
v_a_3947_ = v___x_4015_;
v_snd_3948_ = v___y_4012_;
goto v___jp_3946_;
}
v___jp_4016_:
{
uint8_t v___x_4018_; 
v___x_4018_ = lean_nat_dec_lt(v___x_4010_, v_fst_3938_);
if (v___x_4018_ == 0)
{
lean_object* v___x_4019_; lean_object* v___x_4020_; lean_object* v___x_4021_; lean_object* v___x_4022_; lean_object* v___x_4024_; 
lean_dec(v_parent_x3f_4017_);
lean_dec(v_snd_4008_);
lean_dec(v_fst_3992_);
lean_dec(v_fst_3977_);
lean_dec(v_i_3942_);
lean_dec_ref(v_b_3941_);
v___x_4019_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___redArg___closed__1));
v___x_4020_ = l_Nat_reprFast(v___x_4010_);
v___x_4021_ = lean_string_append(v___x_4019_, v___x_4020_);
lean_dec_ref(v___x_4020_);
v___x_4022_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_4022_, 0, v___x_4021_);
if (v_isShared_4006_ == 0)
{
lean_ctor_set_tag(v___x_4005_, 0);
lean_ctor_set(v___x_4005_, 0, v___x_4022_);
v___x_4024_ = v___x_4005_;
goto v_reusejp_4023_;
}
else
{
lean_object* v_reuseFailAlloc_4025_; 
v_reuseFailAlloc_4025_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4025_, 0, v___x_4022_);
v___x_4024_ = v_reuseFailAlloc_4025_;
goto v_reusejp_4023_;
}
v_reusejp_4023_:
{
return v___x_4024_;
}
}
else
{
lean_object* v___x_4026_; uint8_t v___x_4027_; 
lean_del_object(v___x_4005_);
v___x_4026_ = lean_array_get_size(v_b_3941_);
v___x_4027_ = lean_nat_dec_lt(v___x_4010_, v___x_4026_);
if (v___x_4027_ == 0)
{
lean_dec(v_parent_x3f_4017_);
lean_dec(v___x_4010_);
lean_dec(v_fst_3992_);
lean_dec(v_fst_3977_);
v_a_3947_ = v_b_3941_;
v_snd_3948_ = v_snd_4008_;
goto v___jp_3946_;
}
else
{
lean_object* v___x_4028_; lean_object* v_v_4029_; lean_object* v___x_4030_; lean_object* v_xs_x27_4031_; uint32_t v___x_4032_; uint32_t v___x_4033_; uint32_t v___x_4034_; uint32_t v___x_4035_; uint8_t v___x_4036_; 
v___x_4028_ = l_Lean_Lsp_RefInfo_Location_mk(v_fst_3992_, v_parent_x3f_4017_);
lean_dec(v_parent_x3f_4017_);
lean_dec(v_fst_3992_);
v_v_4029_ = lean_array_fget(v_b_3941_, v___x_4010_);
v___x_4030_ = lean_box(0);
v_xs_x27_4031_ = lean_array_fset(v_b_3941_, v___x_4010_, v___x_4030_);
v___x_4032_ = 1;
v___x_4033_ = lean_unbox_uint32(v_fst_3977_);
lean_dec(v_fst_3977_);
v___x_4034_ = lean_uint32_land(v___x_4033_, v___x_4032_);
v___x_4035_ = 0;
v___x_4036_ = lean_uint32_dec_eq(v___x_4034_, v___x_4035_);
if (v___x_4036_ == 0)
{
lean_object* v_usages_4037_; lean_object* v___x_4039_; uint8_t v_isShared_4040_; uint8_t v_isSharedCheck_4045_; 
v_usages_4037_ = lean_ctor_get(v_v_4029_, 1);
v_isSharedCheck_4045_ = !lean_is_exclusive(v_v_4029_);
if (v_isSharedCheck_4045_ == 0)
{
lean_object* v_unused_4046_; 
v_unused_4046_ = lean_ctor_get(v_v_4029_, 0);
lean_dec(v_unused_4046_);
v___x_4039_ = v_v_4029_;
v_isShared_4040_ = v_isSharedCheck_4045_;
goto v_resetjp_4038_;
}
else
{
lean_inc(v_usages_4037_);
lean_dec(v_v_4029_);
v___x_4039_ = lean_box(0);
v_isShared_4040_ = v_isSharedCheck_4045_;
goto v_resetjp_4038_;
}
v_resetjp_4038_:
{
lean_object* v___x_4041_; lean_object* v___x_4043_; 
v___x_4041_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4041_, 0, v___x_4028_);
if (v_isShared_4040_ == 0)
{
lean_ctor_set(v___x_4039_, 0, v___x_4041_);
v___x_4043_ = v___x_4039_;
goto v_reusejp_4042_;
}
else
{
lean_object* v_reuseFailAlloc_4044_; 
v_reuseFailAlloc_4044_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4044_, 0, v___x_4041_);
lean_ctor_set(v_reuseFailAlloc_4044_, 1, v_usages_4037_);
v___x_4043_ = v_reuseFailAlloc_4044_;
goto v_reusejp_4042_;
}
v_reusejp_4042_:
{
v___y_4012_ = v_snd_4008_;
v___y_4013_ = v_xs_x27_4031_;
v___y_4014_ = v___x_4043_;
goto v___jp_4011_;
}
}
}
else
{
lean_object* v_definition_x3f_4047_; lean_object* v_usages_4048_; lean_object* v___x_4050_; uint8_t v_isShared_4051_; uint8_t v_isSharedCheck_4056_; 
v_definition_x3f_4047_ = lean_ctor_get(v_v_4029_, 0);
v_usages_4048_ = lean_ctor_get(v_v_4029_, 1);
v_isSharedCheck_4056_ = !lean_is_exclusive(v_v_4029_);
if (v_isSharedCheck_4056_ == 0)
{
v___x_4050_ = v_v_4029_;
v_isShared_4051_ = v_isSharedCheck_4056_;
goto v_resetjp_4049_;
}
else
{
lean_inc(v_usages_4048_);
lean_inc(v_definition_x3f_4047_);
lean_dec(v_v_4029_);
v___x_4050_ = lean_box(0);
v_isShared_4051_ = v_isSharedCheck_4056_;
goto v_resetjp_4049_;
}
v_resetjp_4049_:
{
lean_object* v___x_4052_; lean_object* v___x_4054_; 
v___x_4052_ = lean_array_push(v_usages_4048_, v___x_4028_);
if (v_isShared_4051_ == 0)
{
lean_ctor_set(v___x_4050_, 1, v___x_4052_);
v___x_4054_ = v___x_4050_;
goto v_reusejp_4053_;
}
else
{
lean_object* v_reuseFailAlloc_4055_; 
v_reuseFailAlloc_4055_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4055_, 0, v_definition_x3f_4047_);
lean_ctor_set(v_reuseFailAlloc_4055_, 1, v___x_4052_);
v___x_4054_ = v_reuseFailAlloc_4055_;
goto v_reusejp_4053_;
}
v_reusejp_4053_:
{
v___y_4012_ = v_snd_4008_;
v___y_4013_ = v_xs_x27_4031_;
v___y_4014_ = v___x_4054_;
goto v___jp_4011_;
}
}
}
}
}
}
}
}
}
}
}
}
}
v___jp_3946_:
{
lean_object* v___x_3949_; 
v___x_3949_ = lean_nat_add(v_i_3942_, v_step_3945_);
lean_dec(v_i_3942_);
v_b_3941_ = v_a_3947_;
v_i_3942_ = v___x_3949_;
v___y_3943_ = v_snd_3948_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___redArg___boxed(lean_object* v_fst_4076_, lean_object* v_fst_4077_, lean_object* v_range_4078_, lean_object* v_b_4079_, lean_object* v_i_4080_, lean_object* v___y_4081_){
_start:
{
lean_object* v_res_4082_; 
v_res_4082_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___redArg(v_fst_4076_, v_fst_4077_, v_range_4078_, v_b_4079_, v_i_4080_, v___y_4081_);
lean_dec_ref(v_range_4078_);
lean_dec_ref(v_fst_4077_);
lean_dec(v_fst_4076_);
return v_res_4082_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg(lean_object* v_fst_4083_, lean_object* v_fst_4084_, lean_object* v_range_4085_, lean_object* v_b_4086_, lean_object* v_i_4087_, lean_object* v___y_4088_){
_start:
{
lean_object* v_stop_4089_; lean_object* v_step_4090_; lean_object* v_a_4092_; lean_object* v_snd_4093_; uint8_t v___x_4096_; 
v_stop_4089_ = lean_ctor_get(v_range_4085_, 1);
v_step_4090_ = lean_ctor_get(v_range_4085_, 2);
v___x_4096_ = lean_nat_dec_lt(v_i_4087_, v_stop_4089_);
if (v___x_4096_ == 0)
{
lean_object* v___x_4097_; lean_object* v___x_4098_; 
v___x_4097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4097_, 0, v_b_4086_);
lean_ctor_set(v___x_4097_, 1, v___y_4088_);
v___x_4098_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4098_, 0, v___x_4097_);
return v___x_4098_;
}
else
{
lean_object* v___x_4099_; lean_object* v___x_4100_; 
v___x_4099_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___redArg___closed__0));
v___x_4100_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(v___x_4099_, v___y_4088_);
if (lean_obj_tag(v___x_4100_) == 0)
{
lean_object* v_a_4101_; lean_object* v___x_4103_; uint8_t v_isShared_4104_; uint8_t v_isSharedCheck_4108_; 
lean_dec_ref(v_b_4086_);
v_a_4101_ = lean_ctor_get(v___x_4100_, 0);
v_isSharedCheck_4108_ = !lean_is_exclusive(v___x_4100_);
if (v_isSharedCheck_4108_ == 0)
{
v___x_4103_ = v___x_4100_;
v_isShared_4104_ = v_isSharedCheck_4108_;
goto v_resetjp_4102_;
}
else
{
lean_inc(v_a_4101_);
lean_dec(v___x_4100_);
v___x_4103_ = lean_box(0);
v_isShared_4104_ = v_isSharedCheck_4108_;
goto v_resetjp_4102_;
}
v_resetjp_4102_:
{
lean_object* v___x_4106_; 
if (v_isShared_4104_ == 0)
{
v___x_4106_ = v___x_4103_;
goto v_reusejp_4105_;
}
else
{
lean_object* v_reuseFailAlloc_4107_; 
v_reuseFailAlloc_4107_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4107_, 0, v_a_4101_);
v___x_4106_ = v_reuseFailAlloc_4107_;
goto v_reusejp_4105_;
}
v_reusejp_4105_:
{
return v___x_4106_;
}
}
}
else
{
lean_object* v_a_4109_; lean_object* v_fst_4110_; lean_object* v_snd_4111_; lean_object* v___x_4112_; 
v_a_4109_ = lean_ctor_get(v___x_4100_, 0);
lean_inc(v_a_4109_);
lean_dec_ref_known(v___x_4100_, 1);
v_fst_4110_ = lean_ctor_get(v_a_4109_, 0);
lean_inc(v_fst_4110_);
v_snd_4111_ = lean_ctor_get(v_a_4109_, 1);
lean_inc(v_snd_4111_);
lean_dec(v_a_4109_);
v___x_4112_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(v___x_4099_, v_snd_4111_);
if (lean_obj_tag(v___x_4112_) == 0)
{
lean_object* v_a_4113_; lean_object* v___x_4115_; uint8_t v_isShared_4116_; uint8_t v_isSharedCheck_4120_; 
lean_dec(v_fst_4110_);
lean_dec_ref(v_b_4086_);
v_a_4113_ = lean_ctor_get(v___x_4112_, 0);
v_isSharedCheck_4120_ = !lean_is_exclusive(v___x_4112_);
if (v_isSharedCheck_4120_ == 0)
{
v___x_4115_ = v___x_4112_;
v_isShared_4116_ = v_isSharedCheck_4120_;
goto v_resetjp_4114_;
}
else
{
lean_inc(v_a_4113_);
lean_dec(v___x_4112_);
v___x_4115_ = lean_box(0);
v_isShared_4116_ = v_isSharedCheck_4120_;
goto v_resetjp_4114_;
}
v_resetjp_4114_:
{
lean_object* v___x_4118_; 
if (v_isShared_4116_ == 0)
{
v___x_4118_ = v___x_4115_;
goto v_reusejp_4117_;
}
else
{
lean_object* v_reuseFailAlloc_4119_; 
v_reuseFailAlloc_4119_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4119_, 0, v_a_4113_);
v___x_4118_ = v_reuseFailAlloc_4119_;
goto v_reusejp_4117_;
}
v_reusejp_4117_:
{
return v___x_4118_;
}
}
}
else
{
lean_object* v_a_4121_; lean_object* v_fst_4122_; lean_object* v_snd_4123_; lean_object* v___x_4124_; 
v_a_4121_ = lean_ctor_get(v___x_4112_, 0);
lean_inc(v_a_4121_);
lean_dec_ref_known(v___x_4112_, 1);
v_fst_4122_ = lean_ctor_get(v_a_4121_, 0);
lean_inc(v_fst_4122_);
v_snd_4123_ = lean_ctor_get(v_a_4121_, 1);
lean_inc(v_snd_4123_);
lean_dec(v_a_4121_);
v___x_4124_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange(v_snd_4123_);
if (lean_obj_tag(v___x_4124_) == 0)
{
lean_object* v_a_4125_; lean_object* v___x_4127_; uint8_t v_isShared_4128_; uint8_t v_isSharedCheck_4132_; 
lean_dec(v_fst_4122_);
lean_dec(v_fst_4110_);
lean_dec_ref(v_b_4086_);
v_a_4125_ = lean_ctor_get(v___x_4124_, 0);
v_isSharedCheck_4132_ = !lean_is_exclusive(v___x_4124_);
if (v_isSharedCheck_4132_ == 0)
{
v___x_4127_ = v___x_4124_;
v_isShared_4128_ = v_isSharedCheck_4132_;
goto v_resetjp_4126_;
}
else
{
lean_inc(v_a_4125_);
lean_dec(v___x_4124_);
v___x_4127_ = lean_box(0);
v_isShared_4128_ = v_isSharedCheck_4132_;
goto v_resetjp_4126_;
}
v_resetjp_4126_:
{
lean_object* v___x_4130_; 
if (v_isShared_4128_ == 0)
{
v___x_4130_ = v___x_4127_;
goto v_reusejp_4129_;
}
else
{
lean_object* v_reuseFailAlloc_4131_; 
v_reuseFailAlloc_4131_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4131_, 0, v_a_4125_);
v___x_4130_ = v_reuseFailAlloc_4131_;
goto v_reusejp_4129_;
}
v_reusejp_4129_:
{
return v___x_4130_;
}
}
}
else
{
lean_object* v_a_4133_; lean_object* v___x_4135_; uint8_t v_isShared_4136_; uint8_t v_isSharedCheck_4220_; 
v_a_4133_ = lean_ctor_get(v___x_4124_, 0);
v_isSharedCheck_4220_ = !lean_is_exclusive(v___x_4124_);
if (v_isSharedCheck_4220_ == 0)
{
v___x_4135_ = v___x_4124_;
v_isShared_4136_ = v_isSharedCheck_4220_;
goto v_resetjp_4134_;
}
else
{
lean_inc(v_a_4133_);
lean_dec(v___x_4124_);
v___x_4135_ = lean_box(0);
v_isShared_4136_ = v_isSharedCheck_4220_;
goto v_resetjp_4134_;
}
v_resetjp_4134_:
{
lean_object* v_fst_4137_; lean_object* v_snd_4138_; lean_object* v___x_4139_; 
v_fst_4137_ = lean_ctor_get(v_a_4133_, 0);
lean_inc(v_fst_4137_);
v_snd_4138_ = lean_ctor_get(v_a_4133_, 1);
lean_inc(v_snd_4138_);
lean_dec(v_a_4133_);
v___x_4139_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(v___x_4099_, v_snd_4138_);
if (lean_obj_tag(v___x_4139_) == 0)
{
lean_object* v_a_4140_; lean_object* v___x_4142_; uint8_t v_isShared_4143_; uint8_t v_isSharedCheck_4147_; 
lean_dec(v_fst_4137_);
lean_del_object(v___x_4135_);
lean_dec(v_fst_4122_);
lean_dec(v_fst_4110_);
lean_dec_ref(v_b_4086_);
v_a_4140_ = lean_ctor_get(v___x_4139_, 0);
v_isSharedCheck_4147_ = !lean_is_exclusive(v___x_4139_);
if (v_isSharedCheck_4147_ == 0)
{
v___x_4142_ = v___x_4139_;
v_isShared_4143_ = v_isSharedCheck_4147_;
goto v_resetjp_4141_;
}
else
{
lean_inc(v_a_4140_);
lean_dec(v___x_4139_);
v___x_4142_ = lean_box(0);
v_isShared_4143_ = v_isSharedCheck_4147_;
goto v_resetjp_4141_;
}
v_resetjp_4141_:
{
lean_object* v___x_4145_; 
if (v_isShared_4143_ == 0)
{
v___x_4145_ = v___x_4142_;
goto v_reusejp_4144_;
}
else
{
lean_object* v_reuseFailAlloc_4146_; 
v_reuseFailAlloc_4146_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4146_, 0, v_a_4140_);
v___x_4145_ = v_reuseFailAlloc_4146_;
goto v_reusejp_4144_;
}
v_reusejp_4144_:
{
return v___x_4145_;
}
}
}
else
{
lean_object* v_a_4148_; lean_object* v___x_4150_; uint8_t v_isShared_4151_; uint8_t v_isSharedCheck_4219_; 
v_a_4148_ = lean_ctor_get(v___x_4139_, 0);
v_isSharedCheck_4219_ = !lean_is_exclusive(v___x_4139_);
if (v_isSharedCheck_4219_ == 0)
{
v___x_4150_ = v___x_4139_;
v_isShared_4151_ = v_isSharedCheck_4219_;
goto v_resetjp_4149_;
}
else
{
lean_inc(v_a_4148_);
lean_dec(v___x_4139_);
v___x_4150_ = lean_box(0);
v_isShared_4151_ = v_isSharedCheck_4219_;
goto v_resetjp_4149_;
}
v_resetjp_4149_:
{
lean_object* v_fst_4152_; lean_object* v_snd_4153_; uint32_t v___x_4154_; lean_object* v___x_4155_; lean_object* v___y_4157_; lean_object* v___y_4158_; lean_object* v___y_4159_; lean_object* v_parent_x3f_4162_; uint32_t v___x_4202_; uint32_t v___x_4203_; uint8_t v___x_4204_; 
v_fst_4152_ = lean_ctor_get(v_a_4148_, 0);
lean_inc(v_fst_4152_);
v_snd_4153_ = lean_ctor_get(v_a_4148_, 1);
lean_inc(v_snd_4153_);
lean_dec(v_a_4148_);
v___x_4154_ = lean_unbox_uint32(v_fst_4110_);
lean_dec(v_fst_4110_);
v___x_4155_ = lean_uint32_to_nat(v___x_4154_);
v___x_4202_ = 4294967295;
v___x_4203_ = lean_unbox_uint32(v_fst_4152_);
v___x_4204_ = lean_uint32_dec_eq(v___x_4203_, v___x_4202_);
if (v___x_4204_ == 0)
{
uint32_t v___x_4205_; lean_object* v___x_4206_; lean_object* v___x_4207_; uint8_t v___x_4208_; 
v___x_4205_ = lean_unbox_uint32(v_fst_4152_);
lean_dec(v_fst_4152_);
v___x_4206_ = lean_uint32_to_nat(v___x_4205_);
v___x_4207_ = lean_array_get_size(v_fst_4084_);
v___x_4208_ = lean_nat_dec_lt(v___x_4206_, v___x_4207_);
if (v___x_4208_ == 0)
{
lean_object* v___x_4209_; lean_object* v___x_4210_; lean_object* v___x_4211_; lean_object* v___x_4212_; lean_object* v___x_4214_; 
lean_dec(v___x_4155_);
lean_dec(v_snd_4153_);
lean_del_object(v___x_4150_);
lean_dec(v_fst_4137_);
lean_dec(v_fst_4122_);
lean_dec_ref(v_b_4086_);
v___x_4209_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___redArg___closed__2));
v___x_4210_ = l_Nat_reprFast(v___x_4206_);
v___x_4211_ = lean_string_append(v___x_4209_, v___x_4210_);
lean_dec_ref(v___x_4210_);
v___x_4212_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_4212_, 0, v___x_4211_);
if (v_isShared_4136_ == 0)
{
lean_ctor_set_tag(v___x_4135_, 0);
lean_ctor_set(v___x_4135_, 0, v___x_4212_);
v___x_4214_ = v___x_4135_;
goto v_reusejp_4213_;
}
else
{
lean_object* v_reuseFailAlloc_4215_; 
v_reuseFailAlloc_4215_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4215_, 0, v___x_4212_);
v___x_4214_ = v_reuseFailAlloc_4215_;
goto v_reusejp_4213_;
}
v_reusejp_4213_:
{
return v___x_4214_;
}
}
else
{
lean_object* v___x_4216_; lean_object* v___x_4217_; 
lean_del_object(v___x_4135_);
v___x_4216_ = lean_array_fget_borrowed(v_fst_4084_, v___x_4206_);
lean_dec(v___x_4206_);
lean_inc(v___x_4216_);
v___x_4217_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4217_, 0, v___x_4216_);
v_parent_x3f_4162_ = v___x_4217_;
goto v___jp_4161_;
}
}
else
{
lean_object* v___x_4218_; 
lean_dec(v_fst_4152_);
lean_del_object(v___x_4135_);
v___x_4218_ = lean_box(0);
v_parent_x3f_4162_ = v___x_4218_;
goto v___jp_4161_;
}
v___jp_4156_:
{
lean_object* v___x_4160_; 
v___x_4160_ = lean_array_fset(v___y_4158_, v___x_4155_, v___y_4159_);
lean_dec(v___x_4155_);
v_a_4092_ = v___x_4160_;
v_snd_4093_ = v___y_4157_;
goto v___jp_4091_;
}
v___jp_4161_:
{
uint8_t v___x_4163_; 
v___x_4163_ = lean_nat_dec_lt(v___x_4155_, v_fst_4083_);
if (v___x_4163_ == 0)
{
lean_object* v___x_4164_; lean_object* v___x_4165_; lean_object* v___x_4166_; lean_object* v___x_4167_; lean_object* v___x_4169_; 
lean_dec(v_parent_x3f_4162_);
lean_dec(v_snd_4153_);
lean_dec(v_fst_4137_);
lean_dec(v_fst_4122_);
lean_dec_ref(v_b_4086_);
v___x_4164_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___redArg___closed__1));
v___x_4165_ = l_Nat_reprFast(v___x_4155_);
v___x_4166_ = lean_string_append(v___x_4164_, v___x_4165_);
lean_dec_ref(v___x_4165_);
v___x_4167_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_4167_, 0, v___x_4166_);
if (v_isShared_4151_ == 0)
{
lean_ctor_set_tag(v___x_4150_, 0);
lean_ctor_set(v___x_4150_, 0, v___x_4167_);
v___x_4169_ = v___x_4150_;
goto v_reusejp_4168_;
}
else
{
lean_object* v_reuseFailAlloc_4170_; 
v_reuseFailAlloc_4170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4170_, 0, v___x_4167_);
v___x_4169_ = v_reuseFailAlloc_4170_;
goto v_reusejp_4168_;
}
v_reusejp_4168_:
{
return v___x_4169_;
}
}
else
{
lean_object* v___x_4171_; uint8_t v___x_4172_; 
lean_del_object(v___x_4150_);
v___x_4171_ = lean_array_get_size(v_b_4086_);
v___x_4172_ = lean_nat_dec_lt(v___x_4155_, v___x_4171_);
if (v___x_4172_ == 0)
{
lean_dec(v_parent_x3f_4162_);
lean_dec(v___x_4155_);
lean_dec(v_fst_4137_);
lean_dec(v_fst_4122_);
v_a_4092_ = v_b_4086_;
v_snd_4093_ = v_snd_4153_;
goto v___jp_4091_;
}
else
{
lean_object* v___x_4173_; lean_object* v_v_4174_; lean_object* v___x_4175_; lean_object* v_xs_x27_4176_; uint32_t v___x_4177_; uint32_t v___x_4178_; uint32_t v___x_4179_; uint32_t v___x_4180_; uint8_t v___x_4181_; 
v___x_4173_ = l_Lean_Lsp_RefInfo_Location_mk(v_fst_4137_, v_parent_x3f_4162_);
lean_dec(v_parent_x3f_4162_);
lean_dec(v_fst_4137_);
v_v_4174_ = lean_array_fget(v_b_4086_, v___x_4155_);
v___x_4175_ = lean_box(0);
v_xs_x27_4176_ = lean_array_fset(v_b_4086_, v___x_4155_, v___x_4175_);
v___x_4177_ = 1;
v___x_4178_ = lean_unbox_uint32(v_fst_4122_);
lean_dec(v_fst_4122_);
v___x_4179_ = lean_uint32_land(v___x_4178_, v___x_4177_);
v___x_4180_ = 0;
v___x_4181_ = lean_uint32_dec_eq(v___x_4179_, v___x_4180_);
if (v___x_4181_ == 0)
{
lean_object* v_usages_4182_; lean_object* v___x_4184_; uint8_t v_isShared_4185_; uint8_t v_isSharedCheck_4190_; 
v_usages_4182_ = lean_ctor_get(v_v_4174_, 1);
v_isSharedCheck_4190_ = !lean_is_exclusive(v_v_4174_);
if (v_isSharedCheck_4190_ == 0)
{
lean_object* v_unused_4191_; 
v_unused_4191_ = lean_ctor_get(v_v_4174_, 0);
lean_dec(v_unused_4191_);
v___x_4184_ = v_v_4174_;
v_isShared_4185_ = v_isSharedCheck_4190_;
goto v_resetjp_4183_;
}
else
{
lean_inc(v_usages_4182_);
lean_dec(v_v_4174_);
v___x_4184_ = lean_box(0);
v_isShared_4185_ = v_isSharedCheck_4190_;
goto v_resetjp_4183_;
}
v_resetjp_4183_:
{
lean_object* v___x_4186_; lean_object* v___x_4188_; 
v___x_4186_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4186_, 0, v___x_4173_);
if (v_isShared_4185_ == 0)
{
lean_ctor_set(v___x_4184_, 0, v___x_4186_);
v___x_4188_ = v___x_4184_;
goto v_reusejp_4187_;
}
else
{
lean_object* v_reuseFailAlloc_4189_; 
v_reuseFailAlloc_4189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4189_, 0, v___x_4186_);
lean_ctor_set(v_reuseFailAlloc_4189_, 1, v_usages_4182_);
v___x_4188_ = v_reuseFailAlloc_4189_;
goto v_reusejp_4187_;
}
v_reusejp_4187_:
{
v___y_4157_ = v_snd_4153_;
v___y_4158_ = v_xs_x27_4176_;
v___y_4159_ = v___x_4188_;
goto v___jp_4156_;
}
}
}
else
{
lean_object* v_definition_x3f_4192_; lean_object* v_usages_4193_; lean_object* v___x_4195_; uint8_t v_isShared_4196_; uint8_t v_isSharedCheck_4201_; 
v_definition_x3f_4192_ = lean_ctor_get(v_v_4174_, 0);
v_usages_4193_ = lean_ctor_get(v_v_4174_, 1);
v_isSharedCheck_4201_ = !lean_is_exclusive(v_v_4174_);
if (v_isSharedCheck_4201_ == 0)
{
v___x_4195_ = v_v_4174_;
v_isShared_4196_ = v_isSharedCheck_4201_;
goto v_resetjp_4194_;
}
else
{
lean_inc(v_usages_4193_);
lean_inc(v_definition_x3f_4192_);
lean_dec(v_v_4174_);
v___x_4195_ = lean_box(0);
v_isShared_4196_ = v_isSharedCheck_4201_;
goto v_resetjp_4194_;
}
v_resetjp_4194_:
{
lean_object* v___x_4197_; lean_object* v___x_4199_; 
v___x_4197_ = lean_array_push(v_usages_4193_, v___x_4173_);
if (v_isShared_4196_ == 0)
{
lean_ctor_set(v___x_4195_, 1, v___x_4197_);
v___x_4199_ = v___x_4195_;
goto v_reusejp_4198_;
}
else
{
lean_object* v_reuseFailAlloc_4200_; 
v_reuseFailAlloc_4200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4200_, 0, v_definition_x3f_4192_);
lean_ctor_set(v_reuseFailAlloc_4200_, 1, v___x_4197_);
v___x_4199_ = v_reuseFailAlloc_4200_;
goto v_reusejp_4198_;
}
v_reusejp_4198_:
{
v___y_4157_ = v_snd_4153_;
v___y_4158_ = v_xs_x27_4176_;
v___y_4159_ = v___x_4199_;
goto v___jp_4156_;
}
}
}
}
}
}
}
}
}
}
}
}
}
v___jp_4091_:
{
lean_object* v___x_4094_; lean_object* v___x_4095_; 
v___x_4094_ = lean_nat_add(v_i_4087_, v_step_4090_);
v___x_4095_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___redArg(v_fst_4083_, v_fst_4084_, v_range_4085_, v_a_4092_, v___x_4094_, v_snd_4093_);
return v___x_4095_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___boxed(lean_object* v_fst_4221_, lean_object* v_fst_4222_, lean_object* v_range_4223_, lean_object* v_b_4224_, lean_object* v_i_4225_, lean_object* v___y_4226_){
_start:
{
lean_object* v_res_4227_; 
v_res_4227_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg(v_fst_4221_, v_fst_4222_, v_range_4223_, v_b_4224_, v_i_4225_, v___y_4226_);
lean_dec(v_i_4225_);
lean_dec_ref(v_range_4223_);
lean_dec_ref(v_fst_4222_);
lean_dec(v_fst_4221_);
return v_res_4227_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg(lean_object* v_range_4234_, lean_object* v_b_4235_, lean_object* v_i_4236_, lean_object* v___y_4237_){
_start:
{
lean_object* v_stop_4238_; lean_object* v_step_4239_; uint8_t v___x_4240_; 
v_stop_4238_ = lean_ctor_get(v_range_4234_, 1);
v_step_4239_ = lean_ctor_get(v_range_4234_, 2);
v___x_4240_ = lean_nat_dec_lt(v_i_4236_, v_stop_4238_);
if (v___x_4240_ == 0)
{
lean_object* v___x_4241_; lean_object* v___x_4242_; 
lean_dec(v_i_4236_);
v___x_4241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4241_, 0, v_b_4235_);
lean_ctor_set(v___x_4241_, 1, v___y_4237_);
v___x_4242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4242_, 0, v___x_4241_);
return v___x_4242_;
}
else
{
lean_object* v___x_4243_; lean_object* v___x_4244_; 
v___x_4243_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__0));
v___x_4244_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(v___x_4243_, v___y_4237_);
if (lean_obj_tag(v___x_4244_) == 0)
{
lean_object* v_a_4245_; lean_object* v___x_4247_; uint8_t v_isShared_4248_; uint8_t v_isSharedCheck_4252_; 
lean_dec(v_i_4236_);
lean_dec_ref(v_b_4235_);
v_a_4245_ = lean_ctor_get(v___x_4244_, 0);
v_isSharedCheck_4252_ = !lean_is_exclusive(v___x_4244_);
if (v_isSharedCheck_4252_ == 0)
{
v___x_4247_ = v___x_4244_;
v_isShared_4248_ = v_isSharedCheck_4252_;
goto v_resetjp_4246_;
}
else
{
lean_inc(v_a_4245_);
lean_dec(v___x_4244_);
v___x_4247_ = lean_box(0);
v_isShared_4248_ = v_isSharedCheck_4252_;
goto v_resetjp_4246_;
}
v_resetjp_4246_:
{
lean_object* v___x_4250_; 
if (v_isShared_4248_ == 0)
{
v___x_4250_ = v___x_4247_;
goto v_reusejp_4249_;
}
else
{
lean_object* v_reuseFailAlloc_4251_; 
v_reuseFailAlloc_4251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4251_, 0, v_a_4245_);
v___x_4250_ = v_reuseFailAlloc_4251_;
goto v_reusejp_4249_;
}
v_reusejp_4249_:
{
return v___x_4250_;
}
}
}
else
{
lean_object* v_a_4253_; lean_object* v_fst_4254_; lean_object* v_snd_4255_; uint32_t v___x_4256_; lean_object* v___x_4257_; lean_object* v___x_4258_; 
v_a_4253_ = lean_ctor_get(v___x_4244_, 0);
lean_inc(v_a_4253_);
lean_dec_ref_known(v___x_4244_, 1);
v_fst_4254_ = lean_ctor_get(v_a_4253_, 0);
lean_inc(v_fst_4254_);
v_snd_4255_ = lean_ctor_get(v_a_4253_, 1);
lean_inc(v_snd_4255_);
lean_dec(v_a_4253_);
v___x_4256_ = lean_unbox_uint32(v_fst_4254_);
lean_dec(v_fst_4254_);
v___x_4257_ = lean_uint32_to_nat(v___x_4256_);
v___x_4258_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need(v___x_4257_, v___x_4243_, v_snd_4255_);
if (lean_obj_tag(v___x_4258_) == 0)
{
lean_object* v_a_4259_; lean_object* v___x_4261_; uint8_t v_isShared_4262_; uint8_t v_isSharedCheck_4266_; 
lean_dec(v___x_4257_);
lean_dec(v_i_4236_);
lean_dec_ref(v_b_4235_);
v_a_4259_ = lean_ctor_get(v___x_4258_, 0);
v_isSharedCheck_4266_ = !lean_is_exclusive(v___x_4258_);
if (v_isSharedCheck_4266_ == 0)
{
v___x_4261_ = v___x_4258_;
v_isShared_4262_ = v_isSharedCheck_4266_;
goto v_resetjp_4260_;
}
else
{
lean_inc(v_a_4259_);
lean_dec(v___x_4258_);
v___x_4261_ = lean_box(0);
v_isShared_4262_ = v_isSharedCheck_4266_;
goto v_resetjp_4260_;
}
v_resetjp_4260_:
{
lean_object* v___x_4264_; 
if (v_isShared_4262_ == 0)
{
v___x_4264_ = v___x_4261_;
goto v_reusejp_4263_;
}
else
{
lean_object* v_reuseFailAlloc_4265_; 
v_reuseFailAlloc_4265_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4265_, 0, v_a_4259_);
v___x_4264_ = v_reuseFailAlloc_4265_;
goto v_reusejp_4263_;
}
v_reusejp_4263_:
{
return v___x_4264_;
}
}
}
else
{
lean_object* v_a_4267_; lean_object* v_snd_4268_; lean_object* v_b_4269_; lean_object* v_pos_4270_; lean_object* v___x_4272_; uint8_t v_isShared_4273_; uint8_t v_isSharedCheck_4285_; 
v_a_4267_ = lean_ctor_get(v___x_4258_, 0);
lean_inc(v_a_4267_);
lean_dec_ref_known(v___x_4258_, 1);
v_snd_4268_ = lean_ctor_get(v_a_4267_, 1);
lean_inc(v_snd_4268_);
lean_dec(v_a_4267_);
v_b_4269_ = lean_ctor_get(v_snd_4268_, 0);
v_pos_4270_ = lean_ctor_get(v_snd_4268_, 1);
v_isSharedCheck_4285_ = !lean_is_exclusive(v_snd_4268_);
if (v_isSharedCheck_4285_ == 0)
{
v___x_4272_ = v_snd_4268_;
v_isShared_4273_ = v_isSharedCheck_4285_;
goto v_resetjp_4271_;
}
else
{
lean_inc(v_pos_4270_);
lean_inc(v_b_4269_);
lean_dec(v_snd_4268_);
v___x_4272_ = lean_box(0);
v_isShared_4273_ = v_isSharedCheck_4285_;
goto v_resetjp_4271_;
}
v_resetjp_4271_:
{
lean_object* v___x_4274_; lean_object* v___x_4275_; uint8_t v___x_4276_; 
v___x_4274_ = lean_nat_add(v_pos_4270_, v___x_4257_);
lean_dec(v___x_4257_);
v___x_4275_ = l_ByteArray_extract(v_b_4269_, v_pos_4270_, v___x_4274_);
v___x_4276_ = lean_string_validate_utf8(v___x_4275_);
if (v___x_4276_ == 0)
{
lean_object* v___x_4277_; 
lean_dec_ref(v___x_4275_);
lean_dec(v___x_4274_);
lean_del_object(v___x_4272_);
lean_dec_ref(v_b_4269_);
lean_dec(v_i_4236_);
lean_dec_ref(v_b_4235_);
v___x_4277_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__3));
return v___x_4277_;
}
else
{
lean_object* v___x_4278_; lean_object* v___x_4280_; 
v___x_4278_ = lean_string_from_utf8_unchecked(v___x_4275_);
if (v_isShared_4273_ == 0)
{
lean_ctor_set(v___x_4272_, 1, v___x_4274_);
v___x_4280_ = v___x_4272_;
goto v_reusejp_4279_;
}
else
{
lean_object* v_reuseFailAlloc_4284_; 
v_reuseFailAlloc_4284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4284_, 0, v_b_4269_);
lean_ctor_set(v_reuseFailAlloc_4284_, 1, v___x_4274_);
v___x_4280_ = v_reuseFailAlloc_4284_;
goto v_reusejp_4279_;
}
v_reusejp_4279_:
{
lean_object* v___x_4281_; lean_object* v___x_4282_; 
v___x_4281_ = lean_array_push(v_b_4235_, v___x_4278_);
v___x_4282_ = lean_nat_add(v_i_4236_, v_step_4239_);
lean_dec(v_i_4236_);
v_b_4235_ = v___x_4281_;
v_i_4236_ = v___x_4282_;
v___y_4237_ = v___x_4280_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___boxed(lean_object* v_range_4286_, lean_object* v_b_4287_, lean_object* v_i_4288_, lean_object* v___y_4289_){
_start:
{
lean_object* v_res_4290_; 
v_res_4290_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg(v_range_4286_, v_b_4287_, v_i_4288_, v___y_4289_);
lean_dec_ref(v_range_4286_);
return v_res_4290_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1_spec__1___redArg(lean_object* v_fst_4293_, lean_object* v_range_4294_, lean_object* v_b_4295_, lean_object* v_i_4296_, lean_object* v___y_4297_){
_start:
{
lean_object* v_stop_4298_; lean_object* v_step_4299_; uint8_t v___x_4300_; 
v_stop_4298_ = lean_ctor_get(v_range_4294_, 1);
v_step_4299_ = lean_ctor_get(v_range_4294_, 2);
v___x_4300_ = lean_nat_dec_lt(v_i_4296_, v_stop_4298_);
if (v___x_4300_ == 0)
{
lean_object* v___x_4301_; lean_object* v___x_4302_; 
lean_dec(v_i_4296_);
v___x_4301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4301_, 0, v_b_4295_);
lean_ctor_set(v___x_4301_, 1, v___y_4297_);
v___x_4302_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4302_, 0, v___x_4301_);
return v___x_4302_;
}
else
{
lean_object* v___x_4303_; lean_object* v___x_4304_; 
v___x_4303_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1_spec__1___redArg___closed__0));
v___x_4304_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(v___x_4303_, v___y_4297_);
if (lean_obj_tag(v___x_4304_) == 0)
{
lean_object* v_a_4305_; lean_object* v___x_4307_; uint8_t v_isShared_4308_; uint8_t v_isSharedCheck_4312_; 
lean_dec(v_i_4296_);
lean_dec_ref(v_b_4295_);
v_a_4305_ = lean_ctor_get(v___x_4304_, 0);
v_isSharedCheck_4312_ = !lean_is_exclusive(v___x_4304_);
if (v_isSharedCheck_4312_ == 0)
{
v___x_4307_ = v___x_4304_;
v_isShared_4308_ = v_isSharedCheck_4312_;
goto v_resetjp_4306_;
}
else
{
lean_inc(v_a_4305_);
lean_dec(v___x_4304_);
v___x_4307_ = lean_box(0);
v_isShared_4308_ = v_isSharedCheck_4312_;
goto v_resetjp_4306_;
}
v_resetjp_4306_:
{
lean_object* v___x_4310_; 
if (v_isShared_4308_ == 0)
{
v___x_4310_ = v___x_4307_;
goto v_reusejp_4309_;
}
else
{
lean_object* v_reuseFailAlloc_4311_; 
v_reuseFailAlloc_4311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4311_, 0, v_a_4305_);
v___x_4310_ = v_reuseFailAlloc_4311_;
goto v_reusejp_4309_;
}
v_reusejp_4309_:
{
return v___x_4310_;
}
}
}
else
{
lean_object* v_a_4313_; lean_object* v___x_4315_; uint8_t v_isShared_4316_; uint8_t v_isSharedCheck_4372_; 
v_a_4313_ = lean_ctor_get(v___x_4304_, 0);
v_isSharedCheck_4372_ = !lean_is_exclusive(v___x_4304_);
if (v_isSharedCheck_4372_ == 0)
{
v___x_4315_ = v___x_4304_;
v_isShared_4316_ = v_isSharedCheck_4372_;
goto v_resetjp_4314_;
}
else
{
lean_inc(v_a_4313_);
lean_dec(v___x_4304_);
v___x_4315_ = lean_box(0);
v_isShared_4316_ = v_isSharedCheck_4372_;
goto v_resetjp_4314_;
}
v_resetjp_4314_:
{
lean_object* v_fst_4317_; lean_object* v_snd_4318_; uint32_t v___x_4319_; lean_object* v___x_4320_; lean_object* v___x_4321_; uint8_t v___x_4322_; 
v_fst_4317_ = lean_ctor_get(v_a_4313_, 0);
lean_inc(v_fst_4317_);
v_snd_4318_ = lean_ctor_get(v_a_4313_, 1);
lean_inc(v_snd_4318_);
lean_dec(v_a_4313_);
v___x_4319_ = lean_unbox_uint32(v_fst_4317_);
lean_dec(v_fst_4317_);
v___x_4320_ = lean_uint32_to_nat(v___x_4319_);
v___x_4321_ = lean_array_get_size(v_fst_4293_);
v___x_4322_ = lean_nat_dec_lt(v___x_4320_, v___x_4321_);
if (v___x_4322_ == 0)
{
lean_object* v___x_4323_; lean_object* v___x_4324_; lean_object* v___x_4325_; lean_object* v___x_4326_; lean_object* v___x_4328_; 
lean_dec(v_snd_4318_);
lean_dec(v_i_4296_);
lean_dec_ref(v_b_4295_);
v___x_4323_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1_spec__1___redArg___closed__1));
v___x_4324_ = l_Nat_reprFast(v___x_4320_);
v___x_4325_ = lean_string_append(v___x_4323_, v___x_4324_);
lean_dec_ref(v___x_4324_);
v___x_4326_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_4326_, 0, v___x_4325_);
if (v_isShared_4316_ == 0)
{
lean_ctor_set_tag(v___x_4315_, 0);
lean_ctor_set(v___x_4315_, 0, v___x_4326_);
v___x_4328_ = v___x_4315_;
goto v_reusejp_4327_;
}
else
{
lean_object* v_reuseFailAlloc_4329_; 
v_reuseFailAlloc_4329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4329_, 0, v___x_4326_);
v___x_4328_ = v_reuseFailAlloc_4329_;
goto v_reusejp_4327_;
}
v_reusejp_4327_:
{
return v___x_4328_;
}
}
else
{
lean_object* v___x_4330_; 
lean_del_object(v___x_4315_);
v___x_4330_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(v___x_4303_, v_snd_4318_);
if (lean_obj_tag(v___x_4330_) == 0)
{
lean_object* v_a_4331_; lean_object* v___x_4333_; uint8_t v_isShared_4334_; uint8_t v_isSharedCheck_4338_; 
lean_dec(v___x_4320_);
lean_dec(v_i_4296_);
lean_dec_ref(v_b_4295_);
v_a_4331_ = lean_ctor_get(v___x_4330_, 0);
v_isSharedCheck_4338_ = !lean_is_exclusive(v___x_4330_);
if (v_isSharedCheck_4338_ == 0)
{
v___x_4333_ = v___x_4330_;
v_isShared_4334_ = v_isSharedCheck_4338_;
goto v_resetjp_4332_;
}
else
{
lean_inc(v_a_4331_);
lean_dec(v___x_4330_);
v___x_4333_ = lean_box(0);
v_isShared_4334_ = v_isSharedCheck_4338_;
goto v_resetjp_4332_;
}
v_resetjp_4332_:
{
lean_object* v___x_4336_; 
if (v_isShared_4334_ == 0)
{
v___x_4336_ = v___x_4333_;
goto v_reusejp_4335_;
}
else
{
lean_object* v_reuseFailAlloc_4337_; 
v_reuseFailAlloc_4337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4337_, 0, v_a_4331_);
v___x_4336_ = v_reuseFailAlloc_4337_;
goto v_reusejp_4335_;
}
v_reusejp_4335_:
{
return v___x_4336_;
}
}
}
else
{
lean_object* v_a_4339_; lean_object* v_fst_4340_; lean_object* v_snd_4341_; lean_object* v___x_4342_; uint8_t v___y_4344_; uint8_t v___y_4345_; uint8_t v___y_4346_; uint32_t v___x_4351_; uint32_t v___x_4352_; uint32_t v___x_4353_; uint32_t v___x_4354_; uint8_t v___y_4356_; uint8_t v___y_4357_; uint8_t v___y_4364_; uint8_t v___x_4370_; 
v_a_4339_ = lean_ctor_get(v___x_4330_, 0);
lean_inc(v_a_4339_);
lean_dec_ref_known(v___x_4330_, 1);
v_fst_4340_ = lean_ctor_get(v_a_4339_, 0);
lean_inc(v_fst_4340_);
v_snd_4341_ = lean_ctor_get(v_a_4339_, 1);
lean_inc(v_snd_4341_);
lean_dec(v_a_4339_);
v___x_4342_ = lean_array_fget_borrowed(v_fst_4293_, v___x_4320_);
lean_dec(v___x_4320_);
v___x_4351_ = 1;
v___x_4352_ = lean_unbox_uint32(v_fst_4340_);
v___x_4353_ = lean_uint32_land(v___x_4352_, v___x_4351_);
v___x_4354_ = 0;
v___x_4370_ = lean_uint32_dec_eq(v___x_4353_, v___x_4354_);
if (v___x_4370_ == 0)
{
v___y_4364_ = v___x_4322_;
goto v___jp_4363_;
}
else
{
uint8_t v___x_4371_; 
v___x_4371_ = 0;
v___y_4364_ = v___x_4371_;
goto v___jp_4363_;
}
v___jp_4343_:
{
lean_object* v___x_4347_; lean_object* v___x_4348_; lean_object* v___x_4349_; 
lean_inc(v___x_4342_);
v___x_4347_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_4347_, 0, v___x_4342_);
lean_ctor_set_uint8(v___x_4347_, sizeof(void*)*1, v___y_4345_);
lean_ctor_set_uint8(v___x_4347_, sizeof(void*)*1 + 1, v___y_4344_);
lean_ctor_set_uint8(v___x_4347_, sizeof(void*)*1 + 2, v___y_4346_);
v___x_4348_ = lean_array_push(v_b_4295_, v___x_4347_);
v___x_4349_ = lean_nat_add(v_i_4296_, v_step_4299_);
lean_dec(v_i_4296_);
v_b_4295_ = v___x_4348_;
v_i_4296_ = v___x_4349_;
v___y_4297_ = v_snd_4341_;
goto _start;
}
v___jp_4355_:
{
uint32_t v___x_4358_; uint32_t v___x_4359_; uint32_t v___x_4360_; uint8_t v___x_4361_; 
v___x_4358_ = 4;
v___x_4359_ = lean_unbox_uint32(v_fst_4340_);
lean_dec(v_fst_4340_);
v___x_4360_ = lean_uint32_land(v___x_4359_, v___x_4358_);
v___x_4361_ = lean_uint32_dec_eq(v___x_4360_, v___x_4354_);
if (v___x_4361_ == 0)
{
v___y_4344_ = v___y_4357_;
v___y_4345_ = v___y_4356_;
v___y_4346_ = v___x_4322_;
goto v___jp_4343_;
}
else
{
uint8_t v___x_4362_; 
v___x_4362_ = 0;
v___y_4344_ = v___y_4357_;
v___y_4345_ = v___y_4356_;
v___y_4346_ = v___x_4362_;
goto v___jp_4343_;
}
}
v___jp_4363_:
{
uint32_t v___x_4365_; uint32_t v___x_4366_; uint32_t v___x_4367_; uint8_t v___x_4368_; 
v___x_4365_ = 2;
v___x_4366_ = lean_unbox_uint32(v_fst_4340_);
v___x_4367_ = lean_uint32_land(v___x_4366_, v___x_4365_);
v___x_4368_ = lean_uint32_dec_eq(v___x_4367_, v___x_4354_);
if (v___x_4368_ == 0)
{
v___y_4356_ = v___y_4364_;
v___y_4357_ = v___x_4322_;
goto v___jp_4355_;
}
else
{
uint8_t v___x_4369_; 
v___x_4369_ = 0;
v___y_4356_ = v___y_4364_;
v___y_4357_ = v___x_4369_;
goto v___jp_4355_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1_spec__1___redArg___boxed(lean_object* v_fst_4373_, lean_object* v_range_4374_, lean_object* v_b_4375_, lean_object* v_i_4376_, lean_object* v___y_4377_){
_start:
{
lean_object* v_res_4378_; 
v_res_4378_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1_spec__1___redArg(v_fst_4373_, v_range_4374_, v_b_4375_, v_i_4376_, v___y_4377_);
lean_dec_ref(v_range_4374_);
lean_dec_ref(v_fst_4373_);
return v_res_4378_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg(lean_object* v_fst_4379_, lean_object* v_range_4380_, lean_object* v_b_4381_, lean_object* v_i_4382_, lean_object* v___y_4383_){
_start:
{
lean_object* v_stop_4384_; lean_object* v_step_4385_; uint8_t v___x_4386_; 
v_stop_4384_ = lean_ctor_get(v_range_4380_, 1);
v_step_4385_ = lean_ctor_get(v_range_4380_, 2);
v___x_4386_ = lean_nat_dec_lt(v_i_4382_, v_stop_4384_);
if (v___x_4386_ == 0)
{
lean_object* v___x_4387_; lean_object* v___x_4388_; 
v___x_4387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4387_, 0, v_b_4381_);
lean_ctor_set(v___x_4387_, 1, v___y_4383_);
v___x_4388_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4388_, 0, v___x_4387_);
return v___x_4388_;
}
else
{
lean_object* v___x_4389_; lean_object* v___x_4390_; 
v___x_4389_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1_spec__1___redArg___closed__0));
v___x_4390_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(v___x_4389_, v___y_4383_);
if (lean_obj_tag(v___x_4390_) == 0)
{
lean_object* v_a_4391_; lean_object* v___x_4393_; uint8_t v_isShared_4394_; uint8_t v_isSharedCheck_4398_; 
lean_dec_ref(v_b_4381_);
v_a_4391_ = lean_ctor_get(v___x_4390_, 0);
v_isSharedCheck_4398_ = !lean_is_exclusive(v___x_4390_);
if (v_isSharedCheck_4398_ == 0)
{
v___x_4393_ = v___x_4390_;
v_isShared_4394_ = v_isSharedCheck_4398_;
goto v_resetjp_4392_;
}
else
{
lean_inc(v_a_4391_);
lean_dec(v___x_4390_);
v___x_4393_ = lean_box(0);
v_isShared_4394_ = v_isSharedCheck_4398_;
goto v_resetjp_4392_;
}
v_resetjp_4392_:
{
lean_object* v___x_4396_; 
if (v_isShared_4394_ == 0)
{
v___x_4396_ = v___x_4393_;
goto v_reusejp_4395_;
}
else
{
lean_object* v_reuseFailAlloc_4397_; 
v_reuseFailAlloc_4397_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4397_, 0, v_a_4391_);
v___x_4396_ = v_reuseFailAlloc_4397_;
goto v_reusejp_4395_;
}
v_reusejp_4395_:
{
return v___x_4396_;
}
}
}
else
{
lean_object* v_a_4399_; lean_object* v___x_4401_; uint8_t v_isShared_4402_; uint8_t v_isSharedCheck_4458_; 
v_a_4399_ = lean_ctor_get(v___x_4390_, 0);
v_isSharedCheck_4458_ = !lean_is_exclusive(v___x_4390_);
if (v_isSharedCheck_4458_ == 0)
{
v___x_4401_ = v___x_4390_;
v_isShared_4402_ = v_isSharedCheck_4458_;
goto v_resetjp_4400_;
}
else
{
lean_inc(v_a_4399_);
lean_dec(v___x_4390_);
v___x_4401_ = lean_box(0);
v_isShared_4402_ = v_isSharedCheck_4458_;
goto v_resetjp_4400_;
}
v_resetjp_4400_:
{
lean_object* v_fst_4403_; lean_object* v_snd_4404_; uint32_t v___x_4405_; lean_object* v___x_4406_; lean_object* v___x_4407_; uint8_t v___x_4408_; 
v_fst_4403_ = lean_ctor_get(v_a_4399_, 0);
lean_inc(v_fst_4403_);
v_snd_4404_ = lean_ctor_get(v_a_4399_, 1);
lean_inc(v_snd_4404_);
lean_dec(v_a_4399_);
v___x_4405_ = lean_unbox_uint32(v_fst_4403_);
lean_dec(v_fst_4403_);
v___x_4406_ = lean_uint32_to_nat(v___x_4405_);
v___x_4407_ = lean_array_get_size(v_fst_4379_);
v___x_4408_ = lean_nat_dec_lt(v___x_4406_, v___x_4407_);
if (v___x_4408_ == 0)
{
lean_object* v___x_4409_; lean_object* v___x_4410_; lean_object* v___x_4411_; lean_object* v___x_4412_; lean_object* v___x_4414_; 
lean_dec(v_snd_4404_);
lean_dec_ref(v_b_4381_);
v___x_4409_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1_spec__1___redArg___closed__1));
v___x_4410_ = l_Nat_reprFast(v___x_4406_);
v___x_4411_ = lean_string_append(v___x_4409_, v___x_4410_);
lean_dec_ref(v___x_4410_);
v___x_4412_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_4412_, 0, v___x_4411_);
if (v_isShared_4402_ == 0)
{
lean_ctor_set_tag(v___x_4401_, 0);
lean_ctor_set(v___x_4401_, 0, v___x_4412_);
v___x_4414_ = v___x_4401_;
goto v_reusejp_4413_;
}
else
{
lean_object* v_reuseFailAlloc_4415_; 
v_reuseFailAlloc_4415_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4415_, 0, v___x_4412_);
v___x_4414_ = v_reuseFailAlloc_4415_;
goto v_reusejp_4413_;
}
v_reusejp_4413_:
{
return v___x_4414_;
}
}
else
{
lean_object* v___x_4416_; 
lean_del_object(v___x_4401_);
v___x_4416_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(v___x_4389_, v_snd_4404_);
if (lean_obj_tag(v___x_4416_) == 0)
{
lean_object* v_a_4417_; lean_object* v___x_4419_; uint8_t v_isShared_4420_; uint8_t v_isSharedCheck_4424_; 
lean_dec(v___x_4406_);
lean_dec_ref(v_b_4381_);
v_a_4417_ = lean_ctor_get(v___x_4416_, 0);
v_isSharedCheck_4424_ = !lean_is_exclusive(v___x_4416_);
if (v_isSharedCheck_4424_ == 0)
{
v___x_4419_ = v___x_4416_;
v_isShared_4420_ = v_isSharedCheck_4424_;
goto v_resetjp_4418_;
}
else
{
lean_inc(v_a_4417_);
lean_dec(v___x_4416_);
v___x_4419_ = lean_box(0);
v_isShared_4420_ = v_isSharedCheck_4424_;
goto v_resetjp_4418_;
}
v_resetjp_4418_:
{
lean_object* v___x_4422_; 
if (v_isShared_4420_ == 0)
{
v___x_4422_ = v___x_4419_;
goto v_reusejp_4421_;
}
else
{
lean_object* v_reuseFailAlloc_4423_; 
v_reuseFailAlloc_4423_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4423_, 0, v_a_4417_);
v___x_4422_ = v_reuseFailAlloc_4423_;
goto v_reusejp_4421_;
}
v_reusejp_4421_:
{
return v___x_4422_;
}
}
}
else
{
lean_object* v_a_4425_; lean_object* v_fst_4426_; lean_object* v_snd_4427_; lean_object* v___x_4428_; uint8_t v___y_4430_; uint8_t v___y_4431_; uint8_t v___y_4432_; uint32_t v___x_4437_; uint32_t v___x_4438_; uint32_t v___x_4439_; uint32_t v___x_4440_; uint8_t v___y_4442_; uint8_t v___y_4443_; uint8_t v___y_4450_; uint8_t v___x_4456_; 
v_a_4425_ = lean_ctor_get(v___x_4416_, 0);
lean_inc(v_a_4425_);
lean_dec_ref_known(v___x_4416_, 1);
v_fst_4426_ = lean_ctor_get(v_a_4425_, 0);
lean_inc(v_fst_4426_);
v_snd_4427_ = lean_ctor_get(v_a_4425_, 1);
lean_inc(v_snd_4427_);
lean_dec(v_a_4425_);
v___x_4428_ = lean_array_fget_borrowed(v_fst_4379_, v___x_4406_);
lean_dec(v___x_4406_);
v___x_4437_ = 1;
v___x_4438_ = lean_unbox_uint32(v_fst_4426_);
v___x_4439_ = lean_uint32_land(v___x_4438_, v___x_4437_);
v___x_4440_ = 0;
v___x_4456_ = lean_uint32_dec_eq(v___x_4439_, v___x_4440_);
if (v___x_4456_ == 0)
{
v___y_4450_ = v___x_4408_;
goto v___jp_4449_;
}
else
{
uint8_t v___x_4457_; 
v___x_4457_ = 0;
v___y_4450_ = v___x_4457_;
goto v___jp_4449_;
}
v___jp_4429_:
{
lean_object* v___x_4433_; lean_object* v___x_4434_; lean_object* v___x_4435_; lean_object* v___x_4436_; 
lean_inc(v___x_4428_);
v___x_4433_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_4433_, 0, v___x_4428_);
lean_ctor_set_uint8(v___x_4433_, sizeof(void*)*1, v___y_4431_);
lean_ctor_set_uint8(v___x_4433_, sizeof(void*)*1 + 1, v___y_4430_);
lean_ctor_set_uint8(v___x_4433_, sizeof(void*)*1 + 2, v___y_4432_);
v___x_4434_ = lean_array_push(v_b_4381_, v___x_4433_);
v___x_4435_ = lean_nat_add(v_i_4382_, v_step_4385_);
v___x_4436_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1_spec__1___redArg(v_fst_4379_, v_range_4380_, v___x_4434_, v___x_4435_, v_snd_4427_);
return v___x_4436_;
}
v___jp_4441_:
{
uint32_t v___x_4444_; uint32_t v___x_4445_; uint32_t v___x_4446_; uint8_t v___x_4447_; 
v___x_4444_ = 4;
v___x_4445_ = lean_unbox_uint32(v_fst_4426_);
lean_dec(v_fst_4426_);
v___x_4446_ = lean_uint32_land(v___x_4445_, v___x_4444_);
v___x_4447_ = lean_uint32_dec_eq(v___x_4446_, v___x_4440_);
if (v___x_4447_ == 0)
{
v___y_4430_ = v___y_4443_;
v___y_4431_ = v___y_4442_;
v___y_4432_ = v___x_4408_;
goto v___jp_4429_;
}
else
{
uint8_t v___x_4448_; 
v___x_4448_ = 0;
v___y_4430_ = v___y_4443_;
v___y_4431_ = v___y_4442_;
v___y_4432_ = v___x_4448_;
goto v___jp_4429_;
}
}
v___jp_4449_:
{
uint32_t v___x_4451_; uint32_t v___x_4452_; uint32_t v___x_4453_; uint8_t v___x_4454_; 
v___x_4451_ = 2;
v___x_4452_ = lean_unbox_uint32(v_fst_4426_);
v___x_4453_ = lean_uint32_land(v___x_4452_, v___x_4451_);
v___x_4454_ = lean_uint32_dec_eq(v___x_4453_, v___x_4440_);
if (v___x_4454_ == 0)
{
v___y_4442_ = v___y_4450_;
v___y_4443_ = v___x_4408_;
goto v___jp_4441_;
}
else
{
uint8_t v___x_4455_; 
v___x_4455_ = 0;
v___y_4442_ = v___y_4450_;
v___y_4443_ = v___x_4455_;
goto v___jp_4441_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg___boxed(lean_object* v_fst_4459_, lean_object* v_range_4460_, lean_object* v_b_4461_, lean_object* v_i_4462_, lean_object* v___y_4463_){
_start:
{
lean_object* v_res_4464_; 
v_res_4464_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg(v_fst_4459_, v_range_4460_, v_b_4461_, v_i_4462_, v___y_4463_);
lean_dec(v_i_4462_);
lean_dec_ref(v_range_4460_);
lean_dec_ref(v_fst_4459_);
return v_res_4464_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__4(lean_object* v_as_4465_, size_t v_sz_4466_, size_t v_i_4467_, lean_object* v_b_4468_, lean_object* v___y_4469_){
_start:
{
uint8_t v___x_4470_; 
v___x_4470_ = lean_usize_dec_lt(v_i_4467_, v_sz_4466_);
if (v___x_4470_ == 0)
{
lean_object* v___x_4471_; lean_object* v___x_4472_; 
v___x_4471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4471_, 0, v_b_4468_);
lean_ctor_set(v___x_4471_, 1, v___y_4469_);
v___x_4472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4472_, 0, v___x_4471_);
return v___x_4472_;
}
else
{
lean_object* v_snd_4473_; lean_object* v_fst_4474_; lean_object* v___x_4476_; uint8_t v_isShared_4477_; uint8_t v_isSharedCheck_4508_; 
v_snd_4473_ = lean_ctor_get(v_b_4468_, 1);
v_fst_4474_ = lean_ctor_get(v_b_4468_, 0);
v_isSharedCheck_4508_ = !lean_is_exclusive(v_b_4468_);
if (v_isSharedCheck_4508_ == 0)
{
v___x_4476_ = v_b_4468_;
v_isShared_4477_ = v_isSharedCheck_4508_;
goto v_resetjp_4475_;
}
else
{
lean_inc(v_snd_4473_);
lean_inc(v_fst_4474_);
lean_dec(v_b_4468_);
v___x_4476_ = lean_box(0);
v_isShared_4477_ = v_isSharedCheck_4508_;
goto v_resetjp_4475_;
}
v_resetjp_4475_:
{
lean_object* v_array_4478_; lean_object* v_start_4479_; lean_object* v_stop_4480_; uint8_t v___x_4481_; 
v_array_4478_ = lean_ctor_get(v_snd_4473_, 0);
v_start_4479_ = lean_ctor_get(v_snd_4473_, 1);
v_stop_4480_ = lean_ctor_get(v_snd_4473_, 2);
v___x_4481_ = lean_nat_dec_lt(v_start_4479_, v_stop_4480_);
if (v___x_4481_ == 0)
{
lean_object* v___x_4483_; 
if (v_isShared_4477_ == 0)
{
v___x_4483_ = v___x_4476_;
goto v_reusejp_4482_;
}
else
{
lean_object* v_reuseFailAlloc_4486_; 
v_reuseFailAlloc_4486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4486_, 0, v_fst_4474_);
lean_ctor_set(v_reuseFailAlloc_4486_, 1, v_snd_4473_);
v___x_4483_ = v_reuseFailAlloc_4486_;
goto v_reusejp_4482_;
}
v_reusejp_4482_:
{
lean_object* v___x_4484_; lean_object* v___x_4485_; 
v___x_4484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4484_, 0, v___x_4483_);
lean_ctor_set(v___x_4484_, 1, v___y_4469_);
v___x_4485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4485_, 0, v___x_4484_);
return v___x_4485_;
}
}
else
{
lean_object* v___x_4488_; uint8_t v_isShared_4489_; uint8_t v_isSharedCheck_4504_; 
lean_inc(v_stop_4480_);
lean_inc(v_start_4479_);
lean_inc_ref(v_array_4478_);
v_isSharedCheck_4504_ = !lean_is_exclusive(v_snd_4473_);
if (v_isSharedCheck_4504_ == 0)
{
lean_object* v_unused_4505_; lean_object* v_unused_4506_; lean_object* v_unused_4507_; 
v_unused_4505_ = lean_ctor_get(v_snd_4473_, 2);
lean_dec(v_unused_4505_);
v_unused_4506_ = lean_ctor_get(v_snd_4473_, 1);
lean_dec(v_unused_4506_);
v_unused_4507_ = lean_ctor_get(v_snd_4473_, 0);
lean_dec(v_unused_4507_);
v___x_4488_ = v_snd_4473_;
v_isShared_4489_ = v_isSharedCheck_4504_;
goto v_resetjp_4487_;
}
else
{
lean_dec(v_snd_4473_);
v___x_4488_ = lean_box(0);
v_isShared_4489_ = v_isSharedCheck_4504_;
goto v_resetjp_4487_;
}
v_resetjp_4487_:
{
lean_object* v_a_4490_; lean_object* v___x_4491_; lean_object* v___x_4492_; lean_object* v___x_4493_; lean_object* v___x_4495_; 
v_a_4490_ = lean_array_uget_borrowed(v_as_4465_, v_i_4467_);
v___x_4491_ = lean_array_fget(v_array_4478_, v_start_4479_);
v___x_4492_ = lean_unsigned_to_nat(1u);
v___x_4493_ = lean_nat_add(v_start_4479_, v___x_4492_);
lean_dec(v_start_4479_);
if (v_isShared_4489_ == 0)
{
lean_ctor_set(v___x_4488_, 1, v___x_4493_);
v___x_4495_ = v___x_4488_;
goto v_reusejp_4494_;
}
else
{
lean_object* v_reuseFailAlloc_4503_; 
v_reuseFailAlloc_4503_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4503_, 0, v_array_4478_);
lean_ctor_set(v_reuseFailAlloc_4503_, 1, v___x_4493_);
lean_ctor_set(v_reuseFailAlloc_4503_, 2, v_stop_4480_);
v___x_4495_ = v_reuseFailAlloc_4503_;
goto v_reusejp_4494_;
}
v_reusejp_4494_:
{
lean_object* v___x_4496_; lean_object* v___x_4498_; 
lean_inc(v_a_4490_);
v___x_4496_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__5___redArg(v_a_4490_, v___x_4491_, v_fst_4474_);
if (v_isShared_4477_ == 0)
{
lean_ctor_set(v___x_4476_, 1, v___x_4495_);
lean_ctor_set(v___x_4476_, 0, v___x_4496_);
v___x_4498_ = v___x_4476_;
goto v_reusejp_4497_;
}
else
{
lean_object* v_reuseFailAlloc_4502_; 
v_reuseFailAlloc_4502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4502_, 0, v___x_4496_);
lean_ctor_set(v_reuseFailAlloc_4502_, 1, v___x_4495_);
v___x_4498_ = v_reuseFailAlloc_4502_;
goto v_reusejp_4497_;
}
v_reusejp_4497_:
{
size_t v___x_4499_; size_t v___x_4500_; 
v___x_4499_ = ((size_t)1ULL);
v___x_4500_ = lean_usize_add(v_i_4467_, v___x_4499_);
v_i_4467_ = v___x_4500_;
v_b_4468_ = v___x_4498_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__4___boxed(lean_object* v_as_4509_, lean_object* v_sz_4510_, lean_object* v_i_4511_, lean_object* v_b_4512_, lean_object* v___y_4513_){
_start:
{
size_t v_sz_boxed_4514_; size_t v_i_boxed_4515_; lean_object* v_res_4516_; 
v_sz_boxed_4514_ = lean_unbox_usize(v_sz_4510_);
lean_dec(v_sz_4510_);
v_i_boxed_4515_ = lean_unbox_usize(v_i_4511_);
lean_dec(v_i_4511_);
v_res_4516_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__4(v_as_4509_, v_sz_boxed_4514_, v_i_boxed_4515_, v_b_4512_, v___y_4513_);
lean_dec_ref(v_as_4509_);
return v_res_4516_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go(lean_object* v_body_4533_, lean_object* v_a_4534_){
_start:
{
lean_object* v___x_4535_; lean_object* v___x_4536_; lean_object* v___x_4537_; 
v___x_4535_ = lean_unsigned_to_nat(4u);
v___x_4536_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__0));
v___x_4537_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_count(v___x_4535_, v___x_4536_, v_a_4534_);
if (lean_obj_tag(v___x_4537_) == 0)
{
lean_object* v_a_4538_; lean_object* v___x_4540_; uint8_t v_isShared_4541_; uint8_t v_isSharedCheck_4545_; 
v_a_4538_ = lean_ctor_get(v___x_4537_, 0);
v_isSharedCheck_4545_ = !lean_is_exclusive(v___x_4537_);
if (v_isSharedCheck_4545_ == 0)
{
v___x_4540_ = v___x_4537_;
v_isShared_4541_ = v_isSharedCheck_4545_;
goto v_resetjp_4539_;
}
else
{
lean_inc(v_a_4538_);
lean_dec(v___x_4537_);
v___x_4540_ = lean_box(0);
v_isShared_4541_ = v_isSharedCheck_4545_;
goto v_resetjp_4539_;
}
v_resetjp_4539_:
{
lean_object* v___x_4543_; 
if (v_isShared_4541_ == 0)
{
v___x_4543_ = v___x_4540_;
goto v_reusejp_4542_;
}
else
{
lean_object* v_reuseFailAlloc_4544_; 
v_reuseFailAlloc_4544_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4544_, 0, v_a_4538_);
v___x_4543_ = v_reuseFailAlloc_4544_;
goto v_reusejp_4542_;
}
v_reusejp_4542_:
{
return v___x_4543_;
}
}
}
else
{
lean_object* v_a_4546_; lean_object* v_fst_4547_; lean_object* v_snd_4548_; lean_object* v___x_4549_; lean_object* v___x_4550_; lean_object* v___x_4551_; lean_object* v___x_4552_; lean_object* v___x_4553_; 
v_a_4546_ = lean_ctor_get(v___x_4537_, 0);
lean_inc(v_a_4546_);
lean_dec_ref_known(v___x_4537_, 1);
v_fst_4547_ = lean_ctor_get(v_a_4546_, 0);
lean_inc(v_fst_4547_);
v_snd_4548_ = lean_ctor_get(v_a_4546_, 1);
lean_inc(v_snd_4548_);
lean_dec(v_a_4546_);
v___x_4549_ = lean_mk_empty_array_with_capacity(v_fst_4547_);
v___x_4550_ = lean_unsigned_to_nat(0u);
v___x_4551_ = lean_unsigned_to_nat(1u);
v___x_4552_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4552_, 0, v___x_4550_);
lean_ctor_set(v___x_4552_, 1, v_fst_4547_);
lean_ctor_set(v___x_4552_, 2, v___x_4551_);
v___x_4553_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg(v___x_4552_, v___x_4549_, v___x_4550_, v_snd_4548_);
lean_dec_ref_known(v___x_4552_, 3);
if (lean_obj_tag(v___x_4553_) == 0)
{
lean_object* v_a_4554_; lean_object* v___x_4556_; uint8_t v_isShared_4557_; uint8_t v_isSharedCheck_4561_; 
v_a_4554_ = lean_ctor_get(v___x_4553_, 0);
v_isSharedCheck_4561_ = !lean_is_exclusive(v___x_4553_);
if (v_isSharedCheck_4561_ == 0)
{
v___x_4556_ = v___x_4553_;
v_isShared_4557_ = v_isSharedCheck_4561_;
goto v_resetjp_4555_;
}
else
{
lean_inc(v_a_4554_);
lean_dec(v___x_4553_);
v___x_4556_ = lean_box(0);
v_isShared_4557_ = v_isSharedCheck_4561_;
goto v_resetjp_4555_;
}
v_resetjp_4555_:
{
lean_object* v___x_4559_; 
if (v_isShared_4557_ == 0)
{
v___x_4559_ = v___x_4556_;
goto v_reusejp_4558_;
}
else
{
lean_object* v_reuseFailAlloc_4560_; 
v_reuseFailAlloc_4560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4560_, 0, v_a_4554_);
v___x_4559_ = v_reuseFailAlloc_4560_;
goto v_reusejp_4558_;
}
v_reusejp_4558_:
{
return v___x_4559_;
}
}
}
else
{
lean_object* v_a_4562_; lean_object* v_fst_4563_; lean_object* v_snd_4564_; lean_object* v___x_4565_; lean_object* v___x_4566_; 
v_a_4562_ = lean_ctor_get(v___x_4553_, 0);
lean_inc(v_a_4562_);
lean_dec_ref_known(v___x_4553_, 1);
v_fst_4563_ = lean_ctor_get(v_a_4562_, 0);
lean_inc(v_fst_4563_);
v_snd_4564_ = lean_ctor_get(v_a_4562_, 1);
lean_inc(v_snd_4564_);
lean_dec(v_a_4562_);
v___x_4565_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__1));
v___x_4566_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(v___x_4565_, v_snd_4564_);
if (lean_obj_tag(v___x_4566_) == 0)
{
lean_object* v_a_4567_; lean_object* v___x_4569_; uint8_t v_isShared_4570_; uint8_t v_isSharedCheck_4574_; 
lean_dec(v_fst_4563_);
v_a_4567_ = lean_ctor_get(v___x_4566_, 0);
v_isSharedCheck_4574_ = !lean_is_exclusive(v___x_4566_);
if (v_isSharedCheck_4574_ == 0)
{
v___x_4569_ = v___x_4566_;
v_isShared_4570_ = v_isSharedCheck_4574_;
goto v_resetjp_4568_;
}
else
{
lean_inc(v_a_4567_);
lean_dec(v___x_4566_);
v___x_4569_ = lean_box(0);
v_isShared_4570_ = v_isSharedCheck_4574_;
goto v_resetjp_4568_;
}
v_resetjp_4568_:
{
lean_object* v___x_4572_; 
if (v_isShared_4570_ == 0)
{
v___x_4572_ = v___x_4569_;
goto v_reusejp_4571_;
}
else
{
lean_object* v_reuseFailAlloc_4573_; 
v_reuseFailAlloc_4573_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4573_, 0, v_a_4567_);
v___x_4572_ = v_reuseFailAlloc_4573_;
goto v_reusejp_4571_;
}
v_reusejp_4571_:
{
return v___x_4572_;
}
}
}
else
{
lean_object* v_a_4575_; lean_object* v___x_4577_; uint8_t v_isShared_4578_; uint8_t v_isSharedCheck_4751_; 
v_a_4575_ = lean_ctor_get(v___x_4566_, 0);
v_isSharedCheck_4751_ = !lean_is_exclusive(v___x_4566_);
if (v_isSharedCheck_4751_ == 0)
{
v___x_4577_ = v___x_4566_;
v_isShared_4578_ = v_isSharedCheck_4751_;
goto v_resetjp_4576_;
}
else
{
lean_inc(v_a_4575_);
lean_dec(v___x_4566_);
v___x_4577_ = lean_box(0);
v_isShared_4578_ = v_isSharedCheck_4751_;
goto v_resetjp_4576_;
}
v_resetjp_4576_:
{
lean_object* v_fst_4579_; lean_object* v_snd_4580_; uint32_t v___x_4581_; lean_object* v___x_4582_; lean_object* v___x_4583_; uint8_t v___x_4584_; 
v_fst_4579_ = lean_ctor_get(v_a_4575_, 0);
lean_inc(v_fst_4579_);
v_snd_4580_ = lean_ctor_get(v_a_4575_, 1);
lean_inc(v_snd_4580_);
lean_dec(v_a_4575_);
v___x_4581_ = lean_unbox_uint32(v_fst_4579_);
lean_dec(v_fst_4579_);
v___x_4582_ = lean_uint32_to_nat(v___x_4581_);
v___x_4583_ = lean_array_get_size(v_fst_4563_);
v___x_4584_ = lean_nat_dec_lt(v___x_4582_, v___x_4583_);
if (v___x_4584_ == 0)
{
lean_object* v___x_4585_; lean_object* v___x_4586_; lean_object* v___x_4587_; lean_object* v___x_4588_; lean_object* v___x_4590_; 
lean_dec(v_snd_4580_);
lean_dec(v_fst_4563_);
v___x_4585_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__2));
v___x_4586_ = l_Nat_reprFast(v___x_4582_);
v___x_4587_ = lean_string_append(v___x_4585_, v___x_4586_);
lean_dec_ref(v___x_4586_);
v___x_4588_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_4588_, 0, v___x_4587_);
if (v_isShared_4578_ == 0)
{
lean_ctor_set_tag(v___x_4577_, 0);
lean_ctor_set(v___x_4577_, 0, v___x_4588_);
v___x_4590_ = v___x_4577_;
goto v_reusejp_4589_;
}
else
{
lean_object* v_reuseFailAlloc_4591_; 
v_reuseFailAlloc_4591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4591_, 0, v___x_4588_);
v___x_4590_ = v_reuseFailAlloc_4591_;
goto v_reusejp_4589_;
}
v_reusejp_4589_:
{
return v___x_4590_;
}
}
else
{
lean_object* v___x_4592_; lean_object* v___x_4593_; lean_object* v___x_4594_; 
lean_del_object(v___x_4577_);
v___x_4592_ = lean_unsigned_to_nat(8u);
v___x_4593_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__3));
v___x_4594_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_count(v___x_4592_, v___x_4593_, v_snd_4580_);
if (lean_obj_tag(v___x_4594_) == 0)
{
lean_object* v_a_4595_; lean_object* v___x_4597_; uint8_t v_isShared_4598_; uint8_t v_isSharedCheck_4602_; 
lean_dec(v___x_4582_);
lean_dec(v_fst_4563_);
v_a_4595_ = lean_ctor_get(v___x_4594_, 0);
v_isSharedCheck_4602_ = !lean_is_exclusive(v___x_4594_);
if (v_isSharedCheck_4602_ == 0)
{
v___x_4597_ = v___x_4594_;
v_isShared_4598_ = v_isSharedCheck_4602_;
goto v_resetjp_4596_;
}
else
{
lean_inc(v_a_4595_);
lean_dec(v___x_4594_);
v___x_4597_ = lean_box(0);
v_isShared_4598_ = v_isSharedCheck_4602_;
goto v_resetjp_4596_;
}
v_resetjp_4596_:
{
lean_object* v___x_4600_; 
if (v_isShared_4598_ == 0)
{
v___x_4600_ = v___x_4597_;
goto v_reusejp_4599_;
}
else
{
lean_object* v_reuseFailAlloc_4601_; 
v_reuseFailAlloc_4601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4601_, 0, v_a_4595_);
v___x_4600_ = v_reuseFailAlloc_4601_;
goto v_reusejp_4599_;
}
v_reusejp_4599_:
{
return v___x_4600_;
}
}
}
else
{
lean_object* v_a_4603_; lean_object* v_fst_4604_; lean_object* v_snd_4605_; lean_object* v___x_4606_; lean_object* v___x_4607_; lean_object* v___x_4608_; lean_object* v___x_4609_; 
v_a_4603_ = lean_ctor_get(v___x_4594_, 0);
lean_inc(v_a_4603_);
lean_dec_ref_known(v___x_4594_, 1);
v_fst_4604_ = lean_ctor_get(v_a_4603_, 0);
lean_inc(v_fst_4604_);
v_snd_4605_ = lean_ctor_get(v_a_4603_, 1);
lean_inc(v_snd_4605_);
lean_dec(v_a_4603_);
v___x_4606_ = lean_array_fget(v_fst_4563_, v___x_4582_);
lean_dec(v___x_4582_);
v___x_4607_ = lean_mk_empty_array_with_capacity(v_fst_4604_);
v___x_4608_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4608_, 0, v___x_4550_);
lean_ctor_set(v___x_4608_, 1, v_fst_4604_);
lean_ctor_set(v___x_4608_, 2, v___x_4551_);
v___x_4609_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg(v_fst_4563_, v___x_4608_, v___x_4607_, v___x_4550_, v_snd_4605_);
lean_dec_ref_known(v___x_4608_, 3);
if (lean_obj_tag(v___x_4609_) == 0)
{
lean_object* v_a_4610_; lean_object* v___x_4612_; uint8_t v_isShared_4613_; uint8_t v_isSharedCheck_4617_; 
lean_dec(v___x_4606_);
lean_dec(v_fst_4563_);
v_a_4610_ = lean_ctor_get(v___x_4609_, 0);
v_isSharedCheck_4617_ = !lean_is_exclusive(v___x_4609_);
if (v_isSharedCheck_4617_ == 0)
{
v___x_4612_ = v___x_4609_;
v_isShared_4613_ = v_isSharedCheck_4617_;
goto v_resetjp_4611_;
}
else
{
lean_inc(v_a_4610_);
lean_dec(v___x_4609_);
v___x_4612_ = lean_box(0);
v_isShared_4613_ = v_isSharedCheck_4617_;
goto v_resetjp_4611_;
}
v_resetjp_4611_:
{
lean_object* v___x_4615_; 
if (v_isShared_4613_ == 0)
{
v___x_4615_ = v___x_4612_;
goto v_reusejp_4614_;
}
else
{
lean_object* v_reuseFailAlloc_4616_; 
v_reuseFailAlloc_4616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4616_, 0, v_a_4610_);
v___x_4615_ = v_reuseFailAlloc_4616_;
goto v_reusejp_4614_;
}
v_reusejp_4614_:
{
return v___x_4615_;
}
}
}
else
{
lean_object* v_a_4618_; lean_object* v_fst_4619_; lean_object* v_snd_4620_; lean_object* v___x_4621_; lean_object* v___x_4622_; lean_object* v___x_4623_; 
v_a_4618_ = lean_ctor_get(v___x_4609_, 0);
lean_inc(v_a_4618_);
lean_dec_ref_known(v___x_4609_, 1);
v_fst_4619_ = lean_ctor_get(v_a_4618_, 0);
lean_inc(v_fst_4619_);
v_snd_4620_ = lean_ctor_get(v_a_4618_, 1);
lean_inc(v_snd_4620_);
lean_dec(v_a_4618_);
v___x_4621_ = lean_unsigned_to_nat(12u);
v___x_4622_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__4));
v___x_4623_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_count(v___x_4621_, v___x_4622_, v_snd_4620_);
if (lean_obj_tag(v___x_4623_) == 0)
{
lean_object* v_a_4624_; lean_object* v___x_4626_; uint8_t v_isShared_4627_; uint8_t v_isSharedCheck_4631_; 
lean_dec(v_fst_4619_);
lean_dec(v___x_4606_);
lean_dec(v_fst_4563_);
v_a_4624_ = lean_ctor_get(v___x_4623_, 0);
v_isSharedCheck_4631_ = !lean_is_exclusive(v___x_4623_);
if (v_isSharedCheck_4631_ == 0)
{
v___x_4626_ = v___x_4623_;
v_isShared_4627_ = v_isSharedCheck_4631_;
goto v_resetjp_4625_;
}
else
{
lean_inc(v_a_4624_);
lean_dec(v___x_4623_);
v___x_4626_ = lean_box(0);
v_isShared_4627_ = v_isSharedCheck_4631_;
goto v_resetjp_4625_;
}
v_resetjp_4625_:
{
lean_object* v___x_4629_; 
if (v_isShared_4627_ == 0)
{
v___x_4629_ = v___x_4626_;
goto v_reusejp_4628_;
}
else
{
lean_object* v_reuseFailAlloc_4630_; 
v_reuseFailAlloc_4630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4630_, 0, v_a_4624_);
v___x_4629_ = v_reuseFailAlloc_4630_;
goto v_reusejp_4628_;
}
v_reusejp_4628_:
{
return v___x_4629_;
}
}
}
else
{
lean_object* v_a_4632_; lean_object* v_fst_4633_; lean_object* v_snd_4634_; lean_object* v___x_4635_; lean_object* v___x_4636_; lean_object* v___x_4637_; 
v_a_4632_ = lean_ctor_get(v___x_4623_, 0);
lean_inc(v_a_4632_);
lean_dec_ref_known(v___x_4623_, 1);
v_fst_4633_ = lean_ctor_get(v_a_4632_, 0);
lean_inc_n(v_fst_4633_, 2);
v_snd_4634_ = lean_ctor_get(v_a_4632_, 1);
lean_inc(v_snd_4634_);
lean_dec(v_a_4632_);
v___x_4635_ = lean_mk_empty_array_with_capacity(v_fst_4633_);
v___x_4636_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4636_, 0, v___x_4550_);
lean_ctor_set(v___x_4636_, 1, v_fst_4633_);
lean_ctor_set(v___x_4636_, 2, v___x_4551_);
v___x_4637_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg(v_fst_4563_, v___x_4636_, v___x_4635_, v___x_4550_, v_snd_4634_);
lean_dec_ref_known(v___x_4636_, 3);
if (lean_obj_tag(v___x_4637_) == 0)
{
lean_object* v_a_4638_; lean_object* v___x_4640_; uint8_t v_isShared_4641_; uint8_t v_isSharedCheck_4645_; 
lean_dec(v_fst_4633_);
lean_dec(v_fst_4619_);
lean_dec(v___x_4606_);
lean_dec(v_fst_4563_);
v_a_4638_ = lean_ctor_get(v___x_4637_, 0);
v_isSharedCheck_4645_ = !lean_is_exclusive(v___x_4637_);
if (v_isSharedCheck_4645_ == 0)
{
v___x_4640_ = v___x_4637_;
v_isShared_4641_ = v_isSharedCheck_4645_;
goto v_resetjp_4639_;
}
else
{
lean_inc(v_a_4638_);
lean_dec(v___x_4637_);
v___x_4640_ = lean_box(0);
v_isShared_4641_ = v_isSharedCheck_4645_;
goto v_resetjp_4639_;
}
v_resetjp_4639_:
{
lean_object* v___x_4643_; 
if (v_isShared_4641_ == 0)
{
v___x_4643_ = v___x_4640_;
goto v_reusejp_4642_;
}
else
{
lean_object* v_reuseFailAlloc_4644_; 
v_reuseFailAlloc_4644_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4644_, 0, v_a_4638_);
v___x_4643_ = v_reuseFailAlloc_4644_;
goto v_reusejp_4642_;
}
v_reusejp_4642_:
{
return v___x_4643_;
}
}
}
else
{
lean_object* v_a_4646_; lean_object* v_fst_4647_; lean_object* v_snd_4648_; lean_object* v___x_4649_; lean_object* v___x_4650_; lean_object* v___x_4651_; 
v_a_4646_ = lean_ctor_get(v___x_4637_, 0);
lean_inc(v_a_4646_);
lean_dec_ref_known(v___x_4637_, 1);
v_fst_4647_ = lean_ctor_get(v_a_4646_, 0);
lean_inc(v_fst_4647_);
v_snd_4648_ = lean_ctor_get(v_a_4646_, 1);
lean_inc(v_snd_4648_);
lean_dec(v_a_4646_);
v___x_4649_ = lean_unsigned_to_nat(28u);
v___x_4650_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__18));
v___x_4651_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_count(v___x_4649_, v___x_4650_, v_snd_4648_);
if (lean_obj_tag(v___x_4651_) == 0)
{
lean_object* v_a_4652_; lean_object* v___x_4654_; uint8_t v_isShared_4655_; uint8_t v_isSharedCheck_4659_; 
lean_dec(v_fst_4647_);
lean_dec(v_fst_4633_);
lean_dec(v_fst_4619_);
lean_dec(v___x_4606_);
lean_dec(v_fst_4563_);
v_a_4652_ = lean_ctor_get(v___x_4651_, 0);
v_isSharedCheck_4659_ = !lean_is_exclusive(v___x_4651_);
if (v_isSharedCheck_4659_ == 0)
{
v___x_4654_ = v___x_4651_;
v_isShared_4655_ = v_isSharedCheck_4659_;
goto v_resetjp_4653_;
}
else
{
lean_inc(v_a_4652_);
lean_dec(v___x_4651_);
v___x_4654_ = lean_box(0);
v_isShared_4655_ = v_isSharedCheck_4659_;
goto v_resetjp_4653_;
}
v_resetjp_4653_:
{
lean_object* v___x_4657_; 
if (v_isShared_4655_ == 0)
{
v___x_4657_ = v___x_4654_;
goto v_reusejp_4656_;
}
else
{
lean_object* v_reuseFailAlloc_4658_; 
v_reuseFailAlloc_4658_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4658_, 0, v_a_4652_);
v___x_4657_ = v_reuseFailAlloc_4658_;
goto v_reusejp_4656_;
}
v_reusejp_4656_:
{
return v___x_4657_;
}
}
}
else
{
lean_object* v_a_4660_; lean_object* v_fst_4661_; lean_object* v_snd_4662_; lean_object* v___x_4663_; lean_object* v___x_4664_; lean_object* v___x_4665_; lean_object* v___x_4666_; 
v_a_4660_ = lean_ctor_get(v___x_4651_, 0);
lean_inc(v_a_4660_);
lean_dec_ref_known(v___x_4651_, 1);
v_fst_4661_ = lean_ctor_get(v_a_4660_, 0);
lean_inc(v_fst_4661_);
v_snd_4662_ = lean_ctor_get(v_a_4660_, 1);
lean_inc(v_snd_4662_);
lean_dec(v_a_4660_);
v___x_4663_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__6));
lean_inc(v_fst_4633_);
v___x_4664_ = lean_mk_array(v_fst_4633_, v___x_4663_);
v___x_4665_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4665_, 0, v___x_4550_);
lean_ctor_set(v___x_4665_, 1, v_fst_4661_);
lean_ctor_set(v___x_4665_, 2, v___x_4551_);
v___x_4666_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg(v_fst_4633_, v_fst_4563_, v___x_4665_, v___x_4664_, v___x_4550_, v_snd_4662_);
lean_dec_ref_known(v___x_4665_, 3);
lean_dec(v_fst_4633_);
if (lean_obj_tag(v___x_4666_) == 0)
{
lean_object* v_a_4667_; lean_object* v___x_4669_; uint8_t v_isShared_4670_; uint8_t v_isSharedCheck_4674_; 
lean_dec(v_fst_4647_);
lean_dec(v_fst_4619_);
lean_dec(v___x_4606_);
lean_dec(v_fst_4563_);
v_a_4667_ = lean_ctor_get(v___x_4666_, 0);
v_isSharedCheck_4674_ = !lean_is_exclusive(v___x_4666_);
if (v_isSharedCheck_4674_ == 0)
{
v___x_4669_ = v___x_4666_;
v_isShared_4670_ = v_isSharedCheck_4674_;
goto v_resetjp_4668_;
}
else
{
lean_inc(v_a_4667_);
lean_dec(v___x_4666_);
v___x_4669_ = lean_box(0);
v_isShared_4670_ = v_isSharedCheck_4674_;
goto v_resetjp_4668_;
}
v_resetjp_4668_:
{
lean_object* v___x_4672_; 
if (v_isShared_4670_ == 0)
{
v___x_4672_ = v___x_4669_;
goto v_reusejp_4671_;
}
else
{
lean_object* v_reuseFailAlloc_4673_; 
v_reuseFailAlloc_4673_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4673_, 0, v_a_4667_);
v___x_4672_ = v_reuseFailAlloc_4673_;
goto v_reusejp_4671_;
}
v_reusejp_4671_:
{
return v___x_4672_;
}
}
}
else
{
lean_object* v_a_4675_; lean_object* v_fst_4676_; lean_object* v_snd_4677_; lean_object* v___x_4679_; uint8_t v_isShared_4680_; uint8_t v_isSharedCheck_4750_; 
v_a_4675_ = lean_ctor_get(v___x_4666_, 0);
lean_inc(v_a_4675_);
lean_dec_ref_known(v___x_4666_, 1);
v_fst_4676_ = lean_ctor_get(v_a_4675_, 0);
v_snd_4677_ = lean_ctor_get(v_a_4675_, 1);
v_isSharedCheck_4750_ = !lean_is_exclusive(v_a_4675_);
if (v_isSharedCheck_4750_ == 0)
{
v___x_4679_ = v_a_4675_;
v_isShared_4680_ = v_isSharedCheck_4750_;
goto v_resetjp_4678_;
}
else
{
lean_inc(v_snd_4677_);
lean_inc(v_fst_4676_);
lean_dec(v_a_4675_);
v___x_4679_ = lean_box(0);
v_isShared_4680_ = v_isSharedCheck_4750_;
goto v_resetjp_4678_;
}
v_resetjp_4678_:
{
lean_object* v___x_4681_; lean_object* v___x_4682_; lean_object* v___x_4683_; lean_object* v___x_4685_; 
v___x_4681_ = lean_box(1);
v___x_4682_ = lean_array_get_size(v_fst_4676_);
v___x_4683_ = l_Array_toSubarray___redArg(v_fst_4676_, v___x_4550_, v___x_4682_);
if (v_isShared_4680_ == 0)
{
lean_ctor_set(v___x_4679_, 1, v___x_4683_);
lean_ctor_set(v___x_4679_, 0, v___x_4681_);
v___x_4685_ = v___x_4679_;
goto v_reusejp_4684_;
}
else
{
lean_object* v_reuseFailAlloc_4749_; 
v_reuseFailAlloc_4749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4749_, 0, v___x_4681_);
lean_ctor_set(v_reuseFailAlloc_4749_, 1, v___x_4683_);
v___x_4685_ = v_reuseFailAlloc_4749_;
goto v_reusejp_4684_;
}
v_reusejp_4684_:
{
size_t v_sz_4686_; size_t v___x_4687_; lean_object* v___x_4688_; 
v_sz_4686_ = lean_array_size(v_fst_4647_);
v___x_4687_ = ((size_t)0ULL);
v___x_4688_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__4(v_fst_4647_, v_sz_4686_, v___x_4687_, v___x_4685_, v_snd_4677_);
lean_dec(v_fst_4647_);
if (lean_obj_tag(v___x_4688_) == 0)
{
lean_object* v_a_4689_; lean_object* v___x_4691_; uint8_t v_isShared_4692_; uint8_t v_isSharedCheck_4696_; 
lean_dec(v_fst_4619_);
lean_dec(v___x_4606_);
lean_dec(v_fst_4563_);
v_a_4689_ = lean_ctor_get(v___x_4688_, 0);
v_isSharedCheck_4696_ = !lean_is_exclusive(v___x_4688_);
if (v_isSharedCheck_4696_ == 0)
{
v___x_4691_ = v___x_4688_;
v_isShared_4692_ = v_isSharedCheck_4696_;
goto v_resetjp_4690_;
}
else
{
lean_inc(v_a_4689_);
lean_dec(v___x_4688_);
v___x_4691_ = lean_box(0);
v_isShared_4692_ = v_isSharedCheck_4696_;
goto v_resetjp_4690_;
}
v_resetjp_4690_:
{
lean_object* v___x_4694_; 
if (v_isShared_4692_ == 0)
{
v___x_4694_ = v___x_4691_;
goto v_reusejp_4693_;
}
else
{
lean_object* v_reuseFailAlloc_4695_; 
v_reuseFailAlloc_4695_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4695_, 0, v_a_4689_);
v___x_4694_ = v_reuseFailAlloc_4695_;
goto v_reusejp_4693_;
}
v_reusejp_4693_:
{
return v___x_4694_;
}
}
}
else
{
lean_object* v_a_4697_; lean_object* v_fst_4698_; lean_object* v_snd_4699_; lean_object* v___x_4700_; lean_object* v___x_4701_; lean_object* v___x_4702_; 
v_a_4697_ = lean_ctor_get(v___x_4688_, 0);
lean_inc(v_a_4697_);
lean_dec_ref_known(v___x_4688_, 1);
v_fst_4698_ = lean_ctor_get(v_a_4697_, 0);
lean_inc(v_fst_4698_);
v_snd_4699_ = lean_ctor_get(v_a_4697_, 1);
lean_inc(v_snd_4699_);
lean_dec(v_a_4697_);
v___x_4700_ = lean_unsigned_to_nat(36u);
v___x_4701_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__7));
v___x_4702_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_count(v___x_4700_, v___x_4701_, v_snd_4699_);
if (lean_obj_tag(v___x_4702_) == 0)
{
lean_object* v_a_4703_; lean_object* v___x_4705_; uint8_t v_isShared_4706_; uint8_t v_isSharedCheck_4710_; 
lean_dec(v_fst_4698_);
lean_dec(v_fst_4619_);
lean_dec(v___x_4606_);
lean_dec(v_fst_4563_);
v_a_4703_ = lean_ctor_get(v___x_4702_, 0);
v_isSharedCheck_4710_ = !lean_is_exclusive(v___x_4702_);
if (v_isSharedCheck_4710_ == 0)
{
v___x_4705_ = v___x_4702_;
v_isShared_4706_ = v_isSharedCheck_4710_;
goto v_resetjp_4704_;
}
else
{
lean_inc(v_a_4703_);
lean_dec(v___x_4702_);
v___x_4705_ = lean_box(0);
v_isShared_4706_ = v_isSharedCheck_4710_;
goto v_resetjp_4704_;
}
v_resetjp_4704_:
{
lean_object* v___x_4708_; 
if (v_isShared_4706_ == 0)
{
v___x_4708_ = v___x_4705_;
goto v_reusejp_4707_;
}
else
{
lean_object* v_reuseFailAlloc_4709_; 
v_reuseFailAlloc_4709_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4709_, 0, v_a_4703_);
v___x_4708_ = v_reuseFailAlloc_4709_;
goto v_reusejp_4707_;
}
v_reusejp_4707_:
{
return v___x_4708_;
}
}
}
else
{
lean_object* v_a_4711_; lean_object* v_fst_4712_; lean_object* v_snd_4713_; lean_object* v___x_4714_; lean_object* v___x_4715_; 
v_a_4711_ = lean_ctor_get(v___x_4702_, 0);
lean_inc(v_a_4711_);
lean_dec_ref_known(v___x_4702_, 1);
v_fst_4712_ = lean_ctor_get(v_a_4711_, 0);
lean_inc(v_fst_4712_);
v_snd_4713_ = lean_ctor_get(v_a_4711_, 1);
lean_inc(v_snd_4713_);
lean_dec(v_a_4711_);
v___x_4714_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4714_, 0, v___x_4550_);
lean_ctor_set(v___x_4714_, 1, v_fst_4712_);
lean_ctor_set(v___x_4714_, 2, v___x_4551_);
v___x_4715_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg(v_fst_4563_, v___x_4714_, v___x_4681_, v___x_4550_, v_snd_4713_);
lean_dec_ref_known(v___x_4714_, 3);
lean_dec(v_fst_4563_);
if (lean_obj_tag(v___x_4715_) == 0)
{
lean_object* v_a_4716_; lean_object* v___x_4718_; uint8_t v_isShared_4719_; uint8_t v_isSharedCheck_4723_; 
lean_dec(v_fst_4698_);
lean_dec(v_fst_4619_);
lean_dec(v___x_4606_);
v_a_4716_ = lean_ctor_get(v___x_4715_, 0);
v_isSharedCheck_4723_ = !lean_is_exclusive(v___x_4715_);
if (v_isSharedCheck_4723_ == 0)
{
v___x_4718_ = v___x_4715_;
v_isShared_4719_ = v_isSharedCheck_4723_;
goto v_resetjp_4717_;
}
else
{
lean_inc(v_a_4716_);
lean_dec(v___x_4715_);
v___x_4718_ = lean_box(0);
v_isShared_4719_ = v_isSharedCheck_4723_;
goto v_resetjp_4717_;
}
v_resetjp_4717_:
{
lean_object* v___x_4721_; 
if (v_isShared_4719_ == 0)
{
v___x_4721_ = v___x_4718_;
goto v_reusejp_4720_;
}
else
{
lean_object* v_reuseFailAlloc_4722_; 
v_reuseFailAlloc_4722_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4722_, 0, v_a_4716_);
v___x_4721_ = v_reuseFailAlloc_4722_;
goto v_reusejp_4720_;
}
v_reusejp_4720_:
{
return v___x_4721_;
}
}
}
else
{
lean_object* v_a_4724_; lean_object* v___x_4726_; uint8_t v_isShared_4727_; uint8_t v_isSharedCheck_4748_; 
v_a_4724_ = lean_ctor_get(v___x_4715_, 0);
v_isSharedCheck_4748_ = !lean_is_exclusive(v___x_4715_);
if (v_isSharedCheck_4748_ == 0)
{
v___x_4726_ = v___x_4715_;
v_isShared_4727_ = v_isSharedCheck_4748_;
goto v_resetjp_4725_;
}
else
{
lean_inc(v_a_4724_);
lean_dec(v___x_4715_);
v___x_4726_ = lean_box(0);
v_isShared_4727_ = v_isSharedCheck_4748_;
goto v_resetjp_4725_;
}
v_resetjp_4725_:
{
lean_object* v_snd_4728_; lean_object* v_fst_4729_; lean_object* v_pos_4730_; lean_object* v___x_4731_; uint8_t v___x_4732_; 
v_snd_4728_ = lean_ctor_get(v_a_4724_, 1);
lean_inc(v_snd_4728_);
v_fst_4729_ = lean_ctor_get(v_a_4724_, 0);
lean_inc(v_fst_4729_);
lean_dec(v_a_4724_);
v_pos_4730_ = lean_ctor_get(v_snd_4728_, 1);
v___x_4731_ = lean_byte_array_size(v_body_4533_);
v___x_4732_ = lean_nat_dec_eq(v_pos_4730_, v___x_4731_);
if (v___x_4732_ == 0)
{
lean_object* v___x_4733_; 
lean_dec(v_fst_4729_);
lean_dec(v_snd_4728_);
lean_del_object(v___x_4726_);
lean_dec(v_fst_4698_);
lean_dec(v_fst_4619_);
lean_dec(v___x_4606_);
v___x_4733_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__10));
return v___x_4733_;
}
else
{
lean_object* v_fst_4734_; lean_object* v___x_4736_; uint8_t v_isShared_4737_; uint8_t v_isSharedCheck_4746_; 
v_fst_4734_ = lean_ctor_get(v_fst_4698_, 0);
v_isSharedCheck_4746_ = !lean_is_exclusive(v_fst_4698_);
if (v_isSharedCheck_4746_ == 0)
{
lean_object* v_unused_4747_; 
v_unused_4747_ = lean_ctor_get(v_fst_4698_, 1);
lean_dec(v_unused_4747_);
v___x_4736_ = v_fst_4698_;
v_isShared_4737_ = v_isSharedCheck_4746_;
goto v_resetjp_4735_;
}
else
{
lean_inc(v_fst_4734_);
lean_dec(v_fst_4698_);
v___x_4736_ = lean_box(0);
v_isShared_4737_ = v_isSharedCheck_4746_;
goto v_resetjp_4735_;
}
v_resetjp_4735_:
{
lean_object* v___x_4738_; lean_object* v___x_4739_; lean_object* v___x_4741_; 
v___x_4738_ = l_String_toName(v___x_4606_);
v___x_4739_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4739_, 0, v___x_4738_);
lean_ctor_set(v___x_4739_, 1, v_fst_4619_);
lean_ctor_set(v___x_4739_, 2, v_fst_4734_);
lean_ctor_set(v___x_4739_, 3, v_fst_4729_);
if (v_isShared_4737_ == 0)
{
lean_ctor_set(v___x_4736_, 1, v_snd_4728_);
lean_ctor_set(v___x_4736_, 0, v___x_4739_);
v___x_4741_ = v___x_4736_;
goto v_reusejp_4740_;
}
else
{
lean_object* v_reuseFailAlloc_4745_; 
v_reuseFailAlloc_4745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4745_, 0, v___x_4739_);
lean_ctor_set(v_reuseFailAlloc_4745_, 1, v_snd_4728_);
v___x_4741_ = v_reuseFailAlloc_4745_;
goto v_reusejp_4740_;
}
v_reusejp_4740_:
{
lean_object* v___x_4743_; 
if (v_isShared_4727_ == 0)
{
lean_ctor_set(v___x_4726_, 0, v___x_4741_);
v___x_4743_ = v___x_4726_;
goto v_reusejp_4742_;
}
else
{
lean_object* v_reuseFailAlloc_4744_; 
v_reuseFailAlloc_4744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4744_, 0, v___x_4741_);
v___x_4743_ = v_reuseFailAlloc_4744_;
goto v_reusejp_4742_;
}
v_reusejp_4742_:
{
return v___x_4743_;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___boxed(lean_object* v_body_4752_, lean_object* v_a_4753_){
_start:
{
lean_object* v_res_4754_; 
v_res_4754_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go(v_body_4752_, v_a_4753_);
lean_dec_ref(v_body_4752_);
return v_res_4754_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0(lean_object* v_range_4755_, lean_object* v_b_4756_, lean_object* v_i_4757_, lean_object* v_hs_4758_, lean_object* v_hl_4759_, lean_object* v___y_4760_){
_start:
{
lean_object* v___x_4761_; 
v___x_4761_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg(v_range_4755_, v_b_4756_, v_i_4757_, v___y_4760_);
return v___x_4761_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___boxed(lean_object* v_range_4762_, lean_object* v_b_4763_, lean_object* v_i_4764_, lean_object* v_hs_4765_, lean_object* v_hl_4766_, lean_object* v___y_4767_){
_start:
{
lean_object* v_res_4768_; 
v_res_4768_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0(v_range_4762_, v_b_4763_, v_i_4764_, v_hs_4765_, v_hl_4766_, v___y_4767_);
lean_dec_ref(v_range_4762_);
return v_res_4768_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1(lean_object* v_fst_4769_, lean_object* v_range_4770_, lean_object* v_b_4771_, lean_object* v_i_4772_, lean_object* v_hs_4773_, lean_object* v_hl_4774_, lean_object* v___y_4775_){
_start:
{
lean_object* v___x_4776_; 
v___x_4776_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg(v_fst_4769_, v_range_4770_, v_b_4771_, v_i_4772_, v___y_4775_);
return v___x_4776_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___boxed(lean_object* v_fst_4777_, lean_object* v_range_4778_, lean_object* v_b_4779_, lean_object* v_i_4780_, lean_object* v_hs_4781_, lean_object* v_hl_4782_, lean_object* v___y_4783_){
_start:
{
lean_object* v_res_4784_; 
v_res_4784_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1(v_fst_4777_, v_range_4778_, v_b_4779_, v_i_4780_, v_hs_4781_, v_hl_4782_, v___y_4783_);
lean_dec(v_i_4780_);
lean_dec_ref(v_range_4778_);
lean_dec_ref(v_fst_4777_);
return v_res_4784_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2(lean_object* v_fst_4785_, lean_object* v_range_4786_, lean_object* v_b_4787_, lean_object* v_i_4788_, lean_object* v_hs_4789_, lean_object* v_hl_4790_, lean_object* v___y_4791_){
_start:
{
lean_object* v___x_4792_; 
v___x_4792_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg(v_fst_4785_, v_range_4786_, v_b_4787_, v_i_4788_, v___y_4791_);
return v___x_4792_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___boxed(lean_object* v_fst_4793_, lean_object* v_range_4794_, lean_object* v_b_4795_, lean_object* v_i_4796_, lean_object* v_hs_4797_, lean_object* v_hl_4798_, lean_object* v___y_4799_){
_start:
{
lean_object* v_res_4800_; 
v_res_4800_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2(v_fst_4793_, v_range_4794_, v_b_4795_, v_i_4796_, v_hs_4797_, v_hl_4798_, v___y_4799_);
lean_dec_ref(v_range_4794_);
lean_dec_ref(v_fst_4793_);
return v_res_4800_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3(lean_object* v_fst_4801_, lean_object* v_fst_4802_, lean_object* v_range_4803_, lean_object* v_b_4804_, lean_object* v_i_4805_, lean_object* v_hs_4806_, lean_object* v_hl_4807_, lean_object* v___y_4808_){
_start:
{
lean_object* v___x_4809_; 
v___x_4809_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg(v_fst_4801_, v_fst_4802_, v_range_4803_, v_b_4804_, v_i_4805_, v___y_4808_);
return v___x_4809_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___boxed(lean_object* v_fst_4810_, lean_object* v_fst_4811_, lean_object* v_range_4812_, lean_object* v_b_4813_, lean_object* v_i_4814_, lean_object* v_hs_4815_, lean_object* v_hl_4816_, lean_object* v___y_4817_){
_start:
{
lean_object* v_res_4818_; 
v_res_4818_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3(v_fst_4810_, v_fst_4811_, v_range_4812_, v_b_4813_, v_i_4814_, v_hs_4815_, v_hl_4816_, v___y_4817_);
lean_dec(v_i_4814_);
lean_dec_ref(v_range_4812_);
lean_dec_ref(v_fst_4811_);
lean_dec(v_fst_4810_);
return v_res_4818_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5(lean_object* v_fst_4819_, lean_object* v_range_4820_, lean_object* v_b_4821_, lean_object* v_i_4822_, lean_object* v_hs_4823_, lean_object* v_hl_4824_, lean_object* v___y_4825_){
_start:
{
lean_object* v___x_4826_; 
v___x_4826_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg(v_fst_4819_, v_range_4820_, v_b_4821_, v_i_4822_, v___y_4825_);
return v___x_4826_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___boxed(lean_object* v_fst_4827_, lean_object* v_range_4828_, lean_object* v_b_4829_, lean_object* v_i_4830_, lean_object* v_hs_4831_, lean_object* v_hl_4832_, lean_object* v___y_4833_){
_start:
{
lean_object* v_res_4834_; 
v_res_4834_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5(v_fst_4827_, v_range_4828_, v_b_4829_, v_i_4830_, v_hs_4831_, v_hl_4832_, v___y_4833_);
lean_dec(v_i_4830_);
lean_dec_ref(v_range_4828_);
lean_dec_ref(v_fst_4827_);
return v_res_4834_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1_spec__1(lean_object* v_fst_4835_, lean_object* v_range_4836_, lean_object* v_b_4837_, lean_object* v_i_4838_, lean_object* v_hs_4839_, lean_object* v_hl_4840_, lean_object* v___y_4841_){
_start:
{
lean_object* v___x_4842_; 
v___x_4842_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1_spec__1___redArg(v_fst_4835_, v_range_4836_, v_b_4837_, v_i_4838_, v___y_4841_);
return v___x_4842_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1_spec__1___boxed(lean_object* v_fst_4843_, lean_object* v_range_4844_, lean_object* v_b_4845_, lean_object* v_i_4846_, lean_object* v_hs_4847_, lean_object* v_hl_4848_, lean_object* v___y_4849_){
_start:
{
lean_object* v_res_4850_; 
v_res_4850_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1_spec__1(v_fst_4843_, v_range_4844_, v_b_4845_, v_i_4846_, v_hs_4847_, v_hl_4848_, v___y_4849_);
lean_dec_ref(v_range_4844_);
lean_dec_ref(v_fst_4843_);
return v_res_4850_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4(lean_object* v_fst_4851_, lean_object* v_fst_4852_, lean_object* v_range_4853_, lean_object* v_b_4854_, lean_object* v_i_4855_, lean_object* v_hs_4856_, lean_object* v_hl_4857_, lean_object* v___y_4858_){
_start:
{
lean_object* v___x_4859_; 
v___x_4859_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___redArg(v_fst_4851_, v_fst_4852_, v_range_4853_, v_b_4854_, v_i_4855_, v___y_4858_);
return v___x_4859_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4___boxed(lean_object* v_fst_4860_, lean_object* v_fst_4861_, lean_object* v_range_4862_, lean_object* v_b_4863_, lean_object* v_i_4864_, lean_object* v_hs_4865_, lean_object* v_hl_4866_, lean_object* v___y_4867_){
_start:
{
lean_object* v_res_4868_; 
v_res_4868_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3_spec__4(v_fst_4860_, v_fst_4861_, v_range_4862_, v_b_4863_, v_i_4864_, v_hs_4865_, v_hl_4866_, v___y_4867_);
lean_dec_ref(v_range_4862_);
lean_dec_ref(v_fst_4861_);
lean_dec(v_fst_4860_);
return v_res_4868_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5_spec__7(lean_object* v_fst_4869_, lean_object* v_range_4870_, lean_object* v_b_4871_, lean_object* v_i_4872_, lean_object* v_hs_4873_, lean_object* v_hl_4874_, lean_object* v___y_4875_){
_start:
{
lean_object* v___x_4876_; 
v___x_4876_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5_spec__7___redArg(v_fst_4869_, v_range_4870_, v_b_4871_, v_i_4872_, v___y_4875_);
return v___x_4876_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5_spec__7___boxed(lean_object* v_fst_4877_, lean_object* v_range_4878_, lean_object* v_b_4879_, lean_object* v_i_4880_, lean_object* v_hs_4881_, lean_object* v_hl_4882_, lean_object* v___y_4883_){
_start:
{
lean_object* v_res_4884_; 
v_res_4884_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5_spec__7(v_fst_4877_, v_range_4878_, v_b_4879_, v_i_4880_, v_hs_4881_, v_hl_4882_, v___y_4883_);
lean_dec_ref(v_range_4878_);
lean_dec_ref(v_fst_4877_);
return v_res_4884_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_decodeBody(lean_object* v_body_4885_){
_start:
{
lean_object* v___x_4886_; lean_object* v___x_4887_; lean_object* v___x_4888_; 
v___x_4886_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_body_4885_);
v___x_4887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4887_, 0, v_body_4885_);
lean_ctor_set(v___x_4887_, 1, v___x_4886_);
v___x_4888_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go(v_body_4885_, v___x_4887_);
lean_dec_ref(v_body_4885_);
if (lean_obj_tag(v___x_4888_) == 0)
{
lean_object* v_a_4889_; lean_object* v___x_4891_; uint8_t v_isShared_4892_; uint8_t v_isSharedCheck_4896_; 
v_a_4889_ = lean_ctor_get(v___x_4888_, 0);
v_isSharedCheck_4896_ = !lean_is_exclusive(v___x_4888_);
if (v_isSharedCheck_4896_ == 0)
{
v___x_4891_ = v___x_4888_;
v_isShared_4892_ = v_isSharedCheck_4896_;
goto v_resetjp_4890_;
}
else
{
lean_inc(v_a_4889_);
lean_dec(v___x_4888_);
v___x_4891_ = lean_box(0);
v_isShared_4892_ = v_isSharedCheck_4896_;
goto v_resetjp_4890_;
}
v_resetjp_4890_:
{
lean_object* v___x_4894_; 
if (v_isShared_4892_ == 0)
{
v___x_4894_ = v___x_4891_;
goto v_reusejp_4893_;
}
else
{
lean_object* v_reuseFailAlloc_4895_; 
v_reuseFailAlloc_4895_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4895_, 0, v_a_4889_);
v___x_4894_ = v_reuseFailAlloc_4895_;
goto v_reusejp_4893_;
}
v_reusejp_4893_:
{
return v___x_4894_;
}
}
}
else
{
lean_object* v_a_4897_; lean_object* v___x_4899_; uint8_t v_isShared_4900_; uint8_t v_isSharedCheck_4905_; 
v_a_4897_ = lean_ctor_get(v___x_4888_, 0);
v_isSharedCheck_4905_ = !lean_is_exclusive(v___x_4888_);
if (v_isSharedCheck_4905_ == 0)
{
v___x_4899_ = v___x_4888_;
v_isShared_4900_ = v_isSharedCheck_4905_;
goto v_resetjp_4898_;
}
else
{
lean_inc(v_a_4897_);
lean_dec(v___x_4888_);
v___x_4899_ = lean_box(0);
v_isShared_4900_ = v_isSharedCheck_4905_;
goto v_resetjp_4898_;
}
v_resetjp_4898_:
{
lean_object* v_fst_4901_; lean_object* v___x_4903_; 
v_fst_4901_ = lean_ctor_get(v_a_4897_, 0);
lean_inc(v_fst_4901_);
lean_dec(v_a_4897_);
if (v_isShared_4900_ == 0)
{
lean_ctor_set(v___x_4899_, 0, v_fst_4901_);
v___x_4903_ = v___x_4899_;
goto v_reusejp_4902_;
}
else
{
lean_object* v_reuseFailAlloc_4904_; 
v_reuseFailAlloc_4904_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4904_, 0, v_fst_4901_);
v___x_4903_ = v_reuseFailAlloc_4904_;
goto v_reusejp_4902_;
}
v_reusejp_4902_:
{
return v___x_4903_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_decode(lean_object* v_b_4910_){
_start:
{
lean_object* v___x_4911_; 
v___x_4911_ = l_Lean_Server_Ilean_decodeHeader(v_b_4910_);
if (lean_obj_tag(v___x_4911_) == 0)
{
lean_object* v_a_4912_; lean_object* v___x_4914_; uint8_t v_isShared_4915_; uint8_t v_isSharedCheck_4919_; 
v_a_4912_ = lean_ctor_get(v___x_4911_, 0);
v_isSharedCheck_4919_ = !lean_is_exclusive(v___x_4911_);
if (v_isSharedCheck_4919_ == 0)
{
v___x_4914_ = v___x_4911_;
v_isShared_4915_ = v_isSharedCheck_4919_;
goto v_resetjp_4913_;
}
else
{
lean_inc(v_a_4912_);
lean_dec(v___x_4911_);
v___x_4914_ = lean_box(0);
v_isShared_4915_ = v_isSharedCheck_4919_;
goto v_resetjp_4913_;
}
v_resetjp_4913_:
{
lean_object* v___x_4917_; 
if (v_isShared_4915_ == 0)
{
v___x_4917_ = v___x_4914_;
goto v_reusejp_4916_;
}
else
{
lean_object* v_reuseFailAlloc_4918_; 
v_reuseFailAlloc_4918_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4918_, 0, v_a_4912_);
v___x_4917_ = v_reuseFailAlloc_4918_;
goto v_reusejp_4916_;
}
v_reusejp_4916_:
{
return v___x_4917_;
}
}
}
else
{
lean_object* v_a_4920_; uint64_t v_contentHash_4921_; uint64_t v_bodySize_4922_; lean_object* v___x_4923_; uint64_t v___x_4924_; uint64_t v___x_4925_; uint64_t v___x_4926_; uint8_t v___x_4927_; 
v_a_4920_ = lean_ctor_get(v___x_4911_, 0);
lean_inc(v_a_4920_);
lean_dec_ref_known(v___x_4911_, 1);
v_contentHash_4921_ = lean_ctor_get_uint64(v_a_4920_, 0);
v_bodySize_4922_ = lean_ctor_get_uint64(v_a_4920_, 8);
v___x_4923_ = lean_byte_array_size(v_b_4910_);
v___x_4924_ = lean_uint64_of_nat(v___x_4923_);
v___x_4925_ = 32ULL;
v___x_4926_ = lean_uint64_add(v___x_4925_, v_bodySize_4922_);
v___x_4927_ = lean_uint64_dec_eq(v___x_4924_, v___x_4926_);
if (v___x_4927_ == 0)
{
lean_object* v___x_4928_; 
lean_dec(v_a_4920_);
v___x_4928_ = ((lean_object*)(l_Lean_Server_Ilean_decode___closed__0));
return v___x_4928_;
}
else
{
lean_object* v___x_4929_; lean_object* v___x_4930_; uint64_t v___x_4931_; uint8_t v___x_4932_; 
v___x_4929_ = lean_unsigned_to_nat(32u);
v___x_4930_ = l_ByteArray_extract(v_b_4910_, v___x_4929_, v___x_4923_);
v___x_4931_ = lean_byte_array_hash(v___x_4930_);
v___x_4932_ = lean_uint64_dec_eq(v___x_4931_, v_contentHash_4921_);
if (v___x_4932_ == 0)
{
lean_object* v___x_4933_; 
lean_dec_ref(v___x_4930_);
lean_dec(v_a_4920_);
v___x_4933_ = ((lean_object*)(l_Lean_Server_Ilean_decode___closed__1));
return v___x_4933_;
}
else
{
lean_object* v___x_4934_; 
v___x_4934_ = l_Lean_Server_Ilean_decodeBody(v___x_4930_);
if (lean_obj_tag(v___x_4934_) == 0)
{
lean_object* v_a_4935_; lean_object* v___x_4937_; uint8_t v_isShared_4938_; uint8_t v_isSharedCheck_4942_; 
lean_dec(v_a_4920_);
v_a_4935_ = lean_ctor_get(v___x_4934_, 0);
v_isSharedCheck_4942_ = !lean_is_exclusive(v___x_4934_);
if (v_isSharedCheck_4942_ == 0)
{
v___x_4937_ = v___x_4934_;
v_isShared_4938_ = v_isSharedCheck_4942_;
goto v_resetjp_4936_;
}
else
{
lean_inc(v_a_4935_);
lean_dec(v___x_4934_);
v___x_4937_ = lean_box(0);
v_isShared_4938_ = v_isSharedCheck_4942_;
goto v_resetjp_4936_;
}
v_resetjp_4936_:
{
lean_object* v___x_4940_; 
if (v_isShared_4938_ == 0)
{
v___x_4940_ = v___x_4937_;
goto v_reusejp_4939_;
}
else
{
lean_object* v_reuseFailAlloc_4941_; 
v_reuseFailAlloc_4941_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4941_, 0, v_a_4935_);
v___x_4940_ = v_reuseFailAlloc_4941_;
goto v_reusejp_4939_;
}
v_reusejp_4939_:
{
return v___x_4940_;
}
}
}
else
{
lean_object* v_a_4943_; lean_object* v___x_4945_; uint8_t v_isShared_4946_; uint8_t v_isSharedCheck_4951_; 
v_a_4943_ = lean_ctor_get(v___x_4934_, 0);
v_isSharedCheck_4951_ = !lean_is_exclusive(v___x_4934_);
if (v_isSharedCheck_4951_ == 0)
{
v___x_4945_ = v___x_4934_;
v_isShared_4946_ = v_isSharedCheck_4951_;
goto v_resetjp_4944_;
}
else
{
lean_inc(v_a_4943_);
lean_dec(v___x_4934_);
v___x_4945_ = lean_box(0);
v_isShared_4946_ = v_isSharedCheck_4951_;
goto v_resetjp_4944_;
}
v_resetjp_4944_:
{
lean_object* v___x_4947_; lean_object* v___x_4949_; 
v___x_4947_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4947_, 0, v_a_4920_);
lean_ctor_set(v___x_4947_, 1, v_a_4943_);
if (v_isShared_4946_ == 0)
{
lean_ctor_set(v___x_4945_, 0, v___x_4947_);
v___x_4949_ = v___x_4945_;
goto v_reusejp_4948_;
}
else
{
lean_object* v_reuseFailAlloc_4950_; 
v_reuseFailAlloc_4950_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4950_, 0, v___x_4947_);
v___x_4949_ = v_reuseFailAlloc_4950_;
goto v_reusejp_4948_;
}
v_reusejp_4948_:
{
return v___x_4949_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_decode___boxed(lean_object* v_b_4952_){
_start:
{
lean_object* v_res_4953_; 
v_res_4953_ = l_Lean_Server_Ilean_decode(v_b_4952_);
lean_dec_ref(v_b_4952_);
return v_res_4953_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_readHeader(lean_object* v_path_4954_){
_start:
{
uint8_t v___x_4956_; lean_object* v___x_4957_; 
v___x_4956_ = 0;
v___x_4957_ = lean_io_prim_handle_mk(v_path_4954_, v___x_4956_);
if (lean_obj_tag(v___x_4957_) == 0)
{
lean_object* v_a_4958_; size_t v___x_4959_; lean_object* v___x_4960_; 
v_a_4958_ = lean_ctor_get(v___x_4957_, 0);
lean_inc(v_a_4958_);
lean_dec_ref_known(v___x_4957_, 1);
v___x_4959_ = ((size_t)32ULL);
v___x_4960_ = lean_io_prim_handle_read(v_a_4958_, v___x_4959_);
lean_dec(v_a_4958_);
if (lean_obj_tag(v___x_4960_) == 0)
{
lean_object* v_a_4961_; lean_object* v___x_4963_; uint8_t v_isShared_4964_; uint8_t v_isSharedCheck_4969_; 
v_a_4961_ = lean_ctor_get(v___x_4960_, 0);
v_isSharedCheck_4969_ = !lean_is_exclusive(v___x_4960_);
if (v_isSharedCheck_4969_ == 0)
{
v___x_4963_ = v___x_4960_;
v_isShared_4964_ = v_isSharedCheck_4969_;
goto v_resetjp_4962_;
}
else
{
lean_inc(v_a_4961_);
lean_dec(v___x_4960_);
v___x_4963_ = lean_box(0);
v_isShared_4964_ = v_isSharedCheck_4969_;
goto v_resetjp_4962_;
}
v_resetjp_4962_:
{
lean_object* v___x_4965_; lean_object* v___x_4967_; 
v___x_4965_ = l_Lean_Server_Ilean_decodeHeader(v_a_4961_);
lean_dec(v_a_4961_);
if (v_isShared_4964_ == 0)
{
lean_ctor_set(v___x_4963_, 0, v___x_4965_);
v___x_4967_ = v___x_4963_;
goto v_reusejp_4966_;
}
else
{
lean_object* v_reuseFailAlloc_4968_; 
v_reuseFailAlloc_4968_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4968_, 0, v___x_4965_);
v___x_4967_ = v_reuseFailAlloc_4968_;
goto v_reusejp_4966_;
}
v_reusejp_4966_:
{
return v___x_4967_;
}
}
}
else
{
lean_object* v_a_4970_; lean_object* v___x_4972_; uint8_t v_isShared_4973_; uint8_t v_isSharedCheck_4977_; 
v_a_4970_ = lean_ctor_get(v___x_4960_, 0);
v_isSharedCheck_4977_ = !lean_is_exclusive(v___x_4960_);
if (v_isSharedCheck_4977_ == 0)
{
v___x_4972_ = v___x_4960_;
v_isShared_4973_ = v_isSharedCheck_4977_;
goto v_resetjp_4971_;
}
else
{
lean_inc(v_a_4970_);
lean_dec(v___x_4960_);
v___x_4972_ = lean_box(0);
v_isShared_4973_ = v_isSharedCheck_4977_;
goto v_resetjp_4971_;
}
v_resetjp_4971_:
{
lean_object* v___x_4975_; 
if (v_isShared_4973_ == 0)
{
v___x_4975_ = v___x_4972_;
goto v_reusejp_4974_;
}
else
{
lean_object* v_reuseFailAlloc_4976_; 
v_reuseFailAlloc_4976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4976_, 0, v_a_4970_);
v___x_4975_ = v_reuseFailAlloc_4976_;
goto v_reusejp_4974_;
}
v_reusejp_4974_:
{
return v___x_4975_;
}
}
}
}
else
{
lean_object* v_a_4978_; lean_object* v___x_4980_; uint8_t v_isShared_4981_; uint8_t v_isSharedCheck_4985_; 
v_a_4978_ = lean_ctor_get(v___x_4957_, 0);
v_isSharedCheck_4985_ = !lean_is_exclusive(v___x_4957_);
if (v_isSharedCheck_4985_ == 0)
{
v___x_4980_ = v___x_4957_;
v_isShared_4981_ = v_isSharedCheck_4985_;
goto v_resetjp_4979_;
}
else
{
lean_inc(v_a_4978_);
lean_dec(v___x_4957_);
v___x_4980_ = lean_box(0);
v_isShared_4981_ = v_isSharedCheck_4985_;
goto v_resetjp_4979_;
}
v_resetjp_4979_:
{
lean_object* v___x_4983_; 
if (v_isShared_4981_ == 0)
{
v___x_4983_ = v___x_4980_;
goto v_reusejp_4982_;
}
else
{
lean_object* v_reuseFailAlloc_4984_; 
v_reuseFailAlloc_4984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4984_, 0, v_a_4978_);
v___x_4983_ = v_reuseFailAlloc_4984_;
goto v_reusejp_4982_;
}
v_reusejp_4982_:
{
return v___x_4983_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_readHeader___boxed(lean_object* v_path_4986_, lean_object* v_a_4987_){
_start:
{
lean_object* v_res_4988_; 
v_res_4988_ = l_Lean_Server_Ilean_readHeader(v_path_4986_);
lean_dec_ref(v_path_4986_);
return v_res_4988_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_read(lean_object* v_path_4989_){
_start:
{
lean_object* v___x_4991_; 
v___x_4991_ = l_IO_FS_readBinFile(v_path_4989_);
if (lean_obj_tag(v___x_4991_) == 0)
{
lean_object* v_a_4992_; lean_object* v___x_4994_; uint8_t v_isShared_4995_; uint8_t v_isSharedCheck_5000_; 
v_a_4992_ = lean_ctor_get(v___x_4991_, 0);
v_isSharedCheck_5000_ = !lean_is_exclusive(v___x_4991_);
if (v_isSharedCheck_5000_ == 0)
{
v___x_4994_ = v___x_4991_;
v_isShared_4995_ = v_isSharedCheck_5000_;
goto v_resetjp_4993_;
}
else
{
lean_inc(v_a_4992_);
lean_dec(v___x_4991_);
v___x_4994_ = lean_box(0);
v_isShared_4995_ = v_isSharedCheck_5000_;
goto v_resetjp_4993_;
}
v_resetjp_4993_:
{
lean_object* v___x_4996_; lean_object* v___x_4998_; 
v___x_4996_ = l_Lean_Server_Ilean_decode(v_a_4992_);
lean_dec(v_a_4992_);
if (v_isShared_4995_ == 0)
{
lean_ctor_set(v___x_4994_, 0, v___x_4996_);
v___x_4998_ = v___x_4994_;
goto v_reusejp_4997_;
}
else
{
lean_object* v_reuseFailAlloc_4999_; 
v_reuseFailAlloc_4999_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4999_, 0, v___x_4996_);
v___x_4998_ = v_reuseFailAlloc_4999_;
goto v_reusejp_4997_;
}
v_reusejp_4997_:
{
return v___x_4998_;
}
}
}
else
{
lean_object* v_a_5001_; lean_object* v___x_5003_; uint8_t v_isShared_5004_; uint8_t v_isSharedCheck_5008_; 
v_a_5001_ = lean_ctor_get(v___x_4991_, 0);
v_isSharedCheck_5008_ = !lean_is_exclusive(v___x_4991_);
if (v_isSharedCheck_5008_ == 0)
{
v___x_5003_ = v___x_4991_;
v_isShared_5004_ = v_isSharedCheck_5008_;
goto v_resetjp_5002_;
}
else
{
lean_inc(v_a_5001_);
lean_dec(v___x_4991_);
v___x_5003_ = lean_box(0);
v_isShared_5004_ = v_isSharedCheck_5008_;
goto v_resetjp_5002_;
}
v_resetjp_5002_:
{
lean_object* v___x_5006_; 
if (v_isShared_5004_ == 0)
{
v___x_5006_ = v___x_5003_;
goto v_reusejp_5005_;
}
else
{
lean_object* v_reuseFailAlloc_5007_; 
v_reuseFailAlloc_5007_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5007_, 0, v_a_5001_);
v___x_5006_ = v_reuseFailAlloc_5007_;
goto v_reusejp_5005_;
}
v_reusejp_5005_:
{
return v___x_5006_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_read___boxed(lean_object* v_path_5009_, lean_object* v_a_5010_){
_start:
{
lean_object* v_res_5011_; 
v_res_5011_ = l_Lean_Server_Ilean_read(v_path_5009_);
lean_dec_ref(v_path_5009_);
return v_res_5011_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_write(lean_object* v_path_5013_, lean_object* v_ilean_5014_){
_start:
{
uint32_t v___x_5016_; lean_object* v___x_5017_; lean_object* v___x_5018_; lean_object* v___x_5019_; lean_object* v___x_5020_; lean_object* v___x_5021_; lean_object* v_a_5023_; lean_object* v___x_5041_; lean_object* v___x_5042_; 
v___x_5016_ = lean_io_process_get_pid();
v___x_5017_ = ((lean_object*)(l_Lean_Server_Ilean_write___closed__0));
v___x_5018_ = lean_uint32_to_nat(v___x_5016_);
v___x_5019_ = l_Nat_reprFast(v___x_5018_);
v___x_5020_ = lean_string_append(v___x_5017_, v___x_5019_);
lean_dec_ref(v___x_5019_);
lean_inc_ref(v_path_5013_);
v___x_5021_ = l_System_FilePath_addExtension(v_path_5013_, v___x_5020_);
lean_dec_ref(v___x_5020_);
v___x_5041_ = l_Lean_Server_Ilean_encode(v_ilean_5014_);
v___x_5042_ = l_IO_FS_writeBinFile(v___x_5021_, v___x_5041_);
lean_dec_ref(v___x_5041_);
if (lean_obj_tag(v___x_5042_) == 0)
{
lean_object* v___x_5043_; 
lean_dec_ref_known(v___x_5042_, 1);
v___x_5043_ = lean_io_replace_file(v___x_5021_, v_path_5013_);
lean_dec_ref(v_path_5013_);
if (lean_obj_tag(v___x_5043_) == 0)
{
lean_dec_ref(v___x_5021_);
return v___x_5043_;
}
else
{
lean_object* v_a_5044_; 
v_a_5044_ = lean_ctor_get(v___x_5043_, 0);
lean_inc(v_a_5044_);
lean_dec_ref_known(v___x_5043_, 1);
v_a_5023_ = v_a_5044_;
goto v___jp_5022_;
}
}
else
{
lean_object* v_a_5045_; 
lean_dec_ref(v_path_5013_);
v_a_5045_ = lean_ctor_get(v___x_5042_, 0);
lean_inc(v_a_5045_);
lean_dec_ref_known(v___x_5042_, 1);
v_a_5023_ = v_a_5045_;
goto v___jp_5022_;
}
v___jp_5022_:
{
lean_object* v___x_5024_; 
v___x_5024_ = lean_io_remove_file(v___x_5021_);
lean_dec_ref(v___x_5021_);
if (lean_obj_tag(v___x_5024_) == 0)
{
lean_object* v___x_5026_; uint8_t v_isShared_5027_; uint8_t v_isSharedCheck_5031_; 
v_isSharedCheck_5031_ = !lean_is_exclusive(v___x_5024_);
if (v_isSharedCheck_5031_ == 0)
{
lean_object* v_unused_5032_; 
v_unused_5032_ = lean_ctor_get(v___x_5024_, 0);
lean_dec(v_unused_5032_);
v___x_5026_ = v___x_5024_;
v_isShared_5027_ = v_isSharedCheck_5031_;
goto v_resetjp_5025_;
}
else
{
lean_dec(v___x_5024_);
v___x_5026_ = lean_box(0);
v_isShared_5027_ = v_isSharedCheck_5031_;
goto v_resetjp_5025_;
}
v_resetjp_5025_:
{
lean_object* v___x_5029_; 
if (v_isShared_5027_ == 0)
{
lean_ctor_set_tag(v___x_5026_, 1);
lean_ctor_set(v___x_5026_, 0, v_a_5023_);
v___x_5029_ = v___x_5026_;
goto v_reusejp_5028_;
}
else
{
lean_object* v_reuseFailAlloc_5030_; 
v_reuseFailAlloc_5030_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5030_, 0, v_a_5023_);
v___x_5029_ = v_reuseFailAlloc_5030_;
goto v_reusejp_5028_;
}
v_reusejp_5028_:
{
return v___x_5029_;
}
}
}
else
{
lean_object* v___x_5034_; uint8_t v_isShared_5035_; uint8_t v_isSharedCheck_5039_; 
v_isSharedCheck_5039_ = !lean_is_exclusive(v___x_5024_);
if (v_isSharedCheck_5039_ == 0)
{
lean_object* v_unused_5040_; 
v_unused_5040_ = lean_ctor_get(v___x_5024_, 0);
lean_dec(v_unused_5040_);
v___x_5034_ = v___x_5024_;
v_isShared_5035_ = v_isSharedCheck_5039_;
goto v_resetjp_5033_;
}
else
{
lean_dec(v___x_5024_);
v___x_5034_ = lean_box(0);
v_isShared_5035_ = v_isSharedCheck_5039_;
goto v_resetjp_5033_;
}
v_resetjp_5033_:
{
lean_object* v___x_5037_; 
if (v_isShared_5035_ == 0)
{
lean_ctor_set(v___x_5034_, 0, v_a_5023_);
v___x_5037_ = v___x_5034_;
goto v_reusejp_5036_;
}
else
{
lean_object* v_reuseFailAlloc_5038_; 
v_reuseFailAlloc_5038_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5038_, 0, v_a_5023_);
v___x_5037_ = v_reuseFailAlloc_5038_;
goto v_reusejp_5036_;
}
v_reusejp_5036_:
{
return v___x_5037_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_write___boxed(lean_object* v_path_5046_, lean_object* v_ilean_5047_, lean_object* v_a_5048_){
_start:
{
lean_object* v_res_5049_; 
v_res_5049_ = l_Lean_Server_Ilean_write(v_path_5046_, v_ilean_5047_);
return v_res_5049_;
}
}
lean_object* runtime_initialize_Lean_Data_Lsp_Internal(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Json_FromToJson_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_HashMap_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ByteArray_Extra(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Server_Ilean(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_Lsp_Internal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Json_FromToJson_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_HashMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ByteArray_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Server_Ilean_formatVersion = _init_l_Lean_Server_Ilean_formatVersion();
l_Lean_Server_Ilean_magic = _init_l_Lean_Server_Ilean_magic();
lean_mark_persistent(l_Lean_Server_Ilean_magic);
l_Lean_Server_Ilean_headerSize = _init_l_Lean_Server_Ilean_headerSize();
lean_mark_persistent(l_Lean_Server_Ilean_headerSize);
l_Lean_Server_Ilean_instInhabitedReadError_default = _init_l_Lean_Server_Ilean_instInhabitedReadError_default();
lean_mark_persistent(l_Lean_Server_Ilean_instInhabitedReadError_default);
l_Lean_Server_Ilean_instInhabitedReadError = _init_l_Lean_Server_Ilean_instInhabitedReadError();
lean_mark_persistent(l_Lean_Server_Ilean_instInhabitedReadError);
l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_noString = _init_l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_noString();
l_Lean_Server_Ilean_encodeBody___closed__5___boxed__const__1 = _init_l_Lean_Server_Ilean_encodeBody___closed__5___boxed__const__1();
lean_mark_persistent(l_Lean_Server_Ilean_encodeBody___closed__5___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Server_Ilean(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_Lsp_Internal(uint8_t builtin);
lean_object* initialize_Lean_Data_Json_FromToJson_Basic(uint8_t builtin);
lean_object* initialize_Std_Data_HashMap_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_ByteArray_Extra(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Server_Ilean(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_Lsp_Internal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Json_FromToJson_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_HashMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ByteArray_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Ilean(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Server_Ilean(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Server_Ilean(builtin);
}
#ifdef __cplusplus
}
#endif
