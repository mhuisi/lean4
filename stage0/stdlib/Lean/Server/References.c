// Lean compiler output
// Module: Lean.Server.References
// Imports: public import Lean.Data.Lsp.Internal public import Lean.Server.Ilean public import Lean.Server.Utils public import Lean.Elab.Import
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
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Environment_allImportedModuleNames(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_Lsp_RefInfo_Location_range(lean_object*);
uint8_t l_Lean_Lsp_instOrdPosition_ord(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint64_t l_Lean_Lsp_instHashableRange_hash(lean_object*);
uint8_t l_Lean_Lsp_instBEqRange_beq(lean_object*, lean_object*);
uint8_t l_Lean_Lsp_instOrdRefIdent_ord(lean_object*, lean_object*);
uint8_t l_Lean_Lsp_instBEqRefIdent_beq(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_link2___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_link___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint64_t l_Lean_Lsp_instHashableRefIdent_hash(lean_object*);
lean_object* l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Info_updateContext_x3f(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toList___redArg(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Lsp_instOrdRange_ord(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Info_range_x3f(lean_object*);
lean_object* l_Lean_Elab_Info_stx(lean_object*);
lean_object* l_Lean_Syntax_getHeadInfo(lean_object*);
lean_object* l_Lean_Syntax_Range_toLspRange(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(lean_object*);
uint8_t lean_string_compare(lean_object*, lean_object*);
lean_object* l_Lean_Lsp_DeclInfo_range(lean_object*);
lean_object* l_Lean_Lsp_DeclInfo_selectionRange(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_balance___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* l_Lean_Server_documentUriFromModule_x3f(lean_object*);
lean_object* l_String_toName(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_IO_FS_readBinFile(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_IO_throwServerError___redArg(lean_object*);
lean_object* l_Lean_Server_Ilean_decode(lean_object*);
uint8_t lean_string_validate_utf8(lean_object*);
lean_object* lean_string_from_utf8_unchecked(lean_object*);
lean_object* l_Lean_Json_parse(lean_object*);
lean_object* l_Lean_Server_instFromJsonIlean_fromJson(lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Lsp_RefInfo_Location_mk(lean_object*, lean_object*);
extern lean_object* l_Lean_declRangeExt;
lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Lsp_DeclInfo_ofDeclarationRanges(lean_object*);
lean_object* l_Lean_Elab_HeaderSyntax_imports(lean_object*, uint8_t);
uint8_t l_IO_CancelToken_isSet(lean_object*);
lean_object* l_instDecidableEqString___boxed(lean_object*, lean_object*);
lean_object* l_System_FilePath_extension(lean_object*);
uint8_t l_Option_instDecidableEq___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_System_FilePath_withExtension(lean_object*, lean_object*);
lean_object* lean_io_metadata(lean_object*);
uint8_t l_IO_FS_instOrdSystemTime_ord(lean_object*, lean_object*);
lean_object* lean_compacted_region_read(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ImportInfo_ofImport(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_collectImports_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_collectImports_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_collectImports(lean_object*);
static const lean_array_object l_Lean_Server_RefInfo_empty___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_RefInfo_empty___closed__0 = (const lean_object*)&l_Lean_Server_RefInfo_empty___closed__0_value;
static const lean_ctor_object l_Lean_Server_RefInfo_empty___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_RefInfo_empty___closed__0_value)}};
static const lean_object* l_Lean_Server_RefInfo_empty___closed__1 = (const lean_object*)&l_Lean_Server_RefInfo_empty___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Server_RefInfo_empty = (const lean_object*)&l_Lean_Server_RefInfo_empty___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Server_RefInfo_addRef(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_RefInfo_toLspRefInfo_spec__1(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_RefInfo_toLspRefInfo_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RefInfo_toLspRefInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RefInfo_toLspRefInfo___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ModuleRefs_addRef(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ModuleRefs_toLspModuleRefs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ModuleRefs_toLspModuleRefs___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Lsp_RefInfo_empty___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Lsp_RefInfo_empty___closed__0 = (const lean_object*)&l_Lean_Lsp_RefInfo_empty___closed__0_value;
static const lean_ctor_object l_Lean_Lsp_RefInfo_empty___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_RefInfo_empty___closed__0_value)}};
static const lean_object* l_Lean_Lsp_RefInfo_empty___closed__1 = (const lean_object*)&l_Lean_Lsp_RefInfo_empty___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_RefInfo_empty = (const lean_object*)&l_Lean_Lsp_RefInfo_empty___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_merge(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Server_References_0__Lean_Lsp_RefInfo_findReferenceLocation_x3f_contains(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Lsp_RefInfo_findReferenceLocation_x3f_contains___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_findReferenceLocation_x3f(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_findReferenceLocation_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Lsp_RefInfo_contains(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_contains___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findAt_spec__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findAt_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Lsp_ModuleRefs_findAt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Lsp_ModuleRefs_findAt___closed__0 = (const lean_object*)&l_Lean_Lsp_ModuleRefs_findAt___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_ModuleRefs_findAt(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Lsp_ModuleRefs_findAt___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_ModuleRefs_findRange_x3f(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Lsp_ModuleRefs_findRange_x3f___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_Ilean_compactedExt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "ilean.mmap"};
static const lean_object* l_Lean_Server_Ilean_compactedExt___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_compactedExt___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_Ilean_compactedExt = (const lean_object*)&l_Lean_Server_Ilean_compactedExt___closed__0_value;
static const lean_array_object l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___closed__0 = (const lean_object*)&l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_Ilean_loadCompacted_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ilean"};
static const lean_object* l_Lean_Server_Ilean_loadCompacted_x3f___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_loadCompacted_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Server_Ilean_loadCompacted_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_loadCompacted_x3f___closed__0_value)}};
static const lean_object* l_Lean_Server_Ilean_loadCompacted_x3f___closed__1 = (const lean_object*)&l_Lean_Server_Ilean_loadCompacted_x3f___closed__1_value;
static const lean_string_object l_Lean_Server_Ilean_loadCompacted_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Ilean.loadCompacted\?: '"};
static const lean_object* l_Lean_Server_Ilean_loadCompacted_x3f___closed__2 = (const lean_object*)&l_Lean_Server_Ilean_loadCompacted_x3f___closed__2_value;
static const lean_string_object l_Lean_Server_Ilean_loadCompacted_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "' not an .ilean"};
static const lean_object* l_Lean_Server_Ilean_loadCompacted_x3f___closed__3 = (const lean_object*)&l_Lean_Server_Ilean_loadCompacted_x3f___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_loadCompacted_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_loadCompacted_x3f___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_Ilean_load___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Failed to load ilean at "};
static const lean_object* l_Lean_Server_Ilean_load___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__0_value;
static const lean_string_object l_Lean_Server_Ilean_load___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Lean_Server_Ilean_load___closed__1 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__1_value;
static const lean_string_object l_Lean_Server_Ilean_load___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = ": not valid UTF-8"};
static const lean_object* l_Lean_Server_Ilean_load___closed__2 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__2_value;
static const lean_string_object l_Lean_Server_Ilean_load___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "not a binary .ilean file"};
static const lean_object* l_Lean_Server_Ilean_load___closed__3 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__3_value;
static const lean_string_object l_Lean_Server_Ilean_load___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "unsupported .ilean format version "};
static const lean_object* l_Lean_Server_Ilean_load___closed__4 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__4_value;
static const lean_string_object l_Lean_Server_Ilean_load___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = " (expected "};
static const lean_object* l_Lean_Server_Ilean_load___closed__5 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__5_value;
static const lean_string_object l_Lean_Server_Ilean_load___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "7"};
static const lean_object* l_Lean_Server_Ilean_load___closed__6 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__6_value;
static const lean_string_object l_Lean_Server_Ilean_load___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_Server_Ilean_load___closed__7 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__7_value;
static const lean_string_object l_Lean_Server_Ilean_load___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "truncated .ilean file"};
static const lean_object* l_Lean_Server_Ilean_load___closed__8 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__8_value;
static const lean_string_object l_Lean_Server_Ilean_load___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = ".ilean content does not match its hash"};
static const lean_object* l_Lean_Server_Ilean_load___closed__9 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__9_value;
static const lean_string_object l_Lean_Server_Ilean_load___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "malformed .ilean file: "};
static const lean_object* l_Lean_Server_Ilean_load___closed__10 = (const lean_object*)&l_Lean_Server_Ilean_load___closed__10_value;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_load(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_load___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_getModuleContainingDecl_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_getModuleContainingDecl_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_identOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_identOf___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__0_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__4_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__5 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__5_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__6 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__6_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "unexpected context-free info tree node"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__2_value;
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 64, .m_capacity = 64, .m_length = 63, .m_data = "_private.Lean.Elab.InfoTree.Util.0.Lean.Elab.InfoTree.visitM.go"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Elab.InfoTree.Util"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_findReferences(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_findReferences___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0;
static lean_once_cell_t l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1;
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_insertIdMap(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__0_value;
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Server_combineIdents___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_combineIdents___closed__0;
static lean_once_cell_t l_Lean_Server_combineIdents___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_combineIdents___closed__1;
LEAN_EXPORT lean_object* l_Lean_Server_combineIdents(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_combineIdents___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_dedupReferences_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Server_dedupReferences___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_dedupReferences___closed__0;
static lean_once_cell_t l_Lean_Server_dedupReferences___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_dedupReferences___closed__1;
LEAN_EXPORT lean_object* l_Lean_Server_dedupReferences(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_dedupReferences___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_findModuleRefs(lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_findModuleRefs___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_instInhabitedModuleImport_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Server_instInhabitedModuleImport_default___closed__0 = (const lean_object*)&l_Lean_Server_instInhabitedModuleImport_default___closed__0_value;
static const lean_ctor_object l_Lean_Server_instInhabitedModuleImport_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_instInhabitedModuleImport_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Server_instInhabitedModuleImport_default___closed__1 = (const lean_object*)&l_Lean_Server_instInhabitedModuleImport_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instInhabitedModuleImport_default = (const lean_object*)&l_Lean_Server_instInhabitedModuleImport_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instInhabitedModuleImport = (const lean_object*)&l_Lean_Server_instInhabitedModuleImport_default___closed__1_value;
LEAN_EXPORT uint8_t l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Server_instEmptyCollectionDirectImports___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_instEmptyCollectionDirectImports___closed__0 = (const lean_object*)&l_Lean_Server_instEmptyCollectionDirectImports___closed__0_value;
static const lean_ctor_object l_Lean_Server_instEmptyCollectionDirectImports___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Server_instEmptyCollectionDirectImports___closed__0_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Server_instEmptyCollectionDirectImports___closed__1 = (const lean_object*)&l_Lean_Server_instEmptyCollectionDirectImports___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instEmptyCollectionDirectImports = (const lean_object*)&l_Lean_Server_instEmptyCollectionDirectImports___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0___closed__0 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0;
static lean_once_cell_t l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1;
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_DirectImports_convertImportInfos___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_DirectImports_convertImportInfos___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_DirectImports_convertImportInfos___closed__0 = (const lean_object*)&l_Lean_Server_DirectImports_convertImportInfos___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Server_TransientWorkerILean_hasRefs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_TransientWorkerILean_hasRefs___boxed(lean_object*);
static const lean_ctor_object l_Lean_Server_instInhabitedReferences_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Server_instInhabitedReferences_default___closed__0 = (const lean_object*)&l_Lean_Server_instInhabitedReferences_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instInhabitedReferences_default = (const lean_object*)&l_Lean_Server_instInhabitedReferences_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instInhabitedReferences = (const lean_object*)&l_Lean_Server_instInhabitedReferences_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_References_empty = (const lean_object*)&l_Lean_Server_instInhabitedReferences_default___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_References_addIlean(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_addIlean___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_removeIlean(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_removeIlean___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerSetupInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerSetupInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_References_updateWorkerRefs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_References_updateWorkerRefs___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_References_updateWorkerRefs___closed__0 = (const lean_object*)&l_Lean_Server_References_updateWorkerRefs___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_finalizeWorkerRefs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_finalizeWorkerRefs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_removeWorkerRefs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_removeWorkerRefs___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_allRefs(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_allDirectImports(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_getModuleRefs_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_getModuleRefs_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_getDirectImports_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_getDirectImports_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_getDecls_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_getDecls_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Server_References_allRefsFor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_References_allRefsFor___closed__0 = (const lean_object*)&l_Lean_Server_References_allRefsFor___closed__0_value;
static const lean_array_object l_Lean_Server_References_allRefsFor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_References_allRefsFor___closed__1 = (const lean_object*)&l_Lean_Server_References_allRefsFor___closed__1_value;
static const lean_array_object l_Lean_Server_References_allRefsFor___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_References_allRefsFor___closed__2 = (const lean_object*)&l_Lean_Server_References_allRefsFor___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Server_References_allRefsFor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_findAt(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_References_findAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_findRange_x3f(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_References_findRange_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_ParentDecl_ofDecls_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_ParentDecl_ofDecls_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Server_References_referringTo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_References_referringTo___closed__0 = (const lean_object*)&l_Lean_Server_References_referringTo___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_References_referringTo(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_References_referringTo___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionOf_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Server_References_definitionsMatching___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_References_definitionsMatching___redArg___closed__0 = (const lean_object*)&l_Lean_Server_References_definitionsMatching___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Server_References_definitionsMatching___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_References_definitionsMatching___redArg___closed__0_value)}};
static const lean_object* l_Lean_Server_References_definitionsMatching___redArg___closed__1 = (const lean_object*)&l_Lean_Server_References_definitionsMatching___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Server_References_importedBy_spec__0(lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__2_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_importedBy(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_References_importedBy___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ImportInfo_ofImport(lean_object* v_i_1_){
_start:
{
lean_object* v_module_2_; uint8_t v_importAll_3_; uint8_t v_isExported_4_; uint8_t v_isMeta_5_; lean_object* v___x_7_; uint8_t v_isShared_8_; uint8_t v_isSharedCheck_18_; 
v_module_2_ = lean_ctor_get(v_i_1_, 0);
v_importAll_3_ = lean_ctor_get_uint8(v_i_1_, sizeof(void*)*1);
v_isExported_4_ = lean_ctor_get_uint8(v_i_1_, sizeof(void*)*1 + 1);
v_isMeta_5_ = lean_ctor_get_uint8(v_i_1_, sizeof(void*)*1 + 2);
v_isSharedCheck_18_ = !lean_is_exclusive(v_i_1_);
if (v_isSharedCheck_18_ == 0)
{
v___x_7_ = v_i_1_;
v_isShared_8_ = v_isSharedCheck_18_;
goto v_resetjp_6_;
}
else
{
lean_inc(v_module_2_);
lean_dec(v_i_1_);
v___x_7_ = lean_box(0);
v_isShared_8_ = v_isSharedCheck_18_;
goto v_resetjp_6_;
}
v_resetjp_6_:
{
uint8_t v___x_9_; lean_object* v___x_10_; 
v___x_9_ = 1;
v___x_10_ = l_Lean_Name_toString(v_module_2_, v___x_9_);
if (v_isExported_4_ == 0)
{
lean_object* v___x_12_; 
if (v_isShared_8_ == 0)
{
lean_ctor_set(v___x_7_, 0, v___x_10_);
v___x_12_ = v___x_7_;
goto v_reusejp_11_;
}
else
{
lean_object* v_reuseFailAlloc_13_; 
v_reuseFailAlloc_13_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v_reuseFailAlloc_13_, 0, v___x_10_);
lean_ctor_set_uint8(v_reuseFailAlloc_13_, sizeof(void*)*1 + 2, v_isMeta_5_);
v___x_12_ = v_reuseFailAlloc_13_;
goto v_reusejp_11_;
}
v_reusejp_11_:
{
lean_ctor_set_uint8(v___x_12_, sizeof(void*)*1, v___x_9_);
lean_ctor_set_uint8(v___x_12_, sizeof(void*)*1 + 1, v_importAll_3_);
return v___x_12_;
}
}
else
{
uint8_t v___x_14_; lean_object* v___x_16_; 
v___x_14_ = 0;
if (v_isShared_8_ == 0)
{
lean_ctor_set(v___x_7_, 0, v___x_10_);
v___x_16_ = v___x_7_;
goto v_reusejp_15_;
}
else
{
lean_object* v_reuseFailAlloc_17_; 
v_reuseFailAlloc_17_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v_reuseFailAlloc_17_, 0, v___x_10_);
lean_ctor_set_uint8(v_reuseFailAlloc_17_, sizeof(void*)*1 + 2, v_isMeta_5_);
v___x_16_ = v_reuseFailAlloc_17_;
goto v_reusejp_15_;
}
v_reusejp_15_:
{
lean_ctor_set_uint8(v___x_16_, sizeof(void*)*1, v___x_14_);
lean_ctor_set_uint8(v___x_16_, sizeof(void*)*1 + 1, v_importAll_3_);
return v___x_16_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_collectImports_spec__0(size_t v_sz_19_, size_t v_i_20_, lean_object* v_bs_21_){
_start:
{
uint8_t v___x_22_; 
v___x_22_ = lean_usize_dec_lt(v_i_20_, v_sz_19_);
if (v___x_22_ == 0)
{
return v_bs_21_;
}
else
{
lean_object* v_v_23_; lean_object* v___x_24_; lean_object* v_bs_x27_25_; lean_object* v___x_26_; size_t v___x_27_; size_t v___x_28_; lean_object* v___x_29_; 
v_v_23_ = lean_array_uget(v_bs_21_, v_i_20_);
v___x_24_ = lean_unsigned_to_nat(0u);
v_bs_x27_25_ = lean_array_uset(v_bs_21_, v_i_20_, v___x_24_);
v___x_26_ = l_Lean_Server_ImportInfo_ofImport(v_v_23_);
v___x_27_ = ((size_t)1ULL);
v___x_28_ = lean_usize_add(v_i_20_, v___x_27_);
v___x_29_ = lean_array_uset(v_bs_x27_25_, v_i_20_, v___x_26_);
v_i_20_ = v___x_28_;
v_bs_21_ = v___x_29_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_collectImports_spec__0___boxed(lean_object* v_sz_31_, lean_object* v_i_32_, lean_object* v_bs_33_){
_start:
{
size_t v_sz_boxed_34_; size_t v_i_boxed_35_; lean_object* v_res_36_; 
v_sz_boxed_34_ = lean_unbox_usize(v_sz_31_);
lean_dec(v_sz_31_);
v_i_boxed_35_ = lean_unbox_usize(v_i_32_);
lean_dec(v_i_32_);
v_res_36_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_collectImports_spec__0(v_sz_boxed_34_, v_i_boxed_35_, v_bs_33_);
return v_res_36_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_collectImports(lean_object* v_headerStx_37_){
_start:
{
uint8_t v___x_38_; lean_object* v___x_39_; size_t v_sz_40_; size_t v___x_41_; lean_object* v___x_42_; 
v___x_38_ = 0;
v___x_39_ = l_Lean_Elab_HeaderSyntax_imports(v_headerStx_37_, v___x_38_);
v_sz_40_ = lean_array_size(v___x_39_);
v___x_41_ = ((size_t)0ULL);
v___x_42_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_collectImports_spec__0(v_sz_40_, v___x_41_, v___x_39_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RefInfo_addRef(lean_object* v_i_49_, lean_object* v_ref_50_){
_start:
{
lean_object* v_definition_51_; lean_object* v_usages_52_; 
v_definition_51_ = lean_ctor_get(v_i_49_, 0);
v_usages_52_ = lean_ctor_get(v_i_49_, 1);
if (lean_obj_tag(v_definition_51_) == 0)
{
lean_object* v___x_57_; uint8_t v_isShared_58_; uint8_t v_isSharedCheck_64_; 
lean_inc(v_definition_51_);
lean_inc_ref(v_usages_52_);
v_isSharedCheck_64_ = !lean_is_exclusive(v_i_49_);
if (v_isSharedCheck_64_ == 0)
{
lean_object* v_unused_65_; lean_object* v_unused_66_; 
v_unused_65_ = lean_ctor_get(v_i_49_, 1);
lean_dec(v_unused_65_);
v_unused_66_ = lean_ctor_get(v_i_49_, 0);
lean_dec(v_unused_66_);
v___x_57_ = v_i_49_;
v_isShared_58_ = v_isSharedCheck_64_;
goto v_resetjp_56_;
}
else
{
lean_dec(v_i_49_);
v___x_57_ = lean_box(0);
v_isShared_58_ = v_isSharedCheck_64_;
goto v_resetjp_56_;
}
v_resetjp_56_:
{
uint8_t v_isBinder_59_; 
v_isBinder_59_ = lean_ctor_get_uint8(v_ref_50_, sizeof(void*)*6);
if (v_isBinder_59_ == 0)
{
lean_del_object(v___x_57_);
goto v___jp_53_;
}
else
{
lean_object* v___x_60_; lean_object* v___x_62_; 
v___x_60_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_60_, 0, v_ref_50_);
if (v_isShared_58_ == 0)
{
lean_ctor_set(v___x_57_, 0, v___x_60_);
v___x_62_ = v___x_57_;
goto v_reusejp_61_;
}
else
{
lean_object* v_reuseFailAlloc_63_; 
v_reuseFailAlloc_63_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_63_, 0, v___x_60_);
lean_ctor_set(v_reuseFailAlloc_63_, 1, v_usages_52_);
v___x_62_ = v_reuseFailAlloc_63_;
goto v_reusejp_61_;
}
v_reusejp_61_:
{
return v___x_62_;
}
}
}
}
else
{
uint8_t v_isBinder_67_; 
v_isBinder_67_ = lean_ctor_get_uint8(v_ref_50_, sizeof(void*)*6);
if (v_isBinder_67_ == 0)
{
lean_inc_ref(v_definition_51_);
lean_inc_ref(v_usages_52_);
lean_dec_ref(v_i_49_);
goto v___jp_53_;
}
else
{
lean_dec_ref(v_ref_50_);
return v_i_49_;
}
}
v___jp_53_:
{
lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_54_ = lean_array_push(v_usages_52_, v_ref_50_);
v___x_55_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_55_, 0, v_definition_51_);
lean_ctor_set(v___x_55_, 1, v___x_54_);
return v___x_55_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(lean_object* v_k_68_, lean_object* v_v_69_, lean_object* v_t_70_){
_start:
{
if (lean_obj_tag(v_t_70_) == 0)
{
lean_object* v_size_71_; lean_object* v_k_72_; lean_object* v_v_73_; lean_object* v_l_74_; lean_object* v_r_75_; lean_object* v___x_77_; uint8_t v_isShared_78_; uint8_t v_isSharedCheck_355_; 
v_size_71_ = lean_ctor_get(v_t_70_, 0);
v_k_72_ = lean_ctor_get(v_t_70_, 1);
v_v_73_ = lean_ctor_get(v_t_70_, 2);
v_l_74_ = lean_ctor_get(v_t_70_, 3);
v_r_75_ = lean_ctor_get(v_t_70_, 4);
v_isSharedCheck_355_ = !lean_is_exclusive(v_t_70_);
if (v_isSharedCheck_355_ == 0)
{
v___x_77_ = v_t_70_;
v_isShared_78_ = v_isSharedCheck_355_;
goto v_resetjp_76_;
}
else
{
lean_inc(v_r_75_);
lean_inc(v_l_74_);
lean_inc(v_v_73_);
lean_inc(v_k_72_);
lean_inc(v_size_71_);
lean_dec(v_t_70_);
v___x_77_ = lean_box(0);
v_isShared_78_ = v_isSharedCheck_355_;
goto v_resetjp_76_;
}
v_resetjp_76_:
{
uint8_t v___x_79_; 
v___x_79_ = lean_string_compare(v_k_68_, v_k_72_);
switch(v___x_79_)
{
case 0:
{
lean_object* v_impl_80_; lean_object* v___x_81_; 
lean_dec(v_size_71_);
v_impl_80_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(v_k_68_, v_v_69_, v_l_74_);
v___x_81_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_75_) == 0)
{
lean_object* v_size_82_; lean_object* v_size_83_; lean_object* v_k_84_; lean_object* v_v_85_; lean_object* v_l_86_; lean_object* v_r_87_; lean_object* v___x_88_; lean_object* v___x_89_; uint8_t v___x_90_; 
v_size_82_ = lean_ctor_get(v_r_75_, 0);
v_size_83_ = lean_ctor_get(v_impl_80_, 0);
v_k_84_ = lean_ctor_get(v_impl_80_, 1);
v_v_85_ = lean_ctor_get(v_impl_80_, 2);
v_l_86_ = lean_ctor_get(v_impl_80_, 3);
v_r_87_ = lean_ctor_get(v_impl_80_, 4);
lean_inc(v_r_87_);
v___x_88_ = lean_unsigned_to_nat(3u);
v___x_89_ = lean_nat_mul(v___x_88_, v_size_82_);
v___x_90_ = lean_nat_dec_lt(v___x_89_, v_size_83_);
lean_dec(v___x_89_);
if (v___x_90_ == 0)
{
lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_94_; 
lean_dec(v_r_87_);
v___x_91_ = lean_nat_add(v___x_81_, v_size_83_);
v___x_92_ = lean_nat_add(v___x_91_, v_size_82_);
lean_dec(v___x_91_);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 3, v_impl_80_);
lean_ctor_set(v___x_77_, 0, v___x_92_);
v___x_94_ = v___x_77_;
goto v_reusejp_93_;
}
else
{
lean_object* v_reuseFailAlloc_95_; 
v_reuseFailAlloc_95_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_95_, 0, v___x_92_);
lean_ctor_set(v_reuseFailAlloc_95_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_95_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_95_, 3, v_impl_80_);
lean_ctor_set(v_reuseFailAlloc_95_, 4, v_r_75_);
v___x_94_ = v_reuseFailAlloc_95_;
goto v_reusejp_93_;
}
v_reusejp_93_:
{
return v___x_94_;
}
}
else
{
lean_object* v___x_97_; uint8_t v_isShared_98_; uint8_t v_isSharedCheck_161_; 
lean_inc(v_l_86_);
lean_inc(v_v_85_);
lean_inc(v_k_84_);
lean_inc(v_size_83_);
v_isSharedCheck_161_ = !lean_is_exclusive(v_impl_80_);
if (v_isSharedCheck_161_ == 0)
{
lean_object* v_unused_162_; lean_object* v_unused_163_; lean_object* v_unused_164_; lean_object* v_unused_165_; lean_object* v_unused_166_; 
v_unused_162_ = lean_ctor_get(v_impl_80_, 4);
lean_dec(v_unused_162_);
v_unused_163_ = lean_ctor_get(v_impl_80_, 3);
lean_dec(v_unused_163_);
v_unused_164_ = lean_ctor_get(v_impl_80_, 2);
lean_dec(v_unused_164_);
v_unused_165_ = lean_ctor_get(v_impl_80_, 1);
lean_dec(v_unused_165_);
v_unused_166_ = lean_ctor_get(v_impl_80_, 0);
lean_dec(v_unused_166_);
v___x_97_ = v_impl_80_;
v_isShared_98_ = v_isSharedCheck_161_;
goto v_resetjp_96_;
}
else
{
lean_dec(v_impl_80_);
v___x_97_ = lean_box(0);
v_isShared_98_ = v_isSharedCheck_161_;
goto v_resetjp_96_;
}
v_resetjp_96_:
{
lean_object* v_size_99_; lean_object* v_size_100_; lean_object* v_k_101_; lean_object* v_v_102_; lean_object* v_l_103_; lean_object* v_r_104_; lean_object* v___x_105_; lean_object* v___x_106_; uint8_t v___x_107_; 
v_size_99_ = lean_ctor_get(v_l_86_, 0);
v_size_100_ = lean_ctor_get(v_r_87_, 0);
v_k_101_ = lean_ctor_get(v_r_87_, 1);
v_v_102_ = lean_ctor_get(v_r_87_, 2);
v_l_103_ = lean_ctor_get(v_r_87_, 3);
v_r_104_ = lean_ctor_get(v_r_87_, 4);
v___x_105_ = lean_unsigned_to_nat(2u);
v___x_106_ = lean_nat_mul(v___x_105_, v_size_99_);
v___x_107_ = lean_nat_dec_lt(v_size_100_, v___x_106_);
lean_dec(v___x_106_);
if (v___x_107_ == 0)
{
lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_136_; 
lean_inc(v_r_104_);
lean_inc(v_l_103_);
lean_inc(v_v_102_);
lean_inc(v_k_101_);
v_isSharedCheck_136_ = !lean_is_exclusive(v_r_87_);
if (v_isSharedCheck_136_ == 0)
{
lean_object* v_unused_137_; lean_object* v_unused_138_; lean_object* v_unused_139_; lean_object* v_unused_140_; lean_object* v_unused_141_; 
v_unused_137_ = lean_ctor_get(v_r_87_, 4);
lean_dec(v_unused_137_);
v_unused_138_ = lean_ctor_get(v_r_87_, 3);
lean_dec(v_unused_138_);
v_unused_139_ = lean_ctor_get(v_r_87_, 2);
lean_dec(v_unused_139_);
v_unused_140_ = lean_ctor_get(v_r_87_, 1);
lean_dec(v_unused_140_);
v_unused_141_ = lean_ctor_get(v_r_87_, 0);
lean_dec(v_unused_141_);
v___x_109_ = v_r_87_;
v_isShared_110_ = v_isSharedCheck_136_;
goto v_resetjp_108_;
}
else
{
lean_dec(v_r_87_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_136_;
goto v_resetjp_108_;
}
v_resetjp_108_:
{
lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___y_114_; lean_object* v___y_115_; lean_object* v___y_116_; lean_object* v___x_124_; lean_object* v___y_126_; 
v___x_111_ = lean_nat_add(v___x_81_, v_size_83_);
lean_dec(v_size_83_);
v___x_112_ = lean_nat_add(v___x_111_, v_size_82_);
lean_dec(v___x_111_);
v___x_124_ = lean_nat_add(v___x_81_, v_size_99_);
if (lean_obj_tag(v_l_103_) == 0)
{
lean_object* v_size_134_; 
v_size_134_ = lean_ctor_get(v_l_103_, 0);
lean_inc(v_size_134_);
v___y_126_ = v_size_134_;
goto v___jp_125_;
}
else
{
lean_object* v___x_135_; 
v___x_135_ = lean_unsigned_to_nat(0u);
v___y_126_ = v___x_135_;
goto v___jp_125_;
}
v___jp_113_:
{
lean_object* v___x_117_; lean_object* v___x_119_; 
v___x_117_ = lean_nat_add(v___y_115_, v___y_116_);
lean_dec(v___y_116_);
lean_dec(v___y_115_);
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 4, v_r_75_);
lean_ctor_set(v___x_109_, 3, v_r_104_);
lean_ctor_set(v___x_109_, 2, v_v_73_);
lean_ctor_set(v___x_109_, 1, v_k_72_);
lean_ctor_set(v___x_109_, 0, v___x_117_);
v___x_119_ = v___x_109_;
goto v_reusejp_118_;
}
else
{
lean_object* v_reuseFailAlloc_123_; 
v_reuseFailAlloc_123_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_123_, 0, v___x_117_);
lean_ctor_set(v_reuseFailAlloc_123_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_123_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_123_, 3, v_r_104_);
lean_ctor_set(v_reuseFailAlloc_123_, 4, v_r_75_);
v___x_119_ = v_reuseFailAlloc_123_;
goto v_reusejp_118_;
}
v_reusejp_118_:
{
lean_object* v___x_121_; 
if (v_isShared_98_ == 0)
{
lean_ctor_set(v___x_97_, 4, v___x_119_);
lean_ctor_set(v___x_97_, 3, v___y_114_);
lean_ctor_set(v___x_97_, 2, v_v_102_);
lean_ctor_set(v___x_97_, 1, v_k_101_);
lean_ctor_set(v___x_97_, 0, v___x_112_);
v___x_121_ = v___x_97_;
goto v_reusejp_120_;
}
else
{
lean_object* v_reuseFailAlloc_122_; 
v_reuseFailAlloc_122_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_122_, 0, v___x_112_);
lean_ctor_set(v_reuseFailAlloc_122_, 1, v_k_101_);
lean_ctor_set(v_reuseFailAlloc_122_, 2, v_v_102_);
lean_ctor_set(v_reuseFailAlloc_122_, 3, v___y_114_);
lean_ctor_set(v_reuseFailAlloc_122_, 4, v___x_119_);
v___x_121_ = v_reuseFailAlloc_122_;
goto v_reusejp_120_;
}
v_reusejp_120_:
{
return v___x_121_;
}
}
}
v___jp_125_:
{
lean_object* v___x_127_; lean_object* v___x_129_; 
v___x_127_ = lean_nat_add(v___x_124_, v___y_126_);
lean_dec(v___y_126_);
lean_dec(v___x_124_);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v_l_103_);
lean_ctor_set(v___x_77_, 3, v_l_86_);
lean_ctor_set(v___x_77_, 2, v_v_85_);
lean_ctor_set(v___x_77_, 1, v_k_84_);
lean_ctor_set(v___x_77_, 0, v___x_127_);
v___x_129_ = v___x_77_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_133_; 
v_reuseFailAlloc_133_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_133_, 0, v___x_127_);
lean_ctor_set(v_reuseFailAlloc_133_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_133_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_133_, 3, v_l_86_);
lean_ctor_set(v_reuseFailAlloc_133_, 4, v_l_103_);
v___x_129_ = v_reuseFailAlloc_133_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
lean_object* v___x_130_; 
v___x_130_ = lean_nat_add(v___x_81_, v_size_82_);
if (lean_obj_tag(v_r_104_) == 0)
{
lean_object* v_size_131_; 
v_size_131_ = lean_ctor_get(v_r_104_, 0);
lean_inc(v_size_131_);
v___y_114_ = v___x_129_;
v___y_115_ = v___x_130_;
v___y_116_ = v_size_131_;
goto v___jp_113_;
}
else
{
lean_object* v___x_132_; 
v___x_132_ = lean_unsigned_to_nat(0u);
v___y_114_ = v___x_129_;
v___y_115_ = v___x_130_;
v___y_116_ = v___x_132_;
goto v___jp_113_;
}
}
}
}
}
else
{
lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_147_; 
lean_del_object(v___x_77_);
v___x_142_ = lean_nat_add(v___x_81_, v_size_83_);
lean_dec(v_size_83_);
v___x_143_ = lean_nat_add(v___x_142_, v_size_82_);
lean_dec(v___x_142_);
v___x_144_ = lean_nat_add(v___x_81_, v_size_82_);
v___x_145_ = lean_nat_add(v___x_144_, v_size_100_);
lean_dec(v___x_144_);
lean_inc_ref(v_r_75_);
if (v_isShared_98_ == 0)
{
lean_ctor_set(v___x_97_, 4, v_r_75_);
lean_ctor_set(v___x_97_, 3, v_r_87_);
lean_ctor_set(v___x_97_, 2, v_v_73_);
lean_ctor_set(v___x_97_, 1, v_k_72_);
lean_ctor_set(v___x_97_, 0, v___x_145_);
v___x_147_ = v___x_97_;
goto v_reusejp_146_;
}
else
{
lean_object* v_reuseFailAlloc_160_; 
v_reuseFailAlloc_160_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_160_, 0, v___x_145_);
lean_ctor_set(v_reuseFailAlloc_160_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_160_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_160_, 3, v_r_87_);
lean_ctor_set(v_reuseFailAlloc_160_, 4, v_r_75_);
v___x_147_ = v_reuseFailAlloc_160_;
goto v_reusejp_146_;
}
v_reusejp_146_:
{
lean_object* v___x_149_; uint8_t v_isShared_150_; uint8_t v_isSharedCheck_154_; 
v_isSharedCheck_154_ = !lean_is_exclusive(v_r_75_);
if (v_isSharedCheck_154_ == 0)
{
lean_object* v_unused_155_; lean_object* v_unused_156_; lean_object* v_unused_157_; lean_object* v_unused_158_; lean_object* v_unused_159_; 
v_unused_155_ = lean_ctor_get(v_r_75_, 4);
lean_dec(v_unused_155_);
v_unused_156_ = lean_ctor_get(v_r_75_, 3);
lean_dec(v_unused_156_);
v_unused_157_ = lean_ctor_get(v_r_75_, 2);
lean_dec(v_unused_157_);
v_unused_158_ = lean_ctor_get(v_r_75_, 1);
lean_dec(v_unused_158_);
v_unused_159_ = lean_ctor_get(v_r_75_, 0);
lean_dec(v_unused_159_);
v___x_149_ = v_r_75_;
v_isShared_150_ = v_isSharedCheck_154_;
goto v_resetjp_148_;
}
else
{
lean_dec(v_r_75_);
v___x_149_ = lean_box(0);
v_isShared_150_ = v_isSharedCheck_154_;
goto v_resetjp_148_;
}
v_resetjp_148_:
{
lean_object* v___x_152_; 
if (v_isShared_150_ == 0)
{
lean_ctor_set(v___x_149_, 4, v___x_147_);
lean_ctor_set(v___x_149_, 3, v_l_86_);
lean_ctor_set(v___x_149_, 2, v_v_85_);
lean_ctor_set(v___x_149_, 1, v_k_84_);
lean_ctor_set(v___x_149_, 0, v___x_143_);
v___x_152_ = v___x_149_;
goto v_reusejp_151_;
}
else
{
lean_object* v_reuseFailAlloc_153_; 
v_reuseFailAlloc_153_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_153_, 0, v___x_143_);
lean_ctor_set(v_reuseFailAlloc_153_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_153_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_153_, 3, v_l_86_);
lean_ctor_set(v_reuseFailAlloc_153_, 4, v___x_147_);
v___x_152_ = v_reuseFailAlloc_153_;
goto v_reusejp_151_;
}
v_reusejp_151_:
{
return v___x_152_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_167_; 
v_l_167_ = lean_ctor_get(v_impl_80_, 3);
if (lean_obj_tag(v_l_167_) == 0)
{
lean_object* v_r_168_; lean_object* v_k_169_; lean_object* v_v_170_; lean_object* v___x_172_; uint8_t v_isShared_173_; uint8_t v_isSharedCheck_181_; 
lean_inc_ref(v_l_167_);
v_r_168_ = lean_ctor_get(v_impl_80_, 4);
v_k_169_ = lean_ctor_get(v_impl_80_, 1);
v_v_170_ = lean_ctor_get(v_impl_80_, 2);
v_isSharedCheck_181_ = !lean_is_exclusive(v_impl_80_);
if (v_isSharedCheck_181_ == 0)
{
lean_object* v_unused_182_; lean_object* v_unused_183_; 
v_unused_182_ = lean_ctor_get(v_impl_80_, 3);
lean_dec(v_unused_182_);
v_unused_183_ = lean_ctor_get(v_impl_80_, 0);
lean_dec(v_unused_183_);
v___x_172_ = v_impl_80_;
v_isShared_173_ = v_isSharedCheck_181_;
goto v_resetjp_171_;
}
else
{
lean_inc(v_r_168_);
lean_inc(v_v_170_);
lean_inc(v_k_169_);
lean_dec(v_impl_80_);
v___x_172_ = lean_box(0);
v_isShared_173_ = v_isSharedCheck_181_;
goto v_resetjp_171_;
}
v_resetjp_171_:
{
lean_object* v___x_174_; lean_object* v___x_176_; 
v___x_174_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_168_);
if (v_isShared_173_ == 0)
{
lean_ctor_set(v___x_172_, 3, v_r_168_);
lean_ctor_set(v___x_172_, 2, v_v_73_);
lean_ctor_set(v___x_172_, 1, v_k_72_);
lean_ctor_set(v___x_172_, 0, v___x_81_);
v___x_176_ = v___x_172_;
goto v_reusejp_175_;
}
else
{
lean_object* v_reuseFailAlloc_180_; 
v_reuseFailAlloc_180_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_180_, 0, v___x_81_);
lean_ctor_set(v_reuseFailAlloc_180_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_180_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_180_, 3, v_r_168_);
lean_ctor_set(v_reuseFailAlloc_180_, 4, v_r_168_);
v___x_176_ = v_reuseFailAlloc_180_;
goto v_reusejp_175_;
}
v_reusejp_175_:
{
lean_object* v___x_178_; 
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v___x_176_);
lean_ctor_set(v___x_77_, 3, v_l_167_);
lean_ctor_set(v___x_77_, 2, v_v_170_);
lean_ctor_set(v___x_77_, 1, v_k_169_);
lean_ctor_set(v___x_77_, 0, v___x_174_);
v___x_178_ = v___x_77_;
goto v_reusejp_177_;
}
else
{
lean_object* v_reuseFailAlloc_179_; 
v_reuseFailAlloc_179_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_179_, 0, v___x_174_);
lean_ctor_set(v_reuseFailAlloc_179_, 1, v_k_169_);
lean_ctor_set(v_reuseFailAlloc_179_, 2, v_v_170_);
lean_ctor_set(v_reuseFailAlloc_179_, 3, v_l_167_);
lean_ctor_set(v_reuseFailAlloc_179_, 4, v___x_176_);
v___x_178_ = v_reuseFailAlloc_179_;
goto v_reusejp_177_;
}
v_reusejp_177_:
{
return v___x_178_;
}
}
}
}
else
{
lean_object* v_r_184_; 
v_r_184_ = lean_ctor_get(v_impl_80_, 4);
lean_inc(v_r_184_);
if (lean_obj_tag(v_r_184_) == 0)
{
lean_object* v_k_185_; lean_object* v_v_186_; lean_object* v___x_188_; uint8_t v_isShared_189_; uint8_t v_isSharedCheck_209_; 
lean_inc(v_l_167_);
v_k_185_ = lean_ctor_get(v_impl_80_, 1);
v_v_186_ = lean_ctor_get(v_impl_80_, 2);
v_isSharedCheck_209_ = !lean_is_exclusive(v_impl_80_);
if (v_isSharedCheck_209_ == 0)
{
lean_object* v_unused_210_; lean_object* v_unused_211_; lean_object* v_unused_212_; 
v_unused_210_ = lean_ctor_get(v_impl_80_, 4);
lean_dec(v_unused_210_);
v_unused_211_ = lean_ctor_get(v_impl_80_, 3);
lean_dec(v_unused_211_);
v_unused_212_ = lean_ctor_get(v_impl_80_, 0);
lean_dec(v_unused_212_);
v___x_188_ = v_impl_80_;
v_isShared_189_ = v_isSharedCheck_209_;
goto v_resetjp_187_;
}
else
{
lean_inc(v_v_186_);
lean_inc(v_k_185_);
lean_dec(v_impl_80_);
v___x_188_ = lean_box(0);
v_isShared_189_ = v_isSharedCheck_209_;
goto v_resetjp_187_;
}
v_resetjp_187_:
{
lean_object* v_k_190_; lean_object* v_v_191_; lean_object* v___x_193_; uint8_t v_isShared_194_; uint8_t v_isSharedCheck_205_; 
v_k_190_ = lean_ctor_get(v_r_184_, 1);
v_v_191_ = lean_ctor_get(v_r_184_, 2);
v_isSharedCheck_205_ = !lean_is_exclusive(v_r_184_);
if (v_isSharedCheck_205_ == 0)
{
lean_object* v_unused_206_; lean_object* v_unused_207_; lean_object* v_unused_208_; 
v_unused_206_ = lean_ctor_get(v_r_184_, 4);
lean_dec(v_unused_206_);
v_unused_207_ = lean_ctor_get(v_r_184_, 3);
lean_dec(v_unused_207_);
v_unused_208_ = lean_ctor_get(v_r_184_, 0);
lean_dec(v_unused_208_);
v___x_193_ = v_r_184_;
v_isShared_194_ = v_isSharedCheck_205_;
goto v_resetjp_192_;
}
else
{
lean_inc(v_v_191_);
lean_inc(v_k_190_);
lean_dec(v_r_184_);
v___x_193_ = lean_box(0);
v_isShared_194_ = v_isSharedCheck_205_;
goto v_resetjp_192_;
}
v_resetjp_192_:
{
lean_object* v___x_195_; lean_object* v___x_197_; 
v___x_195_ = lean_unsigned_to_nat(3u);
if (v_isShared_194_ == 0)
{
lean_ctor_set(v___x_193_, 4, v_l_167_);
lean_ctor_set(v___x_193_, 3, v_l_167_);
lean_ctor_set(v___x_193_, 2, v_v_186_);
lean_ctor_set(v___x_193_, 1, v_k_185_);
lean_ctor_set(v___x_193_, 0, v___x_81_);
v___x_197_ = v___x_193_;
goto v_reusejp_196_;
}
else
{
lean_object* v_reuseFailAlloc_204_; 
v_reuseFailAlloc_204_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_204_, 0, v___x_81_);
lean_ctor_set(v_reuseFailAlloc_204_, 1, v_k_185_);
lean_ctor_set(v_reuseFailAlloc_204_, 2, v_v_186_);
lean_ctor_set(v_reuseFailAlloc_204_, 3, v_l_167_);
lean_ctor_set(v_reuseFailAlloc_204_, 4, v_l_167_);
v___x_197_ = v_reuseFailAlloc_204_;
goto v_reusejp_196_;
}
v_reusejp_196_:
{
lean_object* v___x_199_; 
if (v_isShared_189_ == 0)
{
lean_ctor_set(v___x_188_, 4, v_l_167_);
lean_ctor_set(v___x_188_, 2, v_v_73_);
lean_ctor_set(v___x_188_, 1, v_k_72_);
lean_ctor_set(v___x_188_, 0, v___x_81_);
v___x_199_ = v___x_188_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_203_; 
v_reuseFailAlloc_203_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_203_, 0, v___x_81_);
lean_ctor_set(v_reuseFailAlloc_203_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_203_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_203_, 3, v_l_167_);
lean_ctor_set(v_reuseFailAlloc_203_, 4, v_l_167_);
v___x_199_ = v_reuseFailAlloc_203_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
lean_object* v___x_201_; 
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v___x_199_);
lean_ctor_set(v___x_77_, 3, v___x_197_);
lean_ctor_set(v___x_77_, 2, v_v_191_);
lean_ctor_set(v___x_77_, 1, v_k_190_);
lean_ctor_set(v___x_77_, 0, v___x_195_);
v___x_201_ = v___x_77_;
goto v_reusejp_200_;
}
else
{
lean_object* v_reuseFailAlloc_202_; 
v_reuseFailAlloc_202_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_202_, 0, v___x_195_);
lean_ctor_set(v_reuseFailAlloc_202_, 1, v_k_190_);
lean_ctor_set(v_reuseFailAlloc_202_, 2, v_v_191_);
lean_ctor_set(v_reuseFailAlloc_202_, 3, v___x_197_);
lean_ctor_set(v_reuseFailAlloc_202_, 4, v___x_199_);
v___x_201_ = v_reuseFailAlloc_202_;
goto v_reusejp_200_;
}
v_reusejp_200_:
{
return v___x_201_;
}
}
}
}
}
}
else
{
lean_object* v___x_213_; lean_object* v___x_215_; 
v___x_213_ = lean_unsigned_to_nat(2u);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v_r_184_);
lean_ctor_set(v___x_77_, 3, v_impl_80_);
lean_ctor_set(v___x_77_, 0, v___x_213_);
v___x_215_ = v___x_77_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_216_; 
v_reuseFailAlloc_216_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_216_, 0, v___x_213_);
lean_ctor_set(v_reuseFailAlloc_216_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_216_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_216_, 3, v_impl_80_);
lean_ctor_set(v_reuseFailAlloc_216_, 4, v_r_184_);
v___x_215_ = v_reuseFailAlloc_216_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
return v___x_215_;
}
}
}
}
}
case 1:
{
lean_object* v___x_218_; 
lean_dec(v_v_73_);
lean_dec(v_k_72_);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 2, v_v_69_);
lean_ctor_set(v___x_77_, 1, v_k_68_);
v___x_218_ = v___x_77_;
goto v_reusejp_217_;
}
else
{
lean_object* v_reuseFailAlloc_219_; 
v_reuseFailAlloc_219_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_219_, 0, v_size_71_);
lean_ctor_set(v_reuseFailAlloc_219_, 1, v_k_68_);
lean_ctor_set(v_reuseFailAlloc_219_, 2, v_v_69_);
lean_ctor_set(v_reuseFailAlloc_219_, 3, v_l_74_);
lean_ctor_set(v_reuseFailAlloc_219_, 4, v_r_75_);
v___x_218_ = v_reuseFailAlloc_219_;
goto v_reusejp_217_;
}
v_reusejp_217_:
{
return v___x_218_;
}
}
default: 
{
lean_object* v_impl_220_; lean_object* v___x_221_; 
lean_dec(v_size_71_);
v_impl_220_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(v_k_68_, v_v_69_, v_r_75_);
v___x_221_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_74_) == 0)
{
lean_object* v_size_222_; lean_object* v_size_223_; lean_object* v_k_224_; lean_object* v_v_225_; lean_object* v_l_226_; lean_object* v_r_227_; lean_object* v___x_228_; lean_object* v___x_229_; uint8_t v___x_230_; 
v_size_222_ = lean_ctor_get(v_l_74_, 0);
v_size_223_ = lean_ctor_get(v_impl_220_, 0);
v_k_224_ = lean_ctor_get(v_impl_220_, 1);
v_v_225_ = lean_ctor_get(v_impl_220_, 2);
v_l_226_ = lean_ctor_get(v_impl_220_, 3);
lean_inc(v_l_226_);
v_r_227_ = lean_ctor_get(v_impl_220_, 4);
v___x_228_ = lean_unsigned_to_nat(3u);
v___x_229_ = lean_nat_mul(v___x_228_, v_size_222_);
v___x_230_ = lean_nat_dec_lt(v___x_229_, v_size_223_);
lean_dec(v___x_229_);
if (v___x_230_ == 0)
{
lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_234_; 
lean_dec(v_l_226_);
v___x_231_ = lean_nat_add(v___x_221_, v_size_222_);
v___x_232_ = lean_nat_add(v___x_231_, v_size_223_);
lean_dec(v___x_231_);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v_impl_220_);
lean_ctor_set(v___x_77_, 0, v___x_232_);
v___x_234_ = v___x_77_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v___x_232_);
lean_ctor_set(v_reuseFailAlloc_235_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_235_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_235_, 3, v_l_74_);
lean_ctor_set(v_reuseFailAlloc_235_, 4, v_impl_220_);
v___x_234_ = v_reuseFailAlloc_235_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
return v___x_234_;
}
}
else
{
lean_object* v___x_237_; uint8_t v_isShared_238_; uint8_t v_isSharedCheck_299_; 
lean_inc(v_r_227_);
lean_inc(v_v_225_);
lean_inc(v_k_224_);
lean_inc(v_size_223_);
v_isSharedCheck_299_ = !lean_is_exclusive(v_impl_220_);
if (v_isSharedCheck_299_ == 0)
{
lean_object* v_unused_300_; lean_object* v_unused_301_; lean_object* v_unused_302_; lean_object* v_unused_303_; lean_object* v_unused_304_; 
v_unused_300_ = lean_ctor_get(v_impl_220_, 4);
lean_dec(v_unused_300_);
v_unused_301_ = lean_ctor_get(v_impl_220_, 3);
lean_dec(v_unused_301_);
v_unused_302_ = lean_ctor_get(v_impl_220_, 2);
lean_dec(v_unused_302_);
v_unused_303_ = lean_ctor_get(v_impl_220_, 1);
lean_dec(v_unused_303_);
v_unused_304_ = lean_ctor_get(v_impl_220_, 0);
lean_dec(v_unused_304_);
v___x_237_ = v_impl_220_;
v_isShared_238_ = v_isSharedCheck_299_;
goto v_resetjp_236_;
}
else
{
lean_dec(v_impl_220_);
v___x_237_ = lean_box(0);
v_isShared_238_ = v_isSharedCheck_299_;
goto v_resetjp_236_;
}
v_resetjp_236_:
{
lean_object* v_size_239_; lean_object* v_k_240_; lean_object* v_v_241_; lean_object* v_l_242_; lean_object* v_r_243_; lean_object* v_size_244_; lean_object* v___x_245_; lean_object* v___x_246_; uint8_t v___x_247_; 
v_size_239_ = lean_ctor_get(v_l_226_, 0);
v_k_240_ = lean_ctor_get(v_l_226_, 1);
v_v_241_ = lean_ctor_get(v_l_226_, 2);
v_l_242_ = lean_ctor_get(v_l_226_, 3);
v_r_243_ = lean_ctor_get(v_l_226_, 4);
v_size_244_ = lean_ctor_get(v_r_227_, 0);
v___x_245_ = lean_unsigned_to_nat(2u);
v___x_246_ = lean_nat_mul(v___x_245_, v_size_244_);
v___x_247_ = lean_nat_dec_lt(v_size_239_, v___x_246_);
lean_dec(v___x_246_);
if (v___x_247_ == 0)
{
lean_object* v___x_249_; uint8_t v_isShared_250_; uint8_t v_isSharedCheck_275_; 
lean_inc(v_r_243_);
lean_inc(v_l_242_);
lean_inc(v_v_241_);
lean_inc(v_k_240_);
v_isSharedCheck_275_ = !lean_is_exclusive(v_l_226_);
if (v_isSharedCheck_275_ == 0)
{
lean_object* v_unused_276_; lean_object* v_unused_277_; lean_object* v_unused_278_; lean_object* v_unused_279_; lean_object* v_unused_280_; 
v_unused_276_ = lean_ctor_get(v_l_226_, 4);
lean_dec(v_unused_276_);
v_unused_277_ = lean_ctor_get(v_l_226_, 3);
lean_dec(v_unused_277_);
v_unused_278_ = lean_ctor_get(v_l_226_, 2);
lean_dec(v_unused_278_);
v_unused_279_ = lean_ctor_get(v_l_226_, 1);
lean_dec(v_unused_279_);
v_unused_280_ = lean_ctor_get(v_l_226_, 0);
lean_dec(v_unused_280_);
v___x_249_ = v_l_226_;
v_isShared_250_ = v_isSharedCheck_275_;
goto v_resetjp_248_;
}
else
{
lean_dec(v_l_226_);
v___x_249_ = lean_box(0);
v_isShared_250_ = v_isSharedCheck_275_;
goto v_resetjp_248_;
}
v_resetjp_248_:
{
lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___y_254_; lean_object* v___y_255_; lean_object* v___y_256_; lean_object* v___y_265_; 
v___x_251_ = lean_nat_add(v___x_221_, v_size_222_);
v___x_252_ = lean_nat_add(v___x_251_, v_size_223_);
lean_dec(v_size_223_);
if (lean_obj_tag(v_l_242_) == 0)
{
lean_object* v_size_273_; 
v_size_273_ = lean_ctor_get(v_l_242_, 0);
lean_inc(v_size_273_);
v___y_265_ = v_size_273_;
goto v___jp_264_;
}
else
{
lean_object* v___x_274_; 
v___x_274_ = lean_unsigned_to_nat(0u);
v___y_265_ = v___x_274_;
goto v___jp_264_;
}
v___jp_253_:
{
lean_object* v___x_257_; lean_object* v___x_259_; 
v___x_257_ = lean_nat_add(v___y_255_, v___y_256_);
lean_dec(v___y_256_);
lean_dec(v___y_255_);
if (v_isShared_250_ == 0)
{
lean_ctor_set(v___x_249_, 4, v_r_227_);
lean_ctor_set(v___x_249_, 3, v_r_243_);
lean_ctor_set(v___x_249_, 2, v_v_225_);
lean_ctor_set(v___x_249_, 1, v_k_224_);
lean_ctor_set(v___x_249_, 0, v___x_257_);
v___x_259_ = v___x_249_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_263_; 
v_reuseFailAlloc_263_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_263_, 0, v___x_257_);
lean_ctor_set(v_reuseFailAlloc_263_, 1, v_k_224_);
lean_ctor_set(v_reuseFailAlloc_263_, 2, v_v_225_);
lean_ctor_set(v_reuseFailAlloc_263_, 3, v_r_243_);
lean_ctor_set(v_reuseFailAlloc_263_, 4, v_r_227_);
v___x_259_ = v_reuseFailAlloc_263_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
lean_object* v___x_261_; 
if (v_isShared_238_ == 0)
{
lean_ctor_set(v___x_237_, 4, v___x_259_);
lean_ctor_set(v___x_237_, 3, v___y_254_);
lean_ctor_set(v___x_237_, 2, v_v_241_);
lean_ctor_set(v___x_237_, 1, v_k_240_);
lean_ctor_set(v___x_237_, 0, v___x_252_);
v___x_261_ = v___x_237_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_262_; 
v_reuseFailAlloc_262_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_262_, 0, v___x_252_);
lean_ctor_set(v_reuseFailAlloc_262_, 1, v_k_240_);
lean_ctor_set(v_reuseFailAlloc_262_, 2, v_v_241_);
lean_ctor_set(v_reuseFailAlloc_262_, 3, v___y_254_);
lean_ctor_set(v_reuseFailAlloc_262_, 4, v___x_259_);
v___x_261_ = v_reuseFailAlloc_262_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
return v___x_261_;
}
}
}
v___jp_264_:
{
lean_object* v___x_266_; lean_object* v___x_268_; 
v___x_266_ = lean_nat_add(v___x_251_, v___y_265_);
lean_dec(v___y_265_);
lean_dec(v___x_251_);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v_l_242_);
lean_ctor_set(v___x_77_, 0, v___x_266_);
v___x_268_ = v___x_77_;
goto v_reusejp_267_;
}
else
{
lean_object* v_reuseFailAlloc_272_; 
v_reuseFailAlloc_272_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_272_, 0, v___x_266_);
lean_ctor_set(v_reuseFailAlloc_272_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_272_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_272_, 3, v_l_74_);
lean_ctor_set(v_reuseFailAlloc_272_, 4, v_l_242_);
v___x_268_ = v_reuseFailAlloc_272_;
goto v_reusejp_267_;
}
v_reusejp_267_:
{
lean_object* v___x_269_; 
v___x_269_ = lean_nat_add(v___x_221_, v_size_244_);
if (lean_obj_tag(v_r_243_) == 0)
{
lean_object* v_size_270_; 
v_size_270_ = lean_ctor_get(v_r_243_, 0);
lean_inc(v_size_270_);
v___y_254_ = v___x_268_;
v___y_255_ = v___x_269_;
v___y_256_ = v_size_270_;
goto v___jp_253_;
}
else
{
lean_object* v___x_271_; 
v___x_271_ = lean_unsigned_to_nat(0u);
v___y_254_ = v___x_268_;
v___y_255_ = v___x_269_;
v___y_256_ = v___x_271_;
goto v___jp_253_;
}
}
}
}
}
else
{
lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_285_; 
lean_del_object(v___x_77_);
v___x_281_ = lean_nat_add(v___x_221_, v_size_222_);
v___x_282_ = lean_nat_add(v___x_281_, v_size_223_);
lean_dec(v_size_223_);
v___x_283_ = lean_nat_add(v___x_281_, v_size_239_);
lean_dec(v___x_281_);
lean_inc_ref(v_l_74_);
if (v_isShared_238_ == 0)
{
lean_ctor_set(v___x_237_, 4, v_l_226_);
lean_ctor_set(v___x_237_, 3, v_l_74_);
lean_ctor_set(v___x_237_, 2, v_v_73_);
lean_ctor_set(v___x_237_, 1, v_k_72_);
lean_ctor_set(v___x_237_, 0, v___x_283_);
v___x_285_ = v___x_237_;
goto v_reusejp_284_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v___x_283_);
lean_ctor_set(v_reuseFailAlloc_298_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_298_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_298_, 3, v_l_74_);
lean_ctor_set(v_reuseFailAlloc_298_, 4, v_l_226_);
v___x_285_ = v_reuseFailAlloc_298_;
goto v_reusejp_284_;
}
v_reusejp_284_:
{
lean_object* v___x_287_; uint8_t v_isShared_288_; uint8_t v_isSharedCheck_292_; 
v_isSharedCheck_292_ = !lean_is_exclusive(v_l_74_);
if (v_isSharedCheck_292_ == 0)
{
lean_object* v_unused_293_; lean_object* v_unused_294_; lean_object* v_unused_295_; lean_object* v_unused_296_; lean_object* v_unused_297_; 
v_unused_293_ = lean_ctor_get(v_l_74_, 4);
lean_dec(v_unused_293_);
v_unused_294_ = lean_ctor_get(v_l_74_, 3);
lean_dec(v_unused_294_);
v_unused_295_ = lean_ctor_get(v_l_74_, 2);
lean_dec(v_unused_295_);
v_unused_296_ = lean_ctor_get(v_l_74_, 1);
lean_dec(v_unused_296_);
v_unused_297_ = lean_ctor_get(v_l_74_, 0);
lean_dec(v_unused_297_);
v___x_287_ = v_l_74_;
v_isShared_288_ = v_isSharedCheck_292_;
goto v_resetjp_286_;
}
else
{
lean_dec(v_l_74_);
v___x_287_ = lean_box(0);
v_isShared_288_ = v_isSharedCheck_292_;
goto v_resetjp_286_;
}
v_resetjp_286_:
{
lean_object* v___x_290_; 
if (v_isShared_288_ == 0)
{
lean_ctor_set(v___x_287_, 4, v_r_227_);
lean_ctor_set(v___x_287_, 3, v___x_285_);
lean_ctor_set(v___x_287_, 2, v_v_225_);
lean_ctor_set(v___x_287_, 1, v_k_224_);
lean_ctor_set(v___x_287_, 0, v___x_282_);
v___x_290_ = v___x_287_;
goto v_reusejp_289_;
}
else
{
lean_object* v_reuseFailAlloc_291_; 
v_reuseFailAlloc_291_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_291_, 0, v___x_282_);
lean_ctor_set(v_reuseFailAlloc_291_, 1, v_k_224_);
lean_ctor_set(v_reuseFailAlloc_291_, 2, v_v_225_);
lean_ctor_set(v_reuseFailAlloc_291_, 3, v___x_285_);
lean_ctor_set(v_reuseFailAlloc_291_, 4, v_r_227_);
v___x_290_ = v_reuseFailAlloc_291_;
goto v_reusejp_289_;
}
v_reusejp_289_:
{
return v___x_290_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_305_; 
v_l_305_ = lean_ctor_get(v_impl_220_, 3);
lean_inc(v_l_305_);
if (lean_obj_tag(v_l_305_) == 0)
{
lean_object* v_r_306_; lean_object* v_k_307_; lean_object* v_v_308_; lean_object* v___x_310_; uint8_t v_isShared_311_; uint8_t v_isSharedCheck_331_; 
v_r_306_ = lean_ctor_get(v_impl_220_, 4);
v_k_307_ = lean_ctor_get(v_impl_220_, 1);
v_v_308_ = lean_ctor_get(v_impl_220_, 2);
v_isSharedCheck_331_ = !lean_is_exclusive(v_impl_220_);
if (v_isSharedCheck_331_ == 0)
{
lean_object* v_unused_332_; lean_object* v_unused_333_; 
v_unused_332_ = lean_ctor_get(v_impl_220_, 3);
lean_dec(v_unused_332_);
v_unused_333_ = lean_ctor_get(v_impl_220_, 0);
lean_dec(v_unused_333_);
v___x_310_ = v_impl_220_;
v_isShared_311_ = v_isSharedCheck_331_;
goto v_resetjp_309_;
}
else
{
lean_inc(v_r_306_);
lean_inc(v_v_308_);
lean_inc(v_k_307_);
lean_dec(v_impl_220_);
v___x_310_ = lean_box(0);
v_isShared_311_ = v_isSharedCheck_331_;
goto v_resetjp_309_;
}
v_resetjp_309_:
{
lean_object* v_k_312_; lean_object* v_v_313_; lean_object* v___x_315_; uint8_t v_isShared_316_; uint8_t v_isSharedCheck_327_; 
v_k_312_ = lean_ctor_get(v_l_305_, 1);
v_v_313_ = lean_ctor_get(v_l_305_, 2);
v_isSharedCheck_327_ = !lean_is_exclusive(v_l_305_);
if (v_isSharedCheck_327_ == 0)
{
lean_object* v_unused_328_; lean_object* v_unused_329_; lean_object* v_unused_330_; 
v_unused_328_ = lean_ctor_get(v_l_305_, 4);
lean_dec(v_unused_328_);
v_unused_329_ = lean_ctor_get(v_l_305_, 3);
lean_dec(v_unused_329_);
v_unused_330_ = lean_ctor_get(v_l_305_, 0);
lean_dec(v_unused_330_);
v___x_315_ = v_l_305_;
v_isShared_316_ = v_isSharedCheck_327_;
goto v_resetjp_314_;
}
else
{
lean_inc(v_v_313_);
lean_inc(v_k_312_);
lean_dec(v_l_305_);
v___x_315_ = lean_box(0);
v_isShared_316_ = v_isSharedCheck_327_;
goto v_resetjp_314_;
}
v_resetjp_314_:
{
lean_object* v___x_317_; lean_object* v___x_319_; 
v___x_317_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_306_, 2);
if (v_isShared_316_ == 0)
{
lean_ctor_set(v___x_315_, 4, v_r_306_);
lean_ctor_set(v___x_315_, 3, v_r_306_);
lean_ctor_set(v___x_315_, 2, v_v_73_);
lean_ctor_set(v___x_315_, 1, v_k_72_);
lean_ctor_set(v___x_315_, 0, v___x_221_);
v___x_319_ = v___x_315_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_326_; 
v_reuseFailAlloc_326_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_326_, 0, v___x_221_);
lean_ctor_set(v_reuseFailAlloc_326_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_326_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_326_, 3, v_r_306_);
lean_ctor_set(v_reuseFailAlloc_326_, 4, v_r_306_);
v___x_319_ = v_reuseFailAlloc_326_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
lean_object* v___x_321_; 
lean_inc(v_r_306_);
if (v_isShared_311_ == 0)
{
lean_ctor_set(v___x_310_, 3, v_r_306_);
lean_ctor_set(v___x_310_, 0, v___x_221_);
v___x_321_ = v___x_310_;
goto v_reusejp_320_;
}
else
{
lean_object* v_reuseFailAlloc_325_; 
v_reuseFailAlloc_325_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_325_, 0, v___x_221_);
lean_ctor_set(v_reuseFailAlloc_325_, 1, v_k_307_);
lean_ctor_set(v_reuseFailAlloc_325_, 2, v_v_308_);
lean_ctor_set(v_reuseFailAlloc_325_, 3, v_r_306_);
lean_ctor_set(v_reuseFailAlloc_325_, 4, v_r_306_);
v___x_321_ = v_reuseFailAlloc_325_;
goto v_reusejp_320_;
}
v_reusejp_320_:
{
lean_object* v___x_323_; 
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v___x_321_);
lean_ctor_set(v___x_77_, 3, v___x_319_);
lean_ctor_set(v___x_77_, 2, v_v_313_);
lean_ctor_set(v___x_77_, 1, v_k_312_);
lean_ctor_set(v___x_77_, 0, v___x_317_);
v___x_323_ = v___x_77_;
goto v_reusejp_322_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v___x_317_);
lean_ctor_set(v_reuseFailAlloc_324_, 1, v_k_312_);
lean_ctor_set(v_reuseFailAlloc_324_, 2, v_v_313_);
lean_ctor_set(v_reuseFailAlloc_324_, 3, v___x_319_);
lean_ctor_set(v_reuseFailAlloc_324_, 4, v___x_321_);
v___x_323_ = v_reuseFailAlloc_324_;
goto v_reusejp_322_;
}
v_reusejp_322_:
{
return v___x_323_;
}
}
}
}
}
}
else
{
lean_object* v_r_334_; 
v_r_334_ = lean_ctor_get(v_impl_220_, 4);
lean_inc(v_r_334_);
if (lean_obj_tag(v_r_334_) == 0)
{
lean_object* v_k_335_; lean_object* v_v_336_; lean_object* v___x_338_; uint8_t v_isShared_339_; uint8_t v_isSharedCheck_347_; 
v_k_335_ = lean_ctor_get(v_impl_220_, 1);
v_v_336_ = lean_ctor_get(v_impl_220_, 2);
v_isSharedCheck_347_ = !lean_is_exclusive(v_impl_220_);
if (v_isSharedCheck_347_ == 0)
{
lean_object* v_unused_348_; lean_object* v_unused_349_; lean_object* v_unused_350_; 
v_unused_348_ = lean_ctor_get(v_impl_220_, 4);
lean_dec(v_unused_348_);
v_unused_349_ = lean_ctor_get(v_impl_220_, 3);
lean_dec(v_unused_349_);
v_unused_350_ = lean_ctor_get(v_impl_220_, 0);
lean_dec(v_unused_350_);
v___x_338_ = v_impl_220_;
v_isShared_339_ = v_isSharedCheck_347_;
goto v_resetjp_337_;
}
else
{
lean_inc(v_v_336_);
lean_inc(v_k_335_);
lean_dec(v_impl_220_);
v___x_338_ = lean_box(0);
v_isShared_339_ = v_isSharedCheck_347_;
goto v_resetjp_337_;
}
v_resetjp_337_:
{
lean_object* v___x_340_; lean_object* v___x_342_; 
v___x_340_ = lean_unsigned_to_nat(3u);
if (v_isShared_339_ == 0)
{
lean_ctor_set(v___x_338_, 4, v_l_305_);
lean_ctor_set(v___x_338_, 2, v_v_73_);
lean_ctor_set(v___x_338_, 1, v_k_72_);
lean_ctor_set(v___x_338_, 0, v___x_221_);
v___x_342_ = v___x_338_;
goto v_reusejp_341_;
}
else
{
lean_object* v_reuseFailAlloc_346_; 
v_reuseFailAlloc_346_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_346_, 0, v___x_221_);
lean_ctor_set(v_reuseFailAlloc_346_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_346_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_346_, 3, v_l_305_);
lean_ctor_set(v_reuseFailAlloc_346_, 4, v_l_305_);
v___x_342_ = v_reuseFailAlloc_346_;
goto v_reusejp_341_;
}
v_reusejp_341_:
{
lean_object* v___x_344_; 
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v_r_334_);
lean_ctor_set(v___x_77_, 3, v___x_342_);
lean_ctor_set(v___x_77_, 2, v_v_336_);
lean_ctor_set(v___x_77_, 1, v_k_335_);
lean_ctor_set(v___x_77_, 0, v___x_340_);
v___x_344_ = v___x_77_;
goto v_reusejp_343_;
}
else
{
lean_object* v_reuseFailAlloc_345_; 
v_reuseFailAlloc_345_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_345_, 0, v___x_340_);
lean_ctor_set(v_reuseFailAlloc_345_, 1, v_k_335_);
lean_ctor_set(v_reuseFailAlloc_345_, 2, v_v_336_);
lean_ctor_set(v_reuseFailAlloc_345_, 3, v___x_342_);
lean_ctor_set(v_reuseFailAlloc_345_, 4, v_r_334_);
v___x_344_ = v_reuseFailAlloc_345_;
goto v_reusejp_343_;
}
v_reusejp_343_:
{
return v___x_344_;
}
}
}
}
else
{
lean_object* v___x_351_; lean_object* v___x_353_; 
v___x_351_ = lean_unsigned_to_nat(2u);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 4, v_impl_220_);
lean_ctor_set(v___x_77_, 3, v_r_334_);
lean_ctor_set(v___x_77_, 0, v___x_351_);
v___x_353_ = v___x_77_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_354_; 
v_reuseFailAlloc_354_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_354_, 0, v___x_351_);
lean_ctor_set(v_reuseFailAlloc_354_, 1, v_k_72_);
lean_ctor_set(v_reuseFailAlloc_354_, 2, v_v_73_);
lean_ctor_set(v_reuseFailAlloc_354_, 3, v_r_334_);
lean_ctor_set(v_reuseFailAlloc_354_, 4, v_impl_220_);
v___x_353_ = v_reuseFailAlloc_354_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
return v___x_353_;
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
lean_object* v___x_356_; lean_object* v___x_357_; 
v___x_356_ = lean_unsigned_to_nat(1u);
v___x_357_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_357_, 0, v___x_356_);
lean_ctor_set(v___x_357_, 1, v_k_68_);
lean_ctor_set(v___x_357_, 2, v_v_69_);
lean_ctor_set(v___x_357_, 3, v_t_70_);
lean_ctor_set(v___x_357_, 4, v_t_70_);
return v___x_357_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_RefInfo_toLspRefInfo_spec__1(size_t v_sz_358_, size_t v_i_359_, lean_object* v_bs_360_, lean_object* v___y_361_){
_start:
{
uint8_t v___x_363_; 
v___x_363_ = lean_usize_dec_lt(v_i_359_, v_sz_358_);
if (v___x_363_ == 0)
{
lean_object* v___x_364_; 
v___x_364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_364_, 0, v_bs_360_);
lean_ctor_set(v___x_364_, 1, v___y_361_);
return v___x_364_;
}
else
{
lean_object* v_v_365_; lean_object* v_ci_366_; lean_object* v_range_367_; lean_object* v_toCommandContextInfo_368_; lean_object* v_parentDecl_x3f_369_; lean_object* v___x_370_; lean_object* v_bs_x27_371_; lean_object* v___y_373_; lean_object* v___y_374_; lean_object* v___y_381_; lean_object* v___y_382_; lean_object* v___y_387_; 
v_v_365_ = lean_array_uget_borrowed(v_bs_360_, v_i_359_);
v_ci_366_ = lean_ctor_get(v_v_365_, 4);
v_range_367_ = lean_ctor_get(v_v_365_, 2);
lean_inc_ref(v_range_367_);
v_toCommandContextInfo_368_ = lean_ctor_get(v_ci_366_, 0);
lean_inc_ref(v_toCommandContextInfo_368_);
v_parentDecl_x3f_369_ = lean_ctor_get(v_ci_366_, 1);
lean_inc(v_parentDecl_x3f_369_);
v___x_370_ = lean_unsigned_to_nat(0u);
v_bs_x27_371_ = lean_array_uset(v_bs_360_, v_i_359_, v___x_370_);
if (lean_obj_tag(v_parentDecl_x3f_369_) == 0)
{
lean_object* v___x_407_; 
v___x_407_ = lean_box(0);
v___y_387_ = v___x_407_;
goto v___jp_386_;
}
else
{
lean_object* v_val_408_; lean_object* v___x_409_; lean_object* v___x_410_; 
v_val_408_ = lean_ctor_get(v_parentDecl_x3f_369_, 0);
lean_inc(v_val_408_);
v___x_409_ = l_Lean_Name_toString(v_val_408_, v___x_363_);
v___x_410_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_410_, 0, v___x_409_);
v___y_387_ = v___x_410_;
goto v___jp_386_;
}
v___jp_372_:
{
lean_object* v___x_375_; size_t v___x_376_; size_t v___x_377_; lean_object* v___x_378_; 
v___x_375_ = l_Lean_Lsp_RefInfo_Location_mk(v_range_367_, v___y_373_);
lean_dec(v___y_373_);
lean_dec_ref(v_range_367_);
v___x_376_ = ((size_t)1ULL);
v___x_377_ = lean_usize_add(v_i_359_, v___x_376_);
v___x_378_ = lean_array_uset(v_bs_x27_371_, v_i_359_, v___x_375_);
v_i_359_ = v___x_377_;
v_bs_360_ = v___x_378_;
v___y_361_ = v___y_374_;
goto _start;
}
v___jp_380_:
{
if (lean_obj_tag(v___y_381_) == 1)
{
if (lean_obj_tag(v___y_382_) == 1)
{
lean_object* v_val_383_; lean_object* v_val_384_; lean_object* v___x_385_; 
v_val_383_ = lean_ctor_get(v___y_381_, 0);
v_val_384_ = lean_ctor_get(v___y_382_, 0);
lean_inc(v_val_384_);
lean_dec_ref_known(v___y_382_, 1);
lean_inc(v_val_383_);
v___x_385_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(v_val_383_, v_val_384_, v___y_361_);
v___y_373_ = v___y_381_;
v___y_374_ = v___x_385_;
goto v___jp_372_;
}
else
{
lean_dec(v___y_382_);
v___y_373_ = v___y_381_;
v___y_374_ = v___y_361_;
goto v___jp_372_;
}
}
else
{
lean_dec(v___y_382_);
v___y_373_ = v___y_381_;
v___y_374_ = v___y_361_;
goto v___jp_372_;
}
}
v___jp_386_:
{
lean_object* v_cmdEnv_x3f_388_; 
v_cmdEnv_x3f_388_ = lean_ctor_get(v_toCommandContextInfo_368_, 1);
lean_inc(v_cmdEnv_x3f_388_);
lean_dec_ref(v_toCommandContextInfo_368_);
if (lean_obj_tag(v_cmdEnv_x3f_388_) == 0)
{
lean_object* v___x_389_; 
lean_dec(v_parentDecl_x3f_369_);
v___x_389_ = lean_box(0);
v___y_381_ = v___y_387_;
v___y_382_ = v___x_389_;
goto v___jp_380_;
}
else
{
if (lean_obj_tag(v_parentDecl_x3f_369_) == 0)
{
lean_object* v___x_390_; 
lean_dec_ref_known(v_cmdEnv_x3f_388_, 1);
v___x_390_ = lean_box(0);
v___y_381_ = v___y_387_;
v___y_382_ = v___x_390_;
goto v___jp_380_;
}
else
{
lean_object* v_val_391_; lean_object* v_val_392_; lean_object* v___x_393_; lean_object* v___x_394_; uint8_t v___x_395_; lean_object* v___x_396_; 
v_val_391_ = lean_ctor_get(v_cmdEnv_x3f_388_, 0);
lean_inc(v_val_391_);
lean_dec_ref_known(v_cmdEnv_x3f_388_, 1);
v_val_392_ = lean_ctor_get(v_parentDecl_x3f_369_, 0);
lean_inc(v_val_392_);
lean_dec_ref_known(v_parentDecl_x3f_369_, 1);
v___x_393_ = l_Lean_declRangeExt;
v___x_394_ = lean_box(1);
v___x_395_ = 0;
v___x_396_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_393_, v_val_391_, v_val_392_, v___x_394_, v___x_395_);
if (lean_obj_tag(v___x_396_) == 0)
{
lean_object* v___x_397_; 
v___x_397_ = lean_box(0);
v___y_381_ = v___y_387_;
v___y_382_ = v___x_397_;
goto v___jp_380_;
}
else
{
lean_object* v_val_398_; lean_object* v___x_400_; uint8_t v_isShared_401_; uint8_t v_isSharedCheck_406_; 
v_val_398_ = lean_ctor_get(v___x_396_, 0);
v_isSharedCheck_406_ = !lean_is_exclusive(v___x_396_);
if (v_isSharedCheck_406_ == 0)
{
v___x_400_ = v___x_396_;
v_isShared_401_ = v_isSharedCheck_406_;
goto v_resetjp_399_;
}
else
{
lean_inc(v_val_398_);
lean_dec(v___x_396_);
v___x_400_ = lean_box(0);
v_isShared_401_ = v_isSharedCheck_406_;
goto v_resetjp_399_;
}
v_resetjp_399_:
{
lean_object* v___x_402_; lean_object* v___x_404_; 
v___x_402_ = l_Lean_Lsp_DeclInfo_ofDeclarationRanges(v_val_398_);
lean_dec(v_val_398_);
if (v_isShared_401_ == 0)
{
lean_ctor_set(v___x_400_, 0, v___x_402_);
v___x_404_ = v___x_400_;
goto v_reusejp_403_;
}
else
{
lean_object* v_reuseFailAlloc_405_; 
v_reuseFailAlloc_405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_405_, 0, v___x_402_);
v___x_404_ = v_reuseFailAlloc_405_;
goto v_reusejp_403_;
}
v_reusejp_403_:
{
v___y_381_ = v___y_387_;
v___y_382_ = v___x_404_;
goto v___jp_380_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_RefInfo_toLspRefInfo_spec__1___boxed(lean_object* v_sz_411_, lean_object* v_i_412_, lean_object* v_bs_413_, lean_object* v___y_414_, lean_object* v___y_415_){
_start:
{
size_t v_sz_boxed_416_; size_t v_i_boxed_417_; lean_object* v_res_418_; 
v_sz_boxed_416_ = lean_unbox_usize(v_sz_411_);
lean_dec(v_sz_411_);
v_i_boxed_417_ = lean_unbox_usize(v_i_412_);
lean_dec(v_i_412_);
v_res_418_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_RefInfo_toLspRefInfo_spec__1(v_sz_boxed_416_, v_i_boxed_417_, v_bs_413_, v___y_414_);
return v_res_418_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RefInfo_toLspRefInfo(lean_object* v_i_419_, lean_object* v_a_420_){
_start:
{
lean_object* v_definition_422_; lean_object* v_usages_423_; lean_object* v___x_425_; uint8_t v_isShared_426_; uint8_t v_isSharedCheck_494_; 
v_definition_422_ = lean_ctor_get(v_i_419_, 0);
v_usages_423_ = lean_ctor_get(v_i_419_, 1);
v_isSharedCheck_494_ = !lean_is_exclusive(v_i_419_);
if (v_isSharedCheck_494_ == 0)
{
v___x_425_ = v_i_419_;
v_isShared_426_ = v_isSharedCheck_494_;
goto v_resetjp_424_;
}
else
{
lean_inc(v_usages_423_);
lean_inc(v_definition_422_);
lean_dec(v_i_419_);
v___x_425_ = lean_box(0);
v_isShared_426_ = v_isSharedCheck_494_;
goto v_resetjp_424_;
}
v_resetjp_424_:
{
lean_object* v_fst_428_; lean_object* v_snd_429_; 
if (lean_obj_tag(v_definition_422_) == 0)
{
lean_object* v___x_445_; 
v___x_445_ = lean_box(0);
v_fst_428_ = v___x_445_;
v_snd_429_ = v_a_420_;
goto v___jp_427_;
}
else
{
lean_object* v_val_446_; lean_object* v___x_448_; uint8_t v_isShared_449_; uint8_t v_isSharedCheck_493_; 
v_val_446_ = lean_ctor_get(v_definition_422_, 0);
v_isSharedCheck_493_ = !lean_is_exclusive(v_definition_422_);
if (v_isSharedCheck_493_ == 0)
{
v___x_448_ = v_definition_422_;
v_isShared_449_ = v_isSharedCheck_493_;
goto v_resetjp_447_;
}
else
{
lean_inc(v_val_446_);
lean_dec(v_definition_422_);
v___x_448_ = lean_box(0);
v_isShared_449_ = v_isSharedCheck_493_;
goto v_resetjp_447_;
}
v_resetjp_447_:
{
lean_object* v_range_450_; lean_object* v_ci_451_; lean_object* v___y_453_; lean_object* v___y_454_; lean_object* v___y_460_; lean_object* v___y_461_; lean_object* v_toCommandContextInfo_465_; lean_object* v_parentDecl_x3f_466_; lean_object* v___y_468_; 
v_range_450_ = lean_ctor_get(v_val_446_, 2);
lean_inc_ref(v_range_450_);
v_ci_451_ = lean_ctor_get(v_val_446_, 4);
lean_inc_ref(v_ci_451_);
lean_dec(v_val_446_);
v_toCommandContextInfo_465_ = lean_ctor_get(v_ci_451_, 0);
lean_inc_ref(v_toCommandContextInfo_465_);
v_parentDecl_x3f_466_ = lean_ctor_get(v_ci_451_, 1);
lean_inc(v_parentDecl_x3f_466_);
lean_dec_ref(v_ci_451_);
if (lean_obj_tag(v_parentDecl_x3f_466_) == 0)
{
lean_object* v___x_488_; 
v___x_488_ = lean_box(0);
v___y_468_ = v___x_488_;
goto v___jp_467_;
}
else
{
lean_object* v_val_489_; uint8_t v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; 
v_val_489_ = lean_ctor_get(v_parentDecl_x3f_466_, 0);
v___x_490_ = 1;
lean_inc(v_val_489_);
v___x_491_ = l_Lean_Name_toString(v_val_489_, v___x_490_);
v___x_492_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_492_, 0, v___x_491_);
v___y_468_ = v___x_492_;
goto v___jp_467_;
}
v___jp_452_:
{
lean_object* v___x_455_; lean_object* v___x_457_; 
v___x_455_ = l_Lean_Lsp_RefInfo_Location_mk(v_range_450_, v___y_453_);
lean_dec(v___y_453_);
lean_dec_ref(v_range_450_);
if (v_isShared_449_ == 0)
{
lean_ctor_set(v___x_448_, 0, v___x_455_);
v___x_457_ = v___x_448_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_458_; 
v_reuseFailAlloc_458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_458_, 0, v___x_455_);
v___x_457_ = v_reuseFailAlloc_458_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
v_fst_428_ = v___x_457_;
v_snd_429_ = v___y_454_;
goto v___jp_427_;
}
}
v___jp_459_:
{
if (lean_obj_tag(v___y_460_) == 1)
{
if (lean_obj_tag(v___y_461_) == 1)
{
lean_object* v_val_462_; lean_object* v_val_463_; lean_object* v___x_464_; 
v_val_462_ = lean_ctor_get(v___y_460_, 0);
v_val_463_ = lean_ctor_get(v___y_461_, 0);
lean_inc(v_val_463_);
lean_dec_ref_known(v___y_461_, 1);
lean_inc(v_val_462_);
v___x_464_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(v_val_462_, v_val_463_, v_a_420_);
v___y_453_ = v___y_460_;
v___y_454_ = v___x_464_;
goto v___jp_452_;
}
else
{
lean_dec(v___y_461_);
v___y_453_ = v___y_460_;
v___y_454_ = v_a_420_;
goto v___jp_452_;
}
}
else
{
lean_dec(v___y_461_);
v___y_453_ = v___y_460_;
v___y_454_ = v_a_420_;
goto v___jp_452_;
}
}
v___jp_467_:
{
lean_object* v_cmdEnv_x3f_469_; 
v_cmdEnv_x3f_469_ = lean_ctor_get(v_toCommandContextInfo_465_, 1);
lean_inc(v_cmdEnv_x3f_469_);
lean_dec_ref(v_toCommandContextInfo_465_);
if (lean_obj_tag(v_cmdEnv_x3f_469_) == 0)
{
lean_object* v___x_470_; 
lean_dec(v_parentDecl_x3f_466_);
v___x_470_ = lean_box(0);
v___y_460_ = v___y_468_;
v___y_461_ = v___x_470_;
goto v___jp_459_;
}
else
{
if (lean_obj_tag(v_parentDecl_x3f_466_) == 0)
{
lean_object* v___x_471_; 
lean_dec_ref_known(v_cmdEnv_x3f_469_, 1);
v___x_471_ = lean_box(0);
v___y_460_ = v___y_468_;
v___y_461_ = v___x_471_;
goto v___jp_459_;
}
else
{
lean_object* v_val_472_; lean_object* v_val_473_; lean_object* v___x_474_; lean_object* v___x_475_; uint8_t v___x_476_; lean_object* v___x_477_; 
v_val_472_ = lean_ctor_get(v_cmdEnv_x3f_469_, 0);
lean_inc(v_val_472_);
lean_dec_ref_known(v_cmdEnv_x3f_469_, 1);
v_val_473_ = lean_ctor_get(v_parentDecl_x3f_466_, 0);
lean_inc(v_val_473_);
lean_dec_ref_known(v_parentDecl_x3f_466_, 1);
v___x_474_ = l_Lean_declRangeExt;
v___x_475_ = lean_box(1);
v___x_476_ = 0;
v___x_477_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_474_, v_val_472_, v_val_473_, v___x_475_, v___x_476_);
if (lean_obj_tag(v___x_477_) == 0)
{
lean_object* v___x_478_; 
v___x_478_ = lean_box(0);
v___y_460_ = v___y_468_;
v___y_461_ = v___x_478_;
goto v___jp_459_;
}
else
{
lean_object* v_val_479_; lean_object* v___x_481_; uint8_t v_isShared_482_; uint8_t v_isSharedCheck_487_; 
v_val_479_ = lean_ctor_get(v___x_477_, 0);
v_isSharedCheck_487_ = !lean_is_exclusive(v___x_477_);
if (v_isSharedCheck_487_ == 0)
{
v___x_481_ = v___x_477_;
v_isShared_482_ = v_isSharedCheck_487_;
goto v_resetjp_480_;
}
else
{
lean_inc(v_val_479_);
lean_dec(v___x_477_);
v___x_481_ = lean_box(0);
v_isShared_482_ = v_isSharedCheck_487_;
goto v_resetjp_480_;
}
v_resetjp_480_:
{
lean_object* v___x_483_; lean_object* v___x_485_; 
v___x_483_ = l_Lean_Lsp_DeclInfo_ofDeclarationRanges(v_val_479_);
lean_dec(v_val_479_);
if (v_isShared_482_ == 0)
{
lean_ctor_set(v___x_481_, 0, v___x_483_);
v___x_485_ = v___x_481_;
goto v_reusejp_484_;
}
else
{
lean_object* v_reuseFailAlloc_486_; 
v_reuseFailAlloc_486_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_486_, 0, v___x_483_);
v___x_485_ = v_reuseFailAlloc_486_;
goto v_reusejp_484_;
}
v_reusejp_484_:
{
v___y_460_ = v___y_468_;
v___y_461_ = v___x_485_;
goto v___jp_459_;
}
}
}
}
}
}
}
}
v___jp_427_:
{
size_t v_sz_430_; size_t v___x_431_; lean_object* v___x_432_; lean_object* v_fst_433_; lean_object* v_snd_434_; lean_object* v___x_436_; uint8_t v_isShared_437_; uint8_t v_isSharedCheck_444_; 
v_sz_430_ = lean_array_size(v_usages_423_);
v___x_431_ = ((size_t)0ULL);
v___x_432_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_RefInfo_toLspRefInfo_spec__1(v_sz_430_, v___x_431_, v_usages_423_, v_snd_429_);
v_fst_433_ = lean_ctor_get(v___x_432_, 0);
v_snd_434_ = lean_ctor_get(v___x_432_, 1);
v_isSharedCheck_444_ = !lean_is_exclusive(v___x_432_);
if (v_isSharedCheck_444_ == 0)
{
v___x_436_ = v___x_432_;
v_isShared_437_ = v_isSharedCheck_444_;
goto v_resetjp_435_;
}
else
{
lean_inc(v_snd_434_);
lean_inc(v_fst_433_);
lean_dec(v___x_432_);
v___x_436_ = lean_box(0);
v_isShared_437_ = v_isSharedCheck_444_;
goto v_resetjp_435_;
}
v_resetjp_435_:
{
lean_object* v___x_439_; 
if (v_isShared_426_ == 0)
{
lean_ctor_set(v___x_425_, 1, v_fst_433_);
lean_ctor_set(v___x_425_, 0, v_fst_428_);
v___x_439_ = v___x_425_;
goto v_reusejp_438_;
}
else
{
lean_object* v_reuseFailAlloc_443_; 
v_reuseFailAlloc_443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_443_, 0, v_fst_428_);
lean_ctor_set(v_reuseFailAlloc_443_, 1, v_fst_433_);
v___x_439_ = v_reuseFailAlloc_443_;
goto v_reusejp_438_;
}
v_reusejp_438_:
{
lean_object* v___x_441_; 
if (v_isShared_437_ == 0)
{
lean_ctor_set(v___x_436_, 0, v___x_439_);
v___x_441_ = v___x_436_;
goto v_reusejp_440_;
}
else
{
lean_object* v_reuseFailAlloc_442_; 
v_reuseFailAlloc_442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_442_, 0, v___x_439_);
lean_ctor_set(v_reuseFailAlloc_442_, 1, v_snd_434_);
v___x_441_ = v_reuseFailAlloc_442_;
goto v_reusejp_440_;
}
v_reusejp_440_:
{
return v___x_441_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RefInfo_toLspRefInfo___boxed(lean_object* v_i_495_, lean_object* v_a_496_, lean_object* v_a_497_){
_start:
{
lean_object* v_res_498_; 
v_res_498_ = l_Lean_Server_RefInfo_toLspRefInfo(v_i_495_, v_a_496_);
return v_res_498_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0(lean_object* v_00_u03b2_499_, lean_object* v_k_500_, lean_object* v_v_501_, lean_object* v_t_502_, lean_object* v_hl_503_){
_start:
{
lean_object* v___x_504_; 
v___x_504_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(v_k_500_, v_v_501_, v_t_502_);
return v___x_504_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg___lam__0(lean_object* v_ref_505_, lean_object* v_x_506_){
_start:
{
if (lean_obj_tag(v_x_506_) == 0)
{
lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; 
v___x_507_ = ((lean_object*)(l_Lean_Server_RefInfo_empty));
v___x_508_ = l_Lean_Server_RefInfo_addRef(v___x_507_, v_ref_505_);
v___x_509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_509_, 0, v___x_508_);
return v___x_509_;
}
else
{
lean_object* v_val_510_; lean_object* v___x_512_; uint8_t v_isShared_513_; uint8_t v_isSharedCheck_518_; 
v_val_510_ = lean_ctor_get(v_x_506_, 0);
v_isSharedCheck_518_ = !lean_is_exclusive(v_x_506_);
if (v_isSharedCheck_518_ == 0)
{
v___x_512_ = v_x_506_;
v_isShared_513_ = v_isSharedCheck_518_;
goto v_resetjp_511_;
}
else
{
lean_inc(v_val_510_);
lean_dec(v_x_506_);
v___x_512_ = lean_box(0);
v_isShared_513_ = v_isSharedCheck_518_;
goto v_resetjp_511_;
}
v_resetjp_511_:
{
lean_object* v___x_514_; lean_object* v___x_516_; 
v___x_514_ = l_Lean_Server_RefInfo_addRef(v_val_510_, v_ref_505_);
if (v_isShared_513_ == 0)
{
lean_ctor_set(v___x_512_, 0, v___x_514_);
v___x_516_ = v___x_512_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v___x_514_);
v___x_516_ = v_reuseFailAlloc_517_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
return v___x_516_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg(lean_object* v_ref_519_, lean_object* v_k_520_, lean_object* v_t_521_){
_start:
{
if (lean_obj_tag(v_t_521_) == 0)
{
lean_object* v_size_522_; lean_object* v_k_523_; lean_object* v_v_524_; lean_object* v_l_525_; lean_object* v_r_526_; lean_object* v___x_528_; uint8_t v_isShared_529_; uint8_t v_isSharedCheck_541_; 
v_size_522_ = lean_ctor_get(v_t_521_, 0);
v_k_523_ = lean_ctor_get(v_t_521_, 1);
v_v_524_ = lean_ctor_get(v_t_521_, 2);
v_l_525_ = lean_ctor_get(v_t_521_, 3);
v_r_526_ = lean_ctor_get(v_t_521_, 4);
v_isSharedCheck_541_ = !lean_is_exclusive(v_t_521_);
if (v_isSharedCheck_541_ == 0)
{
v___x_528_ = v_t_521_;
v_isShared_529_ = v_isSharedCheck_541_;
goto v_resetjp_527_;
}
else
{
lean_inc(v_r_526_);
lean_inc(v_l_525_);
lean_inc(v_v_524_);
lean_inc(v_k_523_);
lean_inc(v_size_522_);
lean_dec(v_t_521_);
v___x_528_ = lean_box(0);
v_isShared_529_ = v_isSharedCheck_541_;
goto v_resetjp_527_;
}
v_resetjp_527_:
{
uint8_t v___x_530_; 
v___x_530_ = l_Lean_Lsp_instOrdRefIdent_ord(v_k_520_, v_k_523_);
switch(v___x_530_)
{
case 0:
{
lean_object* v_impl_531_; lean_object* v___x_532_; 
lean_del_object(v___x_528_);
lean_dec(v_size_522_);
v_impl_531_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg(v_ref_519_, v_k_520_, v_l_525_);
v___x_532_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_523_, v_v_524_, v_impl_531_, v_r_526_);
return v___x_532_;
}
case 1:
{
lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v_val_535_; lean_object* v___x_537_; 
lean_dec(v_k_523_);
v___x_533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_533_, 0, v_v_524_);
v___x_534_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg___lam__0(v_ref_519_, v___x_533_);
v_val_535_ = lean_ctor_get(v___x_534_, 0);
lean_inc(v_val_535_);
lean_dec(v___x_534_);
if (v_isShared_529_ == 0)
{
lean_ctor_set(v___x_528_, 2, v_val_535_);
lean_ctor_set(v___x_528_, 1, v_k_520_);
v___x_537_ = v___x_528_;
goto v_reusejp_536_;
}
else
{
lean_object* v_reuseFailAlloc_538_; 
v_reuseFailAlloc_538_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_538_, 0, v_size_522_);
lean_ctor_set(v_reuseFailAlloc_538_, 1, v_k_520_);
lean_ctor_set(v_reuseFailAlloc_538_, 2, v_val_535_);
lean_ctor_set(v_reuseFailAlloc_538_, 3, v_l_525_);
lean_ctor_set(v_reuseFailAlloc_538_, 4, v_r_526_);
v___x_537_ = v_reuseFailAlloc_538_;
goto v_reusejp_536_;
}
v_reusejp_536_:
{
return v___x_537_;
}
}
default: 
{
lean_object* v_impl_539_; lean_object* v___x_540_; 
lean_del_object(v___x_528_);
lean_dec(v_size_522_);
v_impl_539_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg(v_ref_519_, v_k_520_, v_r_526_);
v___x_540_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_523_, v_v_524_, v_l_525_, v_impl_539_);
return v___x_540_;
}
}
}
}
else
{
lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v_val_544_; lean_object* v___x_545_; lean_object* v___x_546_; 
v___x_542_ = lean_box(0);
v___x_543_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg___lam__0(v_ref_519_, v___x_542_);
v_val_544_ = lean_ctor_get(v___x_543_, 0);
lean_inc(v_val_544_);
lean_dec(v___x_543_);
v___x_545_ = lean_unsigned_to_nat(1u);
v___x_546_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_546_, 0, v___x_545_);
lean_ctor_set(v___x_546_, 1, v_k_520_);
lean_ctor_set(v___x_546_, 2, v_val_544_);
lean_ctor_set(v___x_546_, 3, v_t_521_);
lean_ctor_set(v___x_546_, 4, v_t_521_);
return v___x_546_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ModuleRefs_addRef(lean_object* v_self_547_, lean_object* v_ref_548_){
_start:
{
lean_object* v_ident_549_; lean_object* v___x_550_; 
v_ident_549_ = lean_ctor_get(v_ref_548_, 0);
lean_inc_ref(v_ident_549_);
v___x_550_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg(v_ref_548_, v_ident_549_, v_self_547_);
return v___x_550_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0(lean_object* v_ref_551_, lean_object* v_k_552_, lean_object* v_t_553_, lean_object* v_hl_554_){
_start:
{
lean_object* v___x_555_; 
v___x_555_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Server_ModuleRefs_addRef_spec__0___redArg(v_ref_551_, v_k_552_, v_t_553_);
return v___x_555_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(lean_object* v_k_556_, lean_object* v_v_557_, lean_object* v_t_558_){
_start:
{
if (lean_obj_tag(v_t_558_) == 0)
{
lean_object* v_size_559_; lean_object* v_k_560_; lean_object* v_v_561_; lean_object* v_l_562_; lean_object* v_r_563_; lean_object* v___x_565_; uint8_t v_isShared_566_; uint8_t v_isSharedCheck_843_; 
v_size_559_ = lean_ctor_get(v_t_558_, 0);
v_k_560_ = lean_ctor_get(v_t_558_, 1);
v_v_561_ = lean_ctor_get(v_t_558_, 2);
v_l_562_ = lean_ctor_get(v_t_558_, 3);
v_r_563_ = lean_ctor_get(v_t_558_, 4);
v_isSharedCheck_843_ = !lean_is_exclusive(v_t_558_);
if (v_isSharedCheck_843_ == 0)
{
v___x_565_ = v_t_558_;
v_isShared_566_ = v_isSharedCheck_843_;
goto v_resetjp_564_;
}
else
{
lean_inc(v_r_563_);
lean_inc(v_l_562_);
lean_inc(v_v_561_);
lean_inc(v_k_560_);
lean_inc(v_size_559_);
lean_dec(v_t_558_);
v___x_565_ = lean_box(0);
v_isShared_566_ = v_isSharedCheck_843_;
goto v_resetjp_564_;
}
v_resetjp_564_:
{
uint8_t v___x_567_; 
v___x_567_ = l_Lean_Lsp_instOrdRefIdent_ord(v_k_556_, v_k_560_);
switch(v___x_567_)
{
case 0:
{
lean_object* v_impl_568_; lean_object* v___x_569_; 
lean_dec(v_size_559_);
v_impl_568_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(v_k_556_, v_v_557_, v_l_562_);
v___x_569_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_563_) == 0)
{
lean_object* v_size_570_; lean_object* v_size_571_; lean_object* v_k_572_; lean_object* v_v_573_; lean_object* v_l_574_; lean_object* v_r_575_; lean_object* v___x_576_; lean_object* v___x_577_; uint8_t v___x_578_; 
v_size_570_ = lean_ctor_get(v_r_563_, 0);
v_size_571_ = lean_ctor_get(v_impl_568_, 0);
v_k_572_ = lean_ctor_get(v_impl_568_, 1);
v_v_573_ = lean_ctor_get(v_impl_568_, 2);
v_l_574_ = lean_ctor_get(v_impl_568_, 3);
v_r_575_ = lean_ctor_get(v_impl_568_, 4);
lean_inc(v_r_575_);
v___x_576_ = lean_unsigned_to_nat(3u);
v___x_577_ = lean_nat_mul(v___x_576_, v_size_570_);
v___x_578_ = lean_nat_dec_lt(v___x_577_, v_size_571_);
lean_dec(v___x_577_);
if (v___x_578_ == 0)
{
lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_582_; 
lean_dec(v_r_575_);
v___x_579_ = lean_nat_add(v___x_569_, v_size_571_);
v___x_580_ = lean_nat_add(v___x_579_, v_size_570_);
lean_dec(v___x_579_);
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 3, v_impl_568_);
lean_ctor_set(v___x_565_, 0, v___x_580_);
v___x_582_ = v___x_565_;
goto v_reusejp_581_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v___x_580_);
lean_ctor_set(v_reuseFailAlloc_583_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_583_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_583_, 3, v_impl_568_);
lean_ctor_set(v_reuseFailAlloc_583_, 4, v_r_563_);
v___x_582_ = v_reuseFailAlloc_583_;
goto v_reusejp_581_;
}
v_reusejp_581_:
{
return v___x_582_;
}
}
else
{
lean_object* v___x_585_; uint8_t v_isShared_586_; uint8_t v_isSharedCheck_649_; 
lean_inc(v_l_574_);
lean_inc(v_v_573_);
lean_inc(v_k_572_);
lean_inc(v_size_571_);
v_isSharedCheck_649_ = !lean_is_exclusive(v_impl_568_);
if (v_isSharedCheck_649_ == 0)
{
lean_object* v_unused_650_; lean_object* v_unused_651_; lean_object* v_unused_652_; lean_object* v_unused_653_; lean_object* v_unused_654_; 
v_unused_650_ = lean_ctor_get(v_impl_568_, 4);
lean_dec(v_unused_650_);
v_unused_651_ = lean_ctor_get(v_impl_568_, 3);
lean_dec(v_unused_651_);
v_unused_652_ = lean_ctor_get(v_impl_568_, 2);
lean_dec(v_unused_652_);
v_unused_653_ = lean_ctor_get(v_impl_568_, 1);
lean_dec(v_unused_653_);
v_unused_654_ = lean_ctor_get(v_impl_568_, 0);
lean_dec(v_unused_654_);
v___x_585_ = v_impl_568_;
v_isShared_586_ = v_isSharedCheck_649_;
goto v_resetjp_584_;
}
else
{
lean_dec(v_impl_568_);
v___x_585_ = lean_box(0);
v_isShared_586_ = v_isSharedCheck_649_;
goto v_resetjp_584_;
}
v_resetjp_584_:
{
lean_object* v_size_587_; lean_object* v_size_588_; lean_object* v_k_589_; lean_object* v_v_590_; lean_object* v_l_591_; lean_object* v_r_592_; lean_object* v___x_593_; lean_object* v___x_594_; uint8_t v___x_595_; 
v_size_587_ = lean_ctor_get(v_l_574_, 0);
v_size_588_ = lean_ctor_get(v_r_575_, 0);
v_k_589_ = lean_ctor_get(v_r_575_, 1);
v_v_590_ = lean_ctor_get(v_r_575_, 2);
v_l_591_ = lean_ctor_get(v_r_575_, 3);
v_r_592_ = lean_ctor_get(v_r_575_, 4);
v___x_593_ = lean_unsigned_to_nat(2u);
v___x_594_ = lean_nat_mul(v___x_593_, v_size_587_);
v___x_595_ = lean_nat_dec_lt(v_size_588_, v___x_594_);
lean_dec(v___x_594_);
if (v___x_595_ == 0)
{
lean_object* v___x_597_; uint8_t v_isShared_598_; uint8_t v_isSharedCheck_624_; 
lean_inc(v_r_592_);
lean_inc(v_l_591_);
lean_inc(v_v_590_);
lean_inc(v_k_589_);
v_isSharedCheck_624_ = !lean_is_exclusive(v_r_575_);
if (v_isSharedCheck_624_ == 0)
{
lean_object* v_unused_625_; lean_object* v_unused_626_; lean_object* v_unused_627_; lean_object* v_unused_628_; lean_object* v_unused_629_; 
v_unused_625_ = lean_ctor_get(v_r_575_, 4);
lean_dec(v_unused_625_);
v_unused_626_ = lean_ctor_get(v_r_575_, 3);
lean_dec(v_unused_626_);
v_unused_627_ = lean_ctor_get(v_r_575_, 2);
lean_dec(v_unused_627_);
v_unused_628_ = lean_ctor_get(v_r_575_, 1);
lean_dec(v_unused_628_);
v_unused_629_ = lean_ctor_get(v_r_575_, 0);
lean_dec(v_unused_629_);
v___x_597_ = v_r_575_;
v_isShared_598_ = v_isSharedCheck_624_;
goto v_resetjp_596_;
}
else
{
lean_dec(v_r_575_);
v___x_597_ = lean_box(0);
v_isShared_598_ = v_isSharedCheck_624_;
goto v_resetjp_596_;
}
v_resetjp_596_:
{
lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___y_602_; lean_object* v___y_603_; lean_object* v___y_604_; lean_object* v___x_612_; lean_object* v___y_614_; 
v___x_599_ = lean_nat_add(v___x_569_, v_size_571_);
lean_dec(v_size_571_);
v___x_600_ = lean_nat_add(v___x_599_, v_size_570_);
lean_dec(v___x_599_);
v___x_612_ = lean_nat_add(v___x_569_, v_size_587_);
if (lean_obj_tag(v_l_591_) == 0)
{
lean_object* v_size_622_; 
v_size_622_ = lean_ctor_get(v_l_591_, 0);
lean_inc(v_size_622_);
v___y_614_ = v_size_622_;
goto v___jp_613_;
}
else
{
lean_object* v___x_623_; 
v___x_623_ = lean_unsigned_to_nat(0u);
v___y_614_ = v___x_623_;
goto v___jp_613_;
}
v___jp_601_:
{
lean_object* v___x_605_; lean_object* v___x_607_; 
v___x_605_ = lean_nat_add(v___y_603_, v___y_604_);
lean_dec(v___y_604_);
lean_dec(v___y_603_);
if (v_isShared_598_ == 0)
{
lean_ctor_set(v___x_597_, 4, v_r_563_);
lean_ctor_set(v___x_597_, 3, v_r_592_);
lean_ctor_set(v___x_597_, 2, v_v_561_);
lean_ctor_set(v___x_597_, 1, v_k_560_);
lean_ctor_set(v___x_597_, 0, v___x_605_);
v___x_607_ = v___x_597_;
goto v_reusejp_606_;
}
else
{
lean_object* v_reuseFailAlloc_611_; 
v_reuseFailAlloc_611_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_611_, 0, v___x_605_);
lean_ctor_set(v_reuseFailAlloc_611_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_611_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_611_, 3, v_r_592_);
lean_ctor_set(v_reuseFailAlloc_611_, 4, v_r_563_);
v___x_607_ = v_reuseFailAlloc_611_;
goto v_reusejp_606_;
}
v_reusejp_606_:
{
lean_object* v___x_609_; 
if (v_isShared_586_ == 0)
{
lean_ctor_set(v___x_585_, 4, v___x_607_);
lean_ctor_set(v___x_585_, 3, v___y_602_);
lean_ctor_set(v___x_585_, 2, v_v_590_);
lean_ctor_set(v___x_585_, 1, v_k_589_);
lean_ctor_set(v___x_585_, 0, v___x_600_);
v___x_609_ = v___x_585_;
goto v_reusejp_608_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v___x_600_);
lean_ctor_set(v_reuseFailAlloc_610_, 1, v_k_589_);
lean_ctor_set(v_reuseFailAlloc_610_, 2, v_v_590_);
lean_ctor_set(v_reuseFailAlloc_610_, 3, v___y_602_);
lean_ctor_set(v_reuseFailAlloc_610_, 4, v___x_607_);
v___x_609_ = v_reuseFailAlloc_610_;
goto v_reusejp_608_;
}
v_reusejp_608_:
{
return v___x_609_;
}
}
}
v___jp_613_:
{
lean_object* v___x_615_; lean_object* v___x_617_; 
v___x_615_ = lean_nat_add(v___x_612_, v___y_614_);
lean_dec(v___y_614_);
lean_dec(v___x_612_);
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 4, v_l_591_);
lean_ctor_set(v___x_565_, 3, v_l_574_);
lean_ctor_set(v___x_565_, 2, v_v_573_);
lean_ctor_set(v___x_565_, 1, v_k_572_);
lean_ctor_set(v___x_565_, 0, v___x_615_);
v___x_617_ = v___x_565_;
goto v_reusejp_616_;
}
else
{
lean_object* v_reuseFailAlloc_621_; 
v_reuseFailAlloc_621_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_621_, 0, v___x_615_);
lean_ctor_set(v_reuseFailAlloc_621_, 1, v_k_572_);
lean_ctor_set(v_reuseFailAlloc_621_, 2, v_v_573_);
lean_ctor_set(v_reuseFailAlloc_621_, 3, v_l_574_);
lean_ctor_set(v_reuseFailAlloc_621_, 4, v_l_591_);
v___x_617_ = v_reuseFailAlloc_621_;
goto v_reusejp_616_;
}
v_reusejp_616_:
{
lean_object* v___x_618_; 
v___x_618_ = lean_nat_add(v___x_569_, v_size_570_);
if (lean_obj_tag(v_r_592_) == 0)
{
lean_object* v_size_619_; 
v_size_619_ = lean_ctor_get(v_r_592_, 0);
lean_inc(v_size_619_);
v___y_602_ = v___x_617_;
v___y_603_ = v___x_618_;
v___y_604_ = v_size_619_;
goto v___jp_601_;
}
else
{
lean_object* v___x_620_; 
v___x_620_ = lean_unsigned_to_nat(0u);
v___y_602_ = v___x_617_;
v___y_603_ = v___x_618_;
v___y_604_ = v___x_620_;
goto v___jp_601_;
}
}
}
}
}
else
{
lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_635_; 
lean_del_object(v___x_565_);
v___x_630_ = lean_nat_add(v___x_569_, v_size_571_);
lean_dec(v_size_571_);
v___x_631_ = lean_nat_add(v___x_630_, v_size_570_);
lean_dec(v___x_630_);
v___x_632_ = lean_nat_add(v___x_569_, v_size_570_);
v___x_633_ = lean_nat_add(v___x_632_, v_size_588_);
lean_dec(v___x_632_);
lean_inc_ref(v_r_563_);
if (v_isShared_586_ == 0)
{
lean_ctor_set(v___x_585_, 4, v_r_563_);
lean_ctor_set(v___x_585_, 3, v_r_575_);
lean_ctor_set(v___x_585_, 2, v_v_561_);
lean_ctor_set(v___x_585_, 1, v_k_560_);
lean_ctor_set(v___x_585_, 0, v___x_633_);
v___x_635_ = v___x_585_;
goto v_reusejp_634_;
}
else
{
lean_object* v_reuseFailAlloc_648_; 
v_reuseFailAlloc_648_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_648_, 0, v___x_633_);
lean_ctor_set(v_reuseFailAlloc_648_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_648_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_648_, 3, v_r_575_);
lean_ctor_set(v_reuseFailAlloc_648_, 4, v_r_563_);
v___x_635_ = v_reuseFailAlloc_648_;
goto v_reusejp_634_;
}
v_reusejp_634_:
{
lean_object* v___x_637_; uint8_t v_isShared_638_; uint8_t v_isSharedCheck_642_; 
v_isSharedCheck_642_ = !lean_is_exclusive(v_r_563_);
if (v_isSharedCheck_642_ == 0)
{
lean_object* v_unused_643_; lean_object* v_unused_644_; lean_object* v_unused_645_; lean_object* v_unused_646_; lean_object* v_unused_647_; 
v_unused_643_ = lean_ctor_get(v_r_563_, 4);
lean_dec(v_unused_643_);
v_unused_644_ = lean_ctor_get(v_r_563_, 3);
lean_dec(v_unused_644_);
v_unused_645_ = lean_ctor_get(v_r_563_, 2);
lean_dec(v_unused_645_);
v_unused_646_ = lean_ctor_get(v_r_563_, 1);
lean_dec(v_unused_646_);
v_unused_647_ = lean_ctor_get(v_r_563_, 0);
lean_dec(v_unused_647_);
v___x_637_ = v_r_563_;
v_isShared_638_ = v_isSharedCheck_642_;
goto v_resetjp_636_;
}
else
{
lean_dec(v_r_563_);
v___x_637_ = lean_box(0);
v_isShared_638_ = v_isSharedCheck_642_;
goto v_resetjp_636_;
}
v_resetjp_636_:
{
lean_object* v___x_640_; 
if (v_isShared_638_ == 0)
{
lean_ctor_set(v___x_637_, 4, v___x_635_);
lean_ctor_set(v___x_637_, 3, v_l_574_);
lean_ctor_set(v___x_637_, 2, v_v_573_);
lean_ctor_set(v___x_637_, 1, v_k_572_);
lean_ctor_set(v___x_637_, 0, v___x_631_);
v___x_640_ = v___x_637_;
goto v_reusejp_639_;
}
else
{
lean_object* v_reuseFailAlloc_641_; 
v_reuseFailAlloc_641_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_641_, 0, v___x_631_);
lean_ctor_set(v_reuseFailAlloc_641_, 1, v_k_572_);
lean_ctor_set(v_reuseFailAlloc_641_, 2, v_v_573_);
lean_ctor_set(v_reuseFailAlloc_641_, 3, v_l_574_);
lean_ctor_set(v_reuseFailAlloc_641_, 4, v___x_635_);
v___x_640_ = v_reuseFailAlloc_641_;
goto v_reusejp_639_;
}
v_reusejp_639_:
{
return v___x_640_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_655_; 
v_l_655_ = lean_ctor_get(v_impl_568_, 3);
if (lean_obj_tag(v_l_655_) == 0)
{
lean_object* v_r_656_; lean_object* v_k_657_; lean_object* v_v_658_; lean_object* v___x_660_; uint8_t v_isShared_661_; uint8_t v_isSharedCheck_669_; 
lean_inc_ref(v_l_655_);
v_r_656_ = lean_ctor_get(v_impl_568_, 4);
v_k_657_ = lean_ctor_get(v_impl_568_, 1);
v_v_658_ = lean_ctor_get(v_impl_568_, 2);
v_isSharedCheck_669_ = !lean_is_exclusive(v_impl_568_);
if (v_isSharedCheck_669_ == 0)
{
lean_object* v_unused_670_; lean_object* v_unused_671_; 
v_unused_670_ = lean_ctor_get(v_impl_568_, 3);
lean_dec(v_unused_670_);
v_unused_671_ = lean_ctor_get(v_impl_568_, 0);
lean_dec(v_unused_671_);
v___x_660_ = v_impl_568_;
v_isShared_661_ = v_isSharedCheck_669_;
goto v_resetjp_659_;
}
else
{
lean_inc(v_r_656_);
lean_inc(v_v_658_);
lean_inc(v_k_657_);
lean_dec(v_impl_568_);
v___x_660_ = lean_box(0);
v_isShared_661_ = v_isSharedCheck_669_;
goto v_resetjp_659_;
}
v_resetjp_659_:
{
lean_object* v___x_662_; lean_object* v___x_664_; 
v___x_662_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_656_);
if (v_isShared_661_ == 0)
{
lean_ctor_set(v___x_660_, 3, v_r_656_);
lean_ctor_set(v___x_660_, 2, v_v_561_);
lean_ctor_set(v___x_660_, 1, v_k_560_);
lean_ctor_set(v___x_660_, 0, v___x_569_);
v___x_664_ = v___x_660_;
goto v_reusejp_663_;
}
else
{
lean_object* v_reuseFailAlloc_668_; 
v_reuseFailAlloc_668_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_668_, 0, v___x_569_);
lean_ctor_set(v_reuseFailAlloc_668_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_668_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_668_, 3, v_r_656_);
lean_ctor_set(v_reuseFailAlloc_668_, 4, v_r_656_);
v___x_664_ = v_reuseFailAlloc_668_;
goto v_reusejp_663_;
}
v_reusejp_663_:
{
lean_object* v___x_666_; 
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 4, v___x_664_);
lean_ctor_set(v___x_565_, 3, v_l_655_);
lean_ctor_set(v___x_565_, 2, v_v_658_);
lean_ctor_set(v___x_565_, 1, v_k_657_);
lean_ctor_set(v___x_565_, 0, v___x_662_);
v___x_666_ = v___x_565_;
goto v_reusejp_665_;
}
else
{
lean_object* v_reuseFailAlloc_667_; 
v_reuseFailAlloc_667_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_667_, 0, v___x_662_);
lean_ctor_set(v_reuseFailAlloc_667_, 1, v_k_657_);
lean_ctor_set(v_reuseFailAlloc_667_, 2, v_v_658_);
lean_ctor_set(v_reuseFailAlloc_667_, 3, v_l_655_);
lean_ctor_set(v_reuseFailAlloc_667_, 4, v___x_664_);
v___x_666_ = v_reuseFailAlloc_667_;
goto v_reusejp_665_;
}
v_reusejp_665_:
{
return v___x_666_;
}
}
}
}
else
{
lean_object* v_r_672_; 
v_r_672_ = lean_ctor_get(v_impl_568_, 4);
lean_inc(v_r_672_);
if (lean_obj_tag(v_r_672_) == 0)
{
lean_object* v_k_673_; lean_object* v_v_674_; lean_object* v___x_676_; uint8_t v_isShared_677_; uint8_t v_isSharedCheck_697_; 
lean_inc(v_l_655_);
v_k_673_ = lean_ctor_get(v_impl_568_, 1);
v_v_674_ = lean_ctor_get(v_impl_568_, 2);
v_isSharedCheck_697_ = !lean_is_exclusive(v_impl_568_);
if (v_isSharedCheck_697_ == 0)
{
lean_object* v_unused_698_; lean_object* v_unused_699_; lean_object* v_unused_700_; 
v_unused_698_ = lean_ctor_get(v_impl_568_, 4);
lean_dec(v_unused_698_);
v_unused_699_ = lean_ctor_get(v_impl_568_, 3);
lean_dec(v_unused_699_);
v_unused_700_ = lean_ctor_get(v_impl_568_, 0);
lean_dec(v_unused_700_);
v___x_676_ = v_impl_568_;
v_isShared_677_ = v_isSharedCheck_697_;
goto v_resetjp_675_;
}
else
{
lean_inc(v_v_674_);
lean_inc(v_k_673_);
lean_dec(v_impl_568_);
v___x_676_ = lean_box(0);
v_isShared_677_ = v_isSharedCheck_697_;
goto v_resetjp_675_;
}
v_resetjp_675_:
{
lean_object* v_k_678_; lean_object* v_v_679_; lean_object* v___x_681_; uint8_t v_isShared_682_; uint8_t v_isSharedCheck_693_; 
v_k_678_ = lean_ctor_get(v_r_672_, 1);
v_v_679_ = lean_ctor_get(v_r_672_, 2);
v_isSharedCheck_693_ = !lean_is_exclusive(v_r_672_);
if (v_isSharedCheck_693_ == 0)
{
lean_object* v_unused_694_; lean_object* v_unused_695_; lean_object* v_unused_696_; 
v_unused_694_ = lean_ctor_get(v_r_672_, 4);
lean_dec(v_unused_694_);
v_unused_695_ = lean_ctor_get(v_r_672_, 3);
lean_dec(v_unused_695_);
v_unused_696_ = lean_ctor_get(v_r_672_, 0);
lean_dec(v_unused_696_);
v___x_681_ = v_r_672_;
v_isShared_682_ = v_isSharedCheck_693_;
goto v_resetjp_680_;
}
else
{
lean_inc(v_v_679_);
lean_inc(v_k_678_);
lean_dec(v_r_672_);
v___x_681_ = lean_box(0);
v_isShared_682_ = v_isSharedCheck_693_;
goto v_resetjp_680_;
}
v_resetjp_680_:
{
lean_object* v___x_683_; lean_object* v___x_685_; 
v___x_683_ = lean_unsigned_to_nat(3u);
if (v_isShared_682_ == 0)
{
lean_ctor_set(v___x_681_, 4, v_l_655_);
lean_ctor_set(v___x_681_, 3, v_l_655_);
lean_ctor_set(v___x_681_, 2, v_v_674_);
lean_ctor_set(v___x_681_, 1, v_k_673_);
lean_ctor_set(v___x_681_, 0, v___x_569_);
v___x_685_ = v___x_681_;
goto v_reusejp_684_;
}
else
{
lean_object* v_reuseFailAlloc_692_; 
v_reuseFailAlloc_692_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_692_, 0, v___x_569_);
lean_ctor_set(v_reuseFailAlloc_692_, 1, v_k_673_);
lean_ctor_set(v_reuseFailAlloc_692_, 2, v_v_674_);
lean_ctor_set(v_reuseFailAlloc_692_, 3, v_l_655_);
lean_ctor_set(v_reuseFailAlloc_692_, 4, v_l_655_);
v___x_685_ = v_reuseFailAlloc_692_;
goto v_reusejp_684_;
}
v_reusejp_684_:
{
lean_object* v___x_687_; 
if (v_isShared_677_ == 0)
{
lean_ctor_set(v___x_676_, 4, v_l_655_);
lean_ctor_set(v___x_676_, 2, v_v_561_);
lean_ctor_set(v___x_676_, 1, v_k_560_);
lean_ctor_set(v___x_676_, 0, v___x_569_);
v___x_687_ = v___x_676_;
goto v_reusejp_686_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v___x_569_);
lean_ctor_set(v_reuseFailAlloc_691_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_691_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_691_, 3, v_l_655_);
lean_ctor_set(v_reuseFailAlloc_691_, 4, v_l_655_);
v___x_687_ = v_reuseFailAlloc_691_;
goto v_reusejp_686_;
}
v_reusejp_686_:
{
lean_object* v___x_689_; 
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 4, v___x_687_);
lean_ctor_set(v___x_565_, 3, v___x_685_);
lean_ctor_set(v___x_565_, 2, v_v_679_);
lean_ctor_set(v___x_565_, 1, v_k_678_);
lean_ctor_set(v___x_565_, 0, v___x_683_);
v___x_689_ = v___x_565_;
goto v_reusejp_688_;
}
else
{
lean_object* v_reuseFailAlloc_690_; 
v_reuseFailAlloc_690_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_690_, 0, v___x_683_);
lean_ctor_set(v_reuseFailAlloc_690_, 1, v_k_678_);
lean_ctor_set(v_reuseFailAlloc_690_, 2, v_v_679_);
lean_ctor_set(v_reuseFailAlloc_690_, 3, v___x_685_);
lean_ctor_set(v_reuseFailAlloc_690_, 4, v___x_687_);
v___x_689_ = v_reuseFailAlloc_690_;
goto v_reusejp_688_;
}
v_reusejp_688_:
{
return v___x_689_;
}
}
}
}
}
}
else
{
lean_object* v___x_701_; lean_object* v___x_703_; 
v___x_701_ = lean_unsigned_to_nat(2u);
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 4, v_r_672_);
lean_ctor_set(v___x_565_, 3, v_impl_568_);
lean_ctor_set(v___x_565_, 0, v___x_701_);
v___x_703_ = v___x_565_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v___x_701_);
lean_ctor_set(v_reuseFailAlloc_704_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_704_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_704_, 3, v_impl_568_);
lean_ctor_set(v_reuseFailAlloc_704_, 4, v_r_672_);
v___x_703_ = v_reuseFailAlloc_704_;
goto v_reusejp_702_;
}
v_reusejp_702_:
{
return v___x_703_;
}
}
}
}
}
case 1:
{
lean_object* v___x_706_; 
lean_dec(v_v_561_);
lean_dec(v_k_560_);
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 2, v_v_557_);
lean_ctor_set(v___x_565_, 1, v_k_556_);
v___x_706_ = v___x_565_;
goto v_reusejp_705_;
}
else
{
lean_object* v_reuseFailAlloc_707_; 
v_reuseFailAlloc_707_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_707_, 0, v_size_559_);
lean_ctor_set(v_reuseFailAlloc_707_, 1, v_k_556_);
lean_ctor_set(v_reuseFailAlloc_707_, 2, v_v_557_);
lean_ctor_set(v_reuseFailAlloc_707_, 3, v_l_562_);
lean_ctor_set(v_reuseFailAlloc_707_, 4, v_r_563_);
v___x_706_ = v_reuseFailAlloc_707_;
goto v_reusejp_705_;
}
v_reusejp_705_:
{
return v___x_706_;
}
}
default: 
{
lean_object* v_impl_708_; lean_object* v___x_709_; 
lean_dec(v_size_559_);
v_impl_708_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(v_k_556_, v_v_557_, v_r_563_);
v___x_709_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_562_) == 0)
{
lean_object* v_size_710_; lean_object* v_size_711_; lean_object* v_k_712_; lean_object* v_v_713_; lean_object* v_l_714_; lean_object* v_r_715_; lean_object* v___x_716_; lean_object* v___x_717_; uint8_t v___x_718_; 
v_size_710_ = lean_ctor_get(v_l_562_, 0);
v_size_711_ = lean_ctor_get(v_impl_708_, 0);
v_k_712_ = lean_ctor_get(v_impl_708_, 1);
v_v_713_ = lean_ctor_get(v_impl_708_, 2);
v_l_714_ = lean_ctor_get(v_impl_708_, 3);
lean_inc(v_l_714_);
v_r_715_ = lean_ctor_get(v_impl_708_, 4);
v___x_716_ = lean_unsigned_to_nat(3u);
v___x_717_ = lean_nat_mul(v___x_716_, v_size_710_);
v___x_718_ = lean_nat_dec_lt(v___x_717_, v_size_711_);
lean_dec(v___x_717_);
if (v___x_718_ == 0)
{
lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_722_; 
lean_dec(v_l_714_);
v___x_719_ = lean_nat_add(v___x_709_, v_size_710_);
v___x_720_ = lean_nat_add(v___x_719_, v_size_711_);
lean_dec(v___x_719_);
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 4, v_impl_708_);
lean_ctor_set(v___x_565_, 0, v___x_720_);
v___x_722_ = v___x_565_;
goto v_reusejp_721_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v___x_720_);
lean_ctor_set(v_reuseFailAlloc_723_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_723_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_723_, 3, v_l_562_);
lean_ctor_set(v_reuseFailAlloc_723_, 4, v_impl_708_);
v___x_722_ = v_reuseFailAlloc_723_;
goto v_reusejp_721_;
}
v_reusejp_721_:
{
return v___x_722_;
}
}
else
{
lean_object* v___x_725_; uint8_t v_isShared_726_; uint8_t v_isSharedCheck_787_; 
lean_inc(v_r_715_);
lean_inc(v_v_713_);
lean_inc(v_k_712_);
lean_inc(v_size_711_);
v_isSharedCheck_787_ = !lean_is_exclusive(v_impl_708_);
if (v_isSharedCheck_787_ == 0)
{
lean_object* v_unused_788_; lean_object* v_unused_789_; lean_object* v_unused_790_; lean_object* v_unused_791_; lean_object* v_unused_792_; 
v_unused_788_ = lean_ctor_get(v_impl_708_, 4);
lean_dec(v_unused_788_);
v_unused_789_ = lean_ctor_get(v_impl_708_, 3);
lean_dec(v_unused_789_);
v_unused_790_ = lean_ctor_get(v_impl_708_, 2);
lean_dec(v_unused_790_);
v_unused_791_ = lean_ctor_get(v_impl_708_, 1);
lean_dec(v_unused_791_);
v_unused_792_ = lean_ctor_get(v_impl_708_, 0);
lean_dec(v_unused_792_);
v___x_725_ = v_impl_708_;
v_isShared_726_ = v_isSharedCheck_787_;
goto v_resetjp_724_;
}
else
{
lean_dec(v_impl_708_);
v___x_725_ = lean_box(0);
v_isShared_726_ = v_isSharedCheck_787_;
goto v_resetjp_724_;
}
v_resetjp_724_:
{
lean_object* v_size_727_; lean_object* v_k_728_; lean_object* v_v_729_; lean_object* v_l_730_; lean_object* v_r_731_; lean_object* v_size_732_; lean_object* v___x_733_; lean_object* v___x_734_; uint8_t v___x_735_; 
v_size_727_ = lean_ctor_get(v_l_714_, 0);
v_k_728_ = lean_ctor_get(v_l_714_, 1);
v_v_729_ = lean_ctor_get(v_l_714_, 2);
v_l_730_ = lean_ctor_get(v_l_714_, 3);
v_r_731_ = lean_ctor_get(v_l_714_, 4);
v_size_732_ = lean_ctor_get(v_r_715_, 0);
v___x_733_ = lean_unsigned_to_nat(2u);
v___x_734_ = lean_nat_mul(v___x_733_, v_size_732_);
v___x_735_ = lean_nat_dec_lt(v_size_727_, v___x_734_);
lean_dec(v___x_734_);
if (v___x_735_ == 0)
{
lean_object* v___x_737_; uint8_t v_isShared_738_; uint8_t v_isSharedCheck_763_; 
lean_inc(v_r_731_);
lean_inc(v_l_730_);
lean_inc(v_v_729_);
lean_inc(v_k_728_);
v_isSharedCheck_763_ = !lean_is_exclusive(v_l_714_);
if (v_isSharedCheck_763_ == 0)
{
lean_object* v_unused_764_; lean_object* v_unused_765_; lean_object* v_unused_766_; lean_object* v_unused_767_; lean_object* v_unused_768_; 
v_unused_764_ = lean_ctor_get(v_l_714_, 4);
lean_dec(v_unused_764_);
v_unused_765_ = lean_ctor_get(v_l_714_, 3);
lean_dec(v_unused_765_);
v_unused_766_ = lean_ctor_get(v_l_714_, 2);
lean_dec(v_unused_766_);
v_unused_767_ = lean_ctor_get(v_l_714_, 1);
lean_dec(v_unused_767_);
v_unused_768_ = lean_ctor_get(v_l_714_, 0);
lean_dec(v_unused_768_);
v___x_737_ = v_l_714_;
v_isShared_738_ = v_isSharedCheck_763_;
goto v_resetjp_736_;
}
else
{
lean_dec(v_l_714_);
v___x_737_ = lean_box(0);
v_isShared_738_ = v_isSharedCheck_763_;
goto v_resetjp_736_;
}
v_resetjp_736_:
{
lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___y_742_; lean_object* v___y_743_; lean_object* v___y_744_; lean_object* v___y_753_; 
v___x_739_ = lean_nat_add(v___x_709_, v_size_710_);
v___x_740_ = lean_nat_add(v___x_739_, v_size_711_);
lean_dec(v_size_711_);
if (lean_obj_tag(v_l_730_) == 0)
{
lean_object* v_size_761_; 
v_size_761_ = lean_ctor_get(v_l_730_, 0);
lean_inc(v_size_761_);
v___y_753_ = v_size_761_;
goto v___jp_752_;
}
else
{
lean_object* v___x_762_; 
v___x_762_ = lean_unsigned_to_nat(0u);
v___y_753_ = v___x_762_;
goto v___jp_752_;
}
v___jp_741_:
{
lean_object* v___x_745_; lean_object* v___x_747_; 
v___x_745_ = lean_nat_add(v___y_743_, v___y_744_);
lean_dec(v___y_744_);
lean_dec(v___y_743_);
if (v_isShared_738_ == 0)
{
lean_ctor_set(v___x_737_, 4, v_r_715_);
lean_ctor_set(v___x_737_, 3, v_r_731_);
lean_ctor_set(v___x_737_, 2, v_v_713_);
lean_ctor_set(v___x_737_, 1, v_k_712_);
lean_ctor_set(v___x_737_, 0, v___x_745_);
v___x_747_ = v___x_737_;
goto v_reusejp_746_;
}
else
{
lean_object* v_reuseFailAlloc_751_; 
v_reuseFailAlloc_751_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_751_, 0, v___x_745_);
lean_ctor_set(v_reuseFailAlloc_751_, 1, v_k_712_);
lean_ctor_set(v_reuseFailAlloc_751_, 2, v_v_713_);
lean_ctor_set(v_reuseFailAlloc_751_, 3, v_r_731_);
lean_ctor_set(v_reuseFailAlloc_751_, 4, v_r_715_);
v___x_747_ = v_reuseFailAlloc_751_;
goto v_reusejp_746_;
}
v_reusejp_746_:
{
lean_object* v___x_749_; 
if (v_isShared_726_ == 0)
{
lean_ctor_set(v___x_725_, 4, v___x_747_);
lean_ctor_set(v___x_725_, 3, v___y_742_);
lean_ctor_set(v___x_725_, 2, v_v_729_);
lean_ctor_set(v___x_725_, 1, v_k_728_);
lean_ctor_set(v___x_725_, 0, v___x_740_);
v___x_749_ = v___x_725_;
goto v_reusejp_748_;
}
else
{
lean_object* v_reuseFailAlloc_750_; 
v_reuseFailAlloc_750_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_750_, 0, v___x_740_);
lean_ctor_set(v_reuseFailAlloc_750_, 1, v_k_728_);
lean_ctor_set(v_reuseFailAlloc_750_, 2, v_v_729_);
lean_ctor_set(v_reuseFailAlloc_750_, 3, v___y_742_);
lean_ctor_set(v_reuseFailAlloc_750_, 4, v___x_747_);
v___x_749_ = v_reuseFailAlloc_750_;
goto v_reusejp_748_;
}
v_reusejp_748_:
{
return v___x_749_;
}
}
}
v___jp_752_:
{
lean_object* v___x_754_; lean_object* v___x_756_; 
v___x_754_ = lean_nat_add(v___x_739_, v___y_753_);
lean_dec(v___y_753_);
lean_dec(v___x_739_);
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 4, v_l_730_);
lean_ctor_set(v___x_565_, 0, v___x_754_);
v___x_756_ = v___x_565_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_760_; 
v_reuseFailAlloc_760_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_760_, 0, v___x_754_);
lean_ctor_set(v_reuseFailAlloc_760_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_760_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_760_, 3, v_l_562_);
lean_ctor_set(v_reuseFailAlloc_760_, 4, v_l_730_);
v___x_756_ = v_reuseFailAlloc_760_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
lean_object* v___x_757_; 
v___x_757_ = lean_nat_add(v___x_709_, v_size_732_);
if (lean_obj_tag(v_r_731_) == 0)
{
lean_object* v_size_758_; 
v_size_758_ = lean_ctor_get(v_r_731_, 0);
lean_inc(v_size_758_);
v___y_742_ = v___x_756_;
v___y_743_ = v___x_757_;
v___y_744_ = v_size_758_;
goto v___jp_741_;
}
else
{
lean_object* v___x_759_; 
v___x_759_ = lean_unsigned_to_nat(0u);
v___y_742_ = v___x_756_;
v___y_743_ = v___x_757_;
v___y_744_ = v___x_759_;
goto v___jp_741_;
}
}
}
}
}
else
{
lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_773_; 
lean_del_object(v___x_565_);
v___x_769_ = lean_nat_add(v___x_709_, v_size_710_);
v___x_770_ = lean_nat_add(v___x_769_, v_size_711_);
lean_dec(v_size_711_);
v___x_771_ = lean_nat_add(v___x_769_, v_size_727_);
lean_dec(v___x_769_);
lean_inc_ref(v_l_562_);
if (v_isShared_726_ == 0)
{
lean_ctor_set(v___x_725_, 4, v_l_714_);
lean_ctor_set(v___x_725_, 3, v_l_562_);
lean_ctor_set(v___x_725_, 2, v_v_561_);
lean_ctor_set(v___x_725_, 1, v_k_560_);
lean_ctor_set(v___x_725_, 0, v___x_771_);
v___x_773_ = v___x_725_;
goto v_reusejp_772_;
}
else
{
lean_object* v_reuseFailAlloc_786_; 
v_reuseFailAlloc_786_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_786_, 0, v___x_771_);
lean_ctor_set(v_reuseFailAlloc_786_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_786_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_786_, 3, v_l_562_);
lean_ctor_set(v_reuseFailAlloc_786_, 4, v_l_714_);
v___x_773_ = v_reuseFailAlloc_786_;
goto v_reusejp_772_;
}
v_reusejp_772_:
{
lean_object* v___x_775_; uint8_t v_isShared_776_; uint8_t v_isSharedCheck_780_; 
v_isSharedCheck_780_ = !lean_is_exclusive(v_l_562_);
if (v_isSharedCheck_780_ == 0)
{
lean_object* v_unused_781_; lean_object* v_unused_782_; lean_object* v_unused_783_; lean_object* v_unused_784_; lean_object* v_unused_785_; 
v_unused_781_ = lean_ctor_get(v_l_562_, 4);
lean_dec(v_unused_781_);
v_unused_782_ = lean_ctor_get(v_l_562_, 3);
lean_dec(v_unused_782_);
v_unused_783_ = lean_ctor_get(v_l_562_, 2);
lean_dec(v_unused_783_);
v_unused_784_ = lean_ctor_get(v_l_562_, 1);
lean_dec(v_unused_784_);
v_unused_785_ = lean_ctor_get(v_l_562_, 0);
lean_dec(v_unused_785_);
v___x_775_ = v_l_562_;
v_isShared_776_ = v_isSharedCheck_780_;
goto v_resetjp_774_;
}
else
{
lean_dec(v_l_562_);
v___x_775_ = lean_box(0);
v_isShared_776_ = v_isSharedCheck_780_;
goto v_resetjp_774_;
}
v_resetjp_774_:
{
lean_object* v___x_778_; 
if (v_isShared_776_ == 0)
{
lean_ctor_set(v___x_775_, 4, v_r_715_);
lean_ctor_set(v___x_775_, 3, v___x_773_);
lean_ctor_set(v___x_775_, 2, v_v_713_);
lean_ctor_set(v___x_775_, 1, v_k_712_);
lean_ctor_set(v___x_775_, 0, v___x_770_);
v___x_778_ = v___x_775_;
goto v_reusejp_777_;
}
else
{
lean_object* v_reuseFailAlloc_779_; 
v_reuseFailAlloc_779_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_779_, 0, v___x_770_);
lean_ctor_set(v_reuseFailAlloc_779_, 1, v_k_712_);
lean_ctor_set(v_reuseFailAlloc_779_, 2, v_v_713_);
lean_ctor_set(v_reuseFailAlloc_779_, 3, v___x_773_);
lean_ctor_set(v_reuseFailAlloc_779_, 4, v_r_715_);
v___x_778_ = v_reuseFailAlloc_779_;
goto v_reusejp_777_;
}
v_reusejp_777_:
{
return v___x_778_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_793_; 
v_l_793_ = lean_ctor_get(v_impl_708_, 3);
lean_inc(v_l_793_);
if (lean_obj_tag(v_l_793_) == 0)
{
lean_object* v_r_794_; lean_object* v_k_795_; lean_object* v_v_796_; lean_object* v___x_798_; uint8_t v_isShared_799_; uint8_t v_isSharedCheck_819_; 
v_r_794_ = lean_ctor_get(v_impl_708_, 4);
v_k_795_ = lean_ctor_get(v_impl_708_, 1);
v_v_796_ = lean_ctor_get(v_impl_708_, 2);
v_isSharedCheck_819_ = !lean_is_exclusive(v_impl_708_);
if (v_isSharedCheck_819_ == 0)
{
lean_object* v_unused_820_; lean_object* v_unused_821_; 
v_unused_820_ = lean_ctor_get(v_impl_708_, 3);
lean_dec(v_unused_820_);
v_unused_821_ = lean_ctor_get(v_impl_708_, 0);
lean_dec(v_unused_821_);
v___x_798_ = v_impl_708_;
v_isShared_799_ = v_isSharedCheck_819_;
goto v_resetjp_797_;
}
else
{
lean_inc(v_r_794_);
lean_inc(v_v_796_);
lean_inc(v_k_795_);
lean_dec(v_impl_708_);
v___x_798_ = lean_box(0);
v_isShared_799_ = v_isSharedCheck_819_;
goto v_resetjp_797_;
}
v_resetjp_797_:
{
lean_object* v_k_800_; lean_object* v_v_801_; lean_object* v___x_803_; uint8_t v_isShared_804_; uint8_t v_isSharedCheck_815_; 
v_k_800_ = lean_ctor_get(v_l_793_, 1);
v_v_801_ = lean_ctor_get(v_l_793_, 2);
v_isSharedCheck_815_ = !lean_is_exclusive(v_l_793_);
if (v_isSharedCheck_815_ == 0)
{
lean_object* v_unused_816_; lean_object* v_unused_817_; lean_object* v_unused_818_; 
v_unused_816_ = lean_ctor_get(v_l_793_, 4);
lean_dec(v_unused_816_);
v_unused_817_ = lean_ctor_get(v_l_793_, 3);
lean_dec(v_unused_817_);
v_unused_818_ = lean_ctor_get(v_l_793_, 0);
lean_dec(v_unused_818_);
v___x_803_ = v_l_793_;
v_isShared_804_ = v_isSharedCheck_815_;
goto v_resetjp_802_;
}
else
{
lean_inc(v_v_801_);
lean_inc(v_k_800_);
lean_dec(v_l_793_);
v___x_803_ = lean_box(0);
v_isShared_804_ = v_isSharedCheck_815_;
goto v_resetjp_802_;
}
v_resetjp_802_:
{
lean_object* v___x_805_; lean_object* v___x_807_; 
v___x_805_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_794_, 2);
if (v_isShared_804_ == 0)
{
lean_ctor_set(v___x_803_, 4, v_r_794_);
lean_ctor_set(v___x_803_, 3, v_r_794_);
lean_ctor_set(v___x_803_, 2, v_v_561_);
lean_ctor_set(v___x_803_, 1, v_k_560_);
lean_ctor_set(v___x_803_, 0, v___x_709_);
v___x_807_ = v___x_803_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_814_; 
v_reuseFailAlloc_814_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_814_, 0, v___x_709_);
lean_ctor_set(v_reuseFailAlloc_814_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_814_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_814_, 3, v_r_794_);
lean_ctor_set(v_reuseFailAlloc_814_, 4, v_r_794_);
v___x_807_ = v_reuseFailAlloc_814_;
goto v_reusejp_806_;
}
v_reusejp_806_:
{
lean_object* v___x_809_; 
lean_inc(v_r_794_);
if (v_isShared_799_ == 0)
{
lean_ctor_set(v___x_798_, 3, v_r_794_);
lean_ctor_set(v___x_798_, 0, v___x_709_);
v___x_809_ = v___x_798_;
goto v_reusejp_808_;
}
else
{
lean_object* v_reuseFailAlloc_813_; 
v_reuseFailAlloc_813_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_813_, 0, v___x_709_);
lean_ctor_set(v_reuseFailAlloc_813_, 1, v_k_795_);
lean_ctor_set(v_reuseFailAlloc_813_, 2, v_v_796_);
lean_ctor_set(v_reuseFailAlloc_813_, 3, v_r_794_);
lean_ctor_set(v_reuseFailAlloc_813_, 4, v_r_794_);
v___x_809_ = v_reuseFailAlloc_813_;
goto v_reusejp_808_;
}
v_reusejp_808_:
{
lean_object* v___x_811_; 
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 4, v___x_809_);
lean_ctor_set(v___x_565_, 3, v___x_807_);
lean_ctor_set(v___x_565_, 2, v_v_801_);
lean_ctor_set(v___x_565_, 1, v_k_800_);
lean_ctor_set(v___x_565_, 0, v___x_805_);
v___x_811_ = v___x_565_;
goto v_reusejp_810_;
}
else
{
lean_object* v_reuseFailAlloc_812_; 
v_reuseFailAlloc_812_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_812_, 0, v___x_805_);
lean_ctor_set(v_reuseFailAlloc_812_, 1, v_k_800_);
lean_ctor_set(v_reuseFailAlloc_812_, 2, v_v_801_);
lean_ctor_set(v_reuseFailAlloc_812_, 3, v___x_807_);
lean_ctor_set(v_reuseFailAlloc_812_, 4, v___x_809_);
v___x_811_ = v_reuseFailAlloc_812_;
goto v_reusejp_810_;
}
v_reusejp_810_:
{
return v___x_811_;
}
}
}
}
}
}
else
{
lean_object* v_r_822_; 
v_r_822_ = lean_ctor_get(v_impl_708_, 4);
lean_inc(v_r_822_);
if (lean_obj_tag(v_r_822_) == 0)
{
lean_object* v_k_823_; lean_object* v_v_824_; lean_object* v___x_826_; uint8_t v_isShared_827_; uint8_t v_isSharedCheck_835_; 
v_k_823_ = lean_ctor_get(v_impl_708_, 1);
v_v_824_ = lean_ctor_get(v_impl_708_, 2);
v_isSharedCheck_835_ = !lean_is_exclusive(v_impl_708_);
if (v_isSharedCheck_835_ == 0)
{
lean_object* v_unused_836_; lean_object* v_unused_837_; lean_object* v_unused_838_; 
v_unused_836_ = lean_ctor_get(v_impl_708_, 4);
lean_dec(v_unused_836_);
v_unused_837_ = lean_ctor_get(v_impl_708_, 3);
lean_dec(v_unused_837_);
v_unused_838_ = lean_ctor_get(v_impl_708_, 0);
lean_dec(v_unused_838_);
v___x_826_ = v_impl_708_;
v_isShared_827_ = v_isSharedCheck_835_;
goto v_resetjp_825_;
}
else
{
lean_inc(v_v_824_);
lean_inc(v_k_823_);
lean_dec(v_impl_708_);
v___x_826_ = lean_box(0);
v_isShared_827_ = v_isSharedCheck_835_;
goto v_resetjp_825_;
}
v_resetjp_825_:
{
lean_object* v___x_828_; lean_object* v___x_830_; 
v___x_828_ = lean_unsigned_to_nat(3u);
if (v_isShared_827_ == 0)
{
lean_ctor_set(v___x_826_, 4, v_l_793_);
lean_ctor_set(v___x_826_, 2, v_v_561_);
lean_ctor_set(v___x_826_, 1, v_k_560_);
lean_ctor_set(v___x_826_, 0, v___x_709_);
v___x_830_ = v___x_826_;
goto v_reusejp_829_;
}
else
{
lean_object* v_reuseFailAlloc_834_; 
v_reuseFailAlloc_834_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_834_, 0, v___x_709_);
lean_ctor_set(v_reuseFailAlloc_834_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_834_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_834_, 3, v_l_793_);
lean_ctor_set(v_reuseFailAlloc_834_, 4, v_l_793_);
v___x_830_ = v_reuseFailAlloc_834_;
goto v_reusejp_829_;
}
v_reusejp_829_:
{
lean_object* v___x_832_; 
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 4, v_r_822_);
lean_ctor_set(v___x_565_, 3, v___x_830_);
lean_ctor_set(v___x_565_, 2, v_v_824_);
lean_ctor_set(v___x_565_, 1, v_k_823_);
lean_ctor_set(v___x_565_, 0, v___x_828_);
v___x_832_ = v___x_565_;
goto v_reusejp_831_;
}
else
{
lean_object* v_reuseFailAlloc_833_; 
v_reuseFailAlloc_833_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_833_, 0, v___x_828_);
lean_ctor_set(v_reuseFailAlloc_833_, 1, v_k_823_);
lean_ctor_set(v_reuseFailAlloc_833_, 2, v_v_824_);
lean_ctor_set(v_reuseFailAlloc_833_, 3, v___x_830_);
lean_ctor_set(v_reuseFailAlloc_833_, 4, v_r_822_);
v___x_832_ = v_reuseFailAlloc_833_;
goto v_reusejp_831_;
}
v_reusejp_831_:
{
return v___x_832_;
}
}
}
}
else
{
lean_object* v___x_839_; lean_object* v___x_841_; 
v___x_839_ = lean_unsigned_to_nat(2u);
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 4, v_impl_708_);
lean_ctor_set(v___x_565_, 3, v_r_822_);
lean_ctor_set(v___x_565_, 0, v___x_839_);
v___x_841_ = v___x_565_;
goto v_reusejp_840_;
}
else
{
lean_object* v_reuseFailAlloc_842_; 
v_reuseFailAlloc_842_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_842_, 0, v___x_839_);
lean_ctor_set(v_reuseFailAlloc_842_, 1, v_k_560_);
lean_ctor_set(v_reuseFailAlloc_842_, 2, v_v_561_);
lean_ctor_set(v_reuseFailAlloc_842_, 3, v_r_822_);
lean_ctor_set(v_reuseFailAlloc_842_, 4, v_impl_708_);
v___x_841_ = v_reuseFailAlloc_842_;
goto v_reusejp_840_;
}
v_reusejp_840_:
{
return v___x_841_;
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
lean_object* v___x_844_; lean_object* v___x_845_; 
v___x_844_ = lean_unsigned_to_nat(1u);
v___x_845_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_845_, 0, v___x_844_);
lean_ctor_set(v___x_845_, 1, v_k_556_);
lean_ctor_set(v___x_845_, 2, v_v_557_);
lean_ctor_set(v___x_845_, 3, v_t_558_);
lean_ctor_set(v___x_845_, 4, v_t_558_);
return v___x_845_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__1(lean_object* v_init_846_, lean_object* v_x_847_, lean_object* v___y_848_){
_start:
{
if (lean_obj_tag(v_x_847_) == 0)
{
lean_object* v_k_850_; lean_object* v_v_851_; lean_object* v_l_852_; lean_object* v_r_853_; lean_object* v___x_854_; lean_object* v_fst_855_; lean_object* v_snd_856_; lean_object* v_a_857_; lean_object* v___x_858_; lean_object* v_fst_859_; lean_object* v_snd_860_; lean_object* v___x_861_; 
v_k_850_ = lean_ctor_get(v_x_847_, 1);
lean_inc(v_k_850_);
v_v_851_ = lean_ctor_get(v_x_847_, 2);
lean_inc(v_v_851_);
v_l_852_ = lean_ctor_get(v_x_847_, 3);
lean_inc(v_l_852_);
v_r_853_ = lean_ctor_get(v_x_847_, 4);
lean_inc(v_r_853_);
lean_dec_ref_known(v_x_847_, 5);
v___x_854_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__1(v_init_846_, v_l_852_, v___y_848_);
v_fst_855_ = lean_ctor_get(v___x_854_, 0);
lean_inc(v_fst_855_);
v_snd_856_ = lean_ctor_get(v___x_854_, 1);
lean_inc(v_snd_856_);
lean_dec_ref(v___x_854_);
v_a_857_ = lean_ctor_get(v_fst_855_, 0);
lean_inc(v_a_857_);
lean_dec(v_fst_855_);
v___x_858_ = l_Lean_Server_RefInfo_toLspRefInfo(v_v_851_, v_snd_856_);
v_fst_859_ = lean_ctor_get(v___x_858_, 0);
lean_inc(v_fst_859_);
v_snd_860_ = lean_ctor_get(v___x_858_, 1);
lean_inc(v_snd_860_);
lean_dec_ref(v___x_858_);
v___x_861_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(v_k_850_, v_fst_859_, v_a_857_);
v_init_846_ = v___x_861_;
v_x_847_ = v_r_853_;
v___y_848_ = v_snd_860_;
goto _start;
}
else
{
lean_object* v___x_863_; lean_object* v___x_864_; 
v___x_863_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_863_, 0, v_init_846_);
v___x_864_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_864_, 0, v___x_863_);
lean_ctor_set(v___x_864_, 1, v___y_848_);
return v___x_864_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__1___boxed(lean_object* v_init_865_, lean_object* v_x_866_, lean_object* v___y_867_, lean_object* v___y_868_){
_start:
{
lean_object* v_res_869_; 
v_res_869_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__1(v_init_865_, v_x_866_, v___y_867_);
return v_res_869_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ModuleRefs_toLspModuleRefs(lean_object* v_refs_870_){
_start:
{
lean_object* v_refs_x27_872_; lean_object* v___x_873_; lean_object* v_fst_874_; lean_object* v_snd_875_; lean_object* v___x_877_; uint8_t v_isShared_878_; uint8_t v_isSharedCheck_885_; 
v_refs_x27_872_ = lean_box(1);
v___x_873_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__1(v_refs_x27_872_, v_refs_870_, v_refs_x27_872_);
v_fst_874_ = lean_ctor_get(v___x_873_, 0);
v_snd_875_ = lean_ctor_get(v___x_873_, 1);
v_isSharedCheck_885_ = !lean_is_exclusive(v___x_873_);
if (v_isSharedCheck_885_ == 0)
{
v___x_877_ = v___x_873_;
v_isShared_878_ = v_isSharedCheck_885_;
goto v_resetjp_876_;
}
else
{
lean_inc(v_snd_875_);
lean_inc(v_fst_874_);
lean_dec(v___x_873_);
v___x_877_ = lean_box(0);
v_isShared_878_ = v_isSharedCheck_885_;
goto v_resetjp_876_;
}
v_resetjp_876_:
{
lean_object* v_d_880_; lean_object* v_a_884_; 
v_a_884_ = lean_ctor_get(v_fst_874_, 0);
lean_inc(v_a_884_);
lean_dec(v_fst_874_);
v_d_880_ = v_a_884_;
goto v___jp_879_;
v___jp_879_:
{
lean_object* v___x_882_; 
if (v_isShared_878_ == 0)
{
lean_ctor_set(v___x_877_, 0, v_d_880_);
v___x_882_ = v___x_877_;
goto v_reusejp_881_;
}
else
{
lean_object* v_reuseFailAlloc_883_; 
v_reuseFailAlloc_883_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_883_, 0, v_d_880_);
lean_ctor_set(v_reuseFailAlloc_883_, 1, v_snd_875_);
v___x_882_ = v_reuseFailAlloc_883_;
goto v_reusejp_881_;
}
v_reusejp_881_:
{
return v___x_882_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ModuleRefs_toLspModuleRefs___boxed(lean_object* v_refs_886_, lean_object* v_a_887_){
_start:
{
lean_object* v_res_888_; 
v_res_888_ = l_Lean_Server_ModuleRefs_toLspModuleRefs(v_refs_886_);
return v_res_888_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0(lean_object* v_00_u03b2_889_, lean_object* v_k_890_, lean_object* v_v_891_, lean_object* v_t_892_, lean_object* v_hl_893_){
_start:
{
lean_object* v___x_894_; 
v___x_894_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(v_k_890_, v_v_891_, v_t_892_);
return v___x_894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_merge(lean_object* v_a_901_, lean_object* v_b_902_){
_start:
{
lean_object* v_definition_x3f_903_; lean_object* v_usages_904_; lean_object* v___y_906_; 
v_definition_x3f_903_ = lean_ctor_get(v_b_902_, 0);
lean_inc(v_definition_x3f_903_);
v_usages_904_ = lean_ctor_get(v_b_902_, 1);
lean_inc_ref(v_usages_904_);
lean_dec_ref(v_b_902_);
if (lean_obj_tag(v_definition_x3f_903_) == 0)
{
lean_object* v_definition_x3f_917_; 
v_definition_x3f_917_ = lean_ctor_get(v_a_901_, 0);
lean_inc(v_definition_x3f_917_);
v___y_906_ = v_definition_x3f_917_;
goto v___jp_905_;
}
else
{
v___y_906_ = v_definition_x3f_903_;
goto v___jp_905_;
}
v___jp_905_:
{
lean_object* v_usages_907_; lean_object* v___x_909_; uint8_t v_isShared_910_; uint8_t v_isSharedCheck_915_; 
v_usages_907_ = lean_ctor_get(v_a_901_, 1);
v_isSharedCheck_915_ = !lean_is_exclusive(v_a_901_);
if (v_isSharedCheck_915_ == 0)
{
lean_object* v_unused_916_; 
v_unused_916_ = lean_ctor_get(v_a_901_, 0);
lean_dec(v_unused_916_);
v___x_909_ = v_a_901_;
v_isShared_910_ = v_isSharedCheck_915_;
goto v_resetjp_908_;
}
else
{
lean_inc(v_usages_907_);
lean_dec(v_a_901_);
v___x_909_ = lean_box(0);
v_isShared_910_ = v_isSharedCheck_915_;
goto v_resetjp_908_;
}
v_resetjp_908_:
{
lean_object* v___x_911_; lean_object* v___x_913_; 
v___x_911_ = l_Array_append___redArg(v_usages_907_, v_usages_904_);
lean_dec_ref(v_usages_904_);
if (v_isShared_910_ == 0)
{
lean_ctor_set(v___x_909_, 1, v___x_911_);
lean_ctor_set(v___x_909_, 0, v___y_906_);
v___x_913_ = v___x_909_;
goto v_reusejp_912_;
}
else
{
lean_object* v_reuseFailAlloc_914_; 
v_reuseFailAlloc_914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_914_, 0, v___y_906_);
lean_ctor_set(v_reuseFailAlloc_914_, 1, v___x_911_);
v___x_913_ = v_reuseFailAlloc_914_;
goto v_reusejp_912_;
}
v_reusejp_912_:
{
return v___x_913_;
}
}
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Server_References_0__Lean_Lsp_RefInfo_findReferenceLocation_x3f_contains(uint8_t v_includeStop_918_, lean_object* v_range_919_, lean_object* v_pos_920_){
_start:
{
lean_object* v_start_921_; lean_object* v_end_922_; uint8_t v___x_923_; 
v_start_921_ = lean_ctor_get(v_range_919_, 0);
v_end_922_ = lean_ctor_get(v_range_919_, 1);
v___x_923_ = l_Lean_Lsp_instOrdPosition_ord(v_start_921_, v_pos_920_);
if (v___x_923_ == 2)
{
uint8_t v___x_924_; 
v___x_924_ = 0;
return v___x_924_;
}
else
{
if (v_includeStop_918_ == 0)
{
uint8_t v___x_925_; 
v___x_925_ = l_Lean_Lsp_instOrdPosition_ord(v_pos_920_, v_end_922_);
if (v___x_925_ == 0)
{
uint8_t v___x_926_; 
v___x_926_ = 1;
return v___x_926_;
}
else
{
return v_includeStop_918_;
}
}
else
{
uint8_t v___x_927_; 
v___x_927_ = l_Lean_Lsp_instOrdPosition_ord(v_pos_920_, v_end_922_);
if (v___x_927_ == 2)
{
uint8_t v___x_928_; 
v___x_928_ = 0;
return v___x_928_;
}
else
{
return v_includeStop_918_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Lsp_RefInfo_findReferenceLocation_x3f_contains___boxed(lean_object* v_includeStop_929_, lean_object* v_range_930_, lean_object* v_pos_931_){
_start:
{
uint8_t v_includeStop_boxed_932_; uint8_t v_res_933_; lean_object* v_r_934_; 
v_includeStop_boxed_932_ = lean_unbox(v_includeStop_929_);
v_res_933_ = l___private_Lean_Server_References_0__Lean_Lsp_RefInfo_findReferenceLocation_x3f_contains(v_includeStop_boxed_932_, v_range_930_, v_pos_931_);
lean_dec_ref(v_pos_931_);
lean_dec_ref(v_range_930_);
v_r_934_ = lean_box(v_res_933_);
return v_r_934_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0(uint8_t v_includeStop_938_, lean_object* v_pos_939_, lean_object* v_as_940_, size_t v_sz_941_, size_t v_i_942_, lean_object* v_b_943_){
_start:
{
uint8_t v___x_944_; 
v___x_944_ = lean_usize_dec_lt(v_i_942_, v_sz_941_);
if (v___x_944_ == 0)
{
lean_object* v___x_945_; 
v___x_945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_945_, 0, v_b_943_);
return v___x_945_;
}
else
{
lean_object* v___x_946_; lean_object* v_a_947_; lean_object* v___x_948_; uint8_t v___x_949_; 
lean_dec_ref(v_b_943_);
v___x_946_ = lean_box(0);
v_a_947_ = lean_array_uget_borrowed(v_as_940_, v_i_942_);
v___x_948_ = l_Lean_Lsp_RefInfo_Location_range(v_a_947_);
v___x_949_ = l___private_Lean_Server_References_0__Lean_Lsp_RefInfo_findReferenceLocation_x3f_contains(v_includeStop_938_, v___x_948_, v_pos_939_);
lean_dec_ref(v___x_948_);
if (v___x_949_ == 0)
{
lean_object* v___x_950_; size_t v___x_951_; size_t v___x_952_; 
v___x_950_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0___closed__0));
v___x_951_ = ((size_t)1ULL);
v___x_952_ = lean_usize_add(v_i_942_, v___x_951_);
v_i_942_ = v___x_952_;
v_b_943_ = v___x_950_;
goto _start;
}
else
{
lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; 
lean_inc(v_a_947_);
v___x_954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_954_, 0, v_a_947_);
v___x_955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_955_, 0, v___x_954_);
lean_ctor_set(v___x_955_, 1, v___x_946_);
v___x_956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_956_, 0, v___x_955_);
return v___x_956_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0___boxed(lean_object* v_includeStop_957_, lean_object* v_pos_958_, lean_object* v_as_959_, lean_object* v_sz_960_, lean_object* v_i_961_, lean_object* v_b_962_){
_start:
{
uint8_t v_includeStop_boxed_963_; size_t v_sz_boxed_964_; size_t v_i_boxed_965_; lean_object* v_res_966_; 
v_includeStop_boxed_963_ = lean_unbox(v_includeStop_957_);
v_sz_boxed_964_ = lean_unbox_usize(v_sz_960_);
lean_dec(v_sz_960_);
v_i_boxed_965_ = lean_unbox_usize(v_i_961_);
lean_dec(v_i_961_);
v_res_966_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0(v_includeStop_boxed_963_, v_pos_958_, v_as_959_, v_sz_boxed_964_, v_i_boxed_965_, v_b_962_);
lean_dec_ref(v_as_959_);
lean_dec_ref(v_pos_958_);
return v_res_966_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_findReferenceLocation_x3f(lean_object* v_self_967_, lean_object* v_pos_968_, uint8_t v_includeStop_969_){
_start:
{
lean_object* v_definition_x3f_970_; lean_object* v_usages_971_; 
v_definition_x3f_970_ = lean_ctor_get(v_self_967_, 0);
v_usages_971_ = lean_ctor_get(v_self_967_, 1);
if (lean_obj_tag(v_definition_x3f_970_) == 1)
{
lean_object* v_val_980_; lean_object* v___x_981_; uint8_t v___x_982_; 
v_val_980_ = lean_ctor_get(v_definition_x3f_970_, 0);
v___x_981_ = l_Lean_Lsp_RefInfo_Location_range(v_val_980_);
v___x_982_ = l___private_Lean_Server_References_0__Lean_Lsp_RefInfo_findReferenceLocation_x3f_contains(v_includeStop_969_, v___x_981_, v_pos_968_);
lean_dec_ref(v___x_981_);
if (v___x_982_ == 0)
{
goto v___jp_972_;
}
else
{
lean_inc_ref(v_definition_x3f_970_);
return v_definition_x3f_970_;
}
}
else
{
goto v___jp_972_;
}
v___jp_972_:
{
lean_object* v___x_973_; lean_object* v___x_974_; size_t v_sz_975_; size_t v___x_976_; lean_object* v___x_977_; 
v___x_973_ = lean_box(0);
v___x_974_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0___closed__0));
v_sz_975_ = lean_array_size(v_usages_971_);
v___x_976_ = ((size_t)0ULL);
v___x_977_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_RefInfo_findReferenceLocation_x3f_spec__0(v_includeStop_969_, v_pos_968_, v_usages_971_, v_sz_975_, v___x_976_, v___x_974_);
if (lean_obj_tag(v___x_977_) == 0)
{
return v___x_973_;
}
else
{
lean_object* v_val_978_; lean_object* v_fst_979_; 
v_val_978_ = lean_ctor_get(v___x_977_, 0);
lean_inc(v_val_978_);
lean_dec_ref_known(v___x_977_, 1);
v_fst_979_ = lean_ctor_get(v_val_978_, 0);
lean_inc(v_fst_979_);
lean_dec(v_val_978_);
if (lean_obj_tag(v_fst_979_) == 0)
{
return v___x_973_;
}
else
{
return v_fst_979_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_findReferenceLocation_x3f___boxed(lean_object* v_self_983_, lean_object* v_pos_984_, lean_object* v_includeStop_985_){
_start:
{
uint8_t v_includeStop_boxed_986_; lean_object* v_res_987_; 
v_includeStop_boxed_986_ = lean_unbox(v_includeStop_985_);
v_res_987_ = l_Lean_Lsp_RefInfo_findReferenceLocation_x3f(v_self_983_, v_pos_984_, v_includeStop_boxed_986_);
lean_dec_ref(v_pos_984_);
lean_dec_ref(v_self_983_);
return v_res_987_;
}
}
LEAN_EXPORT uint8_t l_Lean_Lsp_RefInfo_contains(lean_object* v_self_988_, lean_object* v_pos_989_, uint8_t v_includeStop_990_){
_start:
{
lean_object* v___x_991_; 
v___x_991_ = l_Lean_Lsp_RefInfo_findReferenceLocation_x3f(v_self_988_, v_pos_989_, v_includeStop_990_);
if (lean_obj_tag(v___x_991_) == 0)
{
uint8_t v___x_992_; 
v___x_992_ = 0;
return v___x_992_;
}
else
{
uint8_t v___x_993_; 
lean_dec_ref_known(v___x_991_, 1);
v___x_993_ = 1;
return v___x_993_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_RefInfo_contains___boxed(lean_object* v_self_994_, lean_object* v_pos_995_, lean_object* v_includeStop_996_){
_start:
{
uint8_t v_includeStop_boxed_997_; uint8_t v_res_998_; lean_object* v_r_999_; 
v_includeStop_boxed_997_ = lean_unbox(v_includeStop_996_);
v_res_998_ = l_Lean_Lsp_RefInfo_contains(v_self_994_, v_pos_995_, v_includeStop_boxed_997_);
lean_dec_ref(v_pos_995_);
lean_dec_ref(v_self_994_);
v_r_999_ = lean_box(v_res_998_);
return v_r_999_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findAt_spec__0(lean_object* v_pos_1000_, uint8_t v_includeStop_1001_, lean_object* v_init_1002_, lean_object* v_x_1003_){
_start:
{
if (lean_obj_tag(v_x_1003_) == 0)
{
lean_object* v_k_1004_; lean_object* v_v_1005_; lean_object* v_l_1006_; lean_object* v_r_1007_; lean_object* v___x_1008_; lean_object* v_a_1009_; uint8_t v___x_1010_; 
v_k_1004_ = lean_ctor_get(v_x_1003_, 1);
lean_inc(v_k_1004_);
v_v_1005_ = lean_ctor_get(v_x_1003_, 2);
lean_inc(v_v_1005_);
v_l_1006_ = lean_ctor_get(v_x_1003_, 3);
lean_inc(v_l_1006_);
v_r_1007_ = lean_ctor_get(v_x_1003_, 4);
lean_inc(v_r_1007_);
lean_dec_ref_known(v_x_1003_, 5);
v___x_1008_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findAt_spec__0(v_pos_1000_, v_includeStop_1001_, v_init_1002_, v_l_1006_);
v_a_1009_ = lean_ctor_get(v___x_1008_, 0);
lean_inc(v_a_1009_);
lean_dec_ref(v___x_1008_);
v___x_1010_ = l_Lean_Lsp_RefInfo_contains(v_v_1005_, v_pos_1000_, v_includeStop_1001_);
lean_dec(v_v_1005_);
if (v___x_1010_ == 0)
{
lean_dec(v_k_1004_);
v_init_1002_ = v_a_1009_;
v_x_1003_ = v_r_1007_;
goto _start;
}
else
{
lean_object* v___x_1012_; 
v___x_1012_ = lean_array_push(v_a_1009_, v_k_1004_);
v_init_1002_ = v___x_1012_;
v_x_1003_ = v_r_1007_;
goto _start;
}
}
else
{
lean_object* v___x_1014_; 
v___x_1014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1014_, 0, v_init_1002_);
return v___x_1014_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findAt_spec__0___boxed(lean_object* v_pos_1015_, lean_object* v_includeStop_1016_, lean_object* v_init_1017_, lean_object* v_x_1018_){
_start:
{
uint8_t v_includeStop_boxed_1019_; lean_object* v_res_1020_; 
v_includeStop_boxed_1019_ = lean_unbox(v_includeStop_1016_);
v_res_1020_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findAt_spec__0(v_pos_1015_, v_includeStop_boxed_1019_, v_init_1017_, v_x_1018_);
lean_dec_ref(v_pos_1015_);
return v_res_1020_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ModuleRefs_findAt(lean_object* v_self_1023_, lean_object* v_pos_1024_, uint8_t v_includeStop_1025_){
_start:
{
lean_object* v_result_1026_; lean_object* v___x_1027_; lean_object* v_a_1028_; 
v_result_1026_ = ((lean_object*)(l_Lean_Lsp_ModuleRefs_findAt___closed__0));
v___x_1027_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findAt_spec__0(v_pos_1024_, v_includeStop_1025_, v_result_1026_, v_self_1023_);
v_a_1028_ = lean_ctor_get(v___x_1027_, 0);
lean_inc(v_a_1028_);
lean_dec_ref(v___x_1027_);
return v_a_1028_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ModuleRefs_findAt___boxed(lean_object* v_self_1029_, lean_object* v_pos_1030_, lean_object* v_includeStop_1031_){
_start:
{
uint8_t v_includeStop_boxed_1032_; lean_object* v_res_1033_; 
v_includeStop_boxed_1032_ = lean_unbox(v_includeStop_1031_);
v_res_1033_ = l_Lean_Lsp_ModuleRefs_findAt(v_self_1029_, v_pos_1030_, v_includeStop_boxed_1032_);
lean_dec_ref(v_pos_1030_);
return v_res_1033_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0(lean_object* v_pos_1037_, uint8_t v_includeStop_1038_, lean_object* v_init_1039_, lean_object* v_x_1040_){
_start:
{
lean_object* v_d_1042_; 
if (lean_obj_tag(v_x_1040_) == 0)
{
lean_object* v_v_1045_; lean_object* v_l_1046_; lean_object* v_r_1047_; lean_object* v___x_1048_; lean_object* v_val_1049_; 
v_v_1045_ = lean_ctor_get(v_x_1040_, 2);
v_l_1046_ = lean_ctor_get(v_x_1040_, 3);
v_r_1047_ = lean_ctor_get(v_x_1040_, 4);
v___x_1048_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0(v_pos_1037_, v_includeStop_1038_, v_init_1039_, v_l_1046_);
v_val_1049_ = lean_ctor_get(v___x_1048_, 0);
lean_inc(v_val_1049_);
lean_dec(v___x_1048_);
if (lean_obj_tag(v_val_1049_) == 0)
{
lean_object* v_a_1050_; 
v_a_1050_ = lean_ctor_get(v_val_1049_, 0);
lean_inc(v_a_1050_);
lean_dec_ref_known(v_val_1049_, 1);
v_d_1042_ = v_a_1050_;
goto v___jp_1041_;
}
else
{
lean_object* v___x_1051_; lean_object* v___x_1052_; 
lean_dec_ref_known(v_val_1049_, 1);
v___x_1051_ = lean_box(0);
v___x_1052_ = l_Lean_Lsp_RefInfo_findReferenceLocation_x3f(v_v_1045_, v_pos_1037_, v_includeStop_1038_);
if (lean_obj_tag(v___x_1052_) == 1)
{
lean_object* v_val_1053_; lean_object* v___x_1055_; uint8_t v_isShared_1056_; uint8_t v_isSharedCheck_1062_; 
v_val_1053_ = lean_ctor_get(v___x_1052_, 0);
v_isSharedCheck_1062_ = !lean_is_exclusive(v___x_1052_);
if (v_isSharedCheck_1062_ == 0)
{
v___x_1055_ = v___x_1052_;
v_isShared_1056_ = v_isSharedCheck_1062_;
goto v_resetjp_1054_;
}
else
{
lean_inc(v_val_1053_);
lean_dec(v___x_1052_);
v___x_1055_ = lean_box(0);
v_isShared_1056_ = v_isSharedCheck_1062_;
goto v_resetjp_1054_;
}
v_resetjp_1054_:
{
lean_object* v___x_1057_; lean_object* v___x_1059_; 
v___x_1057_ = l_Lean_Lsp_RefInfo_Location_range(v_val_1053_);
lean_dec(v_val_1053_);
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 0, v___x_1057_);
v___x_1059_ = v___x_1055_;
goto v_reusejp_1058_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v___x_1057_);
v___x_1059_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1058_;
}
v_reusejp_1058_:
{
lean_object* v___x_1060_; 
v___x_1060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1060_, 0, v___x_1059_);
lean_ctor_set(v___x_1060_, 1, v___x_1051_);
v_d_1042_ = v___x_1060_;
goto v___jp_1041_;
}
}
}
else
{
lean_object* v___x_1063_; 
lean_dec(v___x_1052_);
v___x_1063_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0___closed__0));
v_init_1039_ = v___x_1063_;
v_x_1040_ = v_r_1047_;
goto _start;
}
}
}
else
{
lean_object* v___x_1065_; lean_object* v___x_1066_; 
v___x_1065_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1065_, 0, v_init_1039_);
v___x_1066_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1066_, 0, v___x_1065_);
return v___x_1066_;
}
v___jp_1041_:
{
lean_object* v___x_1043_; lean_object* v___x_1044_; 
v___x_1043_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1043_, 0, v_d_1042_);
v___x_1044_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1044_, 0, v___x_1043_);
return v___x_1044_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0___boxed(lean_object* v_pos_1067_, lean_object* v_includeStop_1068_, lean_object* v_init_1069_, lean_object* v_x_1070_){
_start:
{
uint8_t v_includeStop_boxed_1071_; lean_object* v_res_1072_; 
v_includeStop_boxed_1071_ = lean_unbox(v_includeStop_1068_);
v_res_1072_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0(v_pos_1067_, v_includeStop_boxed_1071_, v_init_1069_, v_x_1070_);
lean_dec(v_x_1070_);
lean_dec_ref(v_pos_1067_);
return v_res_1072_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ModuleRefs_findRange_x3f(lean_object* v_self_1073_, lean_object* v_pos_1074_, uint8_t v_includeStop_1075_){
_start:
{
lean_object* v___x_1076_; lean_object* v_val_1078_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v_val_1082_; lean_object* v_a_1083_; 
v___x_1076_ = lean_box(0);
v___x_1080_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0___closed__0));
v___x_1081_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Lsp_ModuleRefs_findRange_x3f_spec__0(v_pos_1074_, v_includeStop_1075_, v___x_1080_, v_self_1073_);
v_val_1082_ = lean_ctor_get(v___x_1081_, 0);
lean_inc(v_val_1082_);
lean_dec(v___x_1081_);
v_a_1083_ = lean_ctor_get(v_val_1082_, 0);
lean_inc(v_a_1083_);
lean_dec(v_val_1082_);
v_val_1078_ = v_a_1083_;
goto v___jp_1077_;
v___jp_1077_:
{
lean_object* v_fst_1079_; 
v_fst_1079_ = lean_ctor_get(v_val_1078_, 0);
lean_inc(v_fst_1079_);
lean_dec_ref(v_val_1078_);
if (lean_obj_tag(v_fst_1079_) == 0)
{
return v___x_1076_;
}
else
{
return v_fst_1079_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ModuleRefs_findRange_x3f___boxed(lean_object* v_self_1084_, lean_object* v_pos_1085_, lean_object* v_includeStop_1086_){
_start:
{
uint8_t v_includeStop_boxed_1087_; lean_object* v_res_1088_; 
v_includeStop_boxed_1087_ = lean_unbox(v_includeStop_1086_);
v_res_1088_ = l_Lean_Lsp_ModuleRefs_findRange_x3f(v_self_1084_, v_pos_1085_, v_includeStop_boxed_1087_);
lean_dec_ref(v_pos_1085_);
lean_dec(v_self_1084_);
return v_res_1088_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1(lean_object* v_compactedIleanPath_1093_){
_start:
{
lean_object* v___x_1095_; lean_object* v___x_1096_; 
v___x_1095_ = ((lean_object*)(l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___closed__0));
v___x_1096_ = lean_compacted_region_read(v_compactedIleanPath_1093_, v___x_1095_);
return v___x_1096_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___boxed(lean_object* v_compactedIleanPath_1097_, lean_object* v_a_1098_){
_start:
{
lean_object* v_res_1099_; 
v_res_1099_ = l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1(v_compactedIleanPath_1097_);
lean_dec_ref(v_compactedIleanPath_1097_);
return v_res_1099_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_loadCompacted_x3f(lean_object* v_ileanPath_1105_){
_start:
{
lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; uint8_t v___x_1110_; 
v___x_1107_ = lean_alloc_closure((void*)(l_instDecidableEqString___boxed), 2, 0);
lean_inc_ref(v_ileanPath_1105_);
v___x_1108_ = l_System_FilePath_extension(v_ileanPath_1105_);
v___x_1109_ = ((lean_object*)(l_Lean_Server_Ilean_loadCompacted_x3f___closed__1));
v___x_1110_ = l_Option_instDecidableEq___redArg(v___x_1107_, v___x_1108_, v___x_1109_);
if (v___x_1110_ == 0)
{
lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; 
v___x_1111_ = ((lean_object*)(l_Lean_Server_Ilean_loadCompacted_x3f___closed__2));
v___x_1112_ = lean_string_append(v___x_1111_, v_ileanPath_1105_);
lean_dec_ref(v_ileanPath_1105_);
v___x_1113_ = ((lean_object*)(l_Lean_Server_Ilean_loadCompacted_x3f___closed__3));
v___x_1114_ = lean_string_append(v___x_1112_, v___x_1113_);
v___x_1115_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1115_, 0, v___x_1114_);
v___x_1116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1116_, 0, v___x_1115_);
return v___x_1116_;
}
else
{
lean_object* v___x_1117_; lean_object* v_compactedIleanPath_1118_; lean_object* v___x_1119_; 
v___x_1117_ = ((lean_object*)(l_Lean_Server_Ilean_compactedExt___closed__0));
lean_inc_ref(v_ileanPath_1105_);
v_compactedIleanPath_1118_ = l_System_FilePath_withExtension(v_ileanPath_1105_, v___x_1117_);
v___x_1119_ = lean_io_metadata(v_compactedIleanPath_1118_);
if (lean_obj_tag(v___x_1119_) == 0)
{
lean_object* v_a_1120_; lean_object* v_modified_1121_; lean_object* v___x_1122_; 
v_a_1120_ = lean_ctor_get(v___x_1119_, 0);
lean_inc(v_a_1120_);
lean_dec_ref_known(v___x_1119_, 1);
v_modified_1121_ = lean_ctor_get(v_a_1120_, 1);
lean_inc_ref(v_modified_1121_);
lean_dec(v_a_1120_);
v___x_1122_ = lean_io_metadata(v_ileanPath_1105_);
lean_dec_ref(v_ileanPath_1105_);
if (lean_obj_tag(v___x_1122_) == 0)
{
lean_object* v_a_1123_; lean_object* v___x_1125_; uint8_t v_isShared_1126_; uint8_t v_isSharedCheck_1153_; 
v_a_1123_ = lean_ctor_get(v___x_1122_, 0);
v_isSharedCheck_1153_ = !lean_is_exclusive(v___x_1122_);
if (v_isSharedCheck_1153_ == 0)
{
v___x_1125_ = v___x_1122_;
v_isShared_1126_ = v_isSharedCheck_1153_;
goto v_resetjp_1124_;
}
else
{
lean_inc(v_a_1123_);
lean_dec(v___x_1122_);
v___x_1125_ = lean_box(0);
v_isShared_1126_ = v_isSharedCheck_1153_;
goto v_resetjp_1124_;
}
v_resetjp_1124_:
{
lean_object* v_modified_1127_; uint8_t v___x_1128_; 
v_modified_1127_ = lean_ctor_get(v_a_1123_, 1);
lean_inc_ref(v_modified_1127_);
lean_dec(v_a_1123_);
v___x_1128_ = l_IO_FS_instOrdSystemTime_ord(v_modified_1121_, v_modified_1127_);
lean_dec_ref(v_modified_1127_);
lean_dec_ref(v_modified_1121_);
if (v___x_1128_ == 0)
{
lean_object* v___x_1129_; lean_object* v___x_1131_; 
lean_dec_ref(v_compactedIleanPath_1118_);
v___x_1129_ = lean_box(0);
if (v_isShared_1126_ == 0)
{
lean_ctor_set(v___x_1125_, 0, v___x_1129_);
v___x_1131_ = v___x_1125_;
goto v_reusejp_1130_;
}
else
{
lean_object* v_reuseFailAlloc_1132_; 
v_reuseFailAlloc_1132_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1132_, 0, v___x_1129_);
v___x_1131_ = v_reuseFailAlloc_1132_;
goto v_reusejp_1130_;
}
v_reusejp_1130_:
{
return v___x_1131_;
}
}
else
{
lean_object* v___x_1133_; lean_object* v___x_1134_; 
lean_del_object(v___x_1125_);
v___x_1133_ = ((lean_object*)(l___private_Lean_Server_References_0__Lean_Server_Ilean_loadCompacted_x3f_unsafe__1___closed__0));
v___x_1134_ = lean_compacted_region_read(v_compactedIleanPath_1118_, v___x_1133_);
lean_dec_ref(v_compactedIleanPath_1118_);
if (lean_obj_tag(v___x_1134_) == 0)
{
lean_object* v_a_1135_; lean_object* v___x_1137_; uint8_t v_isShared_1138_; uint8_t v_isSharedCheck_1144_; 
v_a_1135_ = lean_ctor_get(v___x_1134_, 0);
v_isSharedCheck_1144_ = !lean_is_exclusive(v___x_1134_);
if (v_isSharedCheck_1144_ == 0)
{
v___x_1137_ = v___x_1134_;
v_isShared_1138_ = v_isSharedCheck_1144_;
goto v_resetjp_1136_;
}
else
{
lean_inc(v_a_1135_);
lean_dec(v___x_1134_);
v___x_1137_ = lean_box(0);
v_isShared_1138_ = v_isSharedCheck_1144_;
goto v_resetjp_1136_;
}
v_resetjp_1136_:
{
lean_object* v_fst_1139_; lean_object* v___x_1140_; lean_object* v___x_1142_; 
v_fst_1139_ = lean_ctor_get(v_a_1135_, 0);
lean_inc(v_fst_1139_);
lean_dec(v_a_1135_);
v___x_1140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1140_, 0, v_fst_1139_);
if (v_isShared_1138_ == 0)
{
lean_ctor_set(v___x_1137_, 0, v___x_1140_);
v___x_1142_ = v___x_1137_;
goto v_reusejp_1141_;
}
else
{
lean_object* v_reuseFailAlloc_1143_; 
v_reuseFailAlloc_1143_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1143_, 0, v___x_1140_);
v___x_1142_ = v_reuseFailAlloc_1143_;
goto v_reusejp_1141_;
}
v_reusejp_1141_:
{
return v___x_1142_;
}
}
}
else
{
lean_object* v_a_1145_; lean_object* v___x_1147_; uint8_t v_isShared_1148_; uint8_t v_isSharedCheck_1152_; 
v_a_1145_ = lean_ctor_get(v___x_1134_, 0);
v_isSharedCheck_1152_ = !lean_is_exclusive(v___x_1134_);
if (v_isSharedCheck_1152_ == 0)
{
v___x_1147_ = v___x_1134_;
v_isShared_1148_ = v_isSharedCheck_1152_;
goto v_resetjp_1146_;
}
else
{
lean_inc(v_a_1145_);
lean_dec(v___x_1134_);
v___x_1147_ = lean_box(0);
v_isShared_1148_ = v_isSharedCheck_1152_;
goto v_resetjp_1146_;
}
v_resetjp_1146_:
{
lean_object* v___x_1150_; 
if (v_isShared_1148_ == 0)
{
v___x_1150_ = v___x_1147_;
goto v_reusejp_1149_;
}
else
{
lean_object* v_reuseFailAlloc_1151_; 
v_reuseFailAlloc_1151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1151_, 0, v_a_1145_);
v___x_1150_ = v_reuseFailAlloc_1151_;
goto v_reusejp_1149_;
}
v_reusejp_1149_:
{
return v___x_1150_;
}
}
}
}
}
}
else
{
lean_object* v_a_1154_; lean_object* v___x_1156_; uint8_t v_isShared_1157_; uint8_t v_isSharedCheck_1161_; 
lean_dec_ref(v_modified_1121_);
lean_dec_ref(v_compactedIleanPath_1118_);
v_a_1154_ = lean_ctor_get(v___x_1122_, 0);
v_isSharedCheck_1161_ = !lean_is_exclusive(v___x_1122_);
if (v_isSharedCheck_1161_ == 0)
{
v___x_1156_ = v___x_1122_;
v_isShared_1157_ = v_isSharedCheck_1161_;
goto v_resetjp_1155_;
}
else
{
lean_inc(v_a_1154_);
lean_dec(v___x_1122_);
v___x_1156_ = lean_box(0);
v_isShared_1157_ = v_isSharedCheck_1161_;
goto v_resetjp_1155_;
}
v_resetjp_1155_:
{
lean_object* v___x_1159_; 
if (v_isShared_1157_ == 0)
{
v___x_1159_ = v___x_1156_;
goto v_reusejp_1158_;
}
else
{
lean_object* v_reuseFailAlloc_1160_; 
v_reuseFailAlloc_1160_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1160_, 0, v_a_1154_);
v___x_1159_ = v_reuseFailAlloc_1160_;
goto v_reusejp_1158_;
}
v_reusejp_1158_:
{
return v___x_1159_;
}
}
}
}
else
{
lean_object* v___x_1163_; uint8_t v_isShared_1164_; uint8_t v_isSharedCheck_1169_; 
lean_dec_ref(v_compactedIleanPath_1118_);
lean_dec_ref(v_ileanPath_1105_);
v_isSharedCheck_1169_ = !lean_is_exclusive(v___x_1119_);
if (v_isSharedCheck_1169_ == 0)
{
lean_object* v_unused_1170_; 
v_unused_1170_ = lean_ctor_get(v___x_1119_, 0);
lean_dec(v_unused_1170_);
v___x_1163_ = v___x_1119_;
v_isShared_1164_ = v_isSharedCheck_1169_;
goto v_resetjp_1162_;
}
else
{
lean_dec(v___x_1119_);
v___x_1163_ = lean_box(0);
v_isShared_1164_ = v_isSharedCheck_1169_;
goto v_resetjp_1162_;
}
v_resetjp_1162_:
{
lean_object* v___x_1165_; lean_object* v___x_1167_; 
v___x_1165_ = lean_box(0);
if (v_isShared_1164_ == 0)
{
lean_ctor_set_tag(v___x_1163_, 0);
lean_ctor_set(v___x_1163_, 0, v___x_1165_);
v___x_1167_ = v___x_1163_;
goto v_reusejp_1166_;
}
else
{
lean_object* v_reuseFailAlloc_1168_; 
v_reuseFailAlloc_1168_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1168_, 0, v___x_1165_);
v___x_1167_ = v_reuseFailAlloc_1168_;
goto v_reusejp_1166_;
}
v_reusejp_1166_:
{
return v___x_1167_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_loadCompacted_x3f___boxed(lean_object* v_ileanPath_1171_, lean_object* v_a_1172_){
_start:
{
lean_object* v_res_1173_; 
v_res_1173_ = l_Lean_Server_Ilean_loadCompacted_x3f(v_ileanPath_1171_);
return v_res_1173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_load(lean_object* v_path_1185_){
_start:
{
lean_object* v___x_1187_; 
v___x_1187_ = l_IO_FS_readBinFile(v_path_1185_);
if (lean_obj_tag(v___x_1187_) == 0)
{
lean_object* v_a_1188_; lean_object* v___x_1190_; uint8_t v_isShared_1191_; uint8_t v_isSharedCheck_1248_; 
v_a_1188_ = lean_ctor_get(v___x_1187_, 0);
v_isSharedCheck_1248_ = !lean_is_exclusive(v___x_1187_);
if (v_isSharedCheck_1248_ == 0)
{
v___x_1190_ = v___x_1187_;
v_isShared_1191_ = v_isSharedCheck_1248_;
goto v_resetjp_1189_;
}
else
{
lean_inc(v_a_1188_);
lean_dec(v___x_1187_);
v___x_1190_ = lean_box(0);
v_isShared_1191_ = v_isSharedCheck_1248_;
goto v_resetjp_1189_;
}
v_resetjp_1189_:
{
lean_object* v_a_1193_; lean_object* v___x_1200_; 
v___x_1200_ = l_Lean_Server_Ilean_decode(v_a_1188_);
if (lean_obj_tag(v___x_1200_) == 0)
{
lean_object* v_a_1201_; 
v_a_1201_ = lean_ctor_get(v___x_1200_, 0);
lean_inc(v_a_1201_);
lean_dec_ref_known(v___x_1200_, 1);
if (lean_obj_tag(v_a_1201_) == 0)
{
uint8_t v___x_1202_; 
v___x_1202_ = lean_string_validate_utf8(v_a_1188_);
if (v___x_1202_ == 0)
{
lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; 
lean_del_object(v___x_1190_);
lean_dec(v_a_1188_);
v___x_1203_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__0));
v___x_1204_ = lean_string_append(v___x_1203_, v_path_1185_);
v___x_1205_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__2));
v___x_1206_ = lean_string_append(v___x_1204_, v___x_1205_);
v___x_1207_ = l_Lean_IO_throwServerError___redArg(v___x_1206_);
return v___x_1207_;
}
else
{
lean_object* v___x_1208_; lean_object* v___x_1209_; 
v___x_1208_ = lean_string_from_utf8_unchecked(v_a_1188_);
v___x_1209_ = l_Lean_Json_parse(v___x_1208_);
if (lean_obj_tag(v___x_1209_) == 0)
{
lean_object* v_a_1210_; 
lean_del_object(v___x_1190_);
v_a_1210_ = lean_ctor_get(v___x_1209_, 0);
lean_inc(v_a_1210_);
lean_dec_ref_known(v___x_1209_, 1);
v_a_1193_ = v_a_1210_;
goto v___jp_1192_;
}
else
{
lean_object* v_a_1211_; lean_object* v___x_1212_; 
v_a_1211_ = lean_ctor_get(v___x_1209_, 0);
lean_inc(v_a_1211_);
lean_dec_ref_known(v___x_1209_, 1);
v___x_1212_ = l_Lean_Server_instFromJsonIlean_fromJson(v_a_1211_);
if (lean_obj_tag(v___x_1212_) == 0)
{
lean_object* v_a_1213_; 
lean_del_object(v___x_1190_);
v_a_1213_ = lean_ctor_get(v___x_1212_, 0);
lean_inc(v_a_1213_);
lean_dec_ref_known(v___x_1212_, 1);
v_a_1193_ = v_a_1213_;
goto v___jp_1192_;
}
else
{
lean_object* v_a_1214_; lean_object* v___x_1216_; 
v_a_1214_ = lean_ctor_get(v___x_1212_, 0);
lean_inc(v_a_1214_);
lean_dec_ref_known(v___x_1212_, 1);
if (v_isShared_1191_ == 0)
{
lean_ctor_set(v___x_1190_, 0, v_a_1214_);
v___x_1216_ = v___x_1190_;
goto v_reusejp_1215_;
}
else
{
lean_object* v_reuseFailAlloc_1217_; 
v_reuseFailAlloc_1217_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1217_, 0, v_a_1214_);
v___x_1216_ = v_reuseFailAlloc_1217_;
goto v_reusejp_1215_;
}
v_reusejp_1215_:
{
return v___x_1216_;
}
}
}
}
}
else
{
lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___y_1223_; 
lean_del_object(v___x_1190_);
lean_dec(v_a_1188_);
v___x_1218_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__0));
v___x_1219_ = lean_string_append(v___x_1218_, v_path_1185_);
v___x_1220_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__1));
v___x_1221_ = lean_string_append(v___x_1219_, v___x_1220_);
switch(lean_obj_tag(v_a_1201_))
{
case 0:
{
lean_object* v___x_1226_; 
v___x_1226_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__3));
v___y_1223_ = v___x_1226_;
goto v___jp_1222_;
}
case 1:
{
uint32_t v_version_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; 
v_version_1227_ = lean_ctor_get_uint32(v_a_1201_, 0);
lean_dec_ref_known(v_a_1201_, 0);
v___x_1228_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__4));
v___x_1229_ = lean_uint32_to_nat(v_version_1227_);
v___x_1230_ = l_Nat_reprFast(v___x_1229_);
v___x_1231_ = lean_string_append(v___x_1228_, v___x_1230_);
lean_dec_ref(v___x_1230_);
v___x_1232_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__5));
v___x_1233_ = lean_string_append(v___x_1231_, v___x_1232_);
v___x_1234_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__6));
v___x_1235_ = lean_string_append(v___x_1233_, v___x_1234_);
v___x_1236_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__7));
v___x_1237_ = lean_string_append(v___x_1235_, v___x_1236_);
v___y_1223_ = v___x_1237_;
goto v___jp_1222_;
}
case 2:
{
lean_object* v___x_1238_; 
v___x_1238_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__8));
v___y_1223_ = v___x_1238_;
goto v___jp_1222_;
}
case 3:
{
lean_object* v___x_1239_; 
v___x_1239_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__9));
v___y_1223_ = v___x_1239_;
goto v___jp_1222_;
}
default: 
{
lean_object* v_msg_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; 
v_msg_1240_ = lean_ctor_get(v_a_1201_, 0);
lean_inc_ref(v_msg_1240_);
lean_dec_ref_known(v_a_1201_, 1);
v___x_1241_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__10));
v___x_1242_ = lean_string_append(v___x_1241_, v_msg_1240_);
lean_dec_ref(v_msg_1240_);
v___y_1223_ = v___x_1242_;
goto v___jp_1222_;
}
}
v___jp_1222_:
{
lean_object* v___x_1224_; lean_object* v___x_1225_; 
v___x_1224_ = lean_string_append(v___x_1221_, v___y_1223_);
lean_dec_ref(v___y_1223_);
v___x_1225_ = l_Lean_IO_throwServerError___redArg(v___x_1224_);
return v___x_1225_;
}
}
}
else
{
lean_object* v_a_1243_; lean_object* v_snd_1244_; lean_object* v___x_1246_; 
lean_dec(v_a_1188_);
v_a_1243_ = lean_ctor_get(v___x_1200_, 0);
lean_inc(v_a_1243_);
lean_dec_ref_known(v___x_1200_, 1);
v_snd_1244_ = lean_ctor_get(v_a_1243_, 1);
lean_inc(v_snd_1244_);
lean_dec(v_a_1243_);
if (v_isShared_1191_ == 0)
{
lean_ctor_set(v___x_1190_, 0, v_snd_1244_);
v___x_1246_ = v___x_1190_;
goto v_reusejp_1245_;
}
else
{
lean_object* v_reuseFailAlloc_1247_; 
v_reuseFailAlloc_1247_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1247_, 0, v_snd_1244_);
v___x_1246_ = v_reuseFailAlloc_1247_;
goto v_reusejp_1245_;
}
v_reusejp_1245_:
{
return v___x_1246_;
}
}
v___jp_1192_:
{
lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; 
v___x_1194_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__0));
v___x_1195_ = lean_string_append(v___x_1194_, v_path_1185_);
v___x_1196_ = ((lean_object*)(l_Lean_Server_Ilean_load___closed__1));
v___x_1197_ = lean_string_append(v___x_1195_, v___x_1196_);
v___x_1198_ = lean_string_append(v___x_1197_, v_a_1193_);
lean_dec_ref(v_a_1193_);
v___x_1199_ = l_Lean_IO_throwServerError___redArg(v___x_1198_);
return v___x_1199_;
}
}
}
else
{
lean_object* v_a_1249_; lean_object* v___x_1251_; uint8_t v_isShared_1252_; uint8_t v_isSharedCheck_1256_; 
v_a_1249_ = lean_ctor_get(v___x_1187_, 0);
v_isSharedCheck_1256_ = !lean_is_exclusive(v___x_1187_);
if (v_isSharedCheck_1256_ == 0)
{
v___x_1251_ = v___x_1187_;
v_isShared_1252_ = v_isSharedCheck_1256_;
goto v_resetjp_1250_;
}
else
{
lean_inc(v_a_1249_);
lean_dec(v___x_1187_);
v___x_1251_ = lean_box(0);
v_isShared_1252_ = v_isSharedCheck_1256_;
goto v_resetjp_1250_;
}
v_resetjp_1250_:
{
lean_object* v___x_1254_; 
if (v_isShared_1252_ == 0)
{
v___x_1254_ = v___x_1251_;
goto v_reusejp_1253_;
}
else
{
lean_object* v_reuseFailAlloc_1255_; 
v_reuseFailAlloc_1255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1255_, 0, v_a_1249_);
v___x_1254_ = v_reuseFailAlloc_1255_;
goto v_reusejp_1253_;
}
v_reusejp_1253_:
{
return v___x_1254_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_load___boxed(lean_object* v_path_1257_, lean_object* v_a_1258_){
_start:
{
lean_object* v_res_1259_; 
v_res_1259_ = l_Lean_Server_Ilean_load(v_path_1257_);
lean_dec_ref(v_path_1257_);
return v_res_1259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_getModuleContainingDecl_x3f(lean_object* v_env_1260_, lean_object* v_declName_1261_){
_start:
{
lean_object* v___x_1262_; 
v___x_1262_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1260_, v_declName_1261_);
if (lean_obj_tag(v___x_1262_) == 1)
{
lean_object* v_val_1263_; lean_object* v___x_1265_; uint8_t v_isShared_1266_; uint8_t v_isSharedCheck_1275_; 
v_val_1263_ = lean_ctor_get(v___x_1262_, 0);
v_isSharedCheck_1275_ = !lean_is_exclusive(v___x_1262_);
if (v_isSharedCheck_1275_ == 0)
{
v___x_1265_ = v___x_1262_;
v_isShared_1266_ = v_isSharedCheck_1275_;
goto v_resetjp_1264_;
}
else
{
lean_inc(v_val_1263_);
lean_dec(v___x_1262_);
v___x_1265_ = lean_box(0);
v_isShared_1266_ = v_isSharedCheck_1275_;
goto v_resetjp_1264_;
}
v_resetjp_1264_:
{
lean_object* v___x_1267_; lean_object* v___x_1268_; uint8_t v___x_1269_; 
v___x_1267_ = l_Lean_Environment_allImportedModuleNames(v_env_1260_);
v___x_1268_ = lean_array_get_size(v___x_1267_);
v___x_1269_ = lean_nat_dec_lt(v_val_1263_, v___x_1268_);
if (v___x_1269_ == 0)
{
lean_object* v___x_1270_; 
lean_dec_ref(v___x_1267_);
lean_del_object(v___x_1265_);
lean_dec(v_val_1263_);
v___x_1270_ = lean_box(0);
return v___x_1270_;
}
else
{
lean_object* v___x_1271_; lean_object* v___x_1273_; 
v___x_1271_ = lean_array_fget(v___x_1267_, v_val_1263_);
lean_dec(v_val_1263_);
lean_dec_ref(v___x_1267_);
if (v_isShared_1266_ == 0)
{
lean_ctor_set(v___x_1265_, 0, v___x_1271_);
v___x_1273_ = v___x_1265_;
goto v_reusejp_1272_;
}
else
{
lean_object* v_reuseFailAlloc_1274_; 
v_reuseFailAlloc_1274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1274_, 0, v___x_1271_);
v___x_1273_ = v_reuseFailAlloc_1274_;
goto v_reusejp_1272_;
}
v_reusejp_1272_:
{
return v___x_1273_;
}
}
}
}
else
{
lean_object* v___x_1276_; lean_object* v_mainModule_1277_; lean_object* v___x_1278_; 
lean_dec(v___x_1262_);
v___x_1276_ = l_Lean_Environment_header(v_env_1260_);
v_mainModule_1277_ = lean_ctor_get(v___x_1276_, 0);
lean_inc(v_mainModule_1277_);
lean_dec_ref(v___x_1276_);
v___x_1278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1278_, 0, v_mainModule_1277_);
return v___x_1278_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_getModuleContainingDecl_x3f___boxed(lean_object* v_env_1279_, lean_object* v_declName_1280_){
_start:
{
lean_object* v_res_1281_; 
v_res_1281_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_1279_, v_declName_1280_);
lean_dec(v_declName_1280_);
lean_dec_ref(v_env_1279_);
return v_res_1281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_identOf(lean_object* v_ci_1282_, lean_object* v_i_1283_){
_start:
{
switch(lean_obj_tag(v_i_1283_))
{
case 1:
{
lean_object* v_i_1284_; lean_object* v___x_1286_; uint8_t v_isShared_1287_; uint8_t v_isSharedCheck_1325_; 
v_i_1284_ = lean_ctor_get(v_i_1283_, 0);
v_isSharedCheck_1325_ = !lean_is_exclusive(v_i_1283_);
if (v_isSharedCheck_1325_ == 0)
{
v___x_1286_ = v_i_1283_;
v_isShared_1287_ = v_isSharedCheck_1325_;
goto v_resetjp_1285_;
}
else
{
lean_inc(v_i_1284_);
lean_dec(v_i_1283_);
v___x_1286_ = lean_box(0);
v_isShared_1287_ = v_isSharedCheck_1325_;
goto v_resetjp_1285_;
}
v_resetjp_1285_:
{
lean_object* v_expr_1288_; 
v_expr_1288_ = lean_ctor_get(v_i_1284_, 3);
lean_inc_ref(v_expr_1288_);
switch(lean_obj_tag(v_expr_1288_))
{
case 4:
{
lean_object* v_toCommandContextInfo_1289_; uint8_t v_isBinder_1290_; lean_object* v_declName_1291_; lean_object* v_env_1292_; lean_object* v___x_1293_; 
lean_del_object(v___x_1286_);
v_toCommandContextInfo_1289_ = lean_ctor_get(v_ci_1282_, 0);
v_isBinder_1290_ = lean_ctor_get_uint8(v_i_1284_, sizeof(void*)*4);
lean_dec_ref(v_i_1284_);
v_declName_1291_ = lean_ctor_get(v_expr_1288_, 0);
lean_inc(v_declName_1291_);
lean_dec_ref_known(v_expr_1288_, 2);
v_env_1292_ = lean_ctor_get(v_toCommandContextInfo_1289_, 0);
v___x_1293_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_1292_, v_declName_1291_);
if (lean_obj_tag(v___x_1293_) == 0)
{
lean_object* v___x_1294_; 
lean_dec(v_declName_1291_);
v___x_1294_ = lean_box(0);
return v___x_1294_;
}
else
{
lean_object* v_val_1295_; lean_object* v___x_1297_; uint8_t v_isShared_1298_; uint8_t v_isSharedCheck_1308_; 
v_val_1295_ = lean_ctor_get(v___x_1293_, 0);
v_isSharedCheck_1308_ = !lean_is_exclusive(v___x_1293_);
if (v_isSharedCheck_1308_ == 0)
{
v___x_1297_ = v___x_1293_;
v_isShared_1298_ = v_isSharedCheck_1308_;
goto v_resetjp_1296_;
}
else
{
lean_inc(v_val_1295_);
lean_dec(v___x_1293_);
v___x_1297_ = lean_box(0);
v_isShared_1298_ = v_isSharedCheck_1308_;
goto v_resetjp_1296_;
}
v_resetjp_1296_:
{
uint8_t v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1306_; 
v___x_1299_ = 1;
v___x_1300_ = l_Lean_Name_toString(v_val_1295_, v___x_1299_);
v___x_1301_ = l_Lean_Name_toString(v_declName_1291_, v___x_1299_);
v___x_1302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1302_, 0, v___x_1300_);
lean_ctor_set(v___x_1302_, 1, v___x_1301_);
v___x_1303_ = lean_box(v_isBinder_1290_);
v___x_1304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1304_, 0, v___x_1302_);
lean_ctor_set(v___x_1304_, 1, v___x_1303_);
if (v_isShared_1298_ == 0)
{
lean_ctor_set(v___x_1297_, 0, v___x_1304_);
v___x_1306_ = v___x_1297_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v___x_1304_);
v___x_1306_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
return v___x_1306_;
}
}
}
}
case 1:
{
lean_object* v_toCommandContextInfo_1309_; uint8_t v_isBinder_1310_; lean_object* v_fvarId_1311_; lean_object* v_env_1312_; lean_object* v___x_1313_; lean_object* v_mainModule_1314_; uint8_t v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1322_; 
v_toCommandContextInfo_1309_ = lean_ctor_get(v_ci_1282_, 0);
v_isBinder_1310_ = lean_ctor_get_uint8(v_i_1284_, sizeof(void*)*4);
lean_dec_ref(v_i_1284_);
v_fvarId_1311_ = lean_ctor_get(v_expr_1288_, 0);
lean_inc(v_fvarId_1311_);
lean_dec_ref_known(v_expr_1288_, 1);
v_env_1312_ = lean_ctor_get(v_toCommandContextInfo_1309_, 0);
v___x_1313_ = l_Lean_Environment_header(v_env_1312_);
v_mainModule_1314_ = lean_ctor_get(v___x_1313_, 0);
lean_inc(v_mainModule_1314_);
lean_dec_ref(v___x_1313_);
v___x_1315_ = 1;
v___x_1316_ = l_Lean_Name_toString(v_mainModule_1314_, v___x_1315_);
v___x_1317_ = l_Lean_Name_toString(v_fvarId_1311_, v___x_1315_);
v___x_1318_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1318_, 0, v___x_1316_);
lean_ctor_set(v___x_1318_, 1, v___x_1317_);
v___x_1319_ = lean_box(v_isBinder_1310_);
v___x_1320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1320_, 0, v___x_1318_);
lean_ctor_set(v___x_1320_, 1, v___x_1319_);
if (v_isShared_1287_ == 0)
{
lean_ctor_set(v___x_1286_, 0, v___x_1320_);
v___x_1322_ = v___x_1286_;
goto v_reusejp_1321_;
}
else
{
lean_object* v_reuseFailAlloc_1323_; 
v_reuseFailAlloc_1323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1323_, 0, v___x_1320_);
v___x_1322_ = v_reuseFailAlloc_1323_;
goto v_reusejp_1321_;
}
v_reusejp_1321_:
{
return v___x_1322_;
}
}
default: 
{
lean_object* v___x_1324_; 
lean_dec_ref(v_expr_1288_);
lean_del_object(v___x_1286_);
lean_dec_ref(v_i_1284_);
v___x_1324_ = lean_box(0);
return v___x_1324_;
}
}
}
}
case 7:
{
lean_object* v_toCommandContextInfo_1326_; lean_object* v_i_1327_; lean_object* v_env_1328_; lean_object* v_projName_1329_; lean_object* v___x_1330_; 
v_toCommandContextInfo_1326_ = lean_ctor_get(v_ci_1282_, 0);
v_i_1327_ = lean_ctor_get(v_i_1283_, 0);
lean_inc_ref(v_i_1327_);
lean_dec_ref_known(v_i_1283_, 1);
v_env_1328_ = lean_ctor_get(v_toCommandContextInfo_1326_, 0);
v_projName_1329_ = lean_ctor_get(v_i_1327_, 0);
lean_inc(v_projName_1329_);
lean_dec_ref(v_i_1327_);
v___x_1330_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_1328_, v_projName_1329_);
if (lean_obj_tag(v___x_1330_) == 0)
{
lean_object* v___x_1331_; 
lean_dec(v_projName_1329_);
v___x_1331_ = lean_box(0);
return v___x_1331_;
}
else
{
lean_object* v_val_1332_; lean_object* v___x_1334_; uint8_t v_isShared_1335_; uint8_t v_isSharedCheck_1346_; 
v_val_1332_ = lean_ctor_get(v___x_1330_, 0);
v_isSharedCheck_1346_ = !lean_is_exclusive(v___x_1330_);
if (v_isSharedCheck_1346_ == 0)
{
v___x_1334_ = v___x_1330_;
v_isShared_1335_ = v_isSharedCheck_1346_;
goto v_resetjp_1333_;
}
else
{
lean_inc(v_val_1332_);
lean_dec(v___x_1330_);
v___x_1334_ = lean_box(0);
v_isShared_1335_ = v_isSharedCheck_1346_;
goto v_resetjp_1333_;
}
v_resetjp_1333_:
{
uint8_t v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; uint8_t v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1344_; 
v___x_1336_ = 1;
v___x_1337_ = l_Lean_Name_toString(v_val_1332_, v___x_1336_);
v___x_1338_ = l_Lean_Name_toString(v_projName_1329_, v___x_1336_);
v___x_1339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1339_, 0, v___x_1337_);
lean_ctor_set(v___x_1339_, 1, v___x_1338_);
v___x_1340_ = 0;
v___x_1341_ = lean_box(v___x_1340_);
v___x_1342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1342_, 0, v___x_1339_);
lean_ctor_set(v___x_1342_, 1, v___x_1341_);
if (v_isShared_1335_ == 0)
{
lean_ctor_set(v___x_1334_, 0, v___x_1342_);
v___x_1344_ = v___x_1334_;
goto v_reusejp_1343_;
}
else
{
lean_object* v_reuseFailAlloc_1345_; 
v_reuseFailAlloc_1345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1345_, 0, v___x_1342_);
v___x_1344_ = v_reuseFailAlloc_1345_;
goto v_reusejp_1343_;
}
v_reusejp_1343_:
{
return v___x_1344_;
}
}
}
}
case 5:
{
lean_object* v_toCommandContextInfo_1347_; lean_object* v_i_1348_; lean_object* v_env_1349_; lean_object* v_declName_1350_; lean_object* v___x_1351_; 
v_toCommandContextInfo_1347_ = lean_ctor_get(v_ci_1282_, 0);
v_i_1348_ = lean_ctor_get(v_i_1283_, 0);
lean_inc_ref(v_i_1348_);
lean_dec_ref_known(v_i_1283_, 1);
v_env_1349_ = lean_ctor_get(v_toCommandContextInfo_1347_, 0);
v_declName_1350_ = lean_ctor_get(v_i_1348_, 2);
lean_inc(v_declName_1350_);
lean_dec_ref(v_i_1348_);
v___x_1351_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_1349_, v_declName_1350_);
if (lean_obj_tag(v___x_1351_) == 0)
{
lean_object* v___x_1352_; 
lean_dec(v_declName_1350_);
v___x_1352_ = lean_box(0);
return v___x_1352_;
}
else
{
lean_object* v_val_1353_; lean_object* v___x_1355_; uint8_t v_isShared_1356_; uint8_t v_isSharedCheck_1367_; 
v_val_1353_ = lean_ctor_get(v___x_1351_, 0);
v_isSharedCheck_1367_ = !lean_is_exclusive(v___x_1351_);
if (v_isSharedCheck_1367_ == 0)
{
v___x_1355_ = v___x_1351_;
v_isShared_1356_ = v_isSharedCheck_1367_;
goto v_resetjp_1354_;
}
else
{
lean_inc(v_val_1353_);
lean_dec(v___x_1351_);
v___x_1355_ = lean_box(0);
v_isShared_1356_ = v_isSharedCheck_1367_;
goto v_resetjp_1354_;
}
v_resetjp_1354_:
{
uint8_t v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; uint8_t v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1365_; 
v___x_1357_ = 1;
v___x_1358_ = l_Lean_Name_toString(v_val_1353_, v___x_1357_);
v___x_1359_ = l_Lean_Name_toString(v_declName_1350_, v___x_1357_);
v___x_1360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1360_, 0, v___x_1358_);
lean_ctor_set(v___x_1360_, 1, v___x_1359_);
v___x_1361_ = 0;
v___x_1362_ = lean_box(v___x_1361_);
v___x_1363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1363_, 0, v___x_1360_);
lean_ctor_set(v___x_1363_, 1, v___x_1362_);
if (v_isShared_1356_ == 0)
{
lean_ctor_set(v___x_1355_, 0, v___x_1363_);
v___x_1365_ = v___x_1355_;
goto v_reusejp_1364_;
}
else
{
lean_object* v_reuseFailAlloc_1366_; 
v_reuseFailAlloc_1366_ = lean_alloc_ctor(1, 1, 0);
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
case 17:
{
lean_object* v_toCommandContextInfo_1368_; lean_object* v_i_1369_; lean_object* v_env_1370_; lean_object* v_name_1371_; lean_object* v___x_1372_; 
v_toCommandContextInfo_1368_ = lean_ctor_get(v_ci_1282_, 0);
v_i_1369_ = lean_ctor_get(v_i_1283_, 0);
lean_inc_ref(v_i_1369_);
lean_dec_ref_known(v_i_1283_, 1);
v_env_1370_ = lean_ctor_get(v_toCommandContextInfo_1368_, 0);
v_name_1371_ = lean_ctor_get(v_i_1369_, 1);
lean_inc(v_name_1371_);
lean_dec_ref(v_i_1369_);
v___x_1372_ = l_Lean_Server_getModuleContainingDecl_x3f(v_env_1370_, v_name_1371_);
if (lean_obj_tag(v___x_1372_) == 0)
{
lean_object* v___x_1373_; 
lean_dec(v_name_1371_);
v___x_1373_ = lean_box(0);
return v___x_1373_;
}
else
{
lean_object* v_val_1374_; lean_object* v___x_1376_; uint8_t v_isShared_1377_; uint8_t v_isSharedCheck_1388_; 
v_val_1374_ = lean_ctor_get(v___x_1372_, 0);
v_isSharedCheck_1388_ = !lean_is_exclusive(v___x_1372_);
if (v_isSharedCheck_1388_ == 0)
{
v___x_1376_ = v___x_1372_;
v_isShared_1377_ = v_isSharedCheck_1388_;
goto v_resetjp_1375_;
}
else
{
lean_inc(v_val_1374_);
lean_dec(v___x_1372_);
v___x_1376_ = lean_box(0);
v_isShared_1377_ = v_isSharedCheck_1388_;
goto v_resetjp_1375_;
}
v_resetjp_1375_:
{
uint8_t v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; uint8_t v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1386_; 
v___x_1378_ = 1;
v___x_1379_ = l_Lean_Name_toString(v_val_1374_, v___x_1378_);
v___x_1380_ = l_Lean_Name_toString(v_name_1371_, v___x_1378_);
v___x_1381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1381_, 0, v___x_1379_);
lean_ctor_set(v___x_1381_, 1, v___x_1380_);
v___x_1382_ = 0;
v___x_1383_ = lean_box(v___x_1382_);
v___x_1384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1384_, 0, v___x_1381_);
lean_ctor_set(v___x_1384_, 1, v___x_1383_);
if (v_isShared_1377_ == 0)
{
lean_ctor_set(v___x_1376_, 0, v___x_1384_);
v___x_1386_ = v___x_1376_;
goto v_reusejp_1385_;
}
else
{
lean_object* v_reuseFailAlloc_1387_; 
v_reuseFailAlloc_1387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1387_, 0, v___x_1384_);
v___x_1386_ = v_reuseFailAlloc_1387_;
goto v_reusejp_1385_;
}
v_reusejp_1385_:
{
return v___x_1386_;
}
}
}
}
default: 
{
lean_object* v___x_1389_; 
lean_dec_ref(v_i_1283_);
v___x_1389_ = lean_box(0);
return v___x_1389_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_identOf___boxed(lean_object* v_ci_1390_, lean_object* v_i_1391_){
_start:
{
lean_object* v_res_1392_; 
v_res_1392_ = l_Lean_Server_identOf(v_ci_1390_, v_i_1391_);
lean_dec_ref(v_ci_1390_);
return v_res_1392_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0(uint8_t v___x_1393_, lean_object* v_x_1394_, lean_object* v_x_1395_, lean_object* v_x_1396_, lean_object* v___y_1397_){
_start:
{
lean_object* v___x_1398_; lean_object* v___x_1399_; 
v___x_1398_ = lean_box(v___x_1393_);
v___x_1399_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1399_, 0, v___x_1398_);
lean_ctor_set(v___x_1399_, 1, v___y_1397_);
return v___x_1399_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0___boxed(lean_object* v___x_1400_, lean_object* v_x_1401_, lean_object* v_x_1402_, lean_object* v_x_1403_, lean_object* v___y_1404_){
_start:
{
uint8_t v___x_3525__boxed_1405_; lean_object* v_res_1406_; 
v___x_3525__boxed_1405_ = lean_unbox(v___x_1400_);
v_res_1406_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0(v___x_3525__boxed_1405_, v_x_1401_, v_x_1402_, v_x_1403_, v___y_1404_);
lean_dec_ref(v_x_1403_);
lean_dec_ref(v_x_1402_);
lean_dec_ref(v_x_1401_);
return v_res_1406_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1(lean_object* v_text_1407_, lean_object* v_ci_1408_, lean_object* v_info_1409_, lean_object* v_x_1410_, lean_object* v___y_1411_){
_start:
{
lean_object* v___x_1412_; 
lean_inc_ref(v_info_1409_);
v___x_1412_ = l_Lean_Server_identOf(v_ci_1408_, v_info_1409_);
if (lean_obj_tag(v___x_1412_) == 1)
{
lean_object* v_val_1413_; lean_object* v_fst_1414_; lean_object* v_snd_1415_; lean_object* v___x_1417_; uint8_t v_isShared_1418_; uint8_t v_isSharedCheck_1440_; 
v_val_1413_ = lean_ctor_get(v___x_1412_, 0);
lean_inc(v_val_1413_);
lean_dec_ref_known(v___x_1412_, 1);
v_fst_1414_ = lean_ctor_get(v_val_1413_, 0);
v_snd_1415_ = lean_ctor_get(v_val_1413_, 1);
v_isSharedCheck_1440_ = !lean_is_exclusive(v_val_1413_);
if (v_isSharedCheck_1440_ == 0)
{
v___x_1417_ = v_val_1413_;
v_isShared_1418_ = v_isSharedCheck_1440_;
goto v_resetjp_1416_;
}
else
{
lean_inc(v_snd_1415_);
lean_inc(v_fst_1414_);
lean_dec(v_val_1413_);
v___x_1417_ = lean_box(0);
v_isShared_1418_ = v_isSharedCheck_1440_;
goto v_resetjp_1416_;
}
v_resetjp_1416_:
{
lean_object* v___x_1419_; 
v___x_1419_ = l_Lean_Elab_Info_range_x3f(v_info_1409_);
if (lean_obj_tag(v___x_1419_) == 1)
{
lean_object* v_val_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; 
v_val_1420_ = lean_ctor_get(v___x_1419_, 0);
lean_inc(v_val_1420_);
lean_dec_ref_known(v___x_1419_, 1);
v___x_1421_ = l_Lean_Elab_Info_stx(v_info_1409_);
v___x_1422_ = l_Lean_Syntax_getHeadInfo(v___x_1421_);
if (lean_obj_tag(v___x_1422_) == 0)
{
lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; uint8_t v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1430_; 
lean_dec_ref_known(v___x_1422_, 4);
v___x_1423_ = lean_box(0);
v___x_1424_ = ((lean_object*)(l_Lean_Lsp_ModuleRefs_findAt___closed__0));
v___x_1425_ = l_Lean_Syntax_Range_toLspRange(v_text_1407_, v_val_1420_);
v___x_1426_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v___x_1426_, 0, v_fst_1414_);
lean_ctor_set(v___x_1426_, 1, v___x_1424_);
lean_ctor_set(v___x_1426_, 2, v___x_1425_);
lean_ctor_set(v___x_1426_, 3, v___x_1421_);
lean_ctor_set(v___x_1426_, 4, v_ci_1408_);
lean_ctor_set(v___x_1426_, 5, v_info_1409_);
v___x_1427_ = lean_unbox(v_snd_1415_);
lean_dec(v_snd_1415_);
lean_ctor_set_uint8(v___x_1426_, sizeof(void*)*6, v___x_1427_);
v___x_1428_ = lean_array_push(v___y_1411_, v___x_1426_);
if (v_isShared_1418_ == 0)
{
lean_ctor_set(v___x_1417_, 1, v___x_1428_);
lean_ctor_set(v___x_1417_, 0, v___x_1423_);
v___x_1430_ = v___x_1417_;
goto v_reusejp_1429_;
}
else
{
lean_object* v_reuseFailAlloc_1431_; 
v_reuseFailAlloc_1431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1431_, 0, v___x_1423_);
lean_ctor_set(v_reuseFailAlloc_1431_, 1, v___x_1428_);
v___x_1430_ = v_reuseFailAlloc_1431_;
goto v_reusejp_1429_;
}
v_reusejp_1429_:
{
return v___x_1430_;
}
}
else
{
lean_object* v___x_1432_; lean_object* v___x_1434_; 
lean_dec(v___x_1422_);
lean_dec(v___x_1421_);
lean_dec(v_val_1420_);
lean_dec(v_snd_1415_);
lean_dec(v_fst_1414_);
lean_dec_ref(v_info_1409_);
lean_dec_ref(v_ci_1408_);
lean_dec_ref(v_text_1407_);
v___x_1432_ = lean_box(0);
if (v_isShared_1418_ == 0)
{
lean_ctor_set(v___x_1417_, 1, v___y_1411_);
lean_ctor_set(v___x_1417_, 0, v___x_1432_);
v___x_1434_ = v___x_1417_;
goto v_reusejp_1433_;
}
else
{
lean_object* v_reuseFailAlloc_1435_; 
v_reuseFailAlloc_1435_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1435_, 0, v___x_1432_);
lean_ctor_set(v_reuseFailAlloc_1435_, 1, v___y_1411_);
v___x_1434_ = v_reuseFailAlloc_1435_;
goto v_reusejp_1433_;
}
v_reusejp_1433_:
{
return v___x_1434_;
}
}
}
else
{
lean_object* v___x_1436_; lean_object* v___x_1438_; 
lean_dec(v___x_1419_);
lean_dec(v_snd_1415_);
lean_dec(v_fst_1414_);
lean_dec_ref(v_info_1409_);
lean_dec_ref(v_ci_1408_);
lean_dec_ref(v_text_1407_);
v___x_1436_ = lean_box(0);
if (v_isShared_1418_ == 0)
{
lean_ctor_set(v___x_1417_, 1, v___y_1411_);
lean_ctor_set(v___x_1417_, 0, v___x_1436_);
v___x_1438_ = v___x_1417_;
goto v_reusejp_1437_;
}
else
{
lean_object* v_reuseFailAlloc_1439_; 
v_reuseFailAlloc_1439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1439_, 0, v___x_1436_);
lean_ctor_set(v_reuseFailAlloc_1439_, 1, v___y_1411_);
v___x_1438_ = v_reuseFailAlloc_1439_;
goto v_reusejp_1437_;
}
v_reusejp_1437_:
{
return v___x_1438_;
}
}
}
}
else
{
lean_object* v___x_1441_; lean_object* v___x_1442_; 
lean_dec(v___x_1412_);
lean_dec_ref(v_info_1409_);
lean_dec_ref(v_ci_1408_);
lean_dec_ref(v_text_1407_);
v___x_1441_ = lean_box(0);
v___x_1442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1442_, 0, v___x_1441_);
lean_ctor_set(v___x_1442_, 1, v___y_1411_);
return v___x_1442_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1___boxed(lean_object* v_text_1443_, lean_object* v_ci_1444_, lean_object* v_info_1445_, lean_object* v_x_1446_, lean_object* v___y_1447_){
_start:
{
lean_object* v_res_1448_; 
v_res_1448_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1(v_text_1443_, v_ci_1444_, v_info_1445_, v_x_1446_, v___y_1447_);
lean_dec_ref(v_x_1446_);
return v_res_1448_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg(lean_object* v_msg_1456_, lean_object* v___y_1457_){
_start:
{
lean_object* v___f_1458_; lean_object* v___f_1459_; lean_object* v___f_1460_; lean_object* v___f_1461_; lean_object* v___f_1462_; lean_object* v___f_1463_; lean_object* v___f_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___f_1468_; lean_object* v___f_1469_; lean_object* v___f_1470_; lean_object* v___f_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_3116__overap_1480_; lean_object* v___x_1481_; 
v___f_1458_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__0));
v___f_1459_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__1));
v___f_1460_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__2));
v___f_1461_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__3));
v___f_1462_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__4));
v___f_1463_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__5));
v___f_1464_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__6));
v___x_1465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1465_, 0, v___f_1458_);
lean_ctor_set(v___x_1465_, 1, v___f_1459_);
v___x_1466_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1466_, 0, v___x_1465_);
lean_ctor_set(v___x_1466_, 1, v___f_1460_);
lean_ctor_set(v___x_1466_, 2, v___f_1461_);
lean_ctor_set(v___x_1466_, 3, v___f_1462_);
lean_ctor_set(v___x_1466_, 4, v___f_1463_);
v___x_1467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1467_, 0, v___x_1466_);
lean_ctor_set(v___x_1467_, 1, v___f_1464_);
lean_inc_ref_n(v___x_1467_, 6);
v___f_1468_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1468_, 0, v___x_1467_);
v___f_1469_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1469_, 0, v___x_1467_);
v___f_1470_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_1470_, 0, v___x_1467_);
v___f_1471_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_1471_, 0, v___x_1467_);
v___x_1472_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_1472_, 0, lean_box(0));
lean_closure_set(v___x_1472_, 1, lean_box(0));
lean_closure_set(v___x_1472_, 2, v___x_1467_);
v___x_1473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1473_, 0, v___x_1472_);
lean_ctor_set(v___x_1473_, 1, v___f_1468_);
v___x_1474_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_1474_, 0, lean_box(0));
lean_closure_set(v___x_1474_, 1, lean_box(0));
lean_closure_set(v___x_1474_, 2, v___x_1467_);
v___x_1475_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1475_, 0, v___x_1473_);
lean_ctor_set(v___x_1475_, 1, v___x_1474_);
lean_ctor_set(v___x_1475_, 2, v___f_1469_);
lean_ctor_set(v___x_1475_, 3, v___f_1470_);
lean_ctor_set(v___x_1475_, 4, v___f_1471_);
v___x_1476_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_1476_, 0, lean_box(0));
lean_closure_set(v___x_1476_, 1, lean_box(0));
lean_closure_set(v___x_1476_, 2, v___x_1467_);
v___x_1477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1477_, 0, v___x_1475_);
lean_ctor_set(v___x_1477_, 1, v___x_1476_);
v___x_1478_ = lean_box(0);
v___x_1479_ = l_instInhabitedOfMonad___redArg(v___x_1477_, v___x_1478_);
v___x_3116__overap_1480_ = lean_panic_fn_borrowed(v___x_1479_, v_msg_1456_);
lean_dec(v___x_1479_);
v___x_1481_ = lean_apply_1(v___x_3116__overap_1480_, v___y_1457_);
return v___x_1481_;
}
}
static lean_object* _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; 
v___x_1485_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__2));
v___x_1486_ = lean_unsigned_to_nat(21u);
v___x_1487_ = lean_unsigned_to_nat(65u);
v___x_1488_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__1));
v___x_1489_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__0));
v___x_1490_ = l_mkPanicMessageWithDecl(v___x_1489_, v___x_1488_, v___x_1487_, v___x_1486_, v___x_1485_);
return v___x_1490_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg(lean_object* v_preNode_1491_, lean_object* v_postNode_1492_, lean_object* v_x_1493_, lean_object* v_x_1494_, lean_object* v___y_1495_){
_start:
{
switch(lean_obj_tag(v_x_1494_))
{
case 0:
{
lean_object* v_i_1496_; lean_object* v_t_1497_; lean_object* v___x_1498_; 
v_i_1496_ = lean_ctor_get(v_x_1494_, 0);
lean_inc_ref(v_i_1496_);
v_t_1497_ = lean_ctor_get(v_x_1494_, 1);
lean_inc_ref(v_t_1497_);
lean_dec_ref_known(v_x_1494_, 2);
v___x_1498_ = l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(v_i_1496_, v_x_1493_);
v_x_1493_ = v___x_1498_;
v_x_1494_ = v_t_1497_;
goto _start;
}
case 1:
{
if (lean_obj_tag(v_x_1493_) == 0)
{
lean_object* v___x_1500_; lean_object* v___x_1501_; 
lean_dec_ref_known(v_x_1494_, 2);
lean_dec_ref(v_postNode_1492_);
lean_dec_ref(v_preNode_1491_);
v___x_1500_ = lean_obj_once(&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3, &l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3_once, _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3);
v___x_1501_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg(v___x_1500_, v___y_1495_);
return v___x_1501_;
}
else
{
lean_object* v_i_1502_; lean_object* v_children_1503_; lean_object* v_val_1504_; lean_object* v___x_1505_; lean_object* v_fst_1506_; uint8_t v___x_1507_; 
v_i_1502_ = lean_ctor_get(v_x_1494_, 0);
lean_inc_ref_n(v_i_1502_, 2);
v_children_1503_ = lean_ctor_get(v_x_1494_, 1);
lean_inc_ref_n(v_children_1503_, 2);
lean_dec_ref_known(v_x_1494_, 2);
v_val_1504_ = lean_ctor_get(v_x_1493_, 0);
lean_inc_n(v_val_1504_, 2);
lean_inc_ref(v_preNode_1491_);
v___x_1505_ = lean_apply_4(v_preNode_1491_, v_val_1504_, v_i_1502_, v_children_1503_, v___y_1495_);
v_fst_1506_ = lean_ctor_get(v___x_1505_, 0);
lean_inc(v_fst_1506_);
v___x_1507_ = lean_unbox(v_fst_1506_);
lean_dec(v_fst_1506_);
if (v___x_1507_ == 0)
{
lean_object* v___x_1509_; uint8_t v_isShared_1510_; uint8_t v_isSharedCheck_1526_; 
lean_dec_ref(v_preNode_1491_);
v_isSharedCheck_1526_ = !lean_is_exclusive(v_x_1493_);
if (v_isSharedCheck_1526_ == 0)
{
lean_object* v_unused_1527_; 
v_unused_1527_ = lean_ctor_get(v_x_1493_, 0);
lean_dec(v_unused_1527_);
v___x_1509_ = v_x_1493_;
v_isShared_1510_ = v_isSharedCheck_1526_;
goto v_resetjp_1508_;
}
else
{
lean_dec(v_x_1493_);
v___x_1509_ = lean_box(0);
v_isShared_1510_ = v_isSharedCheck_1526_;
goto v_resetjp_1508_;
}
v_resetjp_1508_:
{
lean_object* v_snd_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v_fst_1514_; lean_object* v_snd_1515_; lean_object* v___x_1517_; uint8_t v_isShared_1518_; uint8_t v_isSharedCheck_1525_; 
v_snd_1511_ = lean_ctor_get(v___x_1505_, 1);
lean_inc(v_snd_1511_);
lean_dec_ref(v___x_1505_);
v___x_1512_ = lean_box(0);
v___x_1513_ = lean_apply_5(v_postNode_1492_, v_val_1504_, v_i_1502_, v_children_1503_, v___x_1512_, v_snd_1511_);
v_fst_1514_ = lean_ctor_get(v___x_1513_, 0);
v_snd_1515_ = lean_ctor_get(v___x_1513_, 1);
v_isSharedCheck_1525_ = !lean_is_exclusive(v___x_1513_);
if (v_isSharedCheck_1525_ == 0)
{
v___x_1517_ = v___x_1513_;
v_isShared_1518_ = v_isSharedCheck_1525_;
goto v_resetjp_1516_;
}
else
{
lean_inc(v_snd_1515_);
lean_inc(v_fst_1514_);
lean_dec(v___x_1513_);
v___x_1517_ = lean_box(0);
v_isShared_1518_ = v_isSharedCheck_1525_;
goto v_resetjp_1516_;
}
v_resetjp_1516_:
{
lean_object* v___x_1520_; 
if (v_isShared_1510_ == 0)
{
lean_ctor_set(v___x_1509_, 0, v_fst_1514_);
v___x_1520_ = v___x_1509_;
goto v_reusejp_1519_;
}
else
{
lean_object* v_reuseFailAlloc_1524_; 
v_reuseFailAlloc_1524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1524_, 0, v_fst_1514_);
v___x_1520_ = v_reuseFailAlloc_1524_;
goto v_reusejp_1519_;
}
v_reusejp_1519_:
{
lean_object* v___x_1522_; 
if (v_isShared_1518_ == 0)
{
lean_ctor_set(v___x_1517_, 0, v___x_1520_);
v___x_1522_ = v___x_1517_;
goto v_reusejp_1521_;
}
else
{
lean_object* v_reuseFailAlloc_1523_; 
v_reuseFailAlloc_1523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1523_, 0, v___x_1520_);
lean_ctor_set(v_reuseFailAlloc_1523_, 1, v_snd_1515_);
v___x_1522_ = v_reuseFailAlloc_1523_;
goto v_reusejp_1521_;
}
v_reusejp_1521_:
{
return v___x_1522_;
}
}
}
}
}
else
{
lean_object* v_snd_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v_fst_1533_; lean_object* v_snd_1534_; lean_object* v___x_1535_; lean_object* v_fst_1536_; lean_object* v_snd_1537_; lean_object* v___x_1539_; uint8_t v_isShared_1540_; uint8_t v_isSharedCheck_1545_; 
v_snd_1528_ = lean_ctor_get(v___x_1505_, 1);
lean_inc(v_snd_1528_);
lean_dec_ref(v___x_1505_);
v___x_1529_ = l_Lean_Elab_Info_updateContext_x3f(v_x_1493_, v_i_1502_);
v___x_1530_ = l_Lean_PersistentArray_toList___redArg(v_children_1503_);
v___x_1531_ = lean_box(0);
lean_inc_ref(v_postNode_1492_);
v___x_1532_ = l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__2___redArg(v_preNode_1491_, v_postNode_1492_, v___x_1529_, v___x_1530_, v___x_1531_, v_snd_1528_);
v_fst_1533_ = lean_ctor_get(v___x_1532_, 0);
lean_inc(v_fst_1533_);
v_snd_1534_ = lean_ctor_get(v___x_1532_, 1);
lean_inc(v_snd_1534_);
lean_dec_ref(v___x_1532_);
v___x_1535_ = lean_apply_5(v_postNode_1492_, v_val_1504_, v_i_1502_, v_children_1503_, v_fst_1533_, v_snd_1534_);
v_fst_1536_ = lean_ctor_get(v___x_1535_, 0);
v_snd_1537_ = lean_ctor_get(v___x_1535_, 1);
v_isSharedCheck_1545_ = !lean_is_exclusive(v___x_1535_);
if (v_isSharedCheck_1545_ == 0)
{
v___x_1539_ = v___x_1535_;
v_isShared_1540_ = v_isSharedCheck_1545_;
goto v_resetjp_1538_;
}
else
{
lean_inc(v_snd_1537_);
lean_inc(v_fst_1536_);
lean_dec(v___x_1535_);
v___x_1539_ = lean_box(0);
v_isShared_1540_ = v_isSharedCheck_1545_;
goto v_resetjp_1538_;
}
v_resetjp_1538_:
{
lean_object* v___x_1541_; lean_object* v___x_1543_; 
v___x_1541_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1541_, 0, v_fst_1536_);
if (v_isShared_1540_ == 0)
{
lean_ctor_set(v___x_1539_, 0, v___x_1541_);
v___x_1543_ = v___x_1539_;
goto v_reusejp_1542_;
}
else
{
lean_object* v_reuseFailAlloc_1544_; 
v_reuseFailAlloc_1544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1544_, 0, v___x_1541_);
lean_ctor_set(v_reuseFailAlloc_1544_, 1, v_snd_1537_);
v___x_1543_ = v_reuseFailAlloc_1544_;
goto v_reusejp_1542_;
}
v_reusejp_1542_:
{
return v___x_1543_;
}
}
}
}
}
default: 
{
lean_object* v___x_1546_; lean_object* v___x_1547_; 
lean_dec_ref_known(v_x_1494_, 1);
lean_dec(v_x_1493_);
lean_dec_ref(v_postNode_1492_);
lean_dec_ref(v_preNode_1491_);
v___x_1546_ = lean_box(0);
v___x_1547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1547_, 0, v___x_1546_);
lean_ctor_set(v___x_1547_, 1, v___y_1495_);
return v___x_1547_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__2___redArg(lean_object* v_preNode_1548_, lean_object* v_postNode_1549_, lean_object* v___x_1550_, lean_object* v_x_1551_, lean_object* v_x_1552_, lean_object* v___y_1553_){
_start:
{
if (lean_obj_tag(v_x_1551_) == 0)
{
lean_object* v___x_1554_; lean_object* v___x_1555_; 
lean_dec(v___x_1550_);
lean_dec_ref(v_postNode_1549_);
lean_dec_ref(v_preNode_1548_);
v___x_1554_ = l_List_reverse___redArg(v_x_1552_);
v___x_1555_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1555_, 0, v___x_1554_);
lean_ctor_set(v___x_1555_, 1, v___y_1553_);
return v___x_1555_;
}
else
{
lean_object* v_head_1556_; lean_object* v_tail_1557_; lean_object* v___x_1559_; uint8_t v_isShared_1560_; uint8_t v_isSharedCheck_1568_; 
v_head_1556_ = lean_ctor_get(v_x_1551_, 0);
v_tail_1557_ = lean_ctor_get(v_x_1551_, 1);
v_isSharedCheck_1568_ = !lean_is_exclusive(v_x_1551_);
if (v_isSharedCheck_1568_ == 0)
{
v___x_1559_ = v_x_1551_;
v_isShared_1560_ = v_isSharedCheck_1568_;
goto v_resetjp_1558_;
}
else
{
lean_inc(v_tail_1557_);
lean_inc(v_head_1556_);
lean_dec(v_x_1551_);
v___x_1559_ = lean_box(0);
v_isShared_1560_ = v_isSharedCheck_1568_;
goto v_resetjp_1558_;
}
v_resetjp_1558_:
{
lean_object* v___x_1561_; lean_object* v_fst_1562_; lean_object* v_snd_1563_; lean_object* v___x_1565_; 
lean_inc(v___x_1550_);
lean_inc_ref(v_postNode_1549_);
lean_inc_ref(v_preNode_1548_);
v___x_1561_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg(v_preNode_1548_, v_postNode_1549_, v___x_1550_, v_head_1556_, v___y_1553_);
v_fst_1562_ = lean_ctor_get(v___x_1561_, 0);
lean_inc(v_fst_1562_);
v_snd_1563_ = lean_ctor_get(v___x_1561_, 1);
lean_inc(v_snd_1563_);
lean_dec_ref(v___x_1561_);
if (v_isShared_1560_ == 0)
{
lean_ctor_set(v___x_1559_, 1, v_x_1552_);
lean_ctor_set(v___x_1559_, 0, v_fst_1562_);
v___x_1565_ = v___x_1559_;
goto v_reusejp_1564_;
}
else
{
lean_object* v_reuseFailAlloc_1567_; 
v_reuseFailAlloc_1567_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1567_, 0, v_fst_1562_);
lean_ctor_set(v_reuseFailAlloc_1567_, 1, v_x_1552_);
v___x_1565_ = v_reuseFailAlloc_1567_;
goto v_reusejp_1564_;
}
v_reusejp_1564_:
{
v_x_1551_ = v_tail_1557_;
v_x_1552_ = v___x_1565_;
v___y_1553_ = v_snd_1563_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0___lam__0(lean_object* v_postNode_1569_, lean_object* v_ci_1570_, lean_object* v_i_1571_, lean_object* v_cs_1572_, lean_object* v_x_1573_, lean_object* v___y_1574_){
_start:
{
lean_object* v___x_1575_; 
v___x_1575_ = lean_apply_4(v_postNode_1569_, v_ci_1570_, v_i_1571_, v_cs_1572_, v___y_1574_);
return v___x_1575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0___lam__0___boxed(lean_object* v_postNode_1576_, lean_object* v_ci_1577_, lean_object* v_i_1578_, lean_object* v_cs_1579_, lean_object* v_x_1580_, lean_object* v___y_1581_){
_start:
{
lean_object* v_res_1582_; 
v_res_1582_ = l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0___lam__0(v_postNode_1576_, v_ci_1577_, v_i_1578_, v_cs_1579_, v_x_1580_, v___y_1581_);
lean_dec(v_x_1580_);
return v_res_1582_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0(lean_object* v_preNode_1583_, lean_object* v_postNode_1584_, lean_object* v_ctx_x3f_1585_, lean_object* v_t_1586_, lean_object* v___y_1587_){
_start:
{
lean_object* v___f_1588_; lean_object* v___x_1589_; lean_object* v_snd_1590_; lean_object* v___x_1592_; uint8_t v_isShared_1593_; uint8_t v_isSharedCheck_1598_; 
v___f_1588_ = lean_alloc_closure((void*)(l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0___lam__0___boxed), 6, 1);
lean_closure_set(v___f_1588_, 0, v_postNode_1584_);
v___x_1589_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg(v_preNode_1583_, v___f_1588_, v_ctx_x3f_1585_, v_t_1586_, v___y_1587_);
v_snd_1590_ = lean_ctor_get(v___x_1589_, 1);
v_isSharedCheck_1598_ = !lean_is_exclusive(v___x_1589_);
if (v_isSharedCheck_1598_ == 0)
{
lean_object* v_unused_1599_; 
v_unused_1599_ = lean_ctor_get(v___x_1589_, 0);
lean_dec(v_unused_1599_);
v___x_1592_ = v___x_1589_;
v_isShared_1593_ = v_isSharedCheck_1598_;
goto v_resetjp_1591_;
}
else
{
lean_inc(v_snd_1590_);
lean_dec(v___x_1589_);
v___x_1592_ = lean_box(0);
v_isShared_1593_ = v_isSharedCheck_1598_;
goto v_resetjp_1591_;
}
v_resetjp_1591_:
{
lean_object* v___x_1594_; lean_object* v___x_1596_; 
v___x_1594_ = lean_box(0);
if (v_isShared_1593_ == 0)
{
lean_ctor_set(v___x_1592_, 0, v___x_1594_);
v___x_1596_ = v___x_1592_;
goto v_reusejp_1595_;
}
else
{
lean_object* v_reuseFailAlloc_1597_; 
v_reuseFailAlloc_1597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1597_, 0, v___x_1594_);
lean_ctor_set(v_reuseFailAlloc_1597_, 1, v_snd_1590_);
v___x_1596_ = v_reuseFailAlloc_1597_;
goto v_reusejp_1595_;
}
v_reusejp_1595_:
{
return v___x_1596_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1(lean_object* v_text_1600_, lean_object* v_as_1601_, size_t v_sz_1602_, size_t v_i_1603_, lean_object* v_b_1604_, lean_object* v___y_1605_){
_start:
{
uint8_t v___x_1606_; 
v___x_1606_ = lean_usize_dec_lt(v_i_1603_, v_sz_1602_);
if (v___x_1606_ == 0)
{
lean_object* v___x_1607_; 
lean_dec_ref(v_text_1600_);
v___x_1607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1607_, 0, v_b_1604_);
lean_ctor_set(v___x_1607_, 1, v___y_1605_);
return v___x_1607_;
}
else
{
lean_object* v___x_1608_; lean_object* v___f_1609_; lean_object* v___f_1610_; lean_object* v_a_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v_snd_1614_; lean_object* v___x_1615_; size_t v___x_1616_; size_t v___x_1617_; 
v___x_1608_ = lean_box(v___x_1606_);
v___f_1609_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__0___boxed), 5, 1);
lean_closure_set(v___f_1609_, 0, v___x_1608_);
lean_inc_ref(v_text_1600_);
v___f_1610_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___lam__1___boxed), 5, 1);
lean_closure_set(v___f_1610_, 0, v_text_1600_);
v_a_1611_ = lean_array_uget_borrowed(v_as_1601_, v_i_1603_);
v___x_1612_ = lean_box(0);
lean_inc(v_a_1611_);
v___x_1613_ = l_Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0(v___f_1609_, v___f_1610_, v___x_1612_, v_a_1611_, v___y_1605_);
v_snd_1614_ = lean_ctor_get(v___x_1613_, 1);
lean_inc(v_snd_1614_);
lean_dec_ref(v___x_1613_);
v___x_1615_ = lean_box(0);
v___x_1616_ = ((size_t)1ULL);
v___x_1617_ = lean_usize_add(v_i_1603_, v___x_1616_);
v_i_1603_ = v___x_1617_;
v_b_1604_ = v___x_1615_;
v___y_1605_ = v_snd_1614_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1___boxed(lean_object* v_text_1619_, lean_object* v_as_1620_, lean_object* v_sz_1621_, lean_object* v_i_1622_, lean_object* v_b_1623_, lean_object* v___y_1624_){
_start:
{
size_t v_sz_boxed_1625_; size_t v_i_boxed_1626_; lean_object* v_res_1627_; 
v_sz_boxed_1625_ = lean_unbox_usize(v_sz_1621_);
lean_dec(v_sz_1621_);
v_i_boxed_1626_ = lean_unbox_usize(v_i_1622_);
lean_dec(v_i_1622_);
v_res_1627_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1(v_text_1619_, v_as_1620_, v_sz_boxed_1625_, v_i_boxed_1626_, v_b_1623_, v___y_1624_);
lean_dec_ref(v_as_1620_);
return v_res_1627_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_findReferences(lean_object* v_text_1628_, lean_object* v_trees_1629_){
_start:
{
lean_object* v___x_1630_; size_t v_sz_1631_; size_t v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v_snd_1635_; 
v___x_1630_ = lean_box(0);
v_sz_1631_ = lean_array_size(v_trees_1629_);
v___x_1632_ = ((size_t)0ULL);
v___x_1633_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_1634_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_findReferences_spec__1(v_text_1628_, v_trees_1629_, v_sz_1631_, v___x_1632_, v___x_1630_, v___x_1633_);
v_snd_1635_ = lean_ctor_get(v___x_1634_, 1);
lean_inc(v_snd_1635_);
lean_dec_ref(v___x_1634_);
return v_snd_1635_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_findReferences___boxed(lean_object* v_text_1636_, lean_object* v_trees_1637_){
_start:
{
lean_object* v_res_1638_; 
v_res_1638_ = l_Lean_Server_findReferences(v_text_1636_, v_trees_1637_);
lean_dec_ref(v_trees_1637_);
return v_res_1638_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_1639_, lean_object* v_msg_1640_, lean_object* v___y_1641_){
_start:
{
lean_object* v___x_1642_; 
v___x_1642_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg(v_msg_1640_, v___y_1641_);
return v___x_1642_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0(lean_object* v_00_u03b1_1643_, lean_object* v_preNode_1644_, lean_object* v_postNode_1645_, lean_object* v_x_1646_, lean_object* v_x_1647_, lean_object* v___y_1648_){
_start:
{
lean_object* v___x_1649_; 
v___x_1649_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg(v_preNode_1644_, v_postNode_1645_, v_x_1646_, v_x_1647_, v___y_1648_);
return v___x_1649_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_1650_, lean_object* v_preNode_1651_, lean_object* v_postNode_1652_, lean_object* v___x_1653_, lean_object* v_x_1654_, lean_object* v_x_1655_, lean_object* v___y_1656_){
_start:
{
lean_object* v___x_1657_; 
v___x_1657_ = l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__2___redArg(v_preNode_1651_, v_postNode_1652_, v___x_1653_, v_x_1654_, v_x_1655_, v___y_1656_);
return v___x_1657_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg(lean_object* v_a_1658_, lean_object* v_x_1659_){
_start:
{
lean_object* v_key_1660_; lean_object* v_value_1661_; lean_object* v_tail_1662_; uint8_t v___x_1663_; 
v_key_1660_ = lean_ctor_get(v_x_1659_, 0);
v_value_1661_ = lean_ctor_get(v_x_1659_, 1);
v_tail_1662_ = lean_ctor_get(v_x_1659_, 2);
v___x_1663_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_1660_, v_a_1658_);
if (v___x_1663_ == 0)
{
v_x_1659_ = v_tail_1662_;
goto _start;
}
else
{
lean_inc(v_value_1661_);
return v_value_1661_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg___boxed(lean_object* v_a_1665_, lean_object* v_x_1666_){
_start:
{
lean_object* v_res_1667_; 
v_res_1667_ = l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg(v_a_1665_, v_x_1666_);
lean_dec(v_x_1666_);
lean_dec_ref(v_a_1665_);
return v_res_1667_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg(lean_object* v_m_1668_, lean_object* v_a_1669_){
_start:
{
lean_object* v_buckets_1670_; lean_object* v___x_1671_; uint64_t v___x_1672_; uint64_t v___x_1673_; uint64_t v___x_1674_; uint64_t v_fold_1675_; uint64_t v___x_1676_; uint64_t v___x_1677_; uint64_t v___x_1678_; size_t v___x_1679_; size_t v___x_1680_; size_t v___x_1681_; size_t v___x_1682_; size_t v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; 
v_buckets_1670_ = lean_ctor_get(v_m_1668_, 1);
v___x_1671_ = lean_array_get_size(v_buckets_1670_);
v___x_1672_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_1669_);
v___x_1673_ = 32ULL;
v___x_1674_ = lean_uint64_shift_right(v___x_1672_, v___x_1673_);
v_fold_1675_ = lean_uint64_xor(v___x_1672_, v___x_1674_);
v___x_1676_ = 16ULL;
v___x_1677_ = lean_uint64_shift_right(v_fold_1675_, v___x_1676_);
v___x_1678_ = lean_uint64_xor(v_fold_1675_, v___x_1677_);
v___x_1679_ = lean_uint64_to_usize(v___x_1678_);
v___x_1680_ = lean_usize_of_nat(v___x_1671_);
v___x_1681_ = ((size_t)1ULL);
v___x_1682_ = lean_usize_sub(v___x_1680_, v___x_1681_);
v___x_1683_ = lean_usize_land(v___x_1679_, v___x_1682_);
v___x_1684_ = lean_array_uget_borrowed(v_buckets_1670_, v___x_1683_);
v___x_1685_ = l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg(v_a_1669_, v___x_1684_);
return v___x_1685_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg___boxed(lean_object* v_m_1686_, lean_object* v_a_1687_){
_start:
{
lean_object* v_res_1688_; 
v_res_1688_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg(v_m_1686_, v_a_1687_);
lean_dec_ref(v_a_1687_);
lean_dec_ref(v_m_1686_);
return v_res_1688_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(lean_object* v_a_1689_, lean_object* v_x_1690_){
_start:
{
if (lean_obj_tag(v_x_1690_) == 0)
{
uint8_t v___x_1691_; 
v___x_1691_ = 0;
return v___x_1691_;
}
else
{
lean_object* v_key_1692_; lean_object* v_tail_1693_; uint8_t v___x_1694_; 
v_key_1692_ = lean_ctor_get(v_x_1690_, 0);
v_tail_1693_ = lean_ctor_get(v_x_1690_, 2);
v___x_1694_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_1692_, v_a_1689_);
if (v___x_1694_ == 0)
{
v_x_1690_ = v_tail_1693_;
goto _start;
}
else
{
return v___x_1694_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg___boxed(lean_object* v_a_1696_, lean_object* v_x_1697_){
_start:
{
uint8_t v_res_1698_; lean_object* v_r_1699_; 
v_res_1698_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_1696_, v_x_1697_);
lean_dec(v_x_1697_);
lean_dec_ref(v_a_1696_);
v_r_1699_ = lean_box(v_res_1698_);
return v_r_1699_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(lean_object* v_m_1700_, lean_object* v_a_1701_){
_start:
{
lean_object* v_buckets_1702_; lean_object* v___x_1703_; uint64_t v___x_1704_; uint64_t v___x_1705_; uint64_t v___x_1706_; uint64_t v_fold_1707_; uint64_t v___x_1708_; uint64_t v___x_1709_; uint64_t v___x_1710_; size_t v___x_1711_; size_t v___x_1712_; size_t v___x_1713_; size_t v___x_1714_; size_t v___x_1715_; lean_object* v___x_1716_; uint8_t v___x_1717_; 
v_buckets_1702_ = lean_ctor_get(v_m_1700_, 1);
v___x_1703_ = lean_array_get_size(v_buckets_1702_);
v___x_1704_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_1701_);
v___x_1705_ = 32ULL;
v___x_1706_ = lean_uint64_shift_right(v___x_1704_, v___x_1705_);
v_fold_1707_ = lean_uint64_xor(v___x_1704_, v___x_1706_);
v___x_1708_ = 16ULL;
v___x_1709_ = lean_uint64_shift_right(v_fold_1707_, v___x_1708_);
v___x_1710_ = lean_uint64_xor(v_fold_1707_, v___x_1709_);
v___x_1711_ = lean_uint64_to_usize(v___x_1710_);
v___x_1712_ = lean_usize_of_nat(v___x_1703_);
v___x_1713_ = ((size_t)1ULL);
v___x_1714_ = lean_usize_sub(v___x_1712_, v___x_1713_);
v___x_1715_ = lean_usize_land(v___x_1711_, v___x_1714_);
v___x_1716_ = lean_array_uget_borrowed(v_buckets_1702_, v___x_1715_);
v___x_1717_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_1701_, v___x_1716_);
return v___x_1717_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg___boxed(lean_object* v_m_1718_, lean_object* v_a_1719_){
_start:
{
uint8_t v_res_1720_; lean_object* v_r_1721_; 
v_res_1720_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(v_m_1718_, v_a_1719_);
lean_dec_ref(v_a_1719_);
lean_dec_ref(v_m_1718_);
v_r_1721_ = lean_box(v_res_1720_);
return v_r_1721_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(lean_object* v_idMap_1722_, lean_object* v_a_1723_){
_start:
{
uint8_t v___x_1724_; 
v___x_1724_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(v_idMap_1722_, v_a_1723_);
if (v___x_1724_ == 0)
{
return v_a_1723_;
}
else
{
lean_object* v___x_1725_; 
v___x_1725_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg(v_idMap_1722_, v_a_1723_);
lean_dec_ref(v_a_1723_);
v_a_1723_ = v___x_1725_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg___boxed(lean_object* v_idMap_1727_, lean_object* v_a_1728_){
_start:
{
lean_object* v_res_1729_; 
v_res_1729_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_idMap_1727_, v_a_1728_);
lean_dec_ref(v_idMap_1727_);
return v_res_1729_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative(lean_object* v_idMap_1730_, lean_object* v_id_1731_){
_start:
{
lean_object* v___x_1732_; 
v___x_1732_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_idMap_1730_, v_id_1731_);
return v___x_1732_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative___boxed(lean_object* v_idMap_1733_, lean_object* v_id_1734_){
_start:
{
lean_object* v_res_1735_; 
v_res_1735_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative(v_idMap_1733_, v_id_1734_);
lean_dec_ref(v_idMap_1733_);
return v_res_1735_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0(lean_object* v_00_u03b2_1736_, lean_object* v_m_1737_, lean_object* v_a_1738_){
_start:
{
uint8_t v___x_1739_; 
v___x_1739_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(v_m_1737_, v_a_1738_);
return v___x_1739_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___boxed(lean_object* v_00_u03b2_1740_, lean_object* v_m_1741_, lean_object* v_a_1742_){
_start:
{
uint8_t v_res_1743_; lean_object* v_r_1744_; 
v_res_1743_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0(v_00_u03b2_1740_, v_m_1741_, v_a_1742_);
lean_dec_ref(v_a_1742_);
lean_dec_ref(v_m_1741_);
v_r_1744_ = lean_box(v_res_1743_);
return v_r_1744_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1(lean_object* v_00_u03b2_1745_, lean_object* v_m_1746_, lean_object* v_a_1747_, lean_object* v_hma_1748_){
_start:
{
lean_object* v___x_1749_; 
v___x_1749_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___redArg(v_m_1746_, v_a_1747_);
return v___x_1749_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1___boxed(lean_object* v_00_u03b2_1750_, lean_object* v_m_1751_, lean_object* v_a_1752_, lean_object* v_hma_1753_){
_start:
{
lean_object* v_res_1754_; 
v_res_1754_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1(v_00_u03b2_1750_, v_m_1751_, v_a_1752_, v_hma_1753_);
lean_dec_ref(v_a_1752_);
lean_dec_ref(v_m_1751_);
return v_res_1754_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2(lean_object* v_idMap_1755_, lean_object* v_inst_1756_, lean_object* v_a_1757_){
_start:
{
lean_object* v___x_1758_; 
v___x_1758_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_idMap_1755_, v_a_1757_);
return v___x_1758_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___boxed(lean_object* v_idMap_1759_, lean_object* v_inst_1760_, lean_object* v_a_1761_){
_start:
{
lean_object* v_res_1762_; 
v_res_1762_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2(v_idMap_1759_, v_inst_1760_, v_a_1761_);
lean_dec_ref(v_idMap_1759_);
return v_res_1762_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0(lean_object* v_00_u03b2_1763_, lean_object* v_a_1764_, lean_object* v_x_1765_){
_start:
{
uint8_t v___x_1766_; 
v___x_1766_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_1764_, v_x_1765_);
return v___x_1766_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1767_, lean_object* v_a_1768_, lean_object* v_x_1769_){
_start:
{
uint8_t v_res_1770_; lean_object* v_r_1771_; 
v_res_1770_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0(v_00_u03b2_1767_, v_a_1768_, v_x_1769_);
lean_dec(v_x_1769_);
lean_dec_ref(v_a_1768_);
v_r_1771_ = lean_box(v_res_1770_);
return v_r_1771_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2(lean_object* v_00_u03b2_1772_, lean_object* v_a_1773_, lean_object* v_x_1774_, lean_object* v_x_1775_){
_start:
{
lean_object* v___x_1776_; 
v___x_1776_ = l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___redArg(v_a_1773_, v_x_1774_);
return v___x_1776_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1777_, lean_object* v_a_1778_, lean_object* v_x_1779_, lean_object* v_x_1780_){
_start:
{
lean_object* v_res_1781_; 
v_res_1781_ = l_Std_DHashMap_Internal_AssocList_get___at___00Std_DHashMap_Internal_Raw_u2080_Const_get___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__1_spec__2(v_00_u03b2_1777_, v_a_1778_, v_x_1779_, v_x_1780_);
lean_dec(v_x_1779_);
lean_dec_ref(v_a_1778_);
return v_res_1781_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__4(lean_object* v_a_1782_, lean_object* v_a_1783_){
_start:
{
if (lean_obj_tag(v_a_1782_) == 0)
{
lean_object* v___x_1784_; 
v___x_1784_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1784_, 0, v_a_1783_);
return v___x_1784_;
}
else
{
if (lean_obj_tag(v_a_1783_) == 0)
{
lean_object* v_tail_1785_; 
v_tail_1785_ = lean_ctor_get(v_a_1782_, 2);
lean_inc(v_tail_1785_);
lean_dec_ref_known(v_a_1782_, 3);
v_a_1782_ = v_tail_1785_;
goto _start;
}
else
{
lean_object* v_key_1787_; 
v_key_1787_ = lean_ctor_get(v_a_1782_, 0);
if (lean_obj_tag(v_key_1787_) == 0)
{
lean_object* v_tail_1788_; 
lean_inc_ref(v_key_1787_);
lean_dec_ref_known(v_a_1783_, 2);
v_tail_1788_ = lean_ctor_get(v_a_1782_, 2);
lean_inc(v_tail_1788_);
lean_dec_ref_known(v_a_1782_, 3);
v_a_1782_ = v_tail_1788_;
v_a_1783_ = v_key_1787_;
goto _start;
}
else
{
lean_object* v_tail_1790_; 
v_tail_1790_ = lean_ctor_get(v_a_1782_, 2);
lean_inc(v_tail_1790_);
lean_dec_ref_known(v_a_1782_, 3);
v_a_1782_ = v_tail_1790_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5(lean_object* v_as_1792_, size_t v_sz_1793_, size_t v_i_1794_, lean_object* v_b_1795_){
_start:
{
uint8_t v___x_1796_; 
v___x_1796_ = lean_usize_dec_lt(v_i_1794_, v_sz_1793_);
if (v___x_1796_ == 0)
{
return v_b_1795_;
}
else
{
lean_object* v_a_1797_; lean_object* v___x_1798_; 
v_a_1797_ = lean_array_uget_borrowed(v_as_1792_, v_i_1794_);
lean_inc(v_a_1797_);
v___x_1798_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__4(v_a_1797_, v_b_1795_);
if (lean_obj_tag(v___x_1798_) == 0)
{
lean_object* v_a_1799_; 
v_a_1799_ = lean_ctor_get(v___x_1798_, 0);
lean_inc(v_a_1799_);
lean_dec_ref_known(v___x_1798_, 1);
return v_a_1799_;
}
else
{
lean_object* v_a_1800_; size_t v___x_1801_; size_t v___x_1802_; 
v_a_1800_ = lean_ctor_get(v___x_1798_, 0);
lean_inc(v_a_1800_);
lean_dec_ref_known(v___x_1798_, 1);
v___x_1801_ = ((size_t)1ULL);
v___x_1802_ = lean_usize_add(v_i_1794_, v___x_1801_);
v_i_1794_ = v___x_1802_;
v_b_1795_ = v_a_1800_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5___boxed(lean_object* v_as_1804_, lean_object* v_sz_1805_, lean_object* v_i_1806_, lean_object* v_b_1807_){
_start:
{
size_t v_sz_boxed_1808_; size_t v_i_boxed_1809_; lean_object* v_res_1810_; 
v_sz_boxed_1808_ = lean_unbox_usize(v_sz_1805_);
lean_dec(v_sz_1805_);
v_i_boxed_1809_ = lean_unbox_usize(v_i_1806_);
lean_dec(v_i_1806_);
v_res_1810_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5(v_as_1804_, v_sz_boxed_1808_, v_i_boxed_1809_, v_b_1807_);
lean_dec_ref(v_as_1804_);
return v_res_1810_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6___redArg(lean_object* v_a_1811_, lean_object* v_b_1812_, lean_object* v_x_1813_){
_start:
{
if (lean_obj_tag(v_x_1813_) == 0)
{
lean_dec(v_b_1812_);
lean_dec_ref(v_a_1811_);
return v_x_1813_;
}
else
{
lean_object* v_key_1814_; lean_object* v_value_1815_; lean_object* v_tail_1816_; lean_object* v___x_1818_; uint8_t v_isShared_1819_; uint8_t v_isSharedCheck_1828_; 
v_key_1814_ = lean_ctor_get(v_x_1813_, 0);
v_value_1815_ = lean_ctor_get(v_x_1813_, 1);
v_tail_1816_ = lean_ctor_get(v_x_1813_, 2);
v_isSharedCheck_1828_ = !lean_is_exclusive(v_x_1813_);
if (v_isSharedCheck_1828_ == 0)
{
v___x_1818_ = v_x_1813_;
v_isShared_1819_ = v_isSharedCheck_1828_;
goto v_resetjp_1817_;
}
else
{
lean_inc(v_tail_1816_);
lean_inc(v_value_1815_);
lean_inc(v_key_1814_);
lean_dec(v_x_1813_);
v___x_1818_ = lean_box(0);
v_isShared_1819_ = v_isSharedCheck_1828_;
goto v_resetjp_1817_;
}
v_resetjp_1817_:
{
uint8_t v___x_1820_; 
v___x_1820_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_1814_, v_a_1811_);
if (v___x_1820_ == 0)
{
lean_object* v___x_1821_; lean_object* v___x_1823_; 
v___x_1821_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6___redArg(v_a_1811_, v_b_1812_, v_tail_1816_);
if (v_isShared_1819_ == 0)
{
lean_ctor_set(v___x_1818_, 2, v___x_1821_);
v___x_1823_ = v___x_1818_;
goto v_reusejp_1822_;
}
else
{
lean_object* v_reuseFailAlloc_1824_; 
v_reuseFailAlloc_1824_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1824_, 0, v_key_1814_);
lean_ctor_set(v_reuseFailAlloc_1824_, 1, v_value_1815_);
lean_ctor_set(v_reuseFailAlloc_1824_, 2, v___x_1821_);
v___x_1823_ = v_reuseFailAlloc_1824_;
goto v_reusejp_1822_;
}
v_reusejp_1822_:
{
return v___x_1823_;
}
}
else
{
lean_object* v___x_1826_; 
lean_dec(v_value_1815_);
lean_dec(v_key_1814_);
if (v_isShared_1819_ == 0)
{
lean_ctor_set(v___x_1818_, 1, v_b_1812_);
lean_ctor_set(v___x_1818_, 0, v_a_1811_);
v___x_1826_ = v___x_1818_;
goto v_reusejp_1825_;
}
else
{
lean_object* v_reuseFailAlloc_1827_; 
v_reuseFailAlloc_1827_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1827_, 0, v_a_1811_);
lean_ctor_set(v_reuseFailAlloc_1827_, 1, v_b_1812_);
lean_ctor_set(v_reuseFailAlloc_1827_, 2, v_tail_1816_);
v___x_1826_ = v_reuseFailAlloc_1827_;
goto v_reusejp_1825_;
}
v_reusejp_1825_:
{
return v___x_1826_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15___redArg(lean_object* v_x_1829_, lean_object* v_x_1830_){
_start:
{
if (lean_obj_tag(v_x_1830_) == 0)
{
return v_x_1829_;
}
else
{
lean_object* v_key_1831_; lean_object* v_value_1832_; lean_object* v_tail_1833_; lean_object* v___x_1835_; uint8_t v_isShared_1836_; uint8_t v_isSharedCheck_1856_; 
v_key_1831_ = lean_ctor_get(v_x_1830_, 0);
v_value_1832_ = lean_ctor_get(v_x_1830_, 1);
v_tail_1833_ = lean_ctor_get(v_x_1830_, 2);
v_isSharedCheck_1856_ = !lean_is_exclusive(v_x_1830_);
if (v_isSharedCheck_1856_ == 0)
{
v___x_1835_ = v_x_1830_;
v_isShared_1836_ = v_isSharedCheck_1856_;
goto v_resetjp_1834_;
}
else
{
lean_inc(v_tail_1833_);
lean_inc(v_value_1832_);
lean_inc(v_key_1831_);
lean_dec(v_x_1830_);
v___x_1835_ = lean_box(0);
v_isShared_1836_ = v_isSharedCheck_1856_;
goto v_resetjp_1834_;
}
v_resetjp_1834_:
{
lean_object* v___x_1837_; uint64_t v___x_1838_; uint64_t v___x_1839_; uint64_t v___x_1840_; uint64_t v_fold_1841_; uint64_t v___x_1842_; uint64_t v___x_1843_; uint64_t v___x_1844_; size_t v___x_1845_; size_t v___x_1846_; size_t v___x_1847_; size_t v___x_1848_; size_t v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1852_; 
v___x_1837_ = lean_array_get_size(v_x_1829_);
v___x_1838_ = l_Lean_Lsp_instHashableRefIdent_hash(v_key_1831_);
v___x_1839_ = 32ULL;
v___x_1840_ = lean_uint64_shift_right(v___x_1838_, v___x_1839_);
v_fold_1841_ = lean_uint64_xor(v___x_1838_, v___x_1840_);
v___x_1842_ = 16ULL;
v___x_1843_ = lean_uint64_shift_right(v_fold_1841_, v___x_1842_);
v___x_1844_ = lean_uint64_xor(v_fold_1841_, v___x_1843_);
v___x_1845_ = lean_uint64_to_usize(v___x_1844_);
v___x_1846_ = lean_usize_of_nat(v___x_1837_);
v___x_1847_ = ((size_t)1ULL);
v___x_1848_ = lean_usize_sub(v___x_1846_, v___x_1847_);
v___x_1849_ = lean_usize_land(v___x_1845_, v___x_1848_);
v___x_1850_ = lean_array_uget_borrowed(v_x_1829_, v___x_1849_);
lean_inc(v___x_1850_);
if (v_isShared_1836_ == 0)
{
lean_ctor_set(v___x_1835_, 2, v___x_1850_);
v___x_1852_ = v___x_1835_;
goto v_reusejp_1851_;
}
else
{
lean_object* v_reuseFailAlloc_1855_; 
v_reuseFailAlloc_1855_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1855_, 0, v_key_1831_);
lean_ctor_set(v_reuseFailAlloc_1855_, 1, v_value_1832_);
lean_ctor_set(v_reuseFailAlloc_1855_, 2, v___x_1850_);
v___x_1852_ = v_reuseFailAlloc_1855_;
goto v_reusejp_1851_;
}
v_reusejp_1851_:
{
lean_object* v___x_1853_; 
v___x_1853_ = lean_array_uset(v_x_1829_, v___x_1849_, v___x_1852_);
v_x_1829_ = v___x_1853_;
v_x_1830_ = v_tail_1833_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5___redArg(lean_object* v_i_1857_, lean_object* v_source_1858_, lean_object* v_target_1859_){
_start:
{
lean_object* v___x_1860_; uint8_t v___x_1861_; 
v___x_1860_ = lean_array_get_size(v_source_1858_);
v___x_1861_ = lean_nat_dec_lt(v_i_1857_, v___x_1860_);
if (v___x_1861_ == 0)
{
lean_dec_ref(v_source_1858_);
lean_dec(v_i_1857_);
return v_target_1859_;
}
else
{
lean_object* v_es_1862_; lean_object* v___x_1863_; lean_object* v_source_1864_; lean_object* v_target_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; 
v_es_1862_ = lean_array_fget(v_source_1858_, v_i_1857_);
v___x_1863_ = lean_box(0);
v_source_1864_ = lean_array_fset(v_source_1858_, v_i_1857_, v___x_1863_);
v_target_1865_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15___redArg(v_target_1859_, v_es_1862_);
v___x_1866_ = lean_unsigned_to_nat(1u);
v___x_1867_ = lean_nat_add(v_i_1857_, v___x_1866_);
lean_dec(v_i_1857_);
v_i_1857_ = v___x_1867_;
v_source_1858_ = v_source_1864_;
v_target_1859_ = v_target_1865_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4___redArg(lean_object* v_data_1869_){
_start:
{
lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v_nbuckets_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; 
v___x_1870_ = lean_array_get_size(v_data_1869_);
v___x_1871_ = lean_unsigned_to_nat(2u);
v_nbuckets_1872_ = lean_nat_mul(v___x_1870_, v___x_1871_);
v___x_1873_ = lean_unsigned_to_nat(0u);
v___x_1874_ = lean_box(0);
v___x_1875_ = lean_mk_array(v_nbuckets_1872_, v___x_1874_);
v___x_1876_ = lean_array_propagate_mark(v_data_1869_, v___x_1875_);
v___x_1877_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5___redArg(v___x_1873_, v_data_1869_, v___x_1876_);
return v___x_1877_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(lean_object* v_m_1878_, lean_object* v_a_1879_, lean_object* v_b_1880_){
_start:
{
lean_object* v_size_1881_; lean_object* v_buckets_1882_; lean_object* v___x_1884_; uint8_t v_isShared_1885_; uint8_t v_isSharedCheck_1925_; 
v_size_1881_ = lean_ctor_get(v_m_1878_, 0);
v_buckets_1882_ = lean_ctor_get(v_m_1878_, 1);
v_isSharedCheck_1925_ = !lean_is_exclusive(v_m_1878_);
if (v_isSharedCheck_1925_ == 0)
{
v___x_1884_ = v_m_1878_;
v_isShared_1885_ = v_isSharedCheck_1925_;
goto v_resetjp_1883_;
}
else
{
lean_inc(v_buckets_1882_);
lean_inc(v_size_1881_);
lean_dec(v_m_1878_);
v___x_1884_ = lean_box(0);
v_isShared_1885_ = v_isSharedCheck_1925_;
goto v_resetjp_1883_;
}
v_resetjp_1883_:
{
lean_object* v___x_1886_; uint64_t v___x_1887_; uint64_t v___x_1888_; uint64_t v___x_1889_; uint64_t v_fold_1890_; uint64_t v___x_1891_; uint64_t v___x_1892_; uint64_t v___x_1893_; size_t v___x_1894_; size_t v___x_1895_; size_t v___x_1896_; size_t v___x_1897_; size_t v___x_1898_; lean_object* v_bkt_1899_; uint8_t v___x_1900_; 
v___x_1886_ = lean_array_get_size(v_buckets_1882_);
v___x_1887_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_1879_);
v___x_1888_ = 32ULL;
v___x_1889_ = lean_uint64_shift_right(v___x_1887_, v___x_1888_);
v_fold_1890_ = lean_uint64_xor(v___x_1887_, v___x_1889_);
v___x_1891_ = 16ULL;
v___x_1892_ = lean_uint64_shift_right(v_fold_1890_, v___x_1891_);
v___x_1893_ = lean_uint64_xor(v_fold_1890_, v___x_1892_);
v___x_1894_ = lean_uint64_to_usize(v___x_1893_);
v___x_1895_ = lean_usize_of_nat(v___x_1886_);
v___x_1896_ = ((size_t)1ULL);
v___x_1897_ = lean_usize_sub(v___x_1895_, v___x_1896_);
v___x_1898_ = lean_usize_land(v___x_1894_, v___x_1897_);
v_bkt_1899_ = lean_array_uget_borrowed(v_buckets_1882_, v___x_1898_);
v___x_1900_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_1879_, v_bkt_1899_);
if (v___x_1900_ == 0)
{
lean_object* v___x_1901_; lean_object* v_size_x27_1902_; lean_object* v___x_1903_; lean_object* v_buckets_x27_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; uint8_t v___x_1910_; 
v___x_1901_ = lean_unsigned_to_nat(1u);
v_size_x27_1902_ = lean_nat_add(v_size_1881_, v___x_1901_);
lean_dec(v_size_1881_);
lean_inc(v_bkt_1899_);
v___x_1903_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1903_, 0, v_a_1879_);
lean_ctor_set(v___x_1903_, 1, v_b_1880_);
lean_ctor_set(v___x_1903_, 2, v_bkt_1899_);
v_buckets_x27_1904_ = lean_array_uset(v_buckets_1882_, v___x_1898_, v___x_1903_);
v___x_1905_ = lean_unsigned_to_nat(4u);
v___x_1906_ = lean_nat_mul(v_size_x27_1902_, v___x_1905_);
v___x_1907_ = lean_unsigned_to_nat(3u);
v___x_1908_ = lean_nat_div(v___x_1906_, v___x_1907_);
lean_dec(v___x_1906_);
v___x_1909_ = lean_array_get_size(v_buckets_x27_1904_);
v___x_1910_ = lean_nat_dec_le(v___x_1908_, v___x_1909_);
lean_dec(v___x_1908_);
if (v___x_1910_ == 0)
{
lean_object* v_val_1911_; lean_object* v___x_1913_; 
v_val_1911_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4___redArg(v_buckets_x27_1904_);
if (v_isShared_1885_ == 0)
{
lean_ctor_set(v___x_1884_, 1, v_val_1911_);
lean_ctor_set(v___x_1884_, 0, v_size_x27_1902_);
v___x_1913_ = v___x_1884_;
goto v_reusejp_1912_;
}
else
{
lean_object* v_reuseFailAlloc_1914_; 
v_reuseFailAlloc_1914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1914_, 0, v_size_x27_1902_);
lean_ctor_set(v_reuseFailAlloc_1914_, 1, v_val_1911_);
v___x_1913_ = v_reuseFailAlloc_1914_;
goto v_reusejp_1912_;
}
v_reusejp_1912_:
{
return v___x_1913_;
}
}
else
{
lean_object* v___x_1916_; 
if (v_isShared_1885_ == 0)
{
lean_ctor_set(v___x_1884_, 1, v_buckets_x27_1904_);
lean_ctor_set(v___x_1884_, 0, v_size_x27_1902_);
v___x_1916_ = v___x_1884_;
goto v_reusejp_1915_;
}
else
{
lean_object* v_reuseFailAlloc_1917_; 
v_reuseFailAlloc_1917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1917_, 0, v_size_x27_1902_);
lean_ctor_set(v_reuseFailAlloc_1917_, 1, v_buckets_x27_1904_);
v___x_1916_ = v_reuseFailAlloc_1917_;
goto v_reusejp_1915_;
}
v_reusejp_1915_:
{
return v___x_1916_;
}
}
}
else
{
lean_object* v___x_1918_; lean_object* v_buckets_x27_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1923_; 
lean_inc(v_bkt_1899_);
v___x_1918_ = lean_box(0);
v_buckets_x27_1919_ = lean_array_uset(v_buckets_1882_, v___x_1898_, v___x_1918_);
v___x_1920_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6___redArg(v_a_1879_, v_b_1880_, v_bkt_1899_);
v___x_1921_ = lean_array_uset(v_buckets_x27_1919_, v___x_1898_, v___x_1920_);
if (v_isShared_1885_ == 0)
{
lean_ctor_set(v___x_1884_, 1, v___x_1921_);
v___x_1923_ = v___x_1884_;
goto v_reusejp_1922_;
}
else
{
lean_object* v_reuseFailAlloc_1924_; 
v_reuseFailAlloc_1924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1924_, 0, v_size_1881_);
lean_ctor_set(v_reuseFailAlloc_1924_, 1, v___x_1921_);
v___x_1923_ = v_reuseFailAlloc_1924_;
goto v_reusejp_1922_;
}
v_reusejp_1922_:
{
return v___x_1923_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__6(lean_object* v___x_1926_, lean_object* v_a_1927_, lean_object* v_a_1928_){
_start:
{
if (lean_obj_tag(v_a_1927_) == 0)
{
lean_object* v___x_1929_; 
lean_dec_ref(v___x_1926_);
v___x_1929_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1929_, 0, v_a_1928_);
return v___x_1929_;
}
else
{
lean_object* v_key_1930_; lean_object* v_tail_1931_; uint8_t v___x_1932_; 
v_key_1930_ = lean_ctor_get(v_a_1927_, 0);
lean_inc(v_key_1930_);
v_tail_1931_ = lean_ctor_get(v_a_1927_, 2);
lean_inc(v_tail_1931_);
lean_dec_ref_known(v_a_1927_, 3);
v___x_1932_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_1930_, v___x_1926_);
if (v___x_1932_ == 0)
{
lean_object* v___x_1933_; 
lean_inc_ref(v___x_1926_);
v___x_1933_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(v_a_1928_, v_key_1930_, v___x_1926_);
v_a_1927_ = v_tail_1931_;
v_a_1928_ = v___x_1933_;
goto _start;
}
else
{
lean_dec(v_key_1930_);
v_a_1927_ = v_tail_1931_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7(lean_object* v___x_1936_, lean_object* v_as_1937_, size_t v_sz_1938_, size_t v_i_1939_, lean_object* v_b_1940_){
_start:
{
uint8_t v___x_1941_; 
v___x_1941_ = lean_usize_dec_lt(v_i_1939_, v_sz_1938_);
if (v___x_1941_ == 0)
{
lean_dec_ref(v___x_1936_);
return v_b_1940_;
}
else
{
lean_object* v_a_1942_; lean_object* v___x_1943_; 
v_a_1942_ = lean_array_uget_borrowed(v_as_1937_, v_i_1939_);
lean_inc(v_a_1942_);
lean_inc_ref(v___x_1936_);
v___x_1943_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__6(v___x_1936_, v_a_1942_, v_b_1940_);
if (lean_obj_tag(v___x_1943_) == 0)
{
lean_object* v_a_1944_; 
lean_dec_ref(v___x_1936_);
v_a_1944_ = lean_ctor_get(v___x_1943_, 0);
lean_inc(v_a_1944_);
lean_dec_ref_known(v___x_1943_, 1);
return v_a_1944_;
}
else
{
lean_object* v_a_1945_; size_t v___x_1946_; size_t v___x_1947_; 
v_a_1945_ = lean_ctor_get(v___x_1943_, 0);
lean_inc(v_a_1945_);
lean_dec_ref_known(v___x_1943_, 1);
v___x_1946_ = ((size_t)1ULL);
v___x_1947_ = lean_usize_add(v_i_1939_, v___x_1946_);
v_i_1939_ = v___x_1947_;
v_b_1940_ = v_a_1945_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7___boxed(lean_object* v___x_1949_, lean_object* v_as_1950_, lean_object* v_sz_1951_, lean_object* v_i_1952_, lean_object* v_b_1953_){
_start:
{
size_t v_sz_boxed_1954_; size_t v_i_boxed_1955_; lean_object* v_res_1956_; 
v_sz_boxed_1954_ = lean_unbox_usize(v_sz_1951_);
lean_dec(v_sz_1951_);
v_i_boxed_1955_ = lean_unbox_usize(v_i_1952_);
lean_dec(v_i_1952_);
v_res_1956_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7(v___x_1949_, v_as_1950_, v_sz_boxed_1954_, v_i_boxed_1955_, v_b_1953_);
lean_dec_ref(v_as_1950_);
return v_res_1956_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__8(lean_object* v_a_1957_, lean_object* v_a_1958_){
_start:
{
if (lean_obj_tag(v_a_1957_) == 0)
{
lean_object* v___x_1959_; 
v___x_1959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1959_, 0, v_a_1958_);
return v___x_1959_;
}
else
{
lean_object* v_value_1960_; lean_object* v_key_1961_; lean_object* v_tail_1962_; lean_object* v_buckets_1963_; size_t v_sz_1964_; size_t v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; 
v_value_1960_ = lean_ctor_get(v_a_1957_, 1);
lean_inc(v_value_1960_);
v_key_1961_ = lean_ctor_get(v_a_1957_, 0);
lean_inc(v_key_1961_);
v_tail_1962_ = lean_ctor_get(v_a_1957_, 2);
lean_inc(v_tail_1962_);
lean_dec_ref_known(v_a_1957_, 3);
v_buckets_1963_ = lean_ctor_get(v_value_1960_, 1);
lean_inc_ref(v_buckets_1963_);
lean_dec(v_value_1960_);
v_sz_1964_ = lean_array_size(v_buckets_1963_);
v___x_1965_ = ((size_t)0ULL);
v___x_1966_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__5(v_buckets_1963_, v_sz_1964_, v___x_1965_, v_key_1961_);
v___x_1967_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__7(v___x_1966_, v_buckets_1963_, v_sz_1964_, v___x_1965_, v_a_1958_);
lean_dec_ref(v_buckets_1963_);
v_a_1957_ = v_tail_1962_;
v_a_1958_ = v___x_1967_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11(lean_object* v_as_1969_, size_t v_sz_1970_, size_t v_i_1971_, lean_object* v_b_1972_){
_start:
{
uint8_t v___x_1973_; 
v___x_1973_ = lean_usize_dec_lt(v_i_1971_, v_sz_1970_);
if (v___x_1973_ == 0)
{
return v_b_1972_;
}
else
{
lean_object* v_a_1974_; lean_object* v___x_1975_; 
v_a_1974_ = lean_array_uget_borrowed(v_as_1969_, v_i_1971_);
lean_inc(v_a_1974_);
v___x_1975_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__8(v_a_1974_, v_b_1972_);
if (lean_obj_tag(v___x_1975_) == 0)
{
lean_object* v_a_1976_; 
v_a_1976_ = lean_ctor_get(v___x_1975_, 0);
lean_inc(v_a_1976_);
lean_dec_ref_known(v___x_1975_, 1);
return v_a_1976_;
}
else
{
lean_object* v_a_1977_; size_t v___x_1978_; size_t v___x_1979_; 
v_a_1977_ = lean_ctor_get(v___x_1975_, 0);
lean_inc(v_a_1977_);
lean_dec_ref_known(v___x_1975_, 1);
v___x_1978_ = ((size_t)1ULL);
v___x_1979_ = lean_usize_add(v_i_1971_, v___x_1978_);
v_i_1971_ = v___x_1979_;
v_b_1972_ = v_a_1977_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11___boxed(lean_object* v_as_1981_, lean_object* v_sz_1982_, lean_object* v_i_1983_, lean_object* v_b_1984_){
_start:
{
size_t v_sz_boxed_1985_; size_t v_i_boxed_1986_; lean_object* v_res_1987_; 
v_sz_boxed_1985_ = lean_unbox_usize(v_sz_1982_);
lean_dec(v_sz_1982_);
v_i_boxed_1986_ = lean_unbox_usize(v_i_1983_);
lean_dec(v_i_1983_);
v_res_1987_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11(v_as_1981_, v_sz_boxed_1985_, v_i_boxed_1986_, v_b_1984_);
lean_dec_ref(v_as_1981_);
return v_res_1987_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(lean_object* v_a_1988_, lean_object* v_x_1989_){
_start:
{
if (lean_obj_tag(v_x_1989_) == 0)
{
return v_x_1989_;
}
else
{
lean_object* v_key_1990_; lean_object* v_value_1991_; lean_object* v_tail_1992_; lean_object* v___x_1994_; uint8_t v_isShared_1995_; uint8_t v_isSharedCheck_2001_; 
v_key_1990_ = lean_ctor_get(v_x_1989_, 0);
v_value_1991_ = lean_ctor_get(v_x_1989_, 1);
v_tail_1992_ = lean_ctor_get(v_x_1989_, 2);
v_isSharedCheck_2001_ = !lean_is_exclusive(v_x_1989_);
if (v_isSharedCheck_2001_ == 0)
{
v___x_1994_ = v_x_1989_;
v_isShared_1995_ = v_isSharedCheck_2001_;
goto v_resetjp_1993_;
}
else
{
lean_inc(v_tail_1992_);
lean_inc(v_value_1991_);
lean_inc(v_key_1990_);
lean_dec(v_x_1989_);
v___x_1994_ = lean_box(0);
v_isShared_1995_ = v_isSharedCheck_2001_;
goto v_resetjp_1993_;
}
v_resetjp_1993_:
{
uint8_t v___x_1996_; 
v___x_1996_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_1990_, v_a_1988_);
if (v___x_1996_ == 0)
{
lean_object* v___x_1997_; lean_object* v___x_1999_; 
v___x_1997_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(v_a_1988_, v_tail_1992_);
if (v_isShared_1995_ == 0)
{
lean_ctor_set(v___x_1994_, 2, v___x_1997_);
v___x_1999_ = v___x_1994_;
goto v_reusejp_1998_;
}
else
{
lean_object* v_reuseFailAlloc_2000_; 
v_reuseFailAlloc_2000_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2000_, 0, v_key_1990_);
lean_ctor_set(v_reuseFailAlloc_2000_, 1, v_value_1991_);
lean_ctor_set(v_reuseFailAlloc_2000_, 2, v___x_1997_);
v___x_1999_ = v_reuseFailAlloc_2000_;
goto v_reusejp_1998_;
}
v_reusejp_1998_:
{
return v___x_1999_;
}
}
else
{
lean_del_object(v___x_1994_);
lean_dec(v_value_1991_);
lean_dec(v_key_1990_);
return v_tail_1992_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg___boxed(lean_object* v_a_2002_, lean_object* v_x_2003_){
_start:
{
lean_object* v_res_2004_; 
v_res_2004_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(v_a_2002_, v_x_2003_);
lean_dec_ref(v_a_2002_);
return v_res_2004_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg(lean_object* v_m_2005_, lean_object* v_a_2006_){
_start:
{
lean_object* v_size_2007_; lean_object* v_buckets_2008_; lean_object* v___x_2009_; uint64_t v___x_2010_; uint64_t v___x_2011_; uint64_t v___x_2012_; uint64_t v_fold_2013_; uint64_t v___x_2014_; uint64_t v___x_2015_; uint64_t v___x_2016_; size_t v___x_2017_; size_t v___x_2018_; size_t v___x_2019_; size_t v___x_2020_; size_t v___x_2021_; lean_object* v_bkt_2022_; uint8_t v___x_2023_; 
v_size_2007_ = lean_ctor_get(v_m_2005_, 0);
v_buckets_2008_ = lean_ctor_get(v_m_2005_, 1);
v___x_2009_ = lean_array_get_size(v_buckets_2008_);
v___x_2010_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_2006_);
v___x_2011_ = 32ULL;
v___x_2012_ = lean_uint64_shift_right(v___x_2010_, v___x_2011_);
v_fold_2013_ = lean_uint64_xor(v___x_2010_, v___x_2012_);
v___x_2014_ = 16ULL;
v___x_2015_ = lean_uint64_shift_right(v_fold_2013_, v___x_2014_);
v___x_2016_ = lean_uint64_xor(v_fold_2013_, v___x_2015_);
v___x_2017_ = lean_uint64_to_usize(v___x_2016_);
v___x_2018_ = lean_usize_of_nat(v___x_2009_);
v___x_2019_ = ((size_t)1ULL);
v___x_2020_ = lean_usize_sub(v___x_2018_, v___x_2019_);
v___x_2021_ = lean_usize_land(v___x_2017_, v___x_2020_);
v_bkt_2022_ = lean_array_uget_borrowed(v_buckets_2008_, v___x_2021_);
v___x_2023_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_2006_, v_bkt_2022_);
if (v___x_2023_ == 0)
{
return v_m_2005_;
}
else
{
lean_object* v___x_2025_; uint8_t v_isShared_2026_; uint8_t v_isSharedCheck_2036_; 
lean_inc(v_bkt_2022_);
lean_inc_ref(v_buckets_2008_);
lean_inc(v_size_2007_);
v_isSharedCheck_2036_ = !lean_is_exclusive(v_m_2005_);
if (v_isSharedCheck_2036_ == 0)
{
lean_object* v_unused_2037_; lean_object* v_unused_2038_; 
v_unused_2037_ = lean_ctor_get(v_m_2005_, 1);
lean_dec(v_unused_2037_);
v_unused_2038_ = lean_ctor_get(v_m_2005_, 0);
lean_dec(v_unused_2038_);
v___x_2025_ = v_m_2005_;
v_isShared_2026_ = v_isSharedCheck_2036_;
goto v_resetjp_2024_;
}
else
{
lean_dec(v_m_2005_);
v___x_2025_ = lean_box(0);
v_isShared_2026_ = v_isSharedCheck_2036_;
goto v_resetjp_2024_;
}
v_resetjp_2024_:
{
lean_object* v___x_2027_; lean_object* v_buckets_x27_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2034_; 
v___x_2027_ = lean_box(0);
v_buckets_x27_2028_ = lean_array_uset(v_buckets_2008_, v___x_2021_, v___x_2027_);
v___x_2029_ = lean_unsigned_to_nat(1u);
v___x_2030_ = lean_nat_sub(v_size_2007_, v___x_2029_);
lean_dec(v_size_2007_);
v___x_2031_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(v_a_2006_, v_bkt_2022_);
v___x_2032_ = lean_array_uset(v_buckets_x27_2028_, v___x_2021_, v___x_2031_);
if (v_isShared_2026_ == 0)
{
lean_ctor_set(v___x_2025_, 1, v___x_2032_);
lean_ctor_set(v___x_2025_, 0, v___x_2030_);
v___x_2034_ = v___x_2025_;
goto v_reusejp_2033_;
}
else
{
lean_object* v_reuseFailAlloc_2035_; 
v_reuseFailAlloc_2035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2035_, 0, v___x_2030_);
lean_ctor_set(v_reuseFailAlloc_2035_, 1, v___x_2032_);
v___x_2034_ = v_reuseFailAlloc_2035_;
goto v_reusejp_2033_;
}
v_reusejp_2033_:
{
return v___x_2034_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg___boxed(lean_object* v_m_2039_, lean_object* v_a_2040_){
_start:
{
lean_object* v_res_2041_; 
v_res_2041_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg(v_m_2039_, v_a_2040_);
lean_dec_ref(v_a_2040_);
return v_res_2041_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2___redArg(lean_object* v_m_2042_, lean_object* v_a_2043_, lean_object* v_b_2044_){
_start:
{
lean_object* v_size_2045_; lean_object* v_buckets_2046_; lean_object* v___x_2047_; uint64_t v___x_2048_; uint64_t v___x_2049_; uint64_t v___x_2050_; uint64_t v_fold_2051_; uint64_t v___x_2052_; uint64_t v___x_2053_; uint64_t v___x_2054_; size_t v___x_2055_; size_t v___x_2056_; size_t v___x_2057_; size_t v___x_2058_; size_t v___x_2059_; lean_object* v_bkt_2060_; uint8_t v___x_2061_; 
v_size_2045_ = lean_ctor_get(v_m_2042_, 0);
v_buckets_2046_ = lean_ctor_get(v_m_2042_, 1);
v___x_2047_ = lean_array_get_size(v_buckets_2046_);
v___x_2048_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_2043_);
v___x_2049_ = 32ULL;
v___x_2050_ = lean_uint64_shift_right(v___x_2048_, v___x_2049_);
v_fold_2051_ = lean_uint64_xor(v___x_2048_, v___x_2050_);
v___x_2052_ = 16ULL;
v___x_2053_ = lean_uint64_shift_right(v_fold_2051_, v___x_2052_);
v___x_2054_ = lean_uint64_xor(v_fold_2051_, v___x_2053_);
v___x_2055_ = lean_uint64_to_usize(v___x_2054_);
v___x_2056_ = lean_usize_of_nat(v___x_2047_);
v___x_2057_ = ((size_t)1ULL);
v___x_2058_ = lean_usize_sub(v___x_2056_, v___x_2057_);
v___x_2059_ = lean_usize_land(v___x_2055_, v___x_2058_);
v_bkt_2060_ = lean_array_uget_borrowed(v_buckets_2046_, v___x_2059_);
v___x_2061_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0_spec__0___redArg(v_a_2043_, v_bkt_2060_);
if (v___x_2061_ == 0)
{
lean_object* v___x_2063_; uint8_t v_isShared_2064_; uint8_t v_isSharedCheck_2082_; 
lean_inc_ref(v_buckets_2046_);
lean_inc(v_size_2045_);
v_isSharedCheck_2082_ = !lean_is_exclusive(v_m_2042_);
if (v_isSharedCheck_2082_ == 0)
{
lean_object* v_unused_2083_; lean_object* v_unused_2084_; 
v_unused_2083_ = lean_ctor_get(v_m_2042_, 1);
lean_dec(v_unused_2083_);
v_unused_2084_ = lean_ctor_get(v_m_2042_, 0);
lean_dec(v_unused_2084_);
v___x_2063_ = v_m_2042_;
v_isShared_2064_ = v_isSharedCheck_2082_;
goto v_resetjp_2062_;
}
else
{
lean_dec(v_m_2042_);
v___x_2063_ = lean_box(0);
v_isShared_2064_ = v_isSharedCheck_2082_;
goto v_resetjp_2062_;
}
v_resetjp_2062_:
{
lean_object* v___x_2065_; lean_object* v_size_x27_2066_; lean_object* v___x_2067_; lean_object* v_buckets_x27_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; uint8_t v___x_2074_; 
v___x_2065_ = lean_unsigned_to_nat(1u);
v_size_x27_2066_ = lean_nat_add(v_size_2045_, v___x_2065_);
lean_dec(v_size_2045_);
lean_inc(v_bkt_2060_);
v___x_2067_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2067_, 0, v_a_2043_);
lean_ctor_set(v___x_2067_, 1, v_b_2044_);
lean_ctor_set(v___x_2067_, 2, v_bkt_2060_);
v_buckets_x27_2068_ = lean_array_uset(v_buckets_2046_, v___x_2059_, v___x_2067_);
v___x_2069_ = lean_unsigned_to_nat(4u);
v___x_2070_ = lean_nat_mul(v_size_x27_2066_, v___x_2069_);
v___x_2071_ = lean_unsigned_to_nat(3u);
v___x_2072_ = lean_nat_div(v___x_2070_, v___x_2071_);
lean_dec(v___x_2070_);
v___x_2073_ = lean_array_get_size(v_buckets_x27_2068_);
v___x_2074_ = lean_nat_dec_le(v___x_2072_, v___x_2073_);
lean_dec(v___x_2072_);
if (v___x_2074_ == 0)
{
lean_object* v_val_2075_; lean_object* v___x_2077_; 
v_val_2075_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4___redArg(v_buckets_x27_2068_);
if (v_isShared_2064_ == 0)
{
lean_ctor_set(v___x_2063_, 1, v_val_2075_);
lean_ctor_set(v___x_2063_, 0, v_size_x27_2066_);
v___x_2077_ = v___x_2063_;
goto v_reusejp_2076_;
}
else
{
lean_object* v_reuseFailAlloc_2078_; 
v_reuseFailAlloc_2078_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2078_, 0, v_size_x27_2066_);
lean_ctor_set(v_reuseFailAlloc_2078_, 1, v_val_2075_);
v___x_2077_ = v_reuseFailAlloc_2078_;
goto v_reusejp_2076_;
}
v_reusejp_2076_:
{
return v___x_2077_;
}
}
else
{
lean_object* v___x_2080_; 
if (v_isShared_2064_ == 0)
{
lean_ctor_set(v___x_2063_, 1, v_buckets_x27_2068_);
lean_ctor_set(v___x_2063_, 0, v_size_x27_2066_);
v___x_2080_ = v___x_2063_;
goto v_reusejp_2079_;
}
else
{
lean_object* v_reuseFailAlloc_2081_; 
v_reuseFailAlloc_2081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2081_, 0, v_size_x27_2066_);
lean_ctor_set(v_reuseFailAlloc_2081_, 1, v_buckets_x27_2068_);
v___x_2080_ = v_reuseFailAlloc_2081_;
goto v_reusejp_2079_;
}
v_reusejp_2079_:
{
return v___x_2080_;
}
}
}
}
else
{
lean_dec(v_b_2044_);
lean_dec_ref(v_a_2043_);
return v_m_2042_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg(lean_object* v_a_2085_, lean_object* v_fallback_2086_, lean_object* v_x_2087_){
_start:
{
if (lean_obj_tag(v_x_2087_) == 0)
{
lean_inc(v_fallback_2086_);
return v_fallback_2086_;
}
else
{
lean_object* v_key_2088_; lean_object* v_value_2089_; lean_object* v_tail_2090_; uint8_t v___x_2091_; 
v_key_2088_ = lean_ctor_get(v_x_2087_, 0);
v_value_2089_ = lean_ctor_get(v_x_2087_, 1);
v_tail_2090_ = lean_ctor_get(v_x_2087_, 2);
v___x_2091_ = l_Lean_Lsp_instBEqRefIdent_beq(v_key_2088_, v_a_2085_);
if (v___x_2091_ == 0)
{
v_x_2087_ = v_tail_2090_;
goto _start;
}
else
{
lean_inc(v_value_2089_);
return v_value_2089_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg___boxed(lean_object* v_a_2093_, lean_object* v_fallback_2094_, lean_object* v_x_2095_){
_start:
{
lean_object* v_res_2096_; 
v_res_2096_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg(v_a_2093_, v_fallback_2094_, v_x_2095_);
lean_dec(v_x_2095_);
lean_dec(v_fallback_2094_);
lean_dec_ref(v_a_2093_);
return v_res_2096_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg(lean_object* v_m_2097_, lean_object* v_a_2098_, lean_object* v_fallback_2099_){
_start:
{
lean_object* v_buckets_2100_; lean_object* v___x_2101_; uint64_t v___x_2102_; uint64_t v___x_2103_; uint64_t v___x_2104_; uint64_t v_fold_2105_; uint64_t v___x_2106_; uint64_t v___x_2107_; uint64_t v___x_2108_; size_t v___x_2109_; size_t v___x_2110_; size_t v___x_2111_; size_t v___x_2112_; size_t v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; 
v_buckets_2100_ = lean_ctor_get(v_m_2097_, 1);
v___x_2101_ = lean_array_get_size(v_buckets_2100_);
v___x_2102_ = l_Lean_Lsp_instHashableRefIdent_hash(v_a_2098_);
v___x_2103_ = 32ULL;
v___x_2104_ = lean_uint64_shift_right(v___x_2102_, v___x_2103_);
v_fold_2105_ = lean_uint64_xor(v___x_2102_, v___x_2104_);
v___x_2106_ = 16ULL;
v___x_2107_ = lean_uint64_shift_right(v_fold_2105_, v___x_2106_);
v___x_2108_ = lean_uint64_xor(v_fold_2105_, v___x_2107_);
v___x_2109_ = lean_uint64_to_usize(v___x_2108_);
v___x_2110_ = lean_usize_of_nat(v___x_2101_);
v___x_2111_ = ((size_t)1ULL);
v___x_2112_ = lean_usize_sub(v___x_2110_, v___x_2111_);
v___x_2113_ = lean_usize_land(v___x_2109_, v___x_2112_);
v___x_2114_ = lean_array_uget_borrowed(v_buckets_2100_, v___x_2113_);
v___x_2115_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg(v_a_2098_, v_fallback_2099_, v___x_2114_);
return v___x_2115_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg___boxed(lean_object* v_m_2116_, lean_object* v_a_2117_, lean_object* v_fallback_2118_){
_start:
{
lean_object* v_res_2119_; 
v_res_2119_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg(v_m_2116_, v_a_2117_, v_fallback_2118_);
lean_dec(v_fallback_2118_);
lean_dec_ref(v_a_2117_);
lean_dec_ref(v_m_2116_);
return v_res_2119_;
}
}
static lean_object* _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0(void){
_start:
{
lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; 
v___x_2120_ = lean_box(0);
v___x_2121_ = lean_unsigned_to_nat(16u);
v___x_2122_ = lean_mk_array(v___x_2121_, v___x_2120_);
return v___x_2122_;
}
}
static lean_object* _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; 
v___x_2123_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__0);
v___x_2124_ = lean_unsigned_to_nat(0u);
v___x_2125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2125_, 0, v___x_2124_);
lean_ctor_set(v___x_2125_, 1, v___x_2123_);
return v___x_2125_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0(lean_object* v_idMap_2126_, lean_object* v_classesById_2127_, lean_object* v_id_2128_){
_start:
{
lean_object* v_representative_2129_; lean_object* v___x_2130_; lean_object* v_class_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v_class_2134_; lean_object* v___x_2135_; 
lean_inc_ref(v_id_2128_);
v_representative_2129_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_idMap_2126_, v_id_2128_);
v___x_2130_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1);
v_class_2131_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg(v_classesById_2127_, v_representative_2129_, v___x_2130_);
v___x_2132_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg(v_classesById_2127_, v_representative_2129_);
v___x_2133_ = lean_box(0);
v_class_2134_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2___redArg(v_class_2131_, v_id_2128_, v___x_2133_);
v___x_2135_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(v___x_2132_, v_representative_2129_, v_class_2134_);
return v___x_2135_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___boxed(lean_object* v_idMap_2136_, lean_object* v_classesById_2137_, lean_object* v_id_2138_){
_start:
{
lean_object* v_res_2139_; 
v_res_2139_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0(v_idMap_2136_, v_classesById_2137_, v_id_2138_);
lean_dec_ref(v_idMap_2136_);
return v_res_2139_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9(lean_object* v_idMap_2140_, lean_object* v_a_2141_, lean_object* v_a_2142_){
_start:
{
if (lean_obj_tag(v_a_2141_) == 0)
{
lean_object* v___x_2143_; 
v___x_2143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2143_, 0, v_a_2142_);
return v___x_2143_;
}
else
{
lean_object* v_key_2144_; lean_object* v_value_2145_; lean_object* v_tail_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; 
v_key_2144_ = lean_ctor_get(v_a_2141_, 0);
lean_inc(v_key_2144_);
v_value_2145_ = lean_ctor_get(v_a_2141_, 1);
lean_inc(v_value_2145_);
v_tail_2146_ = lean_ctor_get(v_a_2141_, 2);
lean_inc(v_tail_2146_);
lean_dec_ref_known(v_a_2141_, 3);
v___x_2147_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0(v_idMap_2140_, v_a_2142_, v_key_2144_);
v___x_2148_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0(v_idMap_2140_, v___x_2147_, v_value_2145_);
v_a_2141_ = v_tail_2146_;
v_a_2142_ = v___x_2148_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___boxed(lean_object* v_idMap_2150_, lean_object* v_a_2151_, lean_object* v_a_2152_){
_start:
{
lean_object* v_res_2153_; 
v_res_2153_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9(v_idMap_2150_, v_a_2151_, v_a_2152_);
lean_dec_ref(v_idMap_2150_);
return v_res_2153_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10(lean_object* v_idMap_2154_, lean_object* v_as_2155_, size_t v_sz_2156_, size_t v_i_2157_, lean_object* v_b_2158_){
_start:
{
uint8_t v___x_2159_; 
v___x_2159_ = lean_usize_dec_lt(v_i_2157_, v_sz_2156_);
if (v___x_2159_ == 0)
{
return v_b_2158_;
}
else
{
lean_object* v_a_2160_; lean_object* v___x_2161_; 
v_a_2160_ = lean_array_uget_borrowed(v_as_2155_, v_i_2157_);
lean_inc(v_a_2160_);
v___x_2161_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9(v_idMap_2154_, v_a_2160_, v_b_2158_);
if (lean_obj_tag(v___x_2161_) == 0)
{
lean_object* v_a_2162_; 
v_a_2162_ = lean_ctor_get(v___x_2161_, 0);
lean_inc(v_a_2162_);
lean_dec_ref_known(v___x_2161_, 1);
return v_a_2162_;
}
else
{
lean_object* v_a_2163_; size_t v___x_2164_; size_t v___x_2165_; 
v_a_2163_ = lean_ctor_get(v___x_2161_, 0);
lean_inc(v_a_2163_);
lean_dec_ref_known(v___x_2161_, 1);
v___x_2164_ = ((size_t)1ULL);
v___x_2165_ = lean_usize_add(v_i_2157_, v___x_2164_);
v_i_2157_ = v___x_2165_;
v_b_2158_ = v_a_2163_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10___boxed(lean_object* v_idMap_2167_, lean_object* v_as_2168_, lean_object* v_sz_2169_, lean_object* v_i_2170_, lean_object* v_b_2171_){
_start:
{
size_t v_sz_boxed_2172_; size_t v_i_boxed_2173_; lean_object* v_res_2174_; 
v_sz_boxed_2172_ = lean_unbox_usize(v_sz_2169_);
lean_dec(v_sz_2169_);
v_i_boxed_2173_ = lean_unbox_usize(v_i_2170_);
lean_dec(v_i_2170_);
v_res_2174_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10(v_idMap_2167_, v_as_2168_, v_sz_boxed_2172_, v_i_boxed_2173_, v_b_2171_);
lean_dec_ref(v_as_2168_);
lean_dec_ref(v_idMap_2167_);
return v_res_2174_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives(lean_object* v_idMap_2175_){
_start:
{
lean_object* v_buckets_2176_; lean_object* v_classesById_2177_; size_t v_sz_2178_; size_t v___x_2179_; lean_object* v___x_2180_; lean_object* v_buckets_2181_; size_t v_sz_2182_; lean_object* v___x_2183_; 
v_buckets_2176_ = lean_ctor_get(v_idMap_2175_, 1);
v_classesById_2177_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1);
v_sz_2178_ = lean_array_size(v_buckets_2176_);
v___x_2179_ = ((size_t)0ULL);
v___x_2180_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__10(v_idMap_2175_, v_buckets_2176_, v_sz_2178_, v___x_2179_, v_classesById_2177_);
v_buckets_2181_ = lean_ctor_get(v___x_2180_, 1);
lean_inc_ref(v_buckets_2181_);
lean_dec_ref(v___x_2180_);
v_sz_2182_ = lean_array_size(v_buckets_2181_);
v___x_2183_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__11(v_buckets_2181_, v_sz_2182_, v___x_2179_, v_classesById_2177_);
lean_dec_ref(v_buckets_2181_);
return v___x_2183_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives___boxed(lean_object* v_idMap_2184_){
_start:
{
lean_object* v_res_2185_; 
v_res_2185_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives(v_idMap_2184_);
lean_dec_ref(v_idMap_2184_);
return v_res_2185_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0(lean_object* v_00_u03b2_2186_, lean_object* v_m_2187_, lean_object* v_a_2188_, lean_object* v_fallback_2189_){
_start:
{
lean_object* v___x_2190_; 
v___x_2190_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___redArg(v_m_2187_, v_a_2188_, v_fallback_2189_);
return v___x_2190_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0___boxed(lean_object* v_00_u03b2_2191_, lean_object* v_m_2192_, lean_object* v_a_2193_, lean_object* v_fallback_2194_){
_start:
{
lean_object* v_res_2195_; 
v_res_2195_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0(v_00_u03b2_2191_, v_m_2192_, v_a_2193_, v_fallback_2194_);
lean_dec(v_fallback_2194_);
lean_dec_ref(v_a_2193_);
lean_dec_ref(v_m_2192_);
return v_res_2195_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1(lean_object* v_00_u03b2_2196_, lean_object* v_m_2197_, lean_object* v_a_2198_){
_start:
{
lean_object* v___x_2199_; 
v___x_2199_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___redArg(v_m_2197_, v_a_2198_);
return v___x_2199_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1___boxed(lean_object* v_00_u03b2_2200_, lean_object* v_m_2201_, lean_object* v_a_2202_){
_start:
{
lean_object* v_res_2203_; 
v_res_2203_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1(v_00_u03b2_2200_, v_m_2201_, v_a_2202_);
lean_dec_ref(v_a_2202_);
return v_res_2203_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2(lean_object* v_00_u03b2_2204_, lean_object* v_m_2205_, lean_object* v_a_2206_, lean_object* v_b_2207_){
_start:
{
lean_object* v___x_2208_; 
v___x_2208_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2___redArg(v_m_2205_, v_a_2206_, v_b_2207_);
return v___x_2208_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3(lean_object* v_00_u03b2_2209_, lean_object* v_m_2210_, lean_object* v_a_2211_, lean_object* v_b_2212_){
_start:
{
lean_object* v___x_2213_; 
v___x_2213_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(v_m_2210_, v_a_2211_, v_b_2212_);
return v___x_2213_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0(lean_object* v_00_u03b2_2214_, lean_object* v_a_2215_, lean_object* v_fallback_2216_, lean_object* v_x_2217_){
_start:
{
lean_object* v___x_2218_; 
v___x_2218_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___redArg(v_a_2215_, v_fallback_2216_, v_x_2217_);
return v___x_2218_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2219_, lean_object* v_a_2220_, lean_object* v_fallback_2221_, lean_object* v_x_2222_){
_start:
{
lean_object* v_res_2223_; 
v_res_2223_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__0_spec__0(v_00_u03b2_2219_, v_a_2220_, v_fallback_2221_, v_x_2222_);
lean_dec(v_x_2222_);
lean_dec(v_fallback_2221_);
lean_dec_ref(v_a_2220_);
return v_res_2223_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2(lean_object* v_00_u03b2_2224_, lean_object* v_a_2225_, lean_object* v_x_2226_){
_start:
{
lean_object* v___x_2227_; 
v___x_2227_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___redArg(v_a_2225_, v_x_2226_);
return v___x_2227_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2228_, lean_object* v_a_2229_, lean_object* v_x_2230_){
_start:
{
lean_object* v_res_2231_; 
v_res_2231_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__1_spec__2(v_00_u03b2_2228_, v_a_2229_, v_x_2230_);
lean_dec_ref(v_a_2229_);
return v_res_2231_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4(lean_object* v_00_u03b2_2232_, lean_object* v_data_2233_){
_start:
{
lean_object* v___x_2234_; 
v___x_2234_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4___redArg(v_data_2233_);
return v___x_2234_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6(lean_object* v_00_u03b2_2235_, lean_object* v_a_2236_, lean_object* v_b_2237_, lean_object* v_x_2238_){
_start:
{
lean_object* v___x_2239_; 
v___x_2239_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3_spec__6___redArg(v_a_2236_, v_b_2237_, v_x_2238_);
return v___x_2239_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_2240_, lean_object* v_i_2241_, lean_object* v_source_2242_, lean_object* v_target_2243_){
_start:
{
lean_object* v___x_2244_; 
v___x_2244_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5___redArg(v_i_2241_, v_source_2242_, v_target_2243_);
return v___x_2244_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15(lean_object* v_00_u03b2_2245_, lean_object* v_x_2246_, lean_object* v_x_2247_){
_start:
{
lean_object* v___x_2248_; 
v___x_2248_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__2_spec__4_spec__5_spec__15___redArg(v_x_2246_, v_x_2247_);
return v___x_2248_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_insertIdMap(lean_object* v_id_2249_, lean_object* v_baseId_2250_, lean_object* v_a_2251_){
_start:
{
lean_object* v___x_2252_; lean_object* v___x_2253_; uint8_t v___x_2254_; 
v___x_2252_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_a_2251_, v_id_2249_);
v___x_2253_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v_a_2251_, v_baseId_2250_);
v___x_2254_ = l_Lean_Lsp_instBEqRefIdent_beq(v___x_2253_, v___x_2252_);
if (v___x_2254_ == 0)
{
lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; 
v___x_2255_ = lean_box(0);
v___x_2256_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__3___redArg(v_a_2251_, v___x_2252_, v___x_2253_);
v___x_2257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2257_, 0, v___x_2255_);
lean_ctor_set(v___x_2257_, 1, v___x_2256_);
return v___x_2257_;
}
else
{
lean_object* v___x_2258_; lean_object* v___x_2259_; 
lean_dec_ref(v___x_2253_);
lean_dec_ref(v___x_2252_);
v___x_2258_ = lean_box(0);
v___x_2259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2259_, 0, v___x_2258_);
lean_ctor_set(v___x_2259_, 1, v_a_2251_);
return v___x_2259_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__1(lean_object* v_ci_2260_, lean_object* v_info_2261_, lean_object* v_x_2262_, lean_object* v___y_2263_){
_start:
{
if (lean_obj_tag(v_info_2261_) == 11)
{
lean_object* v_toCommandContextInfo_2264_; lean_object* v_i_2265_; lean_object* v_env_2266_; lean_object* v___x_2267_; lean_object* v_mainModule_2268_; lean_object* v_id_2269_; lean_object* v_baseId_2270_; uint8_t v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; 
v_toCommandContextInfo_2264_ = lean_ctor_get(v_ci_2260_, 0);
v_i_2265_ = lean_ctor_get(v_info_2261_, 0);
lean_inc_ref(v_i_2265_);
lean_dec_ref_known(v_info_2261_, 1);
v_env_2266_ = lean_ctor_get(v_toCommandContextInfo_2264_, 0);
v___x_2267_ = l_Lean_Environment_header(v_env_2266_);
v_mainModule_2268_ = lean_ctor_get(v___x_2267_, 0);
lean_inc(v_mainModule_2268_);
lean_dec_ref(v___x_2267_);
v_id_2269_ = lean_ctor_get(v_i_2265_, 1);
lean_inc(v_id_2269_);
v_baseId_2270_ = lean_ctor_get(v_i_2265_, 2);
lean_inc(v_baseId_2270_);
lean_dec_ref(v_i_2265_);
v___x_2271_ = 1;
v___x_2272_ = l_Lean_Name_toString(v_mainModule_2268_, v___x_2271_);
v___x_2273_ = l_Lean_Name_toString(v_id_2269_, v___x_2271_);
lean_inc_ref(v___x_2272_);
v___x_2274_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2274_, 0, v___x_2272_);
lean_ctor_set(v___x_2274_, 1, v___x_2273_);
v___x_2275_ = l_Lean_Name_toString(v_baseId_2270_, v___x_2271_);
v___x_2276_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2276_, 0, v___x_2272_);
lean_ctor_set(v___x_2276_, 1, v___x_2275_);
v___x_2277_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_insertIdMap(v___x_2274_, v___x_2276_, v___y_2263_);
return v___x_2277_;
}
else
{
lean_object* v___x_2278_; lean_object* v___x_2279_; 
lean_dec_ref(v_info_2261_);
v___x_2278_ = lean_box(0);
v___x_2279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2279_, 0, v___x_2278_);
lean_ctor_set(v___x_2279_, 1, v___y_2263_);
return v___x_2279_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__1___boxed(lean_object* v_ci_2280_, lean_object* v_info_2281_, lean_object* v_x_2282_, lean_object* v___y_2283_){
_start:
{
lean_object* v_res_2284_; 
v_res_2284_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__1(v_ci_2280_, v_info_2281_, v_x_2282_, v___y_2283_);
lean_dec_ref(v_x_2282_);
lean_dec_ref(v_ci_2280_);
return v_res_2284_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__0(lean_object* v_x_2285_, lean_object* v_x_2286_, lean_object* v_x_2287_, lean_object* v___y_2288_){
_start:
{
uint8_t v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; 
v___x_2289_ = 1;
v___x_2290_ = lean_box(v___x_2289_);
v___x_2291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2291_, 0, v___x_2290_);
lean_ctor_set(v___x_2291_, 1, v___y_2288_);
return v___x_2291_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__0___boxed(lean_object* v_x_2292_, lean_object* v_x_2293_, lean_object* v_x_2294_, lean_object* v___y_2295_){
_start:
{
lean_object* v_res_2296_; 
v_res_2296_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___lam__0(v_x_2292_, v_x_2293_, v_x_2294_, v___y_2295_);
lean_dec_ref(v_x_2294_);
lean_dec_ref(v_x_2293_);
lean_dec_ref(v_x_2292_);
return v_res_2296_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__1___redArg(lean_object* v_msg_2297_, lean_object* v___y_2298_){
_start:
{
lean_object* v___f_2299_; lean_object* v___f_2300_; lean_object* v___f_2301_; lean_object* v___f_2302_; lean_object* v___f_2303_; lean_object* v___f_2304_; lean_object* v___f_2305_; lean_object* v___x_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v___f_2309_; lean_object* v___f_2310_; lean_object* v___f_2311_; lean_object* v___f_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_3750__overap_2321_; lean_object* v___x_2322_; 
v___f_2299_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__0));
v___f_2300_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__1));
v___f_2301_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__2));
v___f_2302_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__3));
v___f_2303_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__4));
v___f_2304_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__5));
v___f_2305_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0_spec__1___redArg___closed__6));
v___x_2306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2306_, 0, v___f_2299_);
lean_ctor_set(v___x_2306_, 1, v___f_2300_);
v___x_2307_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2307_, 0, v___x_2306_);
lean_ctor_set(v___x_2307_, 1, v___f_2301_);
lean_ctor_set(v___x_2307_, 2, v___f_2302_);
lean_ctor_set(v___x_2307_, 3, v___f_2303_);
lean_ctor_set(v___x_2307_, 4, v___f_2304_);
v___x_2308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2308_, 0, v___x_2307_);
lean_ctor_set(v___x_2308_, 1, v___f_2305_);
lean_inc_ref_n(v___x_2308_, 6);
v___f_2309_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2309_, 0, v___x_2308_);
v___f_2310_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2310_, 0, v___x_2308_);
v___f_2311_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2311_, 0, v___x_2308_);
v___f_2312_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2312_, 0, v___x_2308_);
v___x_2313_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2313_, 0, lean_box(0));
lean_closure_set(v___x_2313_, 1, lean_box(0));
lean_closure_set(v___x_2313_, 2, v___x_2308_);
v___x_2314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2314_, 0, v___x_2313_);
lean_ctor_set(v___x_2314_, 1, v___f_2309_);
v___x_2315_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2315_, 0, lean_box(0));
lean_closure_set(v___x_2315_, 1, lean_box(0));
lean_closure_set(v___x_2315_, 2, v___x_2308_);
v___x_2316_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2316_, 0, v___x_2314_);
lean_ctor_set(v___x_2316_, 1, v___x_2315_);
lean_ctor_set(v___x_2316_, 2, v___f_2310_);
lean_ctor_set(v___x_2316_, 3, v___f_2311_);
lean_ctor_set(v___x_2316_, 4, v___f_2312_);
v___x_2317_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2317_, 0, lean_box(0));
lean_closure_set(v___x_2317_, 1, lean_box(0));
lean_closure_set(v___x_2317_, 2, v___x_2308_);
v___x_2318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2318_, 0, v___x_2316_);
lean_ctor_set(v___x_2318_, 1, v___x_2317_);
v___x_2319_ = lean_box(0);
v___x_2320_ = l_instInhabitedOfMonad___redArg(v___x_2318_, v___x_2319_);
v___x_3750__overap_2321_ = lean_panic_fn_borrowed(v___x_2320_, v_msg_2297_);
lean_dec(v___x_2320_);
v___x_2322_ = lean_apply_1(v___x_3750__overap_2321_, v___y_2298_);
return v___x_2322_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0___redArg(lean_object* v_preNode_2323_, lean_object* v_postNode_2324_, lean_object* v_x_2325_, lean_object* v_x_2326_, lean_object* v___y_2327_){
_start:
{
switch(lean_obj_tag(v_x_2326_))
{
case 0:
{
lean_object* v_i_2328_; lean_object* v_t_2329_; lean_object* v___x_2330_; 
v_i_2328_ = lean_ctor_get(v_x_2326_, 0);
lean_inc_ref(v_i_2328_);
v_t_2329_ = lean_ctor_get(v_x_2326_, 1);
lean_inc_ref(v_t_2329_);
lean_dec_ref_known(v_x_2326_, 2);
v___x_2330_ = l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(v_i_2328_, v_x_2325_);
v_x_2325_ = v___x_2330_;
v_x_2326_ = v_t_2329_;
goto _start;
}
case 1:
{
if (lean_obj_tag(v_x_2325_) == 0)
{
lean_object* v___x_2332_; lean_object* v___x_2333_; 
lean_dec_ref_known(v_x_2326_, 2);
lean_dec_ref(v_postNode_2324_);
lean_dec_ref(v_preNode_2323_);
v___x_2332_ = lean_obj_once(&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3, &l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3_once, _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00Lean_Server_findReferences_spec__0_spec__0___redArg___closed__3);
v___x_2333_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__1___redArg(v___x_2332_, v___y_2327_);
return v___x_2333_;
}
else
{
lean_object* v_i_2334_; lean_object* v_children_2335_; lean_object* v_val_2336_; lean_object* v___x_2337_; lean_object* v_fst_2338_; uint8_t v___x_2339_; 
v_i_2334_ = lean_ctor_get(v_x_2326_, 0);
lean_inc_ref_n(v_i_2334_, 2);
v_children_2335_ = lean_ctor_get(v_x_2326_, 1);
lean_inc_ref_n(v_children_2335_, 2);
lean_dec_ref_known(v_x_2326_, 2);
v_val_2336_ = lean_ctor_get(v_x_2325_, 0);
lean_inc_n(v_val_2336_, 2);
lean_inc_ref(v_preNode_2323_);
v___x_2337_ = lean_apply_4(v_preNode_2323_, v_val_2336_, v_i_2334_, v_children_2335_, v___y_2327_);
v_fst_2338_ = lean_ctor_get(v___x_2337_, 0);
lean_inc(v_fst_2338_);
v___x_2339_ = lean_unbox(v_fst_2338_);
lean_dec(v_fst_2338_);
if (v___x_2339_ == 0)
{
lean_object* v___x_2341_; uint8_t v_isShared_2342_; uint8_t v_isSharedCheck_2358_; 
lean_dec_ref(v_preNode_2323_);
v_isSharedCheck_2358_ = !lean_is_exclusive(v_x_2325_);
if (v_isSharedCheck_2358_ == 0)
{
lean_object* v_unused_2359_; 
v_unused_2359_ = lean_ctor_get(v_x_2325_, 0);
lean_dec(v_unused_2359_);
v___x_2341_ = v_x_2325_;
v_isShared_2342_ = v_isSharedCheck_2358_;
goto v_resetjp_2340_;
}
else
{
lean_dec(v_x_2325_);
v___x_2341_ = lean_box(0);
v_isShared_2342_ = v_isSharedCheck_2358_;
goto v_resetjp_2340_;
}
v_resetjp_2340_:
{
lean_object* v_snd_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v_fst_2346_; lean_object* v_snd_2347_; lean_object* v___x_2349_; uint8_t v_isShared_2350_; uint8_t v_isSharedCheck_2357_; 
v_snd_2343_ = lean_ctor_get(v___x_2337_, 1);
lean_inc(v_snd_2343_);
lean_dec_ref(v___x_2337_);
v___x_2344_ = lean_box(0);
v___x_2345_ = lean_apply_5(v_postNode_2324_, v_val_2336_, v_i_2334_, v_children_2335_, v___x_2344_, v_snd_2343_);
v_fst_2346_ = lean_ctor_get(v___x_2345_, 0);
v_snd_2347_ = lean_ctor_get(v___x_2345_, 1);
v_isSharedCheck_2357_ = !lean_is_exclusive(v___x_2345_);
if (v_isSharedCheck_2357_ == 0)
{
v___x_2349_ = v___x_2345_;
v_isShared_2350_ = v_isSharedCheck_2357_;
goto v_resetjp_2348_;
}
else
{
lean_inc(v_snd_2347_);
lean_inc(v_fst_2346_);
lean_dec(v___x_2345_);
v___x_2349_ = lean_box(0);
v_isShared_2350_ = v_isSharedCheck_2357_;
goto v_resetjp_2348_;
}
v_resetjp_2348_:
{
lean_object* v___x_2352_; 
if (v_isShared_2342_ == 0)
{
lean_ctor_set(v___x_2341_, 0, v_fst_2346_);
v___x_2352_ = v___x_2341_;
goto v_reusejp_2351_;
}
else
{
lean_object* v_reuseFailAlloc_2356_; 
v_reuseFailAlloc_2356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2356_, 0, v_fst_2346_);
v___x_2352_ = v_reuseFailAlloc_2356_;
goto v_reusejp_2351_;
}
v_reusejp_2351_:
{
lean_object* v___x_2354_; 
if (v_isShared_2350_ == 0)
{
lean_ctor_set(v___x_2349_, 0, v___x_2352_);
v___x_2354_ = v___x_2349_;
goto v_reusejp_2353_;
}
else
{
lean_object* v_reuseFailAlloc_2355_; 
v_reuseFailAlloc_2355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2355_, 0, v___x_2352_);
lean_ctor_set(v_reuseFailAlloc_2355_, 1, v_snd_2347_);
v___x_2354_ = v_reuseFailAlloc_2355_;
goto v_reusejp_2353_;
}
v_reusejp_2353_:
{
return v___x_2354_;
}
}
}
}
}
else
{
lean_object* v_snd_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v_fst_2365_; lean_object* v_snd_2366_; lean_object* v___x_2367_; lean_object* v_fst_2368_; lean_object* v_snd_2369_; lean_object* v___x_2371_; uint8_t v_isShared_2372_; uint8_t v_isSharedCheck_2377_; 
v_snd_2360_ = lean_ctor_get(v___x_2337_, 1);
lean_inc(v_snd_2360_);
lean_dec_ref(v___x_2337_);
v___x_2361_ = l_Lean_Elab_Info_updateContext_x3f(v_x_2325_, v_i_2334_);
v___x_2362_ = l_Lean_PersistentArray_toList___redArg(v_children_2335_);
v___x_2363_ = lean_box(0);
lean_inc_ref(v_postNode_2324_);
v___x_2364_ = l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__2___redArg(v_preNode_2323_, v_postNode_2324_, v___x_2361_, v___x_2362_, v___x_2363_, v_snd_2360_);
v_fst_2365_ = lean_ctor_get(v___x_2364_, 0);
lean_inc(v_fst_2365_);
v_snd_2366_ = lean_ctor_get(v___x_2364_, 1);
lean_inc(v_snd_2366_);
lean_dec_ref(v___x_2364_);
v___x_2367_ = lean_apply_5(v_postNode_2324_, v_val_2336_, v_i_2334_, v_children_2335_, v_fst_2365_, v_snd_2366_);
v_fst_2368_ = lean_ctor_get(v___x_2367_, 0);
v_snd_2369_ = lean_ctor_get(v___x_2367_, 1);
v_isSharedCheck_2377_ = !lean_is_exclusive(v___x_2367_);
if (v_isSharedCheck_2377_ == 0)
{
v___x_2371_ = v___x_2367_;
v_isShared_2372_ = v_isSharedCheck_2377_;
goto v_resetjp_2370_;
}
else
{
lean_inc(v_snd_2369_);
lean_inc(v_fst_2368_);
lean_dec(v___x_2367_);
v___x_2371_ = lean_box(0);
v_isShared_2372_ = v_isSharedCheck_2377_;
goto v_resetjp_2370_;
}
v_resetjp_2370_:
{
lean_object* v___x_2373_; lean_object* v___x_2375_; 
v___x_2373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2373_, 0, v_fst_2368_);
if (v_isShared_2372_ == 0)
{
lean_ctor_set(v___x_2371_, 0, v___x_2373_);
v___x_2375_ = v___x_2371_;
goto v_reusejp_2374_;
}
else
{
lean_object* v_reuseFailAlloc_2376_; 
v_reuseFailAlloc_2376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2376_, 0, v___x_2373_);
lean_ctor_set(v_reuseFailAlloc_2376_, 1, v_snd_2369_);
v___x_2375_ = v_reuseFailAlloc_2376_;
goto v_reusejp_2374_;
}
v_reusejp_2374_:
{
return v___x_2375_;
}
}
}
}
}
default: 
{
lean_object* v___x_2378_; lean_object* v___x_2379_; 
lean_dec_ref_known(v_x_2326_, 1);
lean_dec(v_x_2325_);
lean_dec_ref(v_postNode_2324_);
lean_dec_ref(v_preNode_2323_);
v___x_2378_ = lean_box(0);
v___x_2379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2379_, 0, v___x_2378_);
lean_ctor_set(v___x_2379_, 1, v___y_2327_);
return v___x_2379_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__2___redArg(lean_object* v_preNode_2380_, lean_object* v_postNode_2381_, lean_object* v___x_2382_, lean_object* v_x_2383_, lean_object* v_x_2384_, lean_object* v___y_2385_){
_start:
{
if (lean_obj_tag(v_x_2383_) == 0)
{
lean_object* v___x_2386_; lean_object* v___x_2387_; 
lean_dec(v___x_2382_);
lean_dec_ref(v_postNode_2381_);
lean_dec_ref(v_preNode_2380_);
v___x_2386_ = l_List_reverse___redArg(v_x_2384_);
v___x_2387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2387_, 0, v___x_2386_);
lean_ctor_set(v___x_2387_, 1, v___y_2385_);
return v___x_2387_;
}
else
{
lean_object* v_head_2388_; lean_object* v_tail_2389_; lean_object* v___x_2391_; uint8_t v_isShared_2392_; uint8_t v_isSharedCheck_2400_; 
v_head_2388_ = lean_ctor_get(v_x_2383_, 0);
v_tail_2389_ = lean_ctor_get(v_x_2383_, 1);
v_isSharedCheck_2400_ = !lean_is_exclusive(v_x_2383_);
if (v_isSharedCheck_2400_ == 0)
{
v___x_2391_ = v_x_2383_;
v_isShared_2392_ = v_isSharedCheck_2400_;
goto v_resetjp_2390_;
}
else
{
lean_inc(v_tail_2389_);
lean_inc(v_head_2388_);
lean_dec(v_x_2383_);
v___x_2391_ = lean_box(0);
v_isShared_2392_ = v_isSharedCheck_2400_;
goto v_resetjp_2390_;
}
v_resetjp_2390_:
{
lean_object* v___x_2393_; lean_object* v_fst_2394_; lean_object* v_snd_2395_; lean_object* v___x_2397_; 
lean_inc(v___x_2382_);
lean_inc_ref(v_postNode_2381_);
lean_inc_ref(v_preNode_2380_);
v___x_2393_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0___redArg(v_preNode_2380_, v_postNode_2381_, v___x_2382_, v_head_2388_, v___y_2385_);
v_fst_2394_ = lean_ctor_get(v___x_2393_, 0);
lean_inc(v_fst_2394_);
v_snd_2395_ = lean_ctor_get(v___x_2393_, 1);
lean_inc(v_snd_2395_);
lean_dec_ref(v___x_2393_);
if (v_isShared_2392_ == 0)
{
lean_ctor_set(v___x_2391_, 1, v_x_2384_);
lean_ctor_set(v___x_2391_, 0, v_fst_2394_);
v___x_2397_ = v___x_2391_;
goto v_reusejp_2396_;
}
else
{
lean_object* v_reuseFailAlloc_2399_; 
v_reuseFailAlloc_2399_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2399_, 0, v_fst_2394_);
lean_ctor_set(v_reuseFailAlloc_2399_, 1, v_x_2384_);
v___x_2397_ = v_reuseFailAlloc_2399_;
goto v_reusejp_2396_;
}
v_reusejp_2396_:
{
v_x_2383_ = v_tail_2389_;
v_x_2384_ = v___x_2397_;
v___y_2385_ = v_snd_2395_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0___lam__0(lean_object* v_postNode_2401_, lean_object* v_ci_2402_, lean_object* v_i_2403_, lean_object* v_cs_2404_, lean_object* v_x_2405_, lean_object* v___y_2406_){
_start:
{
lean_object* v___x_2407_; 
v___x_2407_ = lean_apply_4(v_postNode_2401_, v_ci_2402_, v_i_2403_, v_cs_2404_, v___y_2406_);
return v___x_2407_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0___lam__0___boxed(lean_object* v_postNode_2408_, lean_object* v_ci_2409_, lean_object* v_i_2410_, lean_object* v_cs_2411_, lean_object* v_x_2412_, lean_object* v___y_2413_){
_start:
{
lean_object* v_res_2414_; 
v_res_2414_ = l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0___lam__0(v_postNode_2408_, v_ci_2409_, v_i_2410_, v_cs_2411_, v_x_2412_, v___y_2413_);
lean_dec(v_x_2412_);
return v_res_2414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0(lean_object* v_preNode_2415_, lean_object* v_postNode_2416_, lean_object* v_ctx_x3f_2417_, lean_object* v_t_2418_, lean_object* v___y_2419_){
_start:
{
lean_object* v___f_2420_; lean_object* v___x_2421_; lean_object* v_snd_2422_; lean_object* v___x_2424_; uint8_t v_isShared_2425_; uint8_t v_isSharedCheck_2430_; 
v___f_2420_ = lean_alloc_closure((void*)(l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0___lam__0___boxed), 6, 1);
lean_closure_set(v___f_2420_, 0, v_postNode_2416_);
v___x_2421_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0___redArg(v_preNode_2415_, v___f_2420_, v_ctx_x3f_2417_, v_t_2418_, v___y_2419_);
v_snd_2422_ = lean_ctor_get(v___x_2421_, 1);
v_isSharedCheck_2430_ = !lean_is_exclusive(v___x_2421_);
if (v_isSharedCheck_2430_ == 0)
{
lean_object* v_unused_2431_; 
v_unused_2431_ = lean_ctor_get(v___x_2421_, 0);
lean_dec(v_unused_2431_);
v___x_2424_ = v___x_2421_;
v_isShared_2425_ = v_isSharedCheck_2430_;
goto v_resetjp_2423_;
}
else
{
lean_inc(v_snd_2422_);
lean_dec(v___x_2421_);
v___x_2424_ = lean_box(0);
v_isShared_2425_ = v_isSharedCheck_2430_;
goto v_resetjp_2423_;
}
v_resetjp_2423_:
{
lean_object* v___x_2426_; lean_object* v___x_2428_; 
v___x_2426_ = lean_box(0);
if (v_isShared_2425_ == 0)
{
lean_ctor_set(v___x_2424_, 0, v___x_2426_);
v___x_2428_ = v___x_2424_;
goto v_reusejp_2427_;
}
else
{
lean_object* v_reuseFailAlloc_2429_; 
v_reuseFailAlloc_2429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2429_, 0, v___x_2426_);
lean_ctor_set(v_reuseFailAlloc_2429_, 1, v_snd_2422_);
v___x_2428_ = v_reuseFailAlloc_2429_;
goto v_reusejp_2427_;
}
v_reusejp_2427_:
{
return v___x_2428_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3(lean_object* v_as_2434_, size_t v_i_2435_, size_t v_stop_2436_, lean_object* v_b_2437_, lean_object* v___y_2438_){
_start:
{
uint8_t v___x_2439_; 
v___x_2439_ = lean_usize_dec_eq(v_i_2435_, v_stop_2436_);
if (v___x_2439_ == 0)
{
lean_object* v___f_2440_; lean_object* v___f_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v_fst_2445_; lean_object* v_snd_2446_; size_t v___x_2447_; size_t v___x_2448_; 
v___f_2440_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__0));
v___f_2441_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___closed__1));
v___x_2442_ = lean_array_uget_borrowed(v_as_2434_, v_i_2435_);
v___x_2443_ = lean_box(0);
lean_inc(v___x_2442_);
v___x_2444_ = l_Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0(v___f_2440_, v___f_2441_, v___x_2443_, v___x_2442_, v___y_2438_);
v_fst_2445_ = lean_ctor_get(v___x_2444_, 0);
lean_inc(v_fst_2445_);
v_snd_2446_ = lean_ctor_get(v___x_2444_, 1);
lean_inc(v_snd_2446_);
lean_dec_ref(v___x_2444_);
v___x_2447_ = ((size_t)1ULL);
v___x_2448_ = lean_usize_add(v_i_2435_, v___x_2447_);
v_i_2435_ = v___x_2448_;
v_b_2437_ = v_fst_2445_;
v___y_2438_ = v_snd_2446_;
goto _start;
}
else
{
lean_object* v___x_2450_; 
v___x_2450_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2450_, 0, v_b_2437_);
lean_ctor_set(v___x_2450_, 1, v___y_2438_);
return v___x_2450_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3___boxed(lean_object* v_as_2451_, lean_object* v_i_2452_, lean_object* v_stop_2453_, lean_object* v_b_2454_, lean_object* v___y_2455_){
_start:
{
size_t v_i_boxed_2456_; size_t v_stop_boxed_2457_; lean_object* v_res_2458_; 
v_i_boxed_2456_ = lean_unbox_usize(v_i_2452_);
lean_dec(v_i_2452_);
v_stop_boxed_2457_ = lean_unbox_usize(v_stop_2453_);
lean_dec(v_stop_2453_);
v_res_2458_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3(v_as_2451_, v_i_boxed_2456_, v_stop_boxed_2457_, v_b_2454_, v___y_2455_);
lean_dec_ref(v_as_2451_);
return v_res_2458_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg(lean_object* v_a_2459_, lean_object* v_x_2460_){
_start:
{
if (lean_obj_tag(v_x_2460_) == 0)
{
lean_object* v___x_2461_; 
v___x_2461_ = lean_box(0);
return v___x_2461_;
}
else
{
lean_object* v_key_2462_; lean_object* v_value_2463_; lean_object* v_tail_2464_; uint8_t v___x_2465_; 
v_key_2462_ = lean_ctor_get(v_x_2460_, 0);
v_value_2463_ = lean_ctor_get(v_x_2460_, 1);
v_tail_2464_ = lean_ctor_get(v_x_2460_, 2);
v___x_2465_ = l_Lean_Lsp_instBEqRange_beq(v_key_2462_, v_a_2459_);
if (v___x_2465_ == 0)
{
v_x_2460_ = v_tail_2464_;
goto _start;
}
else
{
lean_object* v___x_2467_; 
lean_inc(v_value_2463_);
v___x_2467_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2467_, 0, v_value_2463_);
return v___x_2467_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg___boxed(lean_object* v_a_2468_, lean_object* v_x_2469_){
_start:
{
lean_object* v_res_2470_; 
v_res_2470_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg(v_a_2468_, v_x_2469_);
lean_dec(v_x_2469_);
lean_dec_ref(v_a_2468_);
return v_res_2470_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(lean_object* v_m_2471_, lean_object* v_a_2472_){
_start:
{
lean_object* v_buckets_2473_; lean_object* v___x_2474_; uint64_t v___x_2475_; uint64_t v___x_2476_; uint64_t v___x_2477_; uint64_t v_fold_2478_; uint64_t v___x_2479_; uint64_t v___x_2480_; uint64_t v___x_2481_; size_t v___x_2482_; size_t v___x_2483_; size_t v___x_2484_; size_t v___x_2485_; size_t v___x_2486_; lean_object* v___x_2487_; lean_object* v___x_2488_; 
v_buckets_2473_ = lean_ctor_get(v_m_2471_, 1);
v___x_2474_ = lean_array_get_size(v_buckets_2473_);
v___x_2475_ = l_Lean_Lsp_instHashableRange_hash(v_a_2472_);
v___x_2476_ = 32ULL;
v___x_2477_ = lean_uint64_shift_right(v___x_2475_, v___x_2476_);
v_fold_2478_ = lean_uint64_xor(v___x_2475_, v___x_2477_);
v___x_2479_ = 16ULL;
v___x_2480_ = lean_uint64_shift_right(v_fold_2478_, v___x_2479_);
v___x_2481_ = lean_uint64_xor(v_fold_2478_, v___x_2480_);
v___x_2482_ = lean_uint64_to_usize(v___x_2481_);
v___x_2483_ = lean_usize_of_nat(v___x_2474_);
v___x_2484_ = ((size_t)1ULL);
v___x_2485_ = lean_usize_sub(v___x_2483_, v___x_2484_);
v___x_2486_ = lean_usize_land(v___x_2482_, v___x_2485_);
v___x_2487_ = lean_array_uget_borrowed(v_buckets_2473_, v___x_2486_);
v___x_2488_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg(v_a_2472_, v___x_2487_);
return v___x_2488_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg___boxed(lean_object* v_m_2489_, lean_object* v_a_2490_){
_start:
{
lean_object* v_res_2491_; 
v_res_2491_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(v_m_2489_, v_a_2490_);
lean_dec_ref(v_a_2490_);
lean_dec_ref(v_m_2489_);
return v_res_2491_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2(lean_object* v_posMap_2492_, lean_object* v_as_2493_, size_t v_sz_2494_, size_t v_i_2495_, lean_object* v_b_2496_, lean_object* v___y_2497_){
_start:
{
lean_object* v_a_2499_; lean_object* v_snd_2500_; uint8_t v___x_2504_; 
v___x_2504_ = lean_usize_dec_lt(v_i_2495_, v_sz_2494_);
if (v___x_2504_ == 0)
{
lean_object* v___x_2505_; 
v___x_2505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2505_, 0, v_b_2496_);
lean_ctor_set(v___x_2505_, 1, v___y_2497_);
return v___x_2505_;
}
else
{
lean_object* v_a_2506_; lean_object* v_ident_2507_; lean_object* v_range_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; 
v_a_2506_ = lean_array_uget_borrowed(v_as_2493_, v_i_2495_);
v_ident_2507_ = lean_ctor_get(v_a_2506_, 0);
v_range_2508_ = lean_ctor_get(v_a_2506_, 2);
v___x_2509_ = lean_box(0);
v___x_2510_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(v_posMap_2492_, v_range_2508_);
if (lean_obj_tag(v___x_2510_) == 1)
{
lean_object* v_val_2511_; lean_object* v___x_2512_; lean_object* v_snd_2513_; 
v_val_2511_ = lean_ctor_get(v___x_2510_, 0);
lean_inc(v_val_2511_);
lean_dec_ref_known(v___x_2510_, 1);
lean_inc_ref(v_ident_2507_);
v___x_2512_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_insertIdMap(v_val_2511_, v_ident_2507_, v___y_2497_);
v_snd_2513_ = lean_ctor_get(v___x_2512_, 1);
lean_inc(v_snd_2513_);
lean_dec_ref(v___x_2512_);
v_a_2499_ = v___x_2509_;
v_snd_2500_ = v_snd_2513_;
goto v___jp_2498_;
}
else
{
lean_dec(v___x_2510_);
v_a_2499_ = v___x_2509_;
v_snd_2500_ = v___y_2497_;
goto v___jp_2498_;
}
}
v___jp_2498_:
{
size_t v___x_2501_; size_t v___x_2502_; 
v___x_2501_ = ((size_t)1ULL);
v___x_2502_ = lean_usize_add(v_i_2495_, v___x_2501_);
v_i_2495_ = v___x_2502_;
v_b_2496_ = v_a_2499_;
v___y_2497_ = v_snd_2500_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2___boxed(lean_object* v_posMap_2514_, lean_object* v_as_2515_, lean_object* v_sz_2516_, lean_object* v_i_2517_, lean_object* v_b_2518_, lean_object* v___y_2519_){
_start:
{
size_t v_sz_boxed_2520_; size_t v_i_boxed_2521_; lean_object* v_res_2522_; 
v_sz_boxed_2520_ = lean_unbox_usize(v_sz_2516_);
lean_dec(v_sz_2516_);
v_i_boxed_2521_ = lean_unbox_usize(v_i_2517_);
lean_dec(v_i_2517_);
v_res_2522_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2(v_posMap_2514_, v_as_2515_, v_sz_boxed_2520_, v_i_boxed_2521_, v_b_2518_, v___y_2519_);
lean_dec_ref(v_as_2515_);
lean_dec_ref(v_posMap_2514_);
return v_res_2522_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap(lean_object* v_trees_2523_, lean_object* v_refs_2524_, lean_object* v_posMap_2525_){
_start:
{
lean_object* v___x_2526_; size_t v_sz_2527_; size_t v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v_snd_2532_; lean_object* v___x_2533_; uint8_t v___x_2534_; 
v___x_2526_ = lean_box(0);
v_sz_2527_ = lean_array_size(v_refs_2524_);
v___x_2528_ = ((size_t)0ULL);
v___x_2529_ = lean_unsigned_to_nat(0u);
v___x_2530_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives_spec__9___lam__0___closed__1);
v___x_2531_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__2(v_posMap_2525_, v_refs_2524_, v_sz_2527_, v___x_2528_, v___x_2526_, v___x_2530_);
v_snd_2532_ = lean_ctor_get(v___x_2531_, 1);
lean_inc(v_snd_2532_);
lean_dec_ref(v___x_2531_);
v___x_2533_ = lean_array_get_size(v_trees_2523_);
v___x_2534_ = lean_nat_dec_lt(v___x_2529_, v___x_2533_);
if (v___x_2534_ == 0)
{
return v_snd_2532_;
}
else
{
size_t v___x_2535_; lean_object* v___x_2536_; lean_object* v_snd_2537_; 
v___x_2535_ = lean_usize_of_nat(v___x_2533_);
v___x_2536_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__3(v_trees_2523_, v___x_2528_, v___x_2535_, v___x_2526_, v_snd_2532_);
v_snd_2537_ = lean_ctor_get(v___x_2536_, 1);
lean_inc(v_snd_2537_);
lean_dec_ref(v___x_2536_);
return v_snd_2537_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap___boxed(lean_object* v_trees_2538_, lean_object* v_refs_2539_, lean_object* v_posMap_2540_){
_start:
{
lean_object* v_res_2541_; 
v_res_2541_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap(v_trees_2538_, v_refs_2539_, v_posMap_2540_);
lean_dec_ref(v_posMap_2540_);
lean_dec_ref(v_refs_2539_);
lean_dec_ref(v_trees_2538_);
return v_res_2541_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1(lean_object* v_00_u03b2_2542_, lean_object* v_m_2543_, lean_object* v_a_2544_){
_start:
{
lean_object* v___x_2545_; 
v___x_2545_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___redArg(v_m_2543_, v_a_2544_);
return v___x_2545_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1___boxed(lean_object* v_00_u03b2_2546_, lean_object* v_m_2547_, lean_object* v_a_2548_){
_start:
{
lean_object* v_res_2549_; 
v_res_2549_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1(v_00_u03b2_2546_, v_m_2547_, v_a_2548_);
lean_dec_ref(v_a_2548_);
lean_dec_ref(v_m_2547_);
return v_res_2549_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_2550_, lean_object* v_msg_2551_, lean_object* v___y_2552_){
_start:
{
lean_object* v___x_2553_; 
v___x_2553_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__1___redArg(v_msg_2551_, v___y_2552_);
return v___x_2553_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0(lean_object* v_00_u03b1_2554_, lean_object* v_preNode_2555_, lean_object* v_postNode_2556_, lean_object* v_x_2557_, lean_object* v_x_2558_, lean_object* v___y_2559_){
_start:
{
lean_object* v___x_2560_; 
v___x_2560_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0___redArg(v_preNode_2555_, v_postNode_2556_, v_x_2557_, v_x_2558_, v___y_2559_);
return v___x_2560_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2(lean_object* v_00_u03b2_2561_, lean_object* v_a_2562_, lean_object* v_x_2563_){
_start:
{
lean_object* v___x_2564_; 
v___x_2564_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___redArg(v_a_2562_, v_x_2563_);
return v___x_2564_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2565_, lean_object* v_a_2566_, lean_object* v_x_2567_){
_start:
{
lean_object* v_res_2568_; 
v_res_2568_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__1_spec__2(v_00_u03b2_2565_, v_a_2566_, v_x_2567_);
lean_dec(v_x_2567_);
lean_dec_ref(v_a_2566_);
return v_res_2568_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_2569_, lean_object* v_preNode_2570_, lean_object* v_postNode_2571_, lean_object* v___x_2572_, lean_object* v_x_2573_, lean_object* v_x_2574_, lean_object* v___y_2575_){
_start:
{
lean_object* v___x_2576_; 
v___x_2576_ = l_List_mapM_loop___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_go___at___00Lean_Elab_InfoTree_visitM_x27___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap_spec__0_spec__0_spec__2___redArg(v_preNode_2570_, v_postNode_2571_, v___x_2572_, v_x_2573_, v_x_2574_, v___y_2575_);
return v___x_2576_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(lean_object* v_a_2577_, lean_object* v_b_2578_, lean_object* v_x_2579_){
_start:
{
if (lean_obj_tag(v_x_2579_) == 0)
{
lean_dec(v_b_2578_);
lean_dec_ref(v_a_2577_);
return v_x_2579_;
}
else
{
lean_object* v_key_2580_; lean_object* v_value_2581_; lean_object* v_tail_2582_; lean_object* v___x_2584_; uint8_t v_isShared_2585_; uint8_t v_isSharedCheck_2594_; 
v_key_2580_ = lean_ctor_get(v_x_2579_, 0);
v_value_2581_ = lean_ctor_get(v_x_2579_, 1);
v_tail_2582_ = lean_ctor_get(v_x_2579_, 2);
v_isSharedCheck_2594_ = !lean_is_exclusive(v_x_2579_);
if (v_isSharedCheck_2594_ == 0)
{
v___x_2584_ = v_x_2579_;
v_isShared_2585_ = v_isSharedCheck_2594_;
goto v_resetjp_2583_;
}
else
{
lean_inc(v_tail_2582_);
lean_inc(v_value_2581_);
lean_inc(v_key_2580_);
lean_dec(v_x_2579_);
v___x_2584_ = lean_box(0);
v_isShared_2585_ = v_isSharedCheck_2594_;
goto v_resetjp_2583_;
}
v_resetjp_2583_:
{
uint8_t v___x_2586_; 
v___x_2586_ = l_Lean_Lsp_instBEqRange_beq(v_key_2580_, v_a_2577_);
if (v___x_2586_ == 0)
{
lean_object* v___x_2587_; lean_object* v___x_2589_; 
v___x_2587_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(v_a_2577_, v_b_2578_, v_tail_2582_);
if (v_isShared_2585_ == 0)
{
lean_ctor_set(v___x_2584_, 2, v___x_2587_);
v___x_2589_ = v___x_2584_;
goto v_reusejp_2588_;
}
else
{
lean_object* v_reuseFailAlloc_2590_; 
v_reuseFailAlloc_2590_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2590_, 0, v_key_2580_);
lean_ctor_set(v_reuseFailAlloc_2590_, 1, v_value_2581_);
lean_ctor_set(v_reuseFailAlloc_2590_, 2, v___x_2587_);
v___x_2589_ = v_reuseFailAlloc_2590_;
goto v_reusejp_2588_;
}
v_reusejp_2588_:
{
return v___x_2589_;
}
}
else
{
lean_object* v___x_2592_; 
lean_dec(v_value_2581_);
lean_dec(v_key_2580_);
if (v_isShared_2585_ == 0)
{
lean_ctor_set(v___x_2584_, 1, v_b_2578_);
lean_ctor_set(v___x_2584_, 0, v_a_2577_);
v___x_2592_ = v___x_2584_;
goto v_reusejp_2591_;
}
else
{
lean_object* v_reuseFailAlloc_2593_; 
v_reuseFailAlloc_2593_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2593_, 0, v_a_2577_);
lean_ctor_set(v_reuseFailAlloc_2593_, 1, v_b_2578_);
lean_ctor_set(v_reuseFailAlloc_2593_, 2, v_tail_2582_);
v___x_2592_ = v_reuseFailAlloc_2593_;
goto v_reusejp_2591_;
}
v_reusejp_2591_:
{
return v___x_2592_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5___redArg(lean_object* v_x_2595_, lean_object* v_x_2596_){
_start:
{
if (lean_obj_tag(v_x_2596_) == 0)
{
return v_x_2595_;
}
else
{
lean_object* v_key_2597_; lean_object* v_value_2598_; lean_object* v_tail_2599_; lean_object* v___x_2601_; uint8_t v_isShared_2602_; uint8_t v_isSharedCheck_2622_; 
v_key_2597_ = lean_ctor_get(v_x_2596_, 0);
v_value_2598_ = lean_ctor_get(v_x_2596_, 1);
v_tail_2599_ = lean_ctor_get(v_x_2596_, 2);
v_isSharedCheck_2622_ = !lean_is_exclusive(v_x_2596_);
if (v_isSharedCheck_2622_ == 0)
{
v___x_2601_ = v_x_2596_;
v_isShared_2602_ = v_isSharedCheck_2622_;
goto v_resetjp_2600_;
}
else
{
lean_inc(v_tail_2599_);
lean_inc(v_value_2598_);
lean_inc(v_key_2597_);
lean_dec(v_x_2596_);
v___x_2601_ = lean_box(0);
v_isShared_2602_ = v_isSharedCheck_2622_;
goto v_resetjp_2600_;
}
v_resetjp_2600_:
{
lean_object* v___x_2603_; uint64_t v___x_2604_; uint64_t v___x_2605_; uint64_t v___x_2606_; uint64_t v_fold_2607_; uint64_t v___x_2608_; uint64_t v___x_2609_; uint64_t v___x_2610_; size_t v___x_2611_; size_t v___x_2612_; size_t v___x_2613_; size_t v___x_2614_; size_t v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2618_; 
v___x_2603_ = lean_array_get_size(v_x_2595_);
v___x_2604_ = l_Lean_Lsp_instHashableRange_hash(v_key_2597_);
v___x_2605_ = 32ULL;
v___x_2606_ = lean_uint64_shift_right(v___x_2604_, v___x_2605_);
v_fold_2607_ = lean_uint64_xor(v___x_2604_, v___x_2606_);
v___x_2608_ = 16ULL;
v___x_2609_ = lean_uint64_shift_right(v_fold_2607_, v___x_2608_);
v___x_2610_ = lean_uint64_xor(v_fold_2607_, v___x_2609_);
v___x_2611_ = lean_uint64_to_usize(v___x_2610_);
v___x_2612_ = lean_usize_of_nat(v___x_2603_);
v___x_2613_ = ((size_t)1ULL);
v___x_2614_ = lean_usize_sub(v___x_2612_, v___x_2613_);
v___x_2615_ = lean_usize_land(v___x_2611_, v___x_2614_);
v___x_2616_ = lean_array_uget_borrowed(v_x_2595_, v___x_2615_);
lean_inc(v___x_2616_);
if (v_isShared_2602_ == 0)
{
lean_ctor_set(v___x_2601_, 2, v___x_2616_);
v___x_2618_ = v___x_2601_;
goto v_reusejp_2617_;
}
else
{
lean_object* v_reuseFailAlloc_2621_; 
v_reuseFailAlloc_2621_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2621_, 0, v_key_2597_);
lean_ctor_set(v_reuseFailAlloc_2621_, 1, v_value_2598_);
lean_ctor_set(v_reuseFailAlloc_2621_, 2, v___x_2616_);
v___x_2618_ = v_reuseFailAlloc_2621_;
goto v_reusejp_2617_;
}
v_reusejp_2617_:
{
lean_object* v___x_2619_; 
v___x_2619_ = lean_array_uset(v_x_2595_, v___x_2615_, v___x_2618_);
v_x_2595_ = v___x_2619_;
v_x_2596_ = v_tail_2599_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2___redArg(lean_object* v_i_2623_, lean_object* v_source_2624_, lean_object* v_target_2625_){
_start:
{
lean_object* v___x_2626_; uint8_t v___x_2627_; 
v___x_2626_ = lean_array_get_size(v_source_2624_);
v___x_2627_ = lean_nat_dec_lt(v_i_2623_, v___x_2626_);
if (v___x_2627_ == 0)
{
lean_dec_ref(v_source_2624_);
lean_dec(v_i_2623_);
return v_target_2625_;
}
else
{
lean_object* v_es_2628_; lean_object* v___x_2629_; lean_object* v_source_2630_; lean_object* v_target_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; 
v_es_2628_ = lean_array_fget(v_source_2624_, v_i_2623_);
v___x_2629_ = lean_box(0);
v_source_2630_ = lean_array_fset(v_source_2624_, v_i_2623_, v___x_2629_);
v_target_2631_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5___redArg(v_target_2625_, v_es_2628_);
v___x_2632_ = lean_unsigned_to_nat(1u);
v___x_2633_ = lean_nat_add(v_i_2623_, v___x_2632_);
lean_dec(v_i_2623_);
v_i_2623_ = v___x_2633_;
v_source_2624_ = v_source_2630_;
v_target_2625_ = v_target_2631_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1___redArg(lean_object* v_data_2635_){
_start:
{
lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v_nbuckets_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; 
v___x_2636_ = lean_array_get_size(v_data_2635_);
v___x_2637_ = lean_unsigned_to_nat(2u);
v_nbuckets_2638_ = lean_nat_mul(v___x_2636_, v___x_2637_);
v___x_2639_ = lean_unsigned_to_nat(0u);
v___x_2640_ = lean_box(0);
v___x_2641_ = lean_mk_array(v_nbuckets_2638_, v___x_2640_);
v___x_2642_ = lean_array_propagate_mark(v_data_2635_, v___x_2641_);
v___x_2643_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2___redArg(v___x_2639_, v_data_2635_, v___x_2642_);
return v___x_2643_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(lean_object* v_a_2644_, lean_object* v_x_2645_){
_start:
{
if (lean_obj_tag(v_x_2645_) == 0)
{
uint8_t v___x_2646_; 
v___x_2646_ = 0;
return v___x_2646_;
}
else
{
lean_object* v_key_2647_; lean_object* v_tail_2648_; uint8_t v___x_2649_; 
v_key_2647_ = lean_ctor_get(v_x_2645_, 0);
v_tail_2648_ = lean_ctor_get(v_x_2645_, 2);
v___x_2649_ = l_Lean_Lsp_instBEqRange_beq(v_key_2647_, v_a_2644_);
if (v___x_2649_ == 0)
{
v_x_2645_ = v_tail_2648_;
goto _start;
}
else
{
return v___x_2649_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg___boxed(lean_object* v_a_2651_, lean_object* v_x_2652_){
_start:
{
uint8_t v_res_2653_; lean_object* v_r_2654_; 
v_res_2653_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(v_a_2651_, v_x_2652_);
lean_dec(v_x_2652_);
lean_dec_ref(v_a_2651_);
v_r_2654_ = lean_box(v_res_2653_);
return v_r_2654_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0___redArg(lean_object* v_m_2655_, lean_object* v_a_2656_, lean_object* v_b_2657_){
_start:
{
lean_object* v_size_2658_; lean_object* v_buckets_2659_; lean_object* v___x_2661_; uint8_t v_isShared_2662_; uint8_t v_isSharedCheck_2702_; 
v_size_2658_ = lean_ctor_get(v_m_2655_, 0);
v_buckets_2659_ = lean_ctor_get(v_m_2655_, 1);
v_isSharedCheck_2702_ = !lean_is_exclusive(v_m_2655_);
if (v_isSharedCheck_2702_ == 0)
{
v___x_2661_ = v_m_2655_;
v_isShared_2662_ = v_isSharedCheck_2702_;
goto v_resetjp_2660_;
}
else
{
lean_inc(v_buckets_2659_);
lean_inc(v_size_2658_);
lean_dec(v_m_2655_);
v___x_2661_ = lean_box(0);
v_isShared_2662_ = v_isSharedCheck_2702_;
goto v_resetjp_2660_;
}
v_resetjp_2660_:
{
lean_object* v___x_2663_; uint64_t v___x_2664_; uint64_t v___x_2665_; uint64_t v___x_2666_; uint64_t v_fold_2667_; uint64_t v___x_2668_; uint64_t v___x_2669_; uint64_t v___x_2670_; size_t v___x_2671_; size_t v___x_2672_; size_t v___x_2673_; size_t v___x_2674_; size_t v___x_2675_; lean_object* v_bkt_2676_; uint8_t v___x_2677_; 
v___x_2663_ = lean_array_get_size(v_buckets_2659_);
v___x_2664_ = l_Lean_Lsp_instHashableRange_hash(v_a_2656_);
v___x_2665_ = 32ULL;
v___x_2666_ = lean_uint64_shift_right(v___x_2664_, v___x_2665_);
v_fold_2667_ = lean_uint64_xor(v___x_2664_, v___x_2666_);
v___x_2668_ = 16ULL;
v___x_2669_ = lean_uint64_shift_right(v_fold_2667_, v___x_2668_);
v___x_2670_ = lean_uint64_xor(v_fold_2667_, v___x_2669_);
v___x_2671_ = lean_uint64_to_usize(v___x_2670_);
v___x_2672_ = lean_usize_of_nat(v___x_2663_);
v___x_2673_ = ((size_t)1ULL);
v___x_2674_ = lean_usize_sub(v___x_2672_, v___x_2673_);
v___x_2675_ = lean_usize_land(v___x_2671_, v___x_2674_);
v_bkt_2676_ = lean_array_uget_borrowed(v_buckets_2659_, v___x_2675_);
v___x_2677_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(v_a_2656_, v_bkt_2676_);
if (v___x_2677_ == 0)
{
lean_object* v___x_2678_; lean_object* v_size_x27_2679_; lean_object* v___x_2680_; lean_object* v_buckets_x27_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; uint8_t v___x_2687_; 
v___x_2678_ = lean_unsigned_to_nat(1u);
v_size_x27_2679_ = lean_nat_add(v_size_2658_, v___x_2678_);
lean_dec(v_size_2658_);
lean_inc(v_bkt_2676_);
v___x_2680_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2680_, 0, v_a_2656_);
lean_ctor_set(v___x_2680_, 1, v_b_2657_);
lean_ctor_set(v___x_2680_, 2, v_bkt_2676_);
v_buckets_x27_2681_ = lean_array_uset(v_buckets_2659_, v___x_2675_, v___x_2680_);
v___x_2682_ = lean_unsigned_to_nat(4u);
v___x_2683_ = lean_nat_mul(v_size_x27_2679_, v___x_2682_);
v___x_2684_ = lean_unsigned_to_nat(3u);
v___x_2685_ = lean_nat_div(v___x_2683_, v___x_2684_);
lean_dec(v___x_2683_);
v___x_2686_ = lean_array_get_size(v_buckets_x27_2681_);
v___x_2687_ = lean_nat_dec_le(v___x_2685_, v___x_2686_);
lean_dec(v___x_2685_);
if (v___x_2687_ == 0)
{
lean_object* v_val_2688_; lean_object* v___x_2690_; 
v_val_2688_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1___redArg(v_buckets_x27_2681_);
if (v_isShared_2662_ == 0)
{
lean_ctor_set(v___x_2661_, 1, v_val_2688_);
lean_ctor_set(v___x_2661_, 0, v_size_x27_2679_);
v___x_2690_ = v___x_2661_;
goto v_reusejp_2689_;
}
else
{
lean_object* v_reuseFailAlloc_2691_; 
v_reuseFailAlloc_2691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2691_, 0, v_size_x27_2679_);
lean_ctor_set(v_reuseFailAlloc_2691_, 1, v_val_2688_);
v___x_2690_ = v_reuseFailAlloc_2691_;
goto v_reusejp_2689_;
}
v_reusejp_2689_:
{
return v___x_2690_;
}
}
else
{
lean_object* v___x_2693_; 
if (v_isShared_2662_ == 0)
{
lean_ctor_set(v___x_2661_, 1, v_buckets_x27_2681_);
lean_ctor_set(v___x_2661_, 0, v_size_x27_2679_);
v___x_2693_ = v___x_2661_;
goto v_reusejp_2692_;
}
else
{
lean_object* v_reuseFailAlloc_2694_; 
v_reuseFailAlloc_2694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2694_, 0, v_size_x27_2679_);
lean_ctor_set(v_reuseFailAlloc_2694_, 1, v_buckets_x27_2681_);
v___x_2693_ = v_reuseFailAlloc_2694_;
goto v_reusejp_2692_;
}
v_reusejp_2692_:
{
return v___x_2693_;
}
}
}
else
{
lean_object* v___x_2695_; lean_object* v_buckets_x27_2696_; lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2700_; 
lean_inc(v_bkt_2676_);
v___x_2695_ = lean_box(0);
v_buckets_x27_2696_ = lean_array_uset(v_buckets_2659_, v___x_2675_, v___x_2695_);
v___x_2697_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(v_a_2656_, v_b_2657_, v_bkt_2676_);
v___x_2698_ = lean_array_uset(v_buckets_x27_2696_, v___x_2675_, v___x_2697_);
if (v_isShared_2662_ == 0)
{
lean_ctor_set(v___x_2661_, 1, v___x_2698_);
v___x_2700_ = v___x_2661_;
goto v_reusejp_2699_;
}
else
{
lean_object* v_reuseFailAlloc_2701_; 
v_reuseFailAlloc_2701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2701_, 0, v_size_2658_);
lean_ctor_set(v_reuseFailAlloc_2701_, 1, v___x_2698_);
v___x_2700_ = v_reuseFailAlloc_2701_;
goto v_reusejp_2699_;
}
v_reusejp_2699_:
{
return v___x_2700_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1(lean_object* v_as_2703_, size_t v_sz_2704_, size_t v_i_2705_, lean_object* v_b_2706_){
_start:
{
lean_object* v_a_2708_; uint8_t v___x_2712_; 
v___x_2712_ = lean_usize_dec_lt(v_i_2705_, v_sz_2704_);
if (v___x_2712_ == 0)
{
return v_b_2706_;
}
else
{
lean_object* v_a_2713_; uint8_t v_isBinder_2714_; 
v_a_2713_ = lean_array_uget_borrowed(v_as_2703_, v_i_2705_);
v_isBinder_2714_ = lean_ctor_get_uint8(v_a_2713_, sizeof(void*)*6);
if (v_isBinder_2714_ == 1)
{
lean_object* v_ident_2715_; lean_object* v_range_2716_; lean_object* v___x_2717_; 
v_ident_2715_ = lean_ctor_get(v_a_2713_, 0);
v_range_2716_ = lean_ctor_get(v_a_2713_, 2);
lean_inc_ref(v_ident_2715_);
lean_inc_ref(v_range_2716_);
v___x_2717_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0___redArg(v_b_2706_, v_range_2716_, v_ident_2715_);
v_a_2708_ = v___x_2717_;
goto v___jp_2707_;
}
else
{
v_a_2708_ = v_b_2706_;
goto v___jp_2707_;
}
}
v___jp_2707_:
{
size_t v___x_2709_; size_t v___x_2710_; 
v___x_2709_ = ((size_t)1ULL);
v___x_2710_ = lean_usize_add(v_i_2705_, v___x_2709_);
v_i_2705_ = v___x_2710_;
v_b_2706_ = v_a_2708_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1___boxed(lean_object* v_as_2718_, lean_object* v_sz_2719_, lean_object* v_i_2720_, lean_object* v_b_2721_){
_start:
{
size_t v_sz_boxed_2722_; size_t v_i_boxed_2723_; lean_object* v_res_2724_; 
v_sz_boxed_2722_ = lean_unbox_usize(v_sz_2719_);
lean_dec(v_sz_2719_);
v_i_boxed_2723_ = lean_unbox_usize(v_i_2720_);
lean_dec(v_i_2720_);
v_res_2724_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1(v_as_2718_, v_sz_boxed_2722_, v_i_boxed_2723_, v_b_2721_);
lean_dec_ref(v_as_2718_);
return v_res_2724_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2(lean_object* v___x_2725_, lean_object* v_as_2726_, size_t v_sz_2727_, size_t v_i_2728_, lean_object* v_b_2729_){
_start:
{
lean_object* v_a_2731_; uint8_t v___x_2735_; 
v___x_2735_ = lean_usize_dec_lt(v_i_2728_, v_sz_2727_);
if (v___x_2735_ == 0)
{
return v_b_2729_;
}
else
{
lean_object* v_a_2736_; lean_object* v_ident_2737_; lean_object* v_range_2738_; lean_object* v_stx_2739_; lean_object* v_ci_2740_; lean_object* v_info_2741_; uint8_t v_isBinder_2742_; uint8_t v___x_2743_; 
v_a_2736_ = lean_array_uget(v_as_2726_, v_i_2728_);
v_ident_2737_ = lean_ctor_get(v_a_2736_, 0);
v_range_2738_ = lean_ctor_get(v_a_2736_, 2);
v_stx_2739_ = lean_ctor_get(v_a_2736_, 3);
v_ci_2740_ = lean_ctor_get(v_a_2736_, 4);
v_info_2741_ = lean_ctor_get(v_a_2736_, 5);
v_isBinder_2742_ = lean_ctor_get_uint8(v_a_2736_, sizeof(void*)*6);
v___x_2743_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__0___redArg(v___x_2725_, v_ident_2737_);
if (v___x_2743_ == 0)
{
lean_object* v___x_2744_; 
v___x_2744_ = lean_array_push(v_b_2729_, v_a_2736_);
v_a_2731_ = v___x_2744_;
goto v___jp_2730_;
}
else
{
lean_object* v___x_2746_; uint8_t v_isShared_2747_; uint8_t v_isSharedCheck_2756_; 
lean_inc_ref(v_info_2741_);
lean_inc_ref(v_ci_2740_);
lean_inc(v_stx_2739_);
lean_inc_ref(v_range_2738_);
lean_inc_ref(v_ident_2737_);
v_isSharedCheck_2756_ = !lean_is_exclusive(v_a_2736_);
if (v_isSharedCheck_2756_ == 0)
{
lean_object* v_unused_2757_; lean_object* v_unused_2758_; lean_object* v_unused_2759_; lean_object* v_unused_2760_; lean_object* v_unused_2761_; lean_object* v_unused_2762_; 
v_unused_2757_ = lean_ctor_get(v_a_2736_, 5);
lean_dec(v_unused_2757_);
v_unused_2758_ = lean_ctor_get(v_a_2736_, 4);
lean_dec(v_unused_2758_);
v_unused_2759_ = lean_ctor_get(v_a_2736_, 3);
lean_dec(v_unused_2759_);
v_unused_2760_ = lean_ctor_get(v_a_2736_, 2);
lean_dec(v_unused_2760_);
v_unused_2761_ = lean_ctor_get(v_a_2736_, 1);
lean_dec(v_unused_2761_);
v_unused_2762_ = lean_ctor_get(v_a_2736_, 0);
lean_dec(v_unused_2762_);
v___x_2746_ = v_a_2736_;
v_isShared_2747_ = v_isSharedCheck_2756_;
goto v_resetjp_2745_;
}
else
{
lean_dec(v_a_2736_);
v___x_2746_ = lean_box(0);
v_isShared_2747_ = v_isSharedCheck_2756_;
goto v_resetjp_2745_;
}
v_resetjp_2745_:
{
lean_object* v___x_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; lean_object* v___x_2753_; 
lean_inc_ref(v_ident_2737_);
v___x_2748_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Server_References_0__Lean_Server_combineIdents_findCanonicalRepresentative_spec__2___redArg(v___x_2725_, v_ident_2737_);
v___x_2749_ = lean_unsigned_to_nat(1u);
v___x_2750_ = lean_mk_empty_array_with_capacity(v___x_2749_);
v___x_2751_ = lean_array_push(v___x_2750_, v_ident_2737_);
if (v_isShared_2747_ == 0)
{
lean_ctor_set(v___x_2746_, 1, v___x_2751_);
lean_ctor_set(v___x_2746_, 0, v___x_2748_);
v___x_2753_ = v___x_2746_;
goto v_reusejp_2752_;
}
else
{
lean_object* v_reuseFailAlloc_2755_; 
v_reuseFailAlloc_2755_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_2755_, 0, v___x_2748_);
lean_ctor_set(v_reuseFailAlloc_2755_, 1, v___x_2751_);
lean_ctor_set(v_reuseFailAlloc_2755_, 2, v_range_2738_);
lean_ctor_set(v_reuseFailAlloc_2755_, 3, v_stx_2739_);
lean_ctor_set(v_reuseFailAlloc_2755_, 4, v_ci_2740_);
lean_ctor_set(v_reuseFailAlloc_2755_, 5, v_info_2741_);
lean_ctor_set_uint8(v_reuseFailAlloc_2755_, sizeof(void*)*6, v_isBinder_2742_);
v___x_2753_ = v_reuseFailAlloc_2755_;
goto v_reusejp_2752_;
}
v_reusejp_2752_:
{
lean_object* v___x_2754_; 
v___x_2754_ = lean_array_push(v_b_2729_, v___x_2753_);
v_a_2731_ = v___x_2754_;
goto v___jp_2730_;
}
}
}
}
v___jp_2730_:
{
size_t v___x_2732_; size_t v___x_2733_; 
v___x_2732_ = ((size_t)1ULL);
v___x_2733_ = lean_usize_add(v_i_2728_, v___x_2732_);
v_i_2728_ = v___x_2733_;
v_b_2729_ = v_a_2731_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2___boxed(lean_object* v___x_2763_, lean_object* v_as_2764_, lean_object* v_sz_2765_, lean_object* v_i_2766_, lean_object* v_b_2767_){
_start:
{
size_t v_sz_boxed_2768_; size_t v_i_boxed_2769_; lean_object* v_res_2770_; 
v_sz_boxed_2768_ = lean_unbox_usize(v_sz_2765_);
lean_dec(v_sz_2765_);
v_i_boxed_2769_ = lean_unbox_usize(v_i_2766_);
lean_dec(v_i_2766_);
v_res_2770_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2(v___x_2763_, v_as_2764_, v_sz_boxed_2768_, v_i_boxed_2769_, v_b_2767_);
lean_dec_ref(v_as_2764_);
lean_dec_ref(v___x_2763_);
return v_res_2770_;
}
}
static lean_object* _init_l_Lean_Server_combineIdents___closed__0(void){
_start:
{
lean_object* v___x_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; 
v___x_2771_ = lean_box(0);
v___x_2772_ = lean_unsigned_to_nat(16u);
v___x_2773_ = lean_mk_array(v___x_2772_, v___x_2771_);
return v___x_2773_;
}
}
static lean_object* _init_l_Lean_Server_combineIdents___closed__1(void){
_start:
{
lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v_posMap_2776_; 
v___x_2774_ = lean_obj_once(&l_Lean_Server_combineIdents___closed__0, &l_Lean_Server_combineIdents___closed__0_once, _init_l_Lean_Server_combineIdents___closed__0);
v___x_2775_ = lean_unsigned_to_nat(0u);
v_posMap_2776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_posMap_2776_, 0, v___x_2775_);
lean_ctor_set(v_posMap_2776_, 1, v___x_2774_);
return v_posMap_2776_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_combineIdents(lean_object* v_trees_2777_, lean_object* v_refs_2778_){
_start:
{
lean_object* v_posMap_2779_; size_t v_sz_2780_; size_t v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; 
v_posMap_2779_ = lean_obj_once(&l_Lean_Server_combineIdents___closed__1, &l_Lean_Server_combineIdents___closed__1_once, _init_l_Lean_Server_combineIdents___closed__1);
v_sz_2780_ = lean_array_size(v_refs_2778_);
v___x_2781_ = ((size_t)0ULL);
v___x_2782_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__1(v_refs_2778_, v_sz_2780_, v___x_2781_, v_posMap_2779_);
v___x_2783_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_buildIdMap(v_trees_2777_, v_refs_2778_, v___x_2782_);
lean_dec_ref(v___x_2782_);
v___x_2784_ = l___private_Lean_Server_References_0__Lean_Server_combineIdents_useConstRepresentatives(v___x_2783_);
lean_dec_ref(v___x_2783_);
v___x_2785_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_2786_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_combineIdents_spec__2(v___x_2784_, v_refs_2778_, v_sz_2780_, v___x_2781_, v___x_2785_);
lean_dec_ref(v___x_2784_);
return v___x_2786_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_combineIdents___boxed(lean_object* v_trees_2787_, lean_object* v_refs_2788_){
_start:
{
lean_object* v_res_2789_; 
v_res_2789_ = l_Lean_Server_combineIdents(v_trees_2787_, v_refs_2788_);
lean_dec_ref(v_refs_2788_);
lean_dec_ref(v_trees_2787_);
return v_res_2789_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0(lean_object* v_00_u03b2_2790_, lean_object* v_m_2791_, lean_object* v_a_2792_, lean_object* v_b_2793_){
_start:
{
lean_object* v___x_2794_; 
v___x_2794_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0___redArg(v_m_2791_, v_a_2792_, v_b_2793_);
return v___x_2794_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0(lean_object* v_00_u03b2_2795_, lean_object* v_a_2796_, lean_object* v_x_2797_){
_start:
{
uint8_t v___x_2798_; 
v___x_2798_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___redArg(v_a_2796_, v_x_2797_);
return v___x_2798_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2799_, lean_object* v_a_2800_, lean_object* v_x_2801_){
_start:
{
uint8_t v_res_2802_; lean_object* v_r_2803_; 
v_res_2802_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__0(v_00_u03b2_2799_, v_a_2800_, v_x_2801_);
lean_dec(v_x_2801_);
lean_dec_ref(v_a_2800_);
v_r_2803_ = lean_box(v_res_2802_);
return v_r_2803_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1(lean_object* v_00_u03b2_2804_, lean_object* v_data_2805_){
_start:
{
lean_object* v___x_2806_; 
v___x_2806_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1___redArg(v_data_2805_);
return v___x_2806_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2(lean_object* v_00_u03b2_2807_, lean_object* v_a_2808_, lean_object* v_b_2809_, lean_object* v_x_2810_){
_start:
{
lean_object* v___x_2811_; 
v___x_2811_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__2___redArg(v_a_2808_, v_b_2809_, v_x_2810_);
return v___x_2811_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_2812_, lean_object* v_i_2813_, lean_object* v_source_2814_, lean_object* v_target_2815_){
_start:
{
lean_object* v___x_2816_; 
v___x_2816_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2___redArg(v_i_2813_, v_source_2814_, v_target_2815_);
return v___x_2816_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_2817_, lean_object* v_x_2818_, lean_object* v_x_2819_){
_start:
{
lean_object* v___x_2820_; 
v___x_2820_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_combineIdents_spec__0_spec__1_spec__2_spec__5___redArg(v_x_2818_, v_x_2819_);
return v___x_2820_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg(lean_object* v_hi_2821_, lean_object* v_pivot_2822_, lean_object* v_as_2823_, lean_object* v_i_2824_, lean_object* v_k_2825_){
_start:
{
uint8_t v___x_2826_; 
v___x_2826_ = lean_nat_dec_lt(v_k_2825_, v_hi_2821_);
if (v___x_2826_ == 0)
{
lean_object* v___x_2827_; lean_object* v___x_2828_; 
lean_dec(v_k_2825_);
v___x_2827_ = lean_array_fswap(v_as_2823_, v_i_2824_, v_hi_2821_);
v___x_2828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2828_, 0, v_i_2824_);
lean_ctor_set(v___x_2828_, 1, v___x_2827_);
return v___x_2828_;
}
else
{
lean_object* v___x_2829_; lean_object* v_range_2830_; lean_object* v_range_2831_; uint8_t v___x_2832_; 
v___x_2829_ = lean_array_fget_borrowed(v_as_2823_, v_k_2825_);
v_range_2830_ = lean_ctor_get(v___x_2829_, 2);
v_range_2831_ = lean_ctor_get(v_pivot_2822_, 2);
v___x_2832_ = l_Lean_Lsp_instOrdRange_ord(v_range_2830_, v_range_2831_);
if (v___x_2832_ == 0)
{
lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; 
v___x_2833_ = lean_array_fswap(v_as_2823_, v_i_2824_, v_k_2825_);
v___x_2834_ = lean_unsigned_to_nat(1u);
v___x_2835_ = lean_nat_add(v_i_2824_, v___x_2834_);
lean_dec(v_i_2824_);
v___x_2836_ = lean_nat_add(v_k_2825_, v___x_2834_);
lean_dec(v_k_2825_);
v_as_2823_ = v___x_2833_;
v_i_2824_ = v___x_2835_;
v_k_2825_ = v___x_2836_;
goto _start;
}
else
{
lean_object* v___x_2838_; lean_object* v___x_2839_; 
v___x_2838_ = lean_unsigned_to_nat(1u);
v___x_2839_ = lean_nat_add(v_k_2825_, v___x_2838_);
lean_dec(v_k_2825_);
v_k_2825_ = v___x_2839_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg___boxed(lean_object* v_hi_2841_, lean_object* v_pivot_2842_, lean_object* v_as_2843_, lean_object* v_i_2844_, lean_object* v_k_2845_){
_start:
{
lean_object* v_res_2846_; 
v_res_2846_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg(v_hi_2841_, v_pivot_2842_, v_as_2843_, v_i_2844_, v_k_2845_);
lean_dec_ref(v_pivot_2842_);
lean_dec(v_hi_2841_);
return v_res_2846_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(uint8_t v___x_2847_, lean_object* v_x1_2848_, lean_object* v_x2_2849_){
_start:
{
lean_object* v_range_2850_; lean_object* v_range_2851_; uint8_t v___x_2852_; 
v_range_2850_ = lean_ctor_get(v_x1_2848_, 2);
v_range_2851_ = lean_ctor_get(v_x2_2849_, 2);
v___x_2852_ = l_Lean_Lsp_instOrdRange_ord(v_range_2850_, v_range_2851_);
if (v___x_2852_ == 0)
{
return v___x_2847_;
}
else
{
uint8_t v___x_2853_; 
v___x_2853_ = 0;
return v___x_2853_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0___boxed(lean_object* v___x_2854_, lean_object* v_x1_2855_, lean_object* v_x2_2856_){
_start:
{
uint8_t v___x_2138__boxed_2857_; uint8_t v_res_2858_; lean_object* v_r_2859_; 
v___x_2138__boxed_2857_ = lean_unbox(v___x_2854_);
v_res_2858_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_2138__boxed_2857_, v_x1_2855_, v_x2_2856_);
lean_dec_ref(v_x2_2856_);
lean_dec_ref(v_x1_2855_);
v_r_2859_ = lean_box(v_res_2858_);
return v_r_2859_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(lean_object* v_n_2860_, lean_object* v_as_2861_, lean_object* v_lo_2862_, lean_object* v_hi_2863_){
_start:
{
lean_object* v___y_2865_; uint8_t v___x_2875_; 
v___x_2875_ = lean_nat_dec_lt(v_lo_2862_, v_hi_2863_);
if (v___x_2875_ == 0)
{
lean_dec(v_lo_2862_);
return v_as_2861_;
}
else
{
lean_object* v___x_2876_; lean_object* v___x_2877_; lean_object* v_mid_2878_; lean_object* v___y_2880_; lean_object* v___y_2886_; lean_object* v___x_2891_; lean_object* v___x_2892_; uint8_t v___x_2893_; 
v___x_2876_ = lean_nat_add(v_lo_2862_, v_hi_2863_);
v___x_2877_ = lean_unsigned_to_nat(1u);
v_mid_2878_ = lean_nat_shiftr(v___x_2876_, v___x_2877_);
lean_dec(v___x_2876_);
v___x_2891_ = lean_array_fget_borrowed(v_as_2861_, v_mid_2878_);
v___x_2892_ = lean_array_fget_borrowed(v_as_2861_, v_lo_2862_);
v___x_2893_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_2875_, v___x_2891_, v___x_2892_);
if (v___x_2893_ == 0)
{
v___y_2886_ = v_as_2861_;
goto v___jp_2885_;
}
else
{
lean_object* v___x_2894_; 
v___x_2894_ = lean_array_fswap(v_as_2861_, v_lo_2862_, v_mid_2878_);
v___y_2886_ = v___x_2894_;
goto v___jp_2885_;
}
v___jp_2879_:
{
lean_object* v___x_2881_; lean_object* v___x_2882_; uint8_t v___x_2883_; 
v___x_2881_ = lean_array_fget_borrowed(v___y_2880_, v_mid_2878_);
v___x_2882_ = lean_array_fget_borrowed(v___y_2880_, v_hi_2863_);
v___x_2883_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_2875_, v___x_2881_, v___x_2882_);
if (v___x_2883_ == 0)
{
lean_dec(v_mid_2878_);
v___y_2865_ = v___y_2880_;
goto v___jp_2864_;
}
else
{
lean_object* v___x_2884_; 
v___x_2884_ = lean_array_fswap(v___y_2880_, v_mid_2878_, v_hi_2863_);
lean_dec(v_mid_2878_);
v___y_2865_ = v___x_2884_;
goto v___jp_2864_;
}
}
v___jp_2885_:
{
lean_object* v___x_2887_; lean_object* v___x_2888_; uint8_t v___x_2889_; 
v___x_2887_ = lean_array_fget_borrowed(v___y_2886_, v_hi_2863_);
v___x_2888_ = lean_array_fget_borrowed(v___y_2886_, v_lo_2862_);
v___x_2889_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___lam__0(v___x_2875_, v___x_2887_, v___x_2888_);
if (v___x_2889_ == 0)
{
v___y_2880_ = v___y_2886_;
goto v___jp_2879_;
}
else
{
lean_object* v___x_2890_; 
v___x_2890_ = lean_array_fswap(v___y_2886_, v_lo_2862_, v_hi_2863_);
v___y_2880_ = v___x_2890_;
goto v___jp_2879_;
}
}
}
v___jp_2864_:
{
lean_object* v_pivot_2866_; lean_object* v___x_2867_; lean_object* v_fst_2868_; lean_object* v_snd_2869_; uint8_t v___x_2870_; 
v_pivot_2866_ = lean_array_fget(v___y_2865_, v_hi_2863_);
lean_inc_n(v_lo_2862_, 2);
v___x_2867_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg(v_hi_2863_, v_pivot_2866_, v___y_2865_, v_lo_2862_, v_lo_2862_);
lean_dec(v_pivot_2866_);
v_fst_2868_ = lean_ctor_get(v___x_2867_, 0);
lean_inc(v_fst_2868_);
v_snd_2869_ = lean_ctor_get(v___x_2867_, 1);
lean_inc(v_snd_2869_);
lean_dec_ref(v___x_2867_);
v___x_2870_ = lean_nat_dec_le(v_hi_2863_, v_fst_2868_);
if (v___x_2870_ == 0)
{
lean_object* v___x_2871_; lean_object* v___x_2872_; lean_object* v___x_2873_; 
v___x_2871_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v_n_2860_, v_snd_2869_, v_lo_2862_, v_fst_2868_);
v___x_2872_ = lean_unsigned_to_nat(1u);
v___x_2873_ = lean_nat_add(v_fst_2868_, v___x_2872_);
lean_dec(v_fst_2868_);
v_as_2861_ = v___x_2871_;
v_lo_2862_ = v___x_2873_;
goto _start;
}
else
{
lean_dec(v_fst_2868_);
lean_dec(v_lo_2862_);
return v_snd_2869_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg___boxed(lean_object* v_n_2895_, lean_object* v_as_2896_, lean_object* v_lo_2897_, lean_object* v_hi_2898_){
_start:
{
lean_object* v_res_2899_; 
v_res_2899_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v_n_2895_, v_as_2896_, v_lo_2897_, v_hi_2898_);
lean_dec(v_hi_2898_);
lean_dec(v_n_2895_);
return v_res_2899_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9___redArg(lean_object* v_x_2900_, lean_object* v_x_2901_){
_start:
{
if (lean_obj_tag(v_x_2901_) == 0)
{
return v_x_2900_;
}
else
{
lean_object* v_key_2902_; lean_object* v_snd_2903_; lean_object* v_value_2904_; lean_object* v_tail_2905_; lean_object* v___x_2907_; uint8_t v_isShared_2908_; uint8_t v_isSharedCheck_2945_; 
v_key_2902_ = lean_ctor_get(v_x_2901_, 0);
lean_inc(v_key_2902_);
v_snd_2903_ = lean_ctor_get(v_key_2902_, 1);
v_value_2904_ = lean_ctor_get(v_x_2901_, 1);
v_tail_2905_ = lean_ctor_get(v_x_2901_, 2);
v_isSharedCheck_2945_ = !lean_is_exclusive(v_x_2901_);
if (v_isSharedCheck_2945_ == 0)
{
lean_object* v_unused_2946_; 
v_unused_2946_ = lean_ctor_get(v_x_2901_, 0);
lean_dec(v_unused_2946_);
v___x_2907_ = v_x_2901_;
v_isShared_2908_ = v_isSharedCheck_2945_;
goto v_resetjp_2906_;
}
else
{
lean_inc(v_tail_2905_);
lean_inc(v_value_2904_);
lean_dec(v_x_2901_);
v___x_2907_ = lean_box(0);
v_isShared_2908_ = v_isSharedCheck_2945_;
goto v_resetjp_2906_;
}
v_resetjp_2906_:
{
lean_object* v_fst_2909_; lean_object* v_fst_2910_; lean_object* v_snd_2911_; lean_object* v___x_2912_; uint64_t v___x_2913_; uint64_t v___y_2915_; uint64_t v___y_2937_; 
v_fst_2909_ = lean_ctor_get(v_key_2902_, 0);
v_fst_2910_ = lean_ctor_get(v_snd_2903_, 0);
v_snd_2911_ = lean_ctor_get(v_snd_2903_, 1);
v___x_2912_ = lean_array_get_size(v_x_2900_);
v___x_2913_ = l_Lean_Lsp_instHashableRefIdent_hash(v_fst_2909_);
if (lean_obj_tag(v_fst_2910_) == 0)
{
uint64_t v___x_2940_; 
v___x_2940_ = 11ULL;
v___y_2915_ = v___x_2940_;
goto v___jp_2914_;
}
else
{
lean_object* v_val_2941_; uint8_t v___x_2942_; 
v_val_2941_ = lean_ctor_get(v_fst_2910_, 0);
v___x_2942_ = lean_unbox(v_val_2941_);
if (v___x_2942_ == 0)
{
uint64_t v___x_2943_; 
v___x_2943_ = 13ULL;
v___y_2937_ = v___x_2943_;
goto v___jp_2936_;
}
else
{
uint64_t v___x_2944_; 
v___x_2944_ = 11ULL;
v___y_2937_ = v___x_2944_;
goto v___jp_2936_;
}
}
v___jp_2914_:
{
uint64_t v___x_2916_; uint64_t v___x_2917_; uint64_t v___x_2918_; uint64_t v___x_2919_; uint64_t v___x_2920_; uint64_t v_fold_2921_; uint64_t v___x_2922_; uint64_t v___x_2923_; uint64_t v___x_2924_; size_t v___x_2925_; size_t v___x_2926_; size_t v___x_2927_; size_t v___x_2928_; size_t v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2932_; 
v___x_2916_ = l_Lean_Lsp_instHashableRange_hash(v_snd_2911_);
v___x_2917_ = lean_uint64_mix_hash(v___y_2915_, v___x_2916_);
v___x_2918_ = lean_uint64_mix_hash(v___x_2913_, v___x_2917_);
v___x_2919_ = 32ULL;
v___x_2920_ = lean_uint64_shift_right(v___x_2918_, v___x_2919_);
v_fold_2921_ = lean_uint64_xor(v___x_2918_, v___x_2920_);
v___x_2922_ = 16ULL;
v___x_2923_ = lean_uint64_shift_right(v_fold_2921_, v___x_2922_);
v___x_2924_ = lean_uint64_xor(v_fold_2921_, v___x_2923_);
v___x_2925_ = lean_uint64_to_usize(v___x_2924_);
v___x_2926_ = lean_usize_of_nat(v___x_2912_);
v___x_2927_ = ((size_t)1ULL);
v___x_2928_ = lean_usize_sub(v___x_2926_, v___x_2927_);
v___x_2929_ = lean_usize_land(v___x_2925_, v___x_2928_);
v___x_2930_ = lean_array_uget_borrowed(v_x_2900_, v___x_2929_);
lean_inc(v___x_2930_);
if (v_isShared_2908_ == 0)
{
lean_ctor_set(v___x_2907_, 2, v___x_2930_);
v___x_2932_ = v___x_2907_;
goto v_reusejp_2931_;
}
else
{
lean_object* v_reuseFailAlloc_2935_; 
v_reuseFailAlloc_2935_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2935_, 0, v_key_2902_);
lean_ctor_set(v_reuseFailAlloc_2935_, 1, v_value_2904_);
lean_ctor_set(v_reuseFailAlloc_2935_, 2, v___x_2930_);
v___x_2932_ = v_reuseFailAlloc_2935_;
goto v_reusejp_2931_;
}
v_reusejp_2931_:
{
lean_object* v___x_2933_; 
v___x_2933_ = lean_array_uset(v_x_2900_, v___x_2929_, v___x_2932_);
v_x_2900_ = v___x_2933_;
v_x_2901_ = v_tail_2905_;
goto _start;
}
}
v___jp_2936_:
{
uint64_t v___x_2938_; uint64_t v___x_2939_; 
v___x_2938_ = 13ULL;
v___x_2939_ = lean_uint64_mix_hash(v___y_2937_, v___x_2938_);
v___y_2915_ = v___x_2939_;
goto v___jp_2914_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5___redArg(lean_object* v_i_2947_, lean_object* v_source_2948_, lean_object* v_target_2949_){
_start:
{
lean_object* v___x_2950_; uint8_t v___x_2951_; 
v___x_2950_ = lean_array_get_size(v_source_2948_);
v___x_2951_ = lean_nat_dec_lt(v_i_2947_, v___x_2950_);
if (v___x_2951_ == 0)
{
lean_dec_ref(v_source_2948_);
lean_dec(v_i_2947_);
return v_target_2949_;
}
else
{
lean_object* v_es_2952_; lean_object* v___x_2953_; lean_object* v_source_2954_; lean_object* v_target_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; 
v_es_2952_ = lean_array_fget(v_source_2948_, v_i_2947_);
v___x_2953_ = lean_box(0);
v_source_2954_ = lean_array_fset(v_source_2948_, v_i_2947_, v___x_2953_);
v_target_2955_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9___redArg(v_target_2949_, v_es_2952_);
v___x_2956_ = lean_unsigned_to_nat(1u);
v___x_2957_ = lean_nat_add(v_i_2947_, v___x_2956_);
lean_dec(v_i_2947_);
v_i_2947_ = v___x_2957_;
v_source_2948_ = v_source_2954_;
v_target_2949_ = v_target_2955_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3___redArg(lean_object* v_data_2959_){
_start:
{
lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v_nbuckets_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; 
v___x_2960_ = lean_array_get_size(v_data_2959_);
v___x_2961_ = lean_unsigned_to_nat(2u);
v_nbuckets_2962_ = lean_nat_mul(v___x_2960_, v___x_2961_);
v___x_2963_ = lean_unsigned_to_nat(0u);
v___x_2964_ = lean_box(0);
v___x_2965_ = lean_mk_array(v_nbuckets_2962_, v___x_2964_);
v___x_2966_ = lean_array_propagate_mark(v_data_2959_, v___x_2965_);
v___x_2967_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5___redArg(v___x_2963_, v_data_2959_, v___x_2966_);
return v___x_2967_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3(lean_object* v_x_2968_, lean_object* v_x_2969_){
_start:
{
if (lean_obj_tag(v_x_2968_) == 0)
{
if (lean_obj_tag(v_x_2969_) == 0)
{
uint8_t v___x_2970_; 
v___x_2970_ = 1;
return v___x_2970_;
}
else
{
uint8_t v___x_2971_; 
v___x_2971_ = 0;
return v___x_2971_;
}
}
else
{
if (lean_obj_tag(v_x_2969_) == 0)
{
uint8_t v___x_2972_; 
v___x_2972_ = 0;
return v___x_2972_;
}
else
{
lean_object* v_val_2973_; uint8_t v___x_2974_; 
v_val_2973_ = lean_ctor_get(v_x_2969_, 0);
v___x_2974_ = lean_unbox(v_val_2973_);
if (v___x_2974_ == 0)
{
lean_object* v_val_2975_; uint8_t v___x_2976_; 
v_val_2975_ = lean_ctor_get(v_x_2968_, 0);
v___x_2976_ = lean_unbox(v_val_2975_);
if (v___x_2976_ == 0)
{
uint8_t v___x_2977_; 
v___x_2977_ = 1;
return v___x_2977_;
}
else
{
uint8_t v___x_2978_; 
v___x_2978_ = lean_unbox(v_val_2973_);
return v___x_2978_;
}
}
else
{
lean_object* v_val_2979_; uint8_t v___x_2980_; 
v_val_2979_ = lean_ctor_get(v_x_2968_, 0);
v___x_2980_ = lean_unbox(v_val_2979_);
return v___x_2980_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3___boxed(lean_object* v_x_2981_, lean_object* v_x_2982_){
_start:
{
uint8_t v_res_2983_; lean_object* v_r_2984_; 
v_res_2983_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3(v_x_2981_, v_x_2982_);
lean_dec(v_x_2982_);
lean_dec(v_x_2981_);
v_r_2984_ = lean_box(v_res_2983_);
return v_r_2984_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4___lam__0(lean_object* v_a_2985_, lean_object* v_x_2986_){
_start:
{
if (lean_obj_tag(v_x_2986_) == 0)
{
lean_object* v___x_2987_; 
v___x_2987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2987_, 0, v_a_2985_);
return v___x_2987_;
}
else
{
lean_object* v_val_2988_; lean_object* v___x_2990_; uint8_t v_isShared_2991_; uint8_t v_isSharedCheck_3016_; 
v_val_2988_ = lean_ctor_get(v_x_2986_, 0);
v_isSharedCheck_3016_ = !lean_is_exclusive(v_x_2986_);
if (v_isSharedCheck_3016_ == 0)
{
v___x_2990_ = v_x_2986_;
v_isShared_2991_ = v_isSharedCheck_3016_;
goto v_resetjp_2989_;
}
else
{
lean_inc(v_val_2988_);
lean_dec(v_x_2986_);
v___x_2990_ = lean_box(0);
v_isShared_2991_ = v_isSharedCheck_3016_;
goto v_resetjp_2989_;
}
v_resetjp_2989_:
{
lean_object* v_ident_2992_; lean_object* v_aliases_2993_; lean_object* v_range_2994_; lean_object* v_stx_2995_; lean_object* v_ci_2996_; lean_object* v_info_2997_; uint8_t v_isBinder_2998_; lean_object* v_aliases_2999_; lean_object* v___x_3001_; uint8_t v_isShared_3002_; uint8_t v_isSharedCheck_3010_; 
v_ident_2992_ = lean_ctor_get(v_val_2988_, 0);
lean_inc_ref(v_ident_2992_);
v_aliases_2993_ = lean_ctor_get(v_val_2988_, 1);
lean_inc_ref(v_aliases_2993_);
v_range_2994_ = lean_ctor_get(v_val_2988_, 2);
lean_inc_ref(v_range_2994_);
v_stx_2995_ = lean_ctor_get(v_val_2988_, 3);
lean_inc(v_stx_2995_);
v_ci_2996_ = lean_ctor_get(v_val_2988_, 4);
lean_inc_ref(v_ci_2996_);
v_info_2997_ = lean_ctor_get(v_val_2988_, 5);
lean_inc_ref(v_info_2997_);
v_isBinder_2998_ = lean_ctor_get_uint8(v_val_2988_, sizeof(void*)*6);
lean_dec(v_val_2988_);
v_aliases_2999_ = lean_ctor_get(v_a_2985_, 1);
v_isSharedCheck_3010_ = !lean_is_exclusive(v_a_2985_);
if (v_isSharedCheck_3010_ == 0)
{
lean_object* v_unused_3011_; lean_object* v_unused_3012_; lean_object* v_unused_3013_; lean_object* v_unused_3014_; lean_object* v_unused_3015_; 
v_unused_3011_ = lean_ctor_get(v_a_2985_, 5);
lean_dec(v_unused_3011_);
v_unused_3012_ = lean_ctor_get(v_a_2985_, 4);
lean_dec(v_unused_3012_);
v_unused_3013_ = lean_ctor_get(v_a_2985_, 3);
lean_dec(v_unused_3013_);
v_unused_3014_ = lean_ctor_get(v_a_2985_, 2);
lean_dec(v_unused_3014_);
v_unused_3015_ = lean_ctor_get(v_a_2985_, 0);
lean_dec(v_unused_3015_);
v___x_3001_ = v_a_2985_;
v_isShared_3002_ = v_isSharedCheck_3010_;
goto v_resetjp_3000_;
}
else
{
lean_inc(v_aliases_2999_);
lean_dec(v_a_2985_);
v___x_3001_ = lean_box(0);
v_isShared_3002_ = v_isSharedCheck_3010_;
goto v_resetjp_3000_;
}
v_resetjp_3000_:
{
lean_object* v___x_3003_; lean_object* v___x_3005_; 
v___x_3003_ = l_Array_append___redArg(v_aliases_2993_, v_aliases_2999_);
lean_dec_ref(v_aliases_2999_);
if (v_isShared_3002_ == 0)
{
lean_ctor_set(v___x_3001_, 5, v_info_2997_);
lean_ctor_set(v___x_3001_, 4, v_ci_2996_);
lean_ctor_set(v___x_3001_, 3, v_stx_2995_);
lean_ctor_set(v___x_3001_, 2, v_range_2994_);
lean_ctor_set(v___x_3001_, 1, v___x_3003_);
lean_ctor_set(v___x_3001_, 0, v_ident_2992_);
v___x_3005_ = v___x_3001_;
goto v_reusejp_3004_;
}
else
{
lean_object* v_reuseFailAlloc_3009_; 
v_reuseFailAlloc_3009_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_3009_, 0, v_ident_2992_);
lean_ctor_set(v_reuseFailAlloc_3009_, 1, v___x_3003_);
lean_ctor_set(v_reuseFailAlloc_3009_, 2, v_range_2994_);
lean_ctor_set(v_reuseFailAlloc_3009_, 3, v_stx_2995_);
lean_ctor_set(v_reuseFailAlloc_3009_, 4, v_ci_2996_);
lean_ctor_set(v_reuseFailAlloc_3009_, 5, v_info_2997_);
v___x_3005_ = v_reuseFailAlloc_3009_;
goto v_reusejp_3004_;
}
v_reusejp_3004_:
{
lean_object* v___x_3007_; 
lean_ctor_set_uint8(v___x_3005_, sizeof(void*)*6, v_isBinder_2998_);
if (v_isShared_2991_ == 0)
{
lean_ctor_set(v___x_2990_, 0, v___x_3005_);
v___x_3007_ = v___x_2990_;
goto v_reusejp_3006_;
}
else
{
lean_object* v_reuseFailAlloc_3008_; 
v_reuseFailAlloc_3008_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3008_, 0, v___x_3005_);
v___x_3007_ = v_reuseFailAlloc_3008_;
goto v_reusejp_3006_;
}
v_reusejp_3006_:
{
return v___x_3007_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4(lean_object* v_a_3017_, lean_object* v_a_3018_, lean_object* v_x_3019_){
_start:
{
if (lean_obj_tag(v_x_3019_) == 0)
{
lean_object* v___x_3020_; lean_object* v___x_3021_; lean_object* v_val_3022_; lean_object* v___x_3023_; 
v___x_3020_ = lean_box(0);
v___x_3021_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4___lam__0(v_a_3017_, v___x_3020_);
v_val_3022_ = lean_ctor_get(v___x_3021_, 0);
lean_inc(v_val_3022_);
lean_dec(v___x_3021_);
v___x_3023_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3023_, 0, v_a_3018_);
lean_ctor_set(v___x_3023_, 1, v_val_3022_);
lean_ctor_set(v___x_3023_, 2, v_x_3019_);
return v___x_3023_;
}
else
{
lean_object* v_key_3024_; lean_object* v_value_3025_; lean_object* v_tail_3026_; lean_object* v___x_3028_; uint8_t v_isShared_3029_; uint8_t v_isSharedCheck_3050_; 
v_key_3024_ = lean_ctor_get(v_x_3019_, 0);
v_value_3025_ = lean_ctor_get(v_x_3019_, 1);
v_tail_3026_ = lean_ctor_get(v_x_3019_, 2);
v_isSharedCheck_3050_ = !lean_is_exclusive(v_x_3019_);
if (v_isSharedCheck_3050_ == 0)
{
v___x_3028_ = v_x_3019_;
v_isShared_3029_ = v_isSharedCheck_3050_;
goto v_resetjp_3027_;
}
else
{
lean_inc(v_tail_3026_);
lean_inc(v_value_3025_);
lean_inc(v_key_3024_);
lean_dec(v_x_3019_);
v___x_3028_ = lean_box(0);
v_isShared_3029_ = v_isSharedCheck_3050_;
goto v_resetjp_3027_;
}
v_resetjp_3027_:
{
lean_object* v_fst_3035_; lean_object* v_snd_3036_; lean_object* v_fst_3037_; lean_object* v_snd_3038_; uint8_t v___x_3039_; 
v_fst_3035_ = lean_ctor_get(v_key_3024_, 0);
v_snd_3036_ = lean_ctor_get(v_key_3024_, 1);
v_fst_3037_ = lean_ctor_get(v_a_3018_, 0);
v_snd_3038_ = lean_ctor_get(v_a_3018_, 1);
v___x_3039_ = l_Lean_Lsp_instBEqRefIdent_beq(v_fst_3035_, v_fst_3037_);
if (v___x_3039_ == 0)
{
goto v___jp_3030_;
}
else
{
lean_object* v_fst_3040_; lean_object* v_snd_3041_; lean_object* v_fst_3042_; lean_object* v_snd_3043_; uint8_t v___x_3044_; 
v_fst_3040_ = lean_ctor_get(v_snd_3036_, 0);
v_snd_3041_ = lean_ctor_get(v_snd_3036_, 1);
v_fst_3042_ = lean_ctor_get(v_snd_3038_, 0);
v_snd_3043_ = lean_ctor_get(v_snd_3038_, 1);
v___x_3044_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3(v_fst_3040_, v_fst_3042_);
if (v___x_3044_ == 0)
{
goto v___jp_3030_;
}
else
{
uint8_t v___x_3045_; 
v___x_3045_ = l_Lean_Lsp_instBEqRange_beq(v_snd_3041_, v_snd_3043_);
if (v___x_3045_ == 0)
{
goto v___jp_3030_;
}
else
{
lean_object* v___x_3046_; lean_object* v___x_3047_; lean_object* v_val_3048_; lean_object* v___x_3049_; 
lean_del_object(v___x_3028_);
lean_dec(v_key_3024_);
v___x_3046_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3046_, 0, v_value_3025_);
v___x_3047_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4___lam__0(v_a_3017_, v___x_3046_);
v_val_3048_ = lean_ctor_get(v___x_3047_, 0);
lean_inc(v_val_3048_);
lean_dec(v___x_3047_);
v___x_3049_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3049_, 0, v_a_3018_);
lean_ctor_set(v___x_3049_, 1, v_val_3048_);
lean_ctor_set(v___x_3049_, 2, v_tail_3026_);
return v___x_3049_;
}
}
}
v___jp_3030_:
{
lean_object* v_tail_3031_; lean_object* v___x_3033_; 
v_tail_3031_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4(v_a_3017_, v_a_3018_, v_tail_3026_);
if (v_isShared_3029_ == 0)
{
lean_ctor_set(v___x_3028_, 2, v_tail_3031_);
v___x_3033_ = v___x_3028_;
goto v_reusejp_3032_;
}
else
{
lean_object* v_reuseFailAlloc_3034_; 
v_reuseFailAlloc_3034_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3034_, 0, v_key_3024_);
lean_ctor_set(v_reuseFailAlloc_3034_, 1, v_value_3025_);
lean_ctor_set(v_reuseFailAlloc_3034_, 2, v_tail_3031_);
v___x_3033_ = v_reuseFailAlloc_3034_;
goto v_reusejp_3032_;
}
v_reusejp_3032_:
{
return v___x_3033_;
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(lean_object* v_a_3051_, lean_object* v_x_3052_){
_start:
{
if (lean_obj_tag(v_x_3052_) == 0)
{
uint8_t v___x_3053_; 
v___x_3053_ = 0;
return v___x_3053_;
}
else
{
lean_object* v_key_3054_; lean_object* v_tail_3055_; lean_object* v_fst_3056_; lean_object* v_snd_3057_; lean_object* v_fst_3058_; lean_object* v_snd_3059_; uint8_t v___x_3060_; 
v_key_3054_ = lean_ctor_get(v_x_3052_, 0);
v_tail_3055_ = lean_ctor_get(v_x_3052_, 2);
v_fst_3056_ = lean_ctor_get(v_key_3054_, 0);
v_snd_3057_ = lean_ctor_get(v_key_3054_, 1);
v_fst_3058_ = lean_ctor_get(v_a_3051_, 0);
v_snd_3059_ = lean_ctor_get(v_a_3051_, 1);
v___x_3060_ = l_Lean_Lsp_instBEqRefIdent_beq(v_fst_3056_, v_fst_3058_);
if (v___x_3060_ == 0)
{
v_x_3052_ = v_tail_3055_;
goto _start;
}
else
{
lean_object* v_fst_3062_; lean_object* v_snd_3063_; lean_object* v_fst_3064_; lean_object* v_snd_3065_; uint8_t v___x_3066_; 
v_fst_3062_ = lean_ctor_get(v_snd_3057_, 0);
v_snd_3063_ = lean_ctor_get(v_snd_3057_, 1);
v_fst_3064_ = lean_ctor_get(v_snd_3059_, 0);
v_snd_3065_ = lean_ctor_get(v_snd_3059_, 1);
v___x_3066_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2_spec__3(v_fst_3062_, v_fst_3064_);
if (v___x_3066_ == 0)
{
v_x_3052_ = v_tail_3055_;
goto _start;
}
else
{
uint8_t v___x_3068_; 
v___x_3068_ = l_Lean_Lsp_instBEqRange_beq(v_snd_3063_, v_snd_3065_);
if (v___x_3068_ == 0)
{
v_x_3052_ = v_tail_3055_;
goto _start;
}
else
{
return v___x_3068_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg___boxed(lean_object* v_a_3070_, lean_object* v_x_3071_){
_start:
{
uint8_t v_res_3072_; lean_object* v_r_3073_; 
v_res_3072_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(v_a_3070_, v_x_3071_);
lean_dec(v_x_3071_);
lean_dec_ref(v_a_3070_);
v_r_3073_ = lean_box(v_res_3072_);
return v_r_3073_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1(lean_object* v_a_3074_, lean_object* v_m_3075_, lean_object* v_a_3076_){
_start:
{
lean_object* v___y_3078_; lean_object* v___y_3079_; size_t v___y_3080_; lean_object* v___y_3081_; lean_object* v_snd_3084_; lean_object* v_size_3085_; lean_object* v_buckets_3086_; lean_object* v___x_3088_; uint8_t v_isShared_3089_; uint8_t v_isSharedCheck_3145_; 
v_snd_3084_ = lean_ctor_get(v_a_3076_, 1);
v_size_3085_ = lean_ctor_get(v_m_3075_, 0);
v_buckets_3086_ = lean_ctor_get(v_m_3075_, 1);
v_isSharedCheck_3145_ = !lean_is_exclusive(v_m_3075_);
if (v_isSharedCheck_3145_ == 0)
{
v___x_3088_ = v_m_3075_;
v_isShared_3089_ = v_isSharedCheck_3145_;
goto v_resetjp_3087_;
}
else
{
lean_inc(v_buckets_3086_);
lean_inc(v_size_3085_);
lean_dec(v_m_3075_);
v___x_3088_ = lean_box(0);
v_isShared_3089_ = v_isSharedCheck_3145_;
goto v_resetjp_3087_;
}
v___jp_3077_:
{
lean_object* v___x_3082_; lean_object* v___x_3083_; 
v___x_3082_ = lean_array_uset(v___y_3078_, v___y_3080_, v___y_3079_);
v___x_3083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3083_, 0, v___y_3081_);
lean_ctor_set(v___x_3083_, 1, v___x_3082_);
return v___x_3083_;
}
v_resetjp_3087_:
{
lean_object* v_fst_3090_; lean_object* v_fst_3091_; lean_object* v_snd_3092_; lean_object* v___x_3093_; uint64_t v___x_3094_; uint64_t v___y_3096_; uint64_t v___y_3137_; 
v_fst_3090_ = lean_ctor_get(v_a_3076_, 0);
v_fst_3091_ = lean_ctor_get(v_snd_3084_, 0);
v_snd_3092_ = lean_ctor_get(v_snd_3084_, 1);
v___x_3093_ = lean_array_get_size(v_buckets_3086_);
v___x_3094_ = l_Lean_Lsp_instHashableRefIdent_hash(v_fst_3090_);
if (lean_obj_tag(v_fst_3091_) == 0)
{
uint64_t v___x_3140_; 
v___x_3140_ = 11ULL;
v___y_3096_ = v___x_3140_;
goto v___jp_3095_;
}
else
{
lean_object* v_val_3141_; uint8_t v___x_3142_; 
v_val_3141_ = lean_ctor_get(v_fst_3091_, 0);
v___x_3142_ = lean_unbox(v_val_3141_);
if (v___x_3142_ == 0)
{
uint64_t v___x_3143_; 
v___x_3143_ = 13ULL;
v___y_3137_ = v___x_3143_;
goto v___jp_3136_;
}
else
{
uint64_t v___x_3144_; 
v___x_3144_ = 11ULL;
v___y_3137_ = v___x_3144_;
goto v___jp_3136_;
}
}
v___jp_3095_:
{
uint64_t v___x_3097_; uint64_t v___x_3098_; uint64_t v___x_3099_; uint64_t v___x_3100_; uint64_t v___x_3101_; uint64_t v_fold_3102_; uint64_t v___x_3103_; uint64_t v___x_3104_; uint64_t v___x_3105_; size_t v___x_3106_; size_t v___x_3107_; size_t v___x_3108_; size_t v___x_3109_; size_t v___x_3110_; lean_object* v_bkt_3111_; uint8_t v___x_3112_; 
v___x_3097_ = l_Lean_Lsp_instHashableRange_hash(v_snd_3092_);
v___x_3098_ = lean_uint64_mix_hash(v___y_3096_, v___x_3097_);
v___x_3099_ = lean_uint64_mix_hash(v___x_3094_, v___x_3098_);
v___x_3100_ = 32ULL;
v___x_3101_ = lean_uint64_shift_right(v___x_3099_, v___x_3100_);
v_fold_3102_ = lean_uint64_xor(v___x_3099_, v___x_3101_);
v___x_3103_ = 16ULL;
v___x_3104_ = lean_uint64_shift_right(v_fold_3102_, v___x_3103_);
v___x_3105_ = lean_uint64_xor(v_fold_3102_, v___x_3104_);
v___x_3106_ = lean_uint64_to_usize(v___x_3105_);
v___x_3107_ = lean_usize_of_nat(v___x_3093_);
v___x_3108_ = ((size_t)1ULL);
v___x_3109_ = lean_usize_sub(v___x_3107_, v___x_3108_);
v___x_3110_ = lean_usize_land(v___x_3106_, v___x_3109_);
v_bkt_3111_ = lean_array_uget_borrowed(v_buckets_3086_, v___x_3110_);
v___x_3112_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(v_a_3076_, v_bkt_3111_);
if (v___x_3112_ == 0)
{
lean_object* v___x_3113_; lean_object* v_size_x27_3114_; lean_object* v___x_3115_; lean_object* v_buckets_x27_3116_; lean_object* v___x_3117_; lean_object* v___x_3118_; lean_object* v___x_3119_; lean_object* v___x_3120_; lean_object* v___x_3121_; uint8_t v___x_3122_; 
v___x_3113_ = lean_unsigned_to_nat(1u);
v_size_x27_3114_ = lean_nat_add(v_size_3085_, v___x_3113_);
lean_dec(v_size_3085_);
lean_inc(v_bkt_3111_);
v___x_3115_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3115_, 0, v_a_3076_);
lean_ctor_set(v___x_3115_, 1, v_a_3074_);
lean_ctor_set(v___x_3115_, 2, v_bkt_3111_);
v_buckets_x27_3116_ = lean_array_uset(v_buckets_3086_, v___x_3110_, v___x_3115_);
v___x_3117_ = lean_unsigned_to_nat(4u);
v___x_3118_ = lean_nat_mul(v_size_x27_3114_, v___x_3117_);
v___x_3119_ = lean_unsigned_to_nat(3u);
v___x_3120_ = lean_nat_div(v___x_3118_, v___x_3119_);
lean_dec(v___x_3118_);
v___x_3121_ = lean_array_get_size(v_buckets_x27_3116_);
v___x_3122_ = lean_nat_dec_le(v___x_3120_, v___x_3121_);
lean_dec(v___x_3120_);
if (v___x_3122_ == 0)
{
lean_object* v_val_3123_; lean_object* v___x_3125_; 
v_val_3123_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3___redArg(v_buckets_x27_3116_);
if (v_isShared_3089_ == 0)
{
lean_ctor_set(v___x_3088_, 1, v_val_3123_);
lean_ctor_set(v___x_3088_, 0, v_size_x27_3114_);
v___x_3125_ = v___x_3088_;
goto v_reusejp_3124_;
}
else
{
lean_object* v_reuseFailAlloc_3126_; 
v_reuseFailAlloc_3126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3126_, 0, v_size_x27_3114_);
lean_ctor_set(v_reuseFailAlloc_3126_, 1, v_val_3123_);
v___x_3125_ = v_reuseFailAlloc_3126_;
goto v_reusejp_3124_;
}
v_reusejp_3124_:
{
return v___x_3125_;
}
}
else
{
lean_object* v___x_3128_; 
if (v_isShared_3089_ == 0)
{
lean_ctor_set(v___x_3088_, 1, v_buckets_x27_3116_);
lean_ctor_set(v___x_3088_, 0, v_size_x27_3114_);
v___x_3128_ = v___x_3088_;
goto v_reusejp_3127_;
}
else
{
lean_object* v_reuseFailAlloc_3129_; 
v_reuseFailAlloc_3129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3129_, 0, v_size_x27_3114_);
lean_ctor_set(v_reuseFailAlloc_3129_, 1, v_buckets_x27_3116_);
v___x_3128_ = v_reuseFailAlloc_3129_;
goto v_reusejp_3127_;
}
v_reusejp_3127_:
{
return v___x_3128_;
}
}
}
else
{
lean_object* v___x_3130_; lean_object* v_buckets_x27_3131_; lean_object* v_bkt_x27_3132_; uint8_t v___x_3133_; 
lean_inc(v_bkt_3111_);
lean_del_object(v___x_3088_);
v___x_3130_ = lean_box(0);
v_buckets_x27_3131_ = lean_array_uset(v_buckets_3086_, v___x_3110_, v___x_3130_);
lean_inc_ref(v_a_3076_);
v_bkt_x27_3132_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__4(v_a_3074_, v_a_3076_, v_bkt_3111_);
v___x_3133_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(v_a_3076_, v_bkt_x27_3132_);
lean_dec_ref(v_a_3076_);
if (v___x_3133_ == 0)
{
lean_object* v___x_3134_; lean_object* v___x_3135_; 
v___x_3134_ = lean_unsigned_to_nat(1u);
v___x_3135_ = lean_nat_sub(v_size_3085_, v___x_3134_);
lean_dec(v_size_3085_);
v___y_3078_ = v_buckets_x27_3131_;
v___y_3079_ = v_bkt_x27_3132_;
v___y_3080_ = v___x_3110_;
v___y_3081_ = v___x_3135_;
goto v___jp_3077_;
}
else
{
v___y_3078_ = v_buckets_x27_3131_;
v___y_3079_ = v_bkt_x27_3132_;
v___y_3080_ = v___x_3110_;
v___y_3081_ = v_size_3085_;
goto v___jp_3077_;
}
}
}
v___jp_3136_:
{
uint64_t v___x_3138_; uint64_t v___x_3139_; 
v___x_3138_ = 13ULL;
v___x_3139_ = lean_uint64_mix_hash(v___y_3137_, v___x_3138_);
v___y_3096_ = v___x_3139_;
goto v___jp_3095_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2(uint8_t v_allowSimultaneousBinderUse_3146_, lean_object* v_as_3147_, size_t v_sz_3148_, size_t v_i_3149_, lean_object* v_b_3150_){
_start:
{
uint8_t v___x_3151_; 
v___x_3151_ = lean_usize_dec_lt(v_i_3149_, v_sz_3148_);
if (v___x_3151_ == 0)
{
return v_b_3150_;
}
else
{
lean_object* v_a_3152_; lean_object* v___y_3154_; 
v_a_3152_ = lean_array_uget_borrowed(v_as_3147_, v_i_3149_);
if (v_allowSimultaneousBinderUse_3146_ == 0)
{
lean_object* v___x_3163_; 
v___x_3163_ = lean_box(0);
v___y_3154_ = v___x_3163_;
goto v___jp_3153_;
}
else
{
uint8_t v_isBinder_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; 
v_isBinder_3164_ = lean_ctor_get_uint8(v_a_3152_, sizeof(void*)*6);
v___x_3165_ = lean_box(v_isBinder_3164_);
v___x_3166_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3166_, 0, v___x_3165_);
v___y_3154_ = v___x_3166_;
goto v___jp_3153_;
}
v___jp_3153_:
{
lean_object* v_ident_3155_; lean_object* v_range_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; lean_object* v___x_3159_; size_t v___x_3160_; size_t v___x_3161_; 
v_ident_3155_ = lean_ctor_get(v_a_3152_, 0);
v_range_3156_ = lean_ctor_get(v_a_3152_, 2);
lean_inc_ref(v_range_3156_);
v___x_3157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3157_, 0, v___y_3154_);
lean_ctor_set(v___x_3157_, 1, v_range_3156_);
lean_inc_ref(v_ident_3155_);
v___x_3158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3158_, 0, v_ident_3155_);
lean_ctor_set(v___x_3158_, 1, v___x_3157_);
lean_inc(v_a_3152_);
v___x_3159_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1(v_a_3152_, v_b_3150_, v___x_3158_);
v___x_3160_ = ((size_t)1ULL);
v___x_3161_ = lean_usize_add(v_i_3149_, v___x_3160_);
v_i_3149_ = v___x_3161_;
v_b_3150_ = v___x_3159_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2___boxed(lean_object* v_allowSimultaneousBinderUse_3167_, lean_object* v_as_3168_, lean_object* v_sz_3169_, lean_object* v_i_3170_, lean_object* v_b_3171_){
_start:
{
uint8_t v_allowSimultaneousBinderUse_boxed_3172_; size_t v_sz_boxed_3173_; size_t v_i_boxed_3174_; lean_object* v_res_3175_; 
v_allowSimultaneousBinderUse_boxed_3172_ = lean_unbox(v_allowSimultaneousBinderUse_3167_);
v_sz_boxed_3173_ = lean_unbox_usize(v_sz_3169_);
lean_dec(v_sz_3169_);
v_i_boxed_3174_ = lean_unbox_usize(v_i_3170_);
lean_dec(v_i_3170_);
v_res_3175_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2(v_allowSimultaneousBinderUse_boxed_3172_, v_as_3168_, v_sz_boxed_3173_, v_i_boxed_3174_, v_b_3171_);
lean_dec_ref(v_as_3168_);
return v_res_3175_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_dedupReferences_spec__3(lean_object* v_x_3176_, lean_object* v_x_3177_){
_start:
{
if (lean_obj_tag(v_x_3177_) == 0)
{
return v_x_3176_;
}
else
{
lean_object* v_value_3178_; lean_object* v_tail_3179_; lean_object* v___x_3180_; 
v_value_3178_ = lean_ctor_get(v_x_3177_, 1);
lean_inc(v_value_3178_);
v_tail_3179_ = lean_ctor_get(v_x_3177_, 2);
lean_inc(v_tail_3179_);
lean_dec_ref_known(v_x_3177_, 3);
v___x_3180_ = lean_array_push(v_x_3176_, v_value_3178_);
v_x_3176_ = v___x_3180_;
v_x_3177_ = v_tail_3179_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4(lean_object* v_as_3182_, size_t v_i_3183_, size_t v_stop_3184_, lean_object* v_b_3185_){
_start:
{
uint8_t v___x_3186_; 
v___x_3186_ = lean_usize_dec_eq(v_i_3183_, v_stop_3184_);
if (v___x_3186_ == 0)
{
lean_object* v___x_3187_; lean_object* v___x_3188_; size_t v___x_3189_; size_t v___x_3190_; 
v___x_3187_ = lean_array_uget_borrowed(v_as_3182_, v_i_3183_);
lean_inc(v___x_3187_);
v___x_3188_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_dedupReferences_spec__3(v_b_3185_, v___x_3187_);
v___x_3189_ = ((size_t)1ULL);
v___x_3190_ = lean_usize_add(v_i_3183_, v___x_3189_);
v_i_3183_ = v___x_3190_;
v_b_3185_ = v___x_3188_;
goto _start;
}
else
{
return v_b_3185_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4___boxed(lean_object* v_as_3192_, lean_object* v_i_3193_, lean_object* v_stop_3194_, lean_object* v_b_3195_){
_start:
{
size_t v_i_boxed_3196_; size_t v_stop_boxed_3197_; lean_object* v_res_3198_; 
v_i_boxed_3196_ = lean_unbox_usize(v_i_3193_);
lean_dec(v_i_3193_);
v_stop_boxed_3197_ = lean_unbox_usize(v_stop_3194_);
lean_dec(v_stop_3194_);
v_res_3198_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4(v_as_3192_, v_i_boxed_3196_, v_stop_boxed_3197_, v_b_3195_);
lean_dec_ref(v_as_3192_);
return v_res_3198_;
}
}
static lean_object* _init_l_Lean_Server_dedupReferences___closed__0(void){
_start:
{
lean_object* v___x_3199_; lean_object* v___x_3200_; lean_object* v___x_3201_; 
v___x_3199_ = lean_box(0);
v___x_3200_ = lean_unsigned_to_nat(16u);
v___x_3201_ = lean_mk_array(v___x_3200_, v___x_3199_);
return v___x_3201_;
}
}
static lean_object* _init_l_Lean_Server_dedupReferences___closed__1(void){
_start:
{
lean_object* v___x_3202_; lean_object* v___x_3203_; lean_object* v_refsByIdAndRange_3204_; 
v___x_3202_ = lean_obj_once(&l_Lean_Server_dedupReferences___closed__0, &l_Lean_Server_dedupReferences___closed__0_once, _init_l_Lean_Server_dedupReferences___closed__0);
v___x_3203_ = lean_unsigned_to_nat(0u);
v_refsByIdAndRange_3204_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_refsByIdAndRange_3204_, 0, v___x_3203_);
lean_ctor_set(v_refsByIdAndRange_3204_, 1, v___x_3202_);
return v_refsByIdAndRange_3204_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_dedupReferences(lean_object* v_refs_3205_, uint8_t v_allowSimultaneousBinderUse_3206_){
_start:
{
lean_object* v___y_3208_; lean_object* v___y_3209_; lean_object* v___y_3210_; lean_object* v___y_3211_; lean_object* v___y_3216_; lean_object* v___x_3223_; lean_object* v_refsByIdAndRange_3224_; size_t v_sz_3225_; size_t v___x_3226_; lean_object* v___x_3227_; lean_object* v_buckets_3228_; lean_object* v___x_3229_; lean_object* v___x_3230_; uint8_t v___x_3231_; 
v___x_3223_ = lean_unsigned_to_nat(0u);
v_refsByIdAndRange_3224_ = lean_obj_once(&l_Lean_Server_dedupReferences___closed__1, &l_Lean_Server_dedupReferences___closed__1_once, _init_l_Lean_Server_dedupReferences___closed__1);
v_sz_3225_ = lean_array_size(v_refs_3205_);
v___x_3226_ = ((size_t)0ULL);
v___x_3227_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_dedupReferences_spec__2(v_allowSimultaneousBinderUse_3206_, v_refs_3205_, v_sz_3225_, v___x_3226_, v_refsByIdAndRange_3224_);
v_buckets_3228_ = lean_ctor_get(v___x_3227_, 1);
lean_inc_ref(v_buckets_3228_);
lean_dec_ref(v___x_3227_);
v___x_3229_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_3230_ = lean_array_get_size(v_buckets_3228_);
v___x_3231_ = lean_nat_dec_lt(v___x_3223_, v___x_3230_);
if (v___x_3231_ == 0)
{
lean_dec_ref(v_buckets_3228_);
v___y_3216_ = v___x_3229_;
goto v___jp_3215_;
}
else
{
size_t v___x_3232_; lean_object* v___x_3233_; 
v___x_3232_ = lean_usize_of_nat(v___x_3230_);
v___x_3233_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_dedupReferences_spec__4(v_buckets_3228_, v___x_3226_, v___x_3232_, v___x_3229_);
lean_dec_ref(v_buckets_3228_);
v___y_3216_ = v___x_3233_;
goto v___jp_3215_;
}
v___jp_3207_:
{
uint8_t v___x_3212_; 
v___x_3212_ = lean_nat_dec_le(v___y_3211_, v___y_3208_);
if (v___x_3212_ == 0)
{
lean_object* v___x_3213_; 
lean_dec(v___y_3208_);
lean_inc(v___y_3211_);
v___x_3213_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v___y_3210_, v___y_3209_, v___y_3211_, v___y_3211_);
lean_dec(v___y_3211_);
lean_dec(v___y_3210_);
return v___x_3213_;
}
else
{
lean_object* v___x_3214_; 
v___x_3214_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v___y_3210_, v___y_3209_, v___y_3211_, v___y_3208_);
lean_dec(v___y_3208_);
lean_dec(v___y_3210_);
return v___x_3214_;
}
}
v___jp_3215_:
{
lean_object* v___x_3217_; lean_object* v___x_3218_; uint8_t v___x_3219_; 
v___x_3217_ = lean_array_get_size(v___y_3216_);
v___x_3218_ = lean_unsigned_to_nat(0u);
v___x_3219_ = lean_nat_dec_eq(v___x_3217_, v___x_3218_);
if (v___x_3219_ == 0)
{
lean_object* v___x_3220_; lean_object* v___x_3221_; uint8_t v___x_3222_; 
v___x_3220_ = lean_unsigned_to_nat(1u);
v___x_3221_ = lean_nat_sub(v___x_3217_, v___x_3220_);
v___x_3222_ = lean_nat_dec_le(v___x_3218_, v___x_3221_);
if (v___x_3222_ == 0)
{
lean_inc(v___x_3221_);
v___y_3208_ = v___x_3221_;
v___y_3209_ = v___y_3216_;
v___y_3210_ = v___x_3217_;
v___y_3211_ = v___x_3221_;
goto v___jp_3207_;
}
else
{
v___y_3208_ = v___x_3221_;
v___y_3209_ = v___y_3216_;
v___y_3210_ = v___x_3217_;
v___y_3211_ = v___x_3218_;
goto v___jp_3207_;
}
}
else
{
return v___y_3216_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_dedupReferences___boxed(lean_object* v_refs_3234_, lean_object* v_allowSimultaneousBinderUse_3235_){
_start:
{
uint8_t v_allowSimultaneousBinderUse_boxed_3236_; lean_object* v_res_3237_; 
v_allowSimultaneousBinderUse_boxed_3236_ = lean_unbox(v_allowSimultaneousBinderUse_3235_);
v_res_3237_ = l_Lean_Server_dedupReferences(v_refs_3234_, v_allowSimultaneousBinderUse_boxed_3236_);
lean_dec_ref(v_refs_3234_);
return v_res_3237_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0(lean_object* v_n_3238_, lean_object* v_as_3239_, lean_object* v_lo_3240_, lean_object* v_hi_3241_, lean_object* v_w_3242_, lean_object* v_hlo_3243_, lean_object* v_hhi_3244_){
_start:
{
lean_object* v___x_3245_; 
v___x_3245_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___redArg(v_n_3238_, v_as_3239_, v_lo_3240_, v_hi_3241_);
return v___x_3245_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0___boxed(lean_object* v_n_3246_, lean_object* v_as_3247_, lean_object* v_lo_3248_, lean_object* v_hi_3249_, lean_object* v_w_3250_, lean_object* v_hlo_3251_, lean_object* v_hhi_3252_){
_start:
{
lean_object* v_res_3253_; 
v_res_3253_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0(v_n_3246_, v_as_3247_, v_lo_3248_, v_hi_3249_, v_w_3250_, v_hlo_3251_, v_hhi_3252_);
lean_dec(v_hi_3249_);
lean_dec(v_n_3246_);
return v_res_3253_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0(lean_object* v_n_3254_, lean_object* v_lo_3255_, lean_object* v_hi_3256_, lean_object* v_hhi_3257_, lean_object* v_pivot_3258_, lean_object* v_as_3259_, lean_object* v_i_3260_, lean_object* v_k_3261_, lean_object* v_ilo_3262_, lean_object* v_ik_3263_, lean_object* v_w_3264_){
_start:
{
lean_object* v___x_3265_; 
v___x_3265_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___redArg(v_hi_3256_, v_pivot_3258_, v_as_3259_, v_i_3260_, v_k_3261_);
return v___x_3265_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0___boxed(lean_object* v_n_3266_, lean_object* v_lo_3267_, lean_object* v_hi_3268_, lean_object* v_hhi_3269_, lean_object* v_pivot_3270_, lean_object* v_as_3271_, lean_object* v_i_3272_, lean_object* v_k_3273_, lean_object* v_ilo_3274_, lean_object* v_ik_3275_, lean_object* v_w_3276_){
_start:
{
lean_object* v_res_3277_; 
v_res_3277_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Server_dedupReferences_spec__0_spec__0(v_n_3266_, v_lo_3267_, v_hi_3268_, v_hhi_3269_, v_pivot_3270_, v_as_3271_, v_i_3272_, v_k_3273_, v_ilo_3274_, v_ik_3275_, v_w_3276_);
lean_dec_ref(v_pivot_3270_);
lean_dec(v_hi_3268_);
lean_dec(v_lo_3267_);
lean_dec(v_n_3266_);
return v_res_3277_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2(lean_object* v_00_u03b2_3278_, lean_object* v_a_3279_, lean_object* v_x_3280_){
_start:
{
uint8_t v___x_3281_; 
v___x_3281_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___redArg(v_a_3279_, v_x_3280_);
return v___x_3281_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2___boxed(lean_object* v_00_u03b2_3282_, lean_object* v_a_3283_, lean_object* v_x_3284_){
_start:
{
uint8_t v_res_3285_; lean_object* v_r_3286_; 
v_res_3285_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__2(v_00_u03b2_3282_, v_a_3283_, v_x_3284_);
lean_dec(v_x_3284_);
lean_dec_ref(v_a_3283_);
v_r_3286_ = lean_box(v_res_3285_);
return v_r_3286_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3(lean_object* v_00_u03b2_3287_, lean_object* v_data_3288_){
_start:
{
lean_object* v___x_3289_; 
v___x_3289_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3___redArg(v_data_3288_);
return v___x_3289_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_3290_, lean_object* v_i_3291_, lean_object* v_source_3292_, lean_object* v_target_3293_){
_start:
{
lean_object* v___x_3294_; 
v___x_3294_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5___redArg(v_i_3291_, v_source_3292_, v_target_3293_);
return v___x_3294_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9(lean_object* v_00_u03b2_3295_, lean_object* v_x_3296_, lean_object* v_x_3297_){
_start:
{
lean_object* v___x_3298_; 
v___x_3298_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Server_dedupReferences_spec__1_spec__3_spec__5_spec__9___redArg(v_x_3296_, v_x_3297_);
return v___x_3298_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0(lean_object* v_as_3299_, size_t v_i_3300_, size_t v_stop_3301_, lean_object* v_b_3302_){
_start:
{
uint8_t v___x_3303_; 
v___x_3303_ = lean_usize_dec_eq(v_i_3300_, v_stop_3301_);
if (v___x_3303_ == 0)
{
lean_object* v___x_3304_; lean_object* v___x_3305_; size_t v___x_3306_; size_t v___x_3307_; 
v___x_3304_ = lean_array_uget_borrowed(v_as_3299_, v_i_3300_);
lean_inc(v___x_3304_);
v___x_3305_ = l_Lean_Server_ModuleRefs_addRef(v_b_3302_, v___x_3304_);
v___x_3306_ = ((size_t)1ULL);
v___x_3307_ = lean_usize_add(v_i_3300_, v___x_3306_);
v_i_3300_ = v___x_3307_;
v_b_3302_ = v___x_3305_;
goto _start;
}
else
{
return v_b_3302_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0___boxed(lean_object* v_as_3309_, lean_object* v_i_3310_, lean_object* v_stop_3311_, lean_object* v_b_3312_){
_start:
{
size_t v_i_boxed_3313_; size_t v_stop_boxed_3314_; lean_object* v_res_3315_; 
v_i_boxed_3313_ = lean_unbox_usize(v_i_3310_);
lean_dec(v_i_3310_);
v_stop_boxed_3314_ = lean_unbox_usize(v_stop_3311_);
lean_dec(v_stop_3311_);
v_res_3315_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0(v_as_3309_, v_i_boxed_3313_, v_stop_boxed_3314_, v_b_3312_);
lean_dec_ref(v_as_3309_);
return v_res_3315_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1(lean_object* v_as_3316_, size_t v_i_3317_, size_t v_stop_3318_, lean_object* v_b_3319_){
_start:
{
lean_object* v___y_3321_; uint8_t v___x_3325_; 
v___x_3325_ = lean_usize_dec_eq(v_i_3317_, v_stop_3318_);
if (v___x_3325_ == 0)
{
lean_object* v___x_3326_; lean_object* v_ident_3327_; 
v___x_3326_ = lean_array_uget_borrowed(v_as_3316_, v_i_3317_);
v_ident_3327_ = lean_ctor_get(v___x_3326_, 0);
if (lean_obj_tag(v_ident_3327_) == 1)
{
v___y_3321_ = v_b_3319_;
goto v___jp_3320_;
}
else
{
lean_object* v___x_3328_; 
lean_inc(v___x_3326_);
v___x_3328_ = lean_array_push(v_b_3319_, v___x_3326_);
v___y_3321_ = v___x_3328_;
goto v___jp_3320_;
}
}
else
{
return v_b_3319_;
}
v___jp_3320_:
{
size_t v___x_3322_; size_t v___x_3323_; 
v___x_3322_ = ((size_t)1ULL);
v___x_3323_ = lean_usize_add(v_i_3317_, v___x_3322_);
v_i_3317_ = v___x_3323_;
v_b_3319_ = v___y_3321_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1___boxed(lean_object* v_as_3329_, lean_object* v_i_3330_, lean_object* v_stop_3331_, lean_object* v_b_3332_){
_start:
{
size_t v_i_boxed_3333_; size_t v_stop_boxed_3334_; lean_object* v_res_3335_; 
v_i_boxed_3333_ = lean_unbox_usize(v_i_3330_);
lean_dec(v_i_3330_);
v_stop_boxed_3334_ = lean_unbox_usize(v_stop_3331_);
lean_dec(v_stop_3331_);
v_res_3335_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1(v_as_3329_, v_i_boxed_3333_, v_stop_boxed_3334_, v_b_3332_);
lean_dec_ref(v_as_3329_);
return v_res_3335_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_findModuleRefs(lean_object* v_text_3336_, lean_object* v_trees_3337_, uint8_t v_localVars_3338_, uint8_t v_allowSimultaneousBinderUse_3339_){
_start:
{
lean_object* v_refs_3341_; lean_object* v___x_3349_; lean_object* v___x_3350_; lean_object* v_refs_3351_; 
v___x_3349_ = l_Lean_Server_findReferences(v_text_3336_, v_trees_3337_);
v___x_3350_ = l_Lean_Server_combineIdents(v_trees_3337_, v___x_3349_);
lean_dec_ref(v___x_3349_);
v_refs_3351_ = l_Lean_Server_dedupReferences(v___x_3350_, v_allowSimultaneousBinderUse_3339_);
lean_dec_ref(v___x_3350_);
if (v_localVars_3338_ == 0)
{
lean_object* v___x_3352_; lean_object* v___x_3353_; lean_object* v___x_3354_; uint8_t v___x_3355_; 
v___x_3352_ = lean_unsigned_to_nat(0u);
v___x_3353_ = lean_array_get_size(v_refs_3351_);
v___x_3354_ = ((lean_object*)(l_Lean_Server_RefInfo_empty___closed__0));
v___x_3355_ = lean_nat_dec_lt(v___x_3352_, v___x_3353_);
if (v___x_3355_ == 0)
{
lean_dec_ref(v_refs_3351_);
v_refs_3341_ = v___x_3354_;
goto v___jp_3340_;
}
else
{
size_t v___x_3356_; size_t v___x_3357_; lean_object* v___x_3358_; 
v___x_3356_ = ((size_t)0ULL);
v___x_3357_ = lean_usize_of_nat(v___x_3353_);
v___x_3358_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__1(v_refs_3351_, v___x_3356_, v___x_3357_, v___x_3354_);
lean_dec_ref(v_refs_3351_);
v_refs_3341_ = v___x_3358_;
goto v___jp_3340_;
}
}
else
{
v_refs_3341_ = v_refs_3351_;
goto v___jp_3340_;
}
v___jp_3340_:
{
lean_object* v___x_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; uint8_t v___x_3345_; 
v___x_3342_ = lean_box(1);
v___x_3343_ = lean_unsigned_to_nat(0u);
v___x_3344_ = lean_array_get_size(v_refs_3341_);
v___x_3345_ = lean_nat_dec_lt(v___x_3343_, v___x_3344_);
if (v___x_3345_ == 0)
{
lean_dec_ref(v_refs_3341_);
return v___x_3342_;
}
else
{
size_t v___x_3346_; size_t v___x_3347_; lean_object* v___x_3348_; 
v___x_3346_ = ((size_t)0ULL);
v___x_3347_ = lean_usize_of_nat(v___x_3344_);
v___x_3348_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_findModuleRefs_spec__0(v_refs_3341_, v___x_3346_, v___x_3347_, v___x_3342_);
lean_dec_ref(v_refs_3341_);
return v___x_3348_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_findModuleRefs___boxed(lean_object* v_text_3359_, lean_object* v_trees_3360_, lean_object* v_localVars_3361_, lean_object* v_allowSimultaneousBinderUse_3362_){
_start:
{
uint8_t v_localVars_boxed_3363_; uint8_t v_allowSimultaneousBinderUse_boxed_3364_; lean_object* v_res_3365_; 
v_localVars_boxed_3363_ = lean_unbox(v_localVars_3361_);
v_allowSimultaneousBinderUse_boxed_3364_ = lean_unbox(v_allowSimultaneousBinderUse_3362_);
v_res_3365_ = l_Lean_Server_findModuleRefs(v_text_3359_, v_trees_3360_, v_localVars_boxed_3363_, v_allowSimultaneousBinderUse_boxed_3364_);
lean_dec_ref(v_trees_3360_);
return v_res_3365_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds(uint8_t v_a_3374_, uint8_t v_a_3375_){
_start:
{
switch(v_a_3374_)
{
case 0:
{
if (v_a_3375_ == 1)
{
uint8_t v___x_3376_; 
v___x_3376_ = 2;
return v___x_3376_;
}
else
{
return v_a_3375_;
}
}
case 1:
{
if (v_a_3375_ == 0)
{
uint8_t v___x_3377_; 
v___x_3377_ = 2;
return v___x_3377_;
}
else
{
return v_a_3375_;
}
}
default: 
{
return v_a_3374_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds___boxed(lean_object* v_a_3378_, lean_object* v_a_3379_){
_start:
{
uint8_t v_a_46__boxed_3380_; uint8_t v_a_47__boxed_3381_; uint8_t v_res_3382_; lean_object* v_r_3383_; 
v_a_46__boxed_3380_ = lean_unbox(v_a_3378_);
v_a_47__boxed_3381_ = lean_unbox(v_a_3379_);
v_res_3382_ = l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds(v_a_46__boxed_3380_, v_a_47__boxed_3381_);
v_r_3383_ = lean_box(v_res_3382_);
return v_r_3383_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(lean_object* v_upperBound_3384_, lean_object* v_identicalImports_3385_, lean_object* v_a_3386_, lean_object* v_b_3387_){
_start:
{
uint8_t v___x_3388_; 
v___x_3388_ = lean_nat_dec_lt(v_a_3386_, v_upperBound_3384_);
if (v___x_3388_ == 0)
{
lean_object* v___x_3389_; 
lean_dec(v_a_3386_);
v___x_3389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3389_, 0, v_b_3387_);
return v___x_3389_;
}
else
{
lean_object* v_module_3390_; lean_object* v_uri_3391_; uint8_t v_isAll_3392_; uint8_t v_isPrivate_3393_; uint8_t v_metaKind_3394_; lean_object* v___x_3395_; lean_object* v_module_3396_; lean_object* v_uri_3397_; uint8_t v_isAll_3398_; uint8_t v_isPrivate_3399_; uint8_t v_metaKind_3400_; lean_object* v___x_3402_; uint8_t v_isShared_3403_; uint8_t v_isSharedCheck_3420_; 
v_module_3390_ = lean_ctor_get(v_b_3387_, 0);
lean_inc(v_module_3390_);
v_uri_3391_ = lean_ctor_get(v_b_3387_, 1);
lean_inc_ref(v_uri_3391_);
v_isAll_3392_ = lean_ctor_get_uint8(v_b_3387_, sizeof(void*)*2);
v_isPrivate_3393_ = lean_ctor_get_uint8(v_b_3387_, sizeof(void*)*2 + 1);
v_metaKind_3394_ = lean_ctor_get_uint8(v_b_3387_, sizeof(void*)*2 + 2);
lean_dec_ref(v_b_3387_);
v___x_3395_ = lean_array_fget(v_identicalImports_3385_, v_a_3386_);
v_module_3396_ = lean_ctor_get(v___x_3395_, 0);
v_uri_3397_ = lean_ctor_get(v___x_3395_, 1);
v_isAll_3398_ = lean_ctor_get_uint8(v___x_3395_, sizeof(void*)*2);
v_isPrivate_3399_ = lean_ctor_get_uint8(v___x_3395_, sizeof(void*)*2 + 1);
v_metaKind_3400_ = lean_ctor_get_uint8(v___x_3395_, sizeof(void*)*2 + 2);
v_isSharedCheck_3420_ = !lean_is_exclusive(v___x_3395_);
if (v_isSharedCheck_3420_ == 0)
{
v___x_3402_ = v___x_3395_;
v_isShared_3403_ = v_isSharedCheck_3420_;
goto v_resetjp_3401_;
}
else
{
lean_inc(v_uri_3397_);
lean_inc(v_module_3396_);
lean_dec(v___x_3395_);
v___x_3402_ = lean_box(0);
v_isShared_3403_ = v_isSharedCheck_3420_;
goto v_resetjp_3401_;
}
v_resetjp_3401_:
{
uint8_t v___y_3405_; uint8_t v___y_3406_; uint8_t v___y_3415_; uint8_t v___x_3416_; 
v___x_3416_ = lean_name_eq(v_module_3390_, v_module_3396_);
lean_dec(v_module_3396_);
if (v___x_3416_ == 0)
{
lean_object* v___x_3417_; 
lean_del_object(v___x_3402_);
lean_dec_ref(v_uri_3397_);
lean_dec_ref(v_uri_3391_);
lean_dec(v_module_3390_);
lean_dec(v_a_3386_);
v___x_3417_ = lean_box(0);
return v___x_3417_;
}
else
{
uint8_t v___x_3418_; 
v___x_3418_ = lean_string_dec_eq(v_uri_3391_, v_uri_3397_);
lean_dec_ref(v_uri_3397_);
if (v___x_3418_ == 0)
{
lean_object* v___x_3419_; 
lean_del_object(v___x_3402_);
lean_dec_ref(v_uri_3391_);
lean_dec(v_module_3390_);
lean_dec(v_a_3386_);
v___x_3419_ = lean_box(0);
return v___x_3419_;
}
else
{
if (v_isAll_3392_ == 0)
{
v___y_3415_ = v_isAll_3398_;
goto v___jp_3414_;
}
else
{
v___y_3415_ = v___x_3388_;
goto v___jp_3414_;
}
}
}
v___jp_3404_:
{
uint8_t v___x_3407_; lean_object* v___x_3409_; 
v___x_3407_ = l___private_Lean_Server_References_0__Lean_Server_ModuleImport_collapseIdenticalImports_x3f_collapseMetaKinds(v_metaKind_3394_, v_metaKind_3400_);
if (v_isShared_3403_ == 0)
{
lean_ctor_set(v___x_3402_, 1, v_uri_3391_);
lean_ctor_set(v___x_3402_, 0, v_module_3390_);
v___x_3409_ = v___x_3402_;
goto v_reusejp_3408_;
}
else
{
lean_object* v_reuseFailAlloc_3413_; 
v_reuseFailAlloc_3413_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_3413_, 0, v_module_3390_);
lean_ctor_set(v_reuseFailAlloc_3413_, 1, v_uri_3391_);
v___x_3409_ = v_reuseFailAlloc_3413_;
goto v_reusejp_3408_;
}
v_reusejp_3408_:
{
lean_object* v___x_3410_; lean_object* v___x_3411_; 
lean_ctor_set_uint8(v___x_3409_, sizeof(void*)*2, v___y_3405_);
lean_ctor_set_uint8(v___x_3409_, sizeof(void*)*2 + 1, v___y_3406_);
lean_ctor_set_uint8(v___x_3409_, sizeof(void*)*2 + 2, v___x_3407_);
v___x_3410_ = lean_unsigned_to_nat(1u);
v___x_3411_ = lean_nat_add(v_a_3386_, v___x_3410_);
lean_dec(v_a_3386_);
v_a_3386_ = v___x_3411_;
v_b_3387_ = v___x_3409_;
goto _start;
}
}
v___jp_3414_:
{
if (v_isPrivate_3393_ == 0)
{
v___y_3405_ = v___y_3415_;
v___y_3406_ = v_isPrivate_3393_;
goto v___jp_3404_;
}
else
{
v___y_3405_ = v___y_3415_;
v___y_3406_ = v_isPrivate_3399_;
goto v___jp_3404_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg___boxed(lean_object* v_upperBound_3421_, lean_object* v_identicalImports_3422_, lean_object* v_a_3423_, lean_object* v_b_3424_){
_start:
{
lean_object* v_res_3425_; 
v_res_3425_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(v_upperBound_3421_, v_identicalImports_3422_, v_a_3423_, v_b_3424_);
lean_dec_ref(v_identicalImports_3422_);
lean_dec(v_upperBound_3421_);
return v_res_3425_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f(lean_object* v_identicalImports_3426_){
_start:
{
lean_object* v___x_3427_; lean_object* v___x_3428_; uint8_t v___x_3429_; 
v___x_3427_ = lean_unsigned_to_nat(0u);
v___x_3428_ = lean_array_get_size(v_identicalImports_3426_);
v___x_3429_ = lean_nat_dec_lt(v___x_3427_, v___x_3428_);
if (v___x_3429_ == 0)
{
lean_object* v___x_3430_; 
v___x_3430_ = lean_box(0);
return v___x_3430_;
}
else
{
lean_object* v___x_3431_; lean_object* v___x_3432_; lean_object* v___x_3433_; 
v___x_3431_ = lean_unsigned_to_nat(1u);
v___x_3432_ = lean_array_fget_borrowed(v_identicalImports_3426_, v___x_3427_);
lean_inc(v___x_3432_);
v___x_3433_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(v___x_3428_, v_identicalImports_3426_, v___x_3431_, v___x_3432_);
return v___x_3433_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f___boxed(lean_object* v_identicalImports_3434_){
_start:
{
lean_object* v_res_3435_; 
v_res_3435_ = l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f(v_identicalImports_3434_);
lean_dec_ref(v_identicalImports_3434_);
return v_res_3435_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0(lean_object* v_upperBound_3436_, lean_object* v_identicalImports_3437_, lean_object* v_inst_3438_, lean_object* v_R_3439_, lean_object* v_a_3440_, lean_object* v_b_3441_, lean_object* v_c_3442_){
_start:
{
lean_object* v___x_3443_; 
v___x_3443_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___redArg(v_upperBound_3436_, v_identicalImports_3437_, v_a_3440_, v_b_3441_);
return v___x_3443_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0___boxed(lean_object* v_upperBound_3444_, lean_object* v_identicalImports_3445_, lean_object* v_inst_3446_, lean_object* v_R_3447_, lean_object* v_a_3448_, lean_object* v_b_3449_, lean_object* v_c_3450_){
_start:
{
lean_object* v_res_3451_; 
v_res_3451_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_ModuleImport_collapseIdenticalImports_x3f_spec__0(v_upperBound_3444_, v_identicalImports_3445_, v_inst_3446_, v_R_3447_, v_a_3448_, v_b_3449_, v_c_3450_);
lean_dec_ref(v_identicalImports_3445_);
lean_dec(v_upperBound_3444_);
return v_res_3451_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___lam__0(lean_object* v_x_3458_){
_start:
{
lean_object* v_module_3459_; 
v_module_3459_ = lean_ctor_get(v_x_3458_, 0);
lean_inc(v_module_3459_);
return v_module_3459_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___lam__0___boxed(lean_object* v_x_3460_){
_start:
{
lean_object* v_res_3461_; 
v_res_3461_ = l_Lean_Server_DirectImports_convertImportInfos___lam__0(v_x_3460_);
lean_dec_ref(v_x_3460_);
return v_res_3461_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4(lean_object* v_x_3462_, lean_object* v_x_3463_){
_start:
{
if (lean_obj_tag(v_x_3463_) == 0)
{
return v_x_3462_;
}
else
{
lean_object* v_key_3464_; lean_object* v_value_3465_; lean_object* v_tail_3466_; lean_object* v___x_3467_; lean_object* v___x_3468_; 
v_key_3464_ = lean_ctor_get(v_x_3463_, 0);
v_value_3465_ = lean_ctor_get(v_x_3463_, 1);
v_tail_3466_ = lean_ctor_get(v_x_3463_, 2);
lean_inc(v_value_3465_);
lean_inc(v_key_3464_);
v___x_3467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3467_, 0, v_key_3464_);
lean_ctor_set(v___x_3467_, 1, v_value_3465_);
v___x_3468_ = lean_array_push(v_x_3462_, v___x_3467_);
v_x_3462_ = v___x_3468_;
v_x_3463_ = v_tail_3466_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4___boxed(lean_object* v_x_3470_, lean_object* v_x_3471_){
_start:
{
lean_object* v_res_3472_; 
v_res_3472_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4(v_x_3470_, v_x_3471_);
lean_dec(v_x_3471_);
return v_res_3472_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5(lean_object* v_as_3473_, size_t v_i_3474_, size_t v_stop_3475_, lean_object* v_b_3476_){
_start:
{
uint8_t v___x_3477_; 
v___x_3477_ = lean_usize_dec_eq(v_i_3474_, v_stop_3475_);
if (v___x_3477_ == 0)
{
lean_object* v___x_3478_; lean_object* v___x_3479_; size_t v___x_3480_; size_t v___x_3481_; 
v___x_3478_ = lean_array_uget_borrowed(v_as_3473_, v_i_3474_);
v___x_3479_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Server_DirectImports_convertImportInfos_spec__4(v_b_3476_, v___x_3478_);
v___x_3480_ = ((size_t)1ULL);
v___x_3481_ = lean_usize_add(v_i_3474_, v___x_3480_);
v_i_3474_ = v___x_3481_;
v_b_3476_ = v___x_3479_;
goto _start;
}
else
{
return v_b_3476_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5___boxed(lean_object* v_as_3483_, lean_object* v_i_3484_, lean_object* v_stop_3485_, lean_object* v_b_3486_){
_start:
{
size_t v_i_boxed_3487_; size_t v_stop_boxed_3488_; lean_object* v_res_3489_; 
v_i_boxed_3487_ = lean_unbox_usize(v_i_3484_);
lean_dec(v_i_3484_);
v_stop_boxed_3488_ = lean_unbox_usize(v_stop_3485_);
lean_dec(v_stop_3485_);
v_res_3489_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5(v_as_3483_, v_i_boxed_3487_, v_stop_boxed_3488_, v_b_3486_);
lean_dec_ref(v_as_3483_);
return v_res_3489_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(lean_object* v_as_3490_, size_t v_i_3491_, size_t v_stop_3492_, lean_object* v_b_3493_){
_start:
{
lean_object* v_a_3496_; uint8_t v___x_3500_; 
v___x_3500_ = lean_usize_dec_eq(v_i_3491_, v_stop_3492_);
if (v___x_3500_ == 0)
{
lean_object* v___x_3501_; lean_object* v_module_3502_; uint8_t v_isPrivate_3503_; uint8_t v_isAll_3504_; uint8_t v_isMeta_3505_; lean_object* v_module_3506_; lean_object* v___x_3507_; 
v___x_3501_ = lean_array_uget_borrowed(v_as_3490_, v_i_3491_);
v_module_3502_ = lean_ctor_get(v___x_3501_, 0);
v_isPrivate_3503_ = lean_ctor_get_uint8(v___x_3501_, sizeof(void*)*1);
v_isAll_3504_ = lean_ctor_get_uint8(v___x_3501_, sizeof(void*)*1 + 1);
v_isMeta_3505_ = lean_ctor_get_uint8(v___x_3501_, sizeof(void*)*1 + 2);
lean_inc_ref(v_module_3502_);
v_module_3506_ = l_String_toName(v_module_3502_);
lean_inc(v_module_3506_);
v___x_3507_ = l_Lean_Server_documentUriFromModule_x3f(v_module_3506_);
if (lean_obj_tag(v___x_3507_) == 0)
{
lean_object* v_a_3508_; 
v_a_3508_ = lean_ctor_get(v___x_3507_, 0);
lean_inc(v_a_3508_);
lean_dec_ref_known(v___x_3507_, 1);
if (lean_obj_tag(v_a_3508_) == 1)
{
lean_object* v_val_3509_; uint8_t v___y_3511_; 
v_val_3509_ = lean_ctor_get(v_a_3508_, 0);
lean_inc(v_val_3509_);
lean_dec_ref_known(v_a_3508_, 1);
if (v_isMeta_3505_ == 0)
{
uint8_t v___x_3514_; 
v___x_3514_ = 0;
v___y_3511_ = v___x_3514_;
goto v___jp_3510_;
}
else
{
uint8_t v___x_3515_; 
v___x_3515_ = 1;
v___y_3511_ = v___x_3515_;
goto v___jp_3510_;
}
v___jp_3510_:
{
lean_object* v___x_3512_; lean_object* v___x_3513_; 
v___x_3512_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_3512_, 0, v_module_3506_);
lean_ctor_set(v___x_3512_, 1, v_val_3509_);
lean_ctor_set_uint8(v___x_3512_, sizeof(void*)*2, v_isAll_3504_);
lean_ctor_set_uint8(v___x_3512_, sizeof(void*)*2 + 1, v_isPrivate_3503_);
lean_ctor_set_uint8(v___x_3512_, sizeof(void*)*2 + 2, v___y_3511_);
v___x_3513_ = lean_array_push(v_b_3493_, v___x_3512_);
v_a_3496_ = v___x_3513_;
goto v___jp_3495_;
}
}
else
{
lean_dec(v_a_3508_);
lean_dec(v_module_3506_);
v_a_3496_ = v_b_3493_;
goto v___jp_3495_;
}
}
else
{
lean_object* v_a_3516_; lean_object* v___x_3518_; uint8_t v_isShared_3519_; uint8_t v_isSharedCheck_3523_; 
lean_dec(v_module_3506_);
lean_dec_ref(v_b_3493_);
v_a_3516_ = lean_ctor_get(v___x_3507_, 0);
v_isSharedCheck_3523_ = !lean_is_exclusive(v___x_3507_);
if (v_isSharedCheck_3523_ == 0)
{
v___x_3518_ = v___x_3507_;
v_isShared_3519_ = v_isSharedCheck_3523_;
goto v_resetjp_3517_;
}
else
{
lean_inc(v_a_3516_);
lean_dec(v___x_3507_);
v___x_3518_ = lean_box(0);
v_isShared_3519_ = v_isSharedCheck_3523_;
goto v_resetjp_3517_;
}
v_resetjp_3517_:
{
lean_object* v___x_3521_; 
if (v_isShared_3519_ == 0)
{
v___x_3521_ = v___x_3518_;
goto v_reusejp_3520_;
}
else
{
lean_object* v_reuseFailAlloc_3522_; 
v_reuseFailAlloc_3522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3522_, 0, v_a_3516_);
v___x_3521_ = v_reuseFailAlloc_3522_;
goto v_reusejp_3520_;
}
v_reusejp_3520_:
{
return v___x_3521_;
}
}
}
}
else
{
lean_object* v___x_3524_; 
v___x_3524_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3524_, 0, v_b_3493_);
return v___x_3524_;
}
v___jp_3495_:
{
size_t v___x_3497_; size_t v___x_3498_; 
v___x_3497_ = ((size_t)1ULL);
v___x_3498_ = lean_usize_add(v_i_3491_, v___x_3497_);
v_i_3491_ = v___x_3498_;
v_b_3493_ = v_a_3496_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0___boxed(lean_object* v_as_3525_, lean_object* v_i_3526_, lean_object* v_stop_3527_, lean_object* v_b_3528_, lean_object* v___y_3529_){
_start:
{
size_t v_i_boxed_3530_; size_t v_stop_boxed_3531_; lean_object* v_res_3532_; 
v_i_boxed_3530_ = lean_unbox_usize(v_i_3526_);
lean_dec(v_i_3526_);
v_stop_boxed_3531_ = lean_unbox_usize(v_stop_3527_);
lean_dec(v_stop_3527_);
v_res_3532_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(v_as_3525_, v_i_boxed_3530_, v_stop_boxed_3531_, v_b_3528_);
lean_dec_ref(v_as_3525_);
return v_res_3532_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0(lean_object* v_as_3533_, lean_object* v_start_3534_, lean_object* v_stop_3535_){
_start:
{
lean_object* v___x_3537_; uint8_t v___x_3538_; 
v___x_3537_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__0));
v___x_3538_ = lean_nat_dec_lt(v_start_3534_, v_stop_3535_);
if (v___x_3538_ == 0)
{
lean_object* v___x_3539_; 
v___x_3539_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3539_, 0, v___x_3537_);
return v___x_3539_;
}
else
{
lean_object* v___x_3540_; uint8_t v___x_3541_; 
v___x_3540_ = lean_array_get_size(v_as_3533_);
v___x_3541_ = lean_nat_dec_le(v_stop_3535_, v___x_3540_);
if (v___x_3541_ == 0)
{
uint8_t v___x_3542_; 
v___x_3542_ = lean_nat_dec_lt(v_start_3534_, v___x_3540_);
if (v___x_3542_ == 0)
{
lean_object* v___x_3543_; 
v___x_3543_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3543_, 0, v___x_3537_);
return v___x_3543_;
}
else
{
size_t v___x_3544_; size_t v___x_3545_; lean_object* v___x_3546_; 
v___x_3544_ = lean_usize_of_nat(v_start_3534_);
v___x_3545_ = lean_usize_of_nat(v___x_3540_);
v___x_3546_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(v_as_3533_, v___x_3544_, v___x_3545_, v___x_3537_);
return v___x_3546_;
}
}
else
{
size_t v___x_3547_; size_t v___x_3548_; lean_object* v___x_3549_; 
v___x_3547_ = lean_usize_of_nat(v_start_3534_);
v___x_3548_ = lean_usize_of_nat(v_stop_3535_);
v___x_3549_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0_spec__0(v_as_3533_, v___x_3547_, v___x_3548_, v___x_3537_);
return v___x_3549_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0___boxed(lean_object* v_as_3550_, lean_object* v_start_3551_, lean_object* v_stop_3552_, lean_object* v___y_3553_){
_start:
{
lean_object* v_res_3554_; 
v_res_3554_ = l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0(v_as_3550_, v_start_3551_, v_stop_3552_);
lean_dec(v_stop_3552_);
lean_dec(v_start_3551_);
lean_dec_ref(v_as_3550_);
return v_res_3554_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(lean_object* v_k_3555_, lean_object* v_v_3556_, lean_object* v_t_3557_){
_start:
{
if (lean_obj_tag(v_t_3557_) == 0)
{
lean_object* v_size_3558_; lean_object* v_k_3559_; lean_object* v_v_3560_; lean_object* v_l_3561_; lean_object* v_r_3562_; lean_object* v___x_3564_; uint8_t v_isShared_3565_; uint8_t v_isSharedCheck_3842_; 
v_size_3558_ = lean_ctor_get(v_t_3557_, 0);
v_k_3559_ = lean_ctor_get(v_t_3557_, 1);
v_v_3560_ = lean_ctor_get(v_t_3557_, 2);
v_l_3561_ = lean_ctor_get(v_t_3557_, 3);
v_r_3562_ = lean_ctor_get(v_t_3557_, 4);
v_isSharedCheck_3842_ = !lean_is_exclusive(v_t_3557_);
if (v_isSharedCheck_3842_ == 0)
{
v___x_3564_ = v_t_3557_;
v_isShared_3565_ = v_isSharedCheck_3842_;
goto v_resetjp_3563_;
}
else
{
lean_inc(v_r_3562_);
lean_inc(v_l_3561_);
lean_inc(v_v_3560_);
lean_inc(v_k_3559_);
lean_inc(v_size_3558_);
lean_dec(v_t_3557_);
v___x_3564_ = lean_box(0);
v_isShared_3565_ = v_isSharedCheck_3842_;
goto v_resetjp_3563_;
}
v_resetjp_3563_:
{
uint8_t v___x_3566_; 
v___x_3566_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_3555_, v_k_3559_);
switch(v___x_3566_)
{
case 0:
{
lean_object* v_impl_3567_; lean_object* v___x_3568_; 
lean_dec(v_size_3558_);
v_impl_3567_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_3555_, v_v_3556_, v_l_3561_);
v___x_3568_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_3562_) == 0)
{
lean_object* v_size_3569_; lean_object* v_size_3570_; lean_object* v_k_3571_; lean_object* v_v_3572_; lean_object* v_l_3573_; lean_object* v_r_3574_; lean_object* v___x_3575_; lean_object* v___x_3576_; uint8_t v___x_3577_; 
v_size_3569_ = lean_ctor_get(v_r_3562_, 0);
v_size_3570_ = lean_ctor_get(v_impl_3567_, 0);
v_k_3571_ = lean_ctor_get(v_impl_3567_, 1);
v_v_3572_ = lean_ctor_get(v_impl_3567_, 2);
v_l_3573_ = lean_ctor_get(v_impl_3567_, 3);
v_r_3574_ = lean_ctor_get(v_impl_3567_, 4);
lean_inc(v_r_3574_);
v___x_3575_ = lean_unsigned_to_nat(3u);
v___x_3576_ = lean_nat_mul(v___x_3575_, v_size_3569_);
v___x_3577_ = lean_nat_dec_lt(v___x_3576_, v_size_3570_);
lean_dec(v___x_3576_);
if (v___x_3577_ == 0)
{
lean_object* v___x_3578_; lean_object* v___x_3579_; lean_object* v___x_3581_; 
lean_dec(v_r_3574_);
v___x_3578_ = lean_nat_add(v___x_3568_, v_size_3570_);
v___x_3579_ = lean_nat_add(v___x_3578_, v_size_3569_);
lean_dec(v___x_3578_);
if (v_isShared_3565_ == 0)
{
lean_ctor_set(v___x_3564_, 3, v_impl_3567_);
lean_ctor_set(v___x_3564_, 0, v___x_3579_);
v___x_3581_ = v___x_3564_;
goto v_reusejp_3580_;
}
else
{
lean_object* v_reuseFailAlloc_3582_; 
v_reuseFailAlloc_3582_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3582_, 0, v___x_3579_);
lean_ctor_set(v_reuseFailAlloc_3582_, 1, v_k_3559_);
lean_ctor_set(v_reuseFailAlloc_3582_, 2, v_v_3560_);
lean_ctor_set(v_reuseFailAlloc_3582_, 3, v_impl_3567_);
lean_ctor_set(v_reuseFailAlloc_3582_, 4, v_r_3562_);
v___x_3581_ = v_reuseFailAlloc_3582_;
goto v_reusejp_3580_;
}
v_reusejp_3580_:
{
return v___x_3581_;
}
}
else
{
lean_object* v___x_3584_; uint8_t v_isShared_3585_; uint8_t v_isSharedCheck_3648_; 
lean_inc(v_l_3573_);
lean_inc(v_v_3572_);
lean_inc(v_k_3571_);
lean_inc(v_size_3570_);
v_isSharedCheck_3648_ = !lean_is_exclusive(v_impl_3567_);
if (v_isSharedCheck_3648_ == 0)
{
lean_object* v_unused_3649_; lean_object* v_unused_3650_; lean_object* v_unused_3651_; lean_object* v_unused_3652_; lean_object* v_unused_3653_; 
v_unused_3649_ = lean_ctor_get(v_impl_3567_, 4);
lean_dec(v_unused_3649_);
v_unused_3650_ = lean_ctor_get(v_impl_3567_, 3);
lean_dec(v_unused_3650_);
v_unused_3651_ = lean_ctor_get(v_impl_3567_, 2);
lean_dec(v_unused_3651_);
v_unused_3652_ = lean_ctor_get(v_impl_3567_, 1);
lean_dec(v_unused_3652_);
v_unused_3653_ = lean_ctor_get(v_impl_3567_, 0);
lean_dec(v_unused_3653_);
v___x_3584_ = v_impl_3567_;
v_isShared_3585_ = v_isSharedCheck_3648_;
goto v_resetjp_3583_;
}
else
{
lean_dec(v_impl_3567_);
v___x_3584_ = lean_box(0);
v_isShared_3585_ = v_isSharedCheck_3648_;
goto v_resetjp_3583_;
}
v_resetjp_3583_:
{
lean_object* v_size_3586_; lean_object* v_size_3587_; lean_object* v_k_3588_; lean_object* v_v_3589_; lean_object* v_l_3590_; lean_object* v_r_3591_; lean_object* v___x_3592_; lean_object* v___x_3593_; uint8_t v___x_3594_; 
v_size_3586_ = lean_ctor_get(v_l_3573_, 0);
v_size_3587_ = lean_ctor_get(v_r_3574_, 0);
v_k_3588_ = lean_ctor_get(v_r_3574_, 1);
v_v_3589_ = lean_ctor_get(v_r_3574_, 2);
v_l_3590_ = lean_ctor_get(v_r_3574_, 3);
v_r_3591_ = lean_ctor_get(v_r_3574_, 4);
v___x_3592_ = lean_unsigned_to_nat(2u);
v___x_3593_ = lean_nat_mul(v___x_3592_, v_size_3586_);
v___x_3594_ = lean_nat_dec_lt(v_size_3587_, v___x_3593_);
lean_dec(v___x_3593_);
if (v___x_3594_ == 0)
{
lean_object* v___x_3596_; uint8_t v_isShared_3597_; uint8_t v_isSharedCheck_3623_; 
lean_inc(v_r_3591_);
lean_inc(v_l_3590_);
lean_inc(v_v_3589_);
lean_inc(v_k_3588_);
v_isSharedCheck_3623_ = !lean_is_exclusive(v_r_3574_);
if (v_isSharedCheck_3623_ == 0)
{
lean_object* v_unused_3624_; lean_object* v_unused_3625_; lean_object* v_unused_3626_; lean_object* v_unused_3627_; lean_object* v_unused_3628_; 
v_unused_3624_ = lean_ctor_get(v_r_3574_, 4);
lean_dec(v_unused_3624_);
v_unused_3625_ = lean_ctor_get(v_r_3574_, 3);
lean_dec(v_unused_3625_);
v_unused_3626_ = lean_ctor_get(v_r_3574_, 2);
lean_dec(v_unused_3626_);
v_unused_3627_ = lean_ctor_get(v_r_3574_, 1);
lean_dec(v_unused_3627_);
v_unused_3628_ = lean_ctor_get(v_r_3574_, 0);
lean_dec(v_unused_3628_);
v___x_3596_ = v_r_3574_;
v_isShared_3597_ = v_isSharedCheck_3623_;
goto v_resetjp_3595_;
}
else
{
lean_dec(v_r_3574_);
v___x_3596_ = lean_box(0);
v_isShared_3597_ = v_isSharedCheck_3623_;
goto v_resetjp_3595_;
}
v_resetjp_3595_:
{
lean_object* v___x_3598_; lean_object* v___x_3599_; lean_object* v___y_3601_; lean_object* v___y_3602_; lean_object* v___y_3603_; lean_object* v___x_3611_; lean_object* v___y_3613_; 
v___x_3598_ = lean_nat_add(v___x_3568_, v_size_3570_);
lean_dec(v_size_3570_);
v___x_3599_ = lean_nat_add(v___x_3598_, v_size_3569_);
lean_dec(v___x_3598_);
v___x_3611_ = lean_nat_add(v___x_3568_, v_size_3586_);
if (lean_obj_tag(v_l_3590_) == 0)
{
lean_object* v_size_3621_; 
v_size_3621_ = lean_ctor_get(v_l_3590_, 0);
lean_inc(v_size_3621_);
v___y_3613_ = v_size_3621_;
goto v___jp_3612_;
}
else
{
lean_object* v___x_3622_; 
v___x_3622_ = lean_unsigned_to_nat(0u);
v___y_3613_ = v___x_3622_;
goto v___jp_3612_;
}
v___jp_3600_:
{
lean_object* v___x_3604_; lean_object* v___x_3606_; 
v___x_3604_ = lean_nat_add(v___y_3602_, v___y_3603_);
lean_dec(v___y_3603_);
lean_dec(v___y_3602_);
if (v_isShared_3597_ == 0)
{
lean_ctor_set(v___x_3596_, 4, v_r_3562_);
lean_ctor_set(v___x_3596_, 3, v_r_3591_);
lean_ctor_set(v___x_3596_, 2, v_v_3560_);
lean_ctor_set(v___x_3596_, 1, v_k_3559_);
lean_ctor_set(v___x_3596_, 0, v___x_3604_);
v___x_3606_ = v___x_3596_;
goto v_reusejp_3605_;
}
else
{
lean_object* v_reuseFailAlloc_3610_; 
v_reuseFailAlloc_3610_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3610_, 0, v___x_3604_);
lean_ctor_set(v_reuseFailAlloc_3610_, 1, v_k_3559_);
lean_ctor_set(v_reuseFailAlloc_3610_, 2, v_v_3560_);
lean_ctor_set(v_reuseFailAlloc_3610_, 3, v_r_3591_);
lean_ctor_set(v_reuseFailAlloc_3610_, 4, v_r_3562_);
v___x_3606_ = v_reuseFailAlloc_3610_;
goto v_reusejp_3605_;
}
v_reusejp_3605_:
{
lean_object* v___x_3608_; 
if (v_isShared_3585_ == 0)
{
lean_ctor_set(v___x_3584_, 4, v___x_3606_);
lean_ctor_set(v___x_3584_, 3, v___y_3601_);
lean_ctor_set(v___x_3584_, 2, v_v_3589_);
lean_ctor_set(v___x_3584_, 1, v_k_3588_);
lean_ctor_set(v___x_3584_, 0, v___x_3599_);
v___x_3608_ = v___x_3584_;
goto v_reusejp_3607_;
}
else
{
lean_object* v_reuseFailAlloc_3609_; 
v_reuseFailAlloc_3609_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3609_, 0, v___x_3599_);
lean_ctor_set(v_reuseFailAlloc_3609_, 1, v_k_3588_);
lean_ctor_set(v_reuseFailAlloc_3609_, 2, v_v_3589_);
lean_ctor_set(v_reuseFailAlloc_3609_, 3, v___y_3601_);
lean_ctor_set(v_reuseFailAlloc_3609_, 4, v___x_3606_);
v___x_3608_ = v_reuseFailAlloc_3609_;
goto v_reusejp_3607_;
}
v_reusejp_3607_:
{
return v___x_3608_;
}
}
}
v___jp_3612_:
{
lean_object* v___x_3614_; lean_object* v___x_3616_; 
v___x_3614_ = lean_nat_add(v___x_3611_, v___y_3613_);
lean_dec(v___y_3613_);
lean_dec(v___x_3611_);
if (v_isShared_3565_ == 0)
{
lean_ctor_set(v___x_3564_, 4, v_l_3590_);
lean_ctor_set(v___x_3564_, 3, v_l_3573_);
lean_ctor_set(v___x_3564_, 2, v_v_3572_);
lean_ctor_set(v___x_3564_, 1, v_k_3571_);
lean_ctor_set(v___x_3564_, 0, v___x_3614_);
v___x_3616_ = v___x_3564_;
goto v_reusejp_3615_;
}
else
{
lean_object* v_reuseFailAlloc_3620_; 
v_reuseFailAlloc_3620_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3620_, 0, v___x_3614_);
lean_ctor_set(v_reuseFailAlloc_3620_, 1, v_k_3571_);
lean_ctor_set(v_reuseFailAlloc_3620_, 2, v_v_3572_);
lean_ctor_set(v_reuseFailAlloc_3620_, 3, v_l_3573_);
lean_ctor_set(v_reuseFailAlloc_3620_, 4, v_l_3590_);
v___x_3616_ = v_reuseFailAlloc_3620_;
goto v_reusejp_3615_;
}
v_reusejp_3615_:
{
lean_object* v___x_3617_; 
v___x_3617_ = lean_nat_add(v___x_3568_, v_size_3569_);
if (lean_obj_tag(v_r_3591_) == 0)
{
lean_object* v_size_3618_; 
v_size_3618_ = lean_ctor_get(v_r_3591_, 0);
lean_inc(v_size_3618_);
v___y_3601_ = v___x_3616_;
v___y_3602_ = v___x_3617_;
v___y_3603_ = v_size_3618_;
goto v___jp_3600_;
}
else
{
lean_object* v___x_3619_; 
v___x_3619_ = lean_unsigned_to_nat(0u);
v___y_3601_ = v___x_3616_;
v___y_3602_ = v___x_3617_;
v___y_3603_ = v___x_3619_;
goto v___jp_3600_;
}
}
}
}
}
else
{
lean_object* v___x_3629_; lean_object* v___x_3630_; lean_object* v___x_3631_; lean_object* v___x_3632_; lean_object* v___x_3634_; 
lean_del_object(v___x_3564_);
v___x_3629_ = lean_nat_add(v___x_3568_, v_size_3570_);
lean_dec(v_size_3570_);
v___x_3630_ = lean_nat_add(v___x_3629_, v_size_3569_);
lean_dec(v___x_3629_);
v___x_3631_ = lean_nat_add(v___x_3568_, v_size_3569_);
v___x_3632_ = lean_nat_add(v___x_3631_, v_size_3587_);
lean_dec(v___x_3631_);
lean_inc_ref(v_r_3562_);
if (v_isShared_3585_ == 0)
{
lean_ctor_set(v___x_3584_, 4, v_r_3562_);
lean_ctor_set(v___x_3584_, 3, v_r_3574_);
lean_ctor_set(v___x_3584_, 2, v_v_3560_);
lean_ctor_set(v___x_3584_, 1, v_k_3559_);
lean_ctor_set(v___x_3584_, 0, v___x_3632_);
v___x_3634_ = v___x_3584_;
goto v_reusejp_3633_;
}
else
{
lean_object* v_reuseFailAlloc_3647_; 
v_reuseFailAlloc_3647_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3647_, 0, v___x_3632_);
lean_ctor_set(v_reuseFailAlloc_3647_, 1, v_k_3559_);
lean_ctor_set(v_reuseFailAlloc_3647_, 2, v_v_3560_);
lean_ctor_set(v_reuseFailAlloc_3647_, 3, v_r_3574_);
lean_ctor_set(v_reuseFailAlloc_3647_, 4, v_r_3562_);
v___x_3634_ = v_reuseFailAlloc_3647_;
goto v_reusejp_3633_;
}
v_reusejp_3633_:
{
lean_object* v___x_3636_; uint8_t v_isShared_3637_; uint8_t v_isSharedCheck_3641_; 
v_isSharedCheck_3641_ = !lean_is_exclusive(v_r_3562_);
if (v_isSharedCheck_3641_ == 0)
{
lean_object* v_unused_3642_; lean_object* v_unused_3643_; lean_object* v_unused_3644_; lean_object* v_unused_3645_; lean_object* v_unused_3646_; 
v_unused_3642_ = lean_ctor_get(v_r_3562_, 4);
lean_dec(v_unused_3642_);
v_unused_3643_ = lean_ctor_get(v_r_3562_, 3);
lean_dec(v_unused_3643_);
v_unused_3644_ = lean_ctor_get(v_r_3562_, 2);
lean_dec(v_unused_3644_);
v_unused_3645_ = lean_ctor_get(v_r_3562_, 1);
lean_dec(v_unused_3645_);
v_unused_3646_ = lean_ctor_get(v_r_3562_, 0);
lean_dec(v_unused_3646_);
v___x_3636_ = v_r_3562_;
v_isShared_3637_ = v_isSharedCheck_3641_;
goto v_resetjp_3635_;
}
else
{
lean_dec(v_r_3562_);
v___x_3636_ = lean_box(0);
v_isShared_3637_ = v_isSharedCheck_3641_;
goto v_resetjp_3635_;
}
v_resetjp_3635_:
{
lean_object* v___x_3639_; 
if (v_isShared_3637_ == 0)
{
lean_ctor_set(v___x_3636_, 4, v___x_3634_);
lean_ctor_set(v___x_3636_, 3, v_l_3573_);
lean_ctor_set(v___x_3636_, 2, v_v_3572_);
lean_ctor_set(v___x_3636_, 1, v_k_3571_);
lean_ctor_set(v___x_3636_, 0, v___x_3630_);
v___x_3639_ = v___x_3636_;
goto v_reusejp_3638_;
}
else
{
lean_object* v_reuseFailAlloc_3640_; 
v_reuseFailAlloc_3640_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3640_, 0, v___x_3630_);
lean_ctor_set(v_reuseFailAlloc_3640_, 1, v_k_3571_);
lean_ctor_set(v_reuseFailAlloc_3640_, 2, v_v_3572_);
lean_ctor_set(v_reuseFailAlloc_3640_, 3, v_l_3573_);
lean_ctor_set(v_reuseFailAlloc_3640_, 4, v___x_3634_);
v___x_3639_ = v_reuseFailAlloc_3640_;
goto v_reusejp_3638_;
}
v_reusejp_3638_:
{
return v___x_3639_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_3654_; 
v_l_3654_ = lean_ctor_get(v_impl_3567_, 3);
if (lean_obj_tag(v_l_3654_) == 0)
{
lean_object* v_r_3655_; lean_object* v_k_3656_; lean_object* v_v_3657_; lean_object* v___x_3659_; uint8_t v_isShared_3660_; uint8_t v_isSharedCheck_3668_; 
lean_inc_ref(v_l_3654_);
v_r_3655_ = lean_ctor_get(v_impl_3567_, 4);
v_k_3656_ = lean_ctor_get(v_impl_3567_, 1);
v_v_3657_ = lean_ctor_get(v_impl_3567_, 2);
v_isSharedCheck_3668_ = !lean_is_exclusive(v_impl_3567_);
if (v_isSharedCheck_3668_ == 0)
{
lean_object* v_unused_3669_; lean_object* v_unused_3670_; 
v_unused_3669_ = lean_ctor_get(v_impl_3567_, 3);
lean_dec(v_unused_3669_);
v_unused_3670_ = lean_ctor_get(v_impl_3567_, 0);
lean_dec(v_unused_3670_);
v___x_3659_ = v_impl_3567_;
v_isShared_3660_ = v_isSharedCheck_3668_;
goto v_resetjp_3658_;
}
else
{
lean_inc(v_r_3655_);
lean_inc(v_v_3657_);
lean_inc(v_k_3656_);
lean_dec(v_impl_3567_);
v___x_3659_ = lean_box(0);
v_isShared_3660_ = v_isSharedCheck_3668_;
goto v_resetjp_3658_;
}
v_resetjp_3658_:
{
lean_object* v___x_3661_; lean_object* v___x_3663_; 
v___x_3661_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_3655_);
if (v_isShared_3660_ == 0)
{
lean_ctor_set(v___x_3659_, 3, v_r_3655_);
lean_ctor_set(v___x_3659_, 2, v_v_3560_);
lean_ctor_set(v___x_3659_, 1, v_k_3559_);
lean_ctor_set(v___x_3659_, 0, v___x_3568_);
v___x_3663_ = v___x_3659_;
goto v_reusejp_3662_;
}
else
{
lean_object* v_reuseFailAlloc_3667_; 
v_reuseFailAlloc_3667_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3667_, 0, v___x_3568_);
lean_ctor_set(v_reuseFailAlloc_3667_, 1, v_k_3559_);
lean_ctor_set(v_reuseFailAlloc_3667_, 2, v_v_3560_);
lean_ctor_set(v_reuseFailAlloc_3667_, 3, v_r_3655_);
lean_ctor_set(v_reuseFailAlloc_3667_, 4, v_r_3655_);
v___x_3663_ = v_reuseFailAlloc_3667_;
goto v_reusejp_3662_;
}
v_reusejp_3662_:
{
lean_object* v___x_3665_; 
if (v_isShared_3565_ == 0)
{
lean_ctor_set(v___x_3564_, 4, v___x_3663_);
lean_ctor_set(v___x_3564_, 3, v_l_3654_);
lean_ctor_set(v___x_3564_, 2, v_v_3657_);
lean_ctor_set(v___x_3564_, 1, v_k_3656_);
lean_ctor_set(v___x_3564_, 0, v___x_3661_);
v___x_3665_ = v___x_3564_;
goto v_reusejp_3664_;
}
else
{
lean_object* v_reuseFailAlloc_3666_; 
v_reuseFailAlloc_3666_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3666_, 0, v___x_3661_);
lean_ctor_set(v_reuseFailAlloc_3666_, 1, v_k_3656_);
lean_ctor_set(v_reuseFailAlloc_3666_, 2, v_v_3657_);
lean_ctor_set(v_reuseFailAlloc_3666_, 3, v_l_3654_);
lean_ctor_set(v_reuseFailAlloc_3666_, 4, v___x_3663_);
v___x_3665_ = v_reuseFailAlloc_3666_;
goto v_reusejp_3664_;
}
v_reusejp_3664_:
{
return v___x_3665_;
}
}
}
}
else
{
lean_object* v_r_3671_; 
v_r_3671_ = lean_ctor_get(v_impl_3567_, 4);
lean_inc(v_r_3671_);
if (lean_obj_tag(v_r_3671_) == 0)
{
lean_object* v_k_3672_; lean_object* v_v_3673_; lean_object* v___x_3675_; uint8_t v_isShared_3676_; uint8_t v_isSharedCheck_3696_; 
lean_inc(v_l_3654_);
v_k_3672_ = lean_ctor_get(v_impl_3567_, 1);
v_v_3673_ = lean_ctor_get(v_impl_3567_, 2);
v_isSharedCheck_3696_ = !lean_is_exclusive(v_impl_3567_);
if (v_isSharedCheck_3696_ == 0)
{
lean_object* v_unused_3697_; lean_object* v_unused_3698_; lean_object* v_unused_3699_; 
v_unused_3697_ = lean_ctor_get(v_impl_3567_, 4);
lean_dec(v_unused_3697_);
v_unused_3698_ = lean_ctor_get(v_impl_3567_, 3);
lean_dec(v_unused_3698_);
v_unused_3699_ = lean_ctor_get(v_impl_3567_, 0);
lean_dec(v_unused_3699_);
v___x_3675_ = v_impl_3567_;
v_isShared_3676_ = v_isSharedCheck_3696_;
goto v_resetjp_3674_;
}
else
{
lean_inc(v_v_3673_);
lean_inc(v_k_3672_);
lean_dec(v_impl_3567_);
v___x_3675_ = lean_box(0);
v_isShared_3676_ = v_isSharedCheck_3696_;
goto v_resetjp_3674_;
}
v_resetjp_3674_:
{
lean_object* v_k_3677_; lean_object* v_v_3678_; lean_object* v___x_3680_; uint8_t v_isShared_3681_; uint8_t v_isSharedCheck_3692_; 
v_k_3677_ = lean_ctor_get(v_r_3671_, 1);
v_v_3678_ = lean_ctor_get(v_r_3671_, 2);
v_isSharedCheck_3692_ = !lean_is_exclusive(v_r_3671_);
if (v_isSharedCheck_3692_ == 0)
{
lean_object* v_unused_3693_; lean_object* v_unused_3694_; lean_object* v_unused_3695_; 
v_unused_3693_ = lean_ctor_get(v_r_3671_, 4);
lean_dec(v_unused_3693_);
v_unused_3694_ = lean_ctor_get(v_r_3671_, 3);
lean_dec(v_unused_3694_);
v_unused_3695_ = lean_ctor_get(v_r_3671_, 0);
lean_dec(v_unused_3695_);
v___x_3680_ = v_r_3671_;
v_isShared_3681_ = v_isSharedCheck_3692_;
goto v_resetjp_3679_;
}
else
{
lean_inc(v_v_3678_);
lean_inc(v_k_3677_);
lean_dec(v_r_3671_);
v___x_3680_ = lean_box(0);
v_isShared_3681_ = v_isSharedCheck_3692_;
goto v_resetjp_3679_;
}
v_resetjp_3679_:
{
lean_object* v___x_3682_; lean_object* v___x_3684_; 
v___x_3682_ = lean_unsigned_to_nat(3u);
if (v_isShared_3681_ == 0)
{
lean_ctor_set(v___x_3680_, 4, v_l_3654_);
lean_ctor_set(v___x_3680_, 3, v_l_3654_);
lean_ctor_set(v___x_3680_, 2, v_v_3673_);
lean_ctor_set(v___x_3680_, 1, v_k_3672_);
lean_ctor_set(v___x_3680_, 0, v___x_3568_);
v___x_3684_ = v___x_3680_;
goto v_reusejp_3683_;
}
else
{
lean_object* v_reuseFailAlloc_3691_; 
v_reuseFailAlloc_3691_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3691_, 0, v___x_3568_);
lean_ctor_set(v_reuseFailAlloc_3691_, 1, v_k_3672_);
lean_ctor_set(v_reuseFailAlloc_3691_, 2, v_v_3673_);
lean_ctor_set(v_reuseFailAlloc_3691_, 3, v_l_3654_);
lean_ctor_set(v_reuseFailAlloc_3691_, 4, v_l_3654_);
v___x_3684_ = v_reuseFailAlloc_3691_;
goto v_reusejp_3683_;
}
v_reusejp_3683_:
{
lean_object* v___x_3686_; 
if (v_isShared_3676_ == 0)
{
lean_ctor_set(v___x_3675_, 4, v_l_3654_);
lean_ctor_set(v___x_3675_, 2, v_v_3560_);
lean_ctor_set(v___x_3675_, 1, v_k_3559_);
lean_ctor_set(v___x_3675_, 0, v___x_3568_);
v___x_3686_ = v___x_3675_;
goto v_reusejp_3685_;
}
else
{
lean_object* v_reuseFailAlloc_3690_; 
v_reuseFailAlloc_3690_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3690_, 0, v___x_3568_);
lean_ctor_set(v_reuseFailAlloc_3690_, 1, v_k_3559_);
lean_ctor_set(v_reuseFailAlloc_3690_, 2, v_v_3560_);
lean_ctor_set(v_reuseFailAlloc_3690_, 3, v_l_3654_);
lean_ctor_set(v_reuseFailAlloc_3690_, 4, v_l_3654_);
v___x_3686_ = v_reuseFailAlloc_3690_;
goto v_reusejp_3685_;
}
v_reusejp_3685_:
{
lean_object* v___x_3688_; 
if (v_isShared_3565_ == 0)
{
lean_ctor_set(v___x_3564_, 4, v___x_3686_);
lean_ctor_set(v___x_3564_, 3, v___x_3684_);
lean_ctor_set(v___x_3564_, 2, v_v_3678_);
lean_ctor_set(v___x_3564_, 1, v_k_3677_);
lean_ctor_set(v___x_3564_, 0, v___x_3682_);
v___x_3688_ = v___x_3564_;
goto v_reusejp_3687_;
}
else
{
lean_object* v_reuseFailAlloc_3689_; 
v_reuseFailAlloc_3689_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3689_, 0, v___x_3682_);
lean_ctor_set(v_reuseFailAlloc_3689_, 1, v_k_3677_);
lean_ctor_set(v_reuseFailAlloc_3689_, 2, v_v_3678_);
lean_ctor_set(v_reuseFailAlloc_3689_, 3, v___x_3684_);
lean_ctor_set(v_reuseFailAlloc_3689_, 4, v___x_3686_);
v___x_3688_ = v_reuseFailAlloc_3689_;
goto v_reusejp_3687_;
}
v_reusejp_3687_:
{
return v___x_3688_;
}
}
}
}
}
}
else
{
lean_object* v___x_3700_; lean_object* v___x_3702_; 
v___x_3700_ = lean_unsigned_to_nat(2u);
if (v_isShared_3565_ == 0)
{
lean_ctor_set(v___x_3564_, 4, v_r_3671_);
lean_ctor_set(v___x_3564_, 3, v_impl_3567_);
lean_ctor_set(v___x_3564_, 0, v___x_3700_);
v___x_3702_ = v___x_3564_;
goto v_reusejp_3701_;
}
else
{
lean_object* v_reuseFailAlloc_3703_; 
v_reuseFailAlloc_3703_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3703_, 0, v___x_3700_);
lean_ctor_set(v_reuseFailAlloc_3703_, 1, v_k_3559_);
lean_ctor_set(v_reuseFailAlloc_3703_, 2, v_v_3560_);
lean_ctor_set(v_reuseFailAlloc_3703_, 3, v_impl_3567_);
lean_ctor_set(v_reuseFailAlloc_3703_, 4, v_r_3671_);
v___x_3702_ = v_reuseFailAlloc_3703_;
goto v_reusejp_3701_;
}
v_reusejp_3701_:
{
return v___x_3702_;
}
}
}
}
}
case 1:
{
lean_object* v___x_3705_; 
lean_dec(v_v_3560_);
lean_dec(v_k_3559_);
if (v_isShared_3565_ == 0)
{
lean_ctor_set(v___x_3564_, 2, v_v_3556_);
lean_ctor_set(v___x_3564_, 1, v_k_3555_);
v___x_3705_ = v___x_3564_;
goto v_reusejp_3704_;
}
else
{
lean_object* v_reuseFailAlloc_3706_; 
v_reuseFailAlloc_3706_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3706_, 0, v_size_3558_);
lean_ctor_set(v_reuseFailAlloc_3706_, 1, v_k_3555_);
lean_ctor_set(v_reuseFailAlloc_3706_, 2, v_v_3556_);
lean_ctor_set(v_reuseFailAlloc_3706_, 3, v_l_3561_);
lean_ctor_set(v_reuseFailAlloc_3706_, 4, v_r_3562_);
v___x_3705_ = v_reuseFailAlloc_3706_;
goto v_reusejp_3704_;
}
v_reusejp_3704_:
{
return v___x_3705_;
}
}
default: 
{
lean_object* v_impl_3707_; lean_object* v___x_3708_; 
lean_dec(v_size_3558_);
v_impl_3707_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_3555_, v_v_3556_, v_r_3562_);
v___x_3708_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_3561_) == 0)
{
lean_object* v_size_3709_; lean_object* v_size_3710_; lean_object* v_k_3711_; lean_object* v_v_3712_; lean_object* v_l_3713_; lean_object* v_r_3714_; lean_object* v___x_3715_; lean_object* v___x_3716_; uint8_t v___x_3717_; 
v_size_3709_ = lean_ctor_get(v_l_3561_, 0);
v_size_3710_ = lean_ctor_get(v_impl_3707_, 0);
v_k_3711_ = lean_ctor_get(v_impl_3707_, 1);
v_v_3712_ = lean_ctor_get(v_impl_3707_, 2);
v_l_3713_ = lean_ctor_get(v_impl_3707_, 3);
lean_inc(v_l_3713_);
v_r_3714_ = lean_ctor_get(v_impl_3707_, 4);
v___x_3715_ = lean_unsigned_to_nat(3u);
v___x_3716_ = lean_nat_mul(v___x_3715_, v_size_3709_);
v___x_3717_ = lean_nat_dec_lt(v___x_3716_, v_size_3710_);
lean_dec(v___x_3716_);
if (v___x_3717_ == 0)
{
lean_object* v___x_3718_; lean_object* v___x_3719_; lean_object* v___x_3721_; 
lean_dec(v_l_3713_);
v___x_3718_ = lean_nat_add(v___x_3708_, v_size_3709_);
v___x_3719_ = lean_nat_add(v___x_3718_, v_size_3710_);
lean_dec(v___x_3718_);
if (v_isShared_3565_ == 0)
{
lean_ctor_set(v___x_3564_, 4, v_impl_3707_);
lean_ctor_set(v___x_3564_, 0, v___x_3719_);
v___x_3721_ = v___x_3564_;
goto v_reusejp_3720_;
}
else
{
lean_object* v_reuseFailAlloc_3722_; 
v_reuseFailAlloc_3722_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3722_, 0, v___x_3719_);
lean_ctor_set(v_reuseFailAlloc_3722_, 1, v_k_3559_);
lean_ctor_set(v_reuseFailAlloc_3722_, 2, v_v_3560_);
lean_ctor_set(v_reuseFailAlloc_3722_, 3, v_l_3561_);
lean_ctor_set(v_reuseFailAlloc_3722_, 4, v_impl_3707_);
v___x_3721_ = v_reuseFailAlloc_3722_;
goto v_reusejp_3720_;
}
v_reusejp_3720_:
{
return v___x_3721_;
}
}
else
{
lean_object* v___x_3724_; uint8_t v_isShared_3725_; uint8_t v_isSharedCheck_3786_; 
lean_inc(v_r_3714_);
lean_inc(v_v_3712_);
lean_inc(v_k_3711_);
lean_inc(v_size_3710_);
v_isSharedCheck_3786_ = !lean_is_exclusive(v_impl_3707_);
if (v_isSharedCheck_3786_ == 0)
{
lean_object* v_unused_3787_; lean_object* v_unused_3788_; lean_object* v_unused_3789_; lean_object* v_unused_3790_; lean_object* v_unused_3791_; 
v_unused_3787_ = lean_ctor_get(v_impl_3707_, 4);
lean_dec(v_unused_3787_);
v_unused_3788_ = lean_ctor_get(v_impl_3707_, 3);
lean_dec(v_unused_3788_);
v_unused_3789_ = lean_ctor_get(v_impl_3707_, 2);
lean_dec(v_unused_3789_);
v_unused_3790_ = lean_ctor_get(v_impl_3707_, 1);
lean_dec(v_unused_3790_);
v_unused_3791_ = lean_ctor_get(v_impl_3707_, 0);
lean_dec(v_unused_3791_);
v___x_3724_ = v_impl_3707_;
v_isShared_3725_ = v_isSharedCheck_3786_;
goto v_resetjp_3723_;
}
else
{
lean_dec(v_impl_3707_);
v___x_3724_ = lean_box(0);
v_isShared_3725_ = v_isSharedCheck_3786_;
goto v_resetjp_3723_;
}
v_resetjp_3723_:
{
lean_object* v_size_3726_; lean_object* v_k_3727_; lean_object* v_v_3728_; lean_object* v_l_3729_; lean_object* v_r_3730_; lean_object* v_size_3731_; lean_object* v___x_3732_; lean_object* v___x_3733_; uint8_t v___x_3734_; 
v_size_3726_ = lean_ctor_get(v_l_3713_, 0);
v_k_3727_ = lean_ctor_get(v_l_3713_, 1);
v_v_3728_ = lean_ctor_get(v_l_3713_, 2);
v_l_3729_ = lean_ctor_get(v_l_3713_, 3);
v_r_3730_ = lean_ctor_get(v_l_3713_, 4);
v_size_3731_ = lean_ctor_get(v_r_3714_, 0);
v___x_3732_ = lean_unsigned_to_nat(2u);
v___x_3733_ = lean_nat_mul(v___x_3732_, v_size_3731_);
v___x_3734_ = lean_nat_dec_lt(v_size_3726_, v___x_3733_);
lean_dec(v___x_3733_);
if (v___x_3734_ == 0)
{
lean_object* v___x_3736_; uint8_t v_isShared_3737_; uint8_t v_isSharedCheck_3762_; 
lean_inc(v_r_3730_);
lean_inc(v_l_3729_);
lean_inc(v_v_3728_);
lean_inc(v_k_3727_);
v_isSharedCheck_3762_ = !lean_is_exclusive(v_l_3713_);
if (v_isSharedCheck_3762_ == 0)
{
lean_object* v_unused_3763_; lean_object* v_unused_3764_; lean_object* v_unused_3765_; lean_object* v_unused_3766_; lean_object* v_unused_3767_; 
v_unused_3763_ = lean_ctor_get(v_l_3713_, 4);
lean_dec(v_unused_3763_);
v_unused_3764_ = lean_ctor_get(v_l_3713_, 3);
lean_dec(v_unused_3764_);
v_unused_3765_ = lean_ctor_get(v_l_3713_, 2);
lean_dec(v_unused_3765_);
v_unused_3766_ = lean_ctor_get(v_l_3713_, 1);
lean_dec(v_unused_3766_);
v_unused_3767_ = lean_ctor_get(v_l_3713_, 0);
lean_dec(v_unused_3767_);
v___x_3736_ = v_l_3713_;
v_isShared_3737_ = v_isSharedCheck_3762_;
goto v_resetjp_3735_;
}
else
{
lean_dec(v_l_3713_);
v___x_3736_ = lean_box(0);
v_isShared_3737_ = v_isSharedCheck_3762_;
goto v_resetjp_3735_;
}
v_resetjp_3735_:
{
lean_object* v___x_3738_; lean_object* v___x_3739_; lean_object* v___y_3741_; lean_object* v___y_3742_; lean_object* v___y_3743_; lean_object* v___y_3752_; 
v___x_3738_ = lean_nat_add(v___x_3708_, v_size_3709_);
v___x_3739_ = lean_nat_add(v___x_3738_, v_size_3710_);
lean_dec(v_size_3710_);
if (lean_obj_tag(v_l_3729_) == 0)
{
lean_object* v_size_3760_; 
v_size_3760_ = lean_ctor_get(v_l_3729_, 0);
lean_inc(v_size_3760_);
v___y_3752_ = v_size_3760_;
goto v___jp_3751_;
}
else
{
lean_object* v___x_3761_; 
v___x_3761_ = lean_unsigned_to_nat(0u);
v___y_3752_ = v___x_3761_;
goto v___jp_3751_;
}
v___jp_3740_:
{
lean_object* v___x_3744_; lean_object* v___x_3746_; 
v___x_3744_ = lean_nat_add(v___y_3742_, v___y_3743_);
lean_dec(v___y_3743_);
lean_dec(v___y_3742_);
if (v_isShared_3737_ == 0)
{
lean_ctor_set(v___x_3736_, 4, v_r_3714_);
lean_ctor_set(v___x_3736_, 3, v_r_3730_);
lean_ctor_set(v___x_3736_, 2, v_v_3712_);
lean_ctor_set(v___x_3736_, 1, v_k_3711_);
lean_ctor_set(v___x_3736_, 0, v___x_3744_);
v___x_3746_ = v___x_3736_;
goto v_reusejp_3745_;
}
else
{
lean_object* v_reuseFailAlloc_3750_; 
v_reuseFailAlloc_3750_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3750_, 0, v___x_3744_);
lean_ctor_set(v_reuseFailAlloc_3750_, 1, v_k_3711_);
lean_ctor_set(v_reuseFailAlloc_3750_, 2, v_v_3712_);
lean_ctor_set(v_reuseFailAlloc_3750_, 3, v_r_3730_);
lean_ctor_set(v_reuseFailAlloc_3750_, 4, v_r_3714_);
v___x_3746_ = v_reuseFailAlloc_3750_;
goto v_reusejp_3745_;
}
v_reusejp_3745_:
{
lean_object* v___x_3748_; 
if (v_isShared_3725_ == 0)
{
lean_ctor_set(v___x_3724_, 4, v___x_3746_);
lean_ctor_set(v___x_3724_, 3, v___y_3741_);
lean_ctor_set(v___x_3724_, 2, v_v_3728_);
lean_ctor_set(v___x_3724_, 1, v_k_3727_);
lean_ctor_set(v___x_3724_, 0, v___x_3739_);
v___x_3748_ = v___x_3724_;
goto v_reusejp_3747_;
}
else
{
lean_object* v_reuseFailAlloc_3749_; 
v_reuseFailAlloc_3749_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3749_, 0, v___x_3739_);
lean_ctor_set(v_reuseFailAlloc_3749_, 1, v_k_3727_);
lean_ctor_set(v_reuseFailAlloc_3749_, 2, v_v_3728_);
lean_ctor_set(v_reuseFailAlloc_3749_, 3, v___y_3741_);
lean_ctor_set(v_reuseFailAlloc_3749_, 4, v___x_3746_);
v___x_3748_ = v_reuseFailAlloc_3749_;
goto v_reusejp_3747_;
}
v_reusejp_3747_:
{
return v___x_3748_;
}
}
}
v___jp_3751_:
{
lean_object* v___x_3753_; lean_object* v___x_3755_; 
v___x_3753_ = lean_nat_add(v___x_3738_, v___y_3752_);
lean_dec(v___y_3752_);
lean_dec(v___x_3738_);
if (v_isShared_3565_ == 0)
{
lean_ctor_set(v___x_3564_, 4, v_l_3729_);
lean_ctor_set(v___x_3564_, 0, v___x_3753_);
v___x_3755_ = v___x_3564_;
goto v_reusejp_3754_;
}
else
{
lean_object* v_reuseFailAlloc_3759_; 
v_reuseFailAlloc_3759_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3759_, 0, v___x_3753_);
lean_ctor_set(v_reuseFailAlloc_3759_, 1, v_k_3559_);
lean_ctor_set(v_reuseFailAlloc_3759_, 2, v_v_3560_);
lean_ctor_set(v_reuseFailAlloc_3759_, 3, v_l_3561_);
lean_ctor_set(v_reuseFailAlloc_3759_, 4, v_l_3729_);
v___x_3755_ = v_reuseFailAlloc_3759_;
goto v_reusejp_3754_;
}
v_reusejp_3754_:
{
lean_object* v___x_3756_; 
v___x_3756_ = lean_nat_add(v___x_3708_, v_size_3731_);
if (lean_obj_tag(v_r_3730_) == 0)
{
lean_object* v_size_3757_; 
v_size_3757_ = lean_ctor_get(v_r_3730_, 0);
lean_inc(v_size_3757_);
v___y_3741_ = v___x_3755_;
v___y_3742_ = v___x_3756_;
v___y_3743_ = v_size_3757_;
goto v___jp_3740_;
}
else
{
lean_object* v___x_3758_; 
v___x_3758_ = lean_unsigned_to_nat(0u);
v___y_3741_ = v___x_3755_;
v___y_3742_ = v___x_3756_;
v___y_3743_ = v___x_3758_;
goto v___jp_3740_;
}
}
}
}
}
else
{
lean_object* v___x_3768_; lean_object* v___x_3769_; lean_object* v___x_3770_; lean_object* v___x_3772_; 
lean_del_object(v___x_3564_);
v___x_3768_ = lean_nat_add(v___x_3708_, v_size_3709_);
v___x_3769_ = lean_nat_add(v___x_3768_, v_size_3710_);
lean_dec(v_size_3710_);
v___x_3770_ = lean_nat_add(v___x_3768_, v_size_3726_);
lean_dec(v___x_3768_);
lean_inc_ref(v_l_3561_);
if (v_isShared_3725_ == 0)
{
lean_ctor_set(v___x_3724_, 4, v_l_3713_);
lean_ctor_set(v___x_3724_, 3, v_l_3561_);
lean_ctor_set(v___x_3724_, 2, v_v_3560_);
lean_ctor_set(v___x_3724_, 1, v_k_3559_);
lean_ctor_set(v___x_3724_, 0, v___x_3770_);
v___x_3772_ = v___x_3724_;
goto v_reusejp_3771_;
}
else
{
lean_object* v_reuseFailAlloc_3785_; 
v_reuseFailAlloc_3785_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3785_, 0, v___x_3770_);
lean_ctor_set(v_reuseFailAlloc_3785_, 1, v_k_3559_);
lean_ctor_set(v_reuseFailAlloc_3785_, 2, v_v_3560_);
lean_ctor_set(v_reuseFailAlloc_3785_, 3, v_l_3561_);
lean_ctor_set(v_reuseFailAlloc_3785_, 4, v_l_3713_);
v___x_3772_ = v_reuseFailAlloc_3785_;
goto v_reusejp_3771_;
}
v_reusejp_3771_:
{
lean_object* v___x_3774_; uint8_t v_isShared_3775_; uint8_t v_isSharedCheck_3779_; 
v_isSharedCheck_3779_ = !lean_is_exclusive(v_l_3561_);
if (v_isSharedCheck_3779_ == 0)
{
lean_object* v_unused_3780_; lean_object* v_unused_3781_; lean_object* v_unused_3782_; lean_object* v_unused_3783_; lean_object* v_unused_3784_; 
v_unused_3780_ = lean_ctor_get(v_l_3561_, 4);
lean_dec(v_unused_3780_);
v_unused_3781_ = lean_ctor_get(v_l_3561_, 3);
lean_dec(v_unused_3781_);
v_unused_3782_ = lean_ctor_get(v_l_3561_, 2);
lean_dec(v_unused_3782_);
v_unused_3783_ = lean_ctor_get(v_l_3561_, 1);
lean_dec(v_unused_3783_);
v_unused_3784_ = lean_ctor_get(v_l_3561_, 0);
lean_dec(v_unused_3784_);
v___x_3774_ = v_l_3561_;
v_isShared_3775_ = v_isSharedCheck_3779_;
goto v_resetjp_3773_;
}
else
{
lean_dec(v_l_3561_);
v___x_3774_ = lean_box(0);
v_isShared_3775_ = v_isSharedCheck_3779_;
goto v_resetjp_3773_;
}
v_resetjp_3773_:
{
lean_object* v___x_3777_; 
if (v_isShared_3775_ == 0)
{
lean_ctor_set(v___x_3774_, 4, v_r_3714_);
lean_ctor_set(v___x_3774_, 3, v___x_3772_);
lean_ctor_set(v___x_3774_, 2, v_v_3712_);
lean_ctor_set(v___x_3774_, 1, v_k_3711_);
lean_ctor_set(v___x_3774_, 0, v___x_3769_);
v___x_3777_ = v___x_3774_;
goto v_reusejp_3776_;
}
else
{
lean_object* v_reuseFailAlloc_3778_; 
v_reuseFailAlloc_3778_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3778_, 0, v___x_3769_);
lean_ctor_set(v_reuseFailAlloc_3778_, 1, v_k_3711_);
lean_ctor_set(v_reuseFailAlloc_3778_, 2, v_v_3712_);
lean_ctor_set(v_reuseFailAlloc_3778_, 3, v___x_3772_);
lean_ctor_set(v_reuseFailAlloc_3778_, 4, v_r_3714_);
v___x_3777_ = v_reuseFailAlloc_3778_;
goto v_reusejp_3776_;
}
v_reusejp_3776_:
{
return v___x_3777_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_3792_; 
v_l_3792_ = lean_ctor_get(v_impl_3707_, 3);
lean_inc(v_l_3792_);
if (lean_obj_tag(v_l_3792_) == 0)
{
lean_object* v_r_3793_; lean_object* v_k_3794_; lean_object* v_v_3795_; lean_object* v___x_3797_; uint8_t v_isShared_3798_; uint8_t v_isSharedCheck_3818_; 
v_r_3793_ = lean_ctor_get(v_impl_3707_, 4);
v_k_3794_ = lean_ctor_get(v_impl_3707_, 1);
v_v_3795_ = lean_ctor_get(v_impl_3707_, 2);
v_isSharedCheck_3818_ = !lean_is_exclusive(v_impl_3707_);
if (v_isSharedCheck_3818_ == 0)
{
lean_object* v_unused_3819_; lean_object* v_unused_3820_; 
v_unused_3819_ = lean_ctor_get(v_impl_3707_, 3);
lean_dec(v_unused_3819_);
v_unused_3820_ = lean_ctor_get(v_impl_3707_, 0);
lean_dec(v_unused_3820_);
v___x_3797_ = v_impl_3707_;
v_isShared_3798_ = v_isSharedCheck_3818_;
goto v_resetjp_3796_;
}
else
{
lean_inc(v_r_3793_);
lean_inc(v_v_3795_);
lean_inc(v_k_3794_);
lean_dec(v_impl_3707_);
v___x_3797_ = lean_box(0);
v_isShared_3798_ = v_isSharedCheck_3818_;
goto v_resetjp_3796_;
}
v_resetjp_3796_:
{
lean_object* v_k_3799_; lean_object* v_v_3800_; lean_object* v___x_3802_; uint8_t v_isShared_3803_; uint8_t v_isSharedCheck_3814_; 
v_k_3799_ = lean_ctor_get(v_l_3792_, 1);
v_v_3800_ = lean_ctor_get(v_l_3792_, 2);
v_isSharedCheck_3814_ = !lean_is_exclusive(v_l_3792_);
if (v_isSharedCheck_3814_ == 0)
{
lean_object* v_unused_3815_; lean_object* v_unused_3816_; lean_object* v_unused_3817_; 
v_unused_3815_ = lean_ctor_get(v_l_3792_, 4);
lean_dec(v_unused_3815_);
v_unused_3816_ = lean_ctor_get(v_l_3792_, 3);
lean_dec(v_unused_3816_);
v_unused_3817_ = lean_ctor_get(v_l_3792_, 0);
lean_dec(v_unused_3817_);
v___x_3802_ = v_l_3792_;
v_isShared_3803_ = v_isSharedCheck_3814_;
goto v_resetjp_3801_;
}
else
{
lean_inc(v_v_3800_);
lean_inc(v_k_3799_);
lean_dec(v_l_3792_);
v___x_3802_ = lean_box(0);
v_isShared_3803_ = v_isSharedCheck_3814_;
goto v_resetjp_3801_;
}
v_resetjp_3801_:
{
lean_object* v___x_3804_; lean_object* v___x_3806_; 
v___x_3804_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_3793_, 2);
if (v_isShared_3803_ == 0)
{
lean_ctor_set(v___x_3802_, 4, v_r_3793_);
lean_ctor_set(v___x_3802_, 3, v_r_3793_);
lean_ctor_set(v___x_3802_, 2, v_v_3560_);
lean_ctor_set(v___x_3802_, 1, v_k_3559_);
lean_ctor_set(v___x_3802_, 0, v___x_3708_);
v___x_3806_ = v___x_3802_;
goto v_reusejp_3805_;
}
else
{
lean_object* v_reuseFailAlloc_3813_; 
v_reuseFailAlloc_3813_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3813_, 0, v___x_3708_);
lean_ctor_set(v_reuseFailAlloc_3813_, 1, v_k_3559_);
lean_ctor_set(v_reuseFailAlloc_3813_, 2, v_v_3560_);
lean_ctor_set(v_reuseFailAlloc_3813_, 3, v_r_3793_);
lean_ctor_set(v_reuseFailAlloc_3813_, 4, v_r_3793_);
v___x_3806_ = v_reuseFailAlloc_3813_;
goto v_reusejp_3805_;
}
v_reusejp_3805_:
{
lean_object* v___x_3808_; 
lean_inc(v_r_3793_);
if (v_isShared_3798_ == 0)
{
lean_ctor_set(v___x_3797_, 3, v_r_3793_);
lean_ctor_set(v___x_3797_, 0, v___x_3708_);
v___x_3808_ = v___x_3797_;
goto v_reusejp_3807_;
}
else
{
lean_object* v_reuseFailAlloc_3812_; 
v_reuseFailAlloc_3812_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3812_, 0, v___x_3708_);
lean_ctor_set(v_reuseFailAlloc_3812_, 1, v_k_3794_);
lean_ctor_set(v_reuseFailAlloc_3812_, 2, v_v_3795_);
lean_ctor_set(v_reuseFailAlloc_3812_, 3, v_r_3793_);
lean_ctor_set(v_reuseFailAlloc_3812_, 4, v_r_3793_);
v___x_3808_ = v_reuseFailAlloc_3812_;
goto v_reusejp_3807_;
}
v_reusejp_3807_:
{
lean_object* v___x_3810_; 
if (v_isShared_3565_ == 0)
{
lean_ctor_set(v___x_3564_, 4, v___x_3808_);
lean_ctor_set(v___x_3564_, 3, v___x_3806_);
lean_ctor_set(v___x_3564_, 2, v_v_3800_);
lean_ctor_set(v___x_3564_, 1, v_k_3799_);
lean_ctor_set(v___x_3564_, 0, v___x_3804_);
v___x_3810_ = v___x_3564_;
goto v_reusejp_3809_;
}
else
{
lean_object* v_reuseFailAlloc_3811_; 
v_reuseFailAlloc_3811_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3811_, 0, v___x_3804_);
lean_ctor_set(v_reuseFailAlloc_3811_, 1, v_k_3799_);
lean_ctor_set(v_reuseFailAlloc_3811_, 2, v_v_3800_);
lean_ctor_set(v_reuseFailAlloc_3811_, 3, v___x_3806_);
lean_ctor_set(v_reuseFailAlloc_3811_, 4, v___x_3808_);
v___x_3810_ = v_reuseFailAlloc_3811_;
goto v_reusejp_3809_;
}
v_reusejp_3809_:
{
return v___x_3810_;
}
}
}
}
}
}
else
{
lean_object* v_r_3821_; 
v_r_3821_ = lean_ctor_get(v_impl_3707_, 4);
lean_inc(v_r_3821_);
if (lean_obj_tag(v_r_3821_) == 0)
{
lean_object* v_k_3822_; lean_object* v_v_3823_; lean_object* v___x_3825_; uint8_t v_isShared_3826_; uint8_t v_isSharedCheck_3834_; 
v_k_3822_ = lean_ctor_get(v_impl_3707_, 1);
v_v_3823_ = lean_ctor_get(v_impl_3707_, 2);
v_isSharedCheck_3834_ = !lean_is_exclusive(v_impl_3707_);
if (v_isSharedCheck_3834_ == 0)
{
lean_object* v_unused_3835_; lean_object* v_unused_3836_; lean_object* v_unused_3837_; 
v_unused_3835_ = lean_ctor_get(v_impl_3707_, 4);
lean_dec(v_unused_3835_);
v_unused_3836_ = lean_ctor_get(v_impl_3707_, 3);
lean_dec(v_unused_3836_);
v_unused_3837_ = lean_ctor_get(v_impl_3707_, 0);
lean_dec(v_unused_3837_);
v___x_3825_ = v_impl_3707_;
v_isShared_3826_ = v_isSharedCheck_3834_;
goto v_resetjp_3824_;
}
else
{
lean_inc(v_v_3823_);
lean_inc(v_k_3822_);
lean_dec(v_impl_3707_);
v___x_3825_ = lean_box(0);
v_isShared_3826_ = v_isSharedCheck_3834_;
goto v_resetjp_3824_;
}
v_resetjp_3824_:
{
lean_object* v___x_3827_; lean_object* v___x_3829_; 
v___x_3827_ = lean_unsigned_to_nat(3u);
if (v_isShared_3826_ == 0)
{
lean_ctor_set(v___x_3825_, 4, v_l_3792_);
lean_ctor_set(v___x_3825_, 2, v_v_3560_);
lean_ctor_set(v___x_3825_, 1, v_k_3559_);
lean_ctor_set(v___x_3825_, 0, v___x_3708_);
v___x_3829_ = v___x_3825_;
goto v_reusejp_3828_;
}
else
{
lean_object* v_reuseFailAlloc_3833_; 
v_reuseFailAlloc_3833_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3833_, 0, v___x_3708_);
lean_ctor_set(v_reuseFailAlloc_3833_, 1, v_k_3559_);
lean_ctor_set(v_reuseFailAlloc_3833_, 2, v_v_3560_);
lean_ctor_set(v_reuseFailAlloc_3833_, 3, v_l_3792_);
lean_ctor_set(v_reuseFailAlloc_3833_, 4, v_l_3792_);
v___x_3829_ = v_reuseFailAlloc_3833_;
goto v_reusejp_3828_;
}
v_reusejp_3828_:
{
lean_object* v___x_3831_; 
if (v_isShared_3565_ == 0)
{
lean_ctor_set(v___x_3564_, 4, v_r_3821_);
lean_ctor_set(v___x_3564_, 3, v___x_3829_);
lean_ctor_set(v___x_3564_, 2, v_v_3823_);
lean_ctor_set(v___x_3564_, 1, v_k_3822_);
lean_ctor_set(v___x_3564_, 0, v___x_3827_);
v___x_3831_ = v___x_3564_;
goto v_reusejp_3830_;
}
else
{
lean_object* v_reuseFailAlloc_3832_; 
v_reuseFailAlloc_3832_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3832_, 0, v___x_3827_);
lean_ctor_set(v_reuseFailAlloc_3832_, 1, v_k_3822_);
lean_ctor_set(v_reuseFailAlloc_3832_, 2, v_v_3823_);
lean_ctor_set(v_reuseFailAlloc_3832_, 3, v___x_3829_);
lean_ctor_set(v_reuseFailAlloc_3832_, 4, v_r_3821_);
v___x_3831_ = v_reuseFailAlloc_3832_;
goto v_reusejp_3830_;
}
v_reusejp_3830_:
{
return v___x_3831_;
}
}
}
}
else
{
lean_object* v___x_3838_; lean_object* v___x_3840_; 
v___x_3838_ = lean_unsigned_to_nat(2u);
if (v_isShared_3565_ == 0)
{
lean_ctor_set(v___x_3564_, 4, v_impl_3707_);
lean_ctor_set(v___x_3564_, 3, v_r_3821_);
lean_ctor_set(v___x_3564_, 0, v___x_3838_);
v___x_3840_ = v___x_3564_;
goto v_reusejp_3839_;
}
else
{
lean_object* v_reuseFailAlloc_3841_; 
v_reuseFailAlloc_3841_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3841_, 0, v___x_3838_);
lean_ctor_set(v_reuseFailAlloc_3841_, 1, v_k_3559_);
lean_ctor_set(v_reuseFailAlloc_3841_, 2, v_v_3560_);
lean_ctor_set(v_reuseFailAlloc_3841_, 3, v_r_3821_);
lean_ctor_set(v_reuseFailAlloc_3841_, 4, v_impl_3707_);
v___x_3840_ = v_reuseFailAlloc_3841_;
goto v_reusejp_3839_;
}
v_reusejp_3839_:
{
return v___x_3840_;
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
lean_object* v___x_3843_; lean_object* v___x_3844_; 
v___x_3843_ = lean_unsigned_to_nat(1u);
v___x_3844_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3844_, 0, v___x_3843_);
lean_ctor_set(v___x_3844_, 1, v_k_3555_);
lean_ctor_set(v___x_3844_, 2, v_v_3556_);
lean_ctor_set(v___x_3844_, 3, v_t_3557_);
lean_ctor_set(v___x_3844_, 4, v_t_3557_);
return v___x_3844_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2(lean_object* v_as_3845_, size_t v_sz_3846_, size_t v_i_3847_, lean_object* v_b_3848_){
_start:
{
uint8_t v___x_3849_; 
v___x_3849_ = lean_usize_dec_lt(v_i_3847_, v_sz_3846_);
if (v___x_3849_ == 0)
{
return v_b_3848_;
}
else
{
lean_object* v_a_3850_; lean_object* v_fst_3851_; lean_object* v_snd_3852_; lean_object* v_r_3853_; size_t v___x_3854_; size_t v___x_3855_; 
v_a_3850_ = lean_array_uget_borrowed(v_as_3845_, v_i_3847_);
v_fst_3851_ = lean_ctor_get(v_a_3850_, 0);
v_snd_3852_ = lean_ctor_get(v_a_3850_, 1);
lean_inc(v_snd_3852_);
lean_inc(v_fst_3851_);
v_r_3853_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_fst_3851_, v_snd_3852_, v_b_3848_);
v___x_3854_ = ((size_t)1ULL);
v___x_3855_ = lean_usize_add(v_i_3847_, v___x_3854_);
v_i_3847_ = v___x_3855_;
v_b_3848_ = v_r_3853_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2___boxed(lean_object* v_as_3857_, lean_object* v_sz_3858_, lean_object* v_i_3859_, lean_object* v_b_3860_){
_start:
{
size_t v_sz_boxed_3861_; size_t v_i_boxed_3862_; lean_object* v_res_3863_; 
v_sz_boxed_3861_ = lean_unbox_usize(v_sz_3858_);
lean_dec(v_sz_3858_);
v_i_boxed_3862_ = lean_unbox_usize(v_i_3859_);
lean_dec(v_i_3859_);
v_res_3863_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2(v_as_3857_, v_sz_boxed_3861_, v_i_boxed_3862_, v_b_3860_);
lean_dec_ref(v_as_3857_);
return v_res_3863_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0(lean_object* v_a_3866_, lean_object* v_x_3867_){
_start:
{
lean_object* v___y_3869_; 
if (lean_obj_tag(v_x_3867_) == 0)
{
lean_object* v___x_3872_; 
v___x_3872_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0___closed__0));
v___y_3869_ = v___x_3872_;
goto v___jp_3868_;
}
else
{
lean_object* v_val_3873_; 
v_val_3873_ = lean_ctor_get(v_x_3867_, 0);
lean_inc(v_val_3873_);
lean_dec_ref_known(v_x_3867_, 1);
v___y_3869_ = v_val_3873_;
goto v___jp_3868_;
}
v___jp_3868_:
{
lean_object* v___x_3870_; lean_object* v___x_3871_; 
v___x_3870_ = lean_array_push(v___y_3869_, v_a_3866_);
v___x_3871_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3871_, 0, v___x_3870_);
return v___x_3871_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(lean_object* v_a_3874_, lean_object* v_a_3875_, lean_object* v_x_3876_){
_start:
{
if (lean_obj_tag(v_x_3876_) == 0)
{
lean_object* v___x_3877_; lean_object* v___x_3878_; lean_object* v_val_3879_; lean_object* v___x_3880_; 
v___x_3877_ = lean_box(0);
v___x_3878_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0(v_a_3874_, v___x_3877_);
v_val_3879_ = lean_ctor_get(v___x_3878_, 0);
lean_inc(v_val_3879_);
lean_dec(v___x_3878_);
v___x_3880_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3880_, 0, v_a_3875_);
lean_ctor_set(v___x_3880_, 1, v_val_3879_);
lean_ctor_set(v___x_3880_, 2, v_x_3876_);
return v___x_3880_;
}
else
{
lean_object* v_key_3881_; lean_object* v_value_3882_; lean_object* v_tail_3883_; lean_object* v___x_3885_; uint8_t v_isShared_3886_; uint8_t v_isSharedCheck_3898_; 
v_key_3881_ = lean_ctor_get(v_x_3876_, 0);
v_value_3882_ = lean_ctor_get(v_x_3876_, 1);
v_tail_3883_ = lean_ctor_get(v_x_3876_, 2);
v_isSharedCheck_3898_ = !lean_is_exclusive(v_x_3876_);
if (v_isSharedCheck_3898_ == 0)
{
v___x_3885_ = v_x_3876_;
v_isShared_3886_ = v_isSharedCheck_3898_;
goto v_resetjp_3884_;
}
else
{
lean_inc(v_tail_3883_);
lean_inc(v_value_3882_);
lean_inc(v_key_3881_);
lean_dec(v_x_3876_);
v___x_3885_ = lean_box(0);
v_isShared_3886_ = v_isSharedCheck_3898_;
goto v_resetjp_3884_;
}
v_resetjp_3884_:
{
uint8_t v___x_3887_; 
v___x_3887_ = lean_name_eq(v_key_3881_, v_a_3875_);
if (v___x_3887_ == 0)
{
lean_object* v_tail_3888_; lean_object* v___x_3890_; 
v_tail_3888_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(v_a_3874_, v_a_3875_, v_tail_3883_);
if (v_isShared_3886_ == 0)
{
lean_ctor_set(v___x_3885_, 2, v_tail_3888_);
v___x_3890_ = v___x_3885_;
goto v_reusejp_3889_;
}
else
{
lean_object* v_reuseFailAlloc_3891_; 
v_reuseFailAlloc_3891_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3891_, 0, v_key_3881_);
lean_ctor_set(v_reuseFailAlloc_3891_, 1, v_value_3882_);
lean_ctor_set(v_reuseFailAlloc_3891_, 2, v_tail_3888_);
v___x_3890_ = v_reuseFailAlloc_3891_;
goto v_reusejp_3889_;
}
v_reusejp_3889_:
{
return v___x_3890_;
}
}
else
{
lean_object* v___x_3892_; lean_object* v___x_3893_; lean_object* v_val_3894_; lean_object* v___x_3896_; 
lean_dec(v_key_3881_);
v___x_3892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3892_, 0, v_value_3882_);
v___x_3893_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0(v_a_3874_, v___x_3892_);
v_val_3894_ = lean_ctor_get(v___x_3893_, 0);
lean_inc(v_val_3894_);
lean_dec(v___x_3893_);
if (v_isShared_3886_ == 0)
{
lean_ctor_set(v___x_3885_, 1, v_val_3894_);
lean_ctor_set(v___x_3885_, 0, v_a_3875_);
v___x_3896_ = v___x_3885_;
goto v_reusejp_3895_;
}
else
{
lean_object* v_reuseFailAlloc_3897_; 
v_reuseFailAlloc_3897_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3897_, 0, v_a_3875_);
lean_ctor_set(v_reuseFailAlloc_3897_, 1, v_val_3894_);
lean_ctor_set(v_reuseFailAlloc_3897_, 2, v_tail_3883_);
v___x_3896_ = v_reuseFailAlloc_3897_;
goto v_reusejp_3895_;
}
v_reusejp_3895_:
{
return v___x_3896_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11___redArg(lean_object* v_x_3899_, lean_object* v_x_3900_){
_start:
{
if (lean_obj_tag(v_x_3900_) == 0)
{
return v_x_3899_;
}
else
{
lean_object* v_key_3901_; lean_object* v_value_3902_; lean_object* v_tail_3903_; lean_object* v___x_3905_; uint8_t v_isShared_3906_; uint8_t v_isSharedCheck_3929_; 
v_key_3901_ = lean_ctor_get(v_x_3900_, 0);
v_value_3902_ = lean_ctor_get(v_x_3900_, 1);
v_tail_3903_ = lean_ctor_get(v_x_3900_, 2);
v_isSharedCheck_3929_ = !lean_is_exclusive(v_x_3900_);
if (v_isSharedCheck_3929_ == 0)
{
v___x_3905_ = v_x_3900_;
v_isShared_3906_ = v_isSharedCheck_3929_;
goto v_resetjp_3904_;
}
else
{
lean_inc(v_tail_3903_);
lean_inc(v_value_3902_);
lean_inc(v_key_3901_);
lean_dec(v_x_3900_);
v___x_3905_ = lean_box(0);
v_isShared_3906_ = v_isSharedCheck_3929_;
goto v_resetjp_3904_;
}
v_resetjp_3904_:
{
lean_object* v___x_3907_; uint64_t v___y_3909_; 
v___x_3907_ = lean_array_get_size(v_x_3899_);
if (lean_obj_tag(v_key_3901_) == 0)
{
uint64_t v___x_3927_; 
v___x_3927_ = 1723ULL;
v___y_3909_ = v___x_3927_;
goto v___jp_3908_;
}
else
{
uint64_t v_hash_3928_; 
v_hash_3928_ = lean_ctor_get_uint64(v_key_3901_, sizeof(void*)*2);
v___y_3909_ = v_hash_3928_;
goto v___jp_3908_;
}
v___jp_3908_:
{
uint64_t v___x_3910_; uint64_t v___x_3911_; uint64_t v_fold_3912_; uint64_t v___x_3913_; uint64_t v___x_3914_; uint64_t v___x_3915_; size_t v___x_3916_; size_t v___x_3917_; size_t v___x_3918_; size_t v___x_3919_; size_t v___x_3920_; lean_object* v___x_3921_; lean_object* v___x_3923_; 
v___x_3910_ = 32ULL;
v___x_3911_ = lean_uint64_shift_right(v___y_3909_, v___x_3910_);
v_fold_3912_ = lean_uint64_xor(v___y_3909_, v___x_3911_);
v___x_3913_ = 16ULL;
v___x_3914_ = lean_uint64_shift_right(v_fold_3912_, v___x_3913_);
v___x_3915_ = lean_uint64_xor(v_fold_3912_, v___x_3914_);
v___x_3916_ = lean_uint64_to_usize(v___x_3915_);
v___x_3917_ = lean_usize_of_nat(v___x_3907_);
v___x_3918_ = ((size_t)1ULL);
v___x_3919_ = lean_usize_sub(v___x_3917_, v___x_3918_);
v___x_3920_ = lean_usize_land(v___x_3916_, v___x_3919_);
v___x_3921_ = lean_array_uget_borrowed(v_x_3899_, v___x_3920_);
lean_inc(v___x_3921_);
if (v_isShared_3906_ == 0)
{
lean_ctor_set(v___x_3905_, 2, v___x_3921_);
v___x_3923_ = v___x_3905_;
goto v_reusejp_3922_;
}
else
{
lean_object* v_reuseFailAlloc_3926_; 
v_reuseFailAlloc_3926_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3926_, 0, v_key_3901_);
lean_ctor_set(v_reuseFailAlloc_3926_, 1, v_value_3902_);
lean_ctor_set(v_reuseFailAlloc_3926_, 2, v___x_3921_);
v___x_3923_ = v_reuseFailAlloc_3926_;
goto v_reusejp_3922_;
}
v_reusejp_3922_:
{
lean_object* v___x_3924_; 
v___x_3924_ = lean_array_uset(v_x_3899_, v___x_3920_, v___x_3923_);
v_x_3899_ = v___x_3924_;
v_x_3900_ = v_tail_3903_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9___redArg(lean_object* v_i_3930_, lean_object* v_source_3931_, lean_object* v_target_3932_){
_start:
{
lean_object* v___x_3933_; uint8_t v___x_3934_; 
v___x_3933_ = lean_array_get_size(v_source_3931_);
v___x_3934_ = lean_nat_dec_lt(v_i_3930_, v___x_3933_);
if (v___x_3934_ == 0)
{
lean_dec_ref(v_source_3931_);
lean_dec(v_i_3930_);
return v_target_3932_;
}
else
{
lean_object* v_es_3935_; lean_object* v___x_3936_; lean_object* v_source_3937_; lean_object* v_target_3938_; lean_object* v___x_3939_; lean_object* v___x_3940_; 
v_es_3935_ = lean_array_fget(v_source_3931_, v_i_3930_);
v___x_3936_ = lean_box(0);
v_source_3937_ = lean_array_fset(v_source_3931_, v_i_3930_, v___x_3936_);
v_target_3938_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11___redArg(v_target_3932_, v_es_3935_);
v___x_3939_ = lean_unsigned_to_nat(1u);
v___x_3940_ = lean_nat_add(v_i_3930_, v___x_3939_);
lean_dec(v_i_3930_);
v_i_3930_ = v___x_3940_;
v_source_3931_ = v_source_3937_;
v_target_3932_ = v_target_3938_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6___redArg(lean_object* v_data_3942_){
_start:
{
lean_object* v___x_3943_; lean_object* v___x_3944_; lean_object* v_nbuckets_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; 
v___x_3943_ = lean_array_get_size(v_data_3942_);
v___x_3944_ = lean_unsigned_to_nat(2u);
v_nbuckets_3945_ = lean_nat_mul(v___x_3943_, v___x_3944_);
v___x_3946_ = lean_unsigned_to_nat(0u);
v___x_3947_ = lean_box(0);
v___x_3948_ = lean_mk_array(v_nbuckets_3945_, v___x_3947_);
v___x_3949_ = lean_array_propagate_mark(v_data_3942_, v___x_3948_);
v___x_3950_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9___redArg(v___x_3946_, v_data_3942_, v___x_3949_);
return v___x_3950_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(lean_object* v_a_3951_, lean_object* v_x_3952_){
_start:
{
if (lean_obj_tag(v_x_3952_) == 0)
{
uint8_t v___x_3953_; 
v___x_3953_ = 0;
return v___x_3953_;
}
else
{
lean_object* v_key_3954_; lean_object* v_tail_3955_; uint8_t v___x_3956_; 
v_key_3954_ = lean_ctor_get(v_x_3952_, 0);
v_tail_3955_ = lean_ctor_get(v_x_3952_, 2);
v___x_3956_ = lean_name_eq(v_key_3954_, v_a_3951_);
if (v___x_3956_ == 0)
{
v_x_3952_ = v_tail_3955_;
goto _start;
}
else
{
return v___x_3956_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg___boxed(lean_object* v_a_3958_, lean_object* v_x_3959_){
_start:
{
uint8_t v_res_3960_; lean_object* v_r_3961_; 
v_res_3960_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_3958_, v_x_3959_);
lean_dec(v_x_3959_);
lean_dec(v_a_3958_);
v_r_3961_ = lean_box(v_res_3960_);
return v_r_3961_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4___redArg(lean_object* v_a_3962_, lean_object* v_m_3963_, lean_object* v_a_3964_){
_start:
{
size_t v___y_3966_; lean_object* v___y_3967_; lean_object* v___y_3968_; lean_object* v___y_3969_; lean_object* v_size_3972_; lean_object* v_buckets_3973_; lean_object* v___x_3975_; uint8_t v_isShared_3976_; uint8_t v_isSharedCheck_4020_; 
v_size_3972_ = lean_ctor_get(v_m_3963_, 0);
v_buckets_3973_ = lean_ctor_get(v_m_3963_, 1);
v_isSharedCheck_4020_ = !lean_is_exclusive(v_m_3963_);
if (v_isSharedCheck_4020_ == 0)
{
v___x_3975_ = v_m_3963_;
v_isShared_3976_ = v_isSharedCheck_4020_;
goto v_resetjp_3974_;
}
else
{
lean_inc(v_buckets_3973_);
lean_inc(v_size_3972_);
lean_dec(v_m_3963_);
v___x_3975_ = lean_box(0);
v_isShared_3976_ = v_isSharedCheck_4020_;
goto v_resetjp_3974_;
}
v___jp_3965_:
{
lean_object* v___x_3970_; lean_object* v___x_3971_; 
v___x_3970_ = lean_array_uset(v___y_3968_, v___y_3966_, v___y_3967_);
v___x_3971_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3971_, 0, v___y_3969_);
lean_ctor_set(v___x_3971_, 1, v___x_3970_);
return v___x_3971_;
}
v_resetjp_3974_:
{
lean_object* v___x_3977_; uint64_t v___y_3979_; 
v___x_3977_ = lean_array_get_size(v_buckets_3973_);
if (lean_obj_tag(v_a_3964_) == 0)
{
uint64_t v___x_4018_; 
v___x_4018_ = 1723ULL;
v___y_3979_ = v___x_4018_;
goto v___jp_3978_;
}
else
{
uint64_t v_hash_4019_; 
v_hash_4019_ = lean_ctor_get_uint64(v_a_3964_, sizeof(void*)*2);
v___y_3979_ = v_hash_4019_;
goto v___jp_3978_;
}
v___jp_3978_:
{
uint64_t v___x_3980_; uint64_t v___x_3981_; uint64_t v_fold_3982_; uint64_t v___x_3983_; uint64_t v___x_3984_; uint64_t v___x_3985_; size_t v___x_3986_; size_t v___x_3987_; size_t v___x_3988_; size_t v___x_3989_; size_t v___x_3990_; lean_object* v_bkt_3991_; uint8_t v___x_3992_; 
v___x_3980_ = 32ULL;
v___x_3981_ = lean_uint64_shift_right(v___y_3979_, v___x_3980_);
v_fold_3982_ = lean_uint64_xor(v___y_3979_, v___x_3981_);
v___x_3983_ = 16ULL;
v___x_3984_ = lean_uint64_shift_right(v_fold_3982_, v___x_3983_);
v___x_3985_ = lean_uint64_xor(v_fold_3982_, v___x_3984_);
v___x_3986_ = lean_uint64_to_usize(v___x_3985_);
v___x_3987_ = lean_usize_of_nat(v___x_3977_);
v___x_3988_ = ((size_t)1ULL);
v___x_3989_ = lean_usize_sub(v___x_3987_, v___x_3988_);
v___x_3990_ = lean_usize_land(v___x_3986_, v___x_3989_);
v_bkt_3991_ = lean_array_uget_borrowed(v_buckets_3973_, v___x_3990_);
v___x_3992_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_3964_, v_bkt_3991_);
if (v___x_3992_ == 0)
{
lean_object* v___x_3993_; lean_object* v___x_3994_; lean_object* v___x_3995_; lean_object* v_size_x27_3996_; lean_object* v___x_3997_; lean_object* v_buckets_x27_3998_; lean_object* v___x_3999_; lean_object* v___x_4000_; lean_object* v___x_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; uint8_t v___x_4004_; 
v___x_3993_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg___lam__0___closed__0));
v___x_3994_ = lean_array_push(v___x_3993_, v_a_3962_);
v___x_3995_ = lean_unsigned_to_nat(1u);
v_size_x27_3996_ = lean_nat_add(v_size_3972_, v___x_3995_);
lean_dec(v_size_3972_);
lean_inc(v_bkt_3991_);
v___x_3997_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3997_, 0, v_a_3964_);
lean_ctor_set(v___x_3997_, 1, v___x_3994_);
lean_ctor_set(v___x_3997_, 2, v_bkt_3991_);
v_buckets_x27_3998_ = lean_array_uset(v_buckets_3973_, v___x_3990_, v___x_3997_);
v___x_3999_ = lean_unsigned_to_nat(4u);
v___x_4000_ = lean_nat_mul(v_size_x27_3996_, v___x_3999_);
v___x_4001_ = lean_unsigned_to_nat(3u);
v___x_4002_ = lean_nat_div(v___x_4000_, v___x_4001_);
lean_dec(v___x_4000_);
v___x_4003_ = lean_array_get_size(v_buckets_x27_3998_);
v___x_4004_ = lean_nat_dec_le(v___x_4002_, v___x_4003_);
lean_dec(v___x_4002_);
if (v___x_4004_ == 0)
{
lean_object* v_val_4005_; lean_object* v___x_4007_; 
v_val_4005_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6___redArg(v_buckets_x27_3998_);
if (v_isShared_3976_ == 0)
{
lean_ctor_set(v___x_3975_, 1, v_val_4005_);
lean_ctor_set(v___x_3975_, 0, v_size_x27_3996_);
v___x_4007_ = v___x_3975_;
goto v_reusejp_4006_;
}
else
{
lean_object* v_reuseFailAlloc_4008_; 
v_reuseFailAlloc_4008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4008_, 0, v_size_x27_3996_);
lean_ctor_set(v_reuseFailAlloc_4008_, 1, v_val_4005_);
v___x_4007_ = v_reuseFailAlloc_4008_;
goto v_reusejp_4006_;
}
v_reusejp_4006_:
{
return v___x_4007_;
}
}
else
{
lean_object* v___x_4010_; 
if (v_isShared_3976_ == 0)
{
lean_ctor_set(v___x_3975_, 1, v_buckets_x27_3998_);
lean_ctor_set(v___x_3975_, 0, v_size_x27_3996_);
v___x_4010_ = v___x_3975_;
goto v_reusejp_4009_;
}
else
{
lean_object* v_reuseFailAlloc_4011_; 
v_reuseFailAlloc_4011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4011_, 0, v_size_x27_3996_);
lean_ctor_set(v_reuseFailAlloc_4011_, 1, v_buckets_x27_3998_);
v___x_4010_ = v_reuseFailAlloc_4011_;
goto v_reusejp_4009_;
}
v_reusejp_4009_:
{
return v___x_4010_;
}
}
}
else
{
lean_object* v___x_4012_; lean_object* v_buckets_x27_4013_; lean_object* v_bkt_x27_4014_; uint8_t v___x_4015_; 
lean_inc(v_bkt_3991_);
lean_del_object(v___x_3975_);
v___x_4012_ = lean_box(0);
v_buckets_x27_4013_ = lean_array_uset(v_buckets_3973_, v___x_3990_, v___x_4012_);
lean_inc(v_a_3964_);
v_bkt_x27_4014_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(v_a_3962_, v_a_3964_, v_bkt_3991_);
v___x_4015_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_3964_, v_bkt_x27_4014_);
lean_dec(v_a_3964_);
if (v___x_4015_ == 0)
{
lean_object* v___x_4016_; lean_object* v___x_4017_; 
v___x_4016_ = lean_unsigned_to_nat(1u);
v___x_4017_ = lean_nat_sub(v_size_3972_, v___x_4016_);
lean_dec(v_size_3972_);
v___y_3966_ = v___x_3990_;
v___y_3967_ = v_bkt_x27_4014_;
v___y_3968_ = v_buckets_x27_4013_;
v___y_3969_ = v___x_4017_;
goto v___jp_3965_;
}
else
{
v___y_3966_ = v___x_3990_;
v___y_3967_ = v_bkt_x27_4014_;
v___y_3968_ = v_buckets_x27_4013_;
v___y_3969_ = v_size_3972_;
goto v___jp_3965_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(lean_object* v_key_4021_, lean_object* v_as_4022_, size_t v_sz_4023_, size_t v_i_4024_, lean_object* v_b_4025_){
_start:
{
uint8_t v___x_4026_; 
v___x_4026_ = lean_usize_dec_lt(v_i_4024_, v_sz_4023_);
if (v___x_4026_ == 0)
{
lean_dec_ref(v_key_4021_);
return v_b_4025_;
}
else
{
lean_object* v_a_4027_; lean_object* v___x_4028_; lean_object* v___x_4029_; size_t v___x_4030_; size_t v___x_4031_; 
v_a_4027_ = lean_array_uget_borrowed(v_as_4022_, v_i_4024_);
lean_inc_ref(v_key_4021_);
lean_inc_n(v_a_4027_, 2);
v___x_4028_ = lean_apply_1(v_key_4021_, v_a_4027_);
v___x_4029_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4___redArg(v_a_4027_, v_b_4025_, v___x_4028_);
v___x_4030_ = ((size_t)1ULL);
v___x_4031_ = lean_usize_add(v_i_4024_, v___x_4030_);
v_i_4024_ = v___x_4031_;
v_b_4025_ = v___x_4029_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg___boxed(lean_object* v_key_4033_, lean_object* v_as_4034_, lean_object* v_sz_4035_, lean_object* v_i_4036_, lean_object* v_b_4037_){
_start:
{
size_t v_sz_boxed_4038_; size_t v_i_boxed_4039_; lean_object* v_res_4040_; 
v_sz_boxed_4038_ = lean_unbox_usize(v_sz_4035_);
lean_dec(v_sz_4035_);
v_i_boxed_4039_ = lean_unbox_usize(v_i_4036_);
lean_dec(v_i_4036_);
v_res_4040_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(v_key_4033_, v_as_4034_, v_sz_boxed_4038_, v_i_boxed_4039_, v_b_4037_);
lean_dec_ref(v_as_4034_);
return v_res_4040_;
}
}
static lean_object* _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_4041_; lean_object* v___x_4042_; lean_object* v___x_4043_; 
v___x_4041_ = lean_box(0);
v___x_4042_ = lean_unsigned_to_nat(16u);
v___x_4043_ = lean_mk_array(v___x_4042_, v___x_4041_);
return v___x_4043_;
}
}
static lean_object* _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_4044_; lean_object* v___x_4045_; lean_object* v_groups_4046_; 
v___x_4044_ = lean_obj_once(&l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0, &l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0_once, _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__0);
v___x_4045_ = lean_unsigned_to_nat(0u);
v_groups_4046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_groups_4046_, 0, v___x_4045_);
lean_ctor_set(v_groups_4046_, 1, v___x_4044_);
return v_groups_4046_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(lean_object* v_key_4047_, lean_object* v_xs_4048_){
_start:
{
lean_object* v_groups_4049_; size_t v_sz_4050_; size_t v___x_4051_; lean_object* v___x_4052_; 
v_groups_4049_ = lean_obj_once(&l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1, &l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1_once, _init_l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___closed__1);
v_sz_4050_ = lean_array_size(v_xs_4048_);
v___x_4051_ = ((size_t)0ULL);
v___x_4052_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(v_key_4047_, v_xs_4048_, v_sz_4050_, v___x_4051_, v_groups_4049_);
return v___x_4052_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg___boxed(lean_object* v_key_4053_, lean_object* v_xs_4054_){
_start:
{
lean_object* v_res_4055_; 
v_res_4055_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(v_key_4053_, v_xs_4054_);
lean_dec_ref(v_xs_4054_);
return v_res_4055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos(lean_object* v_infos_4057_){
_start:
{
lean_object* v___f_4059_; lean_object* v___x_4060_; lean_object* v___x_4061_; lean_object* v___x_4062_; 
v___f_4059_ = ((lean_object*)(l_Lean_Server_DirectImports_convertImportInfos___closed__0));
v___x_4060_ = lean_unsigned_to_nat(0u);
v___x_4061_ = lean_array_get_size(v_infos_4057_);
v___x_4062_ = l_Array_filterMapM___at___00Lean_Server_DirectImports_convertImportInfos_spec__0(v_infos_4057_, v___x_4060_, v___x_4061_);
if (lean_obj_tag(v___x_4062_) == 0)
{
lean_object* v_a_4063_; lean_object* v___x_4065_; uint8_t v_isShared_4066_; uint8_t v_isSharedCheck_4086_; 
v_a_4063_ = lean_ctor_get(v___x_4062_, 0);
v_isSharedCheck_4086_ = !lean_is_exclusive(v___x_4062_);
if (v_isSharedCheck_4086_ == 0)
{
v___x_4065_ = v___x_4062_;
v_isShared_4066_ = v_isSharedCheck_4086_;
goto v_resetjp_4064_;
}
else
{
lean_inc(v_a_4063_);
lean_dec(v___x_4062_);
v___x_4065_ = lean_box(0);
v_isShared_4066_ = v_isSharedCheck_4086_;
goto v_resetjp_4064_;
}
v_resetjp_4064_:
{
lean_object* v___y_4068_; lean_object* v___x_4077_; lean_object* v_size_4078_; lean_object* v_buckets_4079_; lean_object* v___x_4080_; lean_object* v___x_4081_; uint8_t v___x_4082_; 
v___x_4077_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(v___f_4059_, v_a_4063_);
v_size_4078_ = lean_ctor_get(v___x_4077_, 0);
lean_inc(v_size_4078_);
v_buckets_4079_ = lean_ctor_get(v___x_4077_, 1);
lean_inc_ref(v_buckets_4079_);
lean_dec_ref(v___x_4077_);
v___x_4080_ = lean_mk_empty_array_with_capacity(v_size_4078_);
lean_dec(v_size_4078_);
v___x_4081_ = lean_array_get_size(v_buckets_4079_);
v___x_4082_ = lean_nat_dec_lt(v___x_4060_, v___x_4081_);
if (v___x_4082_ == 0)
{
lean_dec_ref(v_buckets_4079_);
v___y_4068_ = v___x_4080_;
goto v___jp_4067_;
}
else
{
size_t v___x_4083_; size_t v___x_4084_; lean_object* v___x_4085_; 
v___x_4083_ = ((size_t)0ULL);
v___x_4084_ = lean_usize_of_nat(v___x_4081_);
v___x_4085_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_DirectImports_convertImportInfos_spec__5(v_buckets_4079_, v___x_4083_, v___x_4084_, v___x_4080_);
lean_dec_ref(v_buckets_4079_);
v___y_4068_ = v___x_4085_;
goto v___jp_4067_;
}
v___jp_4067_:
{
lean_object* v_r_4069_; size_t v_sz_4070_; size_t v___x_4071_; lean_object* v___x_4072_; lean_object* v___x_4073_; lean_object* v___x_4075_; 
v_r_4069_ = lean_box(1);
v_sz_4070_ = lean_array_size(v___y_4068_);
v___x_4071_ = ((size_t)0ULL);
v___x_4072_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_DirectImports_convertImportInfos_spec__2(v___y_4068_, v_sz_4070_, v___x_4071_, v_r_4069_);
lean_dec_ref(v___y_4068_);
v___x_4073_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4073_, 0, v_a_4063_);
lean_ctor_set(v___x_4073_, 1, v___x_4072_);
if (v_isShared_4066_ == 0)
{
lean_ctor_set(v___x_4065_, 0, v___x_4073_);
v___x_4075_ = v___x_4065_;
goto v_reusejp_4074_;
}
else
{
lean_object* v_reuseFailAlloc_4076_; 
v_reuseFailAlloc_4076_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4076_, 0, v___x_4073_);
v___x_4075_ = v_reuseFailAlloc_4076_;
goto v_reusejp_4074_;
}
v_reusejp_4074_:
{
return v___x_4075_;
}
}
}
}
else
{
lean_object* v_a_4087_; lean_object* v___x_4089_; uint8_t v_isShared_4090_; uint8_t v_isSharedCheck_4094_; 
v_a_4087_ = lean_ctor_get(v___x_4062_, 0);
v_isSharedCheck_4094_ = !lean_is_exclusive(v___x_4062_);
if (v_isSharedCheck_4094_ == 0)
{
v___x_4089_ = v___x_4062_;
v_isShared_4090_ = v_isSharedCheck_4094_;
goto v_resetjp_4088_;
}
else
{
lean_inc(v_a_4087_);
lean_dec(v___x_4062_);
v___x_4089_ = lean_box(0);
v_isShared_4090_ = v_isSharedCheck_4094_;
goto v_resetjp_4088_;
}
v_resetjp_4088_:
{
lean_object* v___x_4092_; 
if (v_isShared_4090_ == 0)
{
v___x_4092_ = v___x_4089_;
goto v_reusejp_4091_;
}
else
{
lean_object* v_reuseFailAlloc_4093_; 
v_reuseFailAlloc_4093_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4093_, 0, v_a_4087_);
v___x_4092_ = v_reuseFailAlloc_4093_;
goto v_reusejp_4091_;
}
v_reusejp_4091_:
{
return v___x_4092_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DirectImports_convertImportInfos___boxed(lean_object* v_infos_4095_, lean_object* v_a_4096_){
_start:
{
lean_object* v_res_4097_; 
v_res_4097_ = l_Lean_Server_DirectImports_convertImportInfos(v_infos_4095_);
lean_dec_ref(v_infos_4095_);
return v_res_4097_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1(lean_object* v_00_u03b2_4098_, lean_object* v_k_4099_, lean_object* v_v_4100_, lean_object* v_t_4101_, lean_object* v_hl_4102_){
_start:
{
lean_object* v___x_4103_; 
v___x_4103_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_4099_, v_v_4100_, v_t_4101_);
return v___x_4103_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3(lean_object* v_00_u03b2_4104_, lean_object* v_key_4105_, lean_object* v_xs_4106_){
_start:
{
lean_object* v___x_4107_; 
v___x_4107_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___redArg(v_key_4105_, v_xs_4106_);
return v___x_4107_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3___boxed(lean_object* v_00_u03b2_4108_, lean_object* v_key_4109_, lean_object* v_xs_4110_){
_start:
{
lean_object* v_res_4111_; 
v_res_4111_ = l_Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3(v_00_u03b2_4108_, v_key_4109_, v_xs_4110_);
lean_dec_ref(v_xs_4110_);
return v_res_4111_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4(lean_object* v_00_u03b2_4112_, lean_object* v_a_4113_, lean_object* v_m_4114_, lean_object* v_a_4115_){
_start:
{
lean_object* v___x_4116_; 
v___x_4116_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4___redArg(v_a_4113_, v_m_4114_, v_a_4115_);
return v___x_4116_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5(lean_object* v_00_u03b2_4117_, lean_object* v_key_4118_, lean_object* v_as_4119_, size_t v_sz_4120_, size_t v_i_4121_, lean_object* v_b_4122_){
_start:
{
lean_object* v___x_4123_; 
v___x_4123_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___redArg(v_key_4118_, v_as_4119_, v_sz_4120_, v_i_4121_, v_b_4122_);
return v___x_4123_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5___boxed(lean_object* v_00_u03b2_4124_, lean_object* v_key_4125_, lean_object* v_as_4126_, lean_object* v_sz_4127_, lean_object* v_i_4128_, lean_object* v_b_4129_){
_start:
{
size_t v_sz_boxed_4130_; size_t v_i_boxed_4131_; lean_object* v_res_4132_; 
v_sz_boxed_4130_ = lean_unbox_usize(v_sz_4127_);
lean_dec(v_sz_4127_);
v_i_boxed_4131_ = lean_unbox_usize(v_i_4128_);
lean_dec(v_i_4128_);
v_res_4132_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__5(v_00_u03b2_4124_, v_key_4125_, v_as_4126_, v_sz_boxed_4130_, v_i_boxed_4131_, v_b_4129_);
lean_dec_ref(v_as_4126_);
return v_res_4132_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_4133_, lean_object* v_a_4134_, lean_object* v_x_4135_){
_start:
{
uint8_t v___x_4136_; 
v___x_4136_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___redArg(v_a_4134_, v_x_4135_);
return v___x_4136_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5___boxed(lean_object* v_00_u03b2_4137_, lean_object* v_a_4138_, lean_object* v_x_4139_){
_start:
{
uint8_t v_res_4140_; lean_object* v_r_4141_; 
v_res_4140_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__5(v_00_u03b2_4137_, v_a_4138_, v_x_4139_);
lean_dec(v_x_4139_);
lean_dec(v_a_4138_);
v_r_4141_ = lean_box(v_res_4140_);
return v_r_4141_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_4142_, lean_object* v_data_4143_){
_start:
{
lean_object* v___x_4144_; 
v___x_4144_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6___redArg(v_data_4143_);
return v___x_4144_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7(lean_object* v_00_u03b2_4145_, lean_object* v_a_4146_, lean_object* v_a_4147_, lean_object* v_x_4148_){
_start:
{
lean_object* v___x_4149_; 
v___x_4149_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__7___redArg(v_a_4146_, v_a_4147_, v_x_4148_);
return v___x_4149_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9(lean_object* v_00_u03b2_4150_, lean_object* v_i_4151_, lean_object* v_source_4152_, lean_object* v_target_4153_){
_start:
{
lean_object* v___x_4154_; 
v___x_4154_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9___redArg(v_i_4151_, v_source_4152_, v_target_4153_);
return v___x_4154_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11(lean_object* v_00_u03b2_4155_, lean_object* v_x_4156_, lean_object* v_x_4157_){
_start:
{
lean_object* v___x_4158_; 
v___x_4158_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Server_DirectImports_convertImportInfos_spec__3_spec__4_spec__6_spec__9_spec__11___redArg(v_x_4156_, v_x_4157_);
return v___x_4158_;
}
}
LEAN_EXPORT uint8_t l_Lean_Server_TransientWorkerILean_hasRefs(lean_object* v_i_4159_){
_start:
{
lean_object* v_isSetupFailure_x3f_4160_; 
v_isSetupFailure_x3f_4160_ = lean_ctor_get(v_i_4159_, 3);
if (lean_obj_tag(v_isSetupFailure_x3f_4160_) == 0)
{
uint8_t v___x_4161_; 
v___x_4161_ = 0;
return v___x_4161_;
}
else
{
lean_object* v_val_4162_; uint8_t v___x_4163_; 
v_val_4162_ = lean_ctor_get(v_isSetupFailure_x3f_4160_, 0);
v___x_4163_ = lean_unbox(v_val_4162_);
if (v___x_4163_ == 0)
{
uint8_t v___x_4164_; 
v___x_4164_ = 1;
return v___x_4164_;
}
else
{
uint8_t v___x_4165_; 
v___x_4165_ = 0;
return v___x_4165_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_TransientWorkerILean_hasRefs___boxed(lean_object* v_i_4166_){
_start:
{
uint8_t v_res_4167_; lean_object* v_r_4168_; 
v_res_4167_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_i_4166_);
lean_dec_ref(v_i_4166_);
v_r_4168_ = lean_box(v_res_4167_);
return v_r_4168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_addIlean(lean_object* v_self_4174_, lean_object* v_path_4175_, lean_object* v_ilean_4176_){
_start:
{
lean_object* v_module_4178_; lean_object* v_directImports_4179_; lean_object* v_references_4180_; lean_object* v_decls_4181_; lean_object* v___x_4182_; 
v_module_4178_ = lean_ctor_get(v_ilean_4176_, 0);
lean_inc_n(v_module_4178_, 2);
v_directImports_4179_ = lean_ctor_get(v_ilean_4176_, 1);
lean_inc_ref(v_directImports_4179_);
v_references_4180_ = lean_ctor_get(v_ilean_4176_, 2);
lean_inc(v_references_4180_);
v_decls_4181_ = lean_ctor_get(v_ilean_4176_, 3);
lean_inc(v_decls_4181_);
lean_dec_ref(v_ilean_4176_);
v___x_4182_ = l_Lean_Server_documentUriFromModule_x3f(v_module_4178_);
if (lean_obj_tag(v___x_4182_) == 0)
{
lean_object* v_a_4183_; lean_object* v___x_4185_; uint8_t v_isShared_4186_; uint8_t v_isSharedCheck_4219_; 
v_a_4183_ = lean_ctor_get(v___x_4182_, 0);
v_isSharedCheck_4219_ = !lean_is_exclusive(v___x_4182_);
if (v_isSharedCheck_4219_ == 0)
{
v___x_4185_ = v___x_4182_;
v_isShared_4186_ = v_isSharedCheck_4219_;
goto v_resetjp_4184_;
}
else
{
lean_inc(v_a_4183_);
lean_dec(v___x_4182_);
v___x_4185_ = lean_box(0);
v_isShared_4186_ = v_isSharedCheck_4219_;
goto v_resetjp_4184_;
}
v_resetjp_4184_:
{
if (lean_obj_tag(v_a_4183_) == 1)
{
lean_object* v_val_4187_; lean_object* v___x_4188_; 
lean_del_object(v___x_4185_);
v_val_4187_ = lean_ctor_get(v_a_4183_, 0);
lean_inc(v_val_4187_);
lean_dec_ref_known(v_a_4183_, 1);
v___x_4188_ = l_Lean_Server_DirectImports_convertImportInfos(v_directImports_4179_);
lean_dec_ref(v_directImports_4179_);
if (lean_obj_tag(v___x_4188_) == 0)
{
lean_object* v_a_4189_; lean_object* v___x_4191_; uint8_t v_isShared_4192_; uint8_t v_isSharedCheck_4207_; 
v_a_4189_ = lean_ctor_get(v___x_4188_, 0);
v_isSharedCheck_4207_ = !lean_is_exclusive(v___x_4188_);
if (v_isSharedCheck_4207_ == 0)
{
v___x_4191_ = v___x_4188_;
v_isShared_4192_ = v_isSharedCheck_4207_;
goto v_resetjp_4190_;
}
else
{
lean_inc(v_a_4189_);
lean_dec(v___x_4188_);
v___x_4191_ = lean_box(0);
v_isShared_4192_ = v_isSharedCheck_4207_;
goto v_resetjp_4190_;
}
v_resetjp_4190_:
{
lean_object* v_ileans_4193_; lean_object* v_workers_4194_; lean_object* v___x_4196_; uint8_t v_isShared_4197_; uint8_t v_isSharedCheck_4206_; 
v_ileans_4193_ = lean_ctor_get(v_self_4174_, 0);
v_workers_4194_ = lean_ctor_get(v_self_4174_, 1);
v_isSharedCheck_4206_ = !lean_is_exclusive(v_self_4174_);
if (v_isSharedCheck_4206_ == 0)
{
v___x_4196_ = v_self_4174_;
v_isShared_4197_ = v_isSharedCheck_4206_;
goto v_resetjp_4195_;
}
else
{
lean_inc(v_workers_4194_);
lean_inc(v_ileans_4193_);
lean_dec(v_self_4174_);
v___x_4196_ = lean_box(0);
v_isShared_4197_ = v_isSharedCheck_4206_;
goto v_resetjp_4195_;
}
v_resetjp_4195_:
{
lean_object* v___x_4198_; lean_object* v___x_4199_; lean_object* v___x_4201_; 
v___x_4198_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4198_, 0, v_val_4187_);
lean_ctor_set(v___x_4198_, 1, v_path_4175_);
lean_ctor_set(v___x_4198_, 2, v_a_4189_);
lean_ctor_set(v___x_4198_, 3, v_references_4180_);
lean_ctor_set(v___x_4198_, 4, v_decls_4181_);
v___x_4199_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_module_4178_, v___x_4198_, v_ileans_4193_);
if (v_isShared_4197_ == 0)
{
lean_ctor_set(v___x_4196_, 0, v___x_4199_);
v___x_4201_ = v___x_4196_;
goto v_reusejp_4200_;
}
else
{
lean_object* v_reuseFailAlloc_4205_; 
v_reuseFailAlloc_4205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4205_, 0, v___x_4199_);
lean_ctor_set(v_reuseFailAlloc_4205_, 1, v_workers_4194_);
v___x_4201_ = v_reuseFailAlloc_4205_;
goto v_reusejp_4200_;
}
v_reusejp_4200_:
{
lean_object* v___x_4203_; 
if (v_isShared_4192_ == 0)
{
lean_ctor_set(v___x_4191_, 0, v___x_4201_);
v___x_4203_ = v___x_4191_;
goto v_reusejp_4202_;
}
else
{
lean_object* v_reuseFailAlloc_4204_; 
v_reuseFailAlloc_4204_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4204_, 0, v___x_4201_);
v___x_4203_ = v_reuseFailAlloc_4204_;
goto v_reusejp_4202_;
}
v_reusejp_4202_:
{
return v___x_4203_;
}
}
}
}
}
else
{
lean_object* v_a_4208_; lean_object* v___x_4210_; uint8_t v_isShared_4211_; uint8_t v_isSharedCheck_4215_; 
lean_dec(v_val_4187_);
lean_dec(v_decls_4181_);
lean_dec(v_references_4180_);
lean_dec(v_module_4178_);
lean_dec_ref(v_path_4175_);
lean_dec_ref(v_self_4174_);
v_a_4208_ = lean_ctor_get(v___x_4188_, 0);
v_isSharedCheck_4215_ = !lean_is_exclusive(v___x_4188_);
if (v_isSharedCheck_4215_ == 0)
{
v___x_4210_ = v___x_4188_;
v_isShared_4211_ = v_isSharedCheck_4215_;
goto v_resetjp_4209_;
}
else
{
lean_inc(v_a_4208_);
lean_dec(v___x_4188_);
v___x_4210_ = lean_box(0);
v_isShared_4211_ = v_isSharedCheck_4215_;
goto v_resetjp_4209_;
}
v_resetjp_4209_:
{
lean_object* v___x_4213_; 
if (v_isShared_4211_ == 0)
{
v___x_4213_ = v___x_4210_;
goto v_reusejp_4212_;
}
else
{
lean_object* v_reuseFailAlloc_4214_; 
v_reuseFailAlloc_4214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4214_, 0, v_a_4208_);
v___x_4213_ = v_reuseFailAlloc_4214_;
goto v_reusejp_4212_;
}
v_reusejp_4212_:
{
return v___x_4213_;
}
}
}
}
else
{
lean_object* v___x_4217_; 
lean_dec(v_a_4183_);
lean_dec(v_decls_4181_);
lean_dec(v_references_4180_);
lean_dec_ref(v_directImports_4179_);
lean_dec(v_module_4178_);
lean_dec_ref(v_path_4175_);
if (v_isShared_4186_ == 0)
{
lean_ctor_set(v___x_4185_, 0, v_self_4174_);
v___x_4217_ = v___x_4185_;
goto v_reusejp_4216_;
}
else
{
lean_object* v_reuseFailAlloc_4218_; 
v_reuseFailAlloc_4218_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4218_, 0, v_self_4174_);
v___x_4217_ = v_reuseFailAlloc_4218_;
goto v_reusejp_4216_;
}
v_reusejp_4216_:
{
return v___x_4217_;
}
}
}
}
else
{
lean_object* v_a_4220_; lean_object* v___x_4222_; uint8_t v_isShared_4223_; uint8_t v_isSharedCheck_4227_; 
lean_dec(v_decls_4181_);
lean_dec(v_references_4180_);
lean_dec_ref(v_directImports_4179_);
lean_dec(v_module_4178_);
lean_dec_ref(v_path_4175_);
lean_dec_ref(v_self_4174_);
v_a_4220_ = lean_ctor_get(v___x_4182_, 0);
v_isSharedCheck_4227_ = !lean_is_exclusive(v___x_4182_);
if (v_isSharedCheck_4227_ == 0)
{
v___x_4222_ = v___x_4182_;
v_isShared_4223_ = v_isSharedCheck_4227_;
goto v_resetjp_4221_;
}
else
{
lean_inc(v_a_4220_);
lean_dec(v___x_4182_);
v___x_4222_ = lean_box(0);
v_isShared_4223_ = v_isSharedCheck_4227_;
goto v_resetjp_4221_;
}
v_resetjp_4221_:
{
lean_object* v___x_4225_; 
if (v_isShared_4223_ == 0)
{
v___x_4225_ = v___x_4222_;
goto v_reusejp_4224_;
}
else
{
lean_object* v_reuseFailAlloc_4226_; 
v_reuseFailAlloc_4226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4226_, 0, v_a_4220_);
v___x_4225_ = v_reuseFailAlloc_4226_;
goto v_reusejp_4224_;
}
v_reusejp_4224_:
{
return v___x_4225_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_addIlean___boxed(lean_object* v_self_4228_, lean_object* v_path_4229_, lean_object* v_ilean_4230_, lean_object* v_a_4231_){
_start:
{
lean_object* v_res_4232_; 
v_res_4232_ = l_Lean_Server_References_addIlean(v_self_4228_, v_path_4229_, v_ilean_4230_);
return v_res_4232_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(lean_object* v_path_4233_, lean_object* v_t_4234_){
_start:
{
if (lean_obj_tag(v_t_4234_) == 0)
{
lean_object* v_v_4235_; lean_object* v_k_4236_; lean_object* v_l_4237_; lean_object* v_r_4238_; lean_object* v_ileanPath_4239_; uint8_t v___x_4240_; 
v_v_4235_ = lean_ctor_get(v_t_4234_, 2);
lean_inc(v_v_4235_);
v_k_4236_ = lean_ctor_get(v_t_4234_, 1);
lean_inc(v_k_4236_);
v_l_4237_ = lean_ctor_get(v_t_4234_, 3);
lean_inc(v_l_4237_);
v_r_4238_ = lean_ctor_get(v_t_4234_, 4);
lean_inc(v_r_4238_);
lean_dec_ref_known(v_t_4234_, 5);
v_ileanPath_4239_ = lean_ctor_get(v_v_4235_, 1);
v___x_4240_ = lean_string_dec_eq(v_ileanPath_4239_, v_path_4233_);
if (v___x_4240_ == 0)
{
lean_object* v_impl_4241_; lean_object* v_impl_4242_; lean_object* v___x_4243_; 
lean_dec(v_k_4236_);
lean_dec(v_v_4235_);
v_impl_4241_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_4233_, v_l_4237_);
v_impl_4242_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_4233_, v_r_4238_);
v___x_4243_ = l_Std_DTreeMap_Internal_Impl_link2___redArg(v_impl_4241_, v_impl_4242_);
return v___x_4243_;
}
else
{
lean_object* v_impl_4244_; lean_object* v_impl_4245_; lean_object* v___x_4246_; 
v_impl_4244_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_4233_, v_l_4237_);
v_impl_4245_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_4233_, v_r_4238_);
v___x_4246_ = l_Std_DTreeMap_Internal_Impl_link___redArg(v_k_4236_, v_v_4235_, v_impl_4244_, v_impl_4245_);
return v___x_4246_;
}
}
else
{
return v_t_4234_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg___boxed(lean_object* v_path_4247_, lean_object* v_t_4248_){
_start:
{
lean_object* v_res_4249_; 
v_res_4249_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_4247_, v_t_4248_);
lean_dec_ref(v_path_4247_);
return v_res_4249_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(lean_object* v_k_4250_, lean_object* v_t_4251_){
_start:
{
if (lean_obj_tag(v_t_4251_) == 0)
{
lean_object* v_k_4252_; lean_object* v_v_4253_; lean_object* v_l_4254_; lean_object* v_r_4255_; lean_object* v___x_4257_; uint8_t v_isShared_4258_; uint8_t v_isSharedCheck_4909_; 
v_k_4252_ = lean_ctor_get(v_t_4251_, 1);
v_v_4253_ = lean_ctor_get(v_t_4251_, 2);
v_l_4254_ = lean_ctor_get(v_t_4251_, 3);
v_r_4255_ = lean_ctor_get(v_t_4251_, 4);
v_isSharedCheck_4909_ = !lean_is_exclusive(v_t_4251_);
if (v_isSharedCheck_4909_ == 0)
{
lean_object* v_unused_4910_; 
v_unused_4910_ = lean_ctor_get(v_t_4251_, 0);
lean_dec(v_unused_4910_);
v___x_4257_ = v_t_4251_;
v_isShared_4258_ = v_isSharedCheck_4909_;
goto v_resetjp_4256_;
}
else
{
lean_inc(v_r_4255_);
lean_inc(v_l_4254_);
lean_inc(v_v_4253_);
lean_inc(v_k_4252_);
lean_dec(v_t_4251_);
v___x_4257_ = lean_box(0);
v_isShared_4258_ = v_isSharedCheck_4909_;
goto v_resetjp_4256_;
}
v_resetjp_4256_:
{
uint8_t v___x_4259_; 
v___x_4259_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4250_, v_k_4252_);
switch(v___x_4259_)
{
case 0:
{
lean_object* v_impl_4260_; lean_object* v___x_4261_; 
v_impl_4260_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_4250_, v_l_4254_);
v___x_4261_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_4260_) == 0)
{
if (lean_obj_tag(v_r_4255_) == 0)
{
lean_object* v_size_4262_; lean_object* v_size_4263_; lean_object* v_k_4264_; lean_object* v_v_4265_; lean_object* v_l_4266_; lean_object* v_r_4267_; lean_object* v___x_4268_; lean_object* v___x_4269_; uint8_t v___x_4270_; 
v_size_4262_ = lean_ctor_get(v_impl_4260_, 0);
v_size_4263_ = lean_ctor_get(v_r_4255_, 0);
v_k_4264_ = lean_ctor_get(v_r_4255_, 1);
v_v_4265_ = lean_ctor_get(v_r_4255_, 2);
v_l_4266_ = lean_ctor_get(v_r_4255_, 3);
lean_inc(v_l_4266_);
v_r_4267_ = lean_ctor_get(v_r_4255_, 4);
v___x_4268_ = lean_unsigned_to_nat(3u);
v___x_4269_ = lean_nat_mul(v___x_4268_, v_size_4262_);
v___x_4270_ = lean_nat_dec_lt(v___x_4269_, v_size_4263_);
lean_dec(v___x_4269_);
if (v___x_4270_ == 0)
{
lean_object* v___x_4271_; lean_object* v___x_4272_; lean_object* v___x_4274_; 
lean_dec(v_l_4266_);
v___x_4271_ = lean_nat_add(v___x_4261_, v_size_4262_);
v___x_4272_ = lean_nat_add(v___x_4271_, v_size_4263_);
lean_dec(v___x_4271_);
if (v_isShared_4258_ == 0)
{
lean_ctor_set(v___x_4257_, 3, v_impl_4260_);
lean_ctor_set(v___x_4257_, 0, v___x_4272_);
v___x_4274_ = v___x_4257_;
goto v_reusejp_4273_;
}
else
{
lean_object* v_reuseFailAlloc_4275_; 
v_reuseFailAlloc_4275_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4275_, 0, v___x_4272_);
lean_ctor_set(v_reuseFailAlloc_4275_, 1, v_k_4252_);
lean_ctor_set(v_reuseFailAlloc_4275_, 2, v_v_4253_);
lean_ctor_set(v_reuseFailAlloc_4275_, 3, v_impl_4260_);
lean_ctor_set(v_reuseFailAlloc_4275_, 4, v_r_4255_);
v___x_4274_ = v_reuseFailAlloc_4275_;
goto v_reusejp_4273_;
}
v_reusejp_4273_:
{
return v___x_4274_;
}
}
else
{
lean_object* v___x_4277_; uint8_t v_isShared_4278_; uint8_t v_isSharedCheck_4339_; 
lean_inc(v_r_4267_);
lean_inc(v_v_4265_);
lean_inc(v_k_4264_);
lean_inc(v_size_4263_);
v_isSharedCheck_4339_ = !lean_is_exclusive(v_r_4255_);
if (v_isSharedCheck_4339_ == 0)
{
lean_object* v_unused_4340_; lean_object* v_unused_4341_; lean_object* v_unused_4342_; lean_object* v_unused_4343_; lean_object* v_unused_4344_; 
v_unused_4340_ = lean_ctor_get(v_r_4255_, 4);
lean_dec(v_unused_4340_);
v_unused_4341_ = lean_ctor_get(v_r_4255_, 3);
lean_dec(v_unused_4341_);
v_unused_4342_ = lean_ctor_get(v_r_4255_, 2);
lean_dec(v_unused_4342_);
v_unused_4343_ = lean_ctor_get(v_r_4255_, 1);
lean_dec(v_unused_4343_);
v_unused_4344_ = lean_ctor_get(v_r_4255_, 0);
lean_dec(v_unused_4344_);
v___x_4277_ = v_r_4255_;
v_isShared_4278_ = v_isSharedCheck_4339_;
goto v_resetjp_4276_;
}
else
{
lean_dec(v_r_4255_);
v___x_4277_ = lean_box(0);
v_isShared_4278_ = v_isSharedCheck_4339_;
goto v_resetjp_4276_;
}
v_resetjp_4276_:
{
lean_object* v_size_4279_; lean_object* v_k_4280_; lean_object* v_v_4281_; lean_object* v_l_4282_; lean_object* v_r_4283_; lean_object* v_size_4284_; lean_object* v___x_4285_; lean_object* v___x_4286_; uint8_t v___x_4287_; 
v_size_4279_ = lean_ctor_get(v_l_4266_, 0);
v_k_4280_ = lean_ctor_get(v_l_4266_, 1);
v_v_4281_ = lean_ctor_get(v_l_4266_, 2);
v_l_4282_ = lean_ctor_get(v_l_4266_, 3);
v_r_4283_ = lean_ctor_get(v_l_4266_, 4);
v_size_4284_ = lean_ctor_get(v_r_4267_, 0);
v___x_4285_ = lean_unsigned_to_nat(2u);
v___x_4286_ = lean_nat_mul(v___x_4285_, v_size_4284_);
v___x_4287_ = lean_nat_dec_lt(v_size_4279_, v___x_4286_);
lean_dec(v___x_4286_);
if (v___x_4287_ == 0)
{
lean_object* v___x_4289_; uint8_t v_isShared_4290_; uint8_t v_isSharedCheck_4315_; 
lean_inc(v_r_4283_);
lean_inc(v_l_4282_);
lean_inc(v_v_4281_);
lean_inc(v_k_4280_);
v_isSharedCheck_4315_ = !lean_is_exclusive(v_l_4266_);
if (v_isSharedCheck_4315_ == 0)
{
lean_object* v_unused_4316_; lean_object* v_unused_4317_; lean_object* v_unused_4318_; lean_object* v_unused_4319_; lean_object* v_unused_4320_; 
v_unused_4316_ = lean_ctor_get(v_l_4266_, 4);
lean_dec(v_unused_4316_);
v_unused_4317_ = lean_ctor_get(v_l_4266_, 3);
lean_dec(v_unused_4317_);
v_unused_4318_ = lean_ctor_get(v_l_4266_, 2);
lean_dec(v_unused_4318_);
v_unused_4319_ = lean_ctor_get(v_l_4266_, 1);
lean_dec(v_unused_4319_);
v_unused_4320_ = lean_ctor_get(v_l_4266_, 0);
lean_dec(v_unused_4320_);
v___x_4289_ = v_l_4266_;
v_isShared_4290_ = v_isSharedCheck_4315_;
goto v_resetjp_4288_;
}
else
{
lean_dec(v_l_4266_);
v___x_4289_ = lean_box(0);
v_isShared_4290_ = v_isSharedCheck_4315_;
goto v_resetjp_4288_;
}
v_resetjp_4288_:
{
lean_object* v___x_4291_; lean_object* v___x_4292_; lean_object* v___y_4294_; lean_object* v___y_4295_; lean_object* v___y_4296_; lean_object* v___y_4305_; 
v___x_4291_ = lean_nat_add(v___x_4261_, v_size_4262_);
v___x_4292_ = lean_nat_add(v___x_4291_, v_size_4263_);
lean_dec(v_size_4263_);
if (lean_obj_tag(v_l_4282_) == 0)
{
lean_object* v_size_4313_; 
v_size_4313_ = lean_ctor_get(v_l_4282_, 0);
lean_inc(v_size_4313_);
v___y_4305_ = v_size_4313_;
goto v___jp_4304_;
}
else
{
lean_object* v___x_4314_; 
v___x_4314_ = lean_unsigned_to_nat(0u);
v___y_4305_ = v___x_4314_;
goto v___jp_4304_;
}
v___jp_4293_:
{
lean_object* v___x_4297_; lean_object* v___x_4299_; 
v___x_4297_ = lean_nat_add(v___y_4294_, v___y_4296_);
lean_dec(v___y_4296_);
lean_dec(v___y_4294_);
if (v_isShared_4290_ == 0)
{
lean_ctor_set(v___x_4289_, 4, v_r_4267_);
lean_ctor_set(v___x_4289_, 3, v_r_4283_);
lean_ctor_set(v___x_4289_, 2, v_v_4265_);
lean_ctor_set(v___x_4289_, 1, v_k_4264_);
lean_ctor_set(v___x_4289_, 0, v___x_4297_);
v___x_4299_ = v___x_4289_;
goto v_reusejp_4298_;
}
else
{
lean_object* v_reuseFailAlloc_4303_; 
v_reuseFailAlloc_4303_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4303_, 0, v___x_4297_);
lean_ctor_set(v_reuseFailAlloc_4303_, 1, v_k_4264_);
lean_ctor_set(v_reuseFailAlloc_4303_, 2, v_v_4265_);
lean_ctor_set(v_reuseFailAlloc_4303_, 3, v_r_4283_);
lean_ctor_set(v_reuseFailAlloc_4303_, 4, v_r_4267_);
v___x_4299_ = v_reuseFailAlloc_4303_;
goto v_reusejp_4298_;
}
v_reusejp_4298_:
{
lean_object* v___x_4301_; 
if (v_isShared_4278_ == 0)
{
lean_ctor_set(v___x_4277_, 4, v___x_4299_);
lean_ctor_set(v___x_4277_, 3, v___y_4295_);
lean_ctor_set(v___x_4277_, 2, v_v_4281_);
lean_ctor_set(v___x_4277_, 1, v_k_4280_);
lean_ctor_set(v___x_4277_, 0, v___x_4292_);
v___x_4301_ = v___x_4277_;
goto v_reusejp_4300_;
}
else
{
lean_object* v_reuseFailAlloc_4302_; 
v_reuseFailAlloc_4302_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4302_, 0, v___x_4292_);
lean_ctor_set(v_reuseFailAlloc_4302_, 1, v_k_4280_);
lean_ctor_set(v_reuseFailAlloc_4302_, 2, v_v_4281_);
lean_ctor_set(v_reuseFailAlloc_4302_, 3, v___y_4295_);
lean_ctor_set(v_reuseFailAlloc_4302_, 4, v___x_4299_);
v___x_4301_ = v_reuseFailAlloc_4302_;
goto v_reusejp_4300_;
}
v_reusejp_4300_:
{
return v___x_4301_;
}
}
}
v___jp_4304_:
{
lean_object* v___x_4306_; lean_object* v___x_4308_; 
v___x_4306_ = lean_nat_add(v___x_4291_, v___y_4305_);
lean_dec(v___y_4305_);
lean_dec(v___x_4291_);
if (v_isShared_4258_ == 0)
{
lean_ctor_set(v___x_4257_, 4, v_l_4282_);
lean_ctor_set(v___x_4257_, 3, v_impl_4260_);
lean_ctor_set(v___x_4257_, 0, v___x_4306_);
v___x_4308_ = v___x_4257_;
goto v_reusejp_4307_;
}
else
{
lean_object* v_reuseFailAlloc_4312_; 
v_reuseFailAlloc_4312_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4312_, 0, v___x_4306_);
lean_ctor_set(v_reuseFailAlloc_4312_, 1, v_k_4252_);
lean_ctor_set(v_reuseFailAlloc_4312_, 2, v_v_4253_);
lean_ctor_set(v_reuseFailAlloc_4312_, 3, v_impl_4260_);
lean_ctor_set(v_reuseFailAlloc_4312_, 4, v_l_4282_);
v___x_4308_ = v_reuseFailAlloc_4312_;
goto v_reusejp_4307_;
}
v_reusejp_4307_:
{
lean_object* v___x_4309_; 
v___x_4309_ = lean_nat_add(v___x_4261_, v_size_4284_);
if (lean_obj_tag(v_r_4283_) == 0)
{
lean_object* v_size_4310_; 
v_size_4310_ = lean_ctor_get(v_r_4283_, 0);
lean_inc(v_size_4310_);
v___y_4294_ = v___x_4309_;
v___y_4295_ = v___x_4308_;
v___y_4296_ = v_size_4310_;
goto v___jp_4293_;
}
else
{
lean_object* v___x_4311_; 
v___x_4311_ = lean_unsigned_to_nat(0u);
v___y_4294_ = v___x_4309_;
v___y_4295_ = v___x_4308_;
v___y_4296_ = v___x_4311_;
goto v___jp_4293_;
}
}
}
}
}
else
{
lean_object* v___x_4321_; lean_object* v___x_4322_; lean_object* v___x_4323_; lean_object* v___x_4325_; 
lean_del_object(v___x_4257_);
v___x_4321_ = lean_nat_add(v___x_4261_, v_size_4262_);
v___x_4322_ = lean_nat_add(v___x_4321_, v_size_4263_);
lean_dec(v_size_4263_);
v___x_4323_ = lean_nat_add(v___x_4321_, v_size_4279_);
lean_dec(v___x_4321_);
lean_inc_ref(v_impl_4260_);
if (v_isShared_4278_ == 0)
{
lean_ctor_set(v___x_4277_, 4, v_l_4266_);
lean_ctor_set(v___x_4277_, 3, v_impl_4260_);
lean_ctor_set(v___x_4277_, 2, v_v_4253_);
lean_ctor_set(v___x_4277_, 1, v_k_4252_);
lean_ctor_set(v___x_4277_, 0, v___x_4323_);
v___x_4325_ = v___x_4277_;
goto v_reusejp_4324_;
}
else
{
lean_object* v_reuseFailAlloc_4338_; 
v_reuseFailAlloc_4338_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4338_, 0, v___x_4323_);
lean_ctor_set(v_reuseFailAlloc_4338_, 1, v_k_4252_);
lean_ctor_set(v_reuseFailAlloc_4338_, 2, v_v_4253_);
lean_ctor_set(v_reuseFailAlloc_4338_, 3, v_impl_4260_);
lean_ctor_set(v_reuseFailAlloc_4338_, 4, v_l_4266_);
v___x_4325_ = v_reuseFailAlloc_4338_;
goto v_reusejp_4324_;
}
v_reusejp_4324_:
{
lean_object* v___x_4327_; uint8_t v_isShared_4328_; uint8_t v_isSharedCheck_4332_; 
v_isSharedCheck_4332_ = !lean_is_exclusive(v_impl_4260_);
if (v_isSharedCheck_4332_ == 0)
{
lean_object* v_unused_4333_; lean_object* v_unused_4334_; lean_object* v_unused_4335_; lean_object* v_unused_4336_; lean_object* v_unused_4337_; 
v_unused_4333_ = lean_ctor_get(v_impl_4260_, 4);
lean_dec(v_unused_4333_);
v_unused_4334_ = lean_ctor_get(v_impl_4260_, 3);
lean_dec(v_unused_4334_);
v_unused_4335_ = lean_ctor_get(v_impl_4260_, 2);
lean_dec(v_unused_4335_);
v_unused_4336_ = lean_ctor_get(v_impl_4260_, 1);
lean_dec(v_unused_4336_);
v_unused_4337_ = lean_ctor_get(v_impl_4260_, 0);
lean_dec(v_unused_4337_);
v___x_4327_ = v_impl_4260_;
v_isShared_4328_ = v_isSharedCheck_4332_;
goto v_resetjp_4326_;
}
else
{
lean_dec(v_impl_4260_);
v___x_4327_ = lean_box(0);
v_isShared_4328_ = v_isSharedCheck_4332_;
goto v_resetjp_4326_;
}
v_resetjp_4326_:
{
lean_object* v___x_4330_; 
if (v_isShared_4328_ == 0)
{
lean_ctor_set(v___x_4327_, 4, v_r_4267_);
lean_ctor_set(v___x_4327_, 3, v___x_4325_);
lean_ctor_set(v___x_4327_, 2, v_v_4265_);
lean_ctor_set(v___x_4327_, 1, v_k_4264_);
lean_ctor_set(v___x_4327_, 0, v___x_4322_);
v___x_4330_ = v___x_4327_;
goto v_reusejp_4329_;
}
else
{
lean_object* v_reuseFailAlloc_4331_; 
v_reuseFailAlloc_4331_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4331_, 0, v___x_4322_);
lean_ctor_set(v_reuseFailAlloc_4331_, 1, v_k_4264_);
lean_ctor_set(v_reuseFailAlloc_4331_, 2, v_v_4265_);
lean_ctor_set(v_reuseFailAlloc_4331_, 3, v___x_4325_);
lean_ctor_set(v_reuseFailAlloc_4331_, 4, v_r_4267_);
v___x_4330_ = v_reuseFailAlloc_4331_;
goto v_reusejp_4329_;
}
v_reusejp_4329_:
{
return v___x_4330_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_4345_; lean_object* v___x_4346_; lean_object* v___x_4348_; 
v_size_4345_ = lean_ctor_get(v_impl_4260_, 0);
v___x_4346_ = lean_nat_add(v___x_4261_, v_size_4345_);
if (v_isShared_4258_ == 0)
{
lean_ctor_set(v___x_4257_, 3, v_impl_4260_);
lean_ctor_set(v___x_4257_, 0, v___x_4346_);
v___x_4348_ = v___x_4257_;
goto v_reusejp_4347_;
}
else
{
lean_object* v_reuseFailAlloc_4349_; 
v_reuseFailAlloc_4349_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4349_, 0, v___x_4346_);
lean_ctor_set(v_reuseFailAlloc_4349_, 1, v_k_4252_);
lean_ctor_set(v_reuseFailAlloc_4349_, 2, v_v_4253_);
lean_ctor_set(v_reuseFailAlloc_4349_, 3, v_impl_4260_);
lean_ctor_set(v_reuseFailAlloc_4349_, 4, v_r_4255_);
v___x_4348_ = v_reuseFailAlloc_4349_;
goto v_reusejp_4347_;
}
v_reusejp_4347_:
{
return v___x_4348_;
}
}
}
else
{
if (lean_obj_tag(v_r_4255_) == 0)
{
lean_object* v_l_4350_; 
v_l_4350_ = lean_ctor_get(v_r_4255_, 3);
lean_inc(v_l_4350_);
if (lean_obj_tag(v_l_4350_) == 0)
{
lean_object* v_r_4351_; 
v_r_4351_ = lean_ctor_get(v_r_4255_, 4);
lean_inc(v_r_4351_);
if (lean_obj_tag(v_r_4351_) == 0)
{
lean_object* v_size_4352_; lean_object* v_k_4353_; lean_object* v_v_4354_; lean_object* v___x_4356_; uint8_t v_isShared_4357_; uint8_t v_isSharedCheck_4367_; 
v_size_4352_ = lean_ctor_get(v_r_4255_, 0);
v_k_4353_ = lean_ctor_get(v_r_4255_, 1);
v_v_4354_ = lean_ctor_get(v_r_4255_, 2);
v_isSharedCheck_4367_ = !lean_is_exclusive(v_r_4255_);
if (v_isSharedCheck_4367_ == 0)
{
lean_object* v_unused_4368_; lean_object* v_unused_4369_; 
v_unused_4368_ = lean_ctor_get(v_r_4255_, 4);
lean_dec(v_unused_4368_);
v_unused_4369_ = lean_ctor_get(v_r_4255_, 3);
lean_dec(v_unused_4369_);
v___x_4356_ = v_r_4255_;
v_isShared_4357_ = v_isSharedCheck_4367_;
goto v_resetjp_4355_;
}
else
{
lean_inc(v_v_4354_);
lean_inc(v_k_4353_);
lean_inc(v_size_4352_);
lean_dec(v_r_4255_);
v___x_4356_ = lean_box(0);
v_isShared_4357_ = v_isSharedCheck_4367_;
goto v_resetjp_4355_;
}
v_resetjp_4355_:
{
lean_object* v_size_4358_; lean_object* v___x_4359_; lean_object* v___x_4360_; lean_object* v___x_4362_; 
v_size_4358_ = lean_ctor_get(v_l_4350_, 0);
v___x_4359_ = lean_nat_add(v___x_4261_, v_size_4352_);
lean_dec(v_size_4352_);
v___x_4360_ = lean_nat_add(v___x_4261_, v_size_4358_);
if (v_isShared_4357_ == 0)
{
lean_ctor_set(v___x_4356_, 4, v_l_4350_);
lean_ctor_set(v___x_4356_, 3, v_impl_4260_);
lean_ctor_set(v___x_4356_, 2, v_v_4253_);
lean_ctor_set(v___x_4356_, 1, v_k_4252_);
lean_ctor_set(v___x_4356_, 0, v___x_4360_);
v___x_4362_ = v___x_4356_;
goto v_reusejp_4361_;
}
else
{
lean_object* v_reuseFailAlloc_4366_; 
v_reuseFailAlloc_4366_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4366_, 0, v___x_4360_);
lean_ctor_set(v_reuseFailAlloc_4366_, 1, v_k_4252_);
lean_ctor_set(v_reuseFailAlloc_4366_, 2, v_v_4253_);
lean_ctor_set(v_reuseFailAlloc_4366_, 3, v_impl_4260_);
lean_ctor_set(v_reuseFailAlloc_4366_, 4, v_l_4350_);
v___x_4362_ = v_reuseFailAlloc_4366_;
goto v_reusejp_4361_;
}
v_reusejp_4361_:
{
lean_object* v___x_4364_; 
if (v_isShared_4258_ == 0)
{
lean_ctor_set(v___x_4257_, 4, v_r_4351_);
lean_ctor_set(v___x_4257_, 3, v___x_4362_);
lean_ctor_set(v___x_4257_, 2, v_v_4354_);
lean_ctor_set(v___x_4257_, 1, v_k_4353_);
lean_ctor_set(v___x_4257_, 0, v___x_4359_);
v___x_4364_ = v___x_4257_;
goto v_reusejp_4363_;
}
else
{
lean_object* v_reuseFailAlloc_4365_; 
v_reuseFailAlloc_4365_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4365_, 0, v___x_4359_);
lean_ctor_set(v_reuseFailAlloc_4365_, 1, v_k_4353_);
lean_ctor_set(v_reuseFailAlloc_4365_, 2, v_v_4354_);
lean_ctor_set(v_reuseFailAlloc_4365_, 3, v___x_4362_);
lean_ctor_set(v_reuseFailAlloc_4365_, 4, v_r_4351_);
v___x_4364_ = v_reuseFailAlloc_4365_;
goto v_reusejp_4363_;
}
v_reusejp_4363_:
{
return v___x_4364_;
}
}
}
}
else
{
lean_object* v_k_4370_; lean_object* v_v_4371_; lean_object* v___x_4373_; uint8_t v_isShared_4374_; uint8_t v_isSharedCheck_4394_; 
v_k_4370_ = lean_ctor_get(v_r_4255_, 1);
v_v_4371_ = lean_ctor_get(v_r_4255_, 2);
v_isSharedCheck_4394_ = !lean_is_exclusive(v_r_4255_);
if (v_isSharedCheck_4394_ == 0)
{
lean_object* v_unused_4395_; lean_object* v_unused_4396_; lean_object* v_unused_4397_; 
v_unused_4395_ = lean_ctor_get(v_r_4255_, 4);
lean_dec(v_unused_4395_);
v_unused_4396_ = lean_ctor_get(v_r_4255_, 3);
lean_dec(v_unused_4396_);
v_unused_4397_ = lean_ctor_get(v_r_4255_, 0);
lean_dec(v_unused_4397_);
v___x_4373_ = v_r_4255_;
v_isShared_4374_ = v_isSharedCheck_4394_;
goto v_resetjp_4372_;
}
else
{
lean_inc(v_v_4371_);
lean_inc(v_k_4370_);
lean_dec(v_r_4255_);
v___x_4373_ = lean_box(0);
v_isShared_4374_ = v_isSharedCheck_4394_;
goto v_resetjp_4372_;
}
v_resetjp_4372_:
{
lean_object* v_k_4375_; lean_object* v_v_4376_; lean_object* v___x_4378_; uint8_t v_isShared_4379_; uint8_t v_isSharedCheck_4390_; 
v_k_4375_ = lean_ctor_get(v_l_4350_, 1);
v_v_4376_ = lean_ctor_get(v_l_4350_, 2);
v_isSharedCheck_4390_ = !lean_is_exclusive(v_l_4350_);
if (v_isSharedCheck_4390_ == 0)
{
lean_object* v_unused_4391_; lean_object* v_unused_4392_; lean_object* v_unused_4393_; 
v_unused_4391_ = lean_ctor_get(v_l_4350_, 4);
lean_dec(v_unused_4391_);
v_unused_4392_ = lean_ctor_get(v_l_4350_, 3);
lean_dec(v_unused_4392_);
v_unused_4393_ = lean_ctor_get(v_l_4350_, 0);
lean_dec(v_unused_4393_);
v___x_4378_ = v_l_4350_;
v_isShared_4379_ = v_isSharedCheck_4390_;
goto v_resetjp_4377_;
}
else
{
lean_inc(v_v_4376_);
lean_inc(v_k_4375_);
lean_dec(v_l_4350_);
v___x_4378_ = lean_box(0);
v_isShared_4379_ = v_isSharedCheck_4390_;
goto v_resetjp_4377_;
}
v_resetjp_4377_:
{
lean_object* v___x_4380_; lean_object* v___x_4382_; 
v___x_4380_ = lean_unsigned_to_nat(3u);
if (v_isShared_4379_ == 0)
{
lean_ctor_set(v___x_4378_, 4, v_r_4351_);
lean_ctor_set(v___x_4378_, 3, v_r_4351_);
lean_ctor_set(v___x_4378_, 2, v_v_4253_);
lean_ctor_set(v___x_4378_, 1, v_k_4252_);
lean_ctor_set(v___x_4378_, 0, v___x_4261_);
v___x_4382_ = v___x_4378_;
goto v_reusejp_4381_;
}
else
{
lean_object* v_reuseFailAlloc_4389_; 
v_reuseFailAlloc_4389_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4389_, 0, v___x_4261_);
lean_ctor_set(v_reuseFailAlloc_4389_, 1, v_k_4252_);
lean_ctor_set(v_reuseFailAlloc_4389_, 2, v_v_4253_);
lean_ctor_set(v_reuseFailAlloc_4389_, 3, v_r_4351_);
lean_ctor_set(v_reuseFailAlloc_4389_, 4, v_r_4351_);
v___x_4382_ = v_reuseFailAlloc_4389_;
goto v_reusejp_4381_;
}
v_reusejp_4381_:
{
lean_object* v___x_4384_; 
if (v_isShared_4374_ == 0)
{
lean_ctor_set(v___x_4373_, 3, v_r_4351_);
lean_ctor_set(v___x_4373_, 0, v___x_4261_);
v___x_4384_ = v___x_4373_;
goto v_reusejp_4383_;
}
else
{
lean_object* v_reuseFailAlloc_4388_; 
v_reuseFailAlloc_4388_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4388_, 0, v___x_4261_);
lean_ctor_set(v_reuseFailAlloc_4388_, 1, v_k_4370_);
lean_ctor_set(v_reuseFailAlloc_4388_, 2, v_v_4371_);
lean_ctor_set(v_reuseFailAlloc_4388_, 3, v_r_4351_);
lean_ctor_set(v_reuseFailAlloc_4388_, 4, v_r_4351_);
v___x_4384_ = v_reuseFailAlloc_4388_;
goto v_reusejp_4383_;
}
v_reusejp_4383_:
{
lean_object* v___x_4386_; 
if (v_isShared_4258_ == 0)
{
lean_ctor_set(v___x_4257_, 4, v___x_4384_);
lean_ctor_set(v___x_4257_, 3, v___x_4382_);
lean_ctor_set(v___x_4257_, 2, v_v_4376_);
lean_ctor_set(v___x_4257_, 1, v_k_4375_);
lean_ctor_set(v___x_4257_, 0, v___x_4380_);
v___x_4386_ = v___x_4257_;
goto v_reusejp_4385_;
}
else
{
lean_object* v_reuseFailAlloc_4387_; 
v_reuseFailAlloc_4387_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4387_, 0, v___x_4380_);
lean_ctor_set(v_reuseFailAlloc_4387_, 1, v_k_4375_);
lean_ctor_set(v_reuseFailAlloc_4387_, 2, v_v_4376_);
lean_ctor_set(v_reuseFailAlloc_4387_, 3, v___x_4382_);
lean_ctor_set(v_reuseFailAlloc_4387_, 4, v___x_4384_);
v___x_4386_ = v_reuseFailAlloc_4387_;
goto v_reusejp_4385_;
}
v_reusejp_4385_:
{
return v___x_4386_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_4398_; 
v_r_4398_ = lean_ctor_get(v_r_4255_, 4);
lean_inc(v_r_4398_);
if (lean_obj_tag(v_r_4398_) == 0)
{
lean_object* v_k_4399_; lean_object* v_v_4400_; lean_object* v___x_4402_; uint8_t v_isShared_4403_; uint8_t v_isSharedCheck_4411_; 
v_k_4399_ = lean_ctor_get(v_r_4255_, 1);
v_v_4400_ = lean_ctor_get(v_r_4255_, 2);
v_isSharedCheck_4411_ = !lean_is_exclusive(v_r_4255_);
if (v_isSharedCheck_4411_ == 0)
{
lean_object* v_unused_4412_; lean_object* v_unused_4413_; lean_object* v_unused_4414_; 
v_unused_4412_ = lean_ctor_get(v_r_4255_, 4);
lean_dec(v_unused_4412_);
v_unused_4413_ = lean_ctor_get(v_r_4255_, 3);
lean_dec(v_unused_4413_);
v_unused_4414_ = lean_ctor_get(v_r_4255_, 0);
lean_dec(v_unused_4414_);
v___x_4402_ = v_r_4255_;
v_isShared_4403_ = v_isSharedCheck_4411_;
goto v_resetjp_4401_;
}
else
{
lean_inc(v_v_4400_);
lean_inc(v_k_4399_);
lean_dec(v_r_4255_);
v___x_4402_ = lean_box(0);
v_isShared_4403_ = v_isSharedCheck_4411_;
goto v_resetjp_4401_;
}
v_resetjp_4401_:
{
lean_object* v___x_4404_; lean_object* v___x_4406_; 
v___x_4404_ = lean_unsigned_to_nat(3u);
if (v_isShared_4403_ == 0)
{
lean_ctor_set(v___x_4402_, 4, v_l_4350_);
lean_ctor_set(v___x_4402_, 2, v_v_4253_);
lean_ctor_set(v___x_4402_, 1, v_k_4252_);
lean_ctor_set(v___x_4402_, 0, v___x_4261_);
v___x_4406_ = v___x_4402_;
goto v_reusejp_4405_;
}
else
{
lean_object* v_reuseFailAlloc_4410_; 
v_reuseFailAlloc_4410_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4410_, 0, v___x_4261_);
lean_ctor_set(v_reuseFailAlloc_4410_, 1, v_k_4252_);
lean_ctor_set(v_reuseFailAlloc_4410_, 2, v_v_4253_);
lean_ctor_set(v_reuseFailAlloc_4410_, 3, v_l_4350_);
lean_ctor_set(v_reuseFailAlloc_4410_, 4, v_l_4350_);
v___x_4406_ = v_reuseFailAlloc_4410_;
goto v_reusejp_4405_;
}
v_reusejp_4405_:
{
lean_object* v___x_4408_; 
if (v_isShared_4258_ == 0)
{
lean_ctor_set(v___x_4257_, 4, v_r_4398_);
lean_ctor_set(v___x_4257_, 3, v___x_4406_);
lean_ctor_set(v___x_4257_, 2, v_v_4400_);
lean_ctor_set(v___x_4257_, 1, v_k_4399_);
lean_ctor_set(v___x_4257_, 0, v___x_4404_);
v___x_4408_ = v___x_4257_;
goto v_reusejp_4407_;
}
else
{
lean_object* v_reuseFailAlloc_4409_; 
v_reuseFailAlloc_4409_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4409_, 0, v___x_4404_);
lean_ctor_set(v_reuseFailAlloc_4409_, 1, v_k_4399_);
lean_ctor_set(v_reuseFailAlloc_4409_, 2, v_v_4400_);
lean_ctor_set(v_reuseFailAlloc_4409_, 3, v___x_4406_);
lean_ctor_set(v_reuseFailAlloc_4409_, 4, v_r_4398_);
v___x_4408_ = v_reuseFailAlloc_4409_;
goto v_reusejp_4407_;
}
v_reusejp_4407_:
{
return v___x_4408_;
}
}
}
}
else
{
lean_object* v_size_4415_; lean_object* v_k_4416_; lean_object* v_v_4417_; lean_object* v___x_4419_; uint8_t v_isShared_4420_; uint8_t v_isSharedCheck_4428_; 
v_size_4415_ = lean_ctor_get(v_r_4255_, 0);
v_k_4416_ = lean_ctor_get(v_r_4255_, 1);
v_v_4417_ = lean_ctor_get(v_r_4255_, 2);
v_isSharedCheck_4428_ = !lean_is_exclusive(v_r_4255_);
if (v_isSharedCheck_4428_ == 0)
{
lean_object* v_unused_4429_; lean_object* v_unused_4430_; 
v_unused_4429_ = lean_ctor_get(v_r_4255_, 4);
lean_dec(v_unused_4429_);
v_unused_4430_ = lean_ctor_get(v_r_4255_, 3);
lean_dec(v_unused_4430_);
v___x_4419_ = v_r_4255_;
v_isShared_4420_ = v_isSharedCheck_4428_;
goto v_resetjp_4418_;
}
else
{
lean_inc(v_v_4417_);
lean_inc(v_k_4416_);
lean_inc(v_size_4415_);
lean_dec(v_r_4255_);
v___x_4419_ = lean_box(0);
v_isShared_4420_ = v_isSharedCheck_4428_;
goto v_resetjp_4418_;
}
v_resetjp_4418_:
{
lean_object* v___x_4422_; 
if (v_isShared_4420_ == 0)
{
lean_ctor_set(v___x_4419_, 3, v_r_4398_);
v___x_4422_ = v___x_4419_;
goto v_reusejp_4421_;
}
else
{
lean_object* v_reuseFailAlloc_4427_; 
v_reuseFailAlloc_4427_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4427_, 0, v_size_4415_);
lean_ctor_set(v_reuseFailAlloc_4427_, 1, v_k_4416_);
lean_ctor_set(v_reuseFailAlloc_4427_, 2, v_v_4417_);
lean_ctor_set(v_reuseFailAlloc_4427_, 3, v_r_4398_);
lean_ctor_set(v_reuseFailAlloc_4427_, 4, v_r_4398_);
v___x_4422_ = v_reuseFailAlloc_4427_;
goto v_reusejp_4421_;
}
v_reusejp_4421_:
{
lean_object* v___x_4423_; lean_object* v___x_4425_; 
v___x_4423_ = lean_unsigned_to_nat(2u);
if (v_isShared_4258_ == 0)
{
lean_ctor_set(v___x_4257_, 4, v___x_4422_);
lean_ctor_set(v___x_4257_, 3, v_r_4398_);
lean_ctor_set(v___x_4257_, 0, v___x_4423_);
v___x_4425_ = v___x_4257_;
goto v_reusejp_4424_;
}
else
{
lean_object* v_reuseFailAlloc_4426_; 
v_reuseFailAlloc_4426_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4426_, 0, v___x_4423_);
lean_ctor_set(v_reuseFailAlloc_4426_, 1, v_k_4252_);
lean_ctor_set(v_reuseFailAlloc_4426_, 2, v_v_4253_);
lean_ctor_set(v_reuseFailAlloc_4426_, 3, v_r_4398_);
lean_ctor_set(v_reuseFailAlloc_4426_, 4, v___x_4422_);
v___x_4425_ = v_reuseFailAlloc_4426_;
goto v_reusejp_4424_;
}
v_reusejp_4424_:
{
return v___x_4425_;
}
}
}
}
}
}
else
{
lean_object* v___x_4432_; 
if (v_isShared_4258_ == 0)
{
lean_ctor_set(v___x_4257_, 3, v_r_4255_);
lean_ctor_set(v___x_4257_, 0, v___x_4261_);
v___x_4432_ = v___x_4257_;
goto v_reusejp_4431_;
}
else
{
lean_object* v_reuseFailAlloc_4433_; 
v_reuseFailAlloc_4433_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4433_, 0, v___x_4261_);
lean_ctor_set(v_reuseFailAlloc_4433_, 1, v_k_4252_);
lean_ctor_set(v_reuseFailAlloc_4433_, 2, v_v_4253_);
lean_ctor_set(v_reuseFailAlloc_4433_, 3, v_r_4255_);
lean_ctor_set(v_reuseFailAlloc_4433_, 4, v_r_4255_);
v___x_4432_ = v_reuseFailAlloc_4433_;
goto v_reusejp_4431_;
}
v_reusejp_4431_:
{
return v___x_4432_;
}
}
}
}
case 1:
{
lean_del_object(v___x_4257_);
lean_dec(v_v_4253_);
lean_dec(v_k_4252_);
if (lean_obj_tag(v_l_4254_) == 0)
{
if (lean_obj_tag(v_r_4255_) == 0)
{
lean_object* v_size_4434_; lean_object* v_k_4435_; lean_object* v_v_4436_; lean_object* v_l_4437_; lean_object* v_r_4438_; lean_object* v_size_4439_; lean_object* v_k_4440_; lean_object* v_v_4441_; lean_object* v_l_4442_; lean_object* v_r_4443_; lean_object* v___x_4444_; uint8_t v___x_4445_; 
v_size_4434_ = lean_ctor_get(v_l_4254_, 0);
v_k_4435_ = lean_ctor_get(v_l_4254_, 1);
v_v_4436_ = lean_ctor_get(v_l_4254_, 2);
v_l_4437_ = lean_ctor_get(v_l_4254_, 3);
v_r_4438_ = lean_ctor_get(v_l_4254_, 4);
lean_inc(v_r_4438_);
v_size_4439_ = lean_ctor_get(v_r_4255_, 0);
v_k_4440_ = lean_ctor_get(v_r_4255_, 1);
v_v_4441_ = lean_ctor_get(v_r_4255_, 2);
v_l_4442_ = lean_ctor_get(v_r_4255_, 3);
lean_inc(v_l_4442_);
v_r_4443_ = lean_ctor_get(v_r_4255_, 4);
v___x_4444_ = lean_unsigned_to_nat(1u);
v___x_4445_ = lean_nat_dec_lt(v_size_4434_, v_size_4439_);
if (v___x_4445_ == 0)
{
lean_object* v___x_4447_; uint8_t v_isShared_4448_; uint8_t v_isSharedCheck_4581_; 
lean_inc(v_l_4437_);
lean_inc(v_v_4436_);
lean_inc(v_k_4435_);
v_isSharedCheck_4581_ = !lean_is_exclusive(v_l_4254_);
if (v_isSharedCheck_4581_ == 0)
{
lean_object* v_unused_4582_; lean_object* v_unused_4583_; lean_object* v_unused_4584_; lean_object* v_unused_4585_; lean_object* v_unused_4586_; 
v_unused_4582_ = lean_ctor_get(v_l_4254_, 4);
lean_dec(v_unused_4582_);
v_unused_4583_ = lean_ctor_get(v_l_4254_, 3);
lean_dec(v_unused_4583_);
v_unused_4584_ = lean_ctor_get(v_l_4254_, 2);
lean_dec(v_unused_4584_);
v_unused_4585_ = lean_ctor_get(v_l_4254_, 1);
lean_dec(v_unused_4585_);
v_unused_4586_ = lean_ctor_get(v_l_4254_, 0);
lean_dec(v_unused_4586_);
v___x_4447_ = v_l_4254_;
v_isShared_4448_ = v_isSharedCheck_4581_;
goto v_resetjp_4446_;
}
else
{
lean_dec(v_l_4254_);
v___x_4447_ = lean_box(0);
v_isShared_4448_ = v_isSharedCheck_4581_;
goto v_resetjp_4446_;
}
v_resetjp_4446_:
{
lean_object* v___x_4449_; lean_object* v_tree_4450_; 
v___x_4449_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_4435_, v_v_4436_, v_l_4437_, v_r_4438_);
v_tree_4450_ = lean_ctor_get(v___x_4449_, 2);
if (lean_obj_tag(v_tree_4450_) == 0)
{
lean_object* v_k_4451_; lean_object* v_v_4452_; lean_object* v_size_4453_; lean_object* v___x_4454_; lean_object* v___x_4455_; uint8_t v___x_4456_; 
lean_inc_ref(v_tree_4450_);
v_k_4451_ = lean_ctor_get(v___x_4449_, 0);
lean_inc(v_k_4451_);
v_v_4452_ = lean_ctor_get(v___x_4449_, 1);
lean_inc(v_v_4452_);
lean_dec_ref(v___x_4449_);
v_size_4453_ = lean_ctor_get(v_tree_4450_, 0);
v___x_4454_ = lean_unsigned_to_nat(3u);
v___x_4455_ = lean_nat_mul(v___x_4454_, v_size_4453_);
v___x_4456_ = lean_nat_dec_lt(v___x_4455_, v_size_4439_);
lean_dec(v___x_4455_);
if (v___x_4456_ == 0)
{
lean_object* v___x_4457_; lean_object* v___x_4458_; lean_object* v___x_4460_; 
lean_dec(v_l_4442_);
v___x_4457_ = lean_nat_add(v___x_4444_, v_size_4453_);
v___x_4458_ = lean_nat_add(v___x_4457_, v_size_4439_);
lean_dec(v___x_4457_);
if (v_isShared_4448_ == 0)
{
lean_ctor_set(v___x_4447_, 4, v_r_4255_);
lean_ctor_set(v___x_4447_, 3, v_tree_4450_);
lean_ctor_set(v___x_4447_, 2, v_v_4452_);
lean_ctor_set(v___x_4447_, 1, v_k_4451_);
lean_ctor_set(v___x_4447_, 0, v___x_4458_);
v___x_4460_ = v___x_4447_;
goto v_reusejp_4459_;
}
else
{
lean_object* v_reuseFailAlloc_4461_; 
v_reuseFailAlloc_4461_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4461_, 0, v___x_4458_);
lean_ctor_set(v_reuseFailAlloc_4461_, 1, v_k_4451_);
lean_ctor_set(v_reuseFailAlloc_4461_, 2, v_v_4452_);
lean_ctor_set(v_reuseFailAlloc_4461_, 3, v_tree_4450_);
lean_ctor_set(v_reuseFailAlloc_4461_, 4, v_r_4255_);
v___x_4460_ = v_reuseFailAlloc_4461_;
goto v_reusejp_4459_;
}
v_reusejp_4459_:
{
return v___x_4460_;
}
}
else
{
lean_object* v___x_4463_; uint8_t v_isShared_4464_; uint8_t v_isSharedCheck_4516_; 
lean_inc(v_r_4443_);
lean_inc(v_v_4441_);
lean_inc(v_k_4440_);
lean_inc(v_size_4439_);
v_isSharedCheck_4516_ = !lean_is_exclusive(v_r_4255_);
if (v_isSharedCheck_4516_ == 0)
{
lean_object* v_unused_4517_; lean_object* v_unused_4518_; lean_object* v_unused_4519_; lean_object* v_unused_4520_; lean_object* v_unused_4521_; 
v_unused_4517_ = lean_ctor_get(v_r_4255_, 4);
lean_dec(v_unused_4517_);
v_unused_4518_ = lean_ctor_get(v_r_4255_, 3);
lean_dec(v_unused_4518_);
v_unused_4519_ = lean_ctor_get(v_r_4255_, 2);
lean_dec(v_unused_4519_);
v_unused_4520_ = lean_ctor_get(v_r_4255_, 1);
lean_dec(v_unused_4520_);
v_unused_4521_ = lean_ctor_get(v_r_4255_, 0);
lean_dec(v_unused_4521_);
v___x_4463_ = v_r_4255_;
v_isShared_4464_ = v_isSharedCheck_4516_;
goto v_resetjp_4462_;
}
else
{
lean_dec(v_r_4255_);
v___x_4463_ = lean_box(0);
v_isShared_4464_ = v_isSharedCheck_4516_;
goto v_resetjp_4462_;
}
v_resetjp_4462_:
{
lean_object* v_size_4465_; lean_object* v_k_4466_; lean_object* v_v_4467_; lean_object* v_l_4468_; lean_object* v_r_4469_; lean_object* v_size_4470_; lean_object* v___x_4471_; lean_object* v___x_4472_; uint8_t v___x_4473_; 
v_size_4465_ = lean_ctor_get(v_l_4442_, 0);
v_k_4466_ = lean_ctor_get(v_l_4442_, 1);
v_v_4467_ = lean_ctor_get(v_l_4442_, 2);
v_l_4468_ = lean_ctor_get(v_l_4442_, 3);
v_r_4469_ = lean_ctor_get(v_l_4442_, 4);
v_size_4470_ = lean_ctor_get(v_r_4443_, 0);
v___x_4471_ = lean_unsigned_to_nat(2u);
v___x_4472_ = lean_nat_mul(v___x_4471_, v_size_4470_);
v___x_4473_ = lean_nat_dec_lt(v_size_4465_, v___x_4472_);
lean_dec(v___x_4472_);
if (v___x_4473_ == 0)
{
lean_object* v___x_4475_; uint8_t v_isShared_4476_; uint8_t v_isSharedCheck_4501_; 
lean_inc(v_r_4469_);
lean_inc(v_l_4468_);
lean_inc(v_v_4467_);
lean_inc(v_k_4466_);
v_isSharedCheck_4501_ = !lean_is_exclusive(v_l_4442_);
if (v_isSharedCheck_4501_ == 0)
{
lean_object* v_unused_4502_; lean_object* v_unused_4503_; lean_object* v_unused_4504_; lean_object* v_unused_4505_; lean_object* v_unused_4506_; 
v_unused_4502_ = lean_ctor_get(v_l_4442_, 4);
lean_dec(v_unused_4502_);
v_unused_4503_ = lean_ctor_get(v_l_4442_, 3);
lean_dec(v_unused_4503_);
v_unused_4504_ = lean_ctor_get(v_l_4442_, 2);
lean_dec(v_unused_4504_);
v_unused_4505_ = lean_ctor_get(v_l_4442_, 1);
lean_dec(v_unused_4505_);
v_unused_4506_ = lean_ctor_get(v_l_4442_, 0);
lean_dec(v_unused_4506_);
v___x_4475_ = v_l_4442_;
v_isShared_4476_ = v_isSharedCheck_4501_;
goto v_resetjp_4474_;
}
else
{
lean_dec(v_l_4442_);
v___x_4475_ = lean_box(0);
v_isShared_4476_ = v_isSharedCheck_4501_;
goto v_resetjp_4474_;
}
v_resetjp_4474_:
{
lean_object* v___x_4477_; lean_object* v___x_4478_; lean_object* v___y_4480_; lean_object* v___y_4481_; lean_object* v___y_4482_; lean_object* v___y_4491_; 
v___x_4477_ = lean_nat_add(v___x_4444_, v_size_4453_);
v___x_4478_ = lean_nat_add(v___x_4477_, v_size_4439_);
lean_dec(v_size_4439_);
if (lean_obj_tag(v_l_4468_) == 0)
{
lean_object* v_size_4499_; 
v_size_4499_ = lean_ctor_get(v_l_4468_, 0);
lean_inc(v_size_4499_);
v___y_4491_ = v_size_4499_;
goto v___jp_4490_;
}
else
{
lean_object* v___x_4500_; 
v___x_4500_ = lean_unsigned_to_nat(0u);
v___y_4491_ = v___x_4500_;
goto v___jp_4490_;
}
v___jp_4479_:
{
lean_object* v___x_4483_; lean_object* v___x_4485_; 
v___x_4483_ = lean_nat_add(v___y_4481_, v___y_4482_);
lean_dec(v___y_4482_);
lean_dec(v___y_4481_);
if (v_isShared_4476_ == 0)
{
lean_ctor_set(v___x_4475_, 4, v_r_4443_);
lean_ctor_set(v___x_4475_, 3, v_r_4469_);
lean_ctor_set(v___x_4475_, 2, v_v_4441_);
lean_ctor_set(v___x_4475_, 1, v_k_4440_);
lean_ctor_set(v___x_4475_, 0, v___x_4483_);
v___x_4485_ = v___x_4475_;
goto v_reusejp_4484_;
}
else
{
lean_object* v_reuseFailAlloc_4489_; 
v_reuseFailAlloc_4489_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4489_, 0, v___x_4483_);
lean_ctor_set(v_reuseFailAlloc_4489_, 1, v_k_4440_);
lean_ctor_set(v_reuseFailAlloc_4489_, 2, v_v_4441_);
lean_ctor_set(v_reuseFailAlloc_4489_, 3, v_r_4469_);
lean_ctor_set(v_reuseFailAlloc_4489_, 4, v_r_4443_);
v___x_4485_ = v_reuseFailAlloc_4489_;
goto v_reusejp_4484_;
}
v_reusejp_4484_:
{
lean_object* v___x_4487_; 
if (v_isShared_4464_ == 0)
{
lean_ctor_set(v___x_4463_, 4, v___x_4485_);
lean_ctor_set(v___x_4463_, 3, v___y_4480_);
lean_ctor_set(v___x_4463_, 2, v_v_4467_);
lean_ctor_set(v___x_4463_, 1, v_k_4466_);
lean_ctor_set(v___x_4463_, 0, v___x_4478_);
v___x_4487_ = v___x_4463_;
goto v_reusejp_4486_;
}
else
{
lean_object* v_reuseFailAlloc_4488_; 
v_reuseFailAlloc_4488_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4488_, 0, v___x_4478_);
lean_ctor_set(v_reuseFailAlloc_4488_, 1, v_k_4466_);
lean_ctor_set(v_reuseFailAlloc_4488_, 2, v_v_4467_);
lean_ctor_set(v_reuseFailAlloc_4488_, 3, v___y_4480_);
lean_ctor_set(v_reuseFailAlloc_4488_, 4, v___x_4485_);
v___x_4487_ = v_reuseFailAlloc_4488_;
goto v_reusejp_4486_;
}
v_reusejp_4486_:
{
return v___x_4487_;
}
}
}
v___jp_4490_:
{
lean_object* v___x_4492_; lean_object* v___x_4494_; 
v___x_4492_ = lean_nat_add(v___x_4477_, v___y_4491_);
lean_dec(v___y_4491_);
lean_dec(v___x_4477_);
if (v_isShared_4448_ == 0)
{
lean_ctor_set(v___x_4447_, 4, v_l_4468_);
lean_ctor_set(v___x_4447_, 3, v_tree_4450_);
lean_ctor_set(v___x_4447_, 2, v_v_4452_);
lean_ctor_set(v___x_4447_, 1, v_k_4451_);
lean_ctor_set(v___x_4447_, 0, v___x_4492_);
v___x_4494_ = v___x_4447_;
goto v_reusejp_4493_;
}
else
{
lean_object* v_reuseFailAlloc_4498_; 
v_reuseFailAlloc_4498_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4498_, 0, v___x_4492_);
lean_ctor_set(v_reuseFailAlloc_4498_, 1, v_k_4451_);
lean_ctor_set(v_reuseFailAlloc_4498_, 2, v_v_4452_);
lean_ctor_set(v_reuseFailAlloc_4498_, 3, v_tree_4450_);
lean_ctor_set(v_reuseFailAlloc_4498_, 4, v_l_4468_);
v___x_4494_ = v_reuseFailAlloc_4498_;
goto v_reusejp_4493_;
}
v_reusejp_4493_:
{
lean_object* v___x_4495_; 
v___x_4495_ = lean_nat_add(v___x_4444_, v_size_4470_);
if (lean_obj_tag(v_r_4469_) == 0)
{
lean_object* v_size_4496_; 
v_size_4496_ = lean_ctor_get(v_r_4469_, 0);
lean_inc(v_size_4496_);
v___y_4480_ = v___x_4494_;
v___y_4481_ = v___x_4495_;
v___y_4482_ = v_size_4496_;
goto v___jp_4479_;
}
else
{
lean_object* v___x_4497_; 
v___x_4497_ = lean_unsigned_to_nat(0u);
v___y_4480_ = v___x_4494_;
v___y_4481_ = v___x_4495_;
v___y_4482_ = v___x_4497_;
goto v___jp_4479_;
}
}
}
}
}
else
{
lean_object* v___x_4507_; lean_object* v___x_4508_; lean_object* v___x_4509_; lean_object* v___x_4511_; 
v___x_4507_ = lean_nat_add(v___x_4444_, v_size_4453_);
v___x_4508_ = lean_nat_add(v___x_4507_, v_size_4439_);
lean_dec(v_size_4439_);
v___x_4509_ = lean_nat_add(v___x_4507_, v_size_4465_);
lean_dec(v___x_4507_);
if (v_isShared_4464_ == 0)
{
lean_ctor_set(v___x_4463_, 4, v_l_4442_);
lean_ctor_set(v___x_4463_, 3, v_tree_4450_);
lean_ctor_set(v___x_4463_, 2, v_v_4452_);
lean_ctor_set(v___x_4463_, 1, v_k_4451_);
lean_ctor_set(v___x_4463_, 0, v___x_4509_);
v___x_4511_ = v___x_4463_;
goto v_reusejp_4510_;
}
else
{
lean_object* v_reuseFailAlloc_4515_; 
v_reuseFailAlloc_4515_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4515_, 0, v___x_4509_);
lean_ctor_set(v_reuseFailAlloc_4515_, 1, v_k_4451_);
lean_ctor_set(v_reuseFailAlloc_4515_, 2, v_v_4452_);
lean_ctor_set(v_reuseFailAlloc_4515_, 3, v_tree_4450_);
lean_ctor_set(v_reuseFailAlloc_4515_, 4, v_l_4442_);
v___x_4511_ = v_reuseFailAlloc_4515_;
goto v_reusejp_4510_;
}
v_reusejp_4510_:
{
lean_object* v___x_4513_; 
if (v_isShared_4448_ == 0)
{
lean_ctor_set(v___x_4447_, 4, v_r_4443_);
lean_ctor_set(v___x_4447_, 3, v___x_4511_);
lean_ctor_set(v___x_4447_, 2, v_v_4441_);
lean_ctor_set(v___x_4447_, 1, v_k_4440_);
lean_ctor_set(v___x_4447_, 0, v___x_4508_);
v___x_4513_ = v___x_4447_;
goto v_reusejp_4512_;
}
else
{
lean_object* v_reuseFailAlloc_4514_; 
v_reuseFailAlloc_4514_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4514_, 0, v___x_4508_);
lean_ctor_set(v_reuseFailAlloc_4514_, 1, v_k_4440_);
lean_ctor_set(v_reuseFailAlloc_4514_, 2, v_v_4441_);
lean_ctor_set(v_reuseFailAlloc_4514_, 3, v___x_4511_);
lean_ctor_set(v_reuseFailAlloc_4514_, 4, v_r_4443_);
v___x_4513_ = v_reuseFailAlloc_4514_;
goto v_reusejp_4512_;
}
v_reusejp_4512_:
{
return v___x_4513_;
}
}
}
}
}
}
else
{
lean_object* v___x_4523_; uint8_t v_isShared_4524_; uint8_t v_isSharedCheck_4575_; 
lean_inc(v_r_4443_);
lean_inc(v_v_4441_);
lean_inc(v_k_4440_);
lean_inc(v_size_4439_);
v_isSharedCheck_4575_ = !lean_is_exclusive(v_r_4255_);
if (v_isSharedCheck_4575_ == 0)
{
lean_object* v_unused_4576_; lean_object* v_unused_4577_; lean_object* v_unused_4578_; lean_object* v_unused_4579_; lean_object* v_unused_4580_; 
v_unused_4576_ = lean_ctor_get(v_r_4255_, 4);
lean_dec(v_unused_4576_);
v_unused_4577_ = lean_ctor_get(v_r_4255_, 3);
lean_dec(v_unused_4577_);
v_unused_4578_ = lean_ctor_get(v_r_4255_, 2);
lean_dec(v_unused_4578_);
v_unused_4579_ = lean_ctor_get(v_r_4255_, 1);
lean_dec(v_unused_4579_);
v_unused_4580_ = lean_ctor_get(v_r_4255_, 0);
lean_dec(v_unused_4580_);
v___x_4523_ = v_r_4255_;
v_isShared_4524_ = v_isSharedCheck_4575_;
goto v_resetjp_4522_;
}
else
{
lean_dec(v_r_4255_);
v___x_4523_ = lean_box(0);
v_isShared_4524_ = v_isSharedCheck_4575_;
goto v_resetjp_4522_;
}
v_resetjp_4522_:
{
if (lean_obj_tag(v_l_4442_) == 0)
{
if (lean_obj_tag(v_r_4443_) == 0)
{
lean_object* v_k_4525_; lean_object* v_v_4526_; lean_object* v_size_4527_; lean_object* v___x_4528_; lean_object* v___x_4529_; lean_object* v___x_4531_; 
lean_inc(v_tree_4450_);
v_k_4525_ = lean_ctor_get(v___x_4449_, 0);
lean_inc(v_k_4525_);
v_v_4526_ = lean_ctor_get(v___x_4449_, 1);
lean_inc(v_v_4526_);
lean_dec_ref(v___x_4449_);
v_size_4527_ = lean_ctor_get(v_l_4442_, 0);
v___x_4528_ = lean_nat_add(v___x_4444_, v_size_4439_);
lean_dec(v_size_4439_);
v___x_4529_ = lean_nat_add(v___x_4444_, v_size_4527_);
if (v_isShared_4524_ == 0)
{
lean_ctor_set(v___x_4523_, 4, v_l_4442_);
lean_ctor_set(v___x_4523_, 3, v_tree_4450_);
lean_ctor_set(v___x_4523_, 2, v_v_4526_);
lean_ctor_set(v___x_4523_, 1, v_k_4525_);
lean_ctor_set(v___x_4523_, 0, v___x_4529_);
v___x_4531_ = v___x_4523_;
goto v_reusejp_4530_;
}
else
{
lean_object* v_reuseFailAlloc_4535_; 
v_reuseFailAlloc_4535_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4535_, 0, v___x_4529_);
lean_ctor_set(v_reuseFailAlloc_4535_, 1, v_k_4525_);
lean_ctor_set(v_reuseFailAlloc_4535_, 2, v_v_4526_);
lean_ctor_set(v_reuseFailAlloc_4535_, 3, v_tree_4450_);
lean_ctor_set(v_reuseFailAlloc_4535_, 4, v_l_4442_);
v___x_4531_ = v_reuseFailAlloc_4535_;
goto v_reusejp_4530_;
}
v_reusejp_4530_:
{
lean_object* v___x_4533_; 
if (v_isShared_4448_ == 0)
{
lean_ctor_set(v___x_4447_, 4, v_r_4443_);
lean_ctor_set(v___x_4447_, 3, v___x_4531_);
lean_ctor_set(v___x_4447_, 2, v_v_4441_);
lean_ctor_set(v___x_4447_, 1, v_k_4440_);
lean_ctor_set(v___x_4447_, 0, v___x_4528_);
v___x_4533_ = v___x_4447_;
goto v_reusejp_4532_;
}
else
{
lean_object* v_reuseFailAlloc_4534_; 
v_reuseFailAlloc_4534_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4534_, 0, v___x_4528_);
lean_ctor_set(v_reuseFailAlloc_4534_, 1, v_k_4440_);
lean_ctor_set(v_reuseFailAlloc_4534_, 2, v_v_4441_);
lean_ctor_set(v_reuseFailAlloc_4534_, 3, v___x_4531_);
lean_ctor_set(v_reuseFailAlloc_4534_, 4, v_r_4443_);
v___x_4533_ = v_reuseFailAlloc_4534_;
goto v_reusejp_4532_;
}
v_reusejp_4532_:
{
return v___x_4533_;
}
}
}
else
{
lean_object* v_k_4536_; lean_object* v_v_4537_; lean_object* v_k_4538_; lean_object* v_v_4539_; lean_object* v___x_4541_; uint8_t v_isShared_4542_; uint8_t v_isSharedCheck_4553_; 
lean_dec(v_size_4439_);
v_k_4536_ = lean_ctor_get(v___x_4449_, 0);
lean_inc(v_k_4536_);
v_v_4537_ = lean_ctor_get(v___x_4449_, 1);
lean_inc(v_v_4537_);
lean_dec_ref(v___x_4449_);
v_k_4538_ = lean_ctor_get(v_l_4442_, 1);
v_v_4539_ = lean_ctor_get(v_l_4442_, 2);
v_isSharedCheck_4553_ = !lean_is_exclusive(v_l_4442_);
if (v_isSharedCheck_4553_ == 0)
{
lean_object* v_unused_4554_; lean_object* v_unused_4555_; lean_object* v_unused_4556_; 
v_unused_4554_ = lean_ctor_get(v_l_4442_, 4);
lean_dec(v_unused_4554_);
v_unused_4555_ = lean_ctor_get(v_l_4442_, 3);
lean_dec(v_unused_4555_);
v_unused_4556_ = lean_ctor_get(v_l_4442_, 0);
lean_dec(v_unused_4556_);
v___x_4541_ = v_l_4442_;
v_isShared_4542_ = v_isSharedCheck_4553_;
goto v_resetjp_4540_;
}
else
{
lean_inc(v_v_4539_);
lean_inc(v_k_4538_);
lean_dec(v_l_4442_);
v___x_4541_ = lean_box(0);
v_isShared_4542_ = v_isSharedCheck_4553_;
goto v_resetjp_4540_;
}
v_resetjp_4540_:
{
lean_object* v___x_4543_; lean_object* v___x_4545_; 
v___x_4543_ = lean_unsigned_to_nat(3u);
if (v_isShared_4542_ == 0)
{
lean_ctor_set(v___x_4541_, 4, v_r_4443_);
lean_ctor_set(v___x_4541_, 3, v_r_4443_);
lean_ctor_set(v___x_4541_, 2, v_v_4537_);
lean_ctor_set(v___x_4541_, 1, v_k_4536_);
lean_ctor_set(v___x_4541_, 0, v___x_4444_);
v___x_4545_ = v___x_4541_;
goto v_reusejp_4544_;
}
else
{
lean_object* v_reuseFailAlloc_4552_; 
v_reuseFailAlloc_4552_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4552_, 0, v___x_4444_);
lean_ctor_set(v_reuseFailAlloc_4552_, 1, v_k_4536_);
lean_ctor_set(v_reuseFailAlloc_4552_, 2, v_v_4537_);
lean_ctor_set(v_reuseFailAlloc_4552_, 3, v_r_4443_);
lean_ctor_set(v_reuseFailAlloc_4552_, 4, v_r_4443_);
v___x_4545_ = v_reuseFailAlloc_4552_;
goto v_reusejp_4544_;
}
v_reusejp_4544_:
{
lean_object* v___x_4547_; 
if (v_isShared_4524_ == 0)
{
lean_ctor_set(v___x_4523_, 3, v_r_4443_);
lean_ctor_set(v___x_4523_, 0, v___x_4444_);
v___x_4547_ = v___x_4523_;
goto v_reusejp_4546_;
}
else
{
lean_object* v_reuseFailAlloc_4551_; 
v_reuseFailAlloc_4551_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4551_, 0, v___x_4444_);
lean_ctor_set(v_reuseFailAlloc_4551_, 1, v_k_4440_);
lean_ctor_set(v_reuseFailAlloc_4551_, 2, v_v_4441_);
lean_ctor_set(v_reuseFailAlloc_4551_, 3, v_r_4443_);
lean_ctor_set(v_reuseFailAlloc_4551_, 4, v_r_4443_);
v___x_4547_ = v_reuseFailAlloc_4551_;
goto v_reusejp_4546_;
}
v_reusejp_4546_:
{
lean_object* v___x_4549_; 
if (v_isShared_4448_ == 0)
{
lean_ctor_set(v___x_4447_, 4, v___x_4547_);
lean_ctor_set(v___x_4447_, 3, v___x_4545_);
lean_ctor_set(v___x_4447_, 2, v_v_4539_);
lean_ctor_set(v___x_4447_, 1, v_k_4538_);
lean_ctor_set(v___x_4447_, 0, v___x_4543_);
v___x_4549_ = v___x_4447_;
goto v_reusejp_4548_;
}
else
{
lean_object* v_reuseFailAlloc_4550_; 
v_reuseFailAlloc_4550_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4550_, 0, v___x_4543_);
lean_ctor_set(v_reuseFailAlloc_4550_, 1, v_k_4538_);
lean_ctor_set(v_reuseFailAlloc_4550_, 2, v_v_4539_);
lean_ctor_set(v_reuseFailAlloc_4550_, 3, v___x_4545_);
lean_ctor_set(v_reuseFailAlloc_4550_, 4, v___x_4547_);
v___x_4549_ = v_reuseFailAlloc_4550_;
goto v_reusejp_4548_;
}
v_reusejp_4548_:
{
return v___x_4549_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_4443_) == 0)
{
lean_object* v_k_4557_; lean_object* v_v_4558_; lean_object* v___x_4559_; lean_object* v___x_4561_; 
lean_dec(v_size_4439_);
v_k_4557_ = lean_ctor_get(v___x_4449_, 0);
lean_inc(v_k_4557_);
v_v_4558_ = lean_ctor_get(v___x_4449_, 1);
lean_inc(v_v_4558_);
lean_dec_ref(v___x_4449_);
v___x_4559_ = lean_unsigned_to_nat(3u);
if (v_isShared_4524_ == 0)
{
lean_ctor_set(v___x_4523_, 4, v_l_4442_);
lean_ctor_set(v___x_4523_, 2, v_v_4558_);
lean_ctor_set(v___x_4523_, 1, v_k_4557_);
lean_ctor_set(v___x_4523_, 0, v___x_4444_);
v___x_4561_ = v___x_4523_;
goto v_reusejp_4560_;
}
else
{
lean_object* v_reuseFailAlloc_4565_; 
v_reuseFailAlloc_4565_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4565_, 0, v___x_4444_);
lean_ctor_set(v_reuseFailAlloc_4565_, 1, v_k_4557_);
lean_ctor_set(v_reuseFailAlloc_4565_, 2, v_v_4558_);
lean_ctor_set(v_reuseFailAlloc_4565_, 3, v_l_4442_);
lean_ctor_set(v_reuseFailAlloc_4565_, 4, v_l_4442_);
v___x_4561_ = v_reuseFailAlloc_4565_;
goto v_reusejp_4560_;
}
v_reusejp_4560_:
{
lean_object* v___x_4563_; 
if (v_isShared_4448_ == 0)
{
lean_ctor_set(v___x_4447_, 4, v_r_4443_);
lean_ctor_set(v___x_4447_, 3, v___x_4561_);
lean_ctor_set(v___x_4447_, 2, v_v_4441_);
lean_ctor_set(v___x_4447_, 1, v_k_4440_);
lean_ctor_set(v___x_4447_, 0, v___x_4559_);
v___x_4563_ = v___x_4447_;
goto v_reusejp_4562_;
}
else
{
lean_object* v_reuseFailAlloc_4564_; 
v_reuseFailAlloc_4564_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4564_, 0, v___x_4559_);
lean_ctor_set(v_reuseFailAlloc_4564_, 1, v_k_4440_);
lean_ctor_set(v_reuseFailAlloc_4564_, 2, v_v_4441_);
lean_ctor_set(v_reuseFailAlloc_4564_, 3, v___x_4561_);
lean_ctor_set(v_reuseFailAlloc_4564_, 4, v_r_4443_);
v___x_4563_ = v_reuseFailAlloc_4564_;
goto v_reusejp_4562_;
}
v_reusejp_4562_:
{
return v___x_4563_;
}
}
}
else
{
lean_object* v_k_4566_; lean_object* v_v_4567_; lean_object* v___x_4569_; 
v_k_4566_ = lean_ctor_get(v___x_4449_, 0);
lean_inc(v_k_4566_);
v_v_4567_ = lean_ctor_get(v___x_4449_, 1);
lean_inc(v_v_4567_);
lean_dec_ref(v___x_4449_);
if (v_isShared_4524_ == 0)
{
lean_ctor_set(v___x_4523_, 3, v_r_4443_);
v___x_4569_ = v___x_4523_;
goto v_reusejp_4568_;
}
else
{
lean_object* v_reuseFailAlloc_4574_; 
v_reuseFailAlloc_4574_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4574_, 0, v_size_4439_);
lean_ctor_set(v_reuseFailAlloc_4574_, 1, v_k_4440_);
lean_ctor_set(v_reuseFailAlloc_4574_, 2, v_v_4441_);
lean_ctor_set(v_reuseFailAlloc_4574_, 3, v_r_4443_);
lean_ctor_set(v_reuseFailAlloc_4574_, 4, v_r_4443_);
v___x_4569_ = v_reuseFailAlloc_4574_;
goto v_reusejp_4568_;
}
v_reusejp_4568_:
{
lean_object* v___x_4570_; lean_object* v___x_4572_; 
v___x_4570_ = lean_unsigned_to_nat(2u);
if (v_isShared_4448_ == 0)
{
lean_ctor_set(v___x_4447_, 4, v___x_4569_);
lean_ctor_set(v___x_4447_, 3, v_r_4443_);
lean_ctor_set(v___x_4447_, 2, v_v_4567_);
lean_ctor_set(v___x_4447_, 1, v_k_4566_);
lean_ctor_set(v___x_4447_, 0, v___x_4570_);
v___x_4572_ = v___x_4447_;
goto v_reusejp_4571_;
}
else
{
lean_object* v_reuseFailAlloc_4573_; 
v_reuseFailAlloc_4573_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4573_, 0, v___x_4570_);
lean_ctor_set(v_reuseFailAlloc_4573_, 1, v_k_4566_);
lean_ctor_set(v_reuseFailAlloc_4573_, 2, v_v_4567_);
lean_ctor_set(v_reuseFailAlloc_4573_, 3, v_r_4443_);
lean_ctor_set(v_reuseFailAlloc_4573_, 4, v___x_4569_);
v___x_4572_ = v_reuseFailAlloc_4573_;
goto v_reusejp_4571_;
}
v_reusejp_4571_:
{
return v___x_4572_;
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
lean_object* v___x_4588_; uint8_t v_isShared_4589_; uint8_t v_isSharedCheck_4739_; 
lean_inc(v_r_4443_);
lean_inc(v_v_4441_);
lean_inc(v_k_4440_);
v_isSharedCheck_4739_ = !lean_is_exclusive(v_r_4255_);
if (v_isSharedCheck_4739_ == 0)
{
lean_object* v_unused_4740_; lean_object* v_unused_4741_; lean_object* v_unused_4742_; lean_object* v_unused_4743_; lean_object* v_unused_4744_; 
v_unused_4740_ = lean_ctor_get(v_r_4255_, 4);
lean_dec(v_unused_4740_);
v_unused_4741_ = lean_ctor_get(v_r_4255_, 3);
lean_dec(v_unused_4741_);
v_unused_4742_ = lean_ctor_get(v_r_4255_, 2);
lean_dec(v_unused_4742_);
v_unused_4743_ = lean_ctor_get(v_r_4255_, 1);
lean_dec(v_unused_4743_);
v_unused_4744_ = lean_ctor_get(v_r_4255_, 0);
lean_dec(v_unused_4744_);
v___x_4588_ = v_r_4255_;
v_isShared_4589_ = v_isSharedCheck_4739_;
goto v_resetjp_4587_;
}
else
{
lean_dec(v_r_4255_);
v___x_4588_ = lean_box(0);
v_isShared_4589_ = v_isSharedCheck_4739_;
goto v_resetjp_4587_;
}
v_resetjp_4587_:
{
lean_object* v___x_4590_; lean_object* v_tree_4591_; 
v___x_4590_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_4440_, v_v_4441_, v_l_4442_, v_r_4443_);
v_tree_4591_ = lean_ctor_get(v___x_4590_, 2);
lean_inc(v_tree_4591_);
if (lean_obj_tag(v_tree_4591_) == 0)
{
lean_object* v_k_4592_; lean_object* v_v_4593_; lean_object* v_size_4594_; lean_object* v___x_4595_; lean_object* v___x_4596_; uint8_t v___x_4597_; 
v_k_4592_ = lean_ctor_get(v___x_4590_, 0);
lean_inc(v_k_4592_);
v_v_4593_ = lean_ctor_get(v___x_4590_, 1);
lean_inc(v_v_4593_);
lean_dec_ref(v___x_4590_);
v_size_4594_ = lean_ctor_get(v_tree_4591_, 0);
v___x_4595_ = lean_unsigned_to_nat(3u);
v___x_4596_ = lean_nat_mul(v___x_4595_, v_size_4594_);
v___x_4597_ = lean_nat_dec_lt(v___x_4596_, v_size_4434_);
lean_dec(v___x_4596_);
if (v___x_4597_ == 0)
{
lean_object* v___x_4598_; lean_object* v___x_4599_; lean_object* v___x_4601_; 
lean_dec(v_r_4438_);
v___x_4598_ = lean_nat_add(v___x_4444_, v_size_4434_);
v___x_4599_ = lean_nat_add(v___x_4598_, v_size_4594_);
lean_dec(v___x_4598_);
if (v_isShared_4589_ == 0)
{
lean_ctor_set(v___x_4588_, 4, v_tree_4591_);
lean_ctor_set(v___x_4588_, 3, v_l_4254_);
lean_ctor_set(v___x_4588_, 2, v_v_4593_);
lean_ctor_set(v___x_4588_, 1, v_k_4592_);
lean_ctor_set(v___x_4588_, 0, v___x_4599_);
v___x_4601_ = v___x_4588_;
goto v_reusejp_4600_;
}
else
{
lean_object* v_reuseFailAlloc_4602_; 
v_reuseFailAlloc_4602_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4602_, 0, v___x_4599_);
lean_ctor_set(v_reuseFailAlloc_4602_, 1, v_k_4592_);
lean_ctor_set(v_reuseFailAlloc_4602_, 2, v_v_4593_);
lean_ctor_set(v_reuseFailAlloc_4602_, 3, v_l_4254_);
lean_ctor_set(v_reuseFailAlloc_4602_, 4, v_tree_4591_);
v___x_4601_ = v_reuseFailAlloc_4602_;
goto v_reusejp_4600_;
}
v_reusejp_4600_:
{
return v___x_4601_;
}
}
else
{
lean_object* v___x_4604_; uint8_t v_isShared_4605_; uint8_t v_isSharedCheck_4668_; 
lean_inc(v_l_4437_);
lean_inc(v_v_4436_);
lean_inc(v_k_4435_);
lean_inc(v_size_4434_);
v_isSharedCheck_4668_ = !lean_is_exclusive(v_l_4254_);
if (v_isSharedCheck_4668_ == 0)
{
lean_object* v_unused_4669_; lean_object* v_unused_4670_; lean_object* v_unused_4671_; lean_object* v_unused_4672_; lean_object* v_unused_4673_; 
v_unused_4669_ = lean_ctor_get(v_l_4254_, 4);
lean_dec(v_unused_4669_);
v_unused_4670_ = lean_ctor_get(v_l_4254_, 3);
lean_dec(v_unused_4670_);
v_unused_4671_ = lean_ctor_get(v_l_4254_, 2);
lean_dec(v_unused_4671_);
v_unused_4672_ = lean_ctor_get(v_l_4254_, 1);
lean_dec(v_unused_4672_);
v_unused_4673_ = lean_ctor_get(v_l_4254_, 0);
lean_dec(v_unused_4673_);
v___x_4604_ = v_l_4254_;
v_isShared_4605_ = v_isSharedCheck_4668_;
goto v_resetjp_4603_;
}
else
{
lean_dec(v_l_4254_);
v___x_4604_ = lean_box(0);
v_isShared_4605_ = v_isSharedCheck_4668_;
goto v_resetjp_4603_;
}
v_resetjp_4603_:
{
lean_object* v_size_4606_; lean_object* v_size_4607_; lean_object* v_k_4608_; lean_object* v_v_4609_; lean_object* v_l_4610_; lean_object* v_r_4611_; lean_object* v___x_4612_; lean_object* v___x_4613_; uint8_t v___x_4614_; 
v_size_4606_ = lean_ctor_get(v_l_4437_, 0);
v_size_4607_ = lean_ctor_get(v_r_4438_, 0);
v_k_4608_ = lean_ctor_get(v_r_4438_, 1);
v_v_4609_ = lean_ctor_get(v_r_4438_, 2);
v_l_4610_ = lean_ctor_get(v_r_4438_, 3);
v_r_4611_ = lean_ctor_get(v_r_4438_, 4);
v___x_4612_ = lean_unsigned_to_nat(2u);
v___x_4613_ = lean_nat_mul(v___x_4612_, v_size_4606_);
v___x_4614_ = lean_nat_dec_lt(v_size_4607_, v___x_4613_);
lean_dec(v___x_4613_);
if (v___x_4614_ == 0)
{
lean_object* v___x_4616_; uint8_t v_isShared_4617_; uint8_t v_isSharedCheck_4652_; 
lean_inc(v_r_4611_);
lean_inc(v_l_4610_);
lean_inc(v_v_4609_);
lean_inc(v_k_4608_);
lean_del_object(v___x_4604_);
v_isSharedCheck_4652_ = !lean_is_exclusive(v_r_4438_);
if (v_isSharedCheck_4652_ == 0)
{
lean_object* v_unused_4653_; lean_object* v_unused_4654_; lean_object* v_unused_4655_; lean_object* v_unused_4656_; lean_object* v_unused_4657_; 
v_unused_4653_ = lean_ctor_get(v_r_4438_, 4);
lean_dec(v_unused_4653_);
v_unused_4654_ = lean_ctor_get(v_r_4438_, 3);
lean_dec(v_unused_4654_);
v_unused_4655_ = lean_ctor_get(v_r_4438_, 2);
lean_dec(v_unused_4655_);
v_unused_4656_ = lean_ctor_get(v_r_4438_, 1);
lean_dec(v_unused_4656_);
v_unused_4657_ = lean_ctor_get(v_r_4438_, 0);
lean_dec(v_unused_4657_);
v___x_4616_ = v_r_4438_;
v_isShared_4617_ = v_isSharedCheck_4652_;
goto v_resetjp_4615_;
}
else
{
lean_dec(v_r_4438_);
v___x_4616_ = lean_box(0);
v_isShared_4617_ = v_isSharedCheck_4652_;
goto v_resetjp_4615_;
}
v_resetjp_4615_:
{
lean_object* v___x_4618_; lean_object* v___x_4619_; lean_object* v___y_4621_; lean_object* v___y_4622_; lean_object* v___y_4623_; lean_object* v___x_4640_; lean_object* v___y_4642_; 
v___x_4618_ = lean_nat_add(v___x_4444_, v_size_4434_);
lean_dec(v_size_4434_);
v___x_4619_ = lean_nat_add(v___x_4618_, v_size_4594_);
lean_dec(v___x_4618_);
v___x_4640_ = lean_nat_add(v___x_4444_, v_size_4606_);
if (lean_obj_tag(v_l_4610_) == 0)
{
lean_object* v_size_4650_; 
v_size_4650_ = lean_ctor_get(v_l_4610_, 0);
lean_inc(v_size_4650_);
v___y_4642_ = v_size_4650_;
goto v___jp_4641_;
}
else
{
lean_object* v___x_4651_; 
v___x_4651_ = lean_unsigned_to_nat(0u);
v___y_4642_ = v___x_4651_;
goto v___jp_4641_;
}
v___jp_4620_:
{
lean_object* v___x_4624_; lean_object* v___x_4626_; 
v___x_4624_ = lean_nat_add(v___y_4622_, v___y_4623_);
lean_dec(v___y_4623_);
lean_dec(v___y_4622_);
lean_inc_ref(v_tree_4591_);
if (v_isShared_4617_ == 0)
{
lean_ctor_set(v___x_4616_, 4, v_tree_4591_);
lean_ctor_set(v___x_4616_, 3, v_r_4611_);
lean_ctor_set(v___x_4616_, 2, v_v_4593_);
lean_ctor_set(v___x_4616_, 1, v_k_4592_);
lean_ctor_set(v___x_4616_, 0, v___x_4624_);
v___x_4626_ = v___x_4616_;
goto v_reusejp_4625_;
}
else
{
lean_object* v_reuseFailAlloc_4639_; 
v_reuseFailAlloc_4639_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4639_, 0, v___x_4624_);
lean_ctor_set(v_reuseFailAlloc_4639_, 1, v_k_4592_);
lean_ctor_set(v_reuseFailAlloc_4639_, 2, v_v_4593_);
lean_ctor_set(v_reuseFailAlloc_4639_, 3, v_r_4611_);
lean_ctor_set(v_reuseFailAlloc_4639_, 4, v_tree_4591_);
v___x_4626_ = v_reuseFailAlloc_4639_;
goto v_reusejp_4625_;
}
v_reusejp_4625_:
{
lean_object* v___x_4628_; uint8_t v_isShared_4629_; uint8_t v_isSharedCheck_4633_; 
v_isSharedCheck_4633_ = !lean_is_exclusive(v_tree_4591_);
if (v_isSharedCheck_4633_ == 0)
{
lean_object* v_unused_4634_; lean_object* v_unused_4635_; lean_object* v_unused_4636_; lean_object* v_unused_4637_; lean_object* v_unused_4638_; 
v_unused_4634_ = lean_ctor_get(v_tree_4591_, 4);
lean_dec(v_unused_4634_);
v_unused_4635_ = lean_ctor_get(v_tree_4591_, 3);
lean_dec(v_unused_4635_);
v_unused_4636_ = lean_ctor_get(v_tree_4591_, 2);
lean_dec(v_unused_4636_);
v_unused_4637_ = lean_ctor_get(v_tree_4591_, 1);
lean_dec(v_unused_4637_);
v_unused_4638_ = lean_ctor_get(v_tree_4591_, 0);
lean_dec(v_unused_4638_);
v___x_4628_ = v_tree_4591_;
v_isShared_4629_ = v_isSharedCheck_4633_;
goto v_resetjp_4627_;
}
else
{
lean_dec(v_tree_4591_);
v___x_4628_ = lean_box(0);
v_isShared_4629_ = v_isSharedCheck_4633_;
goto v_resetjp_4627_;
}
v_resetjp_4627_:
{
lean_object* v___x_4631_; 
if (v_isShared_4629_ == 0)
{
lean_ctor_set(v___x_4628_, 4, v___x_4626_);
lean_ctor_set(v___x_4628_, 3, v___y_4621_);
lean_ctor_set(v___x_4628_, 2, v_v_4609_);
lean_ctor_set(v___x_4628_, 1, v_k_4608_);
lean_ctor_set(v___x_4628_, 0, v___x_4619_);
v___x_4631_ = v___x_4628_;
goto v_reusejp_4630_;
}
else
{
lean_object* v_reuseFailAlloc_4632_; 
v_reuseFailAlloc_4632_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4632_, 0, v___x_4619_);
lean_ctor_set(v_reuseFailAlloc_4632_, 1, v_k_4608_);
lean_ctor_set(v_reuseFailAlloc_4632_, 2, v_v_4609_);
lean_ctor_set(v_reuseFailAlloc_4632_, 3, v___y_4621_);
lean_ctor_set(v_reuseFailAlloc_4632_, 4, v___x_4626_);
v___x_4631_ = v_reuseFailAlloc_4632_;
goto v_reusejp_4630_;
}
v_reusejp_4630_:
{
return v___x_4631_;
}
}
}
}
v___jp_4641_:
{
lean_object* v___x_4643_; lean_object* v___x_4645_; 
v___x_4643_ = lean_nat_add(v___x_4640_, v___y_4642_);
lean_dec(v___y_4642_);
lean_dec(v___x_4640_);
if (v_isShared_4589_ == 0)
{
lean_ctor_set(v___x_4588_, 4, v_l_4610_);
lean_ctor_set(v___x_4588_, 3, v_l_4437_);
lean_ctor_set(v___x_4588_, 2, v_v_4436_);
lean_ctor_set(v___x_4588_, 1, v_k_4435_);
lean_ctor_set(v___x_4588_, 0, v___x_4643_);
v___x_4645_ = v___x_4588_;
goto v_reusejp_4644_;
}
else
{
lean_object* v_reuseFailAlloc_4649_; 
v_reuseFailAlloc_4649_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4649_, 0, v___x_4643_);
lean_ctor_set(v_reuseFailAlloc_4649_, 1, v_k_4435_);
lean_ctor_set(v_reuseFailAlloc_4649_, 2, v_v_4436_);
lean_ctor_set(v_reuseFailAlloc_4649_, 3, v_l_4437_);
lean_ctor_set(v_reuseFailAlloc_4649_, 4, v_l_4610_);
v___x_4645_ = v_reuseFailAlloc_4649_;
goto v_reusejp_4644_;
}
v_reusejp_4644_:
{
lean_object* v___x_4646_; 
v___x_4646_ = lean_nat_add(v___x_4444_, v_size_4594_);
if (lean_obj_tag(v_r_4611_) == 0)
{
lean_object* v_size_4647_; 
v_size_4647_ = lean_ctor_get(v_r_4611_, 0);
lean_inc(v_size_4647_);
v___y_4621_ = v___x_4645_;
v___y_4622_ = v___x_4646_;
v___y_4623_ = v_size_4647_;
goto v___jp_4620_;
}
else
{
lean_object* v___x_4648_; 
v___x_4648_ = lean_unsigned_to_nat(0u);
v___y_4621_ = v___x_4645_;
v___y_4622_ = v___x_4646_;
v___y_4623_ = v___x_4648_;
goto v___jp_4620_;
}
}
}
}
}
else
{
lean_object* v___x_4658_; lean_object* v___x_4659_; lean_object* v___x_4660_; lean_object* v___x_4661_; lean_object* v___x_4663_; 
v___x_4658_ = lean_nat_add(v___x_4444_, v_size_4434_);
lean_dec(v_size_4434_);
v___x_4659_ = lean_nat_add(v___x_4658_, v_size_4594_);
lean_dec(v___x_4658_);
v___x_4660_ = lean_nat_add(v___x_4444_, v_size_4594_);
v___x_4661_ = lean_nat_add(v___x_4660_, v_size_4607_);
lean_dec(v___x_4660_);
if (v_isShared_4589_ == 0)
{
lean_ctor_set(v___x_4588_, 4, v_tree_4591_);
lean_ctor_set(v___x_4588_, 3, v_r_4438_);
lean_ctor_set(v___x_4588_, 2, v_v_4593_);
lean_ctor_set(v___x_4588_, 1, v_k_4592_);
lean_ctor_set(v___x_4588_, 0, v___x_4661_);
v___x_4663_ = v___x_4588_;
goto v_reusejp_4662_;
}
else
{
lean_object* v_reuseFailAlloc_4667_; 
v_reuseFailAlloc_4667_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4667_, 0, v___x_4661_);
lean_ctor_set(v_reuseFailAlloc_4667_, 1, v_k_4592_);
lean_ctor_set(v_reuseFailAlloc_4667_, 2, v_v_4593_);
lean_ctor_set(v_reuseFailAlloc_4667_, 3, v_r_4438_);
lean_ctor_set(v_reuseFailAlloc_4667_, 4, v_tree_4591_);
v___x_4663_ = v_reuseFailAlloc_4667_;
goto v_reusejp_4662_;
}
v_reusejp_4662_:
{
lean_object* v___x_4665_; 
if (v_isShared_4605_ == 0)
{
lean_ctor_set(v___x_4604_, 4, v___x_4663_);
lean_ctor_set(v___x_4604_, 0, v___x_4659_);
v___x_4665_ = v___x_4604_;
goto v_reusejp_4664_;
}
else
{
lean_object* v_reuseFailAlloc_4666_; 
v_reuseFailAlloc_4666_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4666_, 0, v___x_4659_);
lean_ctor_set(v_reuseFailAlloc_4666_, 1, v_k_4435_);
lean_ctor_set(v_reuseFailAlloc_4666_, 2, v_v_4436_);
lean_ctor_set(v_reuseFailAlloc_4666_, 3, v_l_4437_);
lean_ctor_set(v_reuseFailAlloc_4666_, 4, v___x_4663_);
v___x_4665_ = v_reuseFailAlloc_4666_;
goto v_reusejp_4664_;
}
v_reusejp_4664_:
{
return v___x_4665_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_l_4437_) == 0)
{
lean_object* v___x_4675_; uint8_t v_isShared_4676_; uint8_t v_isSharedCheck_4697_; 
lean_inc_ref(v_l_4437_);
lean_inc(v_v_4436_);
lean_inc(v_k_4435_);
lean_inc(v_size_4434_);
v_isSharedCheck_4697_ = !lean_is_exclusive(v_l_4254_);
if (v_isSharedCheck_4697_ == 0)
{
lean_object* v_unused_4698_; lean_object* v_unused_4699_; lean_object* v_unused_4700_; lean_object* v_unused_4701_; lean_object* v_unused_4702_; 
v_unused_4698_ = lean_ctor_get(v_l_4254_, 4);
lean_dec(v_unused_4698_);
v_unused_4699_ = lean_ctor_get(v_l_4254_, 3);
lean_dec(v_unused_4699_);
v_unused_4700_ = lean_ctor_get(v_l_4254_, 2);
lean_dec(v_unused_4700_);
v_unused_4701_ = lean_ctor_get(v_l_4254_, 1);
lean_dec(v_unused_4701_);
v_unused_4702_ = lean_ctor_get(v_l_4254_, 0);
lean_dec(v_unused_4702_);
v___x_4675_ = v_l_4254_;
v_isShared_4676_ = v_isSharedCheck_4697_;
goto v_resetjp_4674_;
}
else
{
lean_dec(v_l_4254_);
v___x_4675_ = lean_box(0);
v_isShared_4676_ = v_isSharedCheck_4697_;
goto v_resetjp_4674_;
}
v_resetjp_4674_:
{
if (lean_obj_tag(v_r_4438_) == 0)
{
lean_object* v_k_4677_; lean_object* v_v_4678_; lean_object* v_size_4679_; lean_object* v___x_4680_; lean_object* v___x_4681_; lean_object* v___x_4683_; 
v_k_4677_ = lean_ctor_get(v___x_4590_, 0);
lean_inc(v_k_4677_);
v_v_4678_ = lean_ctor_get(v___x_4590_, 1);
lean_inc(v_v_4678_);
lean_dec_ref(v___x_4590_);
v_size_4679_ = lean_ctor_get(v_r_4438_, 0);
v___x_4680_ = lean_nat_add(v___x_4444_, v_size_4434_);
lean_dec(v_size_4434_);
v___x_4681_ = lean_nat_add(v___x_4444_, v_size_4679_);
if (v_isShared_4589_ == 0)
{
lean_ctor_set(v___x_4588_, 4, v_tree_4591_);
lean_ctor_set(v___x_4588_, 3, v_r_4438_);
lean_ctor_set(v___x_4588_, 2, v_v_4678_);
lean_ctor_set(v___x_4588_, 1, v_k_4677_);
lean_ctor_set(v___x_4588_, 0, v___x_4681_);
v___x_4683_ = v___x_4588_;
goto v_reusejp_4682_;
}
else
{
lean_object* v_reuseFailAlloc_4687_; 
v_reuseFailAlloc_4687_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4687_, 0, v___x_4681_);
lean_ctor_set(v_reuseFailAlloc_4687_, 1, v_k_4677_);
lean_ctor_set(v_reuseFailAlloc_4687_, 2, v_v_4678_);
lean_ctor_set(v_reuseFailAlloc_4687_, 3, v_r_4438_);
lean_ctor_set(v_reuseFailAlloc_4687_, 4, v_tree_4591_);
v___x_4683_ = v_reuseFailAlloc_4687_;
goto v_reusejp_4682_;
}
v_reusejp_4682_:
{
lean_object* v___x_4685_; 
if (v_isShared_4676_ == 0)
{
lean_ctor_set(v___x_4675_, 4, v___x_4683_);
lean_ctor_set(v___x_4675_, 0, v___x_4680_);
v___x_4685_ = v___x_4675_;
goto v_reusejp_4684_;
}
else
{
lean_object* v_reuseFailAlloc_4686_; 
v_reuseFailAlloc_4686_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4686_, 0, v___x_4680_);
lean_ctor_set(v_reuseFailAlloc_4686_, 1, v_k_4435_);
lean_ctor_set(v_reuseFailAlloc_4686_, 2, v_v_4436_);
lean_ctor_set(v_reuseFailAlloc_4686_, 3, v_l_4437_);
lean_ctor_set(v_reuseFailAlloc_4686_, 4, v___x_4683_);
v___x_4685_ = v_reuseFailAlloc_4686_;
goto v_reusejp_4684_;
}
v_reusejp_4684_:
{
return v___x_4685_;
}
}
}
else
{
lean_object* v_k_4688_; lean_object* v_v_4689_; lean_object* v___x_4690_; lean_object* v___x_4692_; 
lean_dec(v_size_4434_);
v_k_4688_ = lean_ctor_get(v___x_4590_, 0);
lean_inc(v_k_4688_);
v_v_4689_ = lean_ctor_get(v___x_4590_, 1);
lean_inc(v_v_4689_);
lean_dec_ref(v___x_4590_);
v___x_4690_ = lean_unsigned_to_nat(3u);
if (v_isShared_4589_ == 0)
{
lean_ctor_set(v___x_4588_, 4, v_r_4438_);
lean_ctor_set(v___x_4588_, 3, v_r_4438_);
lean_ctor_set(v___x_4588_, 2, v_v_4689_);
lean_ctor_set(v___x_4588_, 1, v_k_4688_);
lean_ctor_set(v___x_4588_, 0, v___x_4444_);
v___x_4692_ = v___x_4588_;
goto v_reusejp_4691_;
}
else
{
lean_object* v_reuseFailAlloc_4696_; 
v_reuseFailAlloc_4696_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4696_, 0, v___x_4444_);
lean_ctor_set(v_reuseFailAlloc_4696_, 1, v_k_4688_);
lean_ctor_set(v_reuseFailAlloc_4696_, 2, v_v_4689_);
lean_ctor_set(v_reuseFailAlloc_4696_, 3, v_r_4438_);
lean_ctor_set(v_reuseFailAlloc_4696_, 4, v_r_4438_);
v___x_4692_ = v_reuseFailAlloc_4696_;
goto v_reusejp_4691_;
}
v_reusejp_4691_:
{
lean_object* v___x_4694_; 
if (v_isShared_4676_ == 0)
{
lean_ctor_set(v___x_4675_, 4, v___x_4692_);
lean_ctor_set(v___x_4675_, 0, v___x_4690_);
v___x_4694_ = v___x_4675_;
goto v_reusejp_4693_;
}
else
{
lean_object* v_reuseFailAlloc_4695_; 
v_reuseFailAlloc_4695_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4695_, 0, v___x_4690_);
lean_ctor_set(v_reuseFailAlloc_4695_, 1, v_k_4435_);
lean_ctor_set(v_reuseFailAlloc_4695_, 2, v_v_4436_);
lean_ctor_set(v_reuseFailAlloc_4695_, 3, v_l_4437_);
lean_ctor_set(v_reuseFailAlloc_4695_, 4, v___x_4692_);
v___x_4694_ = v_reuseFailAlloc_4695_;
goto v_reusejp_4693_;
}
v_reusejp_4693_:
{
return v___x_4694_;
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_4438_) == 0)
{
lean_object* v___x_4704_; uint8_t v_isShared_4705_; uint8_t v_isSharedCheck_4727_; 
lean_inc(v_l_4437_);
lean_inc(v_v_4436_);
lean_inc(v_k_4435_);
v_isSharedCheck_4727_ = !lean_is_exclusive(v_l_4254_);
if (v_isSharedCheck_4727_ == 0)
{
lean_object* v_unused_4728_; lean_object* v_unused_4729_; lean_object* v_unused_4730_; lean_object* v_unused_4731_; lean_object* v_unused_4732_; 
v_unused_4728_ = lean_ctor_get(v_l_4254_, 4);
lean_dec(v_unused_4728_);
v_unused_4729_ = lean_ctor_get(v_l_4254_, 3);
lean_dec(v_unused_4729_);
v_unused_4730_ = lean_ctor_get(v_l_4254_, 2);
lean_dec(v_unused_4730_);
v_unused_4731_ = lean_ctor_get(v_l_4254_, 1);
lean_dec(v_unused_4731_);
v_unused_4732_ = lean_ctor_get(v_l_4254_, 0);
lean_dec(v_unused_4732_);
v___x_4704_ = v_l_4254_;
v_isShared_4705_ = v_isSharedCheck_4727_;
goto v_resetjp_4703_;
}
else
{
lean_dec(v_l_4254_);
v___x_4704_ = lean_box(0);
v_isShared_4705_ = v_isSharedCheck_4727_;
goto v_resetjp_4703_;
}
v_resetjp_4703_:
{
lean_object* v_k_4706_; lean_object* v_v_4707_; lean_object* v_k_4708_; lean_object* v_v_4709_; lean_object* v___x_4711_; uint8_t v_isShared_4712_; uint8_t v_isSharedCheck_4723_; 
v_k_4706_ = lean_ctor_get(v___x_4590_, 0);
lean_inc(v_k_4706_);
v_v_4707_ = lean_ctor_get(v___x_4590_, 1);
lean_inc(v_v_4707_);
lean_dec_ref(v___x_4590_);
v_k_4708_ = lean_ctor_get(v_r_4438_, 1);
v_v_4709_ = lean_ctor_get(v_r_4438_, 2);
v_isSharedCheck_4723_ = !lean_is_exclusive(v_r_4438_);
if (v_isSharedCheck_4723_ == 0)
{
lean_object* v_unused_4724_; lean_object* v_unused_4725_; lean_object* v_unused_4726_; 
v_unused_4724_ = lean_ctor_get(v_r_4438_, 4);
lean_dec(v_unused_4724_);
v_unused_4725_ = lean_ctor_get(v_r_4438_, 3);
lean_dec(v_unused_4725_);
v_unused_4726_ = lean_ctor_get(v_r_4438_, 0);
lean_dec(v_unused_4726_);
v___x_4711_ = v_r_4438_;
v_isShared_4712_ = v_isSharedCheck_4723_;
goto v_resetjp_4710_;
}
else
{
lean_inc(v_v_4709_);
lean_inc(v_k_4708_);
lean_dec(v_r_4438_);
v___x_4711_ = lean_box(0);
v_isShared_4712_ = v_isSharedCheck_4723_;
goto v_resetjp_4710_;
}
v_resetjp_4710_:
{
lean_object* v___x_4713_; lean_object* v___x_4715_; 
v___x_4713_ = lean_unsigned_to_nat(3u);
if (v_isShared_4712_ == 0)
{
lean_ctor_set(v___x_4711_, 4, v_l_4437_);
lean_ctor_set(v___x_4711_, 3, v_l_4437_);
lean_ctor_set(v___x_4711_, 2, v_v_4436_);
lean_ctor_set(v___x_4711_, 1, v_k_4435_);
lean_ctor_set(v___x_4711_, 0, v___x_4444_);
v___x_4715_ = v___x_4711_;
goto v_reusejp_4714_;
}
else
{
lean_object* v_reuseFailAlloc_4722_; 
v_reuseFailAlloc_4722_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4722_, 0, v___x_4444_);
lean_ctor_set(v_reuseFailAlloc_4722_, 1, v_k_4435_);
lean_ctor_set(v_reuseFailAlloc_4722_, 2, v_v_4436_);
lean_ctor_set(v_reuseFailAlloc_4722_, 3, v_l_4437_);
lean_ctor_set(v_reuseFailAlloc_4722_, 4, v_l_4437_);
v___x_4715_ = v_reuseFailAlloc_4722_;
goto v_reusejp_4714_;
}
v_reusejp_4714_:
{
lean_object* v___x_4717_; 
if (v_isShared_4589_ == 0)
{
lean_ctor_set(v___x_4588_, 4, v_l_4437_);
lean_ctor_set(v___x_4588_, 3, v_l_4437_);
lean_ctor_set(v___x_4588_, 2, v_v_4707_);
lean_ctor_set(v___x_4588_, 1, v_k_4706_);
lean_ctor_set(v___x_4588_, 0, v___x_4444_);
v___x_4717_ = v___x_4588_;
goto v_reusejp_4716_;
}
else
{
lean_object* v_reuseFailAlloc_4721_; 
v_reuseFailAlloc_4721_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4721_, 0, v___x_4444_);
lean_ctor_set(v_reuseFailAlloc_4721_, 1, v_k_4706_);
lean_ctor_set(v_reuseFailAlloc_4721_, 2, v_v_4707_);
lean_ctor_set(v_reuseFailAlloc_4721_, 3, v_l_4437_);
lean_ctor_set(v_reuseFailAlloc_4721_, 4, v_l_4437_);
v___x_4717_ = v_reuseFailAlloc_4721_;
goto v_reusejp_4716_;
}
v_reusejp_4716_:
{
lean_object* v___x_4719_; 
if (v_isShared_4705_ == 0)
{
lean_ctor_set(v___x_4704_, 4, v___x_4717_);
lean_ctor_set(v___x_4704_, 3, v___x_4715_);
lean_ctor_set(v___x_4704_, 2, v_v_4709_);
lean_ctor_set(v___x_4704_, 1, v_k_4708_);
lean_ctor_set(v___x_4704_, 0, v___x_4713_);
v___x_4719_ = v___x_4704_;
goto v_reusejp_4718_;
}
else
{
lean_object* v_reuseFailAlloc_4720_; 
v_reuseFailAlloc_4720_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4720_, 0, v___x_4713_);
lean_ctor_set(v_reuseFailAlloc_4720_, 1, v_k_4708_);
lean_ctor_set(v_reuseFailAlloc_4720_, 2, v_v_4709_);
lean_ctor_set(v_reuseFailAlloc_4720_, 3, v___x_4715_);
lean_ctor_set(v_reuseFailAlloc_4720_, 4, v___x_4717_);
v___x_4719_ = v_reuseFailAlloc_4720_;
goto v_reusejp_4718_;
}
v_reusejp_4718_:
{
return v___x_4719_;
}
}
}
}
}
}
else
{
lean_object* v_k_4733_; lean_object* v_v_4734_; lean_object* v___x_4735_; lean_object* v___x_4737_; 
v_k_4733_ = lean_ctor_get(v___x_4590_, 0);
lean_inc(v_k_4733_);
v_v_4734_ = lean_ctor_get(v___x_4590_, 1);
lean_inc(v_v_4734_);
lean_dec_ref(v___x_4590_);
v___x_4735_ = lean_unsigned_to_nat(2u);
if (v_isShared_4589_ == 0)
{
lean_ctor_set(v___x_4588_, 4, v_r_4438_);
lean_ctor_set(v___x_4588_, 3, v_l_4254_);
lean_ctor_set(v___x_4588_, 2, v_v_4734_);
lean_ctor_set(v___x_4588_, 1, v_k_4733_);
lean_ctor_set(v___x_4588_, 0, v___x_4735_);
v___x_4737_ = v___x_4588_;
goto v_reusejp_4736_;
}
else
{
lean_object* v_reuseFailAlloc_4738_; 
v_reuseFailAlloc_4738_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4738_, 0, v___x_4735_);
lean_ctor_set(v_reuseFailAlloc_4738_, 1, v_k_4733_);
lean_ctor_set(v_reuseFailAlloc_4738_, 2, v_v_4734_);
lean_ctor_set(v_reuseFailAlloc_4738_, 3, v_l_4254_);
lean_ctor_set(v_reuseFailAlloc_4738_, 4, v_r_4438_);
v___x_4737_ = v_reuseFailAlloc_4738_;
goto v_reusejp_4736_;
}
v_reusejp_4736_:
{
return v___x_4737_;
}
}
}
}
}
}
}
else
{
return v_l_4254_;
}
}
else
{
return v_r_4255_;
}
}
default: 
{
lean_object* v_impl_4745_; lean_object* v___x_4746_; 
v_impl_4745_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_4250_, v_r_4255_);
v___x_4746_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_4745_) == 0)
{
if (lean_obj_tag(v_l_4254_) == 0)
{
lean_object* v_size_4747_; lean_object* v_size_4748_; lean_object* v_k_4749_; lean_object* v_v_4750_; lean_object* v_l_4751_; lean_object* v_r_4752_; lean_object* v___x_4753_; lean_object* v___x_4754_; uint8_t v___x_4755_; 
v_size_4747_ = lean_ctor_get(v_impl_4745_, 0);
v_size_4748_ = lean_ctor_get(v_l_4254_, 0);
v_k_4749_ = lean_ctor_get(v_l_4254_, 1);
v_v_4750_ = lean_ctor_get(v_l_4254_, 2);
v_l_4751_ = lean_ctor_get(v_l_4254_, 3);
v_r_4752_ = lean_ctor_get(v_l_4254_, 4);
lean_inc(v_r_4752_);
v___x_4753_ = lean_unsigned_to_nat(3u);
v___x_4754_ = lean_nat_mul(v___x_4753_, v_size_4747_);
v___x_4755_ = lean_nat_dec_lt(v___x_4754_, v_size_4748_);
lean_dec(v___x_4754_);
if (v___x_4755_ == 0)
{
lean_object* v___x_4756_; lean_object* v___x_4757_; lean_object* v___x_4759_; 
lean_dec(v_r_4752_);
v___x_4756_ = lean_nat_add(v___x_4746_, v_size_4748_);
v___x_4757_ = lean_nat_add(v___x_4756_, v_size_4747_);
lean_dec(v___x_4756_);
if (v_isShared_4258_ == 0)
{
lean_ctor_set(v___x_4257_, 4, v_impl_4745_);
lean_ctor_set(v___x_4257_, 0, v___x_4757_);
v___x_4759_ = v___x_4257_;
goto v_reusejp_4758_;
}
else
{
lean_object* v_reuseFailAlloc_4760_; 
v_reuseFailAlloc_4760_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4760_, 0, v___x_4757_);
lean_ctor_set(v_reuseFailAlloc_4760_, 1, v_k_4252_);
lean_ctor_set(v_reuseFailAlloc_4760_, 2, v_v_4253_);
lean_ctor_set(v_reuseFailAlloc_4760_, 3, v_l_4254_);
lean_ctor_set(v_reuseFailAlloc_4760_, 4, v_impl_4745_);
v___x_4759_ = v_reuseFailAlloc_4760_;
goto v_reusejp_4758_;
}
v_reusejp_4758_:
{
return v___x_4759_;
}
}
else
{
lean_object* v___x_4762_; uint8_t v_isShared_4763_; uint8_t v_isSharedCheck_4826_; 
lean_inc(v_l_4751_);
lean_inc(v_v_4750_);
lean_inc(v_k_4749_);
lean_inc(v_size_4748_);
v_isSharedCheck_4826_ = !lean_is_exclusive(v_l_4254_);
if (v_isSharedCheck_4826_ == 0)
{
lean_object* v_unused_4827_; lean_object* v_unused_4828_; lean_object* v_unused_4829_; lean_object* v_unused_4830_; lean_object* v_unused_4831_; 
v_unused_4827_ = lean_ctor_get(v_l_4254_, 4);
lean_dec(v_unused_4827_);
v_unused_4828_ = lean_ctor_get(v_l_4254_, 3);
lean_dec(v_unused_4828_);
v_unused_4829_ = lean_ctor_get(v_l_4254_, 2);
lean_dec(v_unused_4829_);
v_unused_4830_ = lean_ctor_get(v_l_4254_, 1);
lean_dec(v_unused_4830_);
v_unused_4831_ = lean_ctor_get(v_l_4254_, 0);
lean_dec(v_unused_4831_);
v___x_4762_ = v_l_4254_;
v_isShared_4763_ = v_isSharedCheck_4826_;
goto v_resetjp_4761_;
}
else
{
lean_dec(v_l_4254_);
v___x_4762_ = lean_box(0);
v_isShared_4763_ = v_isSharedCheck_4826_;
goto v_resetjp_4761_;
}
v_resetjp_4761_:
{
lean_object* v_size_4764_; lean_object* v_size_4765_; lean_object* v_k_4766_; lean_object* v_v_4767_; lean_object* v_l_4768_; lean_object* v_r_4769_; lean_object* v___x_4770_; lean_object* v___x_4771_; uint8_t v___x_4772_; 
v_size_4764_ = lean_ctor_get(v_l_4751_, 0);
v_size_4765_ = lean_ctor_get(v_r_4752_, 0);
v_k_4766_ = lean_ctor_get(v_r_4752_, 1);
v_v_4767_ = lean_ctor_get(v_r_4752_, 2);
v_l_4768_ = lean_ctor_get(v_r_4752_, 3);
v_r_4769_ = lean_ctor_get(v_r_4752_, 4);
v___x_4770_ = lean_unsigned_to_nat(2u);
v___x_4771_ = lean_nat_mul(v___x_4770_, v_size_4764_);
v___x_4772_ = lean_nat_dec_lt(v_size_4765_, v___x_4771_);
lean_dec(v___x_4771_);
if (v___x_4772_ == 0)
{
lean_object* v___x_4774_; uint8_t v_isShared_4775_; uint8_t v_isSharedCheck_4801_; 
lean_inc(v_r_4769_);
lean_inc(v_l_4768_);
lean_inc(v_v_4767_);
lean_inc(v_k_4766_);
v_isSharedCheck_4801_ = !lean_is_exclusive(v_r_4752_);
if (v_isSharedCheck_4801_ == 0)
{
lean_object* v_unused_4802_; lean_object* v_unused_4803_; lean_object* v_unused_4804_; lean_object* v_unused_4805_; lean_object* v_unused_4806_; 
v_unused_4802_ = lean_ctor_get(v_r_4752_, 4);
lean_dec(v_unused_4802_);
v_unused_4803_ = lean_ctor_get(v_r_4752_, 3);
lean_dec(v_unused_4803_);
v_unused_4804_ = lean_ctor_get(v_r_4752_, 2);
lean_dec(v_unused_4804_);
v_unused_4805_ = lean_ctor_get(v_r_4752_, 1);
lean_dec(v_unused_4805_);
v_unused_4806_ = lean_ctor_get(v_r_4752_, 0);
lean_dec(v_unused_4806_);
v___x_4774_ = v_r_4752_;
v_isShared_4775_ = v_isSharedCheck_4801_;
goto v_resetjp_4773_;
}
else
{
lean_dec(v_r_4752_);
v___x_4774_ = lean_box(0);
v_isShared_4775_ = v_isSharedCheck_4801_;
goto v_resetjp_4773_;
}
v_resetjp_4773_:
{
lean_object* v___x_4776_; lean_object* v___x_4777_; lean_object* v___y_4779_; lean_object* v___y_4780_; lean_object* v___y_4781_; lean_object* v___x_4789_; lean_object* v___y_4791_; 
v___x_4776_ = lean_nat_add(v___x_4746_, v_size_4748_);
lean_dec(v_size_4748_);
v___x_4777_ = lean_nat_add(v___x_4776_, v_size_4747_);
lean_dec(v___x_4776_);
v___x_4789_ = lean_nat_add(v___x_4746_, v_size_4764_);
if (lean_obj_tag(v_l_4768_) == 0)
{
lean_object* v_size_4799_; 
v_size_4799_ = lean_ctor_get(v_l_4768_, 0);
lean_inc(v_size_4799_);
v___y_4791_ = v_size_4799_;
goto v___jp_4790_;
}
else
{
lean_object* v___x_4800_; 
v___x_4800_ = lean_unsigned_to_nat(0u);
v___y_4791_ = v___x_4800_;
goto v___jp_4790_;
}
v___jp_4778_:
{
lean_object* v___x_4782_; lean_object* v___x_4784_; 
v___x_4782_ = lean_nat_add(v___y_4780_, v___y_4781_);
lean_dec(v___y_4781_);
lean_dec(v___y_4780_);
if (v_isShared_4775_ == 0)
{
lean_ctor_set(v___x_4774_, 4, v_impl_4745_);
lean_ctor_set(v___x_4774_, 3, v_r_4769_);
lean_ctor_set(v___x_4774_, 2, v_v_4253_);
lean_ctor_set(v___x_4774_, 1, v_k_4252_);
lean_ctor_set(v___x_4774_, 0, v___x_4782_);
v___x_4784_ = v___x_4774_;
goto v_reusejp_4783_;
}
else
{
lean_object* v_reuseFailAlloc_4788_; 
v_reuseFailAlloc_4788_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4788_, 0, v___x_4782_);
lean_ctor_set(v_reuseFailAlloc_4788_, 1, v_k_4252_);
lean_ctor_set(v_reuseFailAlloc_4788_, 2, v_v_4253_);
lean_ctor_set(v_reuseFailAlloc_4788_, 3, v_r_4769_);
lean_ctor_set(v_reuseFailAlloc_4788_, 4, v_impl_4745_);
v___x_4784_ = v_reuseFailAlloc_4788_;
goto v_reusejp_4783_;
}
v_reusejp_4783_:
{
lean_object* v___x_4786_; 
if (v_isShared_4763_ == 0)
{
lean_ctor_set(v___x_4762_, 4, v___x_4784_);
lean_ctor_set(v___x_4762_, 3, v___y_4779_);
lean_ctor_set(v___x_4762_, 2, v_v_4767_);
lean_ctor_set(v___x_4762_, 1, v_k_4766_);
lean_ctor_set(v___x_4762_, 0, v___x_4777_);
v___x_4786_ = v___x_4762_;
goto v_reusejp_4785_;
}
else
{
lean_object* v_reuseFailAlloc_4787_; 
v_reuseFailAlloc_4787_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4787_, 0, v___x_4777_);
lean_ctor_set(v_reuseFailAlloc_4787_, 1, v_k_4766_);
lean_ctor_set(v_reuseFailAlloc_4787_, 2, v_v_4767_);
lean_ctor_set(v_reuseFailAlloc_4787_, 3, v___y_4779_);
lean_ctor_set(v_reuseFailAlloc_4787_, 4, v___x_4784_);
v___x_4786_ = v_reuseFailAlloc_4787_;
goto v_reusejp_4785_;
}
v_reusejp_4785_:
{
return v___x_4786_;
}
}
}
v___jp_4790_:
{
lean_object* v___x_4792_; lean_object* v___x_4794_; 
v___x_4792_ = lean_nat_add(v___x_4789_, v___y_4791_);
lean_dec(v___y_4791_);
lean_dec(v___x_4789_);
if (v_isShared_4258_ == 0)
{
lean_ctor_set(v___x_4257_, 4, v_l_4768_);
lean_ctor_set(v___x_4257_, 3, v_l_4751_);
lean_ctor_set(v___x_4257_, 2, v_v_4750_);
lean_ctor_set(v___x_4257_, 1, v_k_4749_);
lean_ctor_set(v___x_4257_, 0, v___x_4792_);
v___x_4794_ = v___x_4257_;
goto v_reusejp_4793_;
}
else
{
lean_object* v_reuseFailAlloc_4798_; 
v_reuseFailAlloc_4798_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4798_, 0, v___x_4792_);
lean_ctor_set(v_reuseFailAlloc_4798_, 1, v_k_4749_);
lean_ctor_set(v_reuseFailAlloc_4798_, 2, v_v_4750_);
lean_ctor_set(v_reuseFailAlloc_4798_, 3, v_l_4751_);
lean_ctor_set(v_reuseFailAlloc_4798_, 4, v_l_4768_);
v___x_4794_ = v_reuseFailAlloc_4798_;
goto v_reusejp_4793_;
}
v_reusejp_4793_:
{
lean_object* v___x_4795_; 
v___x_4795_ = lean_nat_add(v___x_4746_, v_size_4747_);
if (lean_obj_tag(v_r_4769_) == 0)
{
lean_object* v_size_4796_; 
v_size_4796_ = lean_ctor_get(v_r_4769_, 0);
lean_inc(v_size_4796_);
v___y_4779_ = v___x_4794_;
v___y_4780_ = v___x_4795_;
v___y_4781_ = v_size_4796_;
goto v___jp_4778_;
}
else
{
lean_object* v___x_4797_; 
v___x_4797_ = lean_unsigned_to_nat(0u);
v___y_4779_ = v___x_4794_;
v___y_4780_ = v___x_4795_;
v___y_4781_ = v___x_4797_;
goto v___jp_4778_;
}
}
}
}
}
else
{
lean_object* v___x_4807_; lean_object* v___x_4808_; lean_object* v___x_4809_; lean_object* v___x_4810_; lean_object* v___x_4812_; 
lean_del_object(v___x_4257_);
v___x_4807_ = lean_nat_add(v___x_4746_, v_size_4748_);
lean_dec(v_size_4748_);
v___x_4808_ = lean_nat_add(v___x_4807_, v_size_4747_);
lean_dec(v___x_4807_);
v___x_4809_ = lean_nat_add(v___x_4746_, v_size_4747_);
v___x_4810_ = lean_nat_add(v___x_4809_, v_size_4765_);
lean_dec(v___x_4809_);
lean_inc_ref(v_impl_4745_);
if (v_isShared_4763_ == 0)
{
lean_ctor_set(v___x_4762_, 4, v_impl_4745_);
lean_ctor_set(v___x_4762_, 3, v_r_4752_);
lean_ctor_set(v___x_4762_, 2, v_v_4253_);
lean_ctor_set(v___x_4762_, 1, v_k_4252_);
lean_ctor_set(v___x_4762_, 0, v___x_4810_);
v___x_4812_ = v___x_4762_;
goto v_reusejp_4811_;
}
else
{
lean_object* v_reuseFailAlloc_4825_; 
v_reuseFailAlloc_4825_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4825_, 0, v___x_4810_);
lean_ctor_set(v_reuseFailAlloc_4825_, 1, v_k_4252_);
lean_ctor_set(v_reuseFailAlloc_4825_, 2, v_v_4253_);
lean_ctor_set(v_reuseFailAlloc_4825_, 3, v_r_4752_);
lean_ctor_set(v_reuseFailAlloc_4825_, 4, v_impl_4745_);
v___x_4812_ = v_reuseFailAlloc_4825_;
goto v_reusejp_4811_;
}
v_reusejp_4811_:
{
lean_object* v___x_4814_; uint8_t v_isShared_4815_; uint8_t v_isSharedCheck_4819_; 
v_isSharedCheck_4819_ = !lean_is_exclusive(v_impl_4745_);
if (v_isSharedCheck_4819_ == 0)
{
lean_object* v_unused_4820_; lean_object* v_unused_4821_; lean_object* v_unused_4822_; lean_object* v_unused_4823_; lean_object* v_unused_4824_; 
v_unused_4820_ = lean_ctor_get(v_impl_4745_, 4);
lean_dec(v_unused_4820_);
v_unused_4821_ = lean_ctor_get(v_impl_4745_, 3);
lean_dec(v_unused_4821_);
v_unused_4822_ = lean_ctor_get(v_impl_4745_, 2);
lean_dec(v_unused_4822_);
v_unused_4823_ = lean_ctor_get(v_impl_4745_, 1);
lean_dec(v_unused_4823_);
v_unused_4824_ = lean_ctor_get(v_impl_4745_, 0);
lean_dec(v_unused_4824_);
v___x_4814_ = v_impl_4745_;
v_isShared_4815_ = v_isSharedCheck_4819_;
goto v_resetjp_4813_;
}
else
{
lean_dec(v_impl_4745_);
v___x_4814_ = lean_box(0);
v_isShared_4815_ = v_isSharedCheck_4819_;
goto v_resetjp_4813_;
}
v_resetjp_4813_:
{
lean_object* v___x_4817_; 
if (v_isShared_4815_ == 0)
{
lean_ctor_set(v___x_4814_, 4, v___x_4812_);
lean_ctor_set(v___x_4814_, 3, v_l_4751_);
lean_ctor_set(v___x_4814_, 2, v_v_4750_);
lean_ctor_set(v___x_4814_, 1, v_k_4749_);
lean_ctor_set(v___x_4814_, 0, v___x_4808_);
v___x_4817_ = v___x_4814_;
goto v_reusejp_4816_;
}
else
{
lean_object* v_reuseFailAlloc_4818_; 
v_reuseFailAlloc_4818_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4818_, 0, v___x_4808_);
lean_ctor_set(v_reuseFailAlloc_4818_, 1, v_k_4749_);
lean_ctor_set(v_reuseFailAlloc_4818_, 2, v_v_4750_);
lean_ctor_set(v_reuseFailAlloc_4818_, 3, v_l_4751_);
lean_ctor_set(v_reuseFailAlloc_4818_, 4, v___x_4812_);
v___x_4817_ = v_reuseFailAlloc_4818_;
goto v_reusejp_4816_;
}
v_reusejp_4816_:
{
return v___x_4817_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_4832_; lean_object* v___x_4833_; lean_object* v___x_4835_; 
v_size_4832_ = lean_ctor_get(v_impl_4745_, 0);
v___x_4833_ = lean_nat_add(v___x_4746_, v_size_4832_);
if (v_isShared_4258_ == 0)
{
lean_ctor_set(v___x_4257_, 4, v_impl_4745_);
lean_ctor_set(v___x_4257_, 0, v___x_4833_);
v___x_4835_ = v___x_4257_;
goto v_reusejp_4834_;
}
else
{
lean_object* v_reuseFailAlloc_4836_; 
v_reuseFailAlloc_4836_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4836_, 0, v___x_4833_);
lean_ctor_set(v_reuseFailAlloc_4836_, 1, v_k_4252_);
lean_ctor_set(v_reuseFailAlloc_4836_, 2, v_v_4253_);
lean_ctor_set(v_reuseFailAlloc_4836_, 3, v_l_4254_);
lean_ctor_set(v_reuseFailAlloc_4836_, 4, v_impl_4745_);
v___x_4835_ = v_reuseFailAlloc_4836_;
goto v_reusejp_4834_;
}
v_reusejp_4834_:
{
return v___x_4835_;
}
}
}
else
{
if (lean_obj_tag(v_l_4254_) == 0)
{
lean_object* v_l_4837_; 
v_l_4837_ = lean_ctor_get(v_l_4254_, 3);
if (lean_obj_tag(v_l_4837_) == 0)
{
lean_object* v_r_4838_; 
lean_inc_ref(v_l_4837_);
v_r_4838_ = lean_ctor_get(v_l_4254_, 4);
lean_inc(v_r_4838_);
if (lean_obj_tag(v_r_4838_) == 0)
{
lean_object* v_size_4839_; lean_object* v_k_4840_; lean_object* v_v_4841_; lean_object* v___x_4843_; uint8_t v_isShared_4844_; uint8_t v_isSharedCheck_4854_; 
v_size_4839_ = lean_ctor_get(v_l_4254_, 0);
v_k_4840_ = lean_ctor_get(v_l_4254_, 1);
v_v_4841_ = lean_ctor_get(v_l_4254_, 2);
v_isSharedCheck_4854_ = !lean_is_exclusive(v_l_4254_);
if (v_isSharedCheck_4854_ == 0)
{
lean_object* v_unused_4855_; lean_object* v_unused_4856_; 
v_unused_4855_ = lean_ctor_get(v_l_4254_, 4);
lean_dec(v_unused_4855_);
v_unused_4856_ = lean_ctor_get(v_l_4254_, 3);
lean_dec(v_unused_4856_);
v___x_4843_ = v_l_4254_;
v_isShared_4844_ = v_isSharedCheck_4854_;
goto v_resetjp_4842_;
}
else
{
lean_inc(v_v_4841_);
lean_inc(v_k_4840_);
lean_inc(v_size_4839_);
lean_dec(v_l_4254_);
v___x_4843_ = lean_box(0);
v_isShared_4844_ = v_isSharedCheck_4854_;
goto v_resetjp_4842_;
}
v_resetjp_4842_:
{
lean_object* v_size_4845_; lean_object* v___x_4846_; lean_object* v___x_4847_; lean_object* v___x_4849_; 
v_size_4845_ = lean_ctor_get(v_r_4838_, 0);
v___x_4846_ = lean_nat_add(v___x_4746_, v_size_4839_);
lean_dec(v_size_4839_);
v___x_4847_ = lean_nat_add(v___x_4746_, v_size_4845_);
if (v_isShared_4844_ == 0)
{
lean_ctor_set(v___x_4843_, 4, v_impl_4745_);
lean_ctor_set(v___x_4843_, 3, v_r_4838_);
lean_ctor_set(v___x_4843_, 2, v_v_4253_);
lean_ctor_set(v___x_4843_, 1, v_k_4252_);
lean_ctor_set(v___x_4843_, 0, v___x_4847_);
v___x_4849_ = v___x_4843_;
goto v_reusejp_4848_;
}
else
{
lean_object* v_reuseFailAlloc_4853_; 
v_reuseFailAlloc_4853_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4853_, 0, v___x_4847_);
lean_ctor_set(v_reuseFailAlloc_4853_, 1, v_k_4252_);
lean_ctor_set(v_reuseFailAlloc_4853_, 2, v_v_4253_);
lean_ctor_set(v_reuseFailAlloc_4853_, 3, v_r_4838_);
lean_ctor_set(v_reuseFailAlloc_4853_, 4, v_impl_4745_);
v___x_4849_ = v_reuseFailAlloc_4853_;
goto v_reusejp_4848_;
}
v_reusejp_4848_:
{
lean_object* v___x_4851_; 
if (v_isShared_4258_ == 0)
{
lean_ctor_set(v___x_4257_, 4, v___x_4849_);
lean_ctor_set(v___x_4257_, 3, v_l_4837_);
lean_ctor_set(v___x_4257_, 2, v_v_4841_);
lean_ctor_set(v___x_4257_, 1, v_k_4840_);
lean_ctor_set(v___x_4257_, 0, v___x_4846_);
v___x_4851_ = v___x_4257_;
goto v_reusejp_4850_;
}
else
{
lean_object* v_reuseFailAlloc_4852_; 
v_reuseFailAlloc_4852_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4852_, 0, v___x_4846_);
lean_ctor_set(v_reuseFailAlloc_4852_, 1, v_k_4840_);
lean_ctor_set(v_reuseFailAlloc_4852_, 2, v_v_4841_);
lean_ctor_set(v_reuseFailAlloc_4852_, 3, v_l_4837_);
lean_ctor_set(v_reuseFailAlloc_4852_, 4, v___x_4849_);
v___x_4851_ = v_reuseFailAlloc_4852_;
goto v_reusejp_4850_;
}
v_reusejp_4850_:
{
return v___x_4851_;
}
}
}
}
else
{
lean_object* v_k_4857_; lean_object* v_v_4858_; lean_object* v___x_4860_; uint8_t v_isShared_4861_; uint8_t v_isSharedCheck_4869_; 
v_k_4857_ = lean_ctor_get(v_l_4254_, 1);
v_v_4858_ = lean_ctor_get(v_l_4254_, 2);
v_isSharedCheck_4869_ = !lean_is_exclusive(v_l_4254_);
if (v_isSharedCheck_4869_ == 0)
{
lean_object* v_unused_4870_; lean_object* v_unused_4871_; lean_object* v_unused_4872_; 
v_unused_4870_ = lean_ctor_get(v_l_4254_, 4);
lean_dec(v_unused_4870_);
v_unused_4871_ = lean_ctor_get(v_l_4254_, 3);
lean_dec(v_unused_4871_);
v_unused_4872_ = lean_ctor_get(v_l_4254_, 0);
lean_dec(v_unused_4872_);
v___x_4860_ = v_l_4254_;
v_isShared_4861_ = v_isSharedCheck_4869_;
goto v_resetjp_4859_;
}
else
{
lean_inc(v_v_4858_);
lean_inc(v_k_4857_);
lean_dec(v_l_4254_);
v___x_4860_ = lean_box(0);
v_isShared_4861_ = v_isSharedCheck_4869_;
goto v_resetjp_4859_;
}
v_resetjp_4859_:
{
lean_object* v___x_4862_; lean_object* v___x_4864_; 
v___x_4862_ = lean_unsigned_to_nat(3u);
if (v_isShared_4861_ == 0)
{
lean_ctor_set(v___x_4860_, 3, v_r_4838_);
lean_ctor_set(v___x_4860_, 2, v_v_4253_);
lean_ctor_set(v___x_4860_, 1, v_k_4252_);
lean_ctor_set(v___x_4860_, 0, v___x_4746_);
v___x_4864_ = v___x_4860_;
goto v_reusejp_4863_;
}
else
{
lean_object* v_reuseFailAlloc_4868_; 
v_reuseFailAlloc_4868_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4868_, 0, v___x_4746_);
lean_ctor_set(v_reuseFailAlloc_4868_, 1, v_k_4252_);
lean_ctor_set(v_reuseFailAlloc_4868_, 2, v_v_4253_);
lean_ctor_set(v_reuseFailAlloc_4868_, 3, v_r_4838_);
lean_ctor_set(v_reuseFailAlloc_4868_, 4, v_r_4838_);
v___x_4864_ = v_reuseFailAlloc_4868_;
goto v_reusejp_4863_;
}
v_reusejp_4863_:
{
lean_object* v___x_4866_; 
if (v_isShared_4258_ == 0)
{
lean_ctor_set(v___x_4257_, 4, v___x_4864_);
lean_ctor_set(v___x_4257_, 3, v_l_4837_);
lean_ctor_set(v___x_4257_, 2, v_v_4858_);
lean_ctor_set(v___x_4257_, 1, v_k_4857_);
lean_ctor_set(v___x_4257_, 0, v___x_4862_);
v___x_4866_ = v___x_4257_;
goto v_reusejp_4865_;
}
else
{
lean_object* v_reuseFailAlloc_4867_; 
v_reuseFailAlloc_4867_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4867_, 0, v___x_4862_);
lean_ctor_set(v_reuseFailAlloc_4867_, 1, v_k_4857_);
lean_ctor_set(v_reuseFailAlloc_4867_, 2, v_v_4858_);
lean_ctor_set(v_reuseFailAlloc_4867_, 3, v_l_4837_);
lean_ctor_set(v_reuseFailAlloc_4867_, 4, v___x_4864_);
v___x_4866_ = v_reuseFailAlloc_4867_;
goto v_reusejp_4865_;
}
v_reusejp_4865_:
{
return v___x_4866_;
}
}
}
}
}
else
{
lean_object* v_r_4873_; 
v_r_4873_ = lean_ctor_get(v_l_4254_, 4);
lean_inc(v_r_4873_);
if (lean_obj_tag(v_r_4873_) == 0)
{
lean_object* v_k_4874_; lean_object* v_v_4875_; lean_object* v___x_4877_; uint8_t v_isShared_4878_; uint8_t v_isSharedCheck_4898_; 
lean_inc(v_l_4837_);
v_k_4874_ = lean_ctor_get(v_l_4254_, 1);
v_v_4875_ = lean_ctor_get(v_l_4254_, 2);
v_isSharedCheck_4898_ = !lean_is_exclusive(v_l_4254_);
if (v_isSharedCheck_4898_ == 0)
{
lean_object* v_unused_4899_; lean_object* v_unused_4900_; lean_object* v_unused_4901_; 
v_unused_4899_ = lean_ctor_get(v_l_4254_, 4);
lean_dec(v_unused_4899_);
v_unused_4900_ = lean_ctor_get(v_l_4254_, 3);
lean_dec(v_unused_4900_);
v_unused_4901_ = lean_ctor_get(v_l_4254_, 0);
lean_dec(v_unused_4901_);
v___x_4877_ = v_l_4254_;
v_isShared_4878_ = v_isSharedCheck_4898_;
goto v_resetjp_4876_;
}
else
{
lean_inc(v_v_4875_);
lean_inc(v_k_4874_);
lean_dec(v_l_4254_);
v___x_4877_ = lean_box(0);
v_isShared_4878_ = v_isSharedCheck_4898_;
goto v_resetjp_4876_;
}
v_resetjp_4876_:
{
lean_object* v_k_4879_; lean_object* v_v_4880_; lean_object* v___x_4882_; uint8_t v_isShared_4883_; uint8_t v_isSharedCheck_4894_; 
v_k_4879_ = lean_ctor_get(v_r_4873_, 1);
v_v_4880_ = lean_ctor_get(v_r_4873_, 2);
v_isSharedCheck_4894_ = !lean_is_exclusive(v_r_4873_);
if (v_isSharedCheck_4894_ == 0)
{
lean_object* v_unused_4895_; lean_object* v_unused_4896_; lean_object* v_unused_4897_; 
v_unused_4895_ = lean_ctor_get(v_r_4873_, 4);
lean_dec(v_unused_4895_);
v_unused_4896_ = lean_ctor_get(v_r_4873_, 3);
lean_dec(v_unused_4896_);
v_unused_4897_ = lean_ctor_get(v_r_4873_, 0);
lean_dec(v_unused_4897_);
v___x_4882_ = v_r_4873_;
v_isShared_4883_ = v_isSharedCheck_4894_;
goto v_resetjp_4881_;
}
else
{
lean_inc(v_v_4880_);
lean_inc(v_k_4879_);
lean_dec(v_r_4873_);
v___x_4882_ = lean_box(0);
v_isShared_4883_ = v_isSharedCheck_4894_;
goto v_resetjp_4881_;
}
v_resetjp_4881_:
{
lean_object* v___x_4884_; lean_object* v___x_4886_; 
v___x_4884_ = lean_unsigned_to_nat(3u);
if (v_isShared_4883_ == 0)
{
lean_ctor_set(v___x_4882_, 4, v_l_4837_);
lean_ctor_set(v___x_4882_, 3, v_l_4837_);
lean_ctor_set(v___x_4882_, 2, v_v_4875_);
lean_ctor_set(v___x_4882_, 1, v_k_4874_);
lean_ctor_set(v___x_4882_, 0, v___x_4746_);
v___x_4886_ = v___x_4882_;
goto v_reusejp_4885_;
}
else
{
lean_object* v_reuseFailAlloc_4893_; 
v_reuseFailAlloc_4893_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4893_, 0, v___x_4746_);
lean_ctor_set(v_reuseFailAlloc_4893_, 1, v_k_4874_);
lean_ctor_set(v_reuseFailAlloc_4893_, 2, v_v_4875_);
lean_ctor_set(v_reuseFailAlloc_4893_, 3, v_l_4837_);
lean_ctor_set(v_reuseFailAlloc_4893_, 4, v_l_4837_);
v___x_4886_ = v_reuseFailAlloc_4893_;
goto v_reusejp_4885_;
}
v_reusejp_4885_:
{
lean_object* v___x_4888_; 
if (v_isShared_4878_ == 0)
{
lean_ctor_set(v___x_4877_, 4, v_l_4837_);
lean_ctor_set(v___x_4877_, 2, v_v_4253_);
lean_ctor_set(v___x_4877_, 1, v_k_4252_);
lean_ctor_set(v___x_4877_, 0, v___x_4746_);
v___x_4888_ = v___x_4877_;
goto v_reusejp_4887_;
}
else
{
lean_object* v_reuseFailAlloc_4892_; 
v_reuseFailAlloc_4892_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4892_, 0, v___x_4746_);
lean_ctor_set(v_reuseFailAlloc_4892_, 1, v_k_4252_);
lean_ctor_set(v_reuseFailAlloc_4892_, 2, v_v_4253_);
lean_ctor_set(v_reuseFailAlloc_4892_, 3, v_l_4837_);
lean_ctor_set(v_reuseFailAlloc_4892_, 4, v_l_4837_);
v___x_4888_ = v_reuseFailAlloc_4892_;
goto v_reusejp_4887_;
}
v_reusejp_4887_:
{
lean_object* v___x_4890_; 
if (v_isShared_4258_ == 0)
{
lean_ctor_set(v___x_4257_, 4, v___x_4888_);
lean_ctor_set(v___x_4257_, 3, v___x_4886_);
lean_ctor_set(v___x_4257_, 2, v_v_4880_);
lean_ctor_set(v___x_4257_, 1, v_k_4879_);
lean_ctor_set(v___x_4257_, 0, v___x_4884_);
v___x_4890_ = v___x_4257_;
goto v_reusejp_4889_;
}
else
{
lean_object* v_reuseFailAlloc_4891_; 
v_reuseFailAlloc_4891_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4891_, 0, v___x_4884_);
lean_ctor_set(v_reuseFailAlloc_4891_, 1, v_k_4879_);
lean_ctor_set(v_reuseFailAlloc_4891_, 2, v_v_4880_);
lean_ctor_set(v_reuseFailAlloc_4891_, 3, v___x_4886_);
lean_ctor_set(v_reuseFailAlloc_4891_, 4, v___x_4888_);
v___x_4890_ = v_reuseFailAlloc_4891_;
goto v_reusejp_4889_;
}
v_reusejp_4889_:
{
return v___x_4890_;
}
}
}
}
}
}
else
{
lean_object* v___x_4902_; lean_object* v___x_4904_; 
v___x_4902_ = lean_unsigned_to_nat(2u);
if (v_isShared_4258_ == 0)
{
lean_ctor_set(v___x_4257_, 4, v_r_4873_);
lean_ctor_set(v___x_4257_, 0, v___x_4902_);
v___x_4904_ = v___x_4257_;
goto v_reusejp_4903_;
}
else
{
lean_object* v_reuseFailAlloc_4905_; 
v_reuseFailAlloc_4905_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4905_, 0, v___x_4902_);
lean_ctor_set(v_reuseFailAlloc_4905_, 1, v_k_4252_);
lean_ctor_set(v_reuseFailAlloc_4905_, 2, v_v_4253_);
lean_ctor_set(v_reuseFailAlloc_4905_, 3, v_l_4254_);
lean_ctor_set(v_reuseFailAlloc_4905_, 4, v_r_4873_);
v___x_4904_ = v_reuseFailAlloc_4905_;
goto v_reusejp_4903_;
}
v_reusejp_4903_:
{
return v___x_4904_;
}
}
}
}
else
{
lean_object* v___x_4907_; 
if (v_isShared_4258_ == 0)
{
lean_ctor_set(v___x_4257_, 4, v_l_4254_);
lean_ctor_set(v___x_4257_, 0, v___x_4746_);
v___x_4907_ = v___x_4257_;
goto v_reusejp_4906_;
}
else
{
lean_object* v_reuseFailAlloc_4908_; 
v_reuseFailAlloc_4908_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4908_, 0, v___x_4746_);
lean_ctor_set(v_reuseFailAlloc_4908_, 1, v_k_4252_);
lean_ctor_set(v_reuseFailAlloc_4908_, 2, v_v_4253_);
lean_ctor_set(v_reuseFailAlloc_4908_, 3, v_l_4254_);
lean_ctor_set(v_reuseFailAlloc_4908_, 4, v_l_4254_);
v___x_4907_ = v_reuseFailAlloc_4908_;
goto v_reusejp_4906_;
}
v_reusejp_4906_:
{
return v___x_4907_;
}
}
}
}
}
}
}
else
{
return v_t_4251_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg___boxed(lean_object* v_k_4911_, lean_object* v_t_4912_){
_start:
{
lean_object* v_res_4913_; 
v_res_4913_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_4911_, v_t_4912_);
lean_dec(v_k_4911_);
return v_res_4913_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(lean_object* v_init_4914_, lean_object* v_x_4915_){
_start:
{
if (lean_obj_tag(v_x_4915_) == 0)
{
lean_object* v_k_4916_; lean_object* v_l_4917_; lean_object* v_r_4918_; lean_object* v___x_4919_; lean_object* v_ileans_4920_; lean_object* v_workers_4921_; lean_object* v___x_4923_; uint8_t v_isShared_4924_; uint8_t v_isSharedCheck_4930_; 
v_k_4916_ = lean_ctor_get(v_x_4915_, 1);
v_l_4917_ = lean_ctor_get(v_x_4915_, 3);
v_r_4918_ = lean_ctor_get(v_x_4915_, 4);
v___x_4919_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_init_4914_, v_l_4917_);
v_ileans_4920_ = lean_ctor_get(v___x_4919_, 0);
v_workers_4921_ = lean_ctor_get(v___x_4919_, 1);
v_isSharedCheck_4930_ = !lean_is_exclusive(v___x_4919_);
if (v_isSharedCheck_4930_ == 0)
{
v___x_4923_ = v___x_4919_;
v_isShared_4924_ = v_isSharedCheck_4930_;
goto v_resetjp_4922_;
}
else
{
lean_inc(v_workers_4921_);
lean_inc(v_ileans_4920_);
lean_dec(v___x_4919_);
v___x_4923_ = lean_box(0);
v_isShared_4924_ = v_isSharedCheck_4930_;
goto v_resetjp_4922_;
}
v_resetjp_4922_:
{
lean_object* v___x_4925_; lean_object* v___x_4927_; 
v___x_4925_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_4916_, v_ileans_4920_);
if (v_isShared_4924_ == 0)
{
lean_ctor_set(v___x_4923_, 0, v___x_4925_);
v___x_4927_ = v___x_4923_;
goto v_reusejp_4926_;
}
else
{
lean_object* v_reuseFailAlloc_4929_; 
v_reuseFailAlloc_4929_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4929_, 0, v___x_4925_);
lean_ctor_set(v_reuseFailAlloc_4929_, 1, v_workers_4921_);
v___x_4927_ = v_reuseFailAlloc_4929_;
goto v_reusejp_4926_;
}
v_reusejp_4926_:
{
v_init_4914_ = v___x_4927_;
v_x_4915_ = v_r_4918_;
goto _start;
}
}
}
else
{
return v_init_4914_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2___boxed(lean_object* v_init_4931_, lean_object* v_x_4932_){
_start:
{
lean_object* v_res_4933_; 
v_res_4933_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_init_4931_, v_x_4932_);
lean_dec(v_x_4932_);
return v_res_4933_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeIlean(lean_object* v_self_4934_, lean_object* v_path_4935_){
_start:
{
lean_object* v_ileans_4936_; lean_object* v___x_4937_; lean_object* v___x_4938_; 
v_ileans_4936_ = lean_ctor_get(v_self_4934_, 0);
lean_inc(v_ileans_4936_);
v___x_4937_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_4935_, v_ileans_4936_);
v___x_4938_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_self_4934_, v___x_4937_);
lean_dec(v___x_4937_);
return v___x_4938_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeIlean___boxed(lean_object* v_self_4939_, lean_object* v_path_4940_){
_start:
{
lean_object* v_res_4941_; 
v_res_4941_ = l_Lean_Server_References_removeIlean(v_self_4939_, v_path_4940_);
lean_dec_ref(v_path_4940_);
return v_res_4941_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0(lean_object* v_00_u03b2_4942_, lean_object* v_k_4943_, lean_object* v_t_4944_, lean_object* v_h_4945_){
_start:
{
lean_object* v___x_4946_; 
v___x_4946_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_k_4943_, v_t_4944_);
return v___x_4946_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___boxed(lean_object* v_00_u03b2_4947_, lean_object* v_k_4948_, lean_object* v_t_4949_, lean_object* v_h_4950_){
_start:
{
lean_object* v_res_4951_; 
v_res_4951_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0(v_00_u03b2_4947_, v_k_4948_, v_t_4949_, v_h_4950_);
lean_dec(v_k_4948_);
return v_res_4951_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1(lean_object* v_path_4952_, lean_object* v_t_4953_, lean_object* v_hl_4954_){
_start:
{
lean_object* v___x_4955_; 
v___x_4955_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___redArg(v_path_4952_, v_t_4953_);
return v___x_4955_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1___boxed(lean_object* v_path_4956_, lean_object* v_t_4957_, lean_object* v_hl_4958_){
_start:
{
lean_object* v_res_4959_; 
v_res_4959_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_Server_References_removeIlean_spec__1(v_path_4956_, v_t_4957_, v_hl_4958_);
lean_dec_ref(v_path_4956_);
return v_res_4959_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2(lean_object* v_init_4960_, lean_object* v_t_4961_){
_start:
{
lean_object* v___x_4962_; 
v___x_4962_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2_spec__2(v_init_4960_, v_t_4961_);
return v___x_4962_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2___boxed(lean_object* v_init_4963_, lean_object* v_t_4964_){
_start:
{
lean_object* v_res_4965_; 
v_res_4965_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_removeIlean_spec__2(v_init_4963_, v_t_4964_);
lean_dec(v_t_4964_);
return v_res_4965_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(lean_object* v_t_4966_, lean_object* v_k_4967_){
_start:
{
if (lean_obj_tag(v_t_4966_) == 0)
{
lean_object* v_k_4968_; lean_object* v_v_4969_; lean_object* v_l_4970_; lean_object* v_r_4971_; uint8_t v___x_4972_; 
v_k_4968_ = lean_ctor_get(v_t_4966_, 1);
v_v_4969_ = lean_ctor_get(v_t_4966_, 2);
v_l_4970_ = lean_ctor_get(v_t_4966_, 3);
v_r_4971_ = lean_ctor_get(v_t_4966_, 4);
v___x_4972_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4967_, v_k_4968_);
switch(v___x_4972_)
{
case 0:
{
v_t_4966_ = v_l_4970_;
goto _start;
}
case 1:
{
lean_object* v___x_4974_; 
lean_inc(v_v_4969_);
v___x_4974_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4974_, 0, v_v_4969_);
return v___x_4974_;
}
default: 
{
v_t_4966_ = v_r_4971_;
goto _start;
}
}
}
else
{
lean_object* v___x_4976_; 
v___x_4976_ = lean_box(0);
return v___x_4976_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg___boxed(lean_object* v_t_4977_, lean_object* v_k_4978_){
_start:
{
lean_object* v_res_4979_; 
v_res_4979_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_t_4977_, v_k_4978_);
lean_dec(v_k_4978_);
lean_dec(v_t_4977_);
return v_res_4979_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerSetupInfo(lean_object* v_self_4980_, lean_object* v_name_4981_, lean_object* v_moduleUri_4982_, lean_object* v_version_4983_, lean_object* v_directImports_4984_, uint8_t v_isSetupFailure_4985_){
_start:
{
lean_object* v___x_4987_; lean_object* v___x_4988_; 
v___x_4987_ = lean_box(1);
v___x_4988_ = l_Lean_Server_DirectImports_convertImportInfos(v_directImports_4984_);
if (lean_obj_tag(v___x_4988_) == 0)
{
lean_object* v_a_4989_; lean_object* v___x_4991_; uint8_t v_isShared_4992_; uint8_t v_isSharedCheck_5054_; 
v_a_4989_ = lean_ctor_get(v___x_4988_, 0);
v_isSharedCheck_5054_ = !lean_is_exclusive(v___x_4988_);
if (v_isSharedCheck_5054_ == 0)
{
v___x_4991_ = v___x_4988_;
v_isShared_4992_ = v_isSharedCheck_5054_;
goto v_resetjp_4990_;
}
else
{
lean_inc(v_a_4989_);
lean_dec(v___x_4988_);
v___x_4991_ = lean_box(0);
v_isShared_4992_ = v_isSharedCheck_5054_;
goto v_resetjp_4990_;
}
v_resetjp_4990_:
{
lean_object* v_ileans_4993_; lean_object* v_workers_4994_; lean_object* v___x_4995_; lean_object* v___x_4996_; lean_object* v___x_4997_; 
v_ileans_4993_ = lean_ctor_get(v_self_4980_, 0);
v_workers_4994_ = lean_ctor_get(v_self_4980_, 1);
v___x_4995_ = lean_box(v_isSetupFailure_4985_);
v___x_4996_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4996_, 0, v___x_4995_);
v___x_4997_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_4994_, v_name_4981_);
if (lean_obj_tag(v___x_4997_) == 1)
{
lean_object* v_val_4998_; lean_object* v_version_4999_; lean_object* v_refs_5000_; lean_object* v_decls_5001_; lean_object* v___x_5003_; uint8_t v_isShared_5004_; uint8_t v_isSharedCheck_5036_; 
v_val_4998_ = lean_ctor_get(v___x_4997_, 0);
lean_inc(v_val_4998_);
lean_dec_ref_known(v___x_4997_, 1);
v_version_4999_ = lean_ctor_get(v_val_4998_, 1);
v_refs_5000_ = lean_ctor_get(v_val_4998_, 4);
v_decls_5001_ = lean_ctor_get(v_val_4998_, 5);
v_isSharedCheck_5036_ = !lean_is_exclusive(v_val_4998_);
if (v_isSharedCheck_5036_ == 0)
{
lean_object* v_unused_5037_; lean_object* v_unused_5038_; lean_object* v_unused_5039_; 
v_unused_5037_ = lean_ctor_get(v_val_4998_, 3);
lean_dec(v_unused_5037_);
v_unused_5038_ = lean_ctor_get(v_val_4998_, 2);
lean_dec(v_unused_5038_);
v_unused_5039_ = lean_ctor_get(v_val_4998_, 0);
lean_dec(v_unused_5039_);
v___x_5003_ = v_val_4998_;
v_isShared_5004_ = v_isSharedCheck_5036_;
goto v_resetjp_5002_;
}
else
{
lean_inc(v_decls_5001_);
lean_inc(v_refs_5000_);
lean_inc(v_version_4999_);
lean_dec(v_val_4998_);
v___x_5003_ = lean_box(0);
v_isShared_5004_ = v_isSharedCheck_5036_;
goto v_resetjp_5002_;
}
v_resetjp_5002_:
{
uint8_t v___x_5005_; 
v___x_5005_ = lean_nat_dec_lt(v_version_4983_, v_version_4999_);
if (v___x_5005_ == 0)
{
lean_object* v___x_5007_; uint8_t v_isShared_5008_; uint8_t v_isSharedCheck_5030_; 
lean_inc(v_workers_4994_);
lean_inc(v_ileans_4993_);
v_isSharedCheck_5030_ = !lean_is_exclusive(v_self_4980_);
if (v_isSharedCheck_5030_ == 0)
{
lean_object* v_unused_5031_; lean_object* v_unused_5032_; 
v_unused_5031_ = lean_ctor_get(v_self_4980_, 1);
lean_dec(v_unused_5031_);
v_unused_5032_ = lean_ctor_get(v_self_4980_, 0);
lean_dec(v_unused_5032_);
v___x_5007_ = v_self_4980_;
v_isShared_5008_ = v_isSharedCheck_5030_;
goto v_resetjp_5006_;
}
else
{
lean_dec(v_self_4980_);
v___x_5007_ = lean_box(0);
v_isShared_5008_ = v_isSharedCheck_5030_;
goto v_resetjp_5006_;
}
v_resetjp_5006_:
{
uint8_t v___x_5009_; 
v___x_5009_ = lean_nat_dec_eq(v_version_4983_, v_version_4999_);
lean_dec(v_version_4999_);
if (v___x_5009_ == 0)
{
lean_object* v___x_5011_; 
lean_dec(v_decls_5001_);
lean_dec(v_refs_5000_);
if (v_isShared_5004_ == 0)
{
lean_ctor_set(v___x_5003_, 5, v___x_4987_);
lean_ctor_set(v___x_5003_, 4, v___x_4987_);
lean_ctor_set(v___x_5003_, 3, v___x_4996_);
lean_ctor_set(v___x_5003_, 2, v_a_4989_);
lean_ctor_set(v___x_5003_, 1, v_version_4983_);
lean_ctor_set(v___x_5003_, 0, v_moduleUri_4982_);
v___x_5011_ = v___x_5003_;
goto v_reusejp_5010_;
}
else
{
lean_object* v_reuseFailAlloc_5019_; 
v_reuseFailAlloc_5019_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5019_, 0, v_moduleUri_4982_);
lean_ctor_set(v_reuseFailAlloc_5019_, 1, v_version_4983_);
lean_ctor_set(v_reuseFailAlloc_5019_, 2, v_a_4989_);
lean_ctor_set(v_reuseFailAlloc_5019_, 3, v___x_4996_);
lean_ctor_set(v_reuseFailAlloc_5019_, 4, v___x_4987_);
lean_ctor_set(v_reuseFailAlloc_5019_, 5, v___x_4987_);
v___x_5011_ = v_reuseFailAlloc_5019_;
goto v_reusejp_5010_;
}
v_reusejp_5010_:
{
lean_object* v___x_5012_; lean_object* v___x_5014_; 
v___x_5012_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_4981_, v___x_5011_, v_workers_4994_);
if (v_isShared_5008_ == 0)
{
lean_ctor_set(v___x_5007_, 1, v___x_5012_);
v___x_5014_ = v___x_5007_;
goto v_reusejp_5013_;
}
else
{
lean_object* v_reuseFailAlloc_5018_; 
v_reuseFailAlloc_5018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5018_, 0, v_ileans_4993_);
lean_ctor_set(v_reuseFailAlloc_5018_, 1, v___x_5012_);
v___x_5014_ = v_reuseFailAlloc_5018_;
goto v_reusejp_5013_;
}
v_reusejp_5013_:
{
lean_object* v___x_5016_; 
if (v_isShared_4992_ == 0)
{
lean_ctor_set(v___x_4991_, 0, v___x_5014_);
v___x_5016_ = v___x_4991_;
goto v_reusejp_5015_;
}
else
{
lean_object* v_reuseFailAlloc_5017_; 
v_reuseFailAlloc_5017_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5017_, 0, v___x_5014_);
v___x_5016_ = v_reuseFailAlloc_5017_;
goto v_reusejp_5015_;
}
v_reusejp_5015_:
{
return v___x_5016_;
}
}
}
}
else
{
lean_object* v___x_5021_; 
if (v_isShared_5004_ == 0)
{
lean_ctor_set(v___x_5003_, 3, v___x_4996_);
lean_ctor_set(v___x_5003_, 2, v_a_4989_);
lean_ctor_set(v___x_5003_, 1, v_version_4983_);
lean_ctor_set(v___x_5003_, 0, v_moduleUri_4982_);
v___x_5021_ = v___x_5003_;
goto v_reusejp_5020_;
}
else
{
lean_object* v_reuseFailAlloc_5029_; 
v_reuseFailAlloc_5029_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5029_, 0, v_moduleUri_4982_);
lean_ctor_set(v_reuseFailAlloc_5029_, 1, v_version_4983_);
lean_ctor_set(v_reuseFailAlloc_5029_, 2, v_a_4989_);
lean_ctor_set(v_reuseFailAlloc_5029_, 3, v___x_4996_);
lean_ctor_set(v_reuseFailAlloc_5029_, 4, v_refs_5000_);
lean_ctor_set(v_reuseFailAlloc_5029_, 5, v_decls_5001_);
v___x_5021_ = v_reuseFailAlloc_5029_;
goto v_reusejp_5020_;
}
v_reusejp_5020_:
{
lean_object* v___x_5022_; lean_object* v___x_5024_; 
v___x_5022_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_4981_, v___x_5021_, v_workers_4994_);
if (v_isShared_5008_ == 0)
{
lean_ctor_set(v___x_5007_, 1, v___x_5022_);
v___x_5024_ = v___x_5007_;
goto v_reusejp_5023_;
}
else
{
lean_object* v_reuseFailAlloc_5028_; 
v_reuseFailAlloc_5028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5028_, 0, v_ileans_4993_);
lean_ctor_set(v_reuseFailAlloc_5028_, 1, v___x_5022_);
v___x_5024_ = v_reuseFailAlloc_5028_;
goto v_reusejp_5023_;
}
v_reusejp_5023_:
{
lean_object* v___x_5026_; 
if (v_isShared_4992_ == 0)
{
lean_ctor_set(v___x_4991_, 0, v___x_5024_);
v___x_5026_ = v___x_4991_;
goto v_reusejp_5025_;
}
else
{
lean_object* v_reuseFailAlloc_5027_; 
v_reuseFailAlloc_5027_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5027_, 0, v___x_5024_);
v___x_5026_ = v_reuseFailAlloc_5027_;
goto v_reusejp_5025_;
}
v_reusejp_5025_:
{
return v___x_5026_;
}
}
}
}
}
}
else
{
lean_object* v___x_5034_; 
lean_del_object(v___x_5003_);
lean_dec(v_decls_5001_);
lean_dec(v_refs_5000_);
lean_dec(v_version_4999_);
lean_dec_ref_known(v___x_4996_, 1);
lean_dec(v_a_4989_);
lean_dec(v_version_4983_);
lean_dec_ref(v_moduleUri_4982_);
lean_dec(v_name_4981_);
if (v_isShared_4992_ == 0)
{
lean_ctor_set(v___x_4991_, 0, v_self_4980_);
v___x_5034_ = v___x_4991_;
goto v_reusejp_5033_;
}
else
{
lean_object* v_reuseFailAlloc_5035_; 
v_reuseFailAlloc_5035_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5035_, 0, v_self_4980_);
v___x_5034_ = v_reuseFailAlloc_5035_;
goto v_reusejp_5033_;
}
v_reusejp_5033_:
{
return v___x_5034_;
}
}
}
}
else
{
lean_object* v___x_5041_; uint8_t v_isShared_5042_; uint8_t v_isSharedCheck_5051_; 
lean_inc(v_workers_4994_);
lean_inc(v_ileans_4993_);
lean_dec(v___x_4997_);
v_isSharedCheck_5051_ = !lean_is_exclusive(v_self_4980_);
if (v_isSharedCheck_5051_ == 0)
{
lean_object* v_unused_5052_; lean_object* v_unused_5053_; 
v_unused_5052_ = lean_ctor_get(v_self_4980_, 1);
lean_dec(v_unused_5052_);
v_unused_5053_ = lean_ctor_get(v_self_4980_, 0);
lean_dec(v_unused_5053_);
v___x_5041_ = v_self_4980_;
v_isShared_5042_ = v_isSharedCheck_5051_;
goto v_resetjp_5040_;
}
else
{
lean_dec(v_self_4980_);
v___x_5041_ = lean_box(0);
v_isShared_5042_ = v_isSharedCheck_5051_;
goto v_resetjp_5040_;
}
v_resetjp_5040_:
{
lean_object* v___x_5043_; lean_object* v___x_5044_; lean_object* v___x_5046_; 
v___x_5043_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5043_, 0, v_moduleUri_4982_);
lean_ctor_set(v___x_5043_, 1, v_version_4983_);
lean_ctor_set(v___x_5043_, 2, v_a_4989_);
lean_ctor_set(v___x_5043_, 3, v___x_4996_);
lean_ctor_set(v___x_5043_, 4, v___x_4987_);
lean_ctor_set(v___x_5043_, 5, v___x_4987_);
v___x_5044_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_4981_, v___x_5043_, v_workers_4994_);
if (v_isShared_5042_ == 0)
{
lean_ctor_set(v___x_5041_, 1, v___x_5044_);
v___x_5046_ = v___x_5041_;
goto v_reusejp_5045_;
}
else
{
lean_object* v_reuseFailAlloc_5050_; 
v_reuseFailAlloc_5050_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5050_, 0, v_ileans_4993_);
lean_ctor_set(v_reuseFailAlloc_5050_, 1, v___x_5044_);
v___x_5046_ = v_reuseFailAlloc_5050_;
goto v_reusejp_5045_;
}
v_reusejp_5045_:
{
lean_object* v___x_5048_; 
if (v_isShared_4992_ == 0)
{
lean_ctor_set(v___x_4991_, 0, v___x_5046_);
v___x_5048_ = v___x_4991_;
goto v_reusejp_5047_;
}
else
{
lean_object* v_reuseFailAlloc_5049_; 
v_reuseFailAlloc_5049_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5049_, 0, v___x_5046_);
v___x_5048_ = v_reuseFailAlloc_5049_;
goto v_reusejp_5047_;
}
v_reusejp_5047_:
{
return v___x_5048_;
}
}
}
}
}
}
else
{
lean_object* v_a_5055_; lean_object* v___x_5057_; uint8_t v_isShared_5058_; uint8_t v_isSharedCheck_5062_; 
lean_dec(v_version_4983_);
lean_dec_ref(v_moduleUri_4982_);
lean_dec(v_name_4981_);
lean_dec_ref(v_self_4980_);
v_a_5055_ = lean_ctor_get(v___x_4988_, 0);
v_isSharedCheck_5062_ = !lean_is_exclusive(v___x_4988_);
if (v_isSharedCheck_5062_ == 0)
{
v___x_5057_ = v___x_4988_;
v_isShared_5058_ = v_isSharedCheck_5062_;
goto v_resetjp_5056_;
}
else
{
lean_inc(v_a_5055_);
lean_dec(v___x_4988_);
v___x_5057_ = lean_box(0);
v_isShared_5058_ = v_isSharedCheck_5062_;
goto v_resetjp_5056_;
}
v_resetjp_5056_:
{
lean_object* v___x_5060_; 
if (v_isShared_5058_ == 0)
{
v___x_5060_ = v___x_5057_;
goto v_reusejp_5059_;
}
else
{
lean_object* v_reuseFailAlloc_5061_; 
v_reuseFailAlloc_5061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5061_, 0, v_a_5055_);
v___x_5060_ = v_reuseFailAlloc_5061_;
goto v_reusejp_5059_;
}
v_reusejp_5059_:
{
return v___x_5060_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerSetupInfo___boxed(lean_object* v_self_5063_, lean_object* v_name_5064_, lean_object* v_moduleUri_5065_, lean_object* v_version_5066_, lean_object* v_directImports_5067_, lean_object* v_isSetupFailure_5068_, lean_object* v_a_5069_){
_start:
{
uint8_t v_isSetupFailure_boxed_5070_; lean_object* v_res_5071_; 
v_isSetupFailure_boxed_5070_ = lean_unbox(v_isSetupFailure_5068_);
v_res_5071_ = l_Lean_Server_References_updateWorkerSetupInfo(v_self_5063_, v_name_5064_, v_moduleUri_5065_, v_version_5066_, v_directImports_5067_, v_isSetupFailure_boxed_5070_);
lean_dec_ref(v_directImports_5067_);
return v_res_5071_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0(lean_object* v_00_u03b4_5072_, lean_object* v_t_5073_, lean_object* v_k_5074_){
_start:
{
lean_object* v___x_5075_; 
v___x_5075_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_t_5073_, v_k_5074_);
return v___x_5075_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___boxed(lean_object* v_00_u03b4_5076_, lean_object* v_t_5077_, lean_object* v_k_5078_){
_start:
{
lean_object* v_res_5079_; 
v_res_5079_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0(v_00_u03b4_5076_, v_t_5077_, v_k_5078_);
lean_dec(v_k_5078_);
lean_dec(v_t_5077_);
return v_res_5079_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs___lam__0(lean_object* v_x_5080_, lean_object* v_____s_5081_){
_start:
{
lean_object* v_fst_5082_; lean_object* v_snd_5083_; lean_object* v_r_5084_; lean_object* v___x_5085_; 
v_fst_5082_ = lean_ctor_get(v_x_5080_, 0);
lean_inc(v_fst_5082_);
v_snd_5083_ = lean_ctor_get(v_x_5080_, 1);
lean_inc(v_snd_5083_);
lean_dec_ref(v_x_5080_);
v_r_5084_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_RefInfo_toLspRefInfo_spec__0___redArg(v_fst_5082_, v_snd_5083_, v_____s_5081_);
v___x_5085_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5085_, 0, v_r_5084_);
return v___x_5085_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(lean_object* v_t_5086_, lean_object* v_k_5087_, lean_object* v_fallback_5088_){
_start:
{
if (lean_obj_tag(v_t_5086_) == 0)
{
lean_object* v_k_5089_; lean_object* v_v_5090_; lean_object* v_l_5091_; lean_object* v_r_5092_; uint8_t v___x_5093_; 
v_k_5089_ = lean_ctor_get(v_t_5086_, 1);
v_v_5090_ = lean_ctor_get(v_t_5086_, 2);
v_l_5091_ = lean_ctor_get(v_t_5086_, 3);
v_r_5092_ = lean_ctor_get(v_t_5086_, 4);
v___x_5093_ = l_Lean_Lsp_instOrdRefIdent_ord(v_k_5087_, v_k_5089_);
switch(v___x_5093_)
{
case 0:
{
v_t_5086_ = v_l_5091_;
goto _start;
}
case 1:
{
lean_inc(v_v_5090_);
return v_v_5090_;
}
default: 
{
v_t_5086_ = v_r_5092_;
goto _start;
}
}
}
else
{
lean_inc(v_fallback_5088_);
return v_fallback_5088_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg___boxed(lean_object* v_t_5096_, lean_object* v_k_5097_, lean_object* v_fallback_5098_){
_start:
{
lean_object* v_res_5099_; 
v_res_5099_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(v_t_5096_, v_k_5097_, v_fallback_5098_);
lean_dec(v_fallback_5098_);
lean_dec_ref(v_k_5097_);
lean_dec(v_t_5096_);
return v_res_5099_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(lean_object* v_init_5100_, lean_object* v_x_5101_){
_start:
{
if (lean_obj_tag(v_x_5101_) == 0)
{
lean_object* v_k_5102_; lean_object* v_v_5103_; lean_object* v_l_5104_; lean_object* v_r_5105_; lean_object* v___x_5106_; lean_object* v___x_5107_; lean_object* v___x_5108_; lean_object* v___x_5109_; lean_object* v___x_5110_; 
v_k_5102_ = lean_ctor_get(v_x_5101_, 1);
lean_inc(v_k_5102_);
v_v_5103_ = lean_ctor_get(v_x_5101_, 2);
lean_inc(v_v_5103_);
v_l_5104_ = lean_ctor_get(v_x_5101_, 3);
lean_inc(v_l_5104_);
v_r_5105_ = lean_ctor_get(v_x_5101_, 4);
lean_inc(v_r_5105_);
lean_dec_ref_known(v_x_5101_, 5);
v___x_5106_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(v_init_5100_, v_l_5104_);
v___x_5107_ = ((lean_object*)(l_Lean_Lsp_RefInfo_empty));
v___x_5108_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(v___x_5106_, v_k_5102_, v___x_5107_);
v___x_5109_ = l_Lean_Lsp_RefInfo_merge(v___x_5108_, v_v_5103_);
v___x_5110_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_ModuleRefs_toLspModuleRefs_spec__0___redArg(v_k_5102_, v___x_5109_, v___x_5106_);
v_init_5100_ = v___x_5110_;
v_x_5101_ = v_r_5105_;
goto _start;
}
else
{
return v_init_5100_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs(lean_object* v_self_5113_, lean_object* v_name_5114_, lean_object* v_moduleUri_5115_, lean_object* v_version_5116_, lean_object* v_refs_5117_, lean_object* v_decls_5118_){
_start:
{
lean_object* v_ileans_5120_; lean_object* v_workers_5121_; lean_object* v___x_5122_; 
v_ileans_5120_ = lean_ctor_get(v_self_5113_, 0);
v_workers_5121_ = lean_ctor_get(v_self_5113_, 1);
v___x_5122_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_5121_, v_name_5114_);
if (lean_obj_tag(v___x_5122_) == 1)
{
lean_object* v_val_5123_; lean_object* v___x_5125_; uint8_t v_isShared_5126_; uint8_t v_isSharedCheck_5171_; 
v_val_5123_ = lean_ctor_get(v___x_5122_, 0);
v_isSharedCheck_5171_ = !lean_is_exclusive(v___x_5122_);
if (v_isSharedCheck_5171_ == 0)
{
v___x_5125_ = v___x_5122_;
v_isShared_5126_ = v_isSharedCheck_5171_;
goto v_resetjp_5124_;
}
else
{
lean_inc(v_val_5123_);
lean_dec(v___x_5122_);
v___x_5125_ = lean_box(0);
v_isShared_5126_ = v_isSharedCheck_5171_;
goto v_resetjp_5124_;
}
v_resetjp_5124_:
{
lean_object* v_version_5127_; lean_object* v_directImports_5128_; lean_object* v_isSetupFailure_x3f_5129_; lean_object* v_refs_5130_; lean_object* v_decls_5131_; lean_object* v___x_5133_; uint8_t v_isShared_5134_; uint8_t v_isSharedCheck_5169_; 
v_version_5127_ = lean_ctor_get(v_val_5123_, 1);
v_directImports_5128_ = lean_ctor_get(v_val_5123_, 2);
v_isSetupFailure_x3f_5129_ = lean_ctor_get(v_val_5123_, 3);
v_refs_5130_ = lean_ctor_get(v_val_5123_, 4);
v_decls_5131_ = lean_ctor_get(v_val_5123_, 5);
v_isSharedCheck_5169_ = !lean_is_exclusive(v_val_5123_);
if (v_isSharedCheck_5169_ == 0)
{
lean_object* v_unused_5170_; 
v_unused_5170_ = lean_ctor_get(v_val_5123_, 0);
lean_dec(v_unused_5170_);
v___x_5133_ = v_val_5123_;
v_isShared_5134_ = v_isSharedCheck_5169_;
goto v_resetjp_5132_;
}
else
{
lean_inc(v_decls_5131_);
lean_inc(v_refs_5130_);
lean_inc(v_isSetupFailure_x3f_5129_);
lean_inc(v_directImports_5128_);
lean_inc(v_version_5127_);
lean_dec(v_val_5123_);
v___x_5133_ = lean_box(0);
v_isShared_5134_ = v_isSharedCheck_5169_;
goto v_resetjp_5132_;
}
v_resetjp_5132_:
{
uint8_t v___x_5135_; 
v___x_5135_ = lean_nat_dec_lt(v_version_5116_, v_version_5127_);
if (v___x_5135_ == 0)
{
lean_object* v___x_5137_; uint8_t v_isShared_5138_; uint8_t v_isSharedCheck_5163_; 
lean_inc(v_workers_5121_);
lean_inc(v_ileans_5120_);
v_isSharedCheck_5163_ = !lean_is_exclusive(v_self_5113_);
if (v_isSharedCheck_5163_ == 0)
{
lean_object* v_unused_5164_; lean_object* v_unused_5165_; 
v_unused_5164_ = lean_ctor_get(v_self_5113_, 1);
lean_dec(v_unused_5164_);
v_unused_5165_ = lean_ctor_get(v_self_5113_, 0);
lean_dec(v_unused_5165_);
v___x_5137_ = v_self_5113_;
v_isShared_5138_ = v_isSharedCheck_5163_;
goto v_resetjp_5136_;
}
else
{
lean_dec(v_self_5113_);
v___x_5137_ = lean_box(0);
v_isShared_5138_ = v_isSharedCheck_5163_;
goto v_resetjp_5136_;
}
v_resetjp_5136_:
{
uint8_t v___x_5139_; 
v___x_5139_ = lean_nat_dec_eq(v_version_5116_, v_version_5127_);
lean_dec(v_version_5127_);
if (v___x_5139_ == 0)
{
lean_object* v___x_5141_; 
lean_dec(v_decls_5131_);
lean_dec(v_refs_5130_);
if (v_isShared_5134_ == 0)
{
lean_ctor_set(v___x_5133_, 5, v_decls_5118_);
lean_ctor_set(v___x_5133_, 4, v_refs_5117_);
lean_ctor_set(v___x_5133_, 1, v_version_5116_);
lean_ctor_set(v___x_5133_, 0, v_moduleUri_5115_);
v___x_5141_ = v___x_5133_;
goto v_reusejp_5140_;
}
else
{
lean_object* v_reuseFailAlloc_5149_; 
v_reuseFailAlloc_5149_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5149_, 0, v_moduleUri_5115_);
lean_ctor_set(v_reuseFailAlloc_5149_, 1, v_version_5116_);
lean_ctor_set(v_reuseFailAlloc_5149_, 2, v_directImports_5128_);
lean_ctor_set(v_reuseFailAlloc_5149_, 3, v_isSetupFailure_x3f_5129_);
lean_ctor_set(v_reuseFailAlloc_5149_, 4, v_refs_5117_);
lean_ctor_set(v_reuseFailAlloc_5149_, 5, v_decls_5118_);
v___x_5141_ = v_reuseFailAlloc_5149_;
goto v_reusejp_5140_;
}
v_reusejp_5140_:
{
lean_object* v___x_5142_; lean_object* v___x_5144_; 
v___x_5142_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_5114_, v___x_5141_, v_workers_5121_);
if (v_isShared_5138_ == 0)
{
lean_ctor_set(v___x_5137_, 1, v___x_5142_);
v___x_5144_ = v___x_5137_;
goto v_reusejp_5143_;
}
else
{
lean_object* v_reuseFailAlloc_5148_; 
v_reuseFailAlloc_5148_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5148_, 0, v_ileans_5120_);
lean_ctor_set(v_reuseFailAlloc_5148_, 1, v___x_5142_);
v___x_5144_ = v_reuseFailAlloc_5148_;
goto v_reusejp_5143_;
}
v_reusejp_5143_:
{
lean_object* v___x_5146_; 
if (v_isShared_5126_ == 0)
{
lean_ctor_set_tag(v___x_5125_, 0);
lean_ctor_set(v___x_5125_, 0, v___x_5144_);
v___x_5146_ = v___x_5125_;
goto v_reusejp_5145_;
}
else
{
lean_object* v_reuseFailAlloc_5147_; 
v_reuseFailAlloc_5147_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5147_, 0, v___x_5144_);
v___x_5146_ = v_reuseFailAlloc_5147_;
goto v_reusejp_5145_;
}
v_reusejp_5145_:
{
return v___x_5146_;
}
}
}
}
else
{
lean_object* v___f_5150_; lean_object* v_mergedRefs_5151_; lean_object* v_mergedDecls_5152_; lean_object* v___x_5154_; 
v___f_5150_ = ((lean_object*)(l_Lean_Server_References_updateWorkerRefs___closed__0));
v_mergedRefs_5151_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(v_refs_5130_, v_refs_5117_);
v_mergedDecls_5152_ = l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___lam__0(lean_box(0), v_decls_5118_, v_decls_5131_, v___f_5150_);
lean_dec(v_decls_5118_);
if (v_isShared_5134_ == 0)
{
lean_ctor_set(v___x_5133_, 5, v_mergedDecls_5152_);
lean_ctor_set(v___x_5133_, 4, v_mergedRefs_5151_);
lean_ctor_set(v___x_5133_, 1, v_version_5116_);
lean_ctor_set(v___x_5133_, 0, v_moduleUri_5115_);
v___x_5154_ = v___x_5133_;
goto v_reusejp_5153_;
}
else
{
lean_object* v_reuseFailAlloc_5162_; 
v_reuseFailAlloc_5162_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5162_, 0, v_moduleUri_5115_);
lean_ctor_set(v_reuseFailAlloc_5162_, 1, v_version_5116_);
lean_ctor_set(v_reuseFailAlloc_5162_, 2, v_directImports_5128_);
lean_ctor_set(v_reuseFailAlloc_5162_, 3, v_isSetupFailure_x3f_5129_);
lean_ctor_set(v_reuseFailAlloc_5162_, 4, v_mergedRefs_5151_);
lean_ctor_set(v_reuseFailAlloc_5162_, 5, v_mergedDecls_5152_);
v___x_5154_ = v_reuseFailAlloc_5162_;
goto v_reusejp_5153_;
}
v_reusejp_5153_:
{
lean_object* v___x_5155_; lean_object* v___x_5157_; 
v___x_5155_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_5114_, v___x_5154_, v_workers_5121_);
if (v_isShared_5138_ == 0)
{
lean_ctor_set(v___x_5137_, 1, v___x_5155_);
v___x_5157_ = v___x_5137_;
goto v_reusejp_5156_;
}
else
{
lean_object* v_reuseFailAlloc_5161_; 
v_reuseFailAlloc_5161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5161_, 0, v_ileans_5120_);
lean_ctor_set(v_reuseFailAlloc_5161_, 1, v___x_5155_);
v___x_5157_ = v_reuseFailAlloc_5161_;
goto v_reusejp_5156_;
}
v_reusejp_5156_:
{
lean_object* v___x_5159_; 
if (v_isShared_5126_ == 0)
{
lean_ctor_set_tag(v___x_5125_, 0);
lean_ctor_set(v___x_5125_, 0, v___x_5157_);
v___x_5159_ = v___x_5125_;
goto v_reusejp_5158_;
}
else
{
lean_object* v_reuseFailAlloc_5160_; 
v_reuseFailAlloc_5160_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5160_, 0, v___x_5157_);
v___x_5159_ = v_reuseFailAlloc_5160_;
goto v_reusejp_5158_;
}
v_reusejp_5158_:
{
return v___x_5159_;
}
}
}
}
}
}
else
{
lean_object* v___x_5167_; 
lean_del_object(v___x_5133_);
lean_dec(v_decls_5131_);
lean_dec(v_refs_5130_);
lean_dec(v_isSetupFailure_x3f_5129_);
lean_dec_ref(v_directImports_5128_);
lean_dec(v_version_5127_);
lean_dec(v_decls_5118_);
lean_dec(v_refs_5117_);
lean_dec(v_version_5116_);
lean_dec_ref(v_moduleUri_5115_);
lean_dec(v_name_5114_);
if (v_isShared_5126_ == 0)
{
lean_ctor_set_tag(v___x_5125_, 0);
lean_ctor_set(v___x_5125_, 0, v_self_5113_);
v___x_5167_ = v___x_5125_;
goto v_reusejp_5166_;
}
else
{
lean_object* v_reuseFailAlloc_5168_; 
v_reuseFailAlloc_5168_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5168_, 0, v_self_5113_);
v___x_5167_ = v_reuseFailAlloc_5168_;
goto v_reusejp_5166_;
}
v_reusejp_5166_:
{
return v___x_5167_;
}
}
}
}
}
else
{
lean_object* v___x_5173_; uint8_t v_isShared_5174_; uint8_t v_isSharedCheck_5183_; 
lean_inc(v_workers_5121_);
lean_inc(v_ileans_5120_);
lean_dec(v___x_5122_);
v_isSharedCheck_5183_ = !lean_is_exclusive(v_self_5113_);
if (v_isSharedCheck_5183_ == 0)
{
lean_object* v_unused_5184_; lean_object* v_unused_5185_; 
v_unused_5184_ = lean_ctor_get(v_self_5113_, 1);
lean_dec(v_unused_5184_);
v_unused_5185_ = lean_ctor_get(v_self_5113_, 0);
lean_dec(v_unused_5185_);
v___x_5173_ = v_self_5113_;
v_isShared_5174_ = v_isSharedCheck_5183_;
goto v_resetjp_5172_;
}
else
{
lean_dec(v_self_5113_);
v___x_5173_ = lean_box(0);
v_isShared_5174_ = v_isSharedCheck_5183_;
goto v_resetjp_5172_;
}
v_resetjp_5172_:
{
lean_object* v___x_5175_; lean_object* v___x_5176_; lean_object* v___x_5177_; lean_object* v___x_5178_; lean_object* v___x_5180_; 
v___x_5175_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__1));
v___x_5176_ = lean_box(0);
v___x_5177_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5177_, 0, v_moduleUri_5115_);
lean_ctor_set(v___x_5177_, 1, v_version_5116_);
lean_ctor_set(v___x_5177_, 2, v___x_5175_);
lean_ctor_set(v___x_5177_, 3, v___x_5176_);
lean_ctor_set(v___x_5177_, 4, v_refs_5117_);
lean_ctor_set(v___x_5177_, 5, v_decls_5118_);
v___x_5178_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_5114_, v___x_5177_, v_workers_5121_);
if (v_isShared_5174_ == 0)
{
lean_ctor_set(v___x_5173_, 1, v___x_5178_);
v___x_5180_ = v___x_5173_;
goto v_reusejp_5179_;
}
else
{
lean_object* v_reuseFailAlloc_5182_; 
v_reuseFailAlloc_5182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5182_, 0, v_ileans_5120_);
lean_ctor_set(v_reuseFailAlloc_5182_, 1, v___x_5178_);
v___x_5180_ = v_reuseFailAlloc_5182_;
goto v_reusejp_5179_;
}
v_reusejp_5179_:
{
lean_object* v___x_5181_; 
v___x_5181_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5181_, 0, v___x_5180_);
return v___x_5181_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_updateWorkerRefs___boxed(lean_object* v_self_5186_, lean_object* v_name_5187_, lean_object* v_moduleUri_5188_, lean_object* v_version_5189_, lean_object* v_refs_5190_, lean_object* v_decls_5191_, lean_object* v_a_5192_){
_start:
{
lean_object* v_res_5193_; 
v_res_5193_ = l_Lean_Server_References_updateWorkerRefs(v_self_5186_, v_name_5187_, v_moduleUri_5188_, v_version_5189_, v_refs_5190_, v_decls_5191_);
return v_res_5193_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0(lean_object* v_00_u03b4_5194_, lean_object* v_t_5195_, lean_object* v_k_5196_, lean_object* v_fallback_5197_){
_start:
{
lean_object* v___x_5198_; 
v___x_5198_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___redArg(v_t_5195_, v_k_5196_, v_fallback_5197_);
return v___x_5198_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0___boxed(lean_object* v_00_u03b4_5199_, lean_object* v_t_5200_, lean_object* v_k_5201_, lean_object* v_fallback_5202_){
_start:
{
lean_object* v_res_5203_; 
v_res_5203_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lean_Server_References_updateWorkerRefs_spec__0(v_00_u03b4_5199_, v_t_5200_, v_k_5201_, v_fallback_5202_);
lean_dec(v_fallback_5202_);
lean_dec_ref(v_k_5201_);
lean_dec(v_t_5200_);
return v_res_5203_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1(lean_object* v_init_5204_, lean_object* v_t_5205_){
_start:
{
lean_object* v___x_5206_; 
v___x_5206_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_updateWorkerRefs_spec__1_spec__1(v_init_5204_, v_t_5205_);
return v___x_5206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_finalizeWorkerRefs(lean_object* v_self_5207_, lean_object* v_name_5208_, lean_object* v_moduleUri_5209_, lean_object* v_version_5210_, lean_object* v_refs_5211_, lean_object* v_decls_5212_){
_start:
{
lean_object* v_ileans_5214_; lean_object* v_workers_5215_; lean_object* v___x_5216_; 
v_ileans_5214_ = lean_ctor_get(v_self_5207_, 0);
v_workers_5215_ = lean_ctor_get(v_self_5207_, 1);
v___x_5216_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_5215_, v_name_5208_);
if (lean_obj_tag(v___x_5216_) == 1)
{
lean_object* v_val_5217_; lean_object* v___x_5219_; uint8_t v_isShared_5220_; uint8_t v_isSharedCheck_5251_; 
v_val_5217_ = lean_ctor_get(v___x_5216_, 0);
v_isSharedCheck_5251_ = !lean_is_exclusive(v___x_5216_);
if (v_isSharedCheck_5251_ == 0)
{
v___x_5219_ = v___x_5216_;
v_isShared_5220_ = v_isSharedCheck_5251_;
goto v_resetjp_5218_;
}
else
{
lean_inc(v_val_5217_);
lean_dec(v___x_5216_);
v___x_5219_ = lean_box(0);
v_isShared_5220_ = v_isSharedCheck_5251_;
goto v_resetjp_5218_;
}
v_resetjp_5218_:
{
lean_object* v_version_5221_; lean_object* v_directImports_5222_; lean_object* v_isSetupFailure_x3f_5223_; lean_object* v___x_5225_; uint8_t v_isShared_5226_; uint8_t v_isSharedCheck_5247_; 
v_version_5221_ = lean_ctor_get(v_val_5217_, 1);
v_directImports_5222_ = lean_ctor_get(v_val_5217_, 2);
v_isSetupFailure_x3f_5223_ = lean_ctor_get(v_val_5217_, 3);
v_isSharedCheck_5247_ = !lean_is_exclusive(v_val_5217_);
if (v_isSharedCheck_5247_ == 0)
{
lean_object* v_unused_5248_; lean_object* v_unused_5249_; lean_object* v_unused_5250_; 
v_unused_5248_ = lean_ctor_get(v_val_5217_, 5);
lean_dec(v_unused_5248_);
v_unused_5249_ = lean_ctor_get(v_val_5217_, 4);
lean_dec(v_unused_5249_);
v_unused_5250_ = lean_ctor_get(v_val_5217_, 0);
lean_dec(v_unused_5250_);
v___x_5225_ = v_val_5217_;
v_isShared_5226_ = v_isSharedCheck_5247_;
goto v_resetjp_5224_;
}
else
{
lean_inc(v_isSetupFailure_x3f_5223_);
lean_inc(v_directImports_5222_);
lean_inc(v_version_5221_);
lean_dec(v_val_5217_);
v___x_5225_ = lean_box(0);
v_isShared_5226_ = v_isSharedCheck_5247_;
goto v_resetjp_5224_;
}
v_resetjp_5224_:
{
uint8_t v___x_5227_; 
v___x_5227_ = lean_nat_dec_lt(v_version_5210_, v_version_5221_);
lean_dec(v_version_5221_);
if (v___x_5227_ == 0)
{
lean_object* v___x_5229_; uint8_t v_isShared_5230_; uint8_t v_isSharedCheck_5241_; 
lean_inc(v_workers_5215_);
lean_inc(v_ileans_5214_);
v_isSharedCheck_5241_ = !lean_is_exclusive(v_self_5207_);
if (v_isSharedCheck_5241_ == 0)
{
lean_object* v_unused_5242_; lean_object* v_unused_5243_; 
v_unused_5242_ = lean_ctor_get(v_self_5207_, 1);
lean_dec(v_unused_5242_);
v_unused_5243_ = lean_ctor_get(v_self_5207_, 0);
lean_dec(v_unused_5243_);
v___x_5229_ = v_self_5207_;
v_isShared_5230_ = v_isSharedCheck_5241_;
goto v_resetjp_5228_;
}
else
{
lean_dec(v_self_5207_);
v___x_5229_ = lean_box(0);
v_isShared_5230_ = v_isSharedCheck_5241_;
goto v_resetjp_5228_;
}
v_resetjp_5228_:
{
lean_object* v___x_5232_; 
if (v_isShared_5226_ == 0)
{
lean_ctor_set(v___x_5225_, 5, v_decls_5212_);
lean_ctor_set(v___x_5225_, 4, v_refs_5211_);
lean_ctor_set(v___x_5225_, 1, v_version_5210_);
lean_ctor_set(v___x_5225_, 0, v_moduleUri_5209_);
v___x_5232_ = v___x_5225_;
goto v_reusejp_5231_;
}
else
{
lean_object* v_reuseFailAlloc_5240_; 
v_reuseFailAlloc_5240_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5240_, 0, v_moduleUri_5209_);
lean_ctor_set(v_reuseFailAlloc_5240_, 1, v_version_5210_);
lean_ctor_set(v_reuseFailAlloc_5240_, 2, v_directImports_5222_);
lean_ctor_set(v_reuseFailAlloc_5240_, 3, v_isSetupFailure_x3f_5223_);
lean_ctor_set(v_reuseFailAlloc_5240_, 4, v_refs_5211_);
lean_ctor_set(v_reuseFailAlloc_5240_, 5, v_decls_5212_);
v___x_5232_ = v_reuseFailAlloc_5240_;
goto v_reusejp_5231_;
}
v_reusejp_5231_:
{
lean_object* v___x_5233_; lean_object* v___x_5235_; 
v___x_5233_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_5208_, v___x_5232_, v_workers_5215_);
if (v_isShared_5230_ == 0)
{
lean_ctor_set(v___x_5229_, 1, v___x_5233_);
v___x_5235_ = v___x_5229_;
goto v_reusejp_5234_;
}
else
{
lean_object* v_reuseFailAlloc_5239_; 
v_reuseFailAlloc_5239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5239_, 0, v_ileans_5214_);
lean_ctor_set(v_reuseFailAlloc_5239_, 1, v___x_5233_);
v___x_5235_ = v_reuseFailAlloc_5239_;
goto v_reusejp_5234_;
}
v_reusejp_5234_:
{
lean_object* v___x_5237_; 
if (v_isShared_5220_ == 0)
{
lean_ctor_set_tag(v___x_5219_, 0);
lean_ctor_set(v___x_5219_, 0, v___x_5235_);
v___x_5237_ = v___x_5219_;
goto v_reusejp_5236_;
}
else
{
lean_object* v_reuseFailAlloc_5238_; 
v_reuseFailAlloc_5238_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5238_, 0, v___x_5235_);
v___x_5237_ = v_reuseFailAlloc_5238_;
goto v_reusejp_5236_;
}
v_reusejp_5236_:
{
return v___x_5237_;
}
}
}
}
}
else
{
lean_object* v___x_5245_; 
lean_del_object(v___x_5225_);
lean_dec(v_isSetupFailure_x3f_5223_);
lean_dec_ref(v_directImports_5222_);
lean_dec(v_decls_5212_);
lean_dec(v_refs_5211_);
lean_dec(v_version_5210_);
lean_dec_ref(v_moduleUri_5209_);
lean_dec(v_name_5208_);
if (v_isShared_5220_ == 0)
{
lean_ctor_set_tag(v___x_5219_, 0);
lean_ctor_set(v___x_5219_, 0, v_self_5207_);
v___x_5245_ = v___x_5219_;
goto v_reusejp_5244_;
}
else
{
lean_object* v_reuseFailAlloc_5246_; 
v_reuseFailAlloc_5246_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5246_, 0, v_self_5207_);
v___x_5245_ = v_reuseFailAlloc_5246_;
goto v_reusejp_5244_;
}
v_reusejp_5244_:
{
return v___x_5245_;
}
}
}
}
}
else
{
lean_object* v___x_5253_; uint8_t v_isShared_5254_; uint8_t v_isSharedCheck_5263_; 
lean_inc(v_workers_5215_);
lean_inc(v_ileans_5214_);
lean_dec(v___x_5216_);
v_isSharedCheck_5263_ = !lean_is_exclusive(v_self_5207_);
if (v_isSharedCheck_5263_ == 0)
{
lean_object* v_unused_5264_; lean_object* v_unused_5265_; 
v_unused_5264_ = lean_ctor_get(v_self_5207_, 1);
lean_dec(v_unused_5264_);
v_unused_5265_ = lean_ctor_get(v_self_5207_, 0);
lean_dec(v_unused_5265_);
v___x_5253_ = v_self_5207_;
v_isShared_5254_ = v_isSharedCheck_5263_;
goto v_resetjp_5252_;
}
else
{
lean_dec(v_self_5207_);
v___x_5253_ = lean_box(0);
v_isShared_5254_ = v_isSharedCheck_5263_;
goto v_resetjp_5252_;
}
v_resetjp_5252_:
{
lean_object* v___x_5255_; lean_object* v___x_5256_; lean_object* v___x_5257_; lean_object* v___x_5258_; lean_object* v___x_5260_; 
v___x_5255_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__1));
v___x_5256_ = lean_box(0);
v___x_5257_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5257_, 0, v_moduleUri_5209_);
lean_ctor_set(v___x_5257_, 1, v_version_5210_);
lean_ctor_set(v___x_5257_, 2, v___x_5255_);
lean_ctor_set(v___x_5257_, 3, v___x_5256_);
lean_ctor_set(v___x_5257_, 4, v_refs_5211_);
lean_ctor_set(v___x_5257_, 5, v_decls_5212_);
v___x_5258_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_name_5208_, v___x_5257_, v_workers_5215_);
if (v_isShared_5254_ == 0)
{
lean_ctor_set(v___x_5253_, 1, v___x_5258_);
v___x_5260_ = v___x_5253_;
goto v_reusejp_5259_;
}
else
{
lean_object* v_reuseFailAlloc_5262_; 
v_reuseFailAlloc_5262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5262_, 0, v_ileans_5214_);
lean_ctor_set(v_reuseFailAlloc_5262_, 1, v___x_5258_);
v___x_5260_ = v_reuseFailAlloc_5262_;
goto v_reusejp_5259_;
}
v_reusejp_5259_:
{
lean_object* v___x_5261_; 
v___x_5261_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5261_, 0, v___x_5260_);
return v___x_5261_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_finalizeWorkerRefs___boxed(lean_object* v_self_5266_, lean_object* v_name_5267_, lean_object* v_moduleUri_5268_, lean_object* v_version_5269_, lean_object* v_refs_5270_, lean_object* v_decls_5271_, lean_object* v_a_5272_){
_start:
{
lean_object* v_res_5273_; 
v_res_5273_ = l_Lean_Server_References_finalizeWorkerRefs(v_self_5266_, v_name_5267_, v_moduleUri_5268_, v_version_5269_, v_refs_5270_, v_decls_5271_);
return v_res_5273_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeWorkerRefs(lean_object* v_self_5274_, lean_object* v_name_5275_){
_start:
{
lean_object* v_ileans_5276_; lean_object* v_workers_5277_; lean_object* v___x_5279_; uint8_t v_isShared_5280_; uint8_t v_isSharedCheck_5285_; 
v_ileans_5276_ = lean_ctor_get(v_self_5274_, 0);
v_workers_5277_ = lean_ctor_get(v_self_5274_, 1);
v_isSharedCheck_5285_ = !lean_is_exclusive(v_self_5274_);
if (v_isSharedCheck_5285_ == 0)
{
v___x_5279_ = v_self_5274_;
v_isShared_5280_ = v_isSharedCheck_5285_;
goto v_resetjp_5278_;
}
else
{
lean_inc(v_workers_5277_);
lean_inc(v_ileans_5276_);
lean_dec(v_self_5274_);
v___x_5279_ = lean_box(0);
v_isShared_5280_ = v_isSharedCheck_5285_;
goto v_resetjp_5278_;
}
v_resetjp_5278_:
{
lean_object* v___x_5281_; lean_object* v___x_5283_; 
v___x_5281_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Server_References_removeIlean_spec__0___redArg(v_name_5275_, v_workers_5277_);
if (v_isShared_5280_ == 0)
{
lean_ctor_set(v___x_5279_, 1, v___x_5281_);
v___x_5283_ = v___x_5279_;
goto v_reusejp_5282_;
}
else
{
lean_object* v_reuseFailAlloc_5284_; 
v_reuseFailAlloc_5284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5284_, 0, v_ileans_5276_);
lean_ctor_set(v_reuseFailAlloc_5284_, 1, v___x_5281_);
v___x_5283_ = v_reuseFailAlloc_5284_;
goto v_reusejp_5282_;
}
v_reusejp_5282_:
{
return v___x_5283_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_removeWorkerRefs___boxed(lean_object* v_self_5286_, lean_object* v_name_5287_){
_start:
{
lean_object* v_res_5288_; 
v_res_5288_ = l_Lean_Server_References_removeWorkerRefs(v_self_5286_, v_name_5287_);
lean_dec(v_name_5287_);
return v_res_5288_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(lean_object* v_init_5289_, lean_object* v_x_5290_){
_start:
{
if (lean_obj_tag(v_x_5290_) == 0)
{
lean_object* v_v_5291_; lean_object* v_k_5292_; lean_object* v_l_5293_; lean_object* v_r_5294_; lean_object* v_moduleUri_5295_; lean_object* v_refs_5296_; lean_object* v_decls_5297_; lean_object* v___x_5298_; lean_object* v___x_5299_; lean_object* v___x_5300_; lean_object* v___x_5301_; 
v_v_5291_ = lean_ctor_get(v_x_5290_, 2);
lean_inc(v_v_5291_);
v_k_5292_ = lean_ctor_get(v_x_5290_, 1);
lean_inc(v_k_5292_);
v_l_5293_ = lean_ctor_get(v_x_5290_, 3);
lean_inc(v_l_5293_);
v_r_5294_ = lean_ctor_get(v_x_5290_, 4);
lean_inc(v_r_5294_);
lean_dec_ref_known(v_x_5290_, 5);
v_moduleUri_5295_ = lean_ctor_get(v_v_5291_, 0);
lean_inc_ref(v_moduleUri_5295_);
v_refs_5296_ = lean_ctor_get(v_v_5291_, 3);
lean_inc(v_refs_5296_);
v_decls_5297_ = lean_ctor_get(v_v_5291_, 4);
lean_inc(v_decls_5297_);
lean_dec(v_v_5291_);
v___x_5298_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(v_init_5289_, v_l_5293_);
v___x_5299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5299_, 0, v_refs_5296_);
lean_ctor_set(v___x_5299_, 1, v_decls_5297_);
v___x_5300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5300_, 0, v_moduleUri_5295_);
lean_ctor_set(v___x_5300_, 1, v___x_5299_);
v___x_5301_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_5292_, v___x_5300_, v___x_5298_);
v_init_5289_ = v___x_5301_;
v_x_5290_ = v_r_5294_;
goto _start;
}
else
{
return v_init_5289_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(lean_object* v_init_5303_, lean_object* v_x_5304_){
_start:
{
if (lean_obj_tag(v_x_5304_) == 0)
{
lean_object* v_v_5305_; lean_object* v_k_5306_; lean_object* v_l_5307_; lean_object* v_r_5308_; lean_object* v_moduleUri_5309_; lean_object* v_refs_5310_; lean_object* v_decls_5311_; lean_object* v___x_5312_; uint8_t v___x_5313_; 
v_v_5305_ = lean_ctor_get(v_x_5304_, 2);
lean_inc(v_v_5305_);
v_k_5306_ = lean_ctor_get(v_x_5304_, 1);
lean_inc(v_k_5306_);
v_l_5307_ = lean_ctor_get(v_x_5304_, 3);
lean_inc(v_l_5307_);
v_r_5308_ = lean_ctor_get(v_x_5304_, 4);
lean_inc(v_r_5308_);
lean_dec_ref_known(v_x_5304_, 5);
v_moduleUri_5309_ = lean_ctor_get(v_v_5305_, 0);
lean_inc_ref(v_moduleUri_5309_);
v_refs_5310_ = lean_ctor_get(v_v_5305_, 4);
lean_inc(v_refs_5310_);
v_decls_5311_ = lean_ctor_get(v_v_5305_, 5);
lean_inc(v_decls_5311_);
v___x_5312_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(v_init_5303_, v_l_5307_);
v___x_5313_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_v_5305_);
lean_dec(v_v_5305_);
if (v___x_5313_ == 0)
{
lean_dec(v_decls_5311_);
lean_dec(v_refs_5310_);
lean_dec_ref(v_moduleUri_5309_);
lean_dec(v_k_5306_);
v_init_5303_ = v___x_5312_;
v_x_5304_ = v_r_5308_;
goto _start;
}
else
{
lean_object* v___x_5315_; lean_object* v___x_5316_; lean_object* v___x_5317_; 
v___x_5315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5315_, 0, v_refs_5310_);
lean_ctor_set(v___x_5315_, 1, v_decls_5311_);
v___x_5316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5316_, 0, v_moduleUri_5309_);
lean_ctor_set(v___x_5316_, 1, v___x_5315_);
v___x_5317_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_5306_, v___x_5316_, v___x_5312_);
v_init_5303_ = v___x_5317_;
v_x_5304_ = v_r_5308_;
goto _start;
}
}
else
{
return v_init_5303_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_allRefs(lean_object* v_self_5319_){
_start:
{
lean_object* v_ileans_5320_; lean_object* v_workers_5321_; lean_object* v___x_5322_; lean_object* v_ileanRefs_5323_; lean_object* v___x_5324_; 
v_ileans_5320_ = lean_ctor_get(v_self_5319_, 0);
lean_inc(v_ileans_5320_);
v_workers_5321_ = lean_ctor_get(v_self_5319_, 1);
lean_inc(v_workers_5321_);
lean_dec_ref(v_self_5319_);
v___x_5322_ = lean_box(1);
v_ileanRefs_5323_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(v___x_5322_, v_ileans_5320_);
v___x_5324_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(v_ileanRefs_5323_, v_workers_5321_);
return v___x_5324_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0(lean_object* v_init_5325_, lean_object* v_t_5326_){
_start:
{
lean_object* v___x_5327_; 
v___x_5327_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__0_spec__0(v_init_5325_, v_t_5326_);
return v___x_5327_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1(lean_object* v_init_5328_, lean_object* v_t_5329_){
_start:
{
lean_object* v___x_5330_; 
v___x_5330_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefs_spec__1_spec__2(v_init_5328_, v_t_5329_);
return v___x_5330_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__0(lean_object* v_init_5331_, lean_object* v_x_5332_){
_start:
{
if (lean_obj_tag(v_x_5332_) == 0)
{
lean_object* v_k_5333_; lean_object* v_v_5334_; lean_object* v_l_5335_; lean_object* v_r_5336_; lean_object* v___x_5337_; lean_object* v_a_5338_; uint8_t v___x_5339_; 
v_k_5333_ = lean_ctor_get(v_x_5332_, 1);
lean_inc(v_k_5333_);
v_v_5334_ = lean_ctor_get(v_x_5332_, 2);
lean_inc(v_v_5334_);
v_l_5335_ = lean_ctor_get(v_x_5332_, 3);
lean_inc(v_l_5335_);
v_r_5336_ = lean_ctor_get(v_x_5332_, 4);
lean_inc(v_r_5336_);
lean_dec_ref_known(v_x_5332_, 5);
v___x_5337_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__0(v_init_5331_, v_l_5335_);
v_a_5338_ = lean_ctor_get(v___x_5337_, 0);
lean_inc(v_a_5338_);
lean_dec_ref(v___x_5337_);
v___x_5339_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_v_5334_);
if (v___x_5339_ == 0)
{
lean_dec(v_v_5334_);
lean_dec(v_k_5333_);
v_init_5331_ = v_a_5338_;
v_x_5332_ = v_r_5336_;
goto _start;
}
else
{
lean_object* v_moduleUri_5341_; lean_object* v_directImports_5342_; lean_object* v___x_5343_; lean_object* v___x_5344_; 
v_moduleUri_5341_ = lean_ctor_get(v_v_5334_, 0);
lean_inc_ref(v_moduleUri_5341_);
v_directImports_5342_ = lean_ctor_get(v_v_5334_, 2);
lean_inc_ref(v_directImports_5342_);
lean_dec(v_v_5334_);
v___x_5343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5343_, 0, v_moduleUri_5341_);
lean_ctor_set(v___x_5343_, 1, v_directImports_5342_);
v___x_5344_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_5333_, v___x_5343_, v_a_5338_);
v_init_5331_ = v___x_5344_;
v_x_5332_ = v_r_5336_;
goto _start;
}
}
else
{
lean_object* v___x_5346_; 
v___x_5346_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5346_, 0, v_init_5331_);
return v___x_5346_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__1(lean_object* v_init_5347_, lean_object* v_x_5348_){
_start:
{
if (lean_obj_tag(v_x_5348_) == 0)
{
lean_object* v_k_5349_; lean_object* v_v_5350_; lean_object* v_l_5351_; lean_object* v_r_5352_; lean_object* v___x_5353_; lean_object* v_a_5354_; lean_object* v_moduleUri_5355_; lean_object* v_directImports_5356_; lean_object* v___x_5357_; lean_object* v___x_5358_; 
v_k_5349_ = lean_ctor_get(v_x_5348_, 1);
lean_inc(v_k_5349_);
v_v_5350_ = lean_ctor_get(v_x_5348_, 2);
lean_inc(v_v_5350_);
v_l_5351_ = lean_ctor_get(v_x_5348_, 3);
lean_inc(v_l_5351_);
v_r_5352_ = lean_ctor_get(v_x_5348_, 4);
lean_inc(v_r_5352_);
lean_dec_ref_known(v_x_5348_, 5);
v___x_5353_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__1(v_init_5347_, v_l_5351_);
v_a_5354_ = lean_ctor_get(v___x_5353_, 0);
lean_inc(v_a_5354_);
lean_dec_ref(v___x_5353_);
v_moduleUri_5355_ = lean_ctor_get(v_v_5350_, 0);
lean_inc_ref(v_moduleUri_5355_);
v_directImports_5356_ = lean_ctor_get(v_v_5350_, 2);
lean_inc_ref(v_directImports_5356_);
lean_dec(v_v_5350_);
v___x_5357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5357_, 0, v_moduleUri_5355_);
lean_ctor_set(v___x_5357_, 1, v_directImports_5356_);
v___x_5358_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Server_DirectImports_convertImportInfos_spec__1___redArg(v_k_5349_, v___x_5357_, v_a_5354_);
v_init_5347_ = v___x_5358_;
v_x_5348_ = v_r_5352_;
goto _start;
}
else
{
lean_object* v___x_5360_; 
v___x_5360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5360_, 0, v_init_5347_);
return v___x_5360_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_allDirectImports(lean_object* v_self_5361_){
_start:
{
lean_object* v_ileans_5362_; lean_object* v_workers_5363_; lean_object* v___y_5365_; lean_object* v_allDirectImports_5368_; lean_object* v___x_5369_; lean_object* v_a_5370_; 
v_ileans_5362_ = lean_ctor_get(v_self_5361_, 0);
lean_inc(v_ileans_5362_);
v_workers_5363_ = lean_ctor_get(v_self_5361_, 1);
lean_inc(v_workers_5363_);
lean_dec_ref(v_self_5361_);
v_allDirectImports_5368_ = lean_box(1);
v___x_5369_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__1(v_allDirectImports_5368_, v_ileans_5362_);
v_a_5370_ = lean_ctor_get(v___x_5369_, 0);
lean_inc(v_a_5370_);
lean_dec_ref(v___x_5369_);
v___y_5365_ = v_a_5370_;
goto v___jp_5364_;
v___jp_5364_:
{
lean_object* v___x_5366_; lean_object* v_a_5367_; 
v___x_5366_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_allDirectImports_spec__0(v___y_5365_, v_workers_5363_);
v_a_5367_ = lean_ctor_get(v___x_5366_, 0);
lean_inc(v_a_5367_);
lean_dec_ref(v___x_5366_);
return v_a_5367_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getModuleRefs_x3f(lean_object* v_self_5371_, lean_object* v_mod_5372_){
_start:
{
lean_object* v_ileans_5373_; lean_object* v_workers_5374_; lean_object* v___x_5376_; uint8_t v_isShared_5377_; uint8_t v_isSharedCheck_5411_; 
v_ileans_5373_ = lean_ctor_get(v_self_5371_, 0);
v_workers_5374_ = lean_ctor_get(v_self_5371_, 1);
v_isSharedCheck_5411_ = !lean_is_exclusive(v_self_5371_);
if (v_isSharedCheck_5411_ == 0)
{
v___x_5376_ = v_self_5371_;
v_isShared_5377_ = v_isSharedCheck_5411_;
goto v_resetjp_5375_;
}
else
{
lean_inc(v_workers_5374_);
lean_inc(v_ileans_5373_);
lean_dec(v_self_5371_);
v___x_5376_ = lean_box(0);
v_isShared_5377_ = v_isSharedCheck_5411_;
goto v_resetjp_5375_;
}
v_resetjp_5375_:
{
lean_object* v___x_5396_; 
v___x_5396_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_5374_, v_mod_5372_);
lean_dec(v_workers_5374_);
if (lean_obj_tag(v___x_5396_) == 1)
{
lean_object* v_val_5397_; lean_object* v___x_5399_; uint8_t v_isShared_5400_; uint8_t v_isSharedCheck_5410_; 
v_val_5397_ = lean_ctor_get(v___x_5396_, 0);
v_isSharedCheck_5410_ = !lean_is_exclusive(v___x_5396_);
if (v_isSharedCheck_5410_ == 0)
{
v___x_5399_ = v___x_5396_;
v_isShared_5400_ = v_isSharedCheck_5410_;
goto v_resetjp_5398_;
}
else
{
lean_inc(v_val_5397_);
lean_dec(v___x_5396_);
v___x_5399_ = lean_box(0);
v_isShared_5400_ = v_isSharedCheck_5410_;
goto v_resetjp_5398_;
}
v_resetjp_5398_:
{
uint8_t v___x_5401_; 
v___x_5401_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_val_5397_);
if (v___x_5401_ == 0)
{
lean_del_object(v___x_5399_);
lean_dec(v_val_5397_);
goto v___jp_5378_;
}
else
{
lean_object* v_moduleUri_5402_; lean_object* v_refs_5403_; lean_object* v_decls_5404_; lean_object* v___x_5405_; lean_object* v___x_5406_; lean_object* v___x_5408_; 
lean_del_object(v___x_5376_);
lean_dec(v_ileans_5373_);
v_moduleUri_5402_ = lean_ctor_get(v_val_5397_, 0);
lean_inc_ref(v_moduleUri_5402_);
v_refs_5403_ = lean_ctor_get(v_val_5397_, 4);
lean_inc(v_refs_5403_);
v_decls_5404_ = lean_ctor_get(v_val_5397_, 5);
lean_inc(v_decls_5404_);
lean_dec(v_val_5397_);
v___x_5405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5405_, 0, v_refs_5403_);
lean_ctor_set(v___x_5405_, 1, v_decls_5404_);
v___x_5406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5406_, 0, v_moduleUri_5402_);
lean_ctor_set(v___x_5406_, 1, v___x_5405_);
if (v_isShared_5400_ == 0)
{
lean_ctor_set(v___x_5399_, 0, v___x_5406_);
v___x_5408_ = v___x_5399_;
goto v_reusejp_5407_;
}
else
{
lean_object* v_reuseFailAlloc_5409_; 
v_reuseFailAlloc_5409_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5409_, 0, v___x_5406_);
v___x_5408_ = v_reuseFailAlloc_5409_;
goto v_reusejp_5407_;
}
v_reusejp_5407_:
{
return v___x_5408_;
}
}
}
}
else
{
lean_dec(v___x_5396_);
goto v___jp_5378_;
}
v___jp_5378_:
{
lean_object* v___x_5379_; 
v___x_5379_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_ileans_5373_, v_mod_5372_);
lean_dec(v_ileans_5373_);
if (lean_obj_tag(v___x_5379_) == 1)
{
lean_object* v_val_5380_; lean_object* v___x_5382_; uint8_t v_isShared_5383_; uint8_t v_isSharedCheck_5394_; 
v_val_5380_ = lean_ctor_get(v___x_5379_, 0);
v_isSharedCheck_5394_ = !lean_is_exclusive(v___x_5379_);
if (v_isSharedCheck_5394_ == 0)
{
v___x_5382_ = v___x_5379_;
v_isShared_5383_ = v_isSharedCheck_5394_;
goto v_resetjp_5381_;
}
else
{
lean_inc(v_val_5380_);
lean_dec(v___x_5379_);
v___x_5382_ = lean_box(0);
v_isShared_5383_ = v_isSharedCheck_5394_;
goto v_resetjp_5381_;
}
v_resetjp_5381_:
{
lean_object* v_moduleUri_5384_; lean_object* v_refs_5385_; lean_object* v_decls_5386_; lean_object* v___x_5388_; 
v_moduleUri_5384_ = lean_ctor_get(v_val_5380_, 0);
lean_inc_ref(v_moduleUri_5384_);
v_refs_5385_ = lean_ctor_get(v_val_5380_, 3);
lean_inc(v_refs_5385_);
v_decls_5386_ = lean_ctor_get(v_val_5380_, 4);
lean_inc(v_decls_5386_);
lean_dec(v_val_5380_);
if (v_isShared_5377_ == 0)
{
lean_ctor_set(v___x_5376_, 1, v_decls_5386_);
lean_ctor_set(v___x_5376_, 0, v_refs_5385_);
v___x_5388_ = v___x_5376_;
goto v_reusejp_5387_;
}
else
{
lean_object* v_reuseFailAlloc_5393_; 
v_reuseFailAlloc_5393_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5393_, 0, v_refs_5385_);
lean_ctor_set(v_reuseFailAlloc_5393_, 1, v_decls_5386_);
v___x_5388_ = v_reuseFailAlloc_5393_;
goto v_reusejp_5387_;
}
v_reusejp_5387_:
{
lean_object* v___x_5389_; lean_object* v___x_5391_; 
v___x_5389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5389_, 0, v_moduleUri_5384_);
lean_ctor_set(v___x_5389_, 1, v___x_5388_);
if (v_isShared_5383_ == 0)
{
lean_ctor_set(v___x_5382_, 0, v___x_5389_);
v___x_5391_ = v___x_5382_;
goto v_reusejp_5390_;
}
else
{
lean_object* v_reuseFailAlloc_5392_; 
v_reuseFailAlloc_5392_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5392_, 0, v___x_5389_);
v___x_5391_ = v_reuseFailAlloc_5392_;
goto v_reusejp_5390_;
}
v_reusejp_5390_:
{
return v___x_5391_;
}
}
}
}
else
{
lean_object* v___x_5395_; 
lean_dec(v___x_5379_);
lean_del_object(v___x_5376_);
v___x_5395_ = lean_box(0);
return v___x_5395_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getModuleRefs_x3f___boxed(lean_object* v_self_5412_, lean_object* v_mod_5413_){
_start:
{
lean_object* v_res_5414_; 
v_res_5414_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_5412_, v_mod_5413_);
lean_dec(v_mod_5413_);
return v_res_5414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDirectImports_x3f(lean_object* v_self_5415_, lean_object* v_mod_5416_){
_start:
{
lean_object* v_ileans_5417_; lean_object* v_workers_5418_; lean_object* v___x_5431_; 
v_ileans_5417_ = lean_ctor_get(v_self_5415_, 0);
v_workers_5418_ = lean_ctor_get(v_self_5415_, 1);
v___x_5431_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_5418_, v_mod_5416_);
if (lean_obj_tag(v___x_5431_) == 1)
{
lean_object* v_val_5432_; lean_object* v___x_5434_; uint8_t v_isShared_5435_; uint8_t v_isSharedCheck_5441_; 
v_val_5432_ = lean_ctor_get(v___x_5431_, 0);
v_isSharedCheck_5441_ = !lean_is_exclusive(v___x_5431_);
if (v_isSharedCheck_5441_ == 0)
{
v___x_5434_ = v___x_5431_;
v_isShared_5435_ = v_isSharedCheck_5441_;
goto v_resetjp_5433_;
}
else
{
lean_inc(v_val_5432_);
lean_dec(v___x_5431_);
v___x_5434_ = lean_box(0);
v_isShared_5435_ = v_isSharedCheck_5441_;
goto v_resetjp_5433_;
}
v_resetjp_5433_:
{
uint8_t v___x_5436_; 
v___x_5436_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_val_5432_);
if (v___x_5436_ == 0)
{
lean_del_object(v___x_5434_);
lean_dec(v_val_5432_);
goto v___jp_5419_;
}
else
{
lean_object* v_directImports_5437_; lean_object* v___x_5439_; 
v_directImports_5437_ = lean_ctor_get(v_val_5432_, 2);
lean_inc_ref(v_directImports_5437_);
lean_dec(v_val_5432_);
if (v_isShared_5435_ == 0)
{
lean_ctor_set(v___x_5434_, 0, v_directImports_5437_);
v___x_5439_ = v___x_5434_;
goto v_reusejp_5438_;
}
else
{
lean_object* v_reuseFailAlloc_5440_; 
v_reuseFailAlloc_5440_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5440_, 0, v_directImports_5437_);
v___x_5439_ = v_reuseFailAlloc_5440_;
goto v_reusejp_5438_;
}
v_reusejp_5438_:
{
return v___x_5439_;
}
}
}
}
else
{
lean_dec(v___x_5431_);
goto v___jp_5419_;
}
v___jp_5419_:
{
lean_object* v___x_5420_; 
v___x_5420_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_ileans_5417_, v_mod_5416_);
if (lean_obj_tag(v___x_5420_) == 1)
{
lean_object* v_val_5421_; lean_object* v___x_5423_; uint8_t v_isShared_5424_; uint8_t v_isSharedCheck_5429_; 
v_val_5421_ = lean_ctor_get(v___x_5420_, 0);
v_isSharedCheck_5429_ = !lean_is_exclusive(v___x_5420_);
if (v_isSharedCheck_5429_ == 0)
{
v___x_5423_ = v___x_5420_;
v_isShared_5424_ = v_isSharedCheck_5429_;
goto v_resetjp_5422_;
}
else
{
lean_inc(v_val_5421_);
lean_dec(v___x_5420_);
v___x_5423_ = lean_box(0);
v_isShared_5424_ = v_isSharedCheck_5429_;
goto v_resetjp_5422_;
}
v_resetjp_5422_:
{
lean_object* v_directImports_5425_; lean_object* v___x_5427_; 
v_directImports_5425_ = lean_ctor_get(v_val_5421_, 2);
lean_inc_ref(v_directImports_5425_);
lean_dec(v_val_5421_);
if (v_isShared_5424_ == 0)
{
lean_ctor_set(v___x_5423_, 0, v_directImports_5425_);
v___x_5427_ = v___x_5423_;
goto v_reusejp_5426_;
}
else
{
lean_object* v_reuseFailAlloc_5428_; 
v_reuseFailAlloc_5428_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5428_, 0, v_directImports_5425_);
v___x_5427_ = v_reuseFailAlloc_5428_;
goto v_reusejp_5426_;
}
v_reusejp_5426_:
{
return v___x_5427_;
}
}
}
else
{
lean_object* v___x_5430_; 
lean_dec(v___x_5420_);
v___x_5430_ = lean_box(0);
return v___x_5430_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDirectImports_x3f___boxed(lean_object* v_self_5442_, lean_object* v_mod_5443_){
_start:
{
lean_object* v_res_5444_; 
v_res_5444_ = l_Lean_Server_References_getDirectImports_x3f(v_self_5442_, v_mod_5443_);
lean_dec(v_mod_5443_);
lean_dec_ref(v_self_5442_);
return v_res_5444_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDecls_x3f(lean_object* v_self_5445_, lean_object* v_mod_5446_){
_start:
{
lean_object* v_ileans_5447_; lean_object* v_workers_5448_; lean_object* v___x_5461_; 
v_ileans_5447_ = lean_ctor_get(v_self_5445_, 0);
v_workers_5448_ = lean_ctor_get(v_self_5445_, 1);
v___x_5461_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_workers_5448_, v_mod_5446_);
if (lean_obj_tag(v___x_5461_) == 1)
{
lean_object* v_val_5462_; lean_object* v___x_5464_; uint8_t v_isShared_5465_; uint8_t v_isSharedCheck_5471_; 
v_val_5462_ = lean_ctor_get(v___x_5461_, 0);
v_isSharedCheck_5471_ = !lean_is_exclusive(v___x_5461_);
if (v_isSharedCheck_5471_ == 0)
{
v___x_5464_ = v___x_5461_;
v_isShared_5465_ = v_isSharedCheck_5471_;
goto v_resetjp_5463_;
}
else
{
lean_inc(v_val_5462_);
lean_dec(v___x_5461_);
v___x_5464_ = lean_box(0);
v_isShared_5465_ = v_isSharedCheck_5471_;
goto v_resetjp_5463_;
}
v_resetjp_5463_:
{
uint8_t v___x_5466_; 
v___x_5466_ = l_Lean_Server_TransientWorkerILean_hasRefs(v_val_5462_);
if (v___x_5466_ == 0)
{
lean_del_object(v___x_5464_);
lean_dec(v_val_5462_);
goto v___jp_5449_;
}
else
{
lean_object* v_decls_5467_; lean_object* v___x_5469_; 
v_decls_5467_ = lean_ctor_get(v_val_5462_, 5);
lean_inc(v_decls_5467_);
lean_dec(v_val_5462_);
if (v_isShared_5465_ == 0)
{
lean_ctor_set(v___x_5464_, 0, v_decls_5467_);
v___x_5469_ = v___x_5464_;
goto v_reusejp_5468_;
}
else
{
lean_object* v_reuseFailAlloc_5470_; 
v_reuseFailAlloc_5470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5470_, 0, v_decls_5467_);
v___x_5469_ = v_reuseFailAlloc_5470_;
goto v_reusejp_5468_;
}
v_reusejp_5468_:
{
return v___x_5469_;
}
}
}
}
else
{
lean_dec(v___x_5461_);
goto v___jp_5449_;
}
v___jp_5449_:
{
lean_object* v___x_5450_; 
v___x_5450_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_ileans_5447_, v_mod_5446_);
if (lean_obj_tag(v___x_5450_) == 1)
{
lean_object* v_val_5451_; lean_object* v___x_5453_; uint8_t v_isShared_5454_; uint8_t v_isSharedCheck_5459_; 
v_val_5451_ = lean_ctor_get(v___x_5450_, 0);
v_isSharedCheck_5459_ = !lean_is_exclusive(v___x_5450_);
if (v_isSharedCheck_5459_ == 0)
{
v___x_5453_ = v___x_5450_;
v_isShared_5454_ = v_isSharedCheck_5459_;
goto v_resetjp_5452_;
}
else
{
lean_inc(v_val_5451_);
lean_dec(v___x_5450_);
v___x_5453_ = lean_box(0);
v_isShared_5454_ = v_isSharedCheck_5459_;
goto v_resetjp_5452_;
}
v_resetjp_5452_:
{
lean_object* v_decls_5455_; lean_object* v___x_5457_; 
v_decls_5455_ = lean_ctor_get(v_val_5451_, 4);
lean_inc(v_decls_5455_);
lean_dec(v_val_5451_);
if (v_isShared_5454_ == 0)
{
lean_ctor_set(v___x_5453_, 0, v_decls_5455_);
v___x_5457_ = v___x_5453_;
goto v_reusejp_5456_;
}
else
{
lean_object* v_reuseFailAlloc_5458_; 
v_reuseFailAlloc_5458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5458_, 0, v_decls_5455_);
v___x_5457_ = v_reuseFailAlloc_5458_;
goto v_reusejp_5456_;
}
v_reusejp_5456_:
{
return v___x_5457_;
}
}
}
else
{
lean_object* v___x_5460_; 
lean_dec(v___x_5450_);
v___x_5460_ = lean_box(0);
return v___x_5460_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_getDecls_x3f___boxed(lean_object* v_self_5472_, lean_object* v_mod_5473_){
_start:
{
lean_object* v_res_5474_; 
v_res_5474_ = l_Lean_Server_References_getDecls_x3f(v_self_5472_, v_mod_5473_);
lean_dec(v_mod_5473_);
lean_dec_ref(v_self_5472_);
return v_res_5474_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(lean_object* v_init_5475_, lean_object* v_x_5476_){
_start:
{
if (lean_obj_tag(v_x_5476_) == 0)
{
lean_object* v_k_5477_; lean_object* v_v_5478_; lean_object* v_l_5479_; lean_object* v_r_5480_; lean_object* v___x_5481_; lean_object* v___x_5482_; lean_object* v___x_5483_; 
v_k_5477_ = lean_ctor_get(v_x_5476_, 1);
v_v_5478_ = lean_ctor_get(v_x_5476_, 2);
v_l_5479_ = lean_ctor_get(v_x_5476_, 3);
v_r_5480_ = lean_ctor_get(v_x_5476_, 4);
v___x_5481_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v_init_5475_, v_l_5479_);
lean_inc(v_v_5478_);
lean_inc(v_k_5477_);
v___x_5482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5482_, 0, v_k_5477_);
lean_ctor_set(v___x_5482_, 1, v_v_5478_);
v___x_5483_ = lean_array_push(v___x_5481_, v___x_5482_);
v_init_5475_ = v___x_5483_;
v_x_5476_ = v_r_5480_;
goto _start;
}
else
{
return v_init_5475_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2___boxed(lean_object* v_init_5485_, lean_object* v_x_5486_){
_start:
{
lean_object* v_res_5487_; 
v_res_5487_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v_init_5485_, v_x_5486_);
lean_dec(v_x_5486_);
return v_res_5487_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(lean_object* v_t_5488_, lean_object* v_k_5489_){
_start:
{
if (lean_obj_tag(v_t_5488_) == 0)
{
lean_object* v_k_5490_; lean_object* v_v_5491_; lean_object* v_l_5492_; lean_object* v_r_5493_; uint8_t v___x_5494_; 
v_k_5490_ = lean_ctor_get(v_t_5488_, 1);
v_v_5491_ = lean_ctor_get(v_t_5488_, 2);
v_l_5492_ = lean_ctor_get(v_t_5488_, 3);
v_r_5493_ = lean_ctor_get(v_t_5488_, 4);
v___x_5494_ = l_Lean_Lsp_instOrdRefIdent_ord(v_k_5489_, v_k_5490_);
switch(v___x_5494_)
{
case 0:
{
v_t_5488_ = v_l_5492_;
goto _start;
}
case 1:
{
lean_object* v___x_5496_; 
lean_inc(v_v_5491_);
v___x_5496_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5496_, 0, v_v_5491_);
return v___x_5496_;
}
default: 
{
v_t_5488_ = v_r_5493_;
goto _start;
}
}
}
else
{
lean_object* v___x_5498_; 
v___x_5498_ = lean_box(0);
return v___x_5498_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg___boxed(lean_object* v_t_5499_, lean_object* v_k_5500_){
_start:
{
lean_object* v_res_5501_; 
v_res_5501_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(v_t_5499_, v_k_5500_);
lean_dec_ref(v_k_5500_);
lean_dec(v_t_5499_);
return v_res_5501_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1(lean_object* v_ident_5502_, lean_object* v_as_5503_, size_t v_sz_5504_, size_t v_i_5505_, lean_object* v_b_5506_){
_start:
{
lean_object* v_a_5508_; uint8_t v___x_5512_; 
v___x_5512_ = lean_usize_dec_lt(v_i_5505_, v_sz_5504_);
if (v___x_5512_ == 0)
{
return v_b_5506_;
}
else
{
lean_object* v_a_5513_; lean_object* v_snd_5514_; lean_object* v_snd_5515_; lean_object* v_fst_5516_; lean_object* v___x_5518_; uint8_t v_isShared_5519_; uint8_t v_isSharedCheck_5544_; 
v_a_5513_ = lean_array_uget(v_as_5503_, v_i_5505_);
v_snd_5514_ = lean_ctor_get(v_a_5513_, 1);
lean_inc(v_snd_5514_);
v_snd_5515_ = lean_ctor_get(v_snd_5514_, 1);
lean_inc(v_snd_5515_);
v_fst_5516_ = lean_ctor_get(v_a_5513_, 0);
v_isSharedCheck_5544_ = !lean_is_exclusive(v_a_5513_);
if (v_isSharedCheck_5544_ == 0)
{
lean_object* v_unused_5545_; 
v_unused_5545_ = lean_ctor_get(v_a_5513_, 1);
lean_dec(v_unused_5545_);
v___x_5518_ = v_a_5513_;
v_isShared_5519_ = v_isSharedCheck_5544_;
goto v_resetjp_5517_;
}
else
{
lean_inc(v_fst_5516_);
lean_dec(v_a_5513_);
v___x_5518_ = lean_box(0);
v_isShared_5519_ = v_isSharedCheck_5544_;
goto v_resetjp_5517_;
}
v_resetjp_5517_:
{
lean_object* v_fst_5520_; lean_object* v___x_5522_; uint8_t v_isShared_5523_; uint8_t v_isSharedCheck_5542_; 
v_fst_5520_ = lean_ctor_get(v_snd_5514_, 0);
v_isSharedCheck_5542_ = !lean_is_exclusive(v_snd_5514_);
if (v_isSharedCheck_5542_ == 0)
{
lean_object* v_unused_5543_; 
v_unused_5543_ = lean_ctor_get(v_snd_5514_, 1);
lean_dec(v_unused_5543_);
v___x_5522_ = v_snd_5514_;
v_isShared_5523_ = v_isSharedCheck_5542_;
goto v_resetjp_5521_;
}
else
{
lean_inc(v_fst_5520_);
lean_dec(v_snd_5514_);
v___x_5522_ = lean_box(0);
v_isShared_5523_ = v_isSharedCheck_5542_;
goto v_resetjp_5521_;
}
v_resetjp_5521_:
{
lean_object* v_fst_5524_; lean_object* v_snd_5525_; lean_object* v___x_5527_; uint8_t v_isShared_5528_; uint8_t v_isSharedCheck_5541_; 
v_fst_5524_ = lean_ctor_get(v_snd_5515_, 0);
v_snd_5525_ = lean_ctor_get(v_snd_5515_, 1);
v_isSharedCheck_5541_ = !lean_is_exclusive(v_snd_5515_);
if (v_isSharedCheck_5541_ == 0)
{
v___x_5527_ = v_snd_5515_;
v_isShared_5528_ = v_isSharedCheck_5541_;
goto v_resetjp_5526_;
}
else
{
lean_inc(v_snd_5525_);
lean_inc(v_fst_5524_);
lean_dec(v_snd_5515_);
v___x_5527_ = lean_box(0);
v_isShared_5528_ = v_isSharedCheck_5541_;
goto v_resetjp_5526_;
}
v_resetjp_5526_:
{
lean_object* v___x_5529_; 
v___x_5529_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(v_fst_5524_, v_ident_5502_);
lean_dec(v_fst_5524_);
if (lean_obj_tag(v___x_5529_) == 1)
{
lean_object* v_val_5530_; lean_object* v___x_5532_; 
v_val_5530_ = lean_ctor_get(v___x_5529_, 0);
lean_inc(v_val_5530_);
lean_dec_ref_known(v___x_5529_, 1);
if (v_isShared_5528_ == 0)
{
lean_ctor_set(v___x_5527_, 0, v_val_5530_);
v___x_5532_ = v___x_5527_;
goto v_reusejp_5531_;
}
else
{
lean_object* v_reuseFailAlloc_5540_; 
v_reuseFailAlloc_5540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5540_, 0, v_val_5530_);
lean_ctor_set(v_reuseFailAlloc_5540_, 1, v_snd_5525_);
v___x_5532_ = v_reuseFailAlloc_5540_;
goto v_reusejp_5531_;
}
v_reusejp_5531_:
{
lean_object* v___x_5534_; 
if (v_isShared_5523_ == 0)
{
lean_ctor_set(v___x_5522_, 1, v___x_5532_);
lean_ctor_set(v___x_5522_, 0, v_fst_5516_);
v___x_5534_ = v___x_5522_;
goto v_reusejp_5533_;
}
else
{
lean_object* v_reuseFailAlloc_5539_; 
v_reuseFailAlloc_5539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5539_, 0, v_fst_5516_);
lean_ctor_set(v_reuseFailAlloc_5539_, 1, v___x_5532_);
v___x_5534_ = v_reuseFailAlloc_5539_;
goto v_reusejp_5533_;
}
v_reusejp_5533_:
{
lean_object* v___x_5536_; 
if (v_isShared_5519_ == 0)
{
lean_ctor_set(v___x_5518_, 1, v___x_5534_);
lean_ctor_set(v___x_5518_, 0, v_fst_5520_);
v___x_5536_ = v___x_5518_;
goto v_reusejp_5535_;
}
else
{
lean_object* v_reuseFailAlloc_5538_; 
v_reuseFailAlloc_5538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5538_, 0, v_fst_5520_);
lean_ctor_set(v_reuseFailAlloc_5538_, 1, v___x_5534_);
v___x_5536_ = v_reuseFailAlloc_5538_;
goto v_reusejp_5535_;
}
v_reusejp_5535_:
{
lean_object* v___x_5537_; 
v___x_5537_ = lean_array_push(v_b_5506_, v___x_5536_);
v_a_5508_ = v___x_5537_;
goto v___jp_5507_;
}
}
}
}
else
{
lean_dec(v___x_5529_);
lean_del_object(v___x_5527_);
lean_dec(v_snd_5525_);
lean_del_object(v___x_5522_);
lean_dec(v_fst_5520_);
lean_del_object(v___x_5518_);
lean_dec(v_fst_5516_);
v_a_5508_ = v_b_5506_;
goto v___jp_5507_;
}
}
}
}
}
v___jp_5507_:
{
size_t v___x_5509_; size_t v___x_5510_; 
v___x_5509_ = ((size_t)1ULL);
v___x_5510_ = lean_usize_add(v_i_5505_, v___x_5509_);
v_i_5505_ = v___x_5510_;
v_b_5506_ = v_a_5508_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1___boxed(lean_object* v_ident_5546_, lean_object* v_as_5547_, lean_object* v_sz_5548_, lean_object* v_i_5549_, lean_object* v_b_5550_){
_start:
{
size_t v_sz_boxed_5551_; size_t v_i_boxed_5552_; lean_object* v_res_5553_; 
v_sz_boxed_5551_ = lean_unbox_usize(v_sz_5548_);
lean_dec(v_sz_5548_);
v_i_boxed_5552_ = lean_unbox_usize(v_i_5549_);
lean_dec(v_i_5549_);
v_res_5553_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1(v_ident_5546_, v_as_5547_, v_sz_boxed_5551_, v_i_boxed_5552_, v_b_5550_);
lean_dec_ref(v_as_5547_);
lean_dec_ref(v_ident_5546_);
return v_res_5553_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_allRefsFor(lean_object* v_self_5560_, lean_object* v_ident_5561_){
_start:
{
lean_object* v___y_5563_; 
if (lean_obj_tag(v_ident_5561_) == 0)
{
lean_object* v___x_5568_; lean_object* v___x_5569_; lean_object* v___x_5570_; 
v___x_5568_ = l_Lean_Server_References_allRefs(v_self_5560_);
v___x_5569_ = ((lean_object*)(l_Lean_Server_References_allRefsFor___closed__1));
v___x_5570_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v___x_5569_, v___x_5568_);
lean_dec(v___x_5568_);
v___y_5563_ = v___x_5570_;
goto v___jp_5562_;
}
else
{
lean_object* v_moduleName_5571_; lean_object* v_identModuleName_5572_; lean_object* v___x_5573_; 
v_moduleName_5571_ = lean_ctor_get(v_ident_5561_, 0);
lean_inc_ref(v_moduleName_5571_);
v_identModuleName_5572_ = l_String_toName(v_moduleName_5571_);
v___x_5573_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_5560_, v_identModuleName_5572_);
if (lean_obj_tag(v___x_5573_) == 0)
{
lean_object* v___x_5574_; 
lean_dec(v_identModuleName_5572_);
v___x_5574_ = ((lean_object*)(l_Lean_Server_References_allRefsFor___closed__2));
v___y_5563_ = v___x_5574_;
goto v___jp_5562_;
}
else
{
lean_object* v_val_5575_; lean_object* v___x_5576_; lean_object* v___x_5577_; lean_object* v___x_5578_; lean_object* v___x_5579_; 
v_val_5575_ = lean_ctor_get(v___x_5573_, 0);
lean_inc(v_val_5575_);
lean_dec_ref_known(v___x_5573_, 1);
v___x_5576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5576_, 0, v_identModuleName_5572_);
lean_ctor_set(v___x_5576_, 1, v_val_5575_);
v___x_5577_ = lean_unsigned_to_nat(1u);
v___x_5578_ = lean_mk_empty_array_with_capacity(v___x_5577_);
v___x_5579_ = lean_array_push(v___x_5578_, v___x_5576_);
v___y_5563_ = v___x_5579_;
goto v___jp_5562_;
}
}
v___jp_5562_:
{
lean_object* v_result_5564_; size_t v_sz_5565_; size_t v___x_5566_; lean_object* v___x_5567_; 
v_result_5564_ = ((lean_object*)(l_Lean_Server_References_allRefsFor___closed__0));
v_sz_5565_ = lean_array_size(v___y_5563_);
v___x_5566_ = ((size_t)0ULL);
v___x_5567_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_allRefsFor_spec__1(v_ident_5561_, v___y_5563_, v_sz_5565_, v___x_5566_, v_result_5564_);
lean_dec_ref(v___y_5563_);
lean_dec_ref(v_ident_5561_);
return v___x_5567_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0(lean_object* v_00_u03b4_5580_, lean_object* v_t_5581_, lean_object* v_k_5582_){
_start:
{
lean_object* v___x_5583_; 
v___x_5583_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___redArg(v_t_5581_, v_k_5582_);
return v___x_5583_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0___boxed(lean_object* v_00_u03b4_5584_, lean_object* v_t_5585_, lean_object* v_k_5586_){
_start:
{
lean_object* v_res_5587_; 
v_res_5587_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_allRefsFor_spec__0(v_00_u03b4_5584_, v_t_5585_, v_k_5586_);
lean_dec_ref(v_k_5586_);
lean_dec(v_t_5585_);
return v_res_5587_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2(lean_object* v_init_5588_, lean_object* v_t_5589_){
_start:
{
lean_object* v___x_5590_; 
v___x_5590_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2_spec__2(v_init_5588_, v_t_5589_);
return v___x_5590_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2___boxed(lean_object* v_init_5591_, lean_object* v_t_5592_){
_start:
{
lean_object* v_res_5593_; 
v_res_5593_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Server_References_allRefsFor_spec__2(v_init_5591_, v_t_5592_);
lean_dec(v_t_5592_);
return v_res_5593_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findAt(lean_object* v_self_5594_, lean_object* v_module_5595_, lean_object* v_pos_5596_, uint8_t v_includeStop_5597_){
_start:
{
lean_object* v___x_5598_; 
v___x_5598_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_5594_, v_module_5595_);
if (lean_obj_tag(v___x_5598_) == 1)
{
lean_object* v_val_5599_; lean_object* v_snd_5600_; lean_object* v_fst_5601_; lean_object* v___x_5602_; 
v_val_5599_ = lean_ctor_get(v___x_5598_, 0);
lean_inc(v_val_5599_);
lean_dec_ref_known(v___x_5598_, 1);
v_snd_5600_ = lean_ctor_get(v_val_5599_, 1);
lean_inc(v_snd_5600_);
lean_dec(v_val_5599_);
v_fst_5601_ = lean_ctor_get(v_snd_5600_, 0);
lean_inc(v_fst_5601_);
lean_dec(v_snd_5600_);
v___x_5602_ = l_Lean_Lsp_ModuleRefs_findAt(v_fst_5601_, v_pos_5596_, v_includeStop_5597_);
return v___x_5602_;
}
else
{
lean_object* v___x_5603_; 
lean_dec(v___x_5598_);
v___x_5603_ = ((lean_object*)(l_Lean_Lsp_ModuleRefs_findAt___closed__0));
return v___x_5603_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findAt___boxed(lean_object* v_self_5604_, lean_object* v_module_5605_, lean_object* v_pos_5606_, lean_object* v_includeStop_5607_){
_start:
{
uint8_t v_includeStop_boxed_5608_; lean_object* v_res_5609_; 
v_includeStop_boxed_5608_ = lean_unbox(v_includeStop_5607_);
v_res_5609_ = l_Lean_Server_References_findAt(v_self_5604_, v_module_5605_, v_pos_5606_, v_includeStop_boxed_5608_);
lean_dec_ref(v_pos_5606_);
lean_dec(v_module_5605_);
return v_res_5609_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findRange_x3f(lean_object* v_self_5610_, lean_object* v_module_5611_, lean_object* v_pos_5612_, uint8_t v_includeStop_5613_){
_start:
{
lean_object* v___x_5614_; 
v___x_5614_ = l_Lean_Server_References_getModuleRefs_x3f(v_self_5610_, v_module_5611_);
if (lean_obj_tag(v___x_5614_) == 0)
{
lean_object* v___x_5615_; 
v___x_5615_ = lean_box(0);
return v___x_5615_;
}
else
{
lean_object* v_val_5616_; lean_object* v_snd_5617_; lean_object* v_fst_5618_; lean_object* v___x_5619_; 
v_val_5616_ = lean_ctor_get(v___x_5614_, 0);
lean_inc(v_val_5616_);
lean_dec_ref_known(v___x_5614_, 1);
v_snd_5617_ = lean_ctor_get(v_val_5616_, 1);
lean_inc(v_snd_5617_);
lean_dec(v_val_5616_);
v_fst_5618_ = lean_ctor_get(v_snd_5617_, 0);
lean_inc(v_fst_5618_);
lean_dec(v_snd_5617_);
v___x_5619_ = l_Lean_Lsp_ModuleRefs_findRange_x3f(v_fst_5618_, v_pos_5612_, v_includeStop_5613_);
lean_dec(v_fst_5618_);
return v___x_5619_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_findRange_x3f___boxed(lean_object* v_self_5620_, lean_object* v_module_5621_, lean_object* v_pos_5622_, lean_object* v_includeStop_5623_){
_start:
{
uint8_t v_includeStop_boxed_5624_; lean_object* v_res_5625_; 
v_includeStop_boxed_5624_ = lean_unbox(v_includeStop_5623_);
v_res_5625_ = l_Lean_Server_References_findRange_x3f(v_self_5620_, v_module_5621_, v_pos_5622_, v_includeStop_boxed_5624_);
lean_dec_ref(v_pos_5622_);
lean_dec(v_module_5621_);
return v_res_5625_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(lean_object* v_t_5626_, lean_object* v_k_5627_){
_start:
{
if (lean_obj_tag(v_t_5626_) == 0)
{
lean_object* v_k_5628_; lean_object* v_v_5629_; lean_object* v_l_5630_; lean_object* v_r_5631_; uint8_t v___x_5632_; 
v_k_5628_ = lean_ctor_get(v_t_5626_, 1);
v_v_5629_ = lean_ctor_get(v_t_5626_, 2);
v_l_5630_ = lean_ctor_get(v_t_5626_, 3);
v_r_5631_ = lean_ctor_get(v_t_5626_, 4);
v___x_5632_ = lean_string_compare(v_k_5627_, v_k_5628_);
switch(v___x_5632_)
{
case 0:
{
v_t_5626_ = v_l_5630_;
goto _start;
}
case 1:
{
lean_object* v___x_5634_; 
lean_inc(v_v_5629_);
v___x_5634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5634_, 0, v_v_5629_);
return v___x_5634_;
}
default: 
{
v_t_5626_ = v_r_5631_;
goto _start;
}
}
}
else
{
lean_object* v___x_5636_; 
v___x_5636_ = lean_box(0);
return v___x_5636_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg___boxed(lean_object* v_t_5637_, lean_object* v_k_5638_){
_start:
{
lean_object* v_res_5639_; 
v_res_5639_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(v_t_5637_, v_k_5638_);
lean_dec_ref(v_k_5638_);
lean_dec(v_t_5637_);
return v_res_5639_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_ParentDecl_ofDecls_x3f(lean_object* v_ds_5640_, lean_object* v_name_5641_){
_start:
{
lean_object* v___x_5642_; 
v___x_5642_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(v_ds_5640_, v_name_5641_);
if (lean_obj_tag(v___x_5642_) == 0)
{
lean_object* v___x_5643_; 
lean_dec_ref(v_name_5641_);
v___x_5643_ = lean_box(0);
return v___x_5643_;
}
else
{
lean_object* v_val_5644_; lean_object* v___x_5646_; uint8_t v_isShared_5647_; uint8_t v_isSharedCheck_5654_; 
v_val_5644_ = lean_ctor_get(v___x_5642_, 0);
v_isSharedCheck_5654_ = !lean_is_exclusive(v___x_5642_);
if (v_isSharedCheck_5654_ == 0)
{
v___x_5646_ = v___x_5642_;
v_isShared_5647_ = v_isSharedCheck_5654_;
goto v_resetjp_5645_;
}
else
{
lean_inc(v_val_5644_);
lean_dec(v___x_5642_);
v___x_5646_ = lean_box(0);
v_isShared_5647_ = v_isSharedCheck_5654_;
goto v_resetjp_5645_;
}
v_resetjp_5645_:
{
lean_object* v___x_5648_; lean_object* v___x_5649_; lean_object* v___x_5650_; lean_object* v___x_5652_; 
v___x_5648_ = l_Lean_Lsp_DeclInfo_range(v_val_5644_);
v___x_5649_ = l_Lean_Lsp_DeclInfo_selectionRange(v_val_5644_);
lean_dec(v_val_5644_);
v___x_5650_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5650_, 0, v_name_5641_);
lean_ctor_set(v___x_5650_, 1, v___x_5648_);
lean_ctor_set(v___x_5650_, 2, v___x_5649_);
if (v_isShared_5647_ == 0)
{
lean_ctor_set(v___x_5646_, 0, v___x_5650_);
v___x_5652_ = v___x_5646_;
goto v_reusejp_5651_;
}
else
{
lean_object* v_reuseFailAlloc_5653_; 
v_reuseFailAlloc_5653_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5653_, 0, v___x_5650_);
v___x_5652_ = v_reuseFailAlloc_5653_;
goto v_reusejp_5651_;
}
v_reusejp_5651_:
{
return v___x_5652_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_ParentDecl_ofDecls_x3f___boxed(lean_object* v_ds_5655_, lean_object* v_name_5656_){
_start:
{
lean_object* v_res_5657_; 
v_res_5657_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_ds_5655_, v_name_5656_);
lean_dec(v_ds_5655_);
return v_res_5657_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0(lean_object* v_00_u03b4_5658_, lean_object* v_t_5659_, lean_object* v_k_5660_){
_start:
{
lean_object* v___x_5661_; 
v___x_5661_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___redArg(v_t_5659_, v_k_5660_);
return v___x_5661_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0___boxed(lean_object* v_00_u03b4_5662_, lean_object* v_t_5663_, lean_object* v_k_5664_){
_start:
{
lean_object* v_res_5665_; 
v_res_5665_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_ParentDecl_ofDecls_x3f_spec__0(v_00_u03b4_5662_, v_t_5663_, v_k_5664_);
lean_dec_ref(v_k_5664_);
lean_dec(v_t_5663_);
return v_res_5665_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0(lean_object* v_fst_5666_, lean_object* v_fst_5667_, lean_object* v_snd_5668_, lean_object* v_as_5669_, size_t v_sz_5670_, size_t v_i_5671_, lean_object* v_b_5672_){
_start:
{
uint8_t v___x_5673_; 
v___x_5673_ = lean_usize_dec_lt(v_i_5671_, v_sz_5670_);
if (v___x_5673_ == 0)
{
lean_dec(v_fst_5667_);
lean_dec_ref(v_fst_5666_);
return v_b_5672_;
}
else
{
lean_object* v_a_5674_; lean_object* v___y_5676_; lean_object* v___x_5684_; 
v_a_5674_ = lean_array_uget_borrowed(v_as_5669_, v_i_5671_);
v___x_5684_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_a_5674_);
if (lean_obj_tag(v___x_5684_) == 0)
{
lean_object* v___x_5685_; 
v___x_5685_ = lean_box(0);
v___y_5676_ = v___x_5685_;
goto v___jp_5675_;
}
else
{
lean_object* v_val_5686_; lean_object* v___x_5687_; 
v_val_5686_ = lean_ctor_get(v___x_5684_, 0);
lean_inc(v_val_5686_);
lean_dec_ref_known(v___x_5684_, 1);
v___x_5687_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_snd_5668_, v_val_5686_);
v___y_5676_ = v___x_5687_;
goto v___jp_5675_;
}
v___jp_5675_:
{
lean_object* v___x_5677_; lean_object* v___x_5678_; lean_object* v___x_5679_; lean_object* v___x_5680_; size_t v___x_5681_; size_t v___x_5682_; 
v___x_5677_ = l_Lean_Lsp_RefInfo_Location_range(v_a_5674_);
lean_inc_ref(v_fst_5666_);
v___x_5678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5678_, 0, v_fst_5666_);
lean_ctor_set(v___x_5678_, 1, v___x_5677_);
lean_inc(v_fst_5667_);
v___x_5679_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5679_, 0, v___x_5678_);
lean_ctor_set(v___x_5679_, 1, v_fst_5667_);
lean_ctor_set(v___x_5679_, 2, v___y_5676_);
v___x_5680_ = lean_array_push(v_b_5672_, v___x_5679_);
v___x_5681_ = ((size_t)1ULL);
v___x_5682_ = lean_usize_add(v_i_5671_, v___x_5681_);
v_i_5671_ = v___x_5682_;
v_b_5672_ = v___x_5680_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0___boxed(lean_object* v_fst_5688_, lean_object* v_fst_5689_, lean_object* v_snd_5690_, lean_object* v_as_5691_, lean_object* v_sz_5692_, lean_object* v_i_5693_, lean_object* v_b_5694_){
_start:
{
size_t v_sz_boxed_5695_; size_t v_i_boxed_5696_; lean_object* v_res_5697_; 
v_sz_boxed_5695_ = lean_unbox_usize(v_sz_5692_);
lean_dec(v_sz_5692_);
v_i_boxed_5696_ = lean_unbox_usize(v_i_5693_);
lean_dec(v_i_5693_);
v_res_5697_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0(v_fst_5688_, v_fst_5689_, v_snd_5690_, v_as_5691_, v_sz_boxed_5695_, v_i_boxed_5696_, v_b_5694_);
lean_dec_ref(v_as_5691_);
lean_dec(v_snd_5690_);
return v_res_5697_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1(uint8_t v_includeDefinition_5698_, lean_object* v_as_5699_, size_t v_sz_5700_, size_t v_i_5701_, lean_object* v_b_5702_){
_start:
{
uint8_t v___x_5703_; 
v___x_5703_ = lean_usize_dec_lt(v_i_5701_, v_sz_5700_);
if (v___x_5703_ == 0)
{
return v_b_5702_;
}
else
{
lean_object* v_a_5704_; lean_object* v_snd_5705_; lean_object* v_snd_5706_; lean_object* v_fst_5707_; lean_object* v_fst_5708_; lean_object* v_fst_5709_; lean_object* v_snd_5710_; lean_object* v___x_5712_; uint8_t v_isShared_5713_; uint8_t v_isSharedCheck_5737_; 
v_a_5704_ = lean_array_uget_borrowed(v_as_5699_, v_i_5701_);
v_snd_5705_ = lean_ctor_get(v_a_5704_, 1);
v_snd_5706_ = lean_ctor_get(v_snd_5705_, 1);
lean_inc(v_snd_5706_);
v_fst_5707_ = lean_ctor_get(v_a_5704_, 0);
v_fst_5708_ = lean_ctor_get(v_snd_5705_, 0);
v_fst_5709_ = lean_ctor_get(v_snd_5706_, 0);
v_snd_5710_ = lean_ctor_get(v_snd_5706_, 1);
v_isSharedCheck_5737_ = !lean_is_exclusive(v_snd_5706_);
if (v_isSharedCheck_5737_ == 0)
{
v___x_5712_ = v_snd_5706_;
v_isShared_5713_ = v_isSharedCheck_5737_;
goto v_resetjp_5711_;
}
else
{
lean_inc(v_snd_5710_);
lean_inc(v_fst_5709_);
lean_dec(v_snd_5706_);
v___x_5712_ = lean_box(0);
v_isShared_5713_ = v_isSharedCheck_5737_;
goto v_resetjp_5711_;
}
v_resetjp_5711_:
{
lean_object* v_result_5715_; 
if (v_includeDefinition_5698_ == 0)
{
lean_del_object(v___x_5712_);
v_result_5715_ = v_b_5702_;
goto v___jp_5714_;
}
else
{
lean_object* v_definition_x3f_5723_; 
v_definition_x3f_5723_ = lean_ctor_get(v_fst_5709_, 0);
if (lean_obj_tag(v_definition_x3f_5723_) == 1)
{
lean_object* v_val_5724_; lean_object* v___y_5726_; lean_object* v___x_5733_; 
v_val_5724_ = lean_ctor_get(v_definition_x3f_5723_, 0);
v___x_5733_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_val_5724_);
if (lean_obj_tag(v___x_5733_) == 0)
{
lean_object* v___x_5734_; 
v___x_5734_ = lean_box(0);
v___y_5726_ = v___x_5734_;
goto v___jp_5725_;
}
else
{
lean_object* v_val_5735_; lean_object* v___x_5736_; 
v_val_5735_ = lean_ctor_get(v___x_5733_, 0);
lean_inc(v_val_5735_);
lean_dec_ref_known(v___x_5733_, 1);
v___x_5736_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_snd_5710_, v_val_5735_);
v___y_5726_ = v___x_5736_;
goto v___jp_5725_;
}
v___jp_5725_:
{
lean_object* v___x_5727_; lean_object* v___x_5729_; 
v___x_5727_ = l_Lean_Lsp_RefInfo_Location_range(v_val_5724_);
lean_inc(v_fst_5707_);
if (v_isShared_5713_ == 0)
{
lean_ctor_set(v___x_5712_, 1, v___x_5727_);
lean_ctor_set(v___x_5712_, 0, v_fst_5707_);
v___x_5729_ = v___x_5712_;
goto v_reusejp_5728_;
}
else
{
lean_object* v_reuseFailAlloc_5732_; 
v_reuseFailAlloc_5732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5732_, 0, v_fst_5707_);
lean_ctor_set(v_reuseFailAlloc_5732_, 1, v___x_5727_);
v___x_5729_ = v_reuseFailAlloc_5732_;
goto v_reusejp_5728_;
}
v_reusejp_5728_:
{
lean_object* v___x_5730_; lean_object* v___x_5731_; 
lean_inc(v_fst_5708_);
v___x_5730_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5730_, 0, v___x_5729_);
lean_ctor_set(v___x_5730_, 1, v_fst_5708_);
lean_ctor_set(v___x_5730_, 2, v___y_5726_);
v___x_5731_ = lean_array_push(v_b_5702_, v___x_5730_);
v_result_5715_ = v___x_5731_;
goto v___jp_5714_;
}
}
}
else
{
lean_del_object(v___x_5712_);
v_result_5715_ = v_b_5702_;
goto v___jp_5714_;
}
}
v___jp_5714_:
{
lean_object* v_usages_5716_; size_t v_sz_5717_; size_t v___x_5718_; lean_object* v___x_5719_; size_t v___x_5720_; size_t v___x_5721_; 
v_usages_5716_ = lean_ctor_get(v_fst_5709_, 1);
lean_inc_ref(v_usages_5716_);
lean_dec(v_fst_5709_);
v_sz_5717_ = lean_array_size(v_usages_5716_);
v___x_5718_ = ((size_t)0ULL);
lean_inc(v_fst_5708_);
lean_inc(v_fst_5707_);
v___x_5719_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__0(v_fst_5707_, v_fst_5708_, v_snd_5710_, v_usages_5716_, v_sz_5717_, v___x_5718_, v_result_5715_);
lean_dec_ref(v_usages_5716_);
lean_dec(v_snd_5710_);
v___x_5720_ = ((size_t)1ULL);
v___x_5721_ = lean_usize_add(v_i_5701_, v___x_5720_);
v_i_5701_ = v___x_5721_;
v_b_5702_ = v___x_5719_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1___boxed(lean_object* v_includeDefinition_5738_, lean_object* v_as_5739_, lean_object* v_sz_5740_, lean_object* v_i_5741_, lean_object* v_b_5742_){
_start:
{
uint8_t v_includeDefinition_boxed_5743_; size_t v_sz_boxed_5744_; size_t v_i_boxed_5745_; lean_object* v_res_5746_; 
v_includeDefinition_boxed_5743_ = lean_unbox(v_includeDefinition_5738_);
v_sz_boxed_5744_ = lean_unbox_usize(v_sz_5740_);
lean_dec(v_sz_5740_);
v_i_boxed_5745_ = lean_unbox_usize(v_i_5741_);
lean_dec(v_i_5741_);
v_res_5746_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1(v_includeDefinition_boxed_5743_, v_as_5739_, v_sz_boxed_5744_, v_i_boxed_5745_, v_b_5742_);
lean_dec_ref(v_as_5739_);
return v_res_5746_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_referringTo(lean_object* v_self_5749_, lean_object* v_ident_5750_, uint8_t v_includeDefinition_5751_){
_start:
{
lean_object* v_result_5752_; lean_object* v___x_5753_; size_t v_sz_5754_; size_t v___x_5755_; lean_object* v___x_5756_; 
v_result_5752_ = ((lean_object*)(l_Lean_Server_References_referringTo___closed__0));
v___x_5753_ = l_Lean_Server_References_allRefsFor(v_self_5749_, v_ident_5750_);
v_sz_5754_ = lean_array_size(v___x_5753_);
v___x_5755_ = ((size_t)0ULL);
v___x_5756_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_referringTo_spec__1(v_includeDefinition_5751_, v___x_5753_, v_sz_5754_, v___x_5755_, v_result_5752_);
lean_dec_ref(v___x_5753_);
return v___x_5756_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_referringTo___boxed(lean_object* v_self_5757_, lean_object* v_ident_5758_, lean_object* v_includeDefinition_5759_){
_start:
{
uint8_t v_includeDefinition_boxed_5760_; lean_object* v_res_5761_; 
v_includeDefinition_boxed_5760_ = lean_unbox(v_includeDefinition_5759_);
v_res_5761_ = l_Lean_Server_References_referringTo(v_self_5757_, v_ident_5758_, v_includeDefinition_boxed_5760_);
return v_res_5761_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0(lean_object* v_as_5765_, size_t v_sz_5766_, size_t v_i_5767_, lean_object* v_b_5768_){
_start:
{
uint8_t v___x_5769_; 
v___x_5769_ = lean_usize_dec_lt(v_i_5767_, v_sz_5766_);
if (v___x_5769_ == 0)
{
lean_inc_ref(v_b_5768_);
return v_b_5768_;
}
else
{
lean_object* v_a_5770_; lean_object* v_snd_5771_; lean_object* v_snd_5772_; lean_object* v_fst_5773_; lean_object* v_fst_5774_; lean_object* v_fst_5775_; lean_object* v_snd_5776_; lean_object* v___x_5778_; uint8_t v_isShared_5779_; uint8_t v_isSharedCheck_5814_; 
v_a_5770_ = lean_array_uget_borrowed(v_as_5765_, v_i_5767_);
v_snd_5771_ = lean_ctor_get(v_a_5770_, 1);
v_snd_5772_ = lean_ctor_get(v_snd_5771_, 1);
lean_inc(v_snd_5772_);
v_fst_5773_ = lean_ctor_get(v_snd_5772_, 0);
lean_inc(v_fst_5773_);
v_fst_5774_ = lean_ctor_get(v_a_5770_, 0);
v_fst_5775_ = lean_ctor_get(v_snd_5771_, 0);
v_snd_5776_ = lean_ctor_get(v_snd_5772_, 1);
v_isSharedCheck_5814_ = !lean_is_exclusive(v_snd_5772_);
if (v_isSharedCheck_5814_ == 0)
{
lean_object* v_unused_5815_; 
v_unused_5815_ = lean_ctor_get(v_snd_5772_, 0);
lean_dec(v_unused_5815_);
v___x_5778_ = v_snd_5772_;
v_isShared_5779_ = v_isSharedCheck_5814_;
goto v_resetjp_5777_;
}
else
{
lean_inc(v_snd_5776_);
lean_dec(v_snd_5772_);
v___x_5778_ = lean_box(0);
v_isShared_5779_ = v_isSharedCheck_5814_;
goto v_resetjp_5777_;
}
v_resetjp_5777_:
{
lean_object* v_definition_x3f_5780_; lean_object* v___x_5782_; uint8_t v_isShared_5783_; uint8_t v_isSharedCheck_5812_; 
v_definition_x3f_5780_ = lean_ctor_get(v_fst_5773_, 0);
v_isSharedCheck_5812_ = !lean_is_exclusive(v_fst_5773_);
if (v_isSharedCheck_5812_ == 0)
{
lean_object* v_unused_5813_; 
v_unused_5813_ = lean_ctor_get(v_fst_5773_, 1);
lean_dec(v_unused_5813_);
v___x_5782_ = v_fst_5773_;
v_isShared_5783_ = v_isSharedCheck_5812_;
goto v_resetjp_5781_;
}
else
{
lean_inc(v_definition_x3f_5780_);
lean_dec(v_fst_5773_);
v___x_5782_ = lean_box(0);
v_isShared_5783_ = v_isSharedCheck_5812_;
goto v_resetjp_5781_;
}
v_resetjp_5781_:
{
lean_object* v___x_5784_; 
v___x_5784_ = lean_box(0);
if (lean_obj_tag(v_definition_x3f_5780_) == 1)
{
lean_object* v_val_5785_; lean_object* v___x_5787_; uint8_t v_isShared_5788_; uint8_t v_isSharedCheck_5807_; 
v_val_5785_ = lean_ctor_get(v_definition_x3f_5780_, 0);
v_isSharedCheck_5807_ = !lean_is_exclusive(v_definition_x3f_5780_);
if (v_isSharedCheck_5807_ == 0)
{
v___x_5787_ = v_definition_x3f_5780_;
v_isShared_5788_ = v_isSharedCheck_5807_;
goto v_resetjp_5786_;
}
else
{
lean_inc(v_val_5785_);
lean_dec(v_definition_x3f_5780_);
v___x_5787_ = lean_box(0);
v_isShared_5788_ = v_isSharedCheck_5807_;
goto v_resetjp_5786_;
}
v_resetjp_5786_:
{
lean_object* v___y_5790_; lean_object* v___x_5803_; 
v___x_5803_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_val_5785_);
if (lean_obj_tag(v___x_5803_) == 0)
{
lean_object* v___x_5804_; 
lean_dec(v_snd_5776_);
v___x_5804_ = lean_box(0);
v___y_5790_ = v___x_5804_;
goto v___jp_5789_;
}
else
{
lean_object* v_val_5805_; lean_object* v___x_5806_; 
v_val_5805_ = lean_ctor_get(v___x_5803_, 0);
lean_inc(v_val_5805_);
lean_dec_ref_known(v___x_5803_, 1);
v___x_5806_ = l_Lean_Server_References_ParentDecl_ofDecls_x3f(v_snd_5776_, v_val_5805_);
lean_dec(v_snd_5776_);
v___y_5790_ = v___x_5806_;
goto v___jp_5789_;
}
v___jp_5789_:
{
lean_object* v___x_5791_; lean_object* v___x_5793_; 
v___x_5791_ = l_Lean_Lsp_RefInfo_Location_range(v_val_5785_);
lean_dec(v_val_5785_);
lean_inc(v_fst_5774_);
if (v_isShared_5783_ == 0)
{
lean_ctor_set(v___x_5782_, 1, v___x_5791_);
lean_ctor_set(v___x_5782_, 0, v_fst_5774_);
v___x_5793_ = v___x_5782_;
goto v_reusejp_5792_;
}
else
{
lean_object* v_reuseFailAlloc_5802_; 
v_reuseFailAlloc_5802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5802_, 0, v_fst_5774_);
lean_ctor_set(v_reuseFailAlloc_5802_, 1, v___x_5791_);
v___x_5793_ = v_reuseFailAlloc_5802_;
goto v_reusejp_5792_;
}
v_reusejp_5792_:
{
lean_object* v___x_5794_; lean_object* v___x_5796_; 
lean_inc(v_fst_5775_);
v___x_5794_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5794_, 0, v___x_5793_);
lean_ctor_set(v___x_5794_, 1, v_fst_5775_);
lean_ctor_set(v___x_5794_, 2, v___y_5790_);
if (v_isShared_5788_ == 0)
{
lean_ctor_set(v___x_5787_, 0, v___x_5794_);
v___x_5796_ = v___x_5787_;
goto v_reusejp_5795_;
}
else
{
lean_object* v_reuseFailAlloc_5801_; 
v_reuseFailAlloc_5801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5801_, 0, v___x_5794_);
v___x_5796_ = v_reuseFailAlloc_5801_;
goto v_reusejp_5795_;
}
v_reusejp_5795_:
{
lean_object* v___x_5797_; lean_object* v___x_5799_; 
v___x_5797_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5797_, 0, v___x_5796_);
if (v_isShared_5779_ == 0)
{
lean_ctor_set(v___x_5778_, 1, v___x_5784_);
lean_ctor_set(v___x_5778_, 0, v___x_5797_);
v___x_5799_ = v___x_5778_;
goto v_reusejp_5798_;
}
else
{
lean_object* v_reuseFailAlloc_5800_; 
v_reuseFailAlloc_5800_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5800_, 0, v___x_5797_);
lean_ctor_set(v_reuseFailAlloc_5800_, 1, v___x_5784_);
v___x_5799_ = v_reuseFailAlloc_5800_;
goto v_reusejp_5798_;
}
v_reusejp_5798_:
{
return v___x_5799_;
}
}
}
}
}
}
else
{
lean_object* v___x_5808_; size_t v___x_5809_; size_t v___x_5810_; 
lean_del_object(v___x_5782_);
lean_dec(v_definition_x3f_5780_);
lean_del_object(v___x_5778_);
lean_dec(v_snd_5776_);
v___x_5808_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___closed__0));
v___x_5809_ = ((size_t)1ULL);
v___x_5810_ = lean_usize_add(v_i_5767_, v___x_5809_);
v_i_5767_ = v___x_5810_;
v_b_5768_ = v___x_5808_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___boxed(lean_object* v_as_5816_, lean_object* v_sz_5817_, lean_object* v_i_5818_, lean_object* v_b_5819_){
_start:
{
size_t v_sz_boxed_5820_; size_t v_i_boxed_5821_; lean_object* v_res_5822_; 
v_sz_boxed_5820_ = lean_unbox_usize(v_sz_5817_);
lean_dec(v_sz_5817_);
v_i_boxed_5821_ = lean_unbox_usize(v_i_5818_);
lean_dec(v_i_5818_);
v_res_5822_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0(v_as_5816_, v_sz_boxed_5820_, v_i_boxed_5821_, v_b_5819_);
lean_dec_ref(v_b_5819_);
lean_dec_ref(v_as_5816_);
return v_res_5822_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionOf_x3f(lean_object* v_self_5823_, lean_object* v_ident_5824_){
_start:
{
lean_object* v___x_5825_; lean_object* v___x_5826_; lean_object* v___x_5827_; size_t v_sz_5828_; size_t v___x_5829_; lean_object* v___x_5830_; lean_object* v_fst_5831_; 
v___x_5825_ = l_Lean_Server_References_allRefsFor(v_self_5823_, v_ident_5824_);
v___x_5826_ = lean_box(0);
v___x_5827_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0___closed__0));
v_sz_5828_ = lean_array_size(v___x_5825_);
v___x_5829_ = ((size_t)0ULL);
v___x_5830_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_References_definitionOf_x3f_spec__0(v___x_5825_, v_sz_5828_, v___x_5829_, v___x_5827_);
lean_dec_ref(v___x_5825_);
v_fst_5831_ = lean_ctor_get(v___x_5830_, 0);
lean_inc(v_fst_5831_);
lean_dec_ref(v___x_5830_);
if (lean_obj_tag(v_fst_5831_) == 0)
{
return v___x_5826_;
}
else
{
lean_object* v_val_5832_; 
v_val_5832_ = lean_ctor_get(v_fst_5831_, 0);
lean_inc(v_val_5832_);
lean_dec_ref_known(v_fst_5831_, 1);
return v_val_5832_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(lean_object* v_filterMapIdent_5833_, lean_object* v_a_5834_, lean_object* v_fst_5835_, lean_object* v_init_5836_, lean_object* v_x_5837_){
_start:
{
if (lean_obj_tag(v_x_5837_) == 0)
{
lean_object* v_k_5839_; lean_object* v_v_5840_; lean_object* v_l_5841_; lean_object* v_r_5842_; lean_object* v___x_5843_; 
v_k_5839_ = lean_ctor_get(v_x_5837_, 1);
lean_inc(v_k_5839_);
v_v_5840_ = lean_ctor_get(v_x_5837_, 2);
lean_inc(v_v_5840_);
v_l_5841_ = lean_ctor_get(v_x_5837_, 3);
lean_inc(v_l_5841_);
v_r_5842_ = lean_ctor_get(v_x_5837_, 4);
lean_inc(v_r_5842_);
lean_dec_ref_known(v_x_5837_, 5);
lean_inc_ref(v_fst_5835_);
lean_inc(v_a_5834_);
lean_inc_ref(v_filterMapIdent_5833_);
v___x_5843_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_5833_, v_a_5834_, v_fst_5835_, v_init_5836_, v_l_5841_);
if (lean_obj_tag(v_k_5839_) == 0)
{
lean_object* v_definition_x3f_5844_; 
v_definition_x3f_5844_ = lean_ctor_get(v_v_5840_, 0);
lean_inc(v_definition_x3f_5844_);
lean_dec(v_v_5840_);
if (lean_obj_tag(v_definition_x3f_5844_) == 1)
{
lean_object* v_a_5845_; lean_object* v_identName_5846_; lean_object* v_val_5847_; lean_object* v___x_5848_; lean_object* v___x_5849_; 
v_a_5845_ = lean_ctor_get(v___x_5843_, 0);
lean_inc(v_a_5845_);
lean_dec_ref(v___x_5843_);
v_identName_5846_ = lean_ctor_get(v_k_5839_, 1);
lean_inc_ref(v_identName_5846_);
lean_dec_ref_known(v_k_5839_, 2);
v_val_5847_ = lean_ctor_get(v_definition_x3f_5844_, 0);
lean_inc(v_val_5847_);
lean_dec_ref_known(v_definition_x3f_5844_, 1);
v___x_5848_ = l_String_toName(v_identName_5846_);
lean_inc_ref(v_filterMapIdent_5833_);
v___x_5849_ = lean_apply_1(v_filterMapIdent_5833_, v___x_5848_);
if (lean_obj_tag(v___x_5849_) == 1)
{
lean_object* v_val_5850_; lean_object* v___x_5851_; lean_object* v___x_5852_; lean_object* v___x_5853_; 
v_val_5850_ = lean_ctor_get(v___x_5849_, 0);
lean_inc(v_val_5850_);
lean_dec_ref_known(v___x_5849_, 1);
v___x_5851_ = l_Lean_Lsp_RefInfo_Location_range(v_val_5847_);
lean_dec(v_val_5847_);
lean_inc_ref(v_fst_5835_);
lean_inc(v_a_5834_);
v___x_5852_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5852_, 0, v_a_5834_);
lean_ctor_set(v___x_5852_, 1, v_fst_5835_);
lean_ctor_set(v___x_5852_, 2, v_val_5850_);
lean_ctor_set(v___x_5852_, 3, v___x_5851_);
v___x_5853_ = lean_array_push(v_a_5845_, v___x_5852_);
v_init_5836_ = v___x_5853_;
v_x_5837_ = v_r_5842_;
goto _start;
}
else
{
lean_dec(v___x_5849_);
lean_dec(v_val_5847_);
v_init_5836_ = v_a_5845_;
v_x_5837_ = v_r_5842_;
goto _start;
}
}
else
{
lean_object* v_a_5856_; 
lean_dec_ref_known(v_k_5839_, 2);
lean_dec(v_definition_x3f_5844_);
v_a_5856_ = lean_ctor_get(v___x_5843_, 0);
lean_inc(v_a_5856_);
lean_dec_ref(v___x_5843_);
v_init_5836_ = v_a_5856_;
v_x_5837_ = v_r_5842_;
goto _start;
}
}
else
{
lean_object* v_a_5858_; 
lean_dec(v_v_5840_);
lean_dec(v_k_5839_);
v_a_5858_ = lean_ctor_get(v___x_5843_, 0);
lean_inc(v_a_5858_);
lean_dec_ref(v___x_5843_);
v_init_5836_ = v_a_5858_;
v_x_5837_ = v_r_5842_;
goto _start;
}
}
else
{
lean_object* v___x_5860_; 
lean_dec_ref(v_fst_5835_);
lean_dec(v_a_5834_);
lean_dec_ref(v_filterMapIdent_5833_);
v___x_5860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5860_, 0, v_init_5836_);
return v___x_5860_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg___boxed(lean_object* v_filterMapIdent_5861_, lean_object* v_a_5862_, lean_object* v_fst_5863_, lean_object* v_init_5864_, lean_object* v_x_5865_, lean_object* v___y_5866_){
_start:
{
lean_object* v_res_5867_; 
v_res_5867_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_5861_, v_a_5862_, v_fst_5863_, v_init_5864_, v_x_5865_);
return v_res_5867_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(lean_object* v_filterMapIdent_5868_, lean_object* v_cancelTk_x3f_5869_, lean_object* v_init_5870_, lean_object* v_x_5871_){
_start:
{
lean_object* v_d_5874_; 
if (lean_obj_tag(v_x_5871_) == 0)
{
lean_object* v_k_5876_; lean_object* v_v_5877_; lean_object* v_l_5878_; lean_object* v_r_5879_; lean_object* v___x_5880_; lean_object* v_val_5882_; lean_object* v___x_5885_; 
v_k_5876_ = lean_ctor_get(v_x_5871_, 1);
lean_inc(v_k_5876_);
v_v_5877_ = lean_ctor_get(v_x_5871_, 2);
lean_inc(v_v_5877_);
v_l_5878_ = lean_ctor_get(v_x_5871_, 3);
lean_inc(v_l_5878_);
v_r_5879_ = lean_ctor_get(v_x_5871_, 4);
lean_inc(v_r_5879_);
lean_dec_ref_known(v_x_5871_, 5);
v___x_5880_ = lean_box(0);
lean_inc(v_cancelTk_x3f_5869_);
lean_inc_ref(v_filterMapIdent_5868_);
v___x_5885_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_5868_, v_cancelTk_x3f_5869_, v_init_5870_, v_l_5878_);
if (lean_obj_tag(v___x_5885_) == 0)
{
lean_object* v_a_5886_; 
lean_dec(v_r_5879_);
lean_dec(v_v_5877_);
lean_dec(v_k_5876_);
lean_dec(v_cancelTk_x3f_5869_);
lean_dec_ref(v_filterMapIdent_5868_);
v_a_5886_ = lean_ctor_get(v___x_5885_, 0);
lean_inc(v_a_5886_);
lean_dec_ref_known(v___x_5885_, 1);
v_d_5874_ = v_a_5886_;
goto v___jp_5873_;
}
else
{
lean_object* v_snd_5887_; lean_object* v_a_5888_; lean_object* v_fst_5889_; lean_object* v_fst_5890_; lean_object* v_snd_5891_; lean_object* v___x_5893_; uint8_t v_isShared_5894_; uint8_t v_isSharedCheck_5911_; 
v_snd_5887_ = lean_ctor_get(v_v_5877_, 1);
lean_inc(v_snd_5887_);
v_a_5888_ = lean_ctor_get(v___x_5885_, 0);
lean_inc(v_a_5888_);
lean_dec_ref_known(v___x_5885_, 1);
v_fst_5889_ = lean_ctor_get(v_v_5877_, 0);
lean_inc(v_fst_5889_);
lean_dec(v_v_5877_);
v_fst_5890_ = lean_ctor_get(v_snd_5887_, 0);
lean_inc(v_fst_5890_);
lean_dec(v_snd_5887_);
v_snd_5891_ = lean_ctor_get(v_a_5888_, 1);
v_isSharedCheck_5911_ = !lean_is_exclusive(v_a_5888_);
if (v_isSharedCheck_5911_ == 0)
{
lean_object* v_unused_5912_; 
v_unused_5912_ = lean_ctor_get(v_a_5888_, 0);
lean_dec(v_unused_5912_);
v___x_5893_ = v_a_5888_;
v_isShared_5894_ = v_isSharedCheck_5911_;
goto v_resetjp_5892_;
}
else
{
lean_inc(v_snd_5891_);
lean_dec(v_a_5888_);
v___x_5893_ = lean_box(0);
v_isShared_5894_ = v_isSharedCheck_5911_;
goto v_resetjp_5892_;
}
v_resetjp_5892_:
{
if (lean_obj_tag(v_cancelTk_x3f_5869_) == 1)
{
lean_object* v_val_5898_; uint8_t v___x_5899_; 
v_val_5898_ = lean_ctor_get(v_cancelTk_x3f_5869_, 0);
v___x_5899_ = l_IO_CancelToken_isSet(v_val_5898_);
if (v___x_5899_ == 0)
{
lean_del_object(v___x_5893_);
goto v___jp_5895_;
}
else
{
lean_object* v___x_5901_; uint8_t v_isShared_5902_; uint8_t v_isSharedCheck_5909_; 
lean_dec(v_fst_5890_);
lean_dec(v_fst_5889_);
lean_dec(v_r_5879_);
lean_dec(v_k_5876_);
lean_dec_ref(v_filterMapIdent_5868_);
v_isSharedCheck_5909_ = !lean_is_exclusive(v_cancelTk_x3f_5869_);
if (v_isSharedCheck_5909_ == 0)
{
lean_object* v_unused_5910_; 
v_unused_5910_ = lean_ctor_get(v_cancelTk_x3f_5869_, 0);
lean_dec(v_unused_5910_);
v___x_5901_ = v_cancelTk_x3f_5869_;
v_isShared_5902_ = v_isSharedCheck_5909_;
goto v_resetjp_5900_;
}
else
{
lean_dec(v_cancelTk_x3f_5869_);
v___x_5901_ = lean_box(0);
v_isShared_5902_ = v_isSharedCheck_5909_;
goto v_resetjp_5900_;
}
v_resetjp_5900_:
{
lean_object* v___x_5904_; 
lean_inc(v_snd_5891_);
if (v_isShared_5902_ == 0)
{
lean_ctor_set(v___x_5901_, 0, v_snd_5891_);
v___x_5904_ = v___x_5901_;
goto v_reusejp_5903_;
}
else
{
lean_object* v_reuseFailAlloc_5908_; 
v_reuseFailAlloc_5908_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5908_, 0, v_snd_5891_);
v___x_5904_ = v_reuseFailAlloc_5908_;
goto v_reusejp_5903_;
}
v_reusejp_5903_:
{
lean_object* v___x_5906_; 
if (v_isShared_5894_ == 0)
{
lean_ctor_set(v___x_5893_, 0, v___x_5904_);
v___x_5906_ = v___x_5893_;
goto v_reusejp_5905_;
}
else
{
lean_object* v_reuseFailAlloc_5907_; 
v_reuseFailAlloc_5907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5907_, 0, v___x_5904_);
lean_ctor_set(v_reuseFailAlloc_5907_, 1, v_snd_5891_);
v___x_5906_ = v_reuseFailAlloc_5907_;
goto v_reusejp_5905_;
}
v_reusejp_5905_:
{
v_d_5874_ = v___x_5906_;
goto v___jp_5873_;
}
}
}
}
}
else
{
lean_del_object(v___x_5893_);
goto v___jp_5895_;
}
v___jp_5895_:
{
lean_object* v___x_5896_; lean_object* v_a_5897_; 
lean_inc_ref(v_filterMapIdent_5868_);
v___x_5896_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_5868_, v_k_5876_, v_fst_5889_, v_snd_5891_, v_fst_5890_);
v_a_5897_ = lean_ctor_get(v___x_5896_, 0);
lean_inc(v_a_5897_);
lean_dec_ref(v___x_5896_);
v_val_5882_ = v_a_5897_;
goto v___jp_5881_;
}
}
}
v___jp_5881_:
{
lean_object* v___x_5883_; 
v___x_5883_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5883_, 0, v___x_5880_);
lean_ctor_set(v___x_5883_, 1, v_val_5882_);
v_init_5870_ = v___x_5883_;
v_x_5871_ = v_r_5879_;
goto _start;
}
}
else
{
lean_object* v___x_5913_; 
lean_dec(v_cancelTk_x3f_5869_);
lean_dec_ref(v_filterMapIdent_5868_);
v___x_5913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5913_, 0, v_init_5870_);
return v___x_5913_;
}
v___jp_5873_:
{
lean_object* v___x_5875_; 
v___x_5875_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5875_, 0, v_d_5874_);
return v___x_5875_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg___boxed(lean_object* v_filterMapIdent_5914_, lean_object* v_cancelTk_x3f_5915_, lean_object* v_init_5916_, lean_object* v_x_5917_, lean_object* v___y_5918_){
_start:
{
lean_object* v_res_5919_; 
v_res_5919_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_5914_, v_cancelTk_x3f_5915_, v_init_5916_, v_x_5917_);
return v_res_5919_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___redArg(lean_object* v_self_5925_, lean_object* v_filterMapIdent_5926_, lean_object* v_cancelTk_x3f_5927_){
_start:
{
lean_object* v_val_5930_; lean_object* v___x_5934_; lean_object* v___x_5935_; lean_object* v___x_5936_; lean_object* v_a_5937_; 
v___x_5934_ = l_Lean_Server_References_allRefs(v_self_5925_);
v___x_5935_ = ((lean_object*)(l_Lean_Server_References_definitionsMatching___redArg___closed__1));
v___x_5936_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_5926_, v_cancelTk_x3f_5927_, v___x_5935_, v___x_5934_);
v_a_5937_ = lean_ctor_get(v___x_5936_, 0);
lean_inc(v_a_5937_);
lean_dec_ref(v___x_5936_);
v_val_5930_ = v_a_5937_;
goto v___jp_5929_;
v___jp_5929_:
{
lean_object* v_fst_5931_; 
v_fst_5931_ = lean_ctor_get(v_val_5930_, 0);
if (lean_obj_tag(v_fst_5931_) == 0)
{
lean_object* v_snd_5932_; 
v_snd_5932_ = lean_ctor_get(v_val_5930_, 1);
lean_inc(v_snd_5932_);
lean_dec_ref(v_val_5930_);
return v_snd_5932_;
}
else
{
lean_object* v_val_5933_; 
lean_inc_ref(v_fst_5931_);
lean_dec_ref(v_val_5930_);
v_val_5933_ = lean_ctor_get(v_fst_5931_, 0);
lean_inc(v_val_5933_);
lean_dec_ref_known(v_fst_5931_, 1);
return v_val_5933_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___redArg___boxed(lean_object* v_self_5938_, lean_object* v_filterMapIdent_5939_, lean_object* v_cancelTk_x3f_5940_, lean_object* v_a_5941_){
_start:
{
lean_object* v_res_5942_; 
v_res_5942_ = l_Lean_Server_References_definitionsMatching___redArg(v_self_5938_, v_filterMapIdent_5939_, v_cancelTk_x3f_5940_);
return v_res_5942_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching(lean_object* v_00_u03b1_5943_, lean_object* v_self_5944_, lean_object* v_filterMapIdent_5945_, lean_object* v_cancelTk_x3f_5946_){
_start:
{
lean_object* v___x_5948_; 
v___x_5948_ = l_Lean_Server_References_definitionsMatching___redArg(v_self_5944_, v_filterMapIdent_5945_, v_cancelTk_x3f_5946_);
return v___x_5948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_definitionsMatching___boxed(lean_object* v_00_u03b1_5949_, lean_object* v_self_5950_, lean_object* v_filterMapIdent_5951_, lean_object* v_cancelTk_x3f_5952_, lean_object* v_a_5953_){
_start:
{
lean_object* v_res_5954_; 
v_res_5954_ = l_Lean_Server_References_definitionsMatching(v_00_u03b1_5949_, v_self_5950_, v_filterMapIdent_5951_, v_cancelTk_x3f_5952_);
return v_res_5954_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0(lean_object* v_00_u03b1_5955_, lean_object* v_filterMapIdent_5956_, lean_object* v_a_5957_, lean_object* v_fst_5958_, lean_object* v_init_5959_, lean_object* v_x_5960_){
_start:
{
lean_object* v___x_5962_; 
v___x_5962_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___redArg(v_filterMapIdent_5956_, v_a_5957_, v_fst_5958_, v_init_5959_, v_x_5960_);
return v___x_5962_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0___boxed(lean_object* v_00_u03b1_5963_, lean_object* v_filterMapIdent_5964_, lean_object* v_a_5965_, lean_object* v_fst_5966_, lean_object* v_init_5967_, lean_object* v_x_5968_, lean_object* v___y_5969_){
_start:
{
lean_object* v_res_5970_; 
v_res_5970_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__0(v_00_u03b1_5963_, v_filterMapIdent_5964_, v_a_5965_, v_fst_5966_, v_init_5967_, v_x_5968_);
return v_res_5970_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1(lean_object* v_00_u03b1_5971_, lean_object* v_filterMapIdent_5972_, lean_object* v_cancelTk_x3f_5973_, lean_object* v_init_5974_, lean_object* v_x_5975_){
_start:
{
lean_object* v___x_5977_; 
v___x_5977_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___redArg(v_filterMapIdent_5972_, v_cancelTk_x3f_5973_, v_init_5974_, v_x_5975_);
return v___x_5977_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1___boxed(lean_object* v_00_u03b1_5978_, lean_object* v_filterMapIdent_5979_, lean_object* v_cancelTk_x3f_5980_, lean_object* v_init_5981_, lean_object* v_x_5982_, lean_object* v___y_5983_){
_start:
{
lean_object* v_res_5984_; 
v_res_5984_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_definitionsMatching_spec__1(v_00_u03b1_5978_, v_filterMapIdent_5979_, v_cancelTk_x3f_5980_, v_init_5981_, v_x_5982_);
return v_res_5984_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Server_References_importedBy_spec__0(lean_object* v_msg_5985_){
_start:
{
lean_object* v___x_5986_; lean_object* v___x_5987_; 
v___x_5986_ = ((lean_object*)(l_Lean_Server_instInhabitedModuleImport_default));
v___x_5987_ = lean_panic_fn_borrowed(v___x_5986_, v_msg_5985_);
return v___x_5987_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3(void){
_start:
{
lean_object* v___x_5991_; lean_object* v___x_5992_; lean_object* v___x_5993_; lean_object* v___x_5994_; lean_object* v___x_5995_; lean_object* v___x_5996_; 
v___x_5991_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__2));
v___x_5992_ = lean_unsigned_to_nat(14u);
v___x_5993_ = lean_unsigned_to_nat(22u);
v___x_5994_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__1));
v___x_5995_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__0));
v___x_5996_ = l_mkPanicMessageWithDecl(v___x_5995_, v___x_5994_, v___x_5993_, v___x_5992_, v___x_5991_);
return v___x_5996_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(lean_object* v_requestedMod_5997_, lean_object* v_init_5998_, lean_object* v_x_5999_){
_start:
{
if (lean_obj_tag(v_x_5999_) == 0)
{
lean_object* v_k_6000_; lean_object* v_v_6001_; lean_object* v_l_6002_; lean_object* v_r_6003_; lean_object* v___x_6004_; lean_object* v_a_6005_; lean_object* v_fst_6006_; lean_object* v_snd_6007_; lean_object* v___y_6009_; lean_object* v_index_6024_; lean_object* v___x_6025_; 
v_k_6000_ = lean_ctor_get(v_x_5999_, 1);
v_v_6001_ = lean_ctor_get(v_x_5999_, 2);
v_l_6002_ = lean_ctor_get(v_x_5999_, 3);
v_r_6003_ = lean_ctor_get(v_x_5999_, 4);
v___x_6004_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(v_requestedMod_5997_, v_init_5998_, v_l_6002_);
v_a_6005_ = lean_ctor_get(v___x_6004_, 0);
lean_inc(v_a_6005_);
lean_dec_ref(v___x_6004_);
v_fst_6006_ = lean_ctor_get(v_v_6001_, 0);
v_snd_6007_ = lean_ctor_get(v_v_6001_, 1);
v_index_6024_ = lean_ctor_get(v_snd_6007_, 1);
v___x_6025_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Server_References_updateWorkerSetupInfo_spec__0___redArg(v_index_6024_, v_requestedMod_5997_);
if (lean_obj_tag(v___x_6025_) == 1)
{
lean_object* v_val_6026_; lean_object* v___x_6027_; 
v_val_6026_ = lean_ctor_get(v___x_6025_, 0);
lean_inc(v_val_6026_);
lean_dec_ref_known(v___x_6025_, 1);
v___x_6027_ = l_Lean_Server_ModuleImport_collapseIdenticalImports_x3f(v_val_6026_);
lean_dec(v_val_6026_);
if (lean_obj_tag(v___x_6027_) == 0)
{
lean_object* v___x_6028_; lean_object* v___x_6029_; 
v___x_6028_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___closed__3);
v___x_6029_ = l_panic___at___00Lean_Server_References_importedBy_spec__0(v___x_6028_);
v___y_6009_ = v___x_6029_;
goto v___jp_6008_;
}
else
{
lean_object* v_val_6030_; 
v_val_6030_ = lean_ctor_get(v___x_6027_, 0);
lean_inc(v_val_6030_);
lean_dec_ref_known(v___x_6027_, 1);
v___y_6009_ = v_val_6030_;
goto v___jp_6008_;
}
}
else
{
lean_dec(v___x_6025_);
v_init_5998_ = v_a_6005_;
v_x_5999_ = v_r_6003_;
goto _start;
}
v___jp_6008_:
{
uint8_t v_isAll_6010_; uint8_t v_isPrivate_6011_; uint8_t v_metaKind_6012_; lean_object* v___x_6014_; uint8_t v_isShared_6015_; uint8_t v_isSharedCheck_6021_; 
v_isAll_6010_ = lean_ctor_get_uint8(v___y_6009_, sizeof(void*)*2);
v_isPrivate_6011_ = lean_ctor_get_uint8(v___y_6009_, sizeof(void*)*2 + 1);
v_metaKind_6012_ = lean_ctor_get_uint8(v___y_6009_, sizeof(void*)*2 + 2);
v_isSharedCheck_6021_ = !lean_is_exclusive(v___y_6009_);
if (v_isSharedCheck_6021_ == 0)
{
lean_object* v_unused_6022_; lean_object* v_unused_6023_; 
v_unused_6022_ = lean_ctor_get(v___y_6009_, 1);
lean_dec(v_unused_6022_);
v_unused_6023_ = lean_ctor_get(v___y_6009_, 0);
lean_dec(v_unused_6023_);
v___x_6014_ = v___y_6009_;
v_isShared_6015_ = v_isSharedCheck_6021_;
goto v_resetjp_6013_;
}
else
{
lean_dec(v___y_6009_);
v___x_6014_ = lean_box(0);
v_isShared_6015_ = v_isSharedCheck_6021_;
goto v_resetjp_6013_;
}
v_resetjp_6013_:
{
lean_object* v___x_6017_; 
lean_inc(v_fst_6006_);
lean_inc(v_k_6000_);
if (v_isShared_6015_ == 0)
{
lean_ctor_set(v___x_6014_, 1, v_fst_6006_);
lean_ctor_set(v___x_6014_, 0, v_k_6000_);
v___x_6017_ = v___x_6014_;
goto v_reusejp_6016_;
}
else
{
lean_object* v_reuseFailAlloc_6020_; 
v_reuseFailAlloc_6020_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_6020_, 0, v_k_6000_);
lean_ctor_set(v_reuseFailAlloc_6020_, 1, v_fst_6006_);
lean_ctor_set_uint8(v_reuseFailAlloc_6020_, sizeof(void*)*2, v_isAll_6010_);
lean_ctor_set_uint8(v_reuseFailAlloc_6020_, sizeof(void*)*2 + 1, v_isPrivate_6011_);
lean_ctor_set_uint8(v_reuseFailAlloc_6020_, sizeof(void*)*2 + 2, v_metaKind_6012_);
v___x_6017_ = v_reuseFailAlloc_6020_;
goto v_reusejp_6016_;
}
v_reusejp_6016_:
{
lean_object* v___x_6018_; 
v___x_6018_ = lean_array_push(v_a_6005_, v___x_6017_);
v_init_5998_ = v___x_6018_;
v_x_5999_ = v_r_6003_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_6032_; 
v___x_6032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6032_, 0, v_init_5998_);
return v___x_6032_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1___boxed(lean_object* v_requestedMod_6033_, lean_object* v_init_6034_, lean_object* v_x_6035_){
_start:
{
lean_object* v_res_6036_; 
v_res_6036_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(v_requestedMod_6033_, v_init_6034_, v_x_6035_);
lean_dec(v_x_6035_);
lean_dec(v_requestedMod_6033_);
return v_res_6036_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_importedBy(lean_object* v_self_6037_, lean_object* v_requestedMod_6038_){
_start:
{
lean_object* v_result_6039_; lean_object* v___x_6040_; lean_object* v___x_6041_; lean_object* v_a_6042_; 
v_result_6039_ = ((lean_object*)(l_Lean_Server_instEmptyCollectionDirectImports___closed__0));
v___x_6040_ = l_Lean_Server_References_allDirectImports(v_self_6037_);
v___x_6041_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_References_importedBy_spec__1(v_requestedMod_6038_, v_result_6039_, v___x_6040_);
lean_dec(v___x_6040_);
v_a_6042_ = lean_ctor_get(v___x_6041_, 0);
lean_inc(v_a_6042_);
lean_dec_ref(v___x_6041_);
return v_a_6042_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_References_importedBy___boxed(lean_object* v_self_6043_, lean_object* v_requestedMod_6044_){
_start:
{
lean_object* v_res_6045_; 
v_res_6045_ = l_Lean_Server_References_importedBy(v_self_6043_, v_requestedMod_6044_);
lean_dec(v_requestedMod_6044_);
return v_res_6045_;
}
}
lean_object* runtime_initialize_Lean_Data_Lsp_Internal(uint8_t builtin);
lean_object* runtime_initialize_Lean_Server_Ilean(uint8_t builtin);
lean_object* runtime_initialize_Lean_Server_Utils(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Import(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Server_References(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_Lsp_Internal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Ilean(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Utils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Import(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Server_References(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_Lsp_Internal(uint8_t builtin);
lean_object* initialize_Lean_Server_Ilean(uint8_t builtin);
lean_object* initialize_Lean_Server_Utils(uint8_t builtin);
lean_object* initialize_Lean_Elab_Import(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Server_References(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_Lsp_Internal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Server_Ilean(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Server_Utils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Import(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_References(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Server_References(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Server_References(builtin);
}
#ifdef __cplusplus
}
#endif
