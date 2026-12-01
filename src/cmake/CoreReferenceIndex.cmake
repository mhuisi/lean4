# Writes the base file of the reference index of the language server for the core library
# directory, `LIB_DIR/lean-index/core.db`, from all module artifacts (`.ilean` files) in `LIB_DIR`.
# Skips the work if the base file is newer than all artifacts.
#
# Arguments: `LEAN` (the `lean` executable), `LIB_DIR` (`lib/lean` of the build), and `LIST_FILE`
# (where to write the list of artifacts).
file(GLOB_RECURSE artifacts LIST_DIRECTORIES false "${LIB_DIR}/*.ilean")
set(out "${LIB_DIR}/lean-index/core.db")
set(stale FALSE)
if(NOT EXISTS "${out}")
  set(stale TRUE)
else()
  foreach(artifact IN LISTS artifacts)
    if(NOT "${out}" IS_NEWER_THAN "${artifact}")
      set(stale TRUE)
      break()
    endif()
  endforeach()
endif()
if(stale)
  list(JOIN artifacts "\n" content)
  file(WRITE "${LIST_FILE}" "${content}\n")
  file(MAKE_DIRECTORY "${LIB_DIR}/lean-index")
  execute_process(COMMAND "${LEAN}" --ilean-index "${out}" "${LIST_FILE}" RESULT_VARIABLE result)
  if(NOT result EQUAL 0)
    message(FATAL_ERROR "writing ${out} failed")
  endif()
endif()
