# Writes the base file of the reference index of the language server for the core library
# directory, `LIB_DIR/lean-index/core.db`, from the module artifacts (`.ilean` files) in `LIB_DIR`.
# Skips the work if the list of artifacts did not change and the base file is newer than all of them.
#
# Arguments: `LEAN` (the `lean` executable), `LIB_DIR` (`lib/lean` of the build), `SOURCE_DIR` (the
# `src` directory), and `LIST_FILE` (where to write the list of artifacts).
file(GLOB_RECURSE found LIST_DIRECTORIES false "${LIB_DIR}/*.ilean")
# The build does not delete the artifacts of a module that it no longer has, so only the artifacts
# with a source file count. Lake has its sources in `lake/`.
set(artifacts "")
foreach(artifact IN LISTS found)
  file(RELATIVE_PATH rel "${LIB_DIR}" "${artifact}")
  string(REGEX REPLACE "\\.ilean$" ".lean" source "${rel}")
  if(EXISTS "${SOURCE_DIR}/${source}" OR EXISTS "${SOURCE_DIR}/lake/${source}")
    list(APPEND artifacts "${artifact}")
  endif()
endforeach()
list(JOIN artifacts "\n" content)
set(content "${content}\n")
set(out "${LIB_DIR}/lean-index/core.db")
set(stale FALSE)
if(NOT EXISTS "${out}" OR NOT EXISTS "${LIST_FILE}")
  set(stale TRUE)
else()
  file(READ "${LIST_FILE}" previous)
  if(NOT previous STREQUAL content)
    set(stale TRUE)
  else()
    foreach(artifact IN LISTS artifacts)
      if(NOT "${out}" IS_NEWER_THAN "${artifact}")
        set(stale TRUE)
        break()
      endif()
    endforeach()
  endif()
endif()
if(stale)
  file(WRITE "${LIST_FILE}" "${content}")
  file(MAKE_DIRECTORY "${LIB_DIR}/lean-index")
  execute_process(COMMAND "${LEAN}" --ilean-index "${out}" "${LIST_FILE}" RESULT_VARIABLE result)
  if(NOT result EQUAL 0)
    # The next build tries again, also if the old base file is newer than all artifacts.
    file(REMOVE "${LIST_FILE}")
    message(FATAL_ERROR "writing ${out} failed")
  endif()
endif()
