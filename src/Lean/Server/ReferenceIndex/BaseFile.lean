/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Indexer
import Init.Data.ToString.Macro
import Init.Data.String.Legacy
import Init.While

public section

/-!
# Base files

`lean --ilean-index <out> <list file>` writes a base file of the reference index from the module
artifacts in the list file. The release build writes `lib/lean/lean-index/core.db` for the core
library directory; the CI of a package or the admin of a cloud setup writes base files for other
library directories in the same way.

The indexer and the schema belong to the toolchain, so callers do not need to know SQLite.
-/

namespace Lean.Server.ReferenceIndex
open Lean.SQLite

/--
Writes a base file to `out` from the module artifacts at `artifacts`, in the first-build mode of
the indexer. Writes a temporary file and then replaces `out`, so that readers of an old base file
keep a consistent view. Fails if an artifact cannot be read.

If several artifacts hold the same module, the first one counts, as the first library directory on
the search path does for the language server. `log` gets the others.
-/
def writeBaseFile
    (out : System.FilePath) (artifacts : Array System.FilePath)
    (log : String → IO Unit := fun _ => pure ()) (batchSize : Nat := 500)
    : IO Unit := do
  let tmp := out.addExtension s!"tmp.{← IO.Process.getPID}"
  removeTmp tmp
  -- The sorter that builds the lookup indexes writes large temporary files.
  if let some dir := out.parent then
    setTempDirectory (if dir.toString.isEmpty then "." else dir.toString)
  try
    let db ← Connection.open tmp
    -- The file is private until the rename. Defensive mode refuses `journal_mode = OFF`.
    db.exec "PRAGMA synchronous = OFF"
    createSchema db .base
    let ix ← Indexer.new db .base
    let mut seen : Std.HashMap Name System.FilePath := {}
    for chunk in (List.range ((artifacts.size + batchSize - 1) / batchSize)).toArray do
      let batch := artifacts.extract (chunk * batchSize) ((chunk + 1) * batchSize)
      let mut ileans := #[]
      for path in batch do
        let r ←
          try
            Ilean.read path
          catch e =>
            throw <| .userError s!"cannot read {path}: {e}"
        match r with
        | .ok (header, ilean) =>
          if let some first := seen[ilean.module]? then
            log s!"skipping {path}: {first} already holds the module {ilean.module}"
            continue
          seen := seen.insert ilean.module path
          ileans := ileans.push (header, ilean)
        | .error e => throw <| .userError s!"cannot read {path}: {e}"
      ix.withBatch do
        for (header, ilean) in ileans do
          ix.writeModule ilean (some header.contentHash)
    ix.finishFirstBuild
    db.exec "PRAGMA journal_mode = DELETE"
    db.close
    IO.FS.replaceFile tmp out
  catch e =>
    removeTmp tmp
    throw e
where
  removeTmp (tmp : System.FilePath) : IO Unit := do
    for p in [tmp.toString, tmp.toString ++ "-journal"] do
      try IO.FS.removeFile p catch _ => pure ()

/--
Writes a base file to `out` from the module artifacts listed in `listFile`, one path per line.
-/
def writeBaseFileFromList
    (out listFile : System.FilePath) (log : String → IO Unit := fun _ => pure ())
    : IO Unit := do
  let lines := (← IO.FS.readFile listFile).splitOn "\n"
  let artifacts := lines.filter (!·.isEmpty) |>.map System.FilePath.mk |>.toArray
  writeBaseFile out artifacts log

end Lean.Server.ReferenceIndex
