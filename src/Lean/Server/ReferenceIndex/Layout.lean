/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Schema
public import Lean.Server.Storage.WorkspaceState
import Init.Data.BitVec.Basic
import Init.Data.ToString.Macro
import Init.Data.String.Search
import Init.Data.String.TakeDrop

/-!
# Layout of the reference index on disk

- A base file is `lean-index/core.db` in its library directory.
- The index directory of a workspace is `.lake/lean-index/`
  (`Lean.Server.Storage.WorkspaceSession`). It holds one delta for each toolchain, `core-<key>.db`,
  with the locks `users-<key>.lock` and `indexer-<key>.lock`, and the live directories of the
  running servers.
- The live layer of a server is `core.db` in its live directory.
-/

namespace Lean.Server.ReferenceIndex
open System

/-- The name of the index directory below `.lake`, and of the directory of base files. -/
public def indexDirName : String := "lean-index"

/-- The base file of the library directory `dir`. -/
public def baseFileOf (dir : FilePath) : FilePath := dir / indexDirName / "core.db"

/--
The key of the delta of a toolchain: the index format version and a hash of the sysroot path. The
sysroot path stays the same for a development build and differs between installed toolchains.
-/
public def deltaKey (sysroot : FilePath) : String :=
  s!"v{formatVersion}-{(hash sysroot.normalize.toString).toBitVec.toHex}"

/-- The delta of the key `key` in the index directory `dir`. -/
public def deltaFileOfKey (dir : FilePath) (key : String) : FilePath := dir / s!"core-{key}.db"

/--
The delta of the toolchain at `sysroot` in the index directory `dir`. A file worker finds it from
the directory of its live layer, which is in `dir`.
-/
public def deltaFileIn (dir sysroot : FilePath) : FilePath := deltaFileOfKey dir (deltaKey sysroot)

/-- The lock of the one watchdog that writes the delta of `key` in `dir`. -/
public def indexerLockOf (dir : FilePath) (key : String) : FilePath := dir / s!"indexer-{key}.lock"

/-- The live layer in the live directory `liveDir`. -/
public def liveFileIn (liveDir : FilePath) : FilePath := liveDir / "core.db"

/-- The keys of the deltas in the index directory `dir`. -/
public def deltaKeysIn (dir : FilePath) : IO (Array String) := do
  return (← dir.readDir).filterMap fun e => do
    return (← (← e.fileName.dropPrefix? "core-").dropSuffix? ".db").toString

end Lean.Server.ReferenceIndex
