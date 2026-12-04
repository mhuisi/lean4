/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Indexer
public import Lean.Server.ReferenceIndex.Reader
public import Lean.Server.ReferenceIndex.Layout
public import Lean.Server.Storage.WorkLoop
public import Lean.Server.ReferenceIndex.Artifacts
import Lean.Util.Path
import Std.Data.Iterators.Producers.Range
import Std.Data.Iterators.Combinators.StepSize
import Init.Data.ToString.Macro
import Init.Data.String.Search
import Init.Data.String.TakeDrop
import Init.Data.String.Length
import Init.Data.String.Legacy
import Init.Data.Range
import Init.While

/-!
# Maintenance of the delta and the live layer

The watchdog of a language server owns an `IndexSession`: its index directory, its delta, its live
layer and its locks, in the workspace state of `Lean.Server.Storage.WorkspaceSession`.

- In a Lake workspace that the server can write, the index directory is `.lake/lean-index/` in the
  workspace. It holds one delta for each toolchain, and one live directory for each running server.
- Otherwise, the server uses a temporary delta in a session directory below the cache directory of
  the user (`lean/lean-index/session-<id>/`), and deletes it at exit.

Each watchdog holds the users lock of the delta of its toolchain. A watchdog deletes the delta of
another toolchain when no watchdog holds its users lock. The lock `indexer-<key>.lock` is held by
the one watchdog that writes the delta; the other watchdogs only read it and wait for the lock in a
dedicated thread.

The `Maintainer` is a work loop (`Lean.Server.Storage.WorkLoop`) over the module artifacts of the
search path, which `Lean.Server.ReferenceIndex.Artifacts` records in the delta. While it
holds the indexer lock, it runs a full stat scan, and afterwards handles the artifacts that
file-watcher events name. The delta holds a module only if its artifact differs from the base file of
its library directory, or if the directory has no base file.
-/

namespace Lean.Server.ReferenceIndex
open Lean.SQLite Lean.Server.Storage System

/-- The files and locks of the reference index of one watchdog. -/
public structure IndexSession where
  /-- `.lake/lean-index/` of the workspace, or the session directory of a temporary delta. -/
  dir : FilePath
  /-- The workspace root, to store the paths of library directories inside it relatively. -/
  workspaceRoot? : Option FilePath
  key : String
  delta : FilePath
  liveDir : FilePath
  live : FilePath
  /-- The session directory of a temporary delta, which the watchdog deletes at exit. -/
  sessionDir? : Option FilePath
  workspace : WorkspaceSession

/--
Starts the index session of a watchdog that runs in `cwd` with the toolchain at `sysroot`. Creates
the live directory and the live layer, and deletes the files of crashed sessions and of unused
toolchains. `sessionsRoot?` overrides the root of session directories, for tests.
-/
public def IndexSession.start (cwd sysroot : FilePath) (sessionsRoot? : Option FilePath := none)
    : IO IndexSession := do
  let key := deltaKey sysroot
  let ws ←
    WorkspaceSession.start cwd {
      name := indexDirName
      key
      sessionsRoot?
      cleanup := fun dir => do
        cleanupUnusedKeys dir key (← deltaKeysIn dir) fun other => do
          removeDatabase (deltaFileOfKey dir other)
          removeFileIfExists (indexerLockOf dir other)
    }
  let live := liveFileIn ws.privateDir
  let db ← Connection.open live
  configureMutable db .live (cacheKiB := 512)
  createSchema db .live
  db.close
  return {
    dir := ws.dir
    workspaceRoot? := ws.workspaceRoot?
    key
    delta := deltaFileIn ws.dir sysroot
    liveDir := ws.privateDir
    live
    sessionDir? := ws.sessionDir?
    workspace := ws
  }

/-- Deletes the live directory, and the session directory of a temporary delta. -/
public def IndexSession.stop (s : IndexSession) : BaseIO Unit := s.workspace.stop

/-- Progress of the first build of the delta. -/
public structure Progress where
  done : Nat
  total : Nat

/-- Commands for the maintainer task. -/
public inductive Command where
  | artifactsChanged (paths : Array FilePath)
  | basesChanged (paths : Array FilePath)
  | prioritize (modules : Array Name)
  | fullScan
deriving Inhabited

/-- Configuration of the maintainer. -/
public structure MaintainerConfig where
  session : IndexSession
  /-- The library directories in search-path order. -/
  libDirs : Array FilePath
  log : String → IO Unit
  /-- Called when the first build of the delta progresses, and with `none` at its end. -/
  onProgress : Option Progress → IO Unit
  /-- The number of modules in one write transaction. -/
  batchSize : Nat := 200

/-- The maintainer of the delta. Its task writes the delta while this watchdog holds the lock. -/
public structure Maintainer where
  cfg : MaintainerConfig
  libDirs : Array LibDir
  loop : WorkLoop Command
  /-- Resolved once this watchdog holds the indexer lock and its loop starts. -/
  indexing : IO.Promise Unit

/-- An artifact that the indexer must copy into the delta. -/
structure WorkItem where
  dirId : Int64
  path : FilePath

/-- An open base file, for its content hashes. -/
structure BaseConn where
  stat : FileStat
  db : Connection
  hashes : Store.Hashes

/--
What the maintainer task uses and does not change: the delta, its indexer and the indexer lock. Not
for concurrent use: only this task uses it.
-/
structure LoopEnv where
  db : Connection
  ix : Indexer
  deltaHashes : Store.Hashes
  /-- The indexer lock of this watchdog, which it holds as long as this handle lives. -/
  lock : IO.FS.Handle

/-- The state of the maintainer task, which its work loop passes on. -/
structure LoopState where
  artifacts : Artifacts
  /-- Whether the first build of the delta runs. -/
  isFirstBuild : Bool
  /-- The open base files, by directory id. -/
  bases : Std.TreeMap Int64 BaseConn
  progress : Progress

/-- The monad of the maintainer task. -/
abbrev LoopM := WorkLoop.M WorkItem LoopState

/-- The monad of the maintainer task in a write transaction of the delta. -/
abbrev BatchM := Indexer.BatchT LoopM

namespace Maintainer

/--
The layers for a reader, in order of precedence: the live layer, the delta, and the base file of
each library directory. The list does not depend on the files that exist: a reader skips base files
that are missing or that it cannot use. The delta has precedence, so a reader can use a new base
file before the indexer removes the modules that it holds from the delta.
-/
public def layers (m : Maintainer) : Array LayerSpec :=
  #[{ kind := .live, path := m.cfg.session.live }, { kind := .delta, path := m.cfg.session.delta }]
    ++ m.libDirs.map ({ kind := .base, path := ·.base })

/-- Whether this watchdog writes the delta: it holds the indexer lock. -/
public def isIndexer (m : Maintainer) : BaseIO Bool := m.indexing.isResolved

/--
A task that finishes when the maintainer is idle after all earlier commands: no scan, no queued
work and no first build. If another watchdog writes the delta, it finishes at once.
-/
public def whenIdle (m : Maintainer) : BaseIO (Task Unit) := m.loop.whenIdle

/-- Sends a command to the maintainer task. -/
public def send (m : Maintainer) (c : Command) : BaseIO Unit := m.loop.send c

/-! ## Delta -/

def openDelta (path : FilePath) : IO Connection := do
  let tryOpen : IO Connection := do
    let db ← Connection.open path
    configureMutable db .delta (cacheKiB := 512)
    if !(← hasSchema db) then
      createSchema db .delta
    else
      if !(← hasCurrentFormat db) then
        db.close
        throw <| .userError s!"{path} has another index format"
    return db
  try
    tryOpen
  catch _ =>
    -- A delta with another format, or a damaged one, is deleted and built again.
    removeDatabase path
    tryOpen

/-- Opens the delta of the maintainer task. -/
def openEnv (m : Maintainer) (lock : IO.FS.Handle) : IO LoopEnv := do
  let db ← openDelta m.cfg.session.delta
  return { db, ix := ← Indexer.new db .delta, deltaHashes := ← Store.Hashes.new db, lock }

/-- The initial state of the maintainer task, with the artifact records of the delta in `env`. -/
def initialState (m : Maintainer) (env : LoopEnv) : IO LoopState := do
  let artifacts ← Artifacts.new env.db env.ix.store.names m.libDirs m.cfg.session.workspaceRoot?
  return {
    artifacts
    isFirstBuild := !(← hasLookupIndexes env.db)
    bases := {}
    progress := { done := 0, total := 0 }
  }

/-- The content hash of `module` in the delta: `none` if the delta does not hold it. -/
def deltaHash? (env : LoopEnv) (module : Name) : IO (Option (Option UInt64)) :=
  env.deltaHashes.hash? module

/-- The content hash of `module` in the base file of the directory `dirId`. -/
def baseHash? (dirId : Int64) (module : Name) : LoopM (Option UInt64) := do
  let some b := (← get).bases[dirId]?
    | return none
  return (← b.hashes.hash? module).join

/-- Whether a valid base file holds `module`. -/
def anyBaseHolds (module : Name) : LoopM Bool := do
  for (_, b) in (← get).bases do
    if (← b.hashes.hash? module).isSome then
      return true
  return false

/-- Adds the artifact of `module` to the work queue. -/
def enqueue (module : Name) (item : WorkItem) : LoopM Unit := do
  if (← WorkLoop.addItem module.toString item) && (← get).isFirstBuild then
    modify fun st => { st with progress := { st.progress with total := st.progress.total + 1 } }

/-- Removes the artifact of `module` from the work queue. -/
def unqueue (module : Name) : LoopM Unit := WorkLoop.removeItem module.toString

/-! ## Base files -/

/--
Opens the base file of `dir` if it exists and is valid. Logs a base file that is not valid: its
modules then go into the delta.
-/
def openBaseConn? (m : Maintainer) (dir : LibDir) : IO (Option BaseConn) := do
  let some stat ← FileStat.of? dir.base
    | return none
  try
    let db ← openBase dir.base
    return some { stat, db, hashes := ← Store.Hashes.new db }
  catch e =>
    m.cfg.log s!"ignoring the reference index {dir.base}: {e}"
    return none

/-! ## Stat scan -/

/--
Compares the header of the artifact of `module` with the base file of its directory and with the
delta. Records the artifact or adds it to the work queue.
-/
def checkArtifact
    (m : Maintainer) (env : LoopEnv) (dirId : Int64) (module : Name) (path : FilePath)
    (stat : FileStat)
    : BatchM Unit := do
  let header ← try Ilean.readHeader path catch _ => return
  match header with
  | .error .truncated | .error .hashMismatch =>
    -- A writer is not done yet; the indexer reads it again later.
    enqueue module { dirId, path }
  | .error e =>
    m.cfg.log s!"skipping {path}: {e}"
  | .ok header =>
    let hash := header.contentHash
    let artifacts := (← getThe LoopState).artifacts
    if (← baseHash? dirId module) == some hash then
      artifacts.record dirId module { stat, hash }
      if (← deltaHash? env module).isSome then
        discard <| Indexer.liftBatch (env.ix.deleteModule module)
    else if (← deltaHash? env module) == some (some hash) then
      artifacts.record dirId module { stat, hash }
    else
      enqueue module { dirId, path }

/--
Handles a removed artifact of `module`, in the transaction in which `Artifacts.finishDir` forgets
it. Unless another directory now has an artifact for the module, also removes the data of the
module; if a base file holds it, the delta keeps a module row without data, which hides the stale
base rows.
-/
def removeArtifact (env : LoopEnv) (module : Name) (isClaimedElsewhere : Bool) : BatchM Unit := do
  unqueue module
  if isClaimedElsewhere then
    return
  if ← anyBaseHolds module then
    Indexer.liftBatch (env.ix.setEmptyModule module)
  else
    discard <| Indexer.liftBatch (env.ix.deleteModule module)

/--
Handles a changed base file of the directory `i`: records its stat, removes delta modules that equal
the new base file, and queues modules whose hash now differs.
-/
def checkBase (m : Maintainer) (env : LoopEnv) (i : Nat) (dirId : Int64) : BatchM Unit := do
  let dir := m.libDirs[i]!
  let stat? ← FileStat.of? dir.base
  let artifacts := (← getThe LoopState).artifacts
  let recorded? ← artifacts.baseFileStat? dirId
  let bases := (← getThe LoopState).bases
  if stat? == recorded? && (stat?.isNone || bases.contains dirId) then
    return
  if let some old := bases[dirId]? then
    old.db.close
  let base? ← openBaseConn? m dir
  modifyThe LoopState fun st => { st with bases := st.bases.alter dirId fun _ => base? }
  artifacts.setBaseFileStat dirId stat?
  if stat? == recorded? then
    return
  -- The base file changed: compare it with all recorded artifacts of the directory.
  for { module, record } in ← artifacts.records dirId do
    if (← baseHash? dirId module) == some record.hash then
      if (← deltaHash? env module).isSome then
        discard <| Indexer.liftBatch (env.ix.deleteModule module)
    else if (← deltaHash? env module) != some (some record.hash) then
      enqueue module { dirId, path := modToFilePath dir.path module "ilean" }

/--
The full stat scan: compares all module artifacts of all library directories with their records.
It finds the changes that happened while no server ran.
-/
def fullScan (m : Maintainer) (env : LoopEnv) : LoopM Unit := do
  let old := (← get).artifacts
  let start ← env.ix.withBatch do return ← old.startScan
  let artifacts := start.artifacts
  modify fun st => { st with artifacts }
  let mut scan := start.scan
  for dir in start.scan.dirs do
    if let some i := dir.index? then
      env.ix.withBatch (checkBase m env i dir.id)
    let (found, next) ← (artifacts.scanDir dir).run scan
    scan := next
    for start in (0...found.changed.size).iter.stepSize 1000 do
      env.ix.withBatch do
        for f in found.changed.extract start (start + 1000) do
          checkArtifact m env dir.id f.module f.path f.stat
    env.ix.withBatch do
      for f in found.removed do
        removeArtifact env f.module f.isClaimedElsewhere
      artifacts.finishDir found

/-- Handles file-watcher events for artifacts. -/
def artifactsChanged (m : Maintainer) (env : LoopEnv) (paths : Array FilePath) : LoopM Unit := do
  let artifacts := (← get).artifacts
  env.ix.withBatch do
    for path in paths do
      if let some f ← artifacts.resolve? path then
        checkArtifact m env f.dirId f.module path f.stat

/-- Handles file-watcher events for base files. -/
def basesChanged (m : Maintainer) (env : LoopEnv) (paths : Array FilePath) : LoopM Unit := do
  for path in paths do
    for h : i in [0:m.libDirs.size] do
      if m.libDirs[i].base.normalize != path.normalize then
        continue
      let some dirId := (← get).artifacts.dirId? i
        | continue
      env.ix.withBatch (checkBase m env i dirId)

/-! ## Indexing -/

/--
Copies the artifact of `w` into the delta, in the transaction of the current batch. Returns whether
the item comes back for another attempt.
-/
def indexItem (m : Maintainer) (env : LoopEnv) (w : Storage.WorkItem WorkItem) : BatchM Bool := do
  let { dirId, path } := w.item
  -- The stat comes right before the read, so a crash never leaves a new `artifact` row with old
  -- data, and a change during the read makes the next check read the artifact again.
  let some stat ← FileStat.of? path
    | return false
  let content ← try IO.FS.readBinFileShared path catch _ => return false
  match Ilean.decode content with
  | .ok (header, ilean) =>
    if ilean.module.toString != w.key then
      m.cfg.log s!"skipping {path}: it holds the module {ilean.module}"
      return false
    Indexer.liftBatch (env.ix.writeModule ilean (some header.contentHash))
    (← getThe LoopState).artifacts.record dirId ilean.module { stat, hash := header.contentHash }
    return false
  | .error .truncated | .error .hashMismatch =>
    if w.attempts < 50 then
      (WorkLoop.retryLater w : LoopM Unit)
      return true
    m.cfg.log s!"skipping {path}: its content does not match its hash"
    return false
  | .error e =>
    m.cfg.log s!"skipping {path}: {e}"
    return false

def handleCommand (m : Maintainer) (env : LoopEnv) : Command → LoopM Unit
  | .artifactsChanged paths => artifactsChanged m env paths
  | .basesChanged paths => basesChanged m env paths
  | .prioritize modules => WorkLoop.prioritize (modules.map (·.toString))
  | .fullScan => fullScan m env

def reportProgress (m : Maintainer) : LoopM Unit := do
  let st ← get
  if st.isFirstBuild then
    m.cfg.onProgress (some st.progress)

/-- What the work loop of the maintainer does with commands and artifacts. -/
def handlers (m : Maintainer) (env : LoopEnv) : WorkLoop.Handlers Command WorkItem LoopState where
  atStart := do
    fullScan m env
    reportProgress m
  command := handleCommand m env
  batch ws := do
    let retried ←
      env.ix.withBatch do
        let mut retried := 0
        for w in ws do
          if ← indexItem m env w then
            retried := retried + 1
        return retried
    if (← get).isFirstBuild then
      -- A retried item counts when it is done.
      modify fun st => {
        st with
        progress := { st.progress with done := st.progress.done + ws.size - retried }
      }
      reportProgress m
  beforeIdle := do
    if (← get).isFirstBuild then
      env.ix.finishFirstBuild
      modify fun st => { st with isFirstBuild := false }
      m.cfg.onProgress none
    env.ix.sweepDeltaIfDue
  log e := discard <| (m.cfg.log s!"reference index: {e}").toBaseIO
  batchSize := m.cfg.batchSize

/--
Sets up the work loop once this watchdog holds the indexer lock: opens the delta. The loop then
starts with a full scan: the queue and the events of the previous owner of the lock are gone, so the
full scan finds their changes.
-/
def setup (m : Maintainer) (lock : IO.FS.Handle)
    : IO (WorkLoop.Setup Command WorkItem LoopState) := do
  let env ← openEnv m lock
  return { state := ← initialState m env, handlers := handlers m env }

/--
Starts the maintainer task for `cfg`. It writes the delta as soon as this watchdog gets the indexer
lock.
-/
public def start (cfg : MaintainerConfig) : IO Maintainer := do
  -- The sorter of the first build writes large temporary files, which must not go to a tmpfs.
  setTempDirectory cfg.session.dir.toString
  -- The search path can name a directory several times: Lake and the sysroot both add the library
  -- directory of the toolchain, for example. As in module resolution, the first occurrence counts.
  let mut seen : Std.HashSet String := {}
  let mut libDirs := #[]
  for dir in cfg.libDirs do
    let real ← try pure (← IO.FS.realPath dir).toString catch _ => libDirKey none dir
    if seen.contains real then
      continue
    seen := seen.insert real
    libDirs :=
      libDirs.push {
        path := dir
        key := ← libDirKey cfg.session.workspaceRoot? dir
        base := baseFileOf dir
      }
  let m : Maintainer := { cfg, libDirs, loop := ← WorkLoop.new, indexing := ← IO.Promise.new }
  -- The loop starts its work once this watchdog holds the indexer lock. Taking the lock here makes
  -- `whenIdle` wait for the first build if no other watchdog indexes.
  let lock ← openLockFile (indexerLockOf cfg.session.dir cfg.session.key)
  if ← lock.tryLock then
    m.loop.start
    m.indexing.resolve ()
  else
    discard <| IO.asTask (prio := .dedicated) do
      try
        lock.lock
        m.loop.start
        m.indexing.resolve ()
      catch e =>
        cfg.log s!"cannot take the lock of the reference index: {e}"
  discard <| IO.asTask (prio := .dedicated) do
    try
      m.loop.run (setup m lock)
    catch e =>
      cfg.log s!"the reference index maintainer stopped: {e}"
  return m

end Maintainer

end Lean.Server.ReferenceIndex
