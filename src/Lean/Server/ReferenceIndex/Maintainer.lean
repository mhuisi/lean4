/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Indexer
public import Lean.Server.ReferenceIndex.Reader
public import Std.Sync.Channel
import Lean.Util.Path
import Init.Data.ToString.Macro
import Init.System.Platform
import Init.Data.String.Search
import Init.Data.String.Length
import Init.Data.String.TakeDrop
import Init.Data.String.Legacy
import Init.Data.Range
import Init.While

public section

/-!
# Maintenance of the delta and the live layer

The watchdog of a language server owns an `IndexSession`: its index directory, its delta, its live
layer and its locks.

- In a Lake workspace that the server can write, the index directory is `.lake/lean-index/` in the
  workspace. It holds one delta for each toolchain (`core-<key>.db`), lock files, and one live
  directory for each running server (`live-<id>/`).
- Otherwise, the server uses a temporary delta in a session directory below the cache directory of
  the user (`lean/index-sessions/session-<id>/`), and deletes it at exit.

Locks:
- `users-<key>.lock` (shared): held by each watchdog that uses the delta of `<key>`. A watchdog deletes
  the delta of another toolchain when it can take this lock exclusively.
- `indexer-<key>.lock` (exclusive): held by the one watchdog that writes the delta. The other
  watchdogs only read it and wait for the lock in a dedicated thread.
- `live.lock` (exclusive): held while a watchdog creates its live directory or cleans up the live
  directories of crashed watchdogs. Lean cannot create and lock a file in one step, so without it a
  cleanup could delete the directory of a running watchdog.
- `owner.lock` in each live or session directory: held by its owner while it runs.

The `Maintainer` runs in a dedicated task. While it holds the indexer lock, it runs a full stat scan
of all module artifacts on the search path, and afterwards handles the artifacts that file-watcher
events name. The delta holds a module only if its artifact differs from the base file of its
library directory, or if the directory has no base file.
-/

namespace Lean.Server.ReferenceIndex
open Lean.SQLite System

/-- The cache directory of the user, with the rule of Lake's `getSystemCacheHome?`. -/
def systemCacheHome? : BaseIO (Option FilePath) := do
  if let some cacheHome ← IO.getEnv "XDG_CACHE_HOME" then
    return FilePath.mk cacheHome
  let home? ←
    if System.Platform.isWindows then do
      let some drive ← IO.getEnv "HOMEDRIVE"
        | pure none
      let some path ← IO.getEnv "HOMEPATH"
        | pure none
      pure (some (FilePath.mk (drive ++ path)))
    else
      pure <| (← IO.getEnv "HOME").map FilePath.mk
  return home?.map (· / ".cache")

private def hexDigits (bytes : List UInt8) : String :=
  let digit (n : UInt8) : Char :=
    if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)
  bytes.foldl (init := "") fun s b => (s.push (digit (b / 16))).push (digit (b % 16))

private def hexOfUInt64 (h : UInt64) : String :=
  hexDigits ((List.range 8).map fun i => (h >>> (8 * (7 - i)).toUInt64).toUInt8)

/--
The key of the delta of a toolchain: the index format version and a hash of the sysroot path. The
sysroot path stays the same for a development build and differs between installed toolchains.
-/
def deltaKey (sysroot : FilePath) : String :=
  s!"v{formatVersion}-{hexOfUInt64 (hash sysroot.normalize.toString)}"

/-- Creates a new directory with a random name that starts with `pfx` in `parent`. -/
def createUniqueDir (parent : FilePath) (pfx : String) : IO FilePath := do
  for _ in [0:100] do
    let bytes ← IO.getRandomBytes 8
    let dir := parent / (pfx ++ hexDigits bytes.toList)
    try
      IO.FS.createDir dir
      return dir
    catch
      | .alreadyExists .. => continue
      | e => throw e
  throw <| .userError s!"cannot create a unique directory in {parent}"

/-- Opens the lock file at `path` without changing it. -/
def openLockFile (path : FilePath) : IO IO.FS.Handle := IO.FS.Handle.mk path .append

/-- Runs `act` while holding an exclusive lock on the file at `path`. -/
def withLockFile (path : FilePath) (act : IO α) : IO α := do
  let h ← openLockFile path
  h.lock
  try act finally h.unlock

/-- Whether this process can take an exclusive lock on the file at `path` at once. -/
private def canLock (path : FilePath) : IO Bool := do
  let h ← try openLockFile path catch _ => return false
  if ← h.tryLock then
    h.unlock
    return true
  return false

/--
Deletes the subdirectories of `parent` whose names start with `pfx` and whose `owner.lock` no
process holds, because their owner is gone. The caller holds `live.lock` of `parent`.
-/
def cleanupOrphans (parent : FilePath) (pfx : String) : IO Unit := do
  for e in ← parent.readDir do
    unless e.fileName.startsWith pfx do
      continue
    unless ← e.path.isDir do
      continue
    let lock := e.path / "owner.lock"
    if (← lock.pathExists) && !(← canLock lock) then continue
    -- On Windows, a directory with open files cannot be deleted. The next cleanup removes it.
    try IO.FS.removeDirAll e.path catch _ => pure ()

private def removeFileIfExists (path : FilePath) : IO Unit := do
  try
    IO.FS.removeFile path
  catch
    | .noFileOrDirectory .. => pure ()
    | e => throw e

/-- Deletes the files of the SQLite database at `path`. -/
def removeDatabase (path : FilePath) : IO Unit := do
  removeFileIfExists path
  removeFileIfExists (path.toString ++ "-wal")
  removeFileIfExists (path.toString ++ "-shm")

/--
Deletes the deltas of other toolchains that no server uses. The caller holds `live.lock`, so no
other watchdog creates a delta and its lock in the meantime.
-/
def cleanupOldDeltas (dir : FilePath) (key : String) : IO Unit := do
  for e in ← dir.readDir do
    let name := e.fileName
    unless name.startsWith "core-" && name.endsWith ".db" do
      continue
    let otherKey := ((name.drop 5).dropEnd 3).toString
    if otherKey == key then continue
    let users := dir / s!"users-{otherKey}.lock"
    if (← users.pathExists) && !(← canLock users) then continue
    removeDatabase e.path
    removeFileIfExists (dir / s!"indexer-{otherKey}.lock")
    removeFileIfExists users

/-- Whether this process can create files in `dir`. Creates `dir` if necessary. -/
def isWritableDir (dir : FilePath) : IO Bool := do
  try
    IO.FS.createDirAll dir
    let probe := dir / s!".write-test-{← IO.Process.getPID}"
    IO.FS.writeFile probe ""
    IO.FS.removeFile probe
    return true
  catch _ =>
    return false

/-- The files and locks of the reference index of one watchdog. -/
structure IndexSession where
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
  /-- Locks that the watchdog holds while it runs. -/
  locks : Array IO.FS.Handle

/--
Whether `path` is on a network file system. Checks the nearest existing ancestor if `path` does not
exist yet.
-/
def isOnNetworkFileSystem (path : FilePath) : IO Bool := do
  let mut p := path
  repeat
    if ← p.pathExists then
      return ← IO.FS.isNetworkFileSystem p
    let some parent := p.parent
      | break
    if parent == p then break
    p := parent
  return false

/--
The delta of the toolchain at `sysroot` in the index directory `dir`. A file worker finds it from the
directory of its live layer, which is in `dir`.
-/
def deltaFileIn (dir sysroot : FilePath) : FilePath := dir / s!"core-{deltaKey sysroot}.db"

/-- Whether `dir` holds a Lake workspace. -/
def isLakeWorkspace (dir : FilePath) : IO Bool := do
  return (← (dir / "lakefile.lean").pathExists) || (← (dir / "lakefile.toml").pathExists)

/--
Starts the index session of a watchdog that runs in `cwd` with the toolchain at `sysroot`. Creates
the live directory and the live layer, and cleans up the files of crashed sessions and of unused
toolchains. `sessionsRoot?` overrides the parent of session directories.

The delta and the live layer use WAL, which needs shared memory on one host and reliable locks. On a
network file system, the server thus uses a temporary delta: below the cache directory if that is
local, else in a new private directory in the temporary directory of the system.
-/
def IndexSession.start (cwd sysroot : FilePath) (sessionsRoot? : Option FilePath := none)
    : IO IndexSession := do
  let key := deltaKey sysroot
  let lakeDir := cwd / ".lake" / "lean-index"
  let session ←
    if (← isLakeWorkspace cwd) && !(← isOnNetworkFileSystem cwd) && (← isWritableDir lakeDir) then
      withLockFile (lakeDir / "live.lock") do
        cleanupOrphans lakeDir "live-"
        cleanupOldDeltas lakeDir key
        let users ← openLockFile (lakeDir / s!"users-{key}.lock")
        users.lock (exclusive := false)
        let liveDir ← createUniqueDir lakeDir "live-"
        let owner ← openLockFile (liveDir / "owner.lock")
        owner.lock
        pure {
          dir := lakeDir
          workspaceRoot? := some cwd
          key
          delta := deltaFileIn lakeDir sysroot
          liveDir
          live := liveDir / "core.db"
          sessionDir? := none
          locks := #[users, owner]
        }
    else
      let localCache? ←
        match ← systemCacheHome? with
        | some cache => do if ← isOnNetworkFileSystem cache then pure none else pure (some cache)
        | none => pure none
      let root ←
        match sessionsRoot?, localCache? with
        | some r, _ => pure r
        | none, some cache => pure (cache / "lean" / "index-sessions")
        | none, none => pure ((← IO.FS.createTempDir) / "lean-index-sessions")
      IO.FS.createDirAll root
      withLockFile (root / "live.lock") do
        cleanupOrphans root "session-"
        let sessionDir ← createUniqueDir root "session-"
        let owner ← openLockFile (sessionDir / "owner.lock")
        owner.lock
        let liveDir := sessionDir / "live"
        IO.FS.createDir liveDir
        pure {
          dir := sessionDir
          workspaceRoot? := none
          key
          delta := deltaFileIn sessionDir sysroot
          liveDir
          live := liveDir / "core.db"
          sessionDir? := some sessionDir
          locks := #[owner]
        }
  let db ← Connection.open session.live
  configureMutable db .live
  createSchema db .live
  db.close
  return session

/-- Deletes the live directory, and the session directory of a temporary delta. -/
def IndexSession.stop (s : IndexSession) : IO Unit := do
  for h in s.locks do
    try h.unlock catch _ => pure ()
  try IO.FS.removeDirAll s.liveDir catch _ => pure ()
  if let some dir := s.sessionDir? then
    try IO.FS.removeDirAll dir catch _ => pure ()

/-- The current time of the file system in nanoseconds, from the modification time of a file. -/
private def fileSystemNowNs (dir : FilePath) : IO Int := do
  let stamp := dir / s!".scan-{← IO.Process.getPID}"
  IO.FS.writeFile stamp ""
  let m ← stamp.metadata
  removeFileIfExists stamp
  return m.modified.sec * 1000000000 + m.modified.nsec.toNat

/-- The stat of an artifact as the `artifact` table stores it. -/
structure ArtifactStat where
  mtimeNs : Int
  size : UInt64
  inode : UInt64
deriving BEq, Inhabited

private def artifactStat? (path : FilePath) : IO (Option ArtifactStat) := do
  try
    let m ← path.metadata
    return some {
      mtimeNs := m.modified.sec * 1000000000 + m.modified.nsec.toNat
      size := m.byteSize
      inode := m.fileId
    }
  catch _ =>
    return none

/-- A library directory on the search path. -/
structure LibDir where
  /-- The directory as on the search path. -/
  path : FilePath
  /-- The path in `library_dir`: relative to the workspace root inside it, absolute outside it. -/
  key : String
  /-- The base file of the directory. -/
  base : FilePath
deriving Inhabited

/-- The base file of the library directory `dir`. -/
def baseFileOf (dir : FilePath) : FilePath := dir / "lean-index" / "core.db"

private def libDirKey (root? : Option FilePath) (dir : FilePath) : IO String := do
  let abs ← if dir.isAbsolute then pure dir else pure ((← IO.currentDir) / dir)
  let abs := abs.normalize
  if let some root := root? then
    let root := root.normalize
    let rootStr := root.toString
    let absStr := abs.toString
    let sep := String.singleton FilePath.pathSeparator
    if absStr.startsWith (rootStr ++ sep) then
      return (absStr.drop (rootStr.length + 1)).toString
  return abs.toString

/-- Progress of the first build of the delta. -/
structure Progress where
  done : Nat
  total : Nat

/-- Commands for the maintainer task. -/
inductive Command where
  | artifactsChanged (paths : Array FilePath)
  | basesChanged (paths : Array FilePath)
  | prioritize (modules : Array Name)
  | fullScan
deriving Inhabited

/-- Configuration of the maintainer. -/
structure MaintainerConfig where
  session : IndexSession
  /-- The library directories in search-path order. -/
  libDirs : Array FilePath
  log : String → IO Unit := fun _ => pure ()
  /-- Called when the first build of the delta progresses, and with `none` at its end. -/
  onProgress : Option Progress → IO Unit := fun _ => pure ()
  /-- The number of modules in one write transaction. -/
  batchSize : Nat := 200

/-- Whether the maintainer task is idle, and who waits for it. -/
structure IdleState where
  /-- The number of commands that were sent and not handled yet. -/
  pending : Nat := 0
  /-- Whether the task got to its idle point: no scan, no queued work and no first build. -/
  idle : Bool := false
  waiters : Array (IO.Promise Unit) := #[]

/-- The maintainer of the delta. Its task writes the delta while this watchdog holds the lock. -/
structure Maintainer where
  cfg : MaintainerConfig
  libDirs : Array LibDir
  commands : Std.Channel Command
  isIndexer : Std.Mutex Bool
  state : Std.Mutex IdleState
  /-- The valid base files, for the layers of readers. -/
  validBases : Std.Mutex (Array FilePath)

/-- An artifact that the indexer must copy into the delta. -/
private structure WorkItem where
  module : Name
  dirId : Int64
  path : FilePath
  retries : Nat := 0

/-- An open base file, for its content hashes. -/
private structure BaseConn where
  stat : FileStat
  db : Connection
  hash : Statement

/-- The state of the maintainer task. Not for concurrent use: only this task uses it. -/
private structure LoopState where
  db : Connection
  ix : Indexer
  firstBuild : IO.Ref Bool
  dirIds : IO.Ref (Array Int64)
  bases : IO.Ref (Std.TreeMap Int64 BaseConn)
  queue : IO.Ref (Std.TreeMap Name WorkItem Name.quickCmp)
  urgent : IO.Ref (Std.TreeMap Name Unit Name.quickCmp)
  retries : IO.Ref (Array WorkItem)
  progress : IO.Ref Progress
  deltaHash : Statement
  selectArtifact : Statement
  upsertArtifact : Statement
  deleteArtifact : Statement
  artifactsOf : Statement

namespace Maintainer

/-- The layers for a reader, in order of precedence: the live layer, the delta, the base files. -/
def layers (m : Maintainer) : IO (Array LayerSpec) := do
  let bases ← m.validBases.atomically get
  return #[
      { kind := .live, path := m.cfg.session.live }, { kind := .delta, path := m.cfg.session.delta }
    ]
    ++ bases.map ({ kind := .base, path := · })

/-- Whether the maintainer is idle: no scan, no queued work and no first build. -/
def isIdle (m : Maintainer) : IO Bool := do
  let s ← m.state.atomically get
  return s.idle && s.pending == 0

/--
A task that finishes when the maintainer is idle. If another watchdog writes the delta, it is
finished at once.
-/
def whenIdle (m : Maintainer) : IO (Task Unit) := do
  if !(← m.isIndexer.atomically get) then
    return .pure ()
  m.state.atomically do
    let s ← get
    if s.idle && s.pending == 0 then
      return .pure ()
    let p ← IO.Promise.new
    set { s with waiters := s.waiters.push p }
    return p.result!

/-- Marks the task as idle unless a command is pending. Returns whether it is idle. -/
private def trySetIdle (m : Maintainer) : IO Bool := do
  let waiters? ←
    m.state.atomically do
      let s ← get
      if s.pending > 0 then
        return none
      set { s with idle := true, waiters := #[] }
      return some s.waiters
  let some waiters := waiters?
    | return false
  for p in waiters do
    p.resolve ()
  return true

/-- Sends a command to the maintainer task. -/
def send (m : Maintainer) (c : Command) : IO Unit := do
  m.state.atomically do modify fun s => { s with pending := s.pending + 1, idle := false }
  discard <| m.commands.send c

/-! ## Delta -/

private def openDelta (path : FilePath) : IO Connection := do
  let tryOpen : IO Connection := do
    let db ← Connection.open path
    configureMutable db .delta
    if !(← hasSchema db) then
      createSchema db .delta
    else
      unless ← hasCurrentFormat db do
        db.close
        throw <| .userError s!"{path} has another index format"
    return db
  try
    tryOpen
  catch _ =>
    -- A delta with another format, or a damaged one, is deleted and built again.
    removeDatabase path
    tryOpen

private def _root_.Lean.Server.ReferenceIndex.LoopState.new (db : Connection) : IO LoopState := do
  let p (sql : String) := db.prepare sql (persistent := true)
  return {
    db
    ix := ← Indexer.new db .delta
    firstBuild := ← IO.mkRef !(← hasLookupIndexes db)
    dirIds := ← IO.mkRef #[]
    bases := ← IO.mkRef {}
    queue := ← IO.mkRef {}
    urgent := ← IO.mkRef {}
    retries := ← IO.mkRef #[]
    progress := ← IO.mkRef { done := 0, total := 0 }
    deltaHash :=
      ← p "SELECT m.content_hash FROM name n JOIN module m ON m.name_id = n.id \
        WHERE n.value = ?"
    selectArtifact :=
      ← p "SELECT a.mtime_ns, a.size, a.inode, a.content_hash FROM name n \
        JOIN artifact a ON a.module_name_id = n.id WHERE a.library_dir_id = ? AND n.value = ?"
    upsertArtifact := ← p "INSERT OR REPLACE INTO artifact VALUES (?, ?, ?, ?, ?, ?)"
    deleteArtifact :=
      ← p "DELETE FROM artifact WHERE library_dir_id = ? \
        AND module_name_id = (SELECT id FROM name WHERE value = ?)"
    artifactsOf :=
      ← p "SELECT n.value, a.mtime_ns, a.size, a.inode, a.content_hash FROM artifact a \
        JOIN name n ON n.id = a.module_name_id WHERE a.library_dir_id = ?"
  }

/-- The content hash of `module` in the delta: `none` if the delta does not hold it. -/
private def _root_.Lean.Server.ReferenceIndex.LoopState.deltaHash? (st : LoopState) (module : Name)
    : IO (Option (Option UInt64)) :=
  st.deltaHash.firstRow? #[.text module.toString] fun s => do
    return (← s.columnInt64? 0).map (·.toUInt64)

/-- The content hash of `module` in the base file of the directory `dirId`. -/
private def _root_.Lean.Server.ReferenceIndex.LoopState.baseHash?
    (st : LoopState) (dirId : Int64) (module : Name)
    : IO (Option UInt64) := do
  let some b := (← st.bases.get)[dirId]?
    | return none
  let h? ← b.hash.firstRow? #[.text module.toString] fun s => s.columnInt64? 0
  return h?.bind (·.map (·.toUInt64))

/-- Whether a valid base file holds `module`. -/
private def _root_.Lean.Server.ReferenceIndex.LoopState.anyBaseHolds
    (st : LoopState) (module : Name)
    : IO Bool := do
  for (_, b) in ← st.bases.get do
    if (← b.hash.firstRow? #[.text module.toString] fun _ => pure ()).isSome then
      return true
  return false

private def _root_.Lean.Server.ReferenceIndex.LoopState.upsertArtifactRow
    (st : LoopState) (dirId : Int64) (module : Name) (stat : ArtifactStat) (hash : UInt64)
    : IO Unit := do
  st.upsertArtifact.run #[
    .int dirId, .int (← st.ix.nameId module.toString), .int (Int64.ofInt stat.mtimeNs),
    .int stat.size.toInt64, .int stat.inode.toInt64, .int hash.toInt64
  ]

/-- Adds `item` to the work queue. -/
private def _root_.Lean.Server.ReferenceIndex.LoopState.enqueue (st : LoopState) (item : WorkItem)
    : IO Unit := do
  let isNew := ! (← st.queue.get).contains item.module
  st.queue.modify (·.insert item.module item)
  if isNew && (← st.firstBuild.get) then
    st.progress.modify fun p => { p with total := p.total + 1 }

/-! ## Base files -/

/--
Opens the base file of `dir` if it exists and is valid. Logs a base file that is not valid: its
modules then go into the delta.
-/
private def openBaseConn? (m : Maintainer) (dir : LibDir) : IO (Option BaseConn) := do
  let some stat ← FileStat.of? dir.base
    | return none
  try
    let db ← openBase dir.base
    let hash ←
      db.prepare
        "SELECT m.content_hash FROM name n JOIN module m ON m.name_id = n.id \
          WHERE n.value = ?"
        (persistent := true)
    return some { stat, db, hash }
  catch e =>
    m.cfg.log s!"ignoring the reference index {dir.base}: {e}"
    return none

/-- The stat of a base file as `library_dir` stores it. -/
private def baseStatValues (stat? : Option FileStat) : Array Value :=
  match stat? with
  | some s => #[
    .int s.fileId.toInt64, .int (Int64.ofInt (s.mtimeSec * 1000000000 + s.mtimeNs.toNat)),
    .int s.size.toInt64
  ]
  | none => #[.null, .null, .null]

private def updateValidBases (m : Maintainer) (st : LoopState) : IO Unit := do
  let bases ← st.bases.get
  let ids ← st.dirIds.get
  let mut valid := #[]
  for h : i in [0:m.libDirs.size] do
    if let some id := ids[i]? then
      if bases.contains id then
        valid := valid.push m.libDirs[i].base
  m.validBases.atomically (set valid)

/-! ## Stat scan -/

private def moduleOfArtifact (dir path : FilePath) : Option Name := do
  let rel ← (path.toString.dropPrefix? (dir.toString ++ String.singleton FilePath.pathSeparator))
  let rel := rel.toString
  guard (rel.endsWith ".ilean")
  let rel := (rel.dropEnd 6).toString
  let comps := rel.splitOn (String.singleton FilePath.pathSeparator)
  return comps.foldl (init := .anonymous) fun n c => .str n c

/--
Compares the header of the artifact of `module` with the base file of its directory and with the
delta. Records the artifact or adds it to the work queue. Returns `false` if the artifact cannot be
read now.
-/
private def checkArtifact
    (m : Maintainer) (st : LoopState) (dirId : Int64) (module : Name) (path : FilePath)
    (stat : ArtifactStat)
    : IO Unit := do
  let header ← try Ilean.readHeader path catch _ => return
  match header with
  | .error .truncated | .error .hashMismatch =>
    -- A writer is not done yet; the indexer reads it again later.
    st.enqueue { module, dirId, path }
  | .error e =>
    m.cfg.log s!"skipping {path}: {e}"
  | .ok header =>
    let hash := header.contentHash
    if (← st.baseHash? dirId module) == some hash then
      st.upsertArtifactRow dirId module stat hash
      if (← st.deltaHash? module).isSome then
        discard <| st.ix.deleteModule module
    else if (← st.deltaHash? module) == some (some hash) then
      st.upsertArtifactRow dirId module stat hash
    else
      st.enqueue { module, dirId, path }

/--
Removes the artifact of `module` in the directory `dirId`. Unless another directory now has an
artifact for the module, also removes the data of the module; if a base file holds it, the delta
keeps a module row without data, which hides the stale base rows.
-/
private def removeArtifact
    (st : LoopState) (dirId : Int64) (module : Name) (claimedElsewhere : Bool)
    : IO Unit := do
  st.deleteArtifact.run #[.int dirId, .text module.toString]
  st.queue.modify (·.erase module)
  if claimedElsewhere then return
  if ← st.anyBaseHolds module then
    st.ix.setEmptyModule module
  else
    discard <| st.ix.deleteModule module

/--
Handles a changed base file of the directory `dirId`: updates `library_dir`, removes delta modules
that equal the new base file, and queues modules whose hash now differs.
-/
private def checkBase
    (m : Maintainer) (st : LoopState) (i : Nat) (dirId : Int64) (recorded? : Option FileStat)
    : IO Unit := do
  let dir := m.libDirs[i]!
  let stat? ← FileStat.of? dir.base
  let bases ← st.bases.get
  if stat? == recorded? && (stat?.isNone || bases.contains dirId) then
    return
  if let some old := bases[dirId]? then
    old.db.close
  st.bases.modify (·.erase dirId)
  if let some b ← openBaseConn? m dir then
    st.bases.modify (·.insert dirId b)
  st.db.run "UPDATE library_dir SET base_inode = ?, base_mtime_ns = ?, base_size = ? WHERE id = ?"
    (baseStatValues stat? |>.push (.int dirId))
  if stat? == recorded? then
    return
  -- The base file changed: compare it with all recorded artifacts of the directory.
  let mut rows := #[]
  st.artifactsOf.reset
  st.artifactsOf.bindInt64 1 dirId
  try
    while ← st.artifactsOf.step do
      let (name, _, _, _, hash) ← st.artifactsOf.row (String × Int64 × Int64 × Int64 × Int64)
      rows := rows.push (name.toName, hash.toUInt64)
  finally
    st.artifactsOf.reset
  for (module, hash) in rows do
    if (← st.baseHash? dirId module) == some hash then
      if (← st.deltaHash? module).isSome then
        discard <| st.ix.deleteModule module
    else if (← st.deltaHash? module) != some (some hash) then
      st.enqueue { module, dirId, path := modToFilePath dir.path module "ilean" }

private def ensureLibraryDirs (m : Maintainer) (st : LoopState)
    : IO (Array (Int64 × Int × Option FileStat)) := do
  let sel ←
    st.db.prepare "SELECT id, last_scan_ns, base_inode, base_mtime_ns, base_size \
      FROM library_dir WHERE path = ?"
  let ins ← st.db.prepare "INSERT INTO library_dir (path, last_scan_ns) VALUES (?, 0)"
  let mut result := #[]
  for dir in m.libDirs do
    let row? ←
      sel.firstRow? #[.text dir.key] fun s => do
        let (id, lastScan, base?) ←
          s.row (Int64 × Int64 × Option Int64 × Option Int64 × Option Int64)
        let stat? : Option FileStat :=
          match base? with
          | (some fileId, some mtime, some size) =>
            some {
              fileId := fileId.toUInt64
              mtimeSec := mtime.toInt / 1000000000
              mtimeNs := (mtime.toInt % 1000000000).toNat.toUInt32
              size := size.toUInt64
            }
          | _ => none
        return (id, lastScan.toInt, stat?)
    match row? with
    | some row => result := result.push row
    | none =>
      ins.run #[.text dir.key]
      result := result.push (← st.db.lastInsertRowid, 0, none)
  st.dirIds.set (result.map (·.1))
  return result

/-- Lists the module artifacts in `dir`. -/
private partial def listArtifacts (dir : FilePath) : IO (Array FilePath) := do
  if !(← dir.isDir) then return #[]
  let mut result := #[]
  for e in ← dir.readDir do
    if e.fileName == "lean-index" then continue
    let t ← try pure (some (← e.path.metadata).type) catch _ => pure none
    match t with
    | some .dir => result := result ++ (← listArtifacts e.path)
    | some _ => if e.fileName.endsWith ".ilean" then result := result.push e.path
    | none => pure ()
  return result

/--
The full stat scan: compares all module artifacts of all library directories with their `artifact`
rows. It finds the changes that happened while no server ran.
-/
private def fullScan (m : Maintainer) (st : LoopState) : IO Unit := do
  let scanStart ← fileSystemNowNs m.cfg.session.dir
  let dirs ← st.ix.withBatch (ensureLibraryDirs m st)
  let mut claimed : Std.HashMap Name Unit := {}
  for h : i in [0:m.libDirs.size] do
    let dir := m.libDirs[i]
    let some (dirId, lastScanNs, baseStat?) := dirs[i]?
      | continue
    st.ix.withBatch (checkBase m st i dirId baseStat?)
    let mut existing : Std.HashMap Name (ArtifactStat × UInt64) := {}
    st.artifactsOf.reset
    st.artifactsOf.bindInt64 1 dirId
    try
      while ← st.artifactsOf.step do
        let (name, mtimeNs, size, inode, hash) ←
          st.artifactsOf.row (String × Int64 × Int64 × Int64 × Int64)
        existing :=
          existing.insert name.toName (
            { mtimeNs := mtimeNs.toInt, size := size.toUInt64, inode := inode.toUInt64 },
            hash.toUInt64
          )
    finally
      st.artifactsOf.reset
    let mut seen : Std.HashMap Name Unit := {}
    let mut pending := #[]
    for path in ← listArtifacts dir.path do
      let some module := moduleOfArtifact dir.path path
        | continue
      -- Only the first library directory with an artifact for a module counts.
      if claimed.contains module then continue
      claimed := claimed.insert module ()
      seen := seen.insert module ()
      let some stat ← artifactStat? path
        | continue
      if let some (row, _) := existing[module]? then
        -- A record that is not older than the last scan can hide a change within the resolution
        -- of the timestamps, so it gets a hash check.
        if row == stat && row.mtimeNs < lastScanNs then continue
      pending := pending.push (module, path, stat)
    for chunk in (List.range ((pending.size + 999) / 1000)).toArray do
      st.ix.withBatch do
        for (module, path, stat) in pending.extract (chunk * 1000) ((chunk + 1) * 1000) do
          checkArtifact m st dirId module path stat
    st.ix.withBatch do
      for (module, _) in existing do
        unless seen.contains module do
          removeArtifact st dirId module (claimed.contains module)
      st.db.run "UPDATE library_dir SET last_scan_ns = ? WHERE id = ?"
        #[.int (Int64.ofInt scanStart), .int dirId]
  -- Directories that are gone lose their artifacts and the data of their modules.
  let others ← st.db.prepare "SELECT id, path FROM library_dir"
  let mut gone := #[]
  while ← others.step do
    let (id, path) ← others.row (Int64 × String)
    unless (← st.dirIds.get).contains id do
      let abs :=
        match m.cfg.session.workspaceRoot? with
        | some root => if (FilePath.mk path).isAbsolute then FilePath.mk path else root / path
        | none => FilePath.mk path
      unless ← abs.isDir do
        gone := gone.push id
  others.reset
  for id in gone do
    st.ix.withBatch do
      let mut modules := #[]
      st.artifactsOf.reset
      st.artifactsOf.bindInt64 1 id
      try
        while ← st.artifactsOf.step do
          modules := modules.push (← st.artifactsOf.columnText 0).toName
      finally
        st.artifactsOf.reset
      for module in modules do
        removeArtifact st id module (claimed.contains module)
      st.db.run "DELETE FROM library_dir WHERE id = ?" #[.int id]
  updateValidBases m st

/-- Handles file-watcher events for artifacts. -/
private def artifactsChanged (m : Maintainer) (st : LoopState) (paths : Array FilePath)
    : IO Unit := do
  let dirIds ← st.dirIds.get
  st.ix.withBatch do
    for path in paths do
      let some (i, module) :=
          m.libDirs.zipIdx.findSome? fun (dir, i) => (moduleOfArtifact dir.path path).map (i, ·)
        | continue
      -- An artifact of the module in an earlier directory shadows this one.
      let mut shadowed := false
      for j in [0:i] do
        if ← (modToFilePath m.libDirs[j]!.path module "ilean").pathExists then
          shadowed := true
          break
      if shadowed then continue
      let some dirId := dirIds[i]?
        | continue
      -- A missing artifact keeps its rows until the next full scan.
      let some stat ← artifactStat? path
        | continue
      checkArtifact m st dirId module path stat

/-- Handles file-watcher events for base files. -/
private def basesChanged (m : Maintainer) (st : LoopState) (paths : Array FilePath) : IO Unit := do
  let dirIds ← st.dirIds.get
  for path in paths do
    for h : i in [0:m.libDirs.size] do
      if m.libDirs[i].base.normalize != path.normalize then continue
      let some dirId := dirIds[i]?
        | continue
      let recorded? := (← st.bases.get)[dirId]?.map (·.stat)
      st.ix.withBatch (checkBase m st i dirId recorded?)
  updateValidBases m st

/-! ## Indexing -/

/-- Takes the next items of the queue: modules that the open files import first. -/
private def _root_.Lean.Server.ReferenceIndex.LoopState.takeBatch (st : LoopState) (n : Nat)
    : IO (Array WorkItem) := do
  let queue ← st.queue.get
  let urgent ← st.urgent.get
  let mut batch := #[]
  for (module, _) in urgent do
    if batch.size ≥ n then break
    if let some item := queue[module]? then
      batch := batch.push item
  for (_, item) in queue do
    if batch.size ≥ n then break
    unless urgent.contains item.module do
      batch := batch.push item
  st.queue.modify fun q => batch.foldl (init := q) fun q item => q.erase item.module
  st.urgent.modify fun u => batch.foldl (init := u) fun u item => u.erase item.module
  return batch

/-- Copies the artifact of `item` into the delta, in the transaction of the current batch. -/
private def indexItem (m : Maintainer) (st : LoopState) (item : WorkItem) : IO Unit := do
  -- The stat comes right before the read, so a crash never leaves a new `artifact` row with old
  -- data, and a change during the read makes the next check read the artifact again.
  let some stat ← artifactStat? item.path
    | return
  let content ← try IO.FS.readBinFileShared item.path catch _ => return
  match Ilean.decode content with
  | .ok (header, ilean) =>
    if ilean.module != item.module then
      m.cfg.log s!"skipping {item.path}: it holds the module {ilean.module}"
      return
    st.ix.writeModule ilean (some header.contentHash)
    st.upsertArtifactRow item.dirId item.module stat header.contentHash
  | .error .truncated | .error .hashMismatch =>
    if item.retries < 50 then
      st.retries.modify (·.push { item with retries := item.retries + 1 })
    else
      m.cfg.log s!"skipping {item.path}: its content does not match its hash"
  | .error e => m.cfg.log s!"skipping {item.path}: {e}"

private def handleCommand (m : Maintainer) (st : LoopState) (c : Command) : IO Unit := do
  try
    match c with
    | .artifactsChanged paths => artifactsChanged m st paths
    | .basesChanged paths => basesChanged m st paths
    | .prioritize modules => st.urgent.modify fun u => modules.foldl (init := u) (·.insert · ())
    | .fullScan => fullScan m st
  catch e =>
    m.cfg.log s!"reference index: {e}"
  finally
    m.state.atomically do modify fun s => { s with pending := s.pending - 1 }

private def reportProgress (m : Maintainer) (st : LoopState) : IO Unit := do
  if ← st.firstBuild.get then
    m.cfg.onProgress (some (← st.progress.get))

/-- The loop of the maintainer task while it holds the indexer lock. -/
private partial def loop (m : Maintainer) (st : LoopState) : IO Unit := do
  -- Handle all pending commands before the next batch.
  repeat
    let some c ← m.commands.tryRecv
      | break
    handleCommand m st c
  let batch ← st.takeBatch m.cfg.batchSize
  if !batch.isEmpty then
    st.ix.withBatch do
      for item in batch do
        indexItem m st item
    if ← st.firstBuild.get then
      st.progress.modify fun p => { p with done := p.done + batch.size }
      reportProgress m st
    loop m st
  else if !(← st.retries.get).isEmpty then
    IO.sleep 200
    let retries ← st.retries.modifyGet fun r => (r, #[])
    for item in retries do
      st.enqueue item
    loop m st
  else
    if ← st.firstBuild.get then
      st.ix.finishFirstBuild
      st.firstBuild.set false
      m.cfg.onProgress none
    st.ix.sweepDeltaIfDue
    -- A command that arrived in the meantime keeps the task busy.
    if ← trySetIdle m then
      let c ← IO.wait (← m.commands.recv)
      handleCommand m st c
    loop m st

/--
The maintainer task: waits for the indexer lock unless it holds it already, then runs a full scan
and the loop. When a watchdog gets the lock, the queue and the events of the previous owner are
gone, so the full scan finds their changes.
-/
private def run (m : Maintainer) (lock : IO.FS.Handle) : IO Unit := do
  unless ← m.isIndexer.atomically get do
    lock.lock
    m.isIndexer.atomically (set true)
  let db ← openDelta m.cfg.session.delta
  let st ← LoopState.new db
  fullScan m st
  reportProgress m st
  loop m st

/--
Starts the maintainer task for `cfg`. It writes the delta as soon as this watchdog gets the indexer
lock.
-/
def start (cfg : MaintainerConfig) : IO Maintainer := do
  -- The sorter of the first build writes large temporary files, which must not go to a tmpfs.
  setTempDirectory cfg.session.dir.toString
  -- The search path can name a directory several times: Lake and the sysroot both add the library
  -- directory of the toolchain, for example. As in module resolution, the first occurrence counts.
  let mut seen : Array String := #[]
  let mut libDirs := #[]
  for dir in cfg.libDirs do
    let real ← try pure (← IO.FS.realPath dir).toString catch _ => libDirKey none dir
    if seen.contains real then
      continue
    seen := seen.push real
    libDirs :=
      libDirs.push {
        path := dir
        key := ← libDirKey cfg.session.workspaceRoot? dir
        base := baseFileOf dir
      }
  let validBases ← libDirs.filterM fun d => d.base.pathExists
  let m : Maintainer := {
    cfg
    libDirs
    commands := ← Std.Channel.new
    isIndexer := ← Std.Mutex.new false
    state := ← Std.Mutex.new {}
    validBases := ← Std.Mutex.new (validBases.map (·.base))
  }
  -- Taking the lock here makes `whenIdle` wait for the task if no other watchdog indexes.
  let lock ← openLockFile (cfg.session.dir / s!"indexer-{cfg.session.key}.lock")
  if ← lock.tryLock then
    m.isIndexer.atomically (set true)
  let _ ←
    IO.asTask (prio := .dedicated) do
      try run m lock catch e => cfg.log s!"the reference index maintainer stopped: {e}"
  return m

end Maintainer

end Lean.Server.ReferenceIndex
