/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Init.System.IO
import Lean.Server.Storage.Basic
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Extra
import Init.Data.ToString.Macro
import Init.System.Platform
import Init.Data.String.Search
import Init.Data.String.TakeDrop
import Init.Data.Range
import Init.While

/-!
# Workspace state

Server processes keep state for a workspace on disk, for example an index.

- In a Lake workspace that the process can write and that is not on a network file system, the
  state lives in a shared directory of the workspace, `.lake/<name>/`, which all server processes on
  the workspace use. Each process also gets a private directory in it (`live-<id>/`).
- Otherwise, each process uses a temporary session directory below the cache directory of the user
  (`lean/<name>/session-<id>/`), with its private directory in it, and deletes it at exit.

Locks:
- `owner.lock` in each private or session directory: held by its process while it runs.
- `live.lock` in the shared directory or the root of the session directories: held while a process
  creates its private directory or deletes the directories of processes that are gone. Lean cannot
  create and lock a file in one step, so without it a cleanup could delete the directory of a
  starting process.
- `users-<key>.lock` (shared) in the shared directory: held by each process that uses the shared
  files of `<key>`, for example the files of one toolchain. `cleanupUnusedKeys` deletes the files of
  a key when it can take this lock exclusively.
-/

namespace Lean.Server.Storage
open System

/-- The cache directory of the user, with the rule of Lake's `getSystemCacheHome?`. -/
public def systemCacheHome? : BaseIO (Option FilePath) := do
  if let some cacheHome ← IO.getEnv "XDG_CACHE_HOME" then
    return some (FilePath.mk cacheHome)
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

/-- Creates a new directory with a random name that starts with `pfx` in `parent`. -/
public def createUniqueDir (parent : FilePath) (pfx : String) : IO FilePath := do
  for _ in [0:100] do
    let n := (← IO.getRandomBytes 8).toUInt64LE!
    let dir := parent / (pfx ++ n.toBitVec.toHex)
    try
      IO.FS.createDir dir
      return dir
    catch
      | .alreadyExists .. => continue
      | e => throw e
  throw <| .userError s!"cannot create a unique directory in {parent}"

/-- Opens the lock file at `path` without changing it. -/
public def openLockFile (path : FilePath) : IO IO.FS.Handle := IO.FS.Handle.mk path .append

/-- Runs `act` while holding an exclusive lock on the file at `path`. -/
public def withLockFile {Result : Type} (path : FilePath) (act : IO Result) : IO Result := do
  let h ← openLockFile path
  h.lock
  try act finally h.unlock

/--
Whether this process can take an exclusive lock on the file at `path` at once. A `true` stays valid
only while no other process can take the lock. Thus the callers hold `live.lock`, under which
`WorkspaceSession.start` takes all owner and users locks.
-/
public def canLock (path : FilePath) : IO Bool := do
  let h ← try openLockFile path catch _ => return false
  if ← h.tryLock then
    h.unlock
    return true
  return false

/--
Deletes the subdirectories of `parent` whose names start with `pfx` and whose `owner.lock` no
process holds, because their owner is gone. The caller holds `live.lock` of `parent`.
-/
public def cleanupOrphans (parent : FilePath) (pfx : String) : IO Unit := do
  for e in ← parent.readDir do
    if ! e.fileName.startsWith pfx then
      continue
    if !(← e.path.isDir) then
      continue
    let lock := e.path / "owner.lock"
    if (← lock.pathExists) && !(← canLock lock) then
      continue
    -- On Windows, a directory with open files cannot be deleted. The next cleanup removes it.
    try IO.FS.removeDirAll e.path catch _ => pure ()

/-- The lock that the users of the shared files of `key` in `dir` hold. -/
public def usersLockFile (dir : FilePath) (key : String) : FilePath := dir / s!"users-{key}.lock"

/--
Deletes the shared files of the keys in `keys` other than `current` that no process uses:
`remove` deletes the files of a key, and then its users lock goes too. The caller holds `live.lock`,
so no other process starts to use a key in the meantime.
-/
public def cleanupUnusedKeys
    (dir : FilePath) (current : String) (keys : Array String) (remove : String → IO Unit)
    : IO Unit := do
  for key in keys do
    if key == current then
      continue
    let users := usersLockFile dir key
    if (← users.pathExists) && !(← canLock users) then
      continue
    remove key
    removeFileIfExists users

/--
Whether `path` is on a network file system. Checks the nearest existing ancestor if `path` does not
exist yet.
-/
public def isOnNetworkFileSystem (path : FilePath) : IO Bool := do
  let mut p := path
  repeat
    if ← p.pathExists then
      return ← IO.FS.isNetworkFileSystem p
    let some parent := p.parent
      | break
    if parent == p then
      break
    p := parent
  return false

/-- Whether `dir` holds a Lake workspace. -/
public def isLakeWorkspace (dir : FilePath) : BaseIO Bool := do
  return (← (dir / "lakefile.lean").pathExists) || (← (dir / "lakefile.toml").pathExists)

/-- The state directories of one server process for a workspace. -/
public structure WorkspaceSession where
  /-- The shared directory in the workspace, or the session directory of a temporary state. -/
  dir : FilePath
  /-- The workspace root, if the state lives in the workspace. -/
  workspaceRoot? : Option FilePath
  /-- The private directory of this process. -/
  privateDir : FilePath
  /-- The session directory of a temporary state, which `stop` deletes. -/
  sessionDir? : Option FilePath
  /-- Locks that the process holds while it runs. -/
  locks : Array IO.FS.Handle

/-- Where and how a process keeps state for a workspace. -/
public structure WorkspaceStateConfig where
  /-- The name of the shared directory below `.lake`, and of the root of session directories. -/
  name : String
  /-- The key of the shared files that this process uses, for its users lock. -/
  key : String
  /--
  Deletes the shared files of the keys other than `key` that no process uses, with
  `cleanupUnusedKeys`. `start` calls it with the shared directory while it holds `live.lock`, so
  that no process starts to use one of these keys in the meantime.
  -/
  cleanup : FilePath → IO Unit
  /--
  The root of temporary session directories, instead of `lean/<name>` below the cache directory of
  the user if that is local, else below a new directory in the temporary directory of the system.
  Tests set it, so that they do not write into the cache directory of the user.
  -/
  sessionsRoot? : Option FilePath

namespace WorkspaceSession

/--
Starts the session of a server process in `cwd`. Deletes the private directories of processes that
are gone.

Shared state uses WAL, which needs shared memory on one host and reliable locks. On a network file
system, the process thus uses a temporary session: below the cache directory if that is local, else
in a new private directory in the temporary directory of the system. A workspace that the process
cannot write, for example a read-only checkout, also gets a temporary session.
-/
public def start (cwd : FilePath) (cfg : WorkspaceStateConfig) : IO WorkspaceSession := do
  let shared := cwd / ".lake" / cfg.name
  if (← isLakeWorkspace cwd) && !(← isOnNetworkFileSystem cwd) then
    try
      IO.FS.createDirAll shared
      return ← withLockFile (shared / "live.lock") do
        cleanupOrphans shared "live-"
        cfg.cleanup shared
        let users ← openLockFile (usersLockFile shared cfg.key)
        users.lock (exclusive := false)
        let privateDir ← createUniqueDir shared "live-"
        let owner ← openLockFile (privateDir / "owner.lock")
        owner.lock
        pure {
          dir := shared
          workspaceRoot? := some cwd
          privateDir
          sessionDir? := none
          locks := #[users, owner]
        }
    catch
      -- `EACCES` and `EROFS`: the process cannot write the workspace.
      | .permissionDenied .. => pure ()
      | e => throw e
  let localCache? ←
    (← systemCacheHome?).filterM fun cache => return !(← isOnNetworkFileSystem cache)
  let root ←
    match cfg.sessionsRoot?, localCache? with
    | some r, _ => pure r
    | none, some cache => pure (cache / "lean" / cfg.name)
    | none, none => pure ((← IO.FS.createTempDir) / "lean" / cfg.name)
  IO.FS.createDirAll root
  withLockFile (root / "live.lock") do
    cleanupOrphans root "session-"
    let sessionDir ← createUniqueDir root "session-"
    let owner ← openLockFile (sessionDir / "owner.lock")
    owner.lock
    let privateDir := sessionDir / "live"
    IO.FS.createDir privateDir
    pure {
      dir := sessionDir
      workspaceRoot? := none
      privateDir
      sessionDir? := some sessionDir
      locks := #[owner]
    }

/-- Releases the locks and deletes the private directory, and the session directory if any. -/
public def stop (s : WorkspaceSession) : BaseIO Unit := do
  for h in s.locks do
    discard <| h.unlock.toBaseIO
  discard <| (IO.FS.removeDirAll s.privateDir).toBaseIO
  if let some dir := s.sessionDir? then
    discard <| (IO.FS.removeDirAll dir).toBaseIO

end WorkspaceSession

end Lean.Server.Storage
