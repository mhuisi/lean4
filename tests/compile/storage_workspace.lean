import Lean.Server.Storage

/-!
Tests the state directories of server processes: the shared directory of a Lake workspace with
private directories, the cleanup of the directories of processes that are gone and of the files of
keys without users, and temporary session directories outside a workspace and in a workspace that
the process cannot write.
-/

open Lean Server Storage System

def check (msg : String) (b : Bool) : IO Unit := do
  unless b do
    throw <| .userError s!"check failed: {msg}"

/-- A state named `state` whose shared files are `data-<key>`. -/
def cfg (tmp : FilePath) (key : String) : WorkspaceStateConfig where
  name := "state"
  key
  cleanup dir := do
    let keys := (← dir.readDir).filterMap fun e => (e.fileName.dropPrefix? "data-").map (·.toString)
    cleanupUnusedKeys dir key keys fun k => IO.FS.removeFile (dir / s!"data-{k}")
  sessionsRoot? := some (tmp / "sessions")

def main : IO Unit :=
  IO.FS.withTempDir fun tmp => do
    let ws := tmp / "ws"
    IO.FS.createDirAll ws
    IO.FS.writeFile (ws / "lakefile.toml") "name = \"ws\"\n"
    let shared := ws / ".lake" / "state"
    -- The private directory of a process that is gone, and the files of two other keys.
    IO.FS.createDirAll (shared / "live-dead")
    IO.FS.writeFile (shared / "live-dead" / "owner.lock") ""
    IO.FS.writeFile (shared / "data-unused") ""
    IO.FS.writeFile (shared / "data-used") ""
    let used ← IO.FS.Handle.mk (usersLockFile shared "used") .append
    used.lock (exclusive := false)
    let s1 ← WorkspaceSession.start ws (cfg tmp "mine")
    check "shared directory" (s1.dir == shared && s1.workspaceRoot? == some ws)
    check "private directory" (s1.sessionDir?.isNone && (← s1.privateDir.isDir))
    check "orphan removed" !(← (shared / "live-dead").pathExists)
    check "key without users removed" !(← (shared / "data-unused").pathExists)
    check "key with a user kept" (← (shared / "data-used").pathExists)
    -- A second process gets its own private directory, and the key of the first one stays.
    IO.FS.writeFile (shared / "data-mine") ""
    let s2 ← WorkspaceSession.start ws (cfg tmp "other")
    check "own private directory" (s2.privateDir != s1.privateDir && (← s1.privateDir.isDir))
    check "the key of a running process stays" (← (shared / "data-mine").pathExists)
    s2.stop
    check "stop removes the private directory" !(← s2.privateDir.pathExists)
    s1.stop
    -- After their last users stopped, keys go away at the next start.
    used.unlock
    let s3 ← WorkspaceSession.start ws (cfg tmp "third")
    check "keys without users removed"
      (!(← (shared / "data-mine").pathExists) && !(← (shared / "data-used").pathExists))
    s3.stop
    -- Outside a Lake workspace, the process uses a temporary session directory.
    let other := tmp / "other"
    IO.FS.createDirAll other
    let s4 ← WorkspaceSession.start other (cfg tmp "x")
    check "session directory" (s4.sessionDir?.isSome && s4.workspaceRoot?.isNone)
    check "below the root of sessions" (s4.dir.parent == some (tmp / "sessions"))
    check "private directory in it" (← s4.privateDir.isDir)
    s4.stop
    check "session directory removed" !(← s4.dir.pathExists)
    -- A Lake workspace that the process cannot write also gets a temporary session.
    let readOnly := tmp / "read-only"
    IO.FS.createDirAll (readOnly / ".lake")
    IO.FS.writeFile (readOnly / "lakefile.toml") "name = \"read-only\"\n"
    IO.setAccessRights (readOnly / ".lake") { user := { read := true, execution := true } }
    -- Root and Windows ignore these rights. Then the test cannot make the workspace read-only.
    let isReadOnly := !(← (IO.FS.createDir (readOnly / ".lake" / "probe")).toBaseIO).isOk
    if isReadOnly then
      let s5 ← WorkspaceSession.start readOnly (cfg tmp "y")
      check "read-only workspace" (s5.sessionDir?.isSome && s5.workspaceRoot?.isNone)
      s5.stop
    IO.setAccessRights (readOnly / ".lake") {
      user := { read := true, write := true, execution := true }
    }
    check "helpers" ((← isLakeWorkspace ws) && !(← isLakeWorkspace other))
    IO.println "workspace state ok"
