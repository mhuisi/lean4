import Lean.Server.ReferenceIndex

/-!
Tests the file handling of the reference index across processes, in particular on Windows (see
section 13.6 of the proposal for the index):

1. While this process holds a base file open and reads an artifact again and again, a second
   process replaces both. This process keeps its old view of the base file, a new open sees the new
   file, and each read of the artifact gives the old or the new artifact as a whole.
2. A killed watchdog releases its locks, so that the next session removes its live directory.
   Windows can release the locks with a short delay, so the test tries several times.
-/

open Lean Server Lsp ReferenceIndex SQLite

def mkIlean (line : Nat) : Ilean :=
  let refs : Lsp.ModuleRefs :=
    Std.TreeMap.insert (α := RefIdent) (β := Lsp.RefInfo) {} (.const "A" "A.d") {
      definition? := some (.mk ⟨⟨line, 0⟩, ⟨line, 1⟩⟩ none)
      usages := #[]
    }
  { module := `A, directImports := #[], references := refs, decls := {} }

def writeBase (path : System.FilePath) (line : Nat) : IO Unit := do
  let db ← Connection.open path
  db.exec "PRAGMA journal_mode = DELETE"
  createSchema db .base
  let ix ← Indexer.new db .base
  ix.withBatch (ix.writeModule (mkIlean line) (some 0))
  ix.finishFirstBuild
  db.close

def definitionLine? (db : Connection) : IO (Option Int64) :=
  db.queryInt64? "SELECT r.start_line FROM ref r JOIN ident i ON i.id = r.ident_id \
    JOIN name n ON n.id = i.name_id WHERE n.value = 'A.d'"

def lean : IO String := return (← IO.appPath).toString

/-- Replaces the base file once and the artifact many times. -/
def replacerScript : String :=
  "\ndef main (args : List String) : IO Unit := do\
    \n  let [dir] := args | throw (IO.userError \"usage: dir\")\
    \n  let dir : System.FilePath := dir\
    \n  IO.FS.replaceFile (dir / \"new.db\") (dir / \"core.db\")\
    \n  for i in [0:200] do\
    \n    let src := if i % 2 == 0 then dir / \"A2.ilean\" else dir / \"A1.ilean\"\
    \n    IO.FS.writeBinFile (dir / \"A.ilean.tmp\") (← IO.FS.readBinFile src)\
    \n    IO.FS.replaceFile (dir / \"A.ilean.tmp\") (dir / \"A.ilean\")\n"

def replacement : IO Unit :=
  IO.FS.withTempDir fun dir => do
    writeBase (dir / "core.db") 1
    writeBase (dir / "new.db") 2
    (mkIlean 1).write (dir / "A1.ilean")
    (mkIlean 2).write (dir / "A2.ilean")
    (mkIlean 1).write (dir / "A.ilean")
    IO.FS.writeFile (dir / "replacer.lean") replacerScript
    let old ← openBase (dir / "core.db")
    IO.println s!"before: {← definitionLine? old}"
    let child ←
      IO.Process.spawn {
        cmd := ← lean
        args := #["--run", (dir / "replacer.lean").toString, dir.toString]
      }
    let mut reads := 0
    let mut failures := #[]
    repeat
      let isDone := (← child.tryWait).isSome
      match ← Ilean.read (dir / "A.ilean") with
      | .ok (_, i) =>
        if i.module == `A then
          reads := reads + 1
      | .error e => failures := failures.push (toString e)
      if isDone then
        break
    IO.println s!"replacer: {← child.wait}"
    IO.println s!"artifact reads: {decide (reads > 0)}, failures: {failures}"
    IO.println s!"old connection: {← definitionLine? old}"
    IO.println s!"new open: {← definitionLine? (← openBase (dir / "core.db"))}"

/--
info: before: (some 1)
replacer: 0
artifact reads: true, failures: #[]
old connection: (some 1)
new open: (some 2)
-/
#guard_msgs in
#eval replacement

/-- Starts an index session, prints its live directory and waits until it is killed. -/
def sessionScript : String :=
  "\nimport Lean.Server.ReferenceIndex\
    \ndef main (args : List String) : IO Unit := do\
    \n  let [ws, sysroot] := args | throw (IO.userError \"usage: ws sysroot\")\
    \n  let s ← Lean.Server.ReferenceIndex.IndexSession.start ws sysroot\
    \n  IO.println s.liveDir\
    \n  (← IO.getStdout).flush\
    \n  IO.sleep 60000\n"

def killedSession : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let ws := dir / "ws"
    IO.FS.createDirAll ws
    IO.FS.writeFile (ws / "lakefile.toml") "name = \"ws\"\n"
    IO.FS.writeFile (dir / "session.lean") sessionScript
    let child ←
      IO.Process.spawn {
        cmd := ← lean
        args := #["--run", (dir / "session.lean").toString, ws.toString, (dir / "sysroot").toString]
        stdout := .piped
      }
    let liveDir : System.FilePath := (← child.stdout.getLine).trimAscii.copy
    IO.println s!"live directory of the child: {← liveDir.pathExists}"
    child.kill
    discard <| child.wait
    let mut isRemoved := false
    for _ in [0:50] do
      let s ← IndexSession.start ws (dir / "sysroot")
      s.stop
      if !(← liveDir.pathExists) then
        isRemoved := true
        break
      IO.sleep 100
    IO.println s!"removed after the kill: {isRemoved}"

/--
info: live directory of the child: true
removed after the kill: true
-/
#guard_msgs in
#eval killedSession
