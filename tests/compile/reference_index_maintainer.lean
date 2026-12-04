import Lean.Server.ReferenceIndex

/-!
Tests the maintenance of the delta of the reference index: the full stat scan over two library
directories, one with a base file, the first build, file-watcher events for changed, equal and
missing artifacts, removed artifacts, a replaced base file, shadowed modules, and the cleanup of old
deltas and of the live directories of crashed sessions.
-/

open Lean Server Lsp ReferenceIndex SQLite

/-- Runs `act` for a request that nobody cancels. -/
def uncancelled {Result : Type} (act : CancellableM Result) : IO Result := do
  match ← CancellableM.run (← RequestCancellationToken.new) act with
  | .ok result => return result
  | .error _ => throw <| .userError "the request was cancelled"

def check (msg : String) (b : Bool) : IO Unit := do
  unless b do
    throw <| .userError s!"check failed: {msg}"

/-- An artifact with one definition `<module>.d` at line `line`. -/
def mkIlean (module : Name) (line : Nat) : Ilean :=
  let refs : Lsp.ModuleRefs :=
    Std.TreeMap.insert (α := RefIdent) (β := Lsp.RefInfo) {} (.const module.toString s!"{module}.d")
      { definition? := some (.mk ⟨⟨line, 0⟩, ⟨line, 1⟩⟩ none), usages := #[] }
  { module, directImports := #[], references := refs, decls := {} }

def writeArtifact (dir : System.FilePath) (i : Ilean) : IO Unit := do
  let path := modToFilePath dir i.module "ilean"
  IO.FS.createDirAll path.parent.get!
  i.write path

/-- Writes a base file for `ileans` to `dir/lean-index/core.db`, through a rename. -/
def writeBase (dir : System.FilePath) (ileans : Array Ilean) : IO Unit := do
  IO.FS.createDirAll (dir / "lean-index")
  let tmp := dir / "lean-index" / "core.db.tmp"
  let db ← Connection.open tmp
  db.exec "PRAGMA journal_mode = DELETE"
  createSchema db .base
  let ix ← Indexer.new db .base
  ix.withBatch do
    for i in ileans do
      ix.writeModule i (some (Ilean.encodeBody i).hash)
  ix.finishFirstBuild
  db.close
  IO.FS.replaceFile tmp (dir / "lean-index" / "core.db")

/-- The modules that the delta holds, with the line of their definition, or `none` without data. -/
def deltaModules (path : System.FilePath) : IO (Array String) := do
  let db ← Connection.open path (readOnly := true)
  let st ←
    db.prepare "SELECT n.value, (SELECT min(start_line) FROM ref r WHERE r.module_id = m.id) \
      FROM module m JOIN name n ON n.id = m.name_id ORDER BY n.value"
  let mut result := #[]
  while ← st.step do
    result := result.push s!"{← st.columnText 0}:{← st.columnInt64? 1}"
  return result

/-- The line of the definition of `<module>.d` in the index. -/
def definitionLine? (idx : ReferenceIndex) (module : Name) : IO (Option Nat) :=
  uncancelled <| idx.withSession
    (onError := fun _ _ => pure ())
    fun s => do
      return (← s.definitionOf? (.const module.toString s!"{module}.d")).map (·.range.start.line)

def waitIdle (m : Maintainer) : IO Unit := do IO.wait (← m.whenIdle)

def test : IO Unit :=
  IO.FS.withTempDir fun tmp => do
    let ws := tmp / "ws"
    IO.FS.createDirAll ws
    IO.FS.writeFile (ws / "lakefile.toml") "name = \"ws\"\n"
    let l1 := ws / ".lake" / "build" / "lib" / "lean"
    let l2 := tmp / "pkg" / "lib"
    IO.FS.createDirAll l1
    IO.FS.createDirAll l2
    -- L1: A and S (S also in L2, where L1 shadows it). L2: B (equal to the base), C (differs), S.
    writeArtifact l1 (mkIlean `A 1)
    writeArtifact l1 (mkIlean `S 1)
    writeArtifact l2 (mkIlean `B 2)
    writeArtifact l2 (mkIlean `C 3)
    writeArtifact l2 (mkIlean `S 2)
    writeBase l2 #[mkIlean `B 2, mkIlean `C 30, mkIlean `D 40]
    -- The delta of another toolchain that no server uses, one that a server uses, and the live
    -- directory of a crashed session.
    let indexDir := ws / ".lake" / "lean-index"
    IO.FS.createDirAll (indexDir / "live-dead")
    IO.FS.writeFile (indexDir / "live-dead" / "owner.lock") ""
    IO.FS.writeFile (indexDir / "core-unused.db") ""
    IO.FS.writeFile (indexDir / "core-used.db") ""
    let used ← IO.FS.Handle.mk (indexDir / "users-used.lock") .append
    used.lock (exclusive := false)

    let session ← IndexSession.start ws (tmp / "sysroot")
    check "live directory" (← session.live.pathExists)
    check "orphan removed" !(← (indexDir / "live-dead").pathExists)
    check "unused delta removed" !(← (indexDir / "core-unused.db").pathExists)
    check "used delta kept" (← (indexDir / "core-used.db").pathExists)
    -- The handle must stay alive: dropping it closes the file and releases the lock.
    used.unlock
    let progress ← IO.mkRef (#[] : Array String)
    let m ←
      Maintainer.start {
        session
        libDirs := #[l1, l2]
        log := fun msg => IO.eprintln msg
        onProgress := fun p? =>
          progress.modify (·.push (match p? with
            | some p => s!"{p.done}/{p.total}"
            | none => "done"))
        batchSize := 2
      }
    waitIdle m
    IO.println s!"progress: {← progress.get}"
    IO.println s!"delta: {← deltaModules session.delta}"
    let idx ← ReferenceIndex.new m.layers
    for mod in [`A, `B, `C, `D, `S] do
      IO.println s!"{mod}: {← definitionLine? idx mod}"

    -- C changes; B changes to differ from the base; A is written again with the same content.
    writeArtifact l2 (mkIlean `C 31)
    writeArtifact l2 (mkIlean `B 20)
    writeArtifact l1 (mkIlean `A 1)
    m.send (.artifactsChanged #[
      modToFilePath l2 `C "ilean", modToFilePath l2 `B "ilean",
      modToFilePath l1 `A "ilean"
    ])
    waitIdle m
    IO.println s!"after changes: {← deltaModules session.delta}"
    -- C becomes equal to the base again, so the delta drops it.
    writeArtifact l2 (mkIlean `C 30)
    m.send (.artifactsChanged #[modToFilePath l2 `C "ilean"])
    waitIdle m
    IO.println s!"C equals the base: {← deltaModules session.delta}"
    -- An event for a missing artifact changes nothing; the next full scan removes it.
    IO.FS.removeFile (modToFilePath l2 `B "ilean")
    IO.FS.removeFile (modToFilePath l1 `A "ilean")
    m.send (.artifactsChanged #[modToFilePath l2 `B "ilean", modToFilePath l1 `A "ilean"])
    waitIdle m
    IO.println s!"after deletes: {← deltaModules session.delta}"
    m.send .fullScan
    waitIdle m
    IO.println s!"after the full scan: {← deltaModules session.delta}"
    for mod in [`A, `B, `C] do
      IO.println s!"{mod}: {← definitionLine? idx mod}"

    -- A new base file for L2 that differs from all artifacts.
    writeBase l2 #[mkIlean `B 200, mkIlean `C 300, mkIlean `D 400]
    m.send (.basesChanged #[l2 / "lean-index" / "core.db"])
    waitIdle m
    IO.println s!"after the new base: {← deltaModules session.delta}"
    for mod in [`B, `C, `D] do
      IO.println s!"{mod}: {← definitionLine? idx mod}"

    -- The full scan trusts an artifact whose stat equals its `artifact` row. Here, the delta claims
    -- another hash for S, which models a rewrite in place with the same stat.
    let fake :=
      "UPDATE artifact SET content_hash = 1 WHERE module_name_id = \
        (SELECT id FROM name WHERE value = 'S')"
    let hashOfS? (db : Connection) : IO (Option Int64) :=
      db.queryInt64? "SELECT a.content_hash FROM artifact a JOIN name n ON n.id = a.module_name_id \
        WHERE n.value = 'S'"
    let db ← Connection.open session.delta
    db.setBusyTimeout 10000
    db.exec fake
    m.send .fullScan
    waitIdle m
    IO.println s!"same stat: hash checked {(← hashOfS? db) != some 1}"
    -- `lean -i` replaces an artifact with a new file, so its stat changes also for the same
    -- content.
    writeArtifact l1 (mkIlean `S 1)
    m.send .fullScan
    waitIdle m
    IO.println s!"replaced artifact: hash checked {(← hashOfS? db) != some 1}"
    db.close

    -- A directory that is on the search path several times counts once. Lake and the sysroot both
    -- add the library directory of the toolchain, for example.
    let ws4 := tmp / "ws4"
    IO.FS.createDirAll ws4
    IO.FS.writeFile (ws4 / "lakefile.toml") "name = \"ws4\"\n"
    let l3 := tmp / "pkg3" / "lib"
    IO.FS.createDirAll l3
    writeArtifact l3 (mkIlean `E 5)
    writeArtifact l3 (mkIlean `F 6)
    writeBase l3 #[mkIlean `E 5]
    let session4 ← IndexSession.start ws4 (tmp / "sysroot")
    let m4 ←
      Maintainer.start {
        session := session4
        libDirs := #[l3, l3 / ".", l3]
        log := fun _ => pure ()
        onProgress := fun _ => pure ()
      }
    waitIdle m4
    m4.send .fullScan
    waitIdle m4
    let db4 ← Connection.open session4.delta (readOnly := true)
    let dirs? ← db4.queryInt64? "SELECT count(*) FROM library_dir"
    let artifacts? ← db4.queryInt64? "SELECT count(*) FROM artifact"
    db4.close
    IO.println s!"duplicate directories: {dirs?} directories, {artifacts?} artifacts, \
      {m4.layers.size} layers"

    -- A second session on the same workspace waits for the indexer lock.
    let session2 ← IndexSession.start ws (tmp / "sysroot")
    let m2 ←
      Maintainer.start {
        session := session2
        libDirs := #[l1, l2]
        log := fun _ => pure ()
        onProgress := fun _ => pure ()
      }
    IO.sleep 100
    check "second maintainer does not index" !(← m2.isIndexer)
    -- It waits for the indexer lock, so its `whenIdle` finishes at once.
    IO.wait (← m2.whenIdle)
    -- A base file that appears later: the indexer drops the module that it holds from the delta,
    -- and the readers of both sessions find it in the base file.
    writeBase l1 #[mkIlean `S 1]
    m.send (.basesChanged #[l1 / "lean-index" / "core.db"])
    waitIdle m
    IO.println s!"after a new base in L1: {← deltaModules session.delta}"
    let idx2 ← ReferenceIndex.new m2.layers
    IO.println s!"S: {← definitionLine? idx `S}, in the second session: {← definitionLine? idx2 `S}"
    check "second session has its own live layer" (session2.live != session.live)
    session2.stop

    -- Sessions with other toolchains use other deltas. A delta of another toolchain goes away only
    -- when no session uses it.
    let other1 ← IndexSession.start ws (tmp / "sysroot1")
    let other2 ← IndexSession.start ws (tmp / "sysroot2")
    IO.FS.writeFile other1.delta ""
    check "other toolchains have other deltas"
      (other1.delta != session.delta && other1.delta != other2.delta)
    check "a delta in use stays" (← other1.delta.pathExists)
    other1.stop
    let other3 ← IndexSession.start ws (tmp / "sysroot3")
    check "an unused delta goes away" !(← other1.delta.pathExists)
    check "the delta of a running session stays" (← session.delta.pathExists)
    other2.stop
    other3.stop

    -- A workspace without a lakefile uses a temporary delta in a session directory.
    let other := tmp / "other"
    IO.FS.createDirAll other
    let session3 ←
      IndexSession.start other (tmp / "sysroot") (sessionsRoot? := some (tmp / "sessions"))
    check "session directory" (session3.sessionDir?.isSome && (← session3.live.pathExists))
    session3.stop
    check "session directory removed" !(← session3.dir.pathExists)
    IO.println "sessions ok"

/-- The maintainer tasks run until the process exits, as in the server. -/
def main : IO Unit := do
  let code ← try test; pure 0 catch e => IO.println s!"error: {e}"; pure 1
  (← IO.getStdout).flush
  IO.Process.forceExit code
