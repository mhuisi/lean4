import Lean.Server.ReferenceIndex

/-!
Tests the artifact records of the delta (`Artifacts`): the full scan with shadowed modules,
replaced and removed artifacts, the index directory of a workspace, file-watcher events, the records
of base files, and library directories that leave the search path or disappear.
-/

open Lean Server Lsp ReferenceIndex Storage SQLite System

def check (msg : String) (b : Bool) : IO Unit := do
  unless b do
    throw <| .userError s!"check failed: {msg}"

/-- An artifact with one definition `<module>.d` at line `line`. -/
def mkIlean (module : Name) (line : Nat) : Ilean :=
  let refs : Lsp.ModuleRefs :=
    Std.TreeMap.insert (α := RefIdent) (β := Lsp.RefInfo) {} (.const module.toString s!"{module}.d")
      { definition? := some (.mk ⟨⟨line, 0⟩, ⟨line, 1⟩⟩ none), usages := #[] }
  { module, directImports := #[], references := refs, decls := {} }

/-- Writes the artifact of `i` below `dir`, as `lean -i` does. -/
def writeArtifact (dir : FilePath) (i : Ilean) : IO Unit := do
  let path := modToFilePath dir i.module "ilean"
  IO.FS.createDirAll path.parent.get!
  i.write path

def sortModules (modules : Array Name) : Array String := (modules.map toString).qsort (· < ·)

def main : IO Unit :=
  IO.FS.withTempDir fun root => do
    let d1 := root / "d1"
    let d2 := root / "d2"
    writeArtifact d1 (mkIlean `A 1)
    writeArtifact d1 (mkIlean `S 1)
    writeArtifact d2 (mkIlean `B 2)
    writeArtifact d2 (mkIlean `S 2)
    -- The scan skips the index directory of a workspace.
    writeArtifact (d1 / indexDirName) (mkIlean `Skipped 1)
    let db ← Connection.open (root / "delta.db")
    createSchema db .delta
    let names ← InternTable.new db "name"
    let libDirs (dirs : Array FilePath) : IO (Array LibDir) :=
      dirs.mapM fun d => return { path := d, key := ← libDirKey (some root) d, base := d / "base" }
    -- A full scan that records each changed artifact with the content hash of its header.
    let scan (a : Artifacts) (label : String) : IO Artifacts := do
      let start ← db.withImmediateTransaction a.startScan
      let mut scan := start.scan
      let mut changed := #[]
      let mut removed := #[]
      for dir in start.scan.dirs do
        let (found, next) ← (start.artifacts.scanDir dir).run scan
        scan := next
        db.withImmediateTransaction do
          for f in found.changed do
            let .ok header ← Ilean.readHeader f.path
              | throw <| .userError s!"cannot read {f.path}"
            start.artifacts.record dir.id f.module { stat := f.stat, hash := header.contentHash }
          start.artifacts.finishDir found
        changed := changed ++ found.changed.map (·.module)
        removed := removed ++ found.removed.map fun r => (r.module.toString, r.isClaimedElsewhere)
      IO.println s!"{label}: {(sortModules changed, removed.qsort (·.1 < ·.1))}"
      return start.artifacts
    let a ← Artifacts.new db names (← libDirs #[d1, d2]) (some root)
    let a ← scan a "first scan"
    let a ← scan a "second scan"
    -- A new version gets a new file id, also with the same size and modification time.
    writeArtifact d1 (mkIlean `A 3)
    let a ← scan a "after a change"
    -- Without `S` in `d1`, the `S` of `d2` counts.
    IO.FS.removeFile (modToFilePath d1 `S "ilean")
    let a ← scan a "after a remove"
    let resolved? (p : FilePath) := return (← a.resolve? p).map (·.module)
    check "resolve" ((← resolved? (modToFilePath d2 `S "ilean")) == some `S)
    check "resolve a file that is not an artifact" (← resolved? (d1 / "X.txt")).isNone
    writeArtifact d1 (mkIlean `S 3)
    check "resolve a shadowed artifact" (← resolved? (modToFilePath d2 `S "ilean")).isNone
    -- The records of base files.
    let some id1 := a.dirId? 0
      | throw <| .userError "no id for d1"
    let some id2 := a.dirId? 1
      | throw <| .userError "no id for d2"
    let stat? ← FileStat.of? (root / "delta.db")
    db.withImmediateTransaction do
      a.setBaseFileStat id1 stat?
      a.setBaseFileStat id2 stat?
    check "base file records" ((← a.baseFileStat? id1) == stat? && (← a.baseFileStat? id2) == stat?)
    -- A directory that is no longer on the search path keeps its records while it exists.
    let a1 ← Artifacts.new db names (← libDirs #[d1]) (some root)
    let a1 ← scan a1 "without d2"
    check "the records of d2 stay" (← a1.baseFileStat? id2).isSome
    IO.FS.removeDirAll d2
    discard <| scan a1 "d2 gone"
    check "directory rows" ((← db.queryInt64? "SELECT count(*) FROM library_dir") == some 1)
    check "the base file record of a gone directory goes" (← a1.baseFileStat? id2).isNone
    check "the base file record of d1 stays" ((← a1.baseFileStat? id1) == stat?)
    db.close
    IO.println "artifacts ok"
