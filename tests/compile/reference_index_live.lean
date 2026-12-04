import Lean.Server.ReferenceIndex

/-!
Tests the live layer of the reference index: batches and final writes of document versions,
outdated writes from old reporting tasks and old workers, stable numbers of local variables, the
eager cleanup of dictionaries, deletes after a crash, and concurrent writers, also of one module.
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

def loc (line c : Nat) (parent? : Option String := none) : RefInfo.Location :=
  .mk ⟨⟨line, c⟩, ⟨line, c + 1⟩⟩ parent?

def mkIlean (module : Name) (entries : List (RefIdent × Lsp.RefInfo)) : Ilean := {
  module
  directImports := #[]
  references := Std.TreeMap.ofList entries compare
  decls := {}
}

def showRefs (idx : ReferenceIndex) (ident : RefIdent) : IO String :=
  uncancelled <| idx.withSession
    (onError := fun _ _ => pure ())
    fun s => do
      let r :=
        (← s.references ident (includeDefinition := true) (limit := 100000)
          (keep := fun _ => pure true)).locations
      return toString <|
        (r.map fun l => s!"{l.module}@{l.range.start.line}:{l.range.start.character}").qsort (· < ·)

def unusedEntries (db : Connection) : IO (Int64 × Int64) := do
  let names? ←
    db.queryInt64? "SELECT count(*) FROM name WHERE id NOT IN (\
      \n    SELECT name_id FROM module UNION SELECT module_name_id FROM ident\
      \n    UNION SELECT name_id FROM ident WHERE name_id IS NOT NULL\
      \n    UNION SELECT parent_name_id FROM ref WHERE parent_name_id IS NOT NULL\
      \n    UNION SELECT name_id FROM decl UNION SELECT imported_name_id FROM module_import\
      \n    UNION SELECT module_name_id FROM worker_final)"
  let idents? ←
    db.queryInt64? "SELECT count(*) FROM ident WHERE id NOT IN (SELECT ident_id FROM ref)"
  return (names?.getD (-1), idents?.getD (-1))

/-- Waits until `w` has handled all earlier writes. -/
def waitFor (w : LiveWriter) : IO Unit := do IO.wait (← w.flush)

/-- Whether the worker `workerId` finalized version `version` of `module` or a newer one. -/
def hasFinalVersion (db : Connection) (module : Name) (workerId version : Nat) : IO Bool := do
  return (← finalizedVersion? db module workerId).any (version ≤ ·)

def main : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let path := dir / "core.db"
    let db ← Connection.open path
    configureMutable db .live (cacheKiB := 512)
    createSchema db .live
    let idx ← ReferenceIndex.new #[{ kind := .live, path }]
    -- The writers log failed writes from their tasks, so the log goes into a mutex.
    let errors ← Std.Mutex.new (#[] : Array String)
    let openWriter (worker : Nat) (module : Name) : IO LiveWriter :=
      LiveWriter.open path worker module fun msg => errors.atomically (modify (·.push msg))
    let w1 ← openWriter 1 `M
    let f := RefIdent.const "M" "M.f"
    -- Two batches of version 1 with the same local variable.
    w1.startVersion 1
    w1.appendBatch 1
      (mkIlean `M [
        (f, { definition? := some (loc 0 4), usages := #[] }),
        (.fvar "M" "_uniq.7", { definition? := some (loc 1 2 "M.f"), usages := #[loc 1 6 "M.f"] })
      ])
    w1.appendBatch 1
      (mkIlean `M [
        (.fvar "M" "_uniq.7", { definition? := none, usages := #[loc 2 3 "M.f"] }),
        (.fvar "M" "_uniq.9", { definition? := some (loc 3 2 "M.f"), usages := #[] })
      ])
    waitFor w1
    let x ←
      uncancelled <| idx.withSession
        (onError := fun _ _ => pure ())
        fun s => do
          let found ← s.findAt `M ⟨2, 3⟩
          return found.map (·.ident)
    IO.println s!"local variables: \
      {x.map fun
        | .fvar m n => s!"{m}/{n}"
        | .const m n => s!"{m}.{n}"}"
    IO.println s!"references of local 0: {← showRefs idx (.fvar "M" "0")}"
    check "not final" !(← hasFinalVersion db `M 1 1)
    -- The final write replaces all rows.
    w1.writeFinal 1
      (mkIlean `M [
        (f, { definition? := some (loc 0 4), usages := #[loc 5 0 "M.g"] }),
        (.fvar "M" "_uniq.7", { definition? := some (loc 1 2 "M.f"), usages := #[] })
      ])
    waitFor w1
    check "final" (← hasFinalVersion db `M 1 1)
    IO.println s!"after the final write: {← showRefs idx f}, {← showRefs idx (.fvar "M" "0")}"
    check "no unused entries after the final write" ((← unusedEntries db) == (0, 0))
    -- Outdated writes are dropped.
    w1.appendBatch 0 (mkIlean `M [(f, { definition? := none, usages := #[loc 9 9] })])
    w1.writeFinal 0 (mkIlean `M [(f, { definition? := none, usages := #[loc 9 9] })])
    waitFor w1
    IO.println s!"after outdated writes: {← showRefs idx f}"
    -- Version 2 renames the declaration and has fewer local variables.
    w1.startVersion 2
    waitFor w1
    check "not final after a new version" !(← hasFinalVersion db `M 1 2)
    w1.writeFinal 2
      (mkIlean `M [(.const "M" "M.f2", { definition? := some (loc 0 4), usages := #[] })])
    waitFor w1
    IO.println s!"version 2: {← showRefs idx f}, {← showRefs idx (.const "M" "M.f2")}"
    check "no unused entries after renames" ((← unusedEntries db) == (0, 0))
    -- A restarted worker starts with the same document version. The writes of the old worker are
    -- dropped.
    let w2 ← openWriter 2 `M
    w2.startVersion 2
    waitFor w2
    w1.appendBatch 2 (mkIlean `M [(f, { definition? := none, usages := #[loc 7 7] })])
    waitFor w1
    w2.writeFinal 2 (mkIlean `M [(f, { definition? := some (loc 0 0), usages := #[] })])
    waitFor w2
    check "new worker final" (← hasFinalVersion db `M 2 2)
    IO.println s!"after the restart: {← showRefs idx f}"
    -- A crash of the old worker deletes nothing of the new worker.
    deleteWorkerRows path 1
    IO.println s!"after a crash of worker 1: {← showRefs idx f}"
    deleteWorkerRows path 2
    IO.println s!"after a crash of worker 2: {← showRefs idx f}"
    check "no unused entries after the crash" ((← unusedEntries db) == (0, 0))
    -- A version whose header setup failed is final without rows, so lower layers stay visible.
    let w3 ← openWriter 3 `F
    let fIlean := mkIlean `F [(.const "F" "F.f", { definition? := some (loc 0 0), usages := #[] })]
    w3.startVersion 4
    w3.appendBatch 4 fIlean
    w3.failSetup
    w3.startVersion 4
    w3.appendBatch 4 fIlean
    w3.writeFinal 4 fIlean
    waitFor w3
    check "final without rows" (← hasFinalVersion db `F 3 4)
    check "no module row"
      (← uncancelled <|
        idx.withSession (onError := fun _ _ => pure ()) fun s => return (← s.owner? `F).isNone)
    -- A header setup that fails while a version starts leaves no module row either.
    for i in [0:20] do
      let module := Name.mkSimple s!"G{i}"
      let w ← openWriter (60 + i) module
      let t ← IO.asTask (prio := .dedicated) (w.startVersion 1)
      w.failSetup
      discard <| IO.wait t
      waitFor w
      check s!"no module row after a failed setup {i}"
        (← uncancelled <| idx.withSession
          (onError := fun _ _ => pure ())
          fun s => return (← s.owner? module).isNone)
    -- A batch of an outdated version does not change the numbers of the local variables of the
    -- current version. `_uniq.0` sorts first, so new numbers would swap the two variables.
    let w4 ← openWriter 40 `L
    w4.startVersion 2
    w4.appendBatch 2
      (mkIlean `L [(.fvar "L" "_uniq.5", { definition? := some (loc 0 0 "L.f"), usages := #[] })])
    w4.appendBatch 1
      (mkIlean `L [(.fvar "L" "_uniq.9", { definition? := some (loc 9 0 "L.f"), usages := #[] })])
    w4.appendBatch 2
      (mkIlean `L [
        (.fvar "L" "_uniq.0", { definition? := some (loc 1 0 "L.f"), usages := #[] }),
        (.fvar "L" "_uniq.5", { definition? := none, usages := #[loc 2 0 "L.f"] })
      ])
    waitFor w4
    IO.println s!"after an outdated batch: {← showRefs idx (.fvar "L" "0")}"
    -- A late write of an older worker does not take the module from a newer worker.
    let older ← openWriter 50 `R
    let newer ← openWriter 51 `R
    let r := RefIdent.const "R" "R.f"
    newer.startVersion 1
    newer.writeFinal 1 (mkIlean `R [(r, { definition? := some (loc 0 1), usages := #[] })])
    waitFor newer
    older.startVersion 3
    older.writeFinal 3 (mkIlean `R [(r, { definition? := some (loc 0 9), usages := #[] })])
    waitFor older
    IO.println s!"after a late write of an older worker: {← showRefs idx r}, \
      newer worker final: {← hasFinalVersion db `R 51 1}"
    -- Concurrent writers of different modules.
    let tasks ←
      (List.range 8).mapM fun i =>
        IO.asTask (prio := .dedicated) do
          let w ← openWriter (10 + i) (Name.mkSimple s!"N{i}")
          for v in [0:20] do
            w.startVersion v
            w.appendBatch v
              (mkIlean (Name.mkSimple s!"N{i}")
                [(.const s!"N{i}" "x", { definition? := some (loc v 0), usages := #[] })])
            w.writeFinal v
              (mkIlean (Name.mkSimple s!"N{i}")
                [(.const s!"N{i}" "x", { definition? := some (loc v 1), usages := #[] })])
          w.startVersion 20
          w.writeFinal 20
            (mkIlean (Name.mkSimple s!"N{i}")
              [(.const s!"N{i}" "x", { definition? := some (loc 20 1), usages := #[] })])
          waitFor w
    for t in tasks do
      MonadExcept.ofExcept t.get
    for i in [0:8] do
      check s!"writer {i}" (← hasFinalVersion db (Name.mkSimple s!"N{i}") (10 + i) 20)
    IO.println "concurrent writers ok"
    -- One writer that the reporting tasks of several document versions use at the same time.
    let shared ← openWriter 30 `S
    let x := RefIdent.const "S" "S.x"
    let tasks ←
      (List.range 8).mapM fun v =>
        IO.asTask (prio := .dedicated) do
          for _ in [0:10] do
            shared.startVersion v
            shared.appendBatch v
              (mkIlean `S [
                (x, { definition? := some (loc v 0), usages := #[] }),
                (.fvar "S" s!"_uniq.{v}", { definition? := some (loc v 2 "S.x"), usages := #[] })
              ])
            shared.writeFinal v (mkIlean `S [(x, { definition? := some (loc v 1), usages := #[] })])
    for t in tasks do
      MonadExcept.ofExcept t.get
    waitFor shared
    check "shared writer final" (← hasFinalVersion db `S 30 7)
    check "no unused entries after the shared writer" ((← unusedEntries db) == (0, 0))
    IO.println s!"shared writer: {← showRefs idx x}"
    check "no failed writes" (← errors.atomically get).isEmpty
    -- A failed write goes to the log, and the writer goes on with the next write.
    let failed ← Std.Mutex.new (#[] : Array String)
    let w5 ← LiveWriter.open path 70 `E fun msg => failed.atomically (modify (·.push msg))
    let eIlean := mkIlean `E [(.const "E" "E.e", { definition? := some (loc 0 0), usages := #[] })]
    db.exec "ALTER TABLE worker_final RENAME TO hidden"
    w5.startVersion 1
    w5.writeFinal 1 eIlean
    waitFor w5
    db.exec "ALTER TABLE hidden RENAME TO worker_final"
    w5.startVersion 2
    w5.writeFinal 2 eIlean
    waitFor w5
    let logged ← failed.atomically get
    check "the failed write is logged"
      (logged.size == 1 && logged.all (·.startsWith "cannot write the reference index"))
    check "the next write works" (← hasFinalVersion db `E 70 2)
