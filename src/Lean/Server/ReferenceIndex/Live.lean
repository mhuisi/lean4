/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Indexer
public import Std.Sync.Mutex
import Init.Data.ToString.Macro
import Init.While

public section

/-!
# Live layer

Each file worker writes the current data of its open file into the live layer of its watchdog.
The `module` row of the file holds the ID of the worker that owns the rows, their document version,
and whether the worker wrote all rows of that version (`is_final`). The table `worker_final` holds
the last version that the worker finalized, also when its header setup failed and it wrote no rows.

- A new document version deletes the rows of the module and sets the worker ID and the version.
- Each reported batch of info trees appends rows. A write from an outdated reporting task or from
  an older worker is dropped. Worker IDs grow, so an old worker that still writes after a restart
  never takes the module from its successor.
- The final write of a version replaces all rows of the module and sets `is_final`.
- Local variables get numbers in the order in which the worker first reports them in a version,
  so all batches of the version use the same `ident` rows.
- Each final write and each delete removes the entries of `ident` and `name` that no row uses.
- After a failed header setup, the worker writes no rows, and its final writes only record the
  version in `worker_final`.
-/

namespace Lean.Server.ReferenceIndex
open Lean.SQLite

/-- The state of a `LiveWriter`. -/
structure LiveWriter.State where
  /-- Whether the header setup of the file failed. The writer then writes no rows. -/
  setupFailed : Bool := false
  /-- The document version whose local variables `locals` numbers. -/
  version : Nat := 0
  /-- The numbers of the local variables of `version`. -/
  locals : Std.TreeMap String Nat := {}

/-- The writer of one file worker for its module in the live layer. -/
structure LiveWriter where
  ix : Indexer
  workerId : Nat
  module : Name
  selectOwner : Statement
  setOwner : Statement
  setFinal : Statement
  selectFinal : Statement
  setWorkerFinal : Statement
  /--
  The state of the writer. The mutex also serializes the writes: the reporting tasks of an old and a
  new document version can write at the same time, and the indexer and its connection are not for
  concurrent use.
  -/
  state : Std.Mutex LiveWriter.State

namespace LiveWriter

/-- Opens the live layer at `path` for the worker `workerId` of `module`. -/
def «open» (path : System.FilePath) (workerId : Nat) (module : Name) : IO LiveWriter := do
  let db ← Connection.open path (create := false)
  configureMutable db .live (cacheKiB := 128)
  let ix ← Indexer.new db .live
  let p (sql : String) := db.prepare sql (persistent := true)
  return {
    ix
    workerId
    module
    selectOwner :=
      ← p "SELECT m.id, m.worker_id, m.doc_version FROM name n \
        JOIN module m ON m.name_id = n.id WHERE n.value = ?"
    setOwner :=
      ← p "UPDATE module SET worker_id = ?, doc_version = ?, is_final = 0, \
        max_line_span = 0 WHERE id = ?"
    setFinal := ← p "UPDATE module SET is_final = 1, max_line_span = ? WHERE id = ?"
    selectFinal :=
      ← p "SELECT f.worker_id, f.version FROM name n JOIN worker_final f \
        ON f.module_name_id = n.id WHERE n.value = ?"
    setWorkerFinal := ← p "INSERT OR REPLACE INTO worker_final VALUES (?, ?, ?)"
    state := ← Std.Mutex.new {}
  }

/-- The module row of the module: its id, worker ID and document version. -/
private def owner? (w : LiveWriter) : IO (Option (Int64 × Nat × Nat)) :=
  w.selectOwner.firstRow? #[.text w.module.toString] (·.row (Int64 × Nat × Nat))

/-- Runs `act` while no other write of `w` runs. -/
private def exclusively (w : LiveWriter) (act : Std.AtomicT State IO α) : IO α :=
  w.state.atomically act

/--
Numbers the local variables of `ilean` that version `version` does not number yet. A write of an
older version, which the writer drops, leaves the numbers of the current version as they are.
-/
private def numberLocals (version : Nat) (ilean : Ilean)
    : Std.AtomicT State IO (Std.TreeMap String Nat) := do
  -- Takes the map out of the mutex, so that the inserts can update it in place.
  let (v, locals) ← modifyGet fun s => ((s.version, s.locals), { s with locals := {} })
  if version < v then
    modify fun s => { s with locals }
    return {}
  let mut locals := if v == version then locals else {}
  for (ident, _) in ilean.references do
    if let .fvar _ id := ident then
      unless locals.contains id do
        locals := locals.insert id locals.size
  modify fun s => { s with version, locals }
  return locals

/--
Deletes the rows of the module and sets the owner to this worker and `version`, in the current
transaction. Returns the module id, or `none` if a newer worker owns the module or this worker
already wrote a newer version.
-/
private def resetRows (w : LiveWriter) (version : Nat) : IO (Option Int64) := do
  let moduleId ←
    match ← w.owner? with
    | some (moduleId, workerId, v) =>
      if workerId > w.workerId || (workerId == w.workerId && v > version) then
        return none
      w.ix.deleteModuleData moduleId
      pure moduleId
    | none =>
      w.ix.insertModule.run #[.int (← w.ix.nameId w.module.toString), .null, .int 0]
      w.ix.db.lastInsertRowid
  w.setOwner.run #[Value.ofNat w.workerId, Value.ofNat version, .int moduleId]
  return some moduleId

/--
Starts the document version `version`: deletes the rows of the module and sets the worker ID and
the version. Does nothing if this worker already wrote a newer version, if a newer worker owns the
module, or after a failed header setup.
-/
def startVersion (w : LiveWriter) (version : Nat) : IO Unit :=
  w.exclusively do
    if (← get).setupFailed then
      return
    w.ix.withBatch do discard <| w.resetRows version

/--
Records that this worker finalized `version`, in the current transaction, unless a newer worker or
this worker already finalized a newer version.
-/
private def recordFinal (w : LiveWriter) (version : Nat) : IO Unit := do
  let prev? ← w.selectFinal.firstRow? #[.text w.module.toString] (·.row (Nat × Nat))
  if let some (workerId, v) := prev? then
    if workerId > w.workerId || (workerId == w.workerId && v > version) then
      return
  w.setWorkerFinal.run #[
    .int (← w.ix.nameId w.module.toString), Value.ofNat w.workerId,
    Value.ofNat version
  ]

/--
Appends the rows of a reported batch of version `version`. Drops the write if the module row
belongs to another worker or another version, and after a failed header setup.
-/
def appendBatch (w : LiveWriter) (version : Nat) (ilean : Ilean) : IO Unit :=
  w.exclusively do
    if (← get).setupFailed then
      return
    let locals ← numberLocals version ilean
    w.ix.withBatch do
      let some (moduleId, workerId, v) ← w.owner?
        | return
      unless workerId == w.workerId && v == version do
        return
      let span ← w.ix.insertRows moduleId ilean (locals[·]?)
      w.ix.db.run "UPDATE module SET max_line_span = max(max_line_span, ?) WHERE id = ?"
        #[Value.ofNat span, .int moduleId]

/--
Replaces all rows of the module with `ilean`, the data of the whole version `version`, and marks
the version as final. Drops the write if a newer worker owns the module or this worker already
wrote a newer version. After a failed header setup, it writes no rows, so that readers use the
lower layers, but it still records the final version for `$/lean/waitForILeans`.
-/
def writeFinal (w : LiveWriter) (version : Nat) (ilean : Ilean) : IO Unit :=
  w.exclusively do
    if (← get).setupFailed then
      w.ix.withBatch (w.recordFinal version)
      return
    let locals ← numberLocals version ilean
    w.ix.withBatch do
      let some moduleId ← w.resetRows version
        | return
      let span ← w.ix.insertRows moduleId ilean (locals[·]?)
      w.setFinal.run #[Value.ofNat span, .int moduleId]
      w.recordFinal version
      w.ix.sweepInTransaction

/-- Deletes the module from the live layer if this worker owns it. -/
private def deleteRows (w : LiveWriter) : IO Unit :=
  w.ix.withBatch do
    let some (_, workerId, _) ← w.owner?
      | return
    unless workerId == w.workerId do
      return
    discard <| w.ix.deleteModule w.module
    w.ix.sweepInTransaction

/-- Deletes the module from the live layer, for example when the file closes. -/
def delete (w : LiveWriter) : IO Unit := w.exclusively w.deleteRows

/--
Records that the header setup of the file failed and deletes the module from the live layer.
Readers then use the data of the module from its last build, and the writer writes no more rows.
The flag and the delete happen under the mutex of the writer, so that no version that starts at the
same time leaves a module row behind.
-/
def failSetup (w : LiveWriter) : IO Unit :=
  w.exclusively do
    modify fun s => { s with setupFailed := true }
    w.deleteRows

end LiveWriter

/--
Deletes the rows of the worker `workerId` from the live layer at `path`. The watchdog calls it after
a worker crash; rows of a new worker for the same file stay.
-/
def deleteWorkerRows (path : System.FilePath) (workerId : Nat) : IO Unit := do
  let db ← Connection.open path (create := false)
  configureMutable db .live (cacheKiB := 128)
  let ix ← Indexer.new db .live
  let modules ←
    db.prepare "SELECT n.value FROM module m JOIN name n ON n.id = m.name_id \
      WHERE m.worker_id = ?"
  ix.withBatch do
    let mut names := #[]
    modules.reset
    modules.bindInt64 1 (Int64.ofNat workerId)
    while ← modules.step do
      names := names.push (← modules.columnText 0).toName
    modules.reset
    for n in names do
      discard <| ix.deleteModule n
    db.run "DELETE FROM worker_final WHERE worker_id = ?" #[Value.ofNat workerId]
    ix.sweepInTransaction
  db.close

/-- The last version of `module` that the worker `workerId` finalized in the live layer. -/
def finalizedVersion? (db : Connection) (module : Name) (workerId : Nat) : IO (Option Nat) := do
  let r ←
    db.queryInt64?
      "SELECT f.version FROM name n JOIN worker_final f \
        ON f.module_name_id = n.id WHERE n.value = ? AND f.worker_id = ?"
      #[.text module.toString, Value.ofNat workerId]
  return r.map (·.toNatClampNeg)

/-- Whether the worker `workerId` finalized version `version` of `module` or a newer one. -/
def hasFinalVersion (db : Connection) (module : Name) (workerId version : Nat) : IO Bool := do
  return (← finalizedVersion? db module workerId).any (version ≤ ·)

end Lean.Server.ReferenceIndex
