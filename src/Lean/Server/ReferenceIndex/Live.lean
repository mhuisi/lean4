/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Indexer
public import Lean.Server.ReferenceIndex.Fence
public import Std.Sync.Channel
import Init.Data.ToString.Macro
import Init.While

/-!
# Live layer

Each file worker writes the current data of its open file into the live layer of its watchdog.
The `module` row of the file holds the ID of the worker that owns the rows, their document version,
and whether the worker wrote all rows of that version (`is_final`). The table `worker_final` holds
the last version that the worker finalized, also when its header setup failed and it wrote no rows.
`Fence` decides which writes may replace, extend or delete the rows of a module.

- A new document version deletes the rows of the module and sets the worker ID and the version.
- Each reported batch of info trees appends rows. A write from an outdated reporting task or from
  an older worker is dropped.
- The final write of a version replaces all rows of the module and sets `is_final`.
- Local variables get numbers in the order in which the worker first reports them in a version,
  so all batches of the version use the same `ident` rows.
- Each final write and each delete removes the entries of `ident` and `name` that no row uses.
- After a failed header setup, the worker writes no rows, and its final writes only record the
  version in `worker_final`.

A `LiveWriter` queues its writes for a task that owns the connection and the state of the writer.
The task handles them one after another, in the order of the queue, and logs failed writes.
-/

namespace Lean.Server.ReferenceIndex
open Lean.SQLite

/-- The state of a `LiveWriter`, which its task passes on from one message to the next. -/
public structure LiveWriter.State where
  /-- Whether the header setup of the file failed. The writer then writes no rows. -/
  hasSetupFailed : Bool := false
  /-- The document version whose local variables `locals` numbers. -/
  version : Nat := 0
  /-- The numbers of the local variables of `version`. -/
  locals : Std.TreeMap String Nat := {}

/-- A message to the task of a `LiveWriter`. -/
public inductive LiveWriter.Message where
  | startVersion (version : Nat)
  | appendBatch (version : Nat) (ilean : Ilean)
  | writeFinal (version : Nat) (ilean : Ilean)
  | failSetup
  /-- Resolves `done` after all earlier messages. -/
  | flush (done : IO.Promise Unit)

/--
The writer of one file worker for its module in the live layer. Its task handles the writes one
after another, so the reporting tasks of an old and a new document version can write at the same
time. Safe to use from many threads.
-/
public structure LiveWriter where
  messages : Std.CloseableChannel LiveWriter.Message

/-- The connection of a `LiveWriter`, which only its task uses. Not for concurrent use. -/
structure LiveWriter.Owned where
  ix : Indexer
  store : Store.Live
  workerId : Nat
  module : Name

/--
The number of messages that wait for the task of a writer before `send` waits too. A batch holds the
references of a few commands, so a full queue stays small, and a reporting task rarely waits.
-/
def LiveWriter.queueCapacity : Nat := 1024

namespace LiveWriter.Owned

/-- The writer of a write of `version` by this worker. -/
def writer (o : Owned) (version : Nat) : Fence.Writer := { worker := o.workerId, version }

/-- The `module` row of the module: its id and the writer that owns its rows. -/
def owner? (o : Owned) : IO (Option Store.Live.ModuleOwner) := o.store.owner? o.module

/--
Numbers the local variables of `ilean` that version `version` does not number yet. A write of an
older version, which the writer drops, leaves the numbers of the current version as they are.
-/
def numberLocals (version : Nat) (ilean : Ilean) : StateT State IO (Std.TreeMap String Nat) := do
  -- Takes the map out of the state, so that the inserts can update it in place.
  let (v, locals) ← modifyGet fun s => ((s.version, s.locals), { s with locals := {} })
  if version < v then
    modify fun s => { s with locals }
    return {}
  let mut locals := if v == version then locals else {}
  for (ident, _) in ilean.references do
    if let .fvar _ id := ident then
      locals := locals.insertIfNew id locals.size
  modify fun s => { s with version, locals }
  return locals

/--
Deletes the rows of the module and sets the owner to this worker and `version`, in the current
transaction. Returns the module id, or `none` if the fence keeps the current owner.
-/
def resetRows? (o : Owned) (version : Nat) : Indexer.BatchT IO (Option Int64) := do
  let moduleId ←
    match ← o.owner? with
    | some { moduleId, writer := owner } =>
      if ! Fence.mayReplace (some owner) (o.writer version) then
        return none
      o.ix.deleteModuleData moduleId
      pure moduleId
    | none => o.ix.store.addModule (← o.ix.nameId o.module.toString) none 0
  o.store.setOwner moduleId (o.writer version)
  return some moduleId

def startVersion (o : Owned) (version : Nat) : StateT State IO Unit := do
  if (← get).hasSetupFailed then
    return
  o.ix.withBatch (m := IO) do discard <| o.resetRows? version

/--
Records that this worker finalized `version`, in the current transaction, unless a newer worker or
this worker already finalized a newer version.
-/
def recordFinal (o : Owned) (version : Nat) : Indexer.BatchT IO Unit := do
  if Fence.mayReplace (← o.store.finalRecord? o.module) (o.writer version) then
    o.store.setFinalRecord (← o.ix.nameId o.module.toString) (o.writer version)

def appendBatch (o : Owned) (version : Nat) (ilean : Ilean) : StateT State IO Unit := do
  if (← get).hasSetupFailed then
    return
  let locals ← numberLocals version ilean
  o.ix.withBatch (m := IO) do
    let some { moduleId, writer := owner } ← o.owner?
      | return
    if ! Fence.mayExtend (some owner) (o.writer version) then
      return
    let span ← o.ix.insertRows moduleId ilean (locals[·]?)
    o.store.extendSpan moduleId span

def writeFinal (o : Owned) (version : Nat) (ilean : Ilean) : StateT State IO Unit := do
  if (← get).hasSetupFailed then
    o.ix.withBatch (m := IO) (o.recordFinal version)
    return
  let locals ← numberLocals version ilean
  o.ix.withBatch (m := IO) do
    let some moduleId ← o.resetRows? version
      | return
    let span ← o.ix.insertRows moduleId ilean (locals[·]?)
    o.store.markFinal moduleId span
    o.recordFinal version
    o.ix.sweepInTransaction

/-- Deletes the module from the live layer if this worker owns it. -/
def deleteRows (o : Owned) : IO Unit :=
  o.ix.withBatch (m := IO) do
    if ! Fence.mayDelete ((← o.owner?).map (·.writer)) o.workerId then
      return
    discard <| o.ix.deleteModule o.module
    o.ix.sweepInTransaction

/--
Handles one message and returns the next state. A failed write goes to the log and leaves the state
as it was before it, so that the task goes on with the next message.
-/
def handle (o : Owned) (log : String → IO Unit) (msg : Message) (state : State) : BaseIO State := do
  let attempt (act : StateT State IO Unit) (state : State) : BaseIO State := do
    match ← (act.run state).toBaseIO with
    | .ok ((), next) => return next
    | .error e =>
      discard <| (log s!"cannot write the reference index: {e}").toBaseIO
      return state
  match msg with
  | .startVersion version => attempt (o.startVersion version) state
  | .appendBatch version ilean => attempt (o.appendBatch version ilean) state
  | .writeFinal version ilean => attempt (o.writeFinal version ilean) state
  | .failSetup =>
    -- The flag stays set also if the delete fails, so that the writer writes no more rows.
    attempt (do o.deleteRows) { state with hasSetupFailed := true }
  | .flush done =>
    done.resolve ()
    return state

/--
Handles the messages one after another, each in a new dedicated task, and passes the state on. No
thread waits while the queue is empty.
-/
partial def run
    (o : Owned) (messages : Std.CloseableChannel Message) (log : String → IO Unit) (state : State)
    : BaseIO (Task Unit) := do
  BaseIO.bindTask (prio := .dedicated) (← messages.recv) fun
    | none => return .pure ()
    | some msg => do o.run messages log (← o.handle log msg state)

end LiveWriter.Owned

namespace LiveWriter

/--
Opens the live layer at `path` for the worker `workerId` of `module` and starts the task of the
writer. `log` gets the errors of failed writes.
-/
public def «open» (path : System.FilePath) (workerId : Nat) (module : Name) (log : String → IO Unit)
    : IO LiveWriter := do
  let db ← Connection.open path (create := false)
  configureMutable db .live (cacheKiB := 128)
  let owned : Owned := {
    ix := ← Indexer.new db .live
    store := ← Store.Live.new db
    workerId
    module
  }
  let messages ← Std.CloseableChannel.new (capacity := some queueCapacity)
  -- A dedicated task for each message, so that a write that waits for the lock of the live layer
  -- blocks no thread of the task pool.
  discard <| owned.run messages log {}
  return { messages }

/-- Queues `msg` for the task of the writer. Waits while the queue is full. -/
def send (w : LiveWriter) (msg : Message) : BaseIO Unit := do
  discard <| IO.wait (← w.messages.send msg)

/--
Starts the document version `version`: deletes the rows of the module and sets the worker ID and
the version. Does nothing if this worker already wrote a newer version, if a newer worker owns the
module, or after a failed header setup.
-/
public def startVersion (w : LiveWriter) (version : Nat) : BaseIO Unit :=
  w.send (.startVersion version)

/--
Appends the rows of a reported batch of version `version`. Drops the write if the module row
belongs to another worker or another version, and after a failed header setup.
-/
public def appendBatch (w : LiveWriter) (version : Nat) (ilean : Ilean) : BaseIO Unit :=
  w.send (.appendBatch version ilean)

/--
Replaces all rows of the module with `ilean`, the data of the whole version `version`, and marks
the version as final. Drops the write if a newer worker owns the module or this worker already
wrote a newer version. After a failed header setup, it writes no rows, so that readers use the
lower layers, but it still records the final version for `$/lean/waitForILeans`.
-/
public def writeFinal (w : LiveWriter) (version : Nat) (ilean : Ilean) : BaseIO Unit :=
  w.send (.writeFinal version ilean)

/--
Records that the header setup of the file failed and deletes the module from the live layer.
Readers then use the data of the module from its last build, and the writer writes no more rows.
The flag and the delete are one message, so that no version that starts at the same time leaves a
module row behind.
-/
public def failSetup (w : LiveWriter) : BaseIO Unit := w.send .failSetup

section Testing

/-! Only tests use the declarations of this section. -/

/-- A task that finishes when the writer has handled all earlier messages. -/
public def flush (w : LiveWriter) : BaseIO (Task Unit) := do
  let done ← IO.Promise.new
  w.send (.flush done)
  return done.resultD ()

end Testing

end LiveWriter

/--
Deletes the rows of the worker `workerId` from the live layer at `path`. The watchdog calls it after
a worker crash; rows of a new worker for the same file stay.
-/
public def deleteWorkerRows (path : System.FilePath) (workerId : Nat) : IO Unit := do
  let db ← Connection.open path (create := false)
  configureMutable db .live (cacheKiB := 128)
  let ix ← Indexer.new db .live
  ix.withBatch do
    for n in ← Store.Live.modulesOf db workerId do
      discard <| ix.deleteModule n
    Store.Live.deleteFinalRecords db workerId
    ix.sweepInTransaction
  db.close

/-- The last version of `module` that the worker `workerId` finalized in the live layer. -/
public def finalizedVersion? (db : Connection) (module : Name) (workerId : Nat) : IO (Option Nat) :=
  Store.Live.finalizedVersion? db module workerId

end Lean.Server.ReferenceIndex
