/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Std.Sync.Channel
public import Std.Data.TreeMap.Basic
public import Std.Data.TreeSet.Basic
public import Init.Data.String.Compare
import Init.While

/-!
# Work loop

A work loop is one dedicated task that handles commands and works off a queue of items, each under
a key such as a module name.

- `WorkLoop.send` gives the task a command. The task handles all pending commands before the next
  batch of items.
- The queue holds at most one item for each key: a newer item replaces an older one. The items of
  the keys that `WorkLoop.prioritize` names come first.
- An item that cannot be processed yet goes back with `WorkLoop.retryLater`. The task waits a
  little before it takes such items again.
- The task starts its work at `WorkLoop.start`, for example once it holds a lock. Until then, it
  keeps the commands for later.
- `WorkLoop.whenIdle` gives a task that finishes when the task is idle after all earlier messages:
  no command pending and an empty queue.

The task owns all state of the loop. Other threads only send it messages through a channel, so the
order of the messages decides what a message sees. The handlers run in `WorkLoop.M`, which holds the
queue and the state of the owner of the loop as values; the task passes both on from one handler
call to the next.
-/

namespace Lean.Server.Storage

variable {Command Item State : Type}

/-- An item of a work queue, with the number of earlier attempts. -/
public structure WorkItem (Item : Type) where
  key : String
  item : Item
  attempts : Nat := 0

/--
The queue of a work loop: at most one item for each key, the prioritized keys, and the items for
later attempts.
-/
public structure WorkQueue (Item : Type) where
  items : Std.TreeMap String (WorkItem Item)
  urgent : Std.TreeSet String
  later : Array (WorkItem Item)

namespace WorkQueue

/-- An empty queue. -/
public def empty : WorkQueue Item := { items := {}, urgent := {}, later := #[] }

/-- Whether the queue holds an item for `key`. -/
public def contains (q : WorkQueue Item) (key : String) : Bool := q.items.contains key

/-- Adds `item` under `key`. It replaces an item of the same key. -/
public def add (q : WorkQueue Item) (key : String) (item : Item) (attempts : Nat := 0)
    : WorkQueue Item := {
  q with
  items := q.items.insert key { key, item, attempts }
}

/-- Removes the item of `key`. -/
public def remove (q : WorkQueue Item) (key : String) : WorkQueue Item := {
  q with
  items := q.items.erase key
}

/-- Puts the items of `keys` first, also those that arrive later. -/
public def prioritize (q : WorkQueue Item) (keys : Array String) : WorkQueue Item := {
  q with
  urgent := q.urgent.insertMany keys
}

/-- Gives `w` back for a later attempt. -/
public def retryLater (q : WorkQueue Item) (w : WorkItem Item) : WorkQueue Item := {
  q with
  later := q.later.push { w with attempts := w.attempts + 1 }
}

/-- Moves the items for later attempts back into the queue. -/
public def requeueLater (q : WorkQueue Item) : WorkQueue Item := {
  q with
  items := q.items.insertMany (q.later.map fun w => (w.key, w))
  later := #[]
}

end WorkQueue

/-- A message to the task of a work loop. -/
public inductive WorkLoop.Message (Command : Type) where
  | command (c : Command)
  /-- Lets the task start its work. -/
  | start
  /-- Asks the task to resolve `idle` at its next idle point. -/
  | whenIdle (idle : IO.Promise Unit)

/-- A work loop with commands of type `Command`. Safe to use from many threads. -/
public structure WorkLoop (Command : Type) where
  messages : Std.CloseableChannel (WorkLoop.Message Command)

/--
The monad of the handlers of a work loop: the state `State` of the owner of the loop, over the queue
of the loop. A handler that throws leaves both as they were before it.
-/
public abbrev WorkLoop.M (Item State : Type) := StateT State (StateT (WorkQueue Item) IO)

/-- What the task of a work loop does with commands and items. -/
public structure WorkLoop.Handlers (Command Item State : Type) where
  /-- Runs once when the task starts its work, before the commands that it kept. -/
  atStart : WorkLoop.M Item State Unit
  /-- Handles a command, for example by adding items to the queue. -/
  command : Command → WorkLoop.M Item State Unit
  /-- Processes a batch of items. -/
  batch : Array (WorkItem Item) → WorkLoop.M Item State Unit
  /-- Runs when no command is pending and the queue is empty, before the task goes idle. -/
  beforeIdle : WorkLoop.M Item State Unit
  /-- Gets the errors of commands. It cannot fail, so a failed command never ends the task. -/
  log : IO.Error → BaseIO Unit
  /-- The number of items in one batch. -/
  batchSize : Nat
  /-- The time in milliseconds before the task takes the items of `retryLater` again. -/
  retryDelayMs : UInt32 := 200

/-- What the task of a work loop starts with: the initial state of the owner and the handlers. -/
public structure WorkLoop.Setup (Command Item State : Type) where
  state : State
  handlers : WorkLoop.Handlers Command Item State

namespace WorkLoop

/-- A work loop whose task does not run yet. -/
public def new : BaseIO (WorkLoop Command) := do return { messages := ← Std.CloseableChannel.new }

/-- Sends a command to the task. After the task stopped, a command has no effect. -/
public def send (l : WorkLoop Command) (c : Command) : BaseIO Unit :=
  discard <| l.messages.send (.command c)

/-- Lets the task start its work. Until then, `whenIdle` finishes at once. -/
public def start (l : WorkLoop Command) : BaseIO Unit := discard <| l.messages.send .start

/--
A task that finishes when the task of the loop is idle after all earlier messages. It finishes at
once before `start` and after the task stopped.
-/
public def whenIdle (l : WorkLoop Command) : BaseIO (Task Unit) := do
  let idle ← IO.Promise.new
  let sent ← l.messages.send (.whenIdle idle)
  -- The send fails after the task stopped.
  return sent.bind (sync := true) fun
    | .ok () => idle.resultD ()
    | .error _ => .pure ()

/-- Adds `item` under `key` to the queue of the loop. Returns whether `key` is new. -/
public def addItem (key : String) (item : Item) : M Item State Bool :=
  modifyGetThe (WorkQueue Item) fun q => (! q.contains key, q.add key item)

/-- Removes the item of `key` from the queue of the loop. -/
public def removeItem (key : String) : M Item State Unit :=
  modifyThe (WorkQueue Item) (·.remove key)

/-- Puts the items of `keys` first, also those that arrive later. -/
public def prioritize (keys : Array String) : M Item State Unit :=
  modifyThe (WorkQueue Item) (·.prioritize keys)

/-- Gives `w` back for a later attempt. -/
public def retryLater (w : WorkItem Item) : M Item State Unit :=
  modifyThe (WorkQueue Item) (·.retryLater w)

/--
Takes up to `n` items from the queue: first those of prioritized keys, then the others in key order.
-/
def takeBatch (n : Nat) : M Item State (Array (WorkItem Item)) :=
  modifyGetThe (WorkQueue Item) fun q => Id.run do
    -- Takes the maps out of `q`, so that the erases change them in place.
    let { items, urgent, later } := q
    let mut batch := #[]
    for key in urgent do
      if batch.size ≥ n then
        break
      if let some w := items[key]? then
        batch := batch.push w
    for (_, w) in items do
      if batch.size ≥ n then
        break
      if ! urgent.contains w.key then
        batch := batch.push w
    let keys := batch.map (·.key)
    return (batch, { items := items.eraseMany keys, urgent := urgent.eraseMany keys, later })

def handle (h : Handlers Command Item State) (c : Command) : M Item State Unit := do
  try h.command c catch e => h.log e

/-- Waits for `start`. Until then, answers `whenIdle` at once and keeps the commands. -/
partial def waitForStart? (l : WorkLoop Command) (kept : Array Command)
    : BaseIO (Option (Array Command)) := do
  match ← l.messages.sync.recv with
  | none => return none
  | some .start => return some kept
  | some (.command c) => waitForStart? l (kept.push c)
  | some (.whenIdle idle) =>
    idle.resolve ()
    waitForStart? l kept

def dispatch (h : Handlers Command Item State) (waiters : IO.Ref (Array (IO.Promise Unit)))
    : Message Command → M Item State Unit
  | .command c => handle h c
  | .start => pure ()
  | .whenIdle idle => waiters.modify (·.push idle)

partial def work
    (l : WorkLoop Command) (h : Handlers Command Item State)
    (waiters : IO.Ref (Array (IO.Promise Unit)))
    : M Item State Unit := do
  repeat
    let some msg ← l.messages.tryRecv
      | break
    dispatch h waiters msg
  let batch ← takeBatch h.batchSize
  if !batch.isEmpty then
    h.batch batch
    work l h waiters
  else if !(← getThe (WorkQueue Item)).later.isEmpty then
    IO.sleep h.retryDelayMs
    modifyThe (WorkQueue Item) (·.requeueLater)
    work l h waiters
  else
    h.beforeIdle
    for idle in ← waiters.swap #[] do
      idle.resolve ()
    let some msg ← l.messages.sync.recv
      | return
    dispatch h waiters msg
    work l h waiters

/--
Runs the task of the loop in the current task until the process exits. The task waits for `start`,
gets the initial state of the owner and the handlers from `setup`, runs `atStart` and the commands
that it kept, and then works: pending commands first, then batches of items, then retries, and the
idle point when nothing is left. An error of `setup`, `atStart`, `batch` or `beforeIdle` ends the
task: `whenIdle` then finishes, and later commands have no effect.
-/
public def run (l : WorkLoop Command) (setup : IO (Setup Command Item State)) : IO Unit := do
  -- The `whenIdle` promises of the work phase until the next idle point. `finally` must see them
  -- also after an error, so they are in a reference that only this task uses.
  let waiters ← IO.mkRef #[]
  try
    let some kept ← waitForStart? l #[]
      | return
    let { state, handlers := h } ← setup
    let go : M Item State Unit := do
      h.atStart
      for c in kept do
        handle h c
      work l h waiters
    discard <| (go.run state).run .empty
  finally
    discard <| l.messages.close.toBaseIO
    for idle in ← waiters.get do
      idle.resolve ()
    repeat
      let some msg ← l.messages.tryRecv
        | break
      if let .whenIdle idle := msg then
        idle.resolve ()

end WorkLoop

end Lean.Server.Storage
