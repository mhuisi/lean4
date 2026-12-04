/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.Storage.Pool
public import Lean.Server.Storage.Basic
public import Lean.Server.RequestCancellation
public import Std.Sync.Mutex
public import Init.Data.String.Compare
import Init.Data.Range
import Init.While

/-!
# Layered store

A layered store reads several SQLite files with the same kind of content as one store. The layers
come in order of precedence. A layer *holds* a key, for example a module, if it has data for it, and
the first layer that holds a key *owns* it. Queries keep the data of a key only from its owner, so
a layer hides the data of the later layers for the keys that it holds.

A layer is mutable or immutable. A mutable layer can change while a query runs, so each session
reads it in one read transaction. An immutable layer never changes in place: a producer replaces it
with a rename. The store finds a replaced file by its stat and opens the new one.

A request runs in a `Session`, which takes one connection for each layer from a pool and gives
them back at its end. A layer that cannot be opened, or whose file turns out to be damaged in a
query, is skipped. An immutable layer stays skipped until its stat changes, and `onError` gets its
error only once.
-/

namespace Lean.Server.Storage
open Lean.SQLite

variable {Kind Conn Info : Type}

/-- A layer of a store: a SQLite file and its kind, which the owner of the store defines. -/
public structure LayerSpec (Kind : Type) where
  kind : Kind
  path : System.FilePath
deriving Inhabited, BEq, Repr

/--
What a layered store needs to know about its layers: `Kind` is the kind of a layer, `Conn` a
connection to a layer with its prepared statements, and `Info` what a layer holds for a key.
-/
public structure LayerOps (Kind Conn Info : Type) where
  /-- Whether the layers of a kind are immutable. -/
  isImmutable : Kind → Bool
  /-- Opens a connection to a layer and prepares its statements. -/
  connect : LayerSpec Kind → IO Conn
  /-- The database connection of a layer connection. -/
  db : Conn → Connection
  /--
  Prepares a connection for a session, in the read transaction of a mutable layer. Returns `false`
  if the layer counts as empty in this session, for example while its first build runs.
  -/
  startSession : LayerSpec Kind → Conn → IO Bool
  /-- What a layer holds for a key, or `none` if it does not hold the key. -/
  holds? : Conn → String → IO (Option Info)

/-- A connection to a layer, with the stat of an immutable file when it was opened. -/
public structure LayerConn (Kind Conn : Type) where
  spec : LayerSpec Kind
  conn : Conn
  stat? : Option FileStat

/-- A layered store. Safe to use from many threads. -/
public structure LayeredStore (Kind Conn Info : Type) where
  ops : LayerOps Kind Conn Info
  /-- The layers in order of precedence. -/
  layers : Array (LayerSpec Kind)
  /-- Idle connections by the path of their layer. -/
  pool : Pool (LayerConn Kind Conn)
  /-- Immutable layers that could not be read, with their stat at that time. -/
  broken : Std.Mutex (PathMap (Option FileStat))

/-- The owner of a key in a session: the first layer that holds it. -/
public structure LayerOwner (Info : Type) where
  /-- The index of the layer. -/
  layer : Nat
  /-- What the layer holds for the key. -/
  info : Info

/--
The state of one request: one connection for each usable layer, in order of precedence. Not for
concurrent use, because its connections are not.
-/
public structure Session (Kind Conn Info : Type) where
  ops : LayerOps Kind Conn Info
  layers : Array (LayerConn Kind Conn)
  /--
  The owners of the keys that the session looked up, with what they hold. A tree map, because the
  task that interrupts the session on cancellation can reach it.
  -/
  owners : IO.Ref (Std.TreeMap String (Option (LayerOwner Info)))

namespace LayeredStore

/--
A store over `layers`, in order of precedence. The pool keeps `maxIdle` idle connections for each
layer.
-/
public def new
    (ops : LayerOps Kind Conn Info) (layers : Array (LayerSpec Kind)) (maxIdle : Nat := 4)
    : BaseIO (LayeredStore Kind Conn Info) := do
  return {
    ops
    layers
    pool := ← Pool.new (fun c => (ops.db c.conn).close) maxIdle
    broken := ← Std.Mutex.new {}
  }

/--
Starts a dedicated task that closes connections after 60 seconds without use, checked every 10
seconds. `IO.cancel` on the task stops it (`Pool.startIdleTimer`).
-/
public def startIdleTimer (s : LayeredStore Kind Conn Info)
    : BaseIO (Task (Except IO.Error Unit)) :=
  s.pool.startIdleTimer (maxIdleMs := 60000) (periodMs := 10000)

def acquire (s : LayeredStore Kind Conn Info) (spec : LayerSpec Kind) (stat? : Option FileStat)
    : IO (LayerConn Kind Conn) := do
  if let some c ← s.pool.take? spec.path.toString then
    -- A producer replaces an immutable file with a rename, so its path can get a new file. The old
    -- file stays readable, but the store switches to the new one.
    if ! s.ops.isImmutable spec.kind || stat? == c.stat? then
      return c
    (s.ops.db c.conn).close
  return { spec, conn := ← s.ops.connect spec, stat? }

def release (s : LayeredStore Kind Conn Info) (c : LayerConn Kind Conn) : IO Unit :=
  s.pool.give c.spec.path.toString c

/--
Records that the immutable file at `path` with the stat `stat?` cannot be read. Returns whether
this is new, so that each damaged file is reported once.
-/
def markBroken (s : LayeredStore Kind Conn Info) (path : System.FilePath) (stat? : Option FileStat)
    : IO Bool :=
  s.broken.atomically (modifyGet fun b => (b[path]? != some stat?, b.insert path stat?))

def isBroken (s : LayeredStore Kind Conn Info) (path : System.FilePath) (stat? : Option FileStat)
    : IO Bool :=
  s.broken.atomically do return (← get)[path]? == some stat?

/--
Gives `onError` the error `e` of the layer `spec`, for an immutable file only once until its stat
changes.
-/
def reportFailure
    (s : LayeredStore Kind Conn Info) (spec : LayerSpec Kind) (stat? : Option FileStat)
    (e : IO.Error) (onError : LayerSpec Kind → IO.Error → IO Unit)
    : IO Unit := do
  if ! s.ops.isImmutable spec.kind || (← s.markBroken spec.path stat?) then
    onError spec e

/--
Ends the session on `c`: commits the read transaction of a mutable layer, and gives `c` back to the
pool, or closes it if its file is broken.
-/
def endLayer (s : LayeredStore Kind Conn Info) (c : LayerConn Kind Conn) : IO Unit := do
  let isImmutable := s.ops.isImmutable c.spec.kind
  if !isImmutable then
    try (s.ops.db c.conn).exec "COMMIT" catch _ => pure ()
  if isImmutable && (← s.isBroken c.spec.path c.stat?) then
    (s.ops.db c.conn).close
  else
    s.release c

/--
Starts the session on `c`: the read transaction of a mutable layer and `LayerOps.startSession`.
Returns `false` if the layer counts as empty.
-/
def startLayer (s : LayeredStore Kind Conn Info) (c : LayerConn Kind Conn) : IO Bool := do
  if ! s.ops.isImmutable c.spec.kind then
    (s.ops.db c.conn).exec "BEGIN"
  s.ops.startSession c.spec c.conn

/--
A connection to the layer `spec`, with the session started on it. `none` if the layer is broken,
counts as empty or cannot be opened; `onError` then gets the error (`reportFailure`).
-/
def openLayer?
    (s : LayeredStore Kind Conn Info) (spec : LayerSpec Kind)
    (onError : LayerSpec Kind → IO.Error → IO Unit)
    : IO (Option (LayerConn Kind Conn)) := do
  let isImmutable := s.ops.isImmutable spec.kind
  let stat? ← if isImmutable then FileStat.of? spec.path else pure none
  -- Only an immutable layer stays skipped, until its stat changes: then a producer replaced the
  -- file. A mutable layer has no stable stat, and its failures are usually short-lived or
  -- repaired by its writer, so each session tries it again.
  if isImmutable && (← s.isBroken spec.path stat?) then
    return none
  try
    let c ← s.acquire spec stat?
    let isStarted ←
      try
        s.startLayer c
      catch e =>
        try (s.ops.db c.conn).exec "ROLLBACK" catch _ => pure ()
        (s.ops.db c.conn).close
        throw e
    if isStarted then
      return some c
    s.endLayer c
  catch e =>
    s.reportFailure spec stat? e onError
  return none

/--
Runs `act` in a new session, for the request of the `CancellableM` context. Layers that cannot be
opened are skipped, and `onError` gets their errors; for an immutable layer only once until its
stat changes. An immutable layer that turns out to be damaged in a query is skipped from then on,
and the query fails.

A cancel request stops the running statements of the session, and the session then ends with
`RequestCancellation`. If the request is cancelled before `act` starts, `act` does not run, and the
session opens no connection if the request was cancelled already. As for `RequestM.checkCancelled`,
an edit does not stop a session.
-/
public def withSession
    {Result : Type}
    (s : LayeredStore Kind Conn Info) (act : Session Kind Conn Info → CancellableM Result)
    (onError : LayerSpec Kind → IO.Error → IO Unit)
    : CancellableM Result := do
  let cancelTk ← read
  CancellableM.checkCancelled
  -- A reference, because `catch` and `finally` see a `let mut` as it was before `try`.
  let opened ← IO.mkRef (#[] : Array (LayerConn Kind Conn))
  -- After the session, its connections can serve other sessions, which a late interrupt must not
  -- stop.
  let isActive ← Std.Mutex.new true
  try
    for spec in s.layers do
      if let some c ← s.openLayer? spec onError then
        opened.modify (·.push c)
    let session : Session Kind Conn Info := {
      ops := s.ops
      layers := ← opened.get
      owners := ← IO.mkRef {}
    }
    discard <| IO.mapTask (t := cancelTk.requestCancellationTask.task) (sync := true) fun _ =>
      isActive.atomically do
        if ← get then
          for c in session.layers do
            (s.ops.db c.conn).interrupt
    -- The interrupt misses a cancel request that came while the connections opened.
    CancellableM.checkCancelled
    act session
  catch e : IO.Error =>
    if (errorCode? e).any isDamageCode then
      for c in ← opened.get do
        if s.ops.isImmutable c.spec.kind && isDamageCode (← (s.ops.db c.conn).errorCode) then
          s.reportFailure c.spec c.stat? e onError
    if errorCode? e == some ResultCode.interrupt && (← cancelTk.wasCancelledByCancelRequest) then
      throwThe RequestCancellation .requestCancelled
    throwThe IO.Error e
  finally
    isActive.atomically (set false)
    for c in ← opened.get do
      s.endLayer c

section Testing

/-!
Only tests use the declarations of this section. The language server closes idle connections with
`startIdleTimer`.
-/

/-- Closes the connections that have been idle for at least `maxIdleMs` milliseconds. -/
public def closeIdle (s : LayeredStore Kind Conn Info) (maxIdleMs : Nat) : IO Unit :=
  s.pool.closeIdle maxIdleMs

/-- The number of idle connections. -/
public def idleConnections (s : LayeredStore Kind Conn Info) : BaseIO Nat := s.pool.size

end Testing

end LayeredStore

namespace Session

/-- The number of layers of the session. -/
public def size (s : Session Kind Conn Info) : Nat := s.layers.size

/-- The connection to the layer `i` of the session. -/
public def layer? (s : Session Kind Conn Info) (i : Nat) : Option (LayerConn Kind Conn) :=
  s.layers[i]?

/--
The owner of `key`: the index of the first layer that holds it, with what it holds. Cached for the
session.
-/
public def owner? (s : Session Kind Conn Info) (key : String) : IO (Option (LayerOwner Info)) := do
  if let some cached? := (← s.owners.get)[key]? then
    return cached?
  let mut result? := none
  for h : i in [0:s.layers.size] do
    if let some info ← s.ops.holds? s.layers[i].conn key then
      result? := some { layer := i, info }
      break
  s.owners.modify (·.insert key result?)
  return result?

/-- Whether the layer `i` owns `key`: the row filter for data of `key` in that layer. -/
public def owns (s : Session Kind Conn Info) (i : Nat) (key : String) : IO Bool := do
  return (← s.owner? key).any (·.layer == i)

end Session

end Lean.Server.Storage
