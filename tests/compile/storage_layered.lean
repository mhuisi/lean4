import Lean.Server.Storage

/-!
Tests the layered store with a toy schema: precedence and ownership, the fixed state that a session
reads from a mutable layer, pooled connections, replaced and damaged immutable files, layers that
count as empty, interrupts on cancellation, and new layer lists.
-/

open Lean Server Storage SQLite

/-- Runs `act` for a request that nobody cancels. -/
def uncancelled {Result : Type} (act : CancellableM Result) : IO Result := do
  match ← CancellableM.run (← RequestCancellationToken.new) act with
  | .ok result => return result
  | .error _ => throw <| .userError "the request was cancelled"

def check (msg : String) (b : Bool) : IO Unit := do
  unless b do
    throw <| .userError s!"check failed: {msg}"

inductive Kind where
  | mutable
  | immutable
deriving Inhabited, BEq, Repr

structure Conn where
  db : Connection
  get : Statement

/-- Layers with the tables `item` and `ready`. A layer without a `ready` row counts as empty. -/
def ops (opened : IO.Ref Nat) : LayerOps Kind Conn Int64 where
  isImmutable k := k == .immutable
  connect spec := do
    opened.modify (· + 1)
    let db ←
      if spec.kind == .immutable then
        Connection.open spec.path (readOnly := true) (immutable := true)
      else
        Connection.open spec.path (create := false)
    return { db, get := ← prepareReadOnly db "SELECT value FROM item WHERE key = ?" }
  db c := c.db
  startSession _ c := do return (← c.db.queryInt64? "SELECT count(*) FROM ready") != some 0
  holds? c key := c.get.firstRow? #[.text key] (·.columnInt64 0)

def fill (db : Connection) (items : List (String × Int64)) (isReady : Bool) : IO Unit := do
  db.exec "CREATE TABLE IF NOT EXISTS item (key TEXT PRIMARY KEY, value INTEGER);\
    CREATE TABLE IF NOT EXISTS ready (x INTEGER)"
  for (k, v) in items do
    db.run "INSERT OR REPLACE INTO item VALUES (?, ?)" #[.text k, .int v]
  if isReady then
    db.exec "INSERT INTO ready VALUES (1)"

/-- Writes an immutable layer to a temporary file and renames it to `path`. -/
def writeImmutable (path : System.FilePath) (items : List (String × Int64)) : IO Unit := do
  let tmp := path.addExtension "tmp"
  let db ← Connection.open tmp
  fill db items (isReady := true)
  db.close
  IO.FS.rename tmp path

/-- A session without cancellation that ignores layers that cannot be opened. -/
def session
    {Result : Type}
    (store : LayeredStore Kind Conn Int64) (act : Storage.Session Kind Conn Int64 → IO Result)
    : IO Result :=
  uncancelled <| store.withSession (fun s => monadLift (act s)) (onError := fun _ _ => pure ())

/-- The owner of `key`, as the index of its layer and its value. -/
def ownerOf? (s : Storage.Session Kind Conn Int64) (key : String) : IO (Option (Nat × Int64)) := do
  return (← s.owner? key).map fun o => (o.layer, o.info)

def main : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let m := dir / "m.db"
    let i := dir / "i.db"
    let w ← Connection.open m
    w.exec "PRAGMA journal_mode = WAL"
    fill w [("a", 1)] (isReady := true)
    writeImmutable i [("a", 2), ("b", 3)]
    let opened ← IO.mkRef 0
    let errors ← IO.mkRef (#[] : Array String)
    let onError (spec : LayerSpec Kind) (_ : IO.Error) : IO Unit :=
      errors.modify (·.push (spec.path.fileName.getD ""))
    let store ←
      LayeredStore.new (ops opened)
        #[{ kind := .mutable, path := m }, { kind := .immutable, path := i }]
    let owners ←
      session store fun s => return (← ownerOf? s "a", ← ownerOf? s "b", ← ownerOf? s "c")
    IO.println s!"owners: {owners}"
    check "row filter" (← session store fun s => return (← s.owns 0 "a") && !(← s.owns 1 "a"))
    -- A session reads one state of a mutable layer.
    let during? ←
      session store fun s => do
        w.run "INSERT INTO item VALUES ('y', 5)"
        s.owner? "y"
    check "a write during a session is not visible in it" during?.isNone
    check "the next session sees it" ((← session store (ownerOf? · "y")) == some (0, 5))
    check "connections are pooled" ((← store.idleConnections) == 2 && (← opened.get) == 2)
    -- A replaced immutable file is opened again.
    writeImmutable i [("b", 30)]
    check "replaced file" ((← session store (ownerOf? · "b")) == some (1, 30))
    -- A damaged immutable file is skipped and reported once, until it changes again.
    IO.FS.writeFile (i.addExtension "tmp") "not a database"
    IO.FS.rename (i.addExtension "tmp") i
    let damaged ← uncancelled <| store.withSession (onError := onError) fun s => return s.size
    let again ← uncancelled <| store.withSession (onError := onError) fun s => return s.size
    check "damaged file skipped" (damaged == 1 && again == 1)
    IO.println s!"errors: {← errors.get}"
    writeImmutable i [("b", 4)]
    check "repaired file" ((← session store (ownerOf? · "b")) == some (1, 4))
    -- A mutable layer without a `ready` row counts as empty.
    w.exec "DELETE FROM ready"
    check "empty layer" ((← session store fun s => return s.size) == 1)
    w.exec "INSERT INTO ready VALUES (1)"
    -- A cancellation of the request interrupts the statements of the session.
    let cancelTk ← RequestCancellationToken.new
    let r ←
      CancellableM.run cancelTk <| store.withSession
        (onError := fun _ _ => pure ())
        fun s => do
          let some l := s.layer? 0
            | return "no layer"
          discard <| IO.asTask do
            IO.sleep 100
            cancelTk.cancelByCancelRequest
          l.conn.db.exec
            "WITH RECURSIVE c(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM c) SELECT count(*) FROM c"
          return "finished"
    match r with
    | .ok msg => IO.println s!"not interrupted: {msg}"
    | .error _ => IO.println "cancelled after an interrupt"
    check "the store still works after an interrupt"
      ((← session store (ownerOf? · "a")) == some (0, 1))
    -- A session of a request that is cancelled already takes no connection and does not run `act`.
    let cancelledTk ← RequestCancellationToken.new
    cancelledTk.cancelByCancelRequest
    -- With an empty pool, a session must open its connections.
    store.closeIdle (maxIdleMs := 0)
    let openedBefore ← opened.get
    let early ←
      CancellableM.run cancelledTk <|
        store.withSession (onError := fun _ _ => pure ()) fun _ => return "ran"
    check "a cancelled session does not run" (early matches .error _)
    check "a cancelled session opens no connection" ((← opened.get) == openedBefore)
    w.close
    IO.println "layered store ok"
