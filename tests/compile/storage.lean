import Lean.Server.Storage

/-!
Tests the storage utilities of the language server: file stats, damage codes, read-only statements
and the deletion of databases, the pool of idle resources, and intern tables with their sweep.
-/

open Lean Server Storage SQLite

def check (msg : String) (b : Bool) : IO Unit := do
  unless b do
    throw <| .userError s!"check failed: {msg}"

def testBasics : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let f := dir / "f"
    IO.FS.writeFile f "x"
    check "stat" ((← FileStat.of? f).any (·.size == 1))
    check "no stat of a missing file" (← FileStat.of? (dir / "missing")).isNone
    check "damage codes" (isDamageCode ResultCode.corrupt && ! isDamageCode ResultCode.busy)
    let db ← Connection.open (dir / "r.db")
    db.exec "CREATE TABLE t (x INTEGER)"
    discard <| prepareReadOnly db "SELECT x FROM t"
    let msg ←
      try
        discard <| prepareReadOnly db "INSERT INTO t VALUES (1)"
        pure ""
      catch e =>
        pure (toString e)
    check "a writing statement fails" (msg.startsWith "a statement of a reader changes")
    db.close
    removeDatabase (dir / "r.db")
    removeDatabase (dir / "never-created.db")
    check "database removed" !(← (dir / "r.db").pathExists)
    IO.println "basics ok"

def testPool : IO Unit := do
  let closed ← IO.mkRef (#[] : Array Nat)
  let p ← Pool.new (fun n => closed.modify (·.push n)) (maxIdle := 2)
  check "empty" (← p.take? "a").isNone
  p.give "a" 1
  p.give "a" 2
  -- The pool keeps two resources of "a", so it closes the third one at once.
  p.give "a" 3
  p.give "b" 4
  check "over the limit" ((← closed.get) == #[3])
  check "the resource returned last first" ((← p.take? "a") == some 2)
  check "size" ((← p.size) == 2)
  IO.sleep 20
  p.closeIdle 10
  check "close idle" ((← closed.get) == #[3, 1, 4] && (← p.size) == 0)
  -- Many threads take and give back at the same time.
  let p ← Pool.new (fun (_ : Nat) => pure ()) (maxIdle := 4)
  let tasks ←
    (List.range 8).mapM fun i =>
      IO.asTask (prio := .dedicated) do
        for j in [0:200] do
          match ← p.take? "k" with
          | some a => p.give "k" a
          | none => p.give "k" (i * 1000 + j)
  for t in tasks do
    IO.ofExcept t.get
  check "bounded under contention" ((← p.size) ≤ 4)
  -- A failing close does not keep the other resources open.
  let closed ← IO.mkRef (#[] : Array Nat)
  let p ←
    Pool.new (maxIdle := 4) fun n => do
      if n == 1 then
        throw <| .userError "close 1"
      closed.modify (·.push n)
  p.give "a" 1
  p.give "b" 2
  check "close error" ((← (p.closeIdle 0).toBaseIO) matches .error _)
  check "closed after the error" ((← closed.get) == #[2] && (← p.size) == 0)
  -- The timer closes idle resources, stops on `IO.cancel`, and ends with the first error of
  -- `close`. If it did not stop, `main` would not end.
  let closed ← IO.mkRef (#[] : Array Nat)
  let p ← Pool.new (fun n => closed.modify (·.push n)) (maxIdle := 4)
  let timer ← p.startIdleTimer (maxIdleMs := 0) (periodMs := 5)
  p.give "a" 1
  let mut waited := 0
  while (← closed.get).isEmpty && waited < 2000 do
    IO.sleep 5
    waited := waited + 5
  check "timer closes" ((← closed.get) == #[1])
  IO.cancel timer
  check "timer stops" ((← IO.wait timer) matches .ok _)
  let p ← Pool.new (fun (_ : Nat) => throw <| .userError "close") (maxIdle := 4)
  p.give "a" 1
  let timer ← p.startIdleTimer (maxIdleMs := 0) (periodMs := 5)
  check "timer error" ((← IO.wait timer) matches .error _)
  IO.println "pool ok"

def testInternTable : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let db ← Connection.open (dir / "t.db")
    db.exec "CREATE TABLE name (id INTEGER PRIMARY KEY, value TEXT NOT NULL UNIQUE);\
      CREATE TABLE use (name_id INTEGER, other_id INTEGER)"
    let t ← InternTable.new db "name"
    let a ← t.id "a"
    let b ← t.id "b"
    check "same string, same id" ((← t.id "a") == a && a != b)
    check "lookup" ((← t.id? "b") == some b && (← t.id? "c") == none)
    let c ← t.id "c"
    db.run "INSERT INTO use VALUES (?, NULL), (NULL, ?)" #[.int a, .int c]
    db.withImmediateTransaction do
      t.sweep #[{ table := "use", column := "name_id" }, { table := "use", column := "other_id" }]
    check "the sweep keeps the used entries"
      ((← db.queryInt64? "SELECT count(*) FROM name") == some 2 && (← t.id? "a") == some a)
    check "the sweep removes the unused entry" (← t.id? "b").isNone
    db.close
    IO.println "intern table ok"

def main : IO Unit := do
  testBasics
  testPool
  testInternTable
