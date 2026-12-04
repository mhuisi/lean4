import Lean.Server.Storage

/-!
Tests the work loop of the storage utilities: commands before batches, prioritized keys, retries,
the idle point, and a task that stops with an error.
-/

open Lean Server Storage

def check (msg : String) (b : Bool) : IO Unit := do
  unless b do
    throw <| .userError s!"check failed: {msg}"

def sortKeys (keys : Array String) : Array String := keys.qsort (· < ·)

inductive Cmd where
  | add (keys : Array String)
  | prioritize (keys : Array String)
  | fail
deriving Inhabited

def testWorkLoop : IO Unit := do
  let l ← WorkLoop.new (Command := Cmd)
  let processed ← IO.mkRef (#[] : Array (String × Nat))
  let batches ← IO.mkRef (#[] : Array (Array String))
  let errors ← IO.mkRef 0
  let idle ← IO.mkRef 0
  let h : WorkLoop.Handlers Cmd Unit Unit := {
    atStart := pure ()
    command := fun
      | .add keys =>
        for k in keys do
          discard <| WorkLoop.addItem k ()
      | .prioritize keys => WorkLoop.prioritize keys
      | .fail => throw <| .userError "failed"
    batch := fun ws => do
      batches.modify (·.push (ws.map (·.key)))
      for w in ws do
        -- The key "c" succeeds only in its second attempt.
        if w.key == "c" && w.attempts == 0 then
          WorkLoop.retryLater w
        else
          processed.modify (·.push (w.key, w.attempts))
    beforeIdle := do idle.modify (· + 1)
    log := fun _ => errors.modify (· + 1)
    batchSize := 2
    retryDelayMs := 10
  }
  -- Before `start`, the task keeps the commands, and `whenIdle` finishes at once.
  l.send (.add #["a", "b", "c", "d", "e"])
  l.send (.prioritize #["d", "e"])
  l.send .fail
  discard <| IO.asTask (prio := .dedicated) (l.run (pure { state := (), handlers := h }))
  IO.wait (← l.whenIdle)
  check "nothing before the start" (← batches.get).isEmpty
  -- The task handles all kept commands before its first batch.
  l.start
  IO.wait (← l.whenIdle)
  let first := (← batches.get)[0]?.getD #[]
  check "prioritized keys first" (sortKeys first == #["d", "e"])
  check "each key once" (sortKeys ((← processed.get).map (·.1)) == #["a", "b", "c", "d", "e"])
  check "the retried item last, in its second attempt" ((← processed.get).back? == some ("c", 1))
  check "a failing command is logged" ((← errors.get) == 1)
  check "idle" ((← idle.get) ≥ 1)
  l.send (.add #["f"])
  IO.wait (← l.whenIdle)
  check "a later command" ((← processed.get).back? == some ("f", 0))
  -- A task that stops with an error wakes up the waiters of `whenIdle`, and later waiters finish at
  -- once.
  let l ← WorkLoop.new (Command := Cmd)
  let h : WorkLoop.Handlers Cmd Unit Unit := {
    atStart := pure ()
    command := fun
      | .add keys =>
        for k in keys do
          discard <| WorkLoop.addItem k ()
      | _ => pure ()
    batch := fun _ => throw <| .userError "batch failed"
    beforeIdle := pure ()
    log := fun _ => pure ()
    batchSize := 2
  }
  l.send (.add #["a"])
  l.start
  let waiting ← l.whenIdle
  let run ← IO.asTask (prio := .dedicated) (l.run (pure { state := (), handlers := h }))
  check "the loop ends with the error" ((← IO.wait run) matches .error _)
  check "the waiter is woken up" (← IO.hasFinished waiting)
  check "a later waiter" (← IO.hasFinished (← l.whenIdle))
  IO.println "work loop ok"

/-- The task of the work loop runs until the process exits. -/
def main : IO Unit := do
  let code ←
    try
      testWorkLoop
      pure 0
    catch e =>
      IO.println s!"error: {e}"
      pure 1
  (← IO.getStdout).flush
  IO.Process.forceExit code
