/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Std.Data.TreeMap.Basic
public import Std.Sync.Mutex
public import Init.Data.String.Compare
import Init.While

/-!
# Pool

A pool keeps idle resources, for example database connections, by a key such as a file path. The
next user of the same key reuses an idle resource instead of opening a new one. Each resource can
hold state that costs memory, for example a page cache, so idle resources close after a while.
-/

namespace Lean.Server.Storage

variable {Resource : Type}

/-- An idle resource of a pool. -/
public structure IdleResource (Resource : Type) where
  resource : Resource
  /-- The time when the resource came back to the pool (`IO.monoMsNow`). -/
  returnedAt : Nat

/--
A pool of idle resources of type `Resource` by key. Safe to use from many threads.

The pool holds only idle resources: a user takes a resource out of the pool and gives it back
afterwards, so no two users share one.
-/
public structure Pool (Resource : Type) where
  /-- The idle resources of each key. -/
  idle : Std.Mutex (Std.TreeMap String (Array (IdleResource Resource)))
  /-- Closes a resource that the pool does not keep. -/
  close : Resource → IO Unit
  /-- The number of idle resources that the pool keeps for each key. -/
  maxIdle : Nat

namespace Pool

/-- An empty pool that closes resources with `close` and keeps `maxIdle` for each key. -/
public def new (close : Resource → IO Unit) (maxIdle : Nat) : BaseIO (Pool Resource) := do
  return { idle := ← Std.Mutex.new {}, close, maxIdle }

/-- Takes the idle resource of `key` that was returned last, if there is one. -/
public def take? (p : Pool Resource) (key : String) : BaseIO (Option Resource) :=
  p.idle.atomically do
    modifyGet fun idle =>
      match idle[key]?.bind (·.back?) with
      | some r => (some r.resource, idle.modify key (·.pop))
      | none => (none, idle)

/-- Gives `a` back to the pool for `key`. Closes it if the pool already keeps `maxIdle` of `key`. -/
public def give (p : Pool Resource) (key : String) (a : Resource) : IO Unit := do
  let r : IdleResource Resource := { resource := a, returnedAt := ← IO.monoMsNow }
  let isKept ←
    p.idle.atomically do
      modifyGet fun idle =>
        if (idle.getD key #[]).size < p.maxIdle then
          (true, idle.alter key fun rs? => some ((rs?.getD #[]).push r))
        else
          (false, idle)
  if !isKept then
    p.close a

/--
Removes the idle resources for which `drop` is true and closes them outside the lock. If `close`
fails, it closes the other resources and then throws the first error.
-/
def closeWhere (p : Pool Resource) (drop : String → Nat → Bool) : IO Unit := do
  let dropped ←
    p.idle.atomically do
      modifyGet fun idle => Id.run do
        let mut kept : Std.TreeMap String (Array (IdleResource Resource)) := {}
        let mut dropped := #[]
        for (key, as) in idle do
          let (out, stay) := as.partition fun r => drop key r.returnedAt
          dropped := dropped ++ out
          if !stay.isEmpty then
            kept := kept.insert key stay
        return (dropped, kept)
  let mut error? := none
  for r in dropped do
    if let .error e ← (p.close r.resource).toBaseIO then
      if error?.isNone then
        error? := some e
  if let some e := error? then
    throw e

/-- Closes the resources that have been idle for at least `maxIdleMs` milliseconds. -/
public def closeIdle (p : Pool Resource) (maxIdleMs : Nat) : IO Unit := do
  let now ← IO.monoMsNow
  p.closeWhere fun _ t => now - t ≥ maxIdleMs

/--
Starts a dedicated task that closes the resources that have been idle for at least `maxIdleMs`
milliseconds, every `periodMs` milliseconds. `IO.cancel` on the task stops it at the end of the
current period. The task ends with the first error of `close`.

A program ends only after all its tasks, so it cancels the task before it returns from `main`.
-/
public def startIdleTimer (p : Pool Resource) (maxIdleMs : Nat) (periodMs : UInt32)
    : BaseIO (Task (Except IO.Error Unit)) :=
  IO.asTask (prio := .dedicated) do
    while !(← IO.checkCanceled) do
      IO.sleep periodMs
      if !(← IO.checkCanceled) then
        p.closeIdle maxIdleMs

section Testing

/-! Only tests use the declarations of this section. -/

/-- The number of idle resources in the pool. -/
public def size (p : Pool Resource) : BaseIO Nat :=
  p.idle.atomically do return ((← get).valuesArray.map (·.size)).sum

end Testing

end Pool

end Lean.Server.Storage
