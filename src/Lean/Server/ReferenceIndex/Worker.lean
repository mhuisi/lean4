/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Symbols
public import Lean.Server.ReferenceIndex.Live
public import Lean.Server.ReferenceIndex.Maintainer
public import Lean.Data.Lsp.Internal
public import Lean.Data.Lsp.InitShutdown
import Lean.Util.Path
import Lean.PrivateName
import Init.Data.ToString.Macro
import Init.Data.String.Legacy
import Init.Data.String.TakeDrop
import Init.Data.String.Search

/-!
# The reference index in file workers

The watchdog passes the path of its live layer and the ID of each file worker in the `initialize`
request. A file worker finds the delta next to the live directory, and the base files in the library
directories of its search path, which it gets from the environment of the watchdog. It writes the
data of its open file into the live layer and reads the index for definition positions and
auto-import.
-/

namespace Lean.Server.ReferenceIndex
open Lean.Lsp

/--
The layers of a file worker whose watchdog session has its live layer at `live`: the live layer, the
delta next to the live directory, and the base files of the library directories on the search path.
-/
public def workerLayers (live : System.FilePath) : IO (Array LayerSpec) := do
  let dir := live.parent.bind (·.parent) |>.getD "."
  let delta := deltaFileIn dir (← getBuildDir)
  -- All base files, as in `Maintainer.layers`: the reader skips those that are missing.
  return #[{ kind := .live, path := live }, { kind := .delta, path := delta }]
    ++ (← searchPathRef.get).toArray.map ({ kind := .base, path := baseFileOf · })

/-- The index of a file worker: its reader, and its writer for the live layer. -/
public structure WorkerIndex where
  reader : ReferenceIndex
  live : System.FilePath
  workerId : Nat

/-- Sets up the index of this file worker from the options that the watchdog passed. -/
public def initWorkerIndex? (opts? : Option WorkerIndexOptions) : IO (Option WorkerIndex) := do
  let some opts := opts?
    | return none
  let reader ← ReferenceIndex.new (← workerLayers opts.livePath)
  discard <| reader.startIdleTimer
  let idx : WorkerIndex := { reader, live := opts.livePath, workerId := opts.workerId }
  return some idx

/-- Runs `act` in a session of the index of this file worker. Logs each damaged base file once. -/
public def WorkerIndex.withSession
    {Result : Type} (idx : WorkerIndex) (act : Session → CancellableM Result)
    : CancellableM Result :=
  idx.reader.withSession act
    (onError := fun spec e => do
      -- The watchdog logs base files that it cannot use, for example of another format version.
      if spec.kind == .base && (SQLite.errorCode? e).any isDamageCode then
        IO.eprintln s!"cannot read the reference index {spec.path}: {e}")

/-- The definition of the constant `decl` of `module` in the index of this file worker. -/
public def WorkerIndex.findDefinition? (idx : WorkerIndex) (module : Name) (decl : Name)
    : CancellableM (Option RefLocation) :=
  idx.withSession fun s => s.definitionOf? (.const module.toString decl.toString)

/--
The exact candidates for an unknown identifier `x`, relative to the open namespaces: `x` itself,
`ns.x` for each open namespace `ns` unless `x` is in its exception list, and the `from` name of
each `open … renaming from → x`.
-/
public def exactCandidates (q : LeanModuleQuery) : Array Name := Id.run do
  let x := q.identifier.toName
  let mut result := #[x]
  for o in q.openNamespaces do
    match o with
    | .allExcept ns exceptions =>
      if ! exceptions.contains x then
        result := result.push (ns ++ x)
    | .renamed «from» to =>
      if to == x then
        result := result.push «from»
  return result

/--
Answers an auto-import query: exact matches by direct lookups, then other names from the symbol
index, without private names, up to 10 results.
-/
public def queryModule (s : Session) (q : LeanModuleQuery) : CancellableM LeanQueriedModule := do
  let exact ← s.definitionsNamed ((exactCandidates q).map (·.toString)) (keep := fun _ => pure true)
  let mut result : Array LeanIdentifier := #[]
  for m in exact do
    if m.isPrivate then
      continue
    let decl := m.name.toName
    if ! result.any (·.decl == decl) then
      result := result.push { module := m.module, decl, isExactMatch := true }
  if result.size < 10 && !q.identifier.isEmpty then
    for m
        in ← s.symbols q.identifier (k := 10) (includePrivate := false)
          (keep := fun _ => pure true) do
      if result.size ≥ 10 then
        break
      let decl := m.name.toName
      if ! result.any (·.decl == decl) then
        result := result.push { module := m.module, decl, isExactMatch := false }
  return result

end Lean.Server.ReferenceIndex
