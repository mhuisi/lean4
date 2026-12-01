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

public section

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
def workerLayers (live : System.FilePath) : IO (Array LayerSpec) := do
  let dir := live.parent.bind (·.parent) |>.getD "."
  let mut layers :=
    #[{ kind := .live, path := live }, { kind := .delta, path := deltaFileIn dir (← getBuildDir) }]
  for libDir in ← searchPathRef.get do
    let base := baseFileOf libDir
    if ← base.pathExists then
      layers := layers.push { kind := .base, path := base }
  return layers

/-- The index of a file worker: its reader, and its writer for the live layer. -/
structure WorkerIndex where
  reader : ReferenceIndex
  live : System.FilePath
  workerId : Nat

/-- The index of this file worker, if the watchdog passed one. -/
builtin_initialize workerIndexMutex : Std.Mutex (Option WorkerIndex) ← Std.Mutex.new none

/-- Sets up the index of this file worker from the options that the watchdog passed. -/
def initWorkerIndex (opts? : Option WorkerIndexOptions) : IO (Option WorkerIndex) := do
  let some opts := opts?
    | return none
  let reader ← ReferenceIndex.new (← workerLayers opts.livePath)
  reader.startIdleTimer
  let idx : WorkerIndex := { reader, live := opts.livePath, workerId := opts.workerId }
  workerIndexMutex.atomically (set (some idx))
  return some idx

/-- Runs `act` in a session of the index of this file worker. Logs each damaged base file once. -/
def WorkerIndex.withSession
    (idx : WorkerIndex) (act : Session → IO α) (cancel : Array (Task Unit) := #[])
    : IO α :=
  idx.reader.withSession act (cancel := cancel)
    (onError := fun spec e => do
      -- The watchdog logs base files that it cannot use, for example of another format version.
      if spec.kind == .base && isDamageCode ((SQLite.errorCode? e).getD 0) then
        IO.eprintln s!"cannot read the reference index {spec.path}: {e}")

/-- The definition of the constant `decl` of `module` in the index of this file worker. -/
def findDefinition? (module : Name) (decl : Name) : IO (Option RefLocation) := do
  let some idx ← workerIndexMutex.atomically get
    | return none
  idx.withSession fun s => s.definitionOf? (.const module.toString decl.toString)

/--
The exact candidates for an unknown identifier `x`, relative to the open namespaces: `x` itself,
`ns.x` for each open namespace `ns` unless `x` is in its exception list, and the `from` name of
each `open … renaming from → x`.
-/
def exactCandidates (q : LeanModuleQuery) : Array Name := Id.run do
  let x := q.identifier.toName
  let mut result := #[x]
  for o in q.openNamespaces do
    match o with
    | .allExcept ns exceptions =>
      unless exceptions.contains x do
        result := result.push (ns ++ x)
    | .renamed «from» to =>
      if to == x then
        result := result.push «from»
  return result

/--
Answers an auto-import query: exact matches by direct lookups, then other names from the symbol
index, without private names, up to 10 results.
-/
def queryModule (s : Session) (q : LeanModuleQuery) (cancelled : IO Bool := pure false)
    : IO LeanQueriedModule := do
  let exact ← s.definitionsNamed ((exactCandidates q).map (·.toString))
  let mut result : Array LeanIdentifier := #[]
  for m in exact do
    if m.isPrivate then continue
    let decl := m.name.toName
    unless result.any (·.decl == decl) do
      result := result.push { module := m.module, decl, isExactMatch := true }
  if result.size < 10 && !q.identifier.isEmpty then
    for m
        in ← s.symbols q.identifier (k := 10) (includePrivate := false) (cancelled := cancelled) do
      if result.size ≥ 10 then break
      let decl := m.name.toName
      unless result.any (·.decl == decl) do
        result := result.push { module := m.module, decl, isExactMatch := false }
  return result

end Lean.Server.ReferenceIndex
