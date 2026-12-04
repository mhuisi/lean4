import Lean.Server.ReferenceIndex

/-!
Measures the latency of reference index queries on the core base file of the build, below an empty
delta and an empty live layer, as in a language server without local changes. The queries follow
the ilean-bench study: definitions, references, workspace symbols, auto-import lookups and module
imports. Each query runs in its own session, as each request of the server does. Benchmarks run
more queries than tests (`TEST_BENCH`).
-/

open Lean Server Lsp ReferenceIndex SQLite

/-- Runs `act` for a request that nobody cancels. -/
def uncancelled {Result : Type} (act : CancellableM Result) : IO Result := do
  match ← CancellableM.run (← RequestCancellationToken.new) act with
  | .ok result => return result
  | .error _ => throw <| .userError "the request was cancelled"

def coreBase : IO System.FilePath := do
  let some b ← IO.getEnv "BUILD_DIR"
    | throw <| .userError "BUILD_DIR is not set"
  return System.FilePath.mk b / "lib" / "lean" / "lean-index" / "core.db"

/-- Runs `act` on each input and prints the mean and the maximum time. Returns the result sum. -/
def timed {Input : Type} (name : String) (inputs : Array Input) (act : Input → IO Nat)
    : IO Nat := do
  let mut total := 0
  let mut sum := 0
  let mut max := 0
  for x in inputs do
    let t0 ← IO.monoNanosNow
    total := total + (← act x)
    let dt := (← IO.monoNanosNow) - t0
    sum := sum + dt
    max := Nat.max max dt
  let ms (ns : Nat) : Float := ns.toFloat / 1e6
  IO.println s!"measurement: {name}/mean {ms (sum / Nat.max 1 inputs.size)} ms"
  IO.println s!"measurement: {name}/max {ms max} ms"
  return total

/-- Every `step`-th row of `sql`, up to `n` rows, read with `read`. -/
def sample
    {Result : Type} (db : Connection) (sql : String) (n step : Nat) (read : Statement → IO Result)
    : IO (Array Result) := do
  let st ← db.prepare sql
  let mut result := #[]
  let mut i := 0
  while result.size < n do
    unless ← st.step do
      break
    if i % step == 0 then
      result := result.push (← read st)
    i := i + 1
  return result

def emptyLayer (path : System.FilePath) (kind : LayerKind) : IO Unit := do
  let db ← Connection.open path
  configureMutable db kind (cacheKiB := 512)
  createSchema db kind
  if kind == .delta then
    (← Indexer.new db kind).finishFirstBuild
  db.close

def main : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let isBench := (← IO.getEnv "TEST_BENCH") == some "1"
    let n := if isBench then 500 else 10
    let base ← coreBase
    let db ← openBase base
    let consts ←
      sample db
        "SELECT mn.value, n.value FROM ident i JOIN name n ON n.id = i.name_id \
          JOIN name mn ON mn.id = i.module_name_id WHERE i.local_number IS NULL ORDER BY i.id"
        n 97 fun st => return RefIdent.const (← st.columnText 0) (← st.columnText 1)
    let modules ←
      sample db
        "SELECT n.value FROM module m JOIN name n ON n.id = m.name_id \
          ORDER BY m.id"
        n 7 fun st => return (← st.columnText 0).toName
    db.close
    emptyLayer (dir / "delta.db") .delta
    emptyLayer (dir / "live.db") .live
    let idx ←
      ReferenceIndex.new #[
        { kind := .live, path := dir / "live.db" }, { kind := .delta, path := dir / "delta.db" },
        { kind := .base, path := base }
      ]
    let session (act : Session → CancellableM Nat) : IO Nat :=
      uncancelled <|
        idx.withSession act (onError := fun spec e => throw <| .userError s!"{spec.path}: {e}")
    discard <| timed "session" (Array.range n) fun _ => session fun _ => pure 0
    let defs ←
      timed "definition" consts fun c =>
        session fun s => do return if (← s.definitionOf? c).isSome then 1 else 0
    let refs ←
      timed "references" consts fun c =>
        session fun s => do
          return (← s.references c (includeDefinition := true) (limit := 100000)
            (keep := fun _ => pure true)).locations.size
    let natRefs ←
      timed "references_Nat" (Array.replicate (if isBench then 10 else 1) ()) fun _ =>
        session fun s => do
          return (← s.references (.const "Init.Prelude" "Nat") (includeDefinition := true)
            (limit := 100000) (keep := fun _ => pure true)).locations.size
    let queries := #[
      "sum_comm", "add_comm", "Nat.add", "List.map", "foldl", "isLt", "lt_of_le",
      "Array.size", "Nat.zz", "toString", "HashMap.insert", "succ_le", "id", "Eq"
    ]
    let queries := if isBench then (Array.replicate 10 queries).flatten else queries
    let symbols ←
      timed "workspace_symbols" queries fun q =>
        session fun s => do
          return (← s.symbols q (k := 1000) (includePrivate := true)
            (keep := fun _ => pure true)).size
    let names :=
      consts.map fun
        | .const _ n => n
        | .fvar _ n => n
    let autoImport ←
      timed "auto_import" names fun name =>
        session fun s => do return (← s.definitionsNamed #[name] (keep := fun _ => pure true)).size
    let imports ← timed "imports" modules fun m => session fun s => do return (← s.imports m).size
    let importedBy ←
      timed "imported_by" modules fun m => session fun s => do return (← s.importedBy m).size
    IO.println s!"results: definitions {decide (defs > 0)}, references {decide (refs > 0)}, \
      references of Nat {decide (natRefs > 1000)}, symbols {decide (symbols > 0)}, \
      auto-import {decide (autoImport > 0)}, imports {decide (imports > 0)}, \
      imported by {decide (importedBy > 0)}"
