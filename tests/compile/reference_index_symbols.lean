import Lean.Server.ReferenceIndex

/-!
Tests the symbol search of the reference index: the split of queries into words, the matching
rules, a property test over the definition names of core artifacts against a brute-force search,
short queries, and the order of results over several layers after later inserts and deletes.
-/

open Lean Server Lsp ReferenceIndex SQLite

/-- Runs `act` for a request that nobody cancels. -/
def uncancelled {Result : Type} (act : CancellableM Result) : IO Result := do
  match ← CancellableM.run (← RequestCancellationToken.new) act with
  | .ok result => return result
  | .error _ => throw <| .userError "the request was cancelled"

def check (msg : String) (b : Bool) : IO Unit := do
  unless b do
    throw <| .userError s!"check failed: {msg}"

def libDir : IO System.FilePath := do
  let some b ← IO.getEnv "BUILD_DIR"
    | throw <| .userError "BUILD_DIR is not set"
  return System.FilePath.mk b / "lib" / "lean"

def words : IO Unit := do
  for q in ["sum_comm", "sumComm", "HTTPServer", "Fin.sum", "lt_of_le", "isLt", "α_β.γδ", "x'"] do
    IO.println s!"{q}: {splitWords q} {repr (SymbolQuery.parse q).substring?}"
  let m (q n : String) := (SymbolQuery.parse q).matches n
  check "sum_comm" (m "sum_comm" "Finset.sum_comm" && m "sum_comm" "sum_add_comm")
  check "Fin.sum" (m "Fin.sum" "Finset.sum_comm")
  check "omm" (m "omm" "mul_comm")
  check "order" (! m "comm_sum" "Finset.sum_comm")
  check "lt_of_le" (m "lt_of_le" "Nat.lt_of_le" && ! m "lt_of_le" "Nat.le_of_lt")
  check "isLt" (m "isLt" "Nat.isLt")
  check "case" (m "SUM_COMM" "Finset.sum_comm")
  check "non-ASCII" (m "αβγ" "foo.αβγ" && ! m "αβγ" "foo.αβδ" && m "αβ" "αβ")
  check "no acronyms" (! m "smcm" "Finset.sum_comm")

/-! ## Layers with synthetic definitions -/

def defsIlean (module : Name) (names : Array String) : Ilean := Id.run do
  let mut refs : Lsp.ModuleRefs := {}
  for h : i in [0:names.size] do
    refs :=
      Std.TreeMap.insert (α := RefIdent) (β := Lsp.RefInfo) refs (.const module.toString names[i]) {
        definition? := some (.mk ⟨⟨i, 0⟩, ⟨i, 1⟩⟩ none)
        usages := #[]
      }
  return { module, directImports := #[], references := refs, decls := {} }

def newLayer (path : System.FilePath) (kind : LayerKind) : IO Indexer := do
  let db ← Connection.open path
  if kind == .base then
    db.exec "PRAGMA journal_mode = DELETE"
  else
    configureMutable db kind (cacheKiB := 512)
  createSchema db kind
  Indexer.new db kind

/-- `Session.symbols` with the settings of workspace symbols, unless the test overrides them. -/
def symbols (s : Session) (q : String) (k := 1000) (includePrivate := true) (cap := 100000)
    : CancellableM (Array SymbolMatch) :=
  s.symbols q (k := k) (includePrivate := includePrivate) (keep := fun _ => pure true) (cap := cap)

def showMatch (m : SymbolMatch) : String := s!"{m.module}:{m.name}"

def layers : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let base ← newLayer (dir / "base.db") .base
    base.withBatch do
      base.writeModule
        (defsIlean `A #[
          "Nat.add_comm", "Nat.mul_comm", "List.sum_comm", "Eq",
          "id", "ID", "_private.A.0.secret_comm"
        ])
        (some 0)
      base.writeModule (defsIlean `B #["Finset.sum_comm", "sum_add_comm", "Or", "comm"]) (some 0)
    base.finishFirstBuild
    base.db.close
    let delta ← newLayer (dir / "delta.db") .delta
    delta.finishFirstBuild
    -- B moves to the delta with other definitions, and C is new.
    delta.withBatch do
      delta.writeModule (defsIlean `B #["Finset.sum_comm'", "zz_comm"]) (some 1)
      delta.writeModule (defsIlean `C #["c_comm", "a_very_long_name_comm"]) (some 1)
    -- A later rewrite of C and a later insert of D, with names of all lengths
    delta.withBatch do
      delta.writeModule (defsIlean `C #["c_comm", "cc_comm"]) (some 2)
      delta.writeModule (defsIlean `D #["d_comm", "dddddddddd_comm"]) (some 2)
    let live ← newLayer (dir / "live.db") .live
    live.withBatch do live.writeModule (defsIlean `D #["live_comm"]) none
    let idx ←
      ReferenceIndex.new #[
        { kind := .live, path := dir / "live.db" }, { kind := .delta, path := dir / "delta.db" },
        { kind := .base, path := dir / "base.db" }
      ]
    uncancelled <| idx.withSession
      (onError := fun _ _ => pure ())
      fun s => do
        let r ← symbols s "comm"
        IO.println s!"comm: {r.map showMatch}"
        let lengths := r.map (·.userName.length)
        check "shortest first" (lengths == lengths.qsort (· ≤ ·))
        let r ← symbols s "comm" (k := 3)
        IO.println s!"comm, k = 3: {r.map showMatch}"
        IO.println s!"comm, public: {(← symbols s "comm" (includePrivate := false)).map showMatch}"
        IO.println s!"id: {(← symbols s "id").map showMatch}"
        IO.println s!"Or: {(← symbols s "Or").map showMatch}"
        IO.println s!"exact: \
          {(← s.definitionsNamed #["Nat.add_comm", "zz_comm", "missing"]
            (keep := fun _ => pure true)).map showMatch}"
        IO.println s!"B moved: {(← symbols s "Finset").map showMatch}"

/-! ## Property test over core names -/

def loadCore : IO (Array Ilean) := do
  let dir := (← libDir) / "Init" / "Data" / "List"
  let mut result := #[]
  for e in ← dir.readDir do
    if e.path.extension == some "ilean" then
      let .ok (_, i) ← Ilean.read e.path
        | throw <| .userError s!"cannot read {e.path}"
      result := result.push i
  return result

/-- A query of random words of `name`, in order. -/
def randomQuery (name : String) (gen : StdGen) : String × StdGen := Id.run do
  let cs := name.toList.toArray
  let mut gen := gen
  let mut parts := #[]
  let mut pos := 0
  let (n, g) := randNat gen 1 3
  gen := g
  for _ in [0:n] do
    if pos + 3 > cs.size then
      break
    let (start, g) := randNat gen pos (cs.size - 3)
    let (len, g) := randNat g 3 (min 6 (cs.size - start))
    gen := g
    parts := parts.push (String.ofList (cs.extract start (start + len)).toList)
    pos := start + len
  return (" ".intercalate parts.toList, gen)

def property : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let ileans ← loadCore
    let ix ← newLayer (dir / "core.db") .base
    ix.withBatch do
      for i in ileans do
        ix.writeModule i (some 0)
    ix.finishFirstBuild
    ix.db.close
    let mut defs : Array String := #[]
    for i in ileans do
      for (ident, info) in i.references do
        if let (.const m n, some _) := (ident, info.definition?) then
          if m == i.module.toString then
            defs := defs.push (userFacingName n)
    let idx ← ReferenceIndex.new #[{ kind := .base, path := dir / "core.db" }]
    uncancelled <| idx.withSession
      (onError := fun _ _ => pure ())
      fun s => do
        let mut gen := mkStdGen 42
        for h : i in [0:defs.size] do
          if i % 37 != 0 then
            continue
          let (q, g) := randomQuery defs[i] gen
          gen := g
          if q.isEmpty then
            continue
          let r ← symbols s q (k := 1000000) (cap := 1000000)
          let parsed := SymbolQuery.parse q
          -- Only words of 3 or more characters use the index. Otherwise, the whole query must be a
          -- substring, which a query of several parts is not.
          if parsed.substring?.isNone then
            check s!"{q} finds {defs[i]}" (r.any (·.userName == defs[i]))
          -- the results are exactly the matching definitions
          let expected := defs.filter parsed.matches |>.qsort (· < ·)
          let found := (r.map (·.userName)).qsort (· < ·)
          check s!"{q}: {found.size} results, {expected.size} expected" (found == expected)
    IO.println "property ok"

def main : IO Unit := do
  words
  layers
  property
