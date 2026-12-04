import Lean.Server.References
import Lean.Server.ReferenceIndex

/-!
Differential test of the reference index: it indexes core module artifacts into SQLite layers and
compares the results of all reader queries with those of a simple in-memory oracle over the module
data, as sets.

It covers the precedence of layers (a live layer, a delta that shadows modules and hides one, and
two base files that both hold some modules), the first-build mode against batched builds, and the
dictionary sweep after rewrites and deletes.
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

def sampleModules : IO (Array Name) := do
  let dir := (← libDir) / "Init" / "Data" / "List"
  let mut mods := #[`Init.Prelude, `Init.Core]
  for e in ← dir.readDir do
    if e.path.extension == some "ilean" then
      mods := mods.push (Name.str `Init.Data.List (e.fileName.dropEnd 6).toString)
  return mods.qsort Name.lt

def loadIlean (m : Name) : IO Ilean := do
  let path := modToFilePath (← libDir) m "ilean"
  match ← Ilean.read path with
  | .ok (_, i) => return i
  | .error e => throw <| .userError s!"cannot read {path}: {e}"

/-! ## Changes of module data -/

def shiftRange (k : Nat) (r : Lsp.Range) : Lsp.Range :=
  ⟨⟨r.start.line + k, r.start.character⟩, ⟨r.end.line + k, r.end.character⟩⟩

def shiftLoc (k : Nat) (l : RefInfo.Location) : RefInfo.Location :=
  .mk (shiftRange k l.range) l.parentDecl?

def mapRefs (i : Ilean) (f : RefIdent → RefIdent) (g : RefInfo.Location → RefInfo.Location)
    : Lsp.ModuleRefs := Id.run do
  let mut m : Lsp.ModuleRefs := {}
  for (ident, info) in i.references do
    m :=
      Std.TreeMap.insert (α := RefIdent) (β := Lsp.RefInfo) m (f ident) {
        definition? := info.definition?.map g
        usages := info.usages.map g
      }
  return m

def mapDecls (i : Ilean) (f : String → String) (g : DeclInfo → DeclInfo) : Decls := Id.run do
  let mut m : Decls := {}
  for (name, d) in i.decls do
    m := Std.TreeMap.insert (α := String) (β := DeclInfo) m (f name) (g d)
  return m

/-- Moves all ranges of `i` down by `k` lines. -/
def shift (k : Nat) (i : Ilean) : Ilean := {
  i with
  references := mapRefs i id (shiftLoc k)
  decls :=
    mapDecls i id fun d => {
      d with
      rangeStartPosLine := d.rangeStartPosLine + k
      rangeEndPosLine := d.rangeEndPosLine + k
      selectionRangeStartPosLine := d.selectionRangeStartPosLine + k
      selectionRangeEndPosLine := d.selectionRangeEndPosLine + k
    }
}

/-- Renames all declarations of the module of `i`, which gives the dictionaries new entries. -/
def rename (suffix : String) (i : Ilean) : Ilean :=
  let m := i.module.toString
  let f : RefIdent → RefIdent
    | .const m' n => if m' == m then .const m' (n ++ suffix) else .const m' n
    | ident => ident
  {
    i with
    references := mapRefs i f fun l => .mk l.range (l.parentDecl?.map (· ++ suffix))
    decls := mapDecls i (· ++ suffix) id
  }

/-! ## Building layers -/

def buildLayer
    (path : System.FilePath) (kind : LayerKind) (ileans : Array Ilean) (isFirstBuild := true)
    : IO Unit := do
  let db ← Connection.open path
  if kind == .base then
    db.exec "PRAGMA journal_mode = DELETE"
  else
    configureMutable db kind (cacheKiB := 512)
  createSchema db kind
  let ix ← Indexer.new db kind
  if !isFirstBuild then
    ix.finishFirstBuild
  ix.withBatch do
    for i in ileans do
      ix.writeModule i (if kind == .live then none else some 0)
  if isFirstBuild && kind != .live then
    ix.finishFirstBuild
  db.close

/-! ## Normalized results -/

def showIdent : RefIdent → String
  | .const m n => s!"{m}/{n}"
  | .fvar m n => s!"{m}/fvar {n}"

def showRange (r : Lsp.Range) : String :=
  s!"{r.start.line}:{r.start.character}-{r.end.line}:{r.end.character}"

def showParent (name : String) (r s : Lsp.Range) : String := s!"{name}@{showRange r}/{showRange s}"

def sorted (a : Array String) : Array String := a.qsort (· < ·)

/-! ## The in-memory oracle -/

/-- The module data that the layers should give, by module. -/
abbrev Oracle := Std.TreeMap Name Ilean Name.quickCmp

def oracle (ileans : Array Ilean) : Oracle :=
  Std.TreeMap.ofArray (ileans.map fun i => (i.module, i)) Name.quickCmp

/-- An import with merged flags, as `module_import` stores it. -/
structure OracleImport where
  module : Name
  isPrivate : Bool
  isAll : Bool
  metaKind : LeanImportMetaKind

def mergedImports (i : Ilean) : Array OracleImport :=
  let groups := i.directImports.groupByKey (·.module)
  groups.toArray.map fun (m, imps) =>
    let kinds := imps.map (·.isMeta)
    {
      module := m.toName
      isPrivate := imps.all (·.isPrivate)
      isAll := imps.any (·.isAll)
      metaKind :=
        if kinds.all id then
          .meta
        else if kinds.all (!·) then
          .nonMeta
        else
          .full
    }

def Oracle.importedBy (o : Oracle) (m : Name) : Array OracleImport := Id.run do
  let mut result := #[]
  for (importer, i) in o do
    for imp in mergedImports i do
      if imp.module == m then
        result := result.push { imp with module := importer }
  return result

/-- The modules whose rows the references of `ident` can be in. -/
def Oracle.candidates (o : Oracle) (ident : RefIdent) : Array Ilean :=
  match ident with
  | .const .. => o.valuesArray
  | .fvar m _ => (o.get? m.toName).toArray

def showParentOf (decls : Decls) (parent? : Option String) : String :=
  toString <| parent?.bind fun p =>
    (Std.TreeMap.get? (α := String) (β := DeclInfo) decls p).map fun d =>
      s!"{p}@{showRange d.range}/{showRange d.selectionRange}"

def Oracle.references (o : Oracle) (ident : RefIdent) (includeDef : Bool)
    : Array String := Id.run do
  let mut result := #[]
  for i in o.candidates ident do
    let some info := Std.TreeMap.get? (α := RefIdent) (β := Lsp.RefInfo) i.references ident
      | continue
    let locs := (if includeDef then info.definition?.toArray else #[]) ++ info.usages
    for l in locs do
      result := result.push s!"{i.module} {showRange l.range} {showParentOf i.decls l.parentDecl?}"
  return result

def Oracle.definitionOf? (o : Oracle) (ident : RefIdent) : Option String := Id.run do
  for i in o.candidates ident do
    let some info := Std.TreeMap.get? (α := RefIdent) (β := Lsp.RefInfo) i.references ident
      | continue
    if let some l := info.definition? then
      return some s!"{i.module} {showRange l.range} {showParentOf i.decls l.parentDecl?}"
  return none

def newLoc (r : RefLocation) : String :=
  s!"{r.module} {showRange r.range} \
    {r.parent?.map fun p => showParent p.name p.range p.selectionRange}"

def showImport (m : Name) (isPrivate isAll : Bool) (kind : LeanImportMetaKind) : String :=
  s!"{m} {isPrivate} {isAll} {(toJson kind).compress}"

/-- Compares all queries for the modules `mods` between `o` and the reader `idx`. -/
def compare (label : String) (o : Oracle) (idx : ReferenceIndex) (mods : Array Name) : IO Unit := do
  let queries ←
    uncancelled <| idx.withSession
      (onError := fun spec e => throw <| .userError s!"{spec.path}: {e}")
      fun s => do
        let mut queries := 0
        for m in mods do
          -- imports and importers
          let oldImports := (o.get? m).map mergedImports |>.getD #[]
          let oldImports :=
            sorted <| oldImports.map fun i => showImport i.module i.isPrivate i.isAll i.metaKind
          let newImports :=
            sorted <|
              (← s.imports m).map fun i => showImport i.module i.isPrivate i.isAll i.metaKind
          check s!"{label}: imports of {m}" (oldImports == newImports)
          let oldBy :=
            sorted <|
              (o.importedBy m).map fun i => showImport i.module i.isPrivate i.isAll i.metaKind
          let newBy :=
            sorted <|
              (← s.importedBy m).map fun i => showImport i.module i.isPrivate i.isAll i.metaKind
          check s!"{label}: importers of {m}" (oldBy == newBy)
          queries := queries + 2
          let some i := o.get? m
            | continue
          let refs := i.references
          let decls := i.decls
          let mut n := 0
          for (ident, info) in refs do
            n := n + 1
            let locs := info.definition?.toArray ++ info.usages
            -- `findAt` at some positions
            for h : j in [0:locs.size] do
              if (n + j) % 5 != 0 then
                continue
              let pos := locs[j].range.start
              let oldAt := sorted <| (refs.findAt pos (includeStop := true)).map showIdent
              let newAt :=
                sorted <| (← s.findAt m pos (includeStop := true)).map (showIdent ·.ident)
              check s!"{label}: findAt {m} {pos.line}:{pos.character}: {oldAt} vs {newAt}"
                (oldAt == newAt)
              queries := queries + 1
            -- references and definitions of the constants of this module, and of some others
            let isLocal :=
              match ident with
              | .const m' _ => m' == m.toString
              | _ => false
            if isLocal || n % 50 == 0 then
              for includeDef in [true, false] do
                let oldR := sorted <| o.references ident includeDef
                let newR :=
                  sorted <| (← s.references ident includeDef (limit := 100000)
                    (keep := fun _ => pure true)).locations.map newLoc
                check
                  s!"{label}: references of {showIdent ident} ({includeDef}): {oldR.size} vs \
                    {newR.size}"
                  (oldR == newR)
              let oldDef? := o.definitionOf? ident
              let newDef? := (← s.definitionOf? ident).map newLoc
              check s!"{label}: definition of {showIdent ident}: {oldDef?} vs {newDef?}"
                (oldDef? == newDef?)
              queries := queries + 3
          -- outgoing calls of each declaration
          for d in decls.keysArray do
            let mut oldOut := #[]
            for (ident, info) in refs do
              for u in info.usages do
                if u.parentDecl? == some d then
                  oldOut := oldOut.push s!"{showIdent ident} {showRange u.range}"
            let newOut :=
              (← s.outgoing m d).map fun o => s!"{showIdent o.ident} {showRange o.range}"
            check s!"{label}: outgoing calls of {d}" (sorted oldOut == sorted newOut)
            queries := queries + 1
        return queries
  IO.println s!"{label}: ok"
  check s!"{label}: enough queries ({queries})" (queries > 10000)

/-! ## Dictionaries -/

def unusedEntries (db : Connection) : IO (Int64 × Int64) := do
  let names? ←
    db.queryInt64? "SELECT count(*) FROM name WHERE id NOT IN (\
      \n    SELECT name_id FROM module UNION SELECT module_name_id FROM ident\
      \n    UNION SELECT name_id FROM ident WHERE name_id IS NOT NULL\
      \n    UNION SELECT parent_name_id FROM ref WHERE parent_name_id IS NOT NULL\
      \n    UNION SELECT name_id FROM decl UNION SELECT imported_name_id FROM module_import\
      \n    UNION SELECT module_name_id FROM artifact)"
  let idents? ←
    db.queryInt64? "SELECT count(*) FROM ident WHERE id NOT IN (SELECT ident_id FROM ref)"
  return (names?.getD (-1), idents?.getD (-1))

def main : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let mods ← sampleModules
    let ileans ← mods.mapM loadIlean
    let mut refCount := 0
    for i in ileans do
      for (_, info) in i.references do
        refCount := refCount + info.usages.size + info.definition?.toArray.size
    check s!"sample size ({mods.size} modules, {refCount} references)"
      (mods.size > 20 && refCount > 20000)
    IO.println "sample ok"

    -- One base file, built in first-build mode and in batched mode.
    let first := dir / "first.db"
    let batched := dir / "batched.db"
    buildLayer first .base ileans
    buildLayer batched .base ileans (isFirstBuild := false)
    let o := oracle ileans
    compare "first build" o (← ReferenceIndex.new #[{ kind := .base, path := first }]) mods
    compare "batched" o (← ReferenceIndex.new #[{ kind := .base, path := batched }]) mods

    -- Layers: X is in the delta, Y is hidden by the delta, Z is in the live layer, and the second
    -- base file holds stale copies of X and of the first modules.
    let some x := mods[3]?
      | throw <| .userError "too few modules"
    let some y := mods[5]?
      | throw <| .userError "too few modules"
    let some z := mods[7]?
      | throw <| .userError "too few modules"
    let get (m : Name) : IO Ilean :=
      (ileans.find? (·.module == m)).getDM (throw <| .userError s!"{m} is missing")
    let delta := dir / "delta.db"
    let db ← Connection.open delta
    configureMutable db .delta (cacheKiB := 512)
    createSchema db .delta
    let ix ← Indexer.new db .delta
    ix.finishFirstBuild
    ix.withBatch do
      ix.writeModule (shift 1000 (← get x)) (some 1)
      ix.setEmptyModule y
    let live := dir / "live.db"
    buildLayer live .live #[shift 2000 (← get z)]
    let stale := dir / "stale.db"
    buildLayer stale .base ((ileans.extract 0 3).map (shift 500) |>.push (shift 3000 (← get x)))
    let expected :=
      ileans.filterMap fun i =>
        if i.module == y then
          none
        else if i.module == x then
          some (shift 1000 i)
        else if i.module == z then
          some (shift 2000 i)
        else
          some i
    let idx ←
      ReferenceIndex.new #[
        { kind := .live, path := live }, { kind := .delta, path := delta },
        { kind := .base, path := first }, { kind := .base, path := stale }
      ]
    compare "layers" (oracle expected) idx mods
    -- A delta in its first build counts as empty.
    let fresh := dir / "fresh.db"
    let db2 ← Connection.open fresh
    configureMutable db2 .delta (cacheKiB := 512)
    createSchema db2 .delta
    let ix2 ← Indexer.new db2 .delta
    ix2.withBatch do ix2.writeModule (shift 1000 (← get x)) (some 1)
    compare "first build of the delta" o
      (← ReferenceIndex.new #[{ kind := .delta, path := fresh }, { kind := .base, path := first }])
      mods

    -- Dictionary sweep after rewrites and deletes in the delta.
    ix.withBatch do
      for k in [1:4] do
        ix.writeModule (rename s!"'{k}" (← get x)) (some 2)
      for i in ileans.extract 8 12 do
        ix.writeModule (rename "''" i) (some 3)
      for i in ileans.extract 8 12 do
        discard <| ix.deleteModule i.module
    let (names, idents) ← unusedEntries db
    check s!"unused entries before the sweep ({names}, {idents})" (names > 0 && idents > 0)
    ix.sweepDeltaIfDue
    let (names, idents) ← unusedEntries db
    check s!"unused entries after the sweep ({names}, {idents})" (names == 0 && idents == 0)
    ix.withBatch do ix.writeModule (shift 1000 (← get x)) (some 1)
    compare "after the sweep" (oracle expected) idx mods
    IO.println "sweep ok"

    -- Idle connections stay in the pool until they have been idle for the given time.
    let pooled ← idx.store.idleConnections
    idx.store.closeIdle (maxIdleMs := 3600000)
    let kept ← idx.store.idleConnections
    idx.store.closeIdle (maxIdleMs := 0)
    IO.println s!"idle connections: {decide (pooled > 0)}, kept: {decide (kept == pooled)}, \
      after close: {← idx.store.idleConnections}"
    compare "after closing idle connections" (oracle expected) idx mods

    -- A cancellation stops the running statements of the session.
    let cancelTk ← RequestCancellationToken.new
    let stopped ←
      CancellableM.run cancelTk <| idx.withSession
        (onError := fun _ _ => pure ())
        fun s => do
          let some l := s.layers.find? (·.spec.kind == .base)
            | return "no base layer"
          let st ← l.conn.db.prepare "SELECT * FROM ref"
          discard <| st.step
          cancelTk.cancelByCancelRequest
          try
            for i in [0:1000000] do
              unless ← st.step do
                return "not stopped"
              if i % 1000 == 0 then
                IO.sleep 1
            return "not stopped"
          catch e : IO.Error =>
            return if isErrorCode e ResultCode.interrupt then "stopped" else s!"{e}"
    IO.println s!"cancellation: {stopped.toOption.getD "cancelled"}"
    compare "after a cancellation" (oracle expected) idx mods
    -- SQLite ignores an interrupt while no statement runs, so `references` checks the request.
    let idleTk ← RequestCancellationToken.new
    let between ←
      CancellableM.run idleTk <| idx.withSession
        (onError := fun _ _ => pure ())
        fun s => do
          idleTk.cancelByCancelRequest
          let found ←
            s.references (.const "M" "x") (includeDefinition := true) (limit := 100000)
              (keep := fun _ => pure true)
          return found.locations.size
    check "a cancellation between statements stops `references`" (between matches .error _)

    -- A base file that is damaged in place is skipped until its stat changes, and reported once.
    let copy := dir / "copy.db"
    IO.FS.writeBinFile copy (← IO.FS.readBinFile first)
    let errors ← IO.mkRef 0
    let didx ← ReferenceIndex.new #[{ kind := .base, path := copy }]
    let importCount : IO (Except String Nat) := do
      try
        uncancelled <| didx.withSession
          (onError := fun _ _ => errors.modify (· + 1))
          fun s => do
            let mut n := 0
            for m in mods do
              n := n + (← s.imports m).size
            return .ok n
      catch e =>
        return .error (toString e)
    let before ← importCount
    let bytes ← IO.FS.readBinFile copy
    let pageSize :=
      match (bytes[16]!.toNat <<< 8) ||| bytes[17]!.toNat with
      | 1 => 65536
      | n => n
    -- Same size, so the check at open passes, but no b-tree page after the first one is valid.
    let garbage := (bytes.extract 0 pageSize) ++ ⟨Array.replicate (bytes.size - pageSize) 0x5A⟩
    IO.FS.writeBinFile copy garbage
    let damaged ← importCount
    let again ← importCount
    let fresh := dir / "copy.db.new"
    IO.FS.writeBinFile fresh bytes
    IO.FS.rename fresh copy
    let repaired ← importCount
    let ok (r : Except String Nat) : Bool := r.toOption.any (· > 0)
    let empty (r : Except String Nat) : Bool := r.toOption.all (· == 0)
    -- A value above `baseValueLimit` cannot be read from a base file.
    let big := dir / "big.db"
    IO.FS.writeBinFile big (← IO.FS.readBinFile first)
    let rw ← Connection.open big
    rw.run "INSERT INTO name (value) VALUES (?)"
      #[.text (String.ofList (List.replicate 2000000 'x'))]
    rw.close
    let readNames? (db : Connection) : IO (Option UInt32) := do
      try
        let st ← db.prepare "SELECT value FROM name"
        while ← st.step do
          discard <| st.columnText 0
        return none
      catch e =>
        return errorCode? e
    let fromBase? ← readNames? (← openBase big)
    let plain? ← readNames? (← Connection.open big (readOnly := true))
    IO.println s!"value above the limit of base files: {fromBase? == some ResultCode.tooBig}, \
      without the limit: {plain? == none}, damage: {isDamageCode ResultCode.tooBig}"
    IO.println s!"damaged base file: works before: {ok before}, fails: {empty damaged}, \
      skipped: {again matches .ok 0}, works after a replacement: {ok repaired}, reports: \
      {← errors.get}"
