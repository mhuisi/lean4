/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Schema
public import Lean.Server.Ilean
public import Std.Data.HashMap.Basic
public import Std.Data.TreeMap.Basic
public import Init.Data.Ord.SInt
import Lean.PrivateName
import Init.Data.ToString.Macro
import Init.Data.Range
import Init.Data.String.Length
import Init.While

public section

/-!
# Indexer

The indexer copies module data (`Ilean`) into a layer. The watchdog uses it for the delta,
`lean --ilean-index` for base files, and file workers for the live layer.

To replace a module, the indexer deletes the old rows of the module, one key range per table, and
writes the new rows. The caller groups many modules into one transaction with `Indexer.withBatch`.

The dictionaries `name` and `ident` keep entries that no row uses any more after a rewrite.
`Indexer.sweepInTransaction` removes them.

An indexer is not for concurrent use: its owner serializes the calls. The caches are tree maps,
because other threads can reach the indexer of a `LiveWriter`, and Lean copies a hash map that
several threads can reach on each insert.
-/

namespace Lean.Server.ReferenceIndex
open Lean.SQLite Lean.Lsp

/-- The prepared statements and caches that the indexer uses on one connection. -/
structure Indexer where
  db : Connection
  kind : LayerKind
  selectName : Statement
  insertName : Statement
  selectIdent : Statement
  selectLocalIdent : Statement
  insertIdent : Statement
  selectModule : Statement
  insertModule : Statement
  updateModule : Statement
  deleteModuleRow : Statement
  deleteRefs : Statement
  deleteDecls : Statement
  deleteImports : Statement
  selectSymbolRows : Statement
  deleteTrigram : Statement
  deleteSymbols : Statement
  insertRef : Statement
  insertDecl : Statement
  insertImport : Statement
  insertTrigram : Statement
  insertSymbol : Statement
  /-- Name ids of the current batch. Cleared after each batch, so memory stays bounded. -/
  nameCache : IO.Ref (Std.TreeMap String Int64)
  /-- Ident ids of the current batch, by module name id and name id. -/
  identCache : IO.Ref (Std.TreeMap (Int64 × Int64) Int64 lexOrd.compare)
  /-- The next counter for row ids in `symbol_trigram`. -/
  symbolCounter : IO.Ref Nat
  /-- Module rewrites and deletes in this session that `delta_state` does not count yet. -/
  pendingRewrites : IO.Ref Nat

namespace Indexer

/-- Prepares the statements of an indexer for a layer of kind `kind`. -/
def new (db : Connection) (kind : LayerKind) : IO Indexer := do
  let p (sql : String) := db.prepare sql (persistent := true)
  let counter ←
    if kind == .delta then
      pure <| (← db.queryInt64? "SELECT next_symbol_counter FROM delta_state").map (·.toNatClampNeg)
        |>.getD 0
    else
      -- Base files get their symbol row ids in one build.
      pure <| ((← db.queryInt64? "SELECT max(trigram_rowid) FROM symbol").map
        (·.toNatClampNeg % 2 ^ 40 + 1)).getD 0
  return {
    db
    kind
    selectName := ← p "SELECT id FROM name WHERE value = ?"
    insertName := ← p "INSERT INTO name (value) VALUES (?)"
    selectIdent :=
      ← p "SELECT id FROM ident WHERE name_id = ? AND module_name_id = ? AND local_number IS NULL"
    selectLocalIdent :=
      ← p "SELECT id FROM ident WHERE name_id IS NULL AND module_name_id = ? AND local_number = ?"
    insertIdent := ← p "INSERT INTO ident (module_name_id, name_id, local_number) VALUES (?, ?, ?)"
    selectModule := ← p "SELECT id FROM module WHERE name_id = ?"
    insertModule := ← p "INSERT INTO module (name_id, content_hash, max_line_span) VALUES (?, ?, ?)"
    updateModule := ← p "UPDATE module SET content_hash = ?, max_line_span = ? WHERE id = ?"
    deleteModuleRow := ← p "DELETE FROM module WHERE id = ?"
    deleteRefs := ← p "DELETE FROM ref WHERE module_id = ?"
    deleteDecls := ← p "DELETE FROM decl WHERE module_id = ?"
    deleteImports := ← p "DELETE FROM module_import WHERE module_id = ?"
    selectSymbolRows := ← p "SELECT trigram_rowid FROM symbol WHERE module_id = ?"
    deleteTrigram := ← p "DELETE FROM symbol_trigram WHERE rowid = ?"
    deleteSymbols := ← p "DELETE FROM symbol WHERE module_id = ?"
    insertRef := ← p "INSERT OR IGNORE INTO ref VALUES (?, ?, ?, ?, ?, ?, ?, ?)"
    insertDecl := ← p "INSERT OR REPLACE INTO decl VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)"
    insertImport := ← p "INSERT OR REPLACE INTO module_import VALUES (?, ?, ?, ?, ?)"
    insertTrigram := ← p "INSERT INTO symbol_trigram (rowid, name) VALUES (?, ?)"
    insertSymbol := ← p "INSERT OR REPLACE INTO symbol VALUES (?, ?, ?, ?)"
    nameCache := ← IO.mkRef {}
    identCache := ← IO.mkRef {}
    symbolCounter := ← IO.mkRef counter
    pendingRewrites := ← IO.mkRef 0
  }

/-- The id of the name `s`, if the layer has it. -/
def nameId? (ix : Indexer) (s : String) : IO (Option Int64) := do
  if let some id := (← ix.nameCache.get)[s]? then
    return some id
  let id? ← ix.selectName.firstRow? #[.text s] (·.columnInt64 0)
  if let some id := id? then
    ix.nameCache.modify (·.insert s id)
  return id?

/-- The id of the name `s`. Adds the name if the layer does not have it. -/
def nameId (ix : Indexer) (s : String) : IO Int64 := do
  if let some id ← ix.nameId? s then
    return id
  ix.insertName.run #[.text s]
  let id ← ix.db.lastInsertRowid
  ix.nameCache.modify (·.insert s id)
  return id

/-- The id of the ident of the constant `nameId` in `moduleNameId`. Adds it if necessary. -/
def constIdentId (ix : Indexer) (moduleNameId nameId : Int64) : IO Int64 := do
  if let some id := (← ix.identCache.get)[(moduleNameId, nameId)]? then
    return id
  let id ←
    match ← ix.selectIdent.firstRow? #[.int nameId, .int moduleNameId] (·.columnInt64 0) with
    | some id => pure id
    | none =>
      ix.insertIdent.run #[.int moduleNameId, .int nameId, .null]
      ix.db.lastInsertRowid
  ix.identCache.modify (·.insert (moduleNameId, nameId) id)
  return id

/-- The id of the ident of the local variable `number` in `moduleNameId`. Adds it if necessary. -/
def localIdentId (ix : Indexer) (moduleNameId : Int64) (number : Nat) : IO Int64 := do
  -- SQLite treats `NULL`s in a unique index as distinct, so we look up the entry first.
  match ← ix.selectLocalIdent.firstRow? #[.int moduleNameId, Value.ofNat number]
    (·.columnInt64 0) with
  | some id => return id
  | none =>
    ix.insertIdent.run #[.int moduleNameId, .null, Value.ofNat number]
    ix.db.lastInsertRowid

/-- The id of the module `module` in this layer, if the layer holds it. -/
def moduleId? (ix : Indexer) (module : Name) : IO (Option Int64) := do
  let some nameId ← ix.nameId? module.toString
    | return none
  ix.selectModule.firstRow? #[.int nameId] (·.columnInt64 0)

/-- Deletes the data rows of the module with id `moduleId`, but not its `module` row. -/
def deleteModuleData (ix : Indexer) (moduleId : Int64) : IO Unit := do
  ix.deleteRefs.run #[.int moduleId]
  ix.deleteDecls.run #[.int moduleId]
  ix.deleteImports.run #[.int moduleId]
  if ix.kind != .live then
    let mut rowids := #[]
    ix.selectSymbolRows.reset
    ix.selectSymbolRows.bindInt64 1 moduleId
    try
      while ← ix.selectSymbolRows.step do
        rowids := rowids.push (← ix.selectSymbolRows.columnInt64 0)
    finally
      ix.selectSymbolRows.reset
    for rowid in rowids do
      ix.deleteTrigram.run #[.int rowid]
    ix.deleteSymbols.run #[.int moduleId]

/-- Deletes `module` and all its rows. Returns whether the layer held it. -/
def deleteModule (ix : Indexer) (module : Name) : IO Bool := do
  let some moduleId ← ix.moduleId? module
    | return false
  ix.deleteModuleData moduleId
  ix.deleteModuleRow.run #[.int moduleId]
  ix.pendingRewrites.modify (· + 1)
  return true

/--
Sets the `module` row of `module` without data rows: deletes its data if the layer held it. In the
delta, such a row hides the stale rows of the module in a base file.
-/
def setEmptyModule (ix : Indexer) (module : Name) : IO Unit := do
  match ← ix.moduleId? module with
  | some moduleId =>
    ix.deleteModuleData moduleId
    ix.updateModule.run #[.null, .int 0, .int moduleId]
    ix.pendingRewrites.modify (· + 1)
  | none =>
    let nameId ← ix.nameId module.toString
    ix.insertModule.run #[.int nameId, .null, .int 0]

private def metaKindCode (isMeta : Bool) : Nat := if isMeta then 1 else 0

/-- Merges the flags of repeated imports, as `ModuleImport.collapseIdenticalImports?` does. -/
private def mergeImports (imports : Array ImportInfo)
    : Array (String × Bool × Bool × Nat) := Id.run do
  let mut order : Array String := #[]
  let mut merged : Std.HashMap String (Bool × Bool × Nat) := {}
  for i in imports do
    let kind := metaKindCode i.isMeta
    match merged[i.module]? with
    | none =>
      order := order.push i.module
      merged := merged.insert i.module (i.isPrivate, i.isAll, kind)
    | some (isPrivate, isAll, kind') =>
      -- `nonMeta` and `meta` together give `full` (2).
      let kind := if kind == kind' then kind else 2
      merged := merged.insert i.module (isPrivate && i.isPrivate, isAll || i.isAll, kind)
  return order.filterMap fun m => merged[m]?.map fun (p, a, k) => (m, p, a, k)

private def rangeValues (r : Lsp.Range) : Array Value := #[
  Value.ofNat r.start.line, Value.ofNat r.start.character, Value.ofNat r.end.line,
  Value.ofNat r.end.character
]

/--
Writes the rows of `ilean` for the module with id `moduleId` and returns the largest line span of
its references. Local variables get rows only if `localNumber?` numbers them. Duplicate keys keep
their first row.
-/
def insertRows
    (ix : Indexer) (moduleId : Int64) (ilean : Ilean)
    (localNumber? : String → Option Nat := fun _ => none)
    : IO Nat := do
  let moduleStr := ilean.module.toString
  let mut maxLineSpan := 0
  let withSymbols := ix.kind != .live
  for (ident, info) in ilean.references do
    let identId? ←
      match ident with
      | .const m n => some <$> ix.constIdentId (← ix.nameId m) (← ix.nameId n)
      | .fvar m id =>
        match localNumber? id with
        | some k => some <$> ix.localIdentId (← ix.nameId m) k
        | none => pure none
    let some identId := identId?
      | continue
    let locs :=
      match info.definition? with
      | some d => #[(d, true)] ++ info.usages.map (·, false)
      | none => info.usages.map (·, false)
    for (loc, isDef) in locs do
      let parent ←
        match loc.parentDecl? with
        | some p => Value.int <$> ix.nameId p
        | none => pure .null
      ix.insertRef.run
        (#[.int moduleId] ++ rangeValues loc.range ++ #[.int identId, Value.ofBool isDef, parent])
      maxLineSpan := max maxLineSpan (loc.endPosLine - loc.startPosLine)
    if withSymbols then
      if let (.const m n, some _) := (ident, info.definition?) then
        if m == moduleStr then
          let name := n.toName
          let userName := (privateToUserName? name |>.getD name).toString
          let counter ← ix.symbolCounter.modifyGet fun c => (c, c + 1)
          let rowid := symbolRowId userName.length counter
          ix.insertTrigram.run #[.int rowid, .text userName]
          ix.insertSymbol.run #[
            .int moduleId, .int identId, .int rowid,
            Value.ofBool (isPrivateName name)
          ]
  let decls := Id.run do
    let mut a := #[]
    for (name, d) in ilean.decls do
      a := a.push (name, d)
    return a
  for (name, d) in decls do
    ix.insertDecl.run
      (#[.int moduleId, .int (← ix.nameId name)] ++ rangeValues d.range
        ++ rangeValues d.selectionRange)
  for (m, isPrivate, isAll, kind) in mergeImports ilean.directImports do
    ix.insertImport.run #[
      .int moduleId, .int (← ix.nameId m), Value.ofBool isPrivate,
      Value.ofBool isAll, Value.ofNat kind
    ]
  return maxLineSpan

/--
Replaces the data of `ilean.module` in the layer with `ilean`. `contentHash` is the hash of the
module artifact, or `none` in the live layer.
-/
def writeModule
    (ix : Indexer) (ilean : Ilean) (contentHash : Option UInt64)
    (localNumber? : String → Option Nat := fun _ => none)
    : IO Unit := do
  let hash := Value.ofOption (fun h => Value.int h.toInt64) contentHash
  let moduleId ←
    match ← ix.moduleId? ilean.module with
    | some moduleId =>
      ix.deleteModuleData moduleId
      ix.pendingRewrites.modify (· + 1)
      pure moduleId
    | none =>
      ix.insertModule.run #[.int (← ix.nameId ilean.module.toString), hash, .int 0]
      ix.db.lastInsertRowid
  let maxLineSpan ← ix.insertRows moduleId ilean localNumber?
  ix.updateModule.run #[hash, Value.ofNat maxLineSpan, .int moduleId]

/--
Runs `act` in one write transaction (`BEGIN IMMEDIATE`). Afterwards, stores the symbol counter
and the rewrite count of the delta and clears the caches.
-/
def withBatch (ix : Indexer) (act : IO α) : IO α := do
  try
    ix.db.withImmediateTransaction do
      let r ← act
      if ix.kind == .delta then
        let rewrites ← ix.pendingRewrites.get
        ix.db.run "UPDATE delta_state SET rewrites = rewrites + ?, next_symbol_counter = ?"
          #[Value.ofNat rewrites, Value.ofNat (← ix.symbolCounter.get)]
      return r
  finally
    ix.pendingRewrites.set 0
    ix.nameCache.set {}
    ix.identCache.set {}

/-- Creates the lookup indexes and merges the segments of the symbol index. Ends a first build. -/
def finishFirstBuild (ix : Indexer) : IO Unit := do
  ix.db.withImmediateTransaction do
    ix.db.exec lookupIndexes
    if ix.kind != .live then
      ix.db.exec "INSERT INTO symbol_trigram (symbol_trigram) VALUES ('optimize')"

/-- The columns that hold name ids. -/
private def nameColumns (kind : LayerKind) : Array (String × String) :=
  #[
    ("module", "name_id"), ("ident", "module_name_id"), ("ident", "name_id"),
    ("ref", "parent_name_id"), ("decl", "name_id"), ("module_import", "imported_name_id")
  ] ++ (if kind == .delta then #[("artifact", "module_name_id")] else #[])
    ++ (if kind == .live then #[("worker_final", "module_name_id")] else #[])

/--
Removes the entries of `ident` and `name` that no row uses. It reads each column that holds a name
id once and marks the ids in a bitmap. The caller runs it in a write transaction, so that no batch
can use an entry between the reads and the deletes.
-/
def sweepInTransaction (ix : Indexer) : IO Unit := do
  ix.db.exec "DELETE FROM ident WHERE NOT EXISTS (SELECT 1 FROM ref WHERE ref.ident_id = ident.id)"
  let maxId := ((← ix.db.queryInt64? "SELECT max(id) FROM name").getD 0).toNatClampNeg
  let mut marked := ByteArray.mk (Array.replicate (maxId / 8 + 1) 0)
  for (table, column) in nameColumns ix.kind do
    let stmt ← ix.db.prepare s!"SELECT {column} FROM {table} WHERE {column} IS NOT NULL"
    repeat
      let chunk ← stmt.stepInt64Rows 1 4096
      let mut i := 0
      while i + 8 ≤ chunk.size do
        let id := (int64At chunk i).toNatClampNeg
        if id ≤ maxId then
          marked := marked.set! (id / 8) (marked[id / 8]! ||| (1 <<< (id % 8).toUInt8))
        i := i + 8
      if chunk.size < 4096 * 8 then
        break
    stmt.reset
  let del ← ix.db.prepare "DELETE FROM name WHERE id = ?"
  let sel ← ix.db.prepare "SELECT id FROM name"
  let mut unused := #[]
  repeat
    let chunk ← sel.stepInt64Rows 1 4096
    let mut i := 0
    while i + 8 ≤ chunk.size do
      let id := (int64At chunk i).toNatClampNeg
      if id > maxId || marked[id / 8]! &&& (1 <<< (id % 8).toUInt8) == 0 then
        unused := unused.push id
      i := i + 8
    if chunk.size < 4096 * 8 then
      break
  sel.reset
  for id in unused do
    del.run #[Value.ofNat id]
  ix.nameCache.set {}
  ix.identCache.set {}

/-- Runs `VACUUM` if more than half of the pages of the file are free. -/
def vacuumIfSparse (ix : Indexer) : IO Unit := do
  let free := (← ix.db.queryInt64? "PRAGMA freelist_count").getD 0
  let total := (← ix.db.queryInt64? "PRAGMA page_count").getD 0
  if total > 0 && free * 2 > total then
    ix.db.exec "VACUUM"

/--
Runs a dictionary sweep of the delta when the number of module rewrites since the last sweep gets
to the number of modules in the delta. Unused entries come only from rewrites, so the dictionaries
stay below about twice their used size.
-/
def sweepDeltaIfDue (ix : Indexer) : IO Unit := do
  let rewrites := (← ix.db.queryInt64? "SELECT rewrites FROM delta_state").getD 0
  let modules := (← ix.db.queryInt64? "SELECT count(*) FROM module").getD 0
  if rewrites == 0 || rewrites < modules then
    return
  ix.db.withImmediateTransaction do
    ix.sweepInTransaction
    ix.db.run "UPDATE delta_state SET rewrites = 0"
  ix.vacuumIfSparse

end Indexer

end Lean.Server.ReferenceIndex
