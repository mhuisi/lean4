/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Store
public import Lean.Server.Ilean
public import Std.Data.HashMap.Basic
import Lean.PrivateName
import Init.Data.ToString.Macro
import Init.Data.Range
import Init.Data.String.Length
import Init.While

/-!
# Indexer

The indexer copies module data (`Ilean`) into a layer, through a `Store.Writer`. The watchdog uses
it for the delta, `lean --ilean-index` for base files, and file workers for the live layer.

To replace a module, the indexer deletes the old rows of the module, one key range per table, and
writes the new rows. The caller groups many modules into one transaction with `Indexer.withBatch`.

The dictionaries `name` and `ident` keep entries that no row uses any more after a rewrite.
`Indexer.sweepInTransaction` removes them.

An indexer is not for concurrent use: its owner serializes the calls. The caches of names and
idents live in the state of `Indexer.withBatch`, so they end with their write transaction.
-/

namespace Lean.Server.ReferenceIndex
open Lean.SQLite Lean.Lsp

/-- The writer of the indexer on one connection. -/
public structure Indexer where
  store : Store.Writer
  kind : LayerKind
  /--
  The next counter for row ids in `symbol_trigram`. It outlives a batch: the row ids of a base file
  do not give it back.
  -/
  symbolCounter : IO.Ref Nat

/-- The key of a constant ident: the name ids of its module and its name. -/
public structure IdentKey where
  moduleNameId : Int64
  nameId : Int64
deriving Ord

/-- The caches of one write transaction of an indexer (`Indexer.withBatch`). -/
public structure Indexer.Batch where
  /-- Ids of names. -/
  names : Std.TreeMap String Int64
  /-- Ident ids, by module name id and name id. -/
  idents : Std.TreeMap IdentKey Int64 compare
  /-- Module rewrites and deletes that `delta_state` does not count yet. -/
  rewrites : Nat

/-- A monad with the caches of one write transaction of an indexer. -/
public abbrev Indexer.BatchT (m : Type → Type) := StateT Indexer.Batch m

namespace Indexer

/-- Runs a batch action over `IO` in a batch over `m`, with the same caches. -/
public def liftBatch
    {m : Type → Type} {Result : Type} [Monad m] [MonadLiftT IO m] (act : BatchT IO Result)
    : BatchT m Result := fun b =>
  monadLift (act.run b)

/-- An indexer for a layer of kind `kind`. -/
public def new (db : Connection) (kind : LayerKind) : IO Indexer := do
  let store ← Store.Writer.new db
  return { store, kind, symbolCounter := ← IO.mkRef (← store.nextSymbolCounter kind) }

/-- The connection of the indexer. -/
public def db (ix : Indexer) : Connection := ix.store.db

/-- The id of the name `s`, if the layer has it. -/
public def nameId? (ix : Indexer) (s : String) : BatchT IO (Option Int64) := do
  if let some id := (← get).names[s]? then
    return some id
  let id? ← ix.store.names.id? s
  if let some id := id? then
    modify fun b => { b with names := b.names.insert s id }
  return id?

/-- The id of the name `s`. Adds the name if the layer does not have it. -/
public def nameId (ix : Indexer) (s : String) : BatchT IO Int64 := do
  if let some id := (← get).names[s]? then
    return id
  let id ← ix.store.names.id s
  modify fun b => { b with names := b.names.insert s id }
  return id

/-- The id of the ident of the constant `nameId` in `moduleNameId`. Adds it if necessary. -/
public def constIdentId (ix : Indexer) (moduleNameId nameId : Int64) : BatchT IO Int64 := do
  if let some id := (← get).idents[{ moduleNameId, nameId : IdentKey }]? then
    return id
  let id ←
    (← ix.store.constIdentId? moduleNameId nameId).getDM
      (ix.store.addIdent moduleNameId (some nameId) none)
  modify fun b => { b with idents := b.idents.insert { moduleNameId, nameId } id }
  return id

/-- The id of the ident of the local variable `number` in `moduleNameId`. Adds it if necessary. -/
public def localIdentId (ix : Indexer) (moduleNameId : Int64) (number : Nat) : IO Int64 := do
  -- SQLite treats `NULL`s in a unique index as distinct, so we look up the entry first.
  (← ix.store.localIdentId? moduleNameId number).getDM
    (ix.store.addIdent moduleNameId none (some number))

/-- The id of the module `module` in this layer, if the layer holds it. -/
public def moduleId? (ix : Indexer) (module : Name) : BatchT IO (Option Int64) := do
  let some nameId ← ix.nameId? module.toString
    | return none
  ix.store.moduleId? nameId

/-- Deletes the data rows of the module with id `moduleId`, but not its `module` row. -/
public def deleteModuleData (ix : Indexer) (moduleId : Int64) : IO Unit :=
  ix.store.deleteModuleData moduleId (hasSymbols := ix.kind != .live)

/-- Deletes `module` and all its rows. Returns whether the layer held it. -/
public def deleteModule (ix : Indexer) (module : Name) : BatchT IO Bool := do
  let some moduleId ← ix.moduleId? module
    | return false
  ix.deleteModuleData moduleId
  ix.store.removeModuleRow moduleId
  modify fun b => { b with rewrites := b.rewrites + 1 }
  return true

/--
Sets the `module` row of `module` without data rows: deletes its data if the layer held it. In the
delta, such a row hides the stale rows of the module in a base file.
-/
public def setEmptyModule (ix : Indexer) (module : Name) : BatchT IO Unit := do
  match ← ix.moduleId? module with
  | some moduleId =>
    ix.deleteModuleData moduleId
    ix.store.setModule moduleId none 0
    modify fun b => { b with rewrites := b.rewrites + 1 }
  | none => discard <| ix.store.addModule (← ix.nameId module.toString) none 0

/-- An import of a module with the merged flags of its repetitions. -/
structure MergedImport where
  module : String
  isPrivate : Bool
  isAll : Bool
  metaKind : LeanImportMetaKind

/--
Merges repeated imports of a module: the import is private only if all are, imports all if one does,
and is `full` if both `meta` and other imports exist.
-/
def mergeImports (imports : Array ImportInfo) : Array MergedImport := Id.run do
  let mut order : Array String := #[]
  let mut merged : Std.HashMap String (Bool × Bool × LeanImportMetaKind) := {}
  for i in imports do
    let kind : LeanImportMetaKind := if i.isMeta then .meta else .nonMeta
    match merged[i.module]? with
    | none =>
      order := order.push i.module
      merged := merged.insert i.module (i.isPrivate, i.isAll, kind)
    | some (isPrivate, isAll, kind') =>
      -- `nonMeta` and `meta` together give `full`.
      let kind := if metaKindCode kind == metaKindCode kind' then kind else .full
      merged := merged.insert i.module (isPrivate && i.isPrivate, isAll || i.isAll, kind)
  return order.filterMap fun m =>
    merged[m]?.map fun (isPrivate, isAll, metaKind) => { module := m, isPrivate, isAll, metaKind }

/--
Writes the rows of `ilean` for the module with id `moduleId` and returns the largest line span of
its references. Local variables get rows only if `localNumber?` numbers them. Duplicate keys keep
their first row.
-/
public def insertRows
    (ix : Indexer) (moduleId : Int64) (ilean : Ilean) (localNumber? : String → Option Nat)
    : BatchT IO Nat := do
  let moduleStr := ilean.module.toString
  let mut maxLineSpan := 0
  let hasSymbols := ix.kind != .live
  for (ident, info) in ilean.references do
    let identId? ←
      match ident with
      | .const m n => some <$> ix.constIdentId (← ix.nameId m) (← ix.nameId n)
      | .fvar m id => (localNumber? id).mapM fun k => do ix.localIdentId (← ix.nameId m) k
    let some identId := identId?
      | continue
    let locs := info.definition?.toArray.map (·, true) ++ info.usages.map (·, false)
    for (loc, isDef) in locs do
      let parent? ← loc.parentDecl?.mapM ix.nameId
      ix.store.addRef moduleId loc.range identId isDef parent?
      maxLineSpan := max maxLineSpan (loc.endPosLine - loc.startPosLine)
    if hasSymbols then
      if let (.const m n, some _) := (ident, info.definition?) then
        if m == moduleStr then
          let name := n.toName
          let userName := (privateToUserName name).toString
          let counter ← ix.symbolCounter.modifyGet fun c => (c, c + 1)
          ix.store.addSymbol moduleId identId (symbolRowId userName.length counter) userName
            (isPrivateName name)
  for (name, d) in ilean.decls.toArray do
    ix.store.addDecl moduleId (← ix.nameId name) d.range d.selectionRange
  for i in mergeImports ilean.directImports do
    ix.store.addImport moduleId (← ix.nameId i.module) i.isPrivate i.isAll i.metaKind
  return maxLineSpan

/--
Replaces the data of `ilean.module` in the layer with `ilean`. `contentHash?` is the hash of the
module artifact, or `none` in the live layer.
-/
public def writeModule
    (ix : Indexer) (ilean : Ilean) (contentHash? : Option UInt64)
    (localNumber? : String → Option Nat := fun _ => none)
    : BatchT IO Unit := do
  let moduleId ←
    match ← ix.moduleId? ilean.module with
    | some moduleId =>
      ix.deleteModuleData moduleId
      modify fun b => { b with rewrites := b.rewrites + 1 }
      pure moduleId
    | none => ix.store.addModule (← ix.nameId ilean.module.toString) contentHash? 0
  let maxLineSpan ← ix.insertRows moduleId ilean localNumber?
  ix.store.setModule moduleId contentHash? maxLineSpan

/--
Runs `act` in one write transaction (`BEGIN IMMEDIATE`), with empty caches. Afterwards, stores the
symbol counter and the rewrite count of the delta. The caches end with the transaction, so that no
cached id outlives a sweep of another writer.
-/
public def withBatch
    {m : Type → Type} {Result : Type}
    [Monad m] [MonadLiftT BaseIO m] [MonadLiftT IO m] [MonadControlT IO m]
    (ix : Indexer) (act : BatchT m Result)
    : m Result :=
  controlAt IO fun runInBase =>
    ix.db.withImmediateTransaction <| runInBase do
      let (r, b) ← act.run { names := {}, idents := {}, rewrites := 0 }
      if ix.kind == .delta then
        ix.store.addRewrites b.rewrites (← (ix.symbolCounter.get : BaseIO Nat))
      return r

/-- Creates the lookup indexes and merges the segments of the symbol index. Ends a first build. -/
public def finishFirstBuild (ix : Indexer) : IO Unit := do
  ix.db.withImmediateTransaction do
    ix.db.exec lookupIndexes
    if ix.kind != .live then
      ix.store.optimizeSymbols

/--
Removes the entries of `ident` and `name` that no row uses, and forgets the cached ids. It runs in
the write transaction of a batch, so that no other batch can use an entry between the reads and the
deletes.
-/
public def sweepInTransaction (ix : Indexer) : BatchT IO Unit := do
  ix.store.sweep ix.kind
  modify fun b => { b with names := {}, idents := {} }

/-- Runs `VACUUM` if more than half of the pages of the file are free. -/
public def vacuumIfSparse (ix : Indexer) : IO Unit := do
  let free := (← ix.db.queryInt64? "PRAGMA freelist_count").getD 0
  let total := (← ix.db.queryInt64? "PRAGMA page_count").getD 0
  if total > 0 && free * 2 > total then
    ix.db.exec "VACUUM"

/--
Runs a dictionary sweep of the delta when the number of module rewrites since the last sweep gets
to the number of modules in the delta. Unused entries come only from rewrites, so the dictionaries
stay below about twice their used size.
-/
public def sweepDeltaIfDue (ix : Indexer) : IO Unit := do
  let rewrites ← ix.store.rewrites
  if rewrites == 0 || rewrites < (← ix.store.moduleCount) then
    return
  ix.withBatch (m := IO) do
    ix.sweepInTransaction
    ix.store.resetRewrites
  ix.vacuumIfSparse

end Indexer

end Lean.Server.ReferenceIndex
