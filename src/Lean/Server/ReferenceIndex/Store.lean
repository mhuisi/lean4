/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Schema
public import Lean.Server.ReferenceIndex.Fence
public import Lean.Server.Storage.InternTable
public import Lean.Data.Lsp.Internal
public import Lean.Data.Lsp.Extra
public import Init.Data.Ord.SInt
import Init.Data.ToString.Macro
import Init.Data.Range
import Init.Data.String.Search
import Init.While

/-!
# Store

This module holds all SQL for the tables of a layer of the reference index. `Schema.lean` creates
the tables, and `Schema.md` describes them. The indexer writes rows through a `Store.Writer`, and
the reader reads them through a `Store.Reader`, as typed rows. Other modules know the layout of the
tables only through these two.
-/

namespace Lean.Server.ReferenceIndex
open Lean.SQLite Lean.Lsp Lean.Server.Storage

export Lean.Server.Storage (isDamageCode FileStat)

/-- A range in four columns: start line, start character, end line and end character. -/
public instance : Row Lsp.Range where
  width := 4
  read stmt idx := do
    return ⟨
      ⟨← stmt.columnNat idx, ← stmt.columnNat (idx + 1)⟩,
      ⟨← stmt.columnNat (idx + 2), ← stmt.columnNat (idx + 3)⟩
    ⟩

/-- The values of a range for its four columns. -/
public def rangeValues (r : Lsp.Range) : Array Value := #[
  Value.ofNat r.start.line, Value.ofNat r.start.character, Value.ofNat r.end.line,
  Value.ofNat r.end.character
]

/-- A parent declaration with its ranges. -/
public structure ParentDecl where
  name : String
  range : Lsp.Range
  selectionRange : Lsp.Range
deriving Inhabited, BEq

/-- One reference in the result of a query. -/
public structure RefLocation where
  module : Name
  range : Lsp.Range
  isDef : Bool
  /-- The name of the parent declaration of the reference. -/
  parentName? : Option String
  /-- The parent declaration with its ranges, if the module has ranges for it. -/
  parent? : Option ParentDecl
deriving Inhabited

/-- An import in the result of a query. -/
public structure ImportRow where
  module : Name
  isPrivate : Bool
  isAll : Bool
  metaKind : LeanImportMetaKind

/-- The `module` row of a module: its id and the largest line span of its references. -/
public structure ModuleRow where
  moduleId : Int64
  maxLineSpan : Nat
deriving Inhabited

/-- The code of `module_import.meta_kind`. -/
public def metaKindCode : LeanImportMetaKind → Nat
  | .nonMeta => 0
  | .meta => 1
  | .full => 2

def metaKindOf (code : Nat) : LeanImportMetaKind :=
  match code with
  | 0 => .nonMeta
  | 1 => .meta
  | _ => .full

/-- The statements for writes to a layer. Not for concurrent use: it holds prepared statements. -/
public structure Store.Writer where
  db : Connection
  /-- The intern table `name`. -/
  names : InternTable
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

namespace Store.Writer

/-- Prepares the statements for writes to the layer of `db`. -/
public def new (db : Connection) : IO Writer := do
  let p (sql : String) := db.prepare sql (persistent := true)
  return {
    db
    names := ← InternTable.new db "name"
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
  }

/-- The id of the constant ident `nameId` of the module `moduleNameId`, if the layer has it. -/
public def constIdentId? (w : Writer) (moduleNameId nameId : Int64) : IO (Option Int64) :=
  w.selectIdent.firstRow? #[.int nameId, .int moduleNameId] (·.columnInt64 0)

/-- The id of the local variable `number` of the module `moduleNameId`, if the layer has it. -/
public def localIdentId? (w : Writer) (moduleNameId : Int64) (number : Nat) : IO (Option Int64) :=
  w.selectLocalIdent.firstRow? #[.int moduleNameId, Value.ofNat number] (·.columnInt64 0)

/-- Adds an ident: a constant with `nameId?`, or a local variable with `number?`. -/
public def addIdent
    (w : Writer) (moduleNameId : Int64) (nameId? : Option Int64) (number? : Option Nat)
    : IO Int64 := do
  w.insertIdent.run
    #[.int moduleNameId, Value.ofOption .int nameId?, Value.ofOption Value.ofNat number?]
  w.db.lastInsertRowid

/-- The id of the `module` row of the module named `nameId`. -/
public def moduleId? (w : Writer) (nameId : Int64) : IO (Option Int64) :=
  w.selectModule.firstRow? #[.int nameId] (·.columnInt64 0)

/-- Adds a `module` row and returns its id. -/
public def addModule
    (w : Writer) (nameId : Int64) (contentHash? : Option UInt64) (maxLineSpan : Nat)
    : IO Int64 := do
  w.insertModule.run #[
    .int nameId, Value.ofOption (fun h => Value.int h.toInt64) contentHash?, Value.ofNat maxLineSpan
  ]
  w.db.lastInsertRowid

/-- Sets the content hash and the largest line span of a `module` row. -/
public def setModule
    (w : Writer) (moduleId : Int64) (contentHash? : Option UInt64) (maxLineSpan : Nat)
    : IO Unit :=
  w.updateModule.run #[
    Value.ofOption (fun h => Value.int h.toInt64) contentHash?, Value.ofNat maxLineSpan,
    .int moduleId
  ]

/-- Deletes a `module` row. -/
public def removeModuleRow (w : Writer) (moduleId : Int64) : IO Unit :=
  w.deleteModuleRow.run #[.int moduleId]

/--
Deletes the data rows of the module `moduleId`, one key range per table. If `hasSymbols`, it also
deletes the rows of the module in the symbol tables, which the live layer does not have.
-/
public def deleteModuleData (w : Writer) (moduleId : Int64) (hasSymbols : Bool) : IO Unit := do
  w.deleteRefs.run #[.int moduleId]
  w.deleteDecls.run #[.int moduleId]
  w.deleteImports.run #[.int moduleId]
  if hasSymbols then
    for rowid in ← collectRows w.selectSymbolRows #[.int moduleId] (·.columnInt64 0) do
      w.deleteTrigram.run #[.int rowid]
    w.deleteSymbols.run #[.int moduleId]

/-- Adds a reference. A reference with the same key as an earlier one keeps the earlier row. -/
public def addRef
    (w : Writer) (moduleId : Int64) (range : Lsp.Range) (identId : Int64) (isDef : Bool)
    (parentNameId? : Option Int64)
    : IO Unit :=
  w.insertRef.run
    (#[.int moduleId] ++ rangeValues range
      ++ #[.int identId, Value.ofBool isDef, Value.ofOption .int parentNameId?])

/-- Adds a declaration with its range and selection range. -/
public def addDecl (w : Writer) (moduleId nameId : Int64) (range selectionRange : Lsp.Range)
    : IO Unit :=
  w.insertDecl.run
    (#[.int moduleId, .int nameId] ++ rangeValues range ++ rangeValues selectionRange)

/-- Adds a direct import with merged flags. -/
public def addImport
    (w : Writer) (moduleId importedNameId : Int64) (isPrivate isAll : Bool)
    (metaKind : LeanImportMetaKind)
    : IO Unit :=
  w.insertImport.run #[
    .int moduleId, .int importedNameId, Value.ofBool isPrivate, Value.ofBool isAll,
    Value.ofNat (metaKindCode metaKind)
  ]

/-- Adds a symbol and its user-facing name to the trigram index, at the row id `rowid`. -/
public def addSymbol
    (w : Writer) (moduleId identId rowid : Int64) (userName : String) (isPrivate : Bool)
    : IO Unit := do
  w.insertTrigram.run #[.int rowid, .text userName]
  w.insertSymbol.run #[.int moduleId, .int identId, .int rowid, Value.ofBool isPrivate]

/--
The next counter for row ids in `symbol_trigram`: in the delta from `delta_state`, else after the
largest row id of the layer.
-/
public def nextSymbolCounter (w : Writer) (kind : LayerKind) : IO Nat := do
  if kind == .delta then
    return ((← w.db.queryInt64? "SELECT next_symbol_counter FROM delta_state").map
      (·.toNatClampNeg)).getD 0
  return ((← w.db.queryInt64? "SELECT max(trigram_rowid) FROM symbol").map
    (·.toNatClampNeg % 2 ^ 40 + 1)).getD 0

/-- Adds `rewrites` to the rewrite count of the delta and stores its symbol counter. -/
public def addRewrites (w : Writer) (rewrites counter : Nat) : IO Unit :=
  w.db.run "UPDATE delta_state SET rewrites = rewrites + ?, next_symbol_counter = ?"
    #[Value.ofNat rewrites, Value.ofNat counter]

/-- The number of module rewrites and deletes of the delta since its last sweep. -/
public def rewrites (w : Writer) : IO Nat := do
  return ((← w.db.queryInt64? "SELECT rewrites FROM delta_state").getD 0).toNatClampNeg

/-- Sets the rewrite count of the delta to zero, after a sweep. -/
public def resetRewrites (w : Writer) : IO Unit := w.db.run "UPDATE delta_state SET rewrites = 0"

/-- The number of modules of the layer. -/
public def moduleCount (w : Writer) : IO Nat := do
  return ((← w.db.queryInt64? "SELECT count(*) FROM module").getD 0).toNatClampNeg

/-- Merges the segments of the trigram index, at the end of a first build. -/
public def optimizeSymbols (w : Writer) : IO Unit :=
  w.db.exec "INSERT INTO symbol_trigram (symbol_trigram) VALUES ('optimize')"

/-- The columns that hold ids of `name` in a layer of kind `kind`. -/
public def nameColumns (kind : LayerKind) : Array IdColumn :=
  #[
    { table := "module", column := "name_id" }, { table := "ident", column := "module_name_id" },
    { table := "ident", column := "name_id" }, { table := "ref", column := "parent_name_id" },
    { table := "decl", column := "name_id" },
    { table := "module_import", column := "imported_name_id" }
  ] ++ (if kind == .delta then #[{ table := "artifact", column := "module_name_id" }] else #[])
    ++ (if kind == .live then #[{ table := "worker_final", column := "module_name_id" }] else #[])

/--
Deletes the entries of `ident` that no reference uses, and then the entries of `name` that no row
uses. Run it in a write transaction.
-/
public def sweep (w : Writer) (kind : LayerKind) : IO Unit := do
  w.db.exec "DELETE FROM ident WHERE NOT EXISTS (SELECT 1 FROM ref WHERE ref.ident_id = ident.id)"
  w.names.sweep (nameColumns kind)

end Store.Writer

/-- The statements for the writes of a file worker to the live layer. Not for concurrent use. -/
public structure Store.Live where
  db : Connection
  selectOwner : Statement
  updateOwner : Statement
  updateFinal : Statement
  selectFinal : Statement
  upsertFinalRecord : Statement
  updateLineSpan : Statement

namespace Store.Live

/-- Prepares the statements for the writes to the live layer of `db`. -/
public def new (db : Connection) : IO Live := do
  let p (sql : String) := db.prepare sql (persistent := true)
  return {
    db
    selectOwner :=
      ← p "SELECT m.id, m.worker_id, m.doc_version FROM name n \
        JOIN module m ON m.name_id = n.id WHERE n.value = ?"
    updateOwner :=
      ← p "UPDATE module SET worker_id = ?, doc_version = ?, is_final = 0, \
        max_line_span = 0 WHERE id = ?"
    updateFinal := ← p "UPDATE module SET is_final = 1, max_line_span = ? WHERE id = ?"
    selectFinal :=
      ← p "SELECT f.worker_id, f.version FROM name n JOIN worker_final f \
        ON f.module_name_id = n.id WHERE n.value = ?"
    upsertFinalRecord := ← p "INSERT OR REPLACE INTO worker_final VALUES (?, ?, ?)"
    updateLineSpan := ← p "UPDATE module SET max_line_span = max(max_line_span, ?) WHERE id = ?"
  }

/-- The `module` row of a module in the live layer: its id and the writer that owns its rows. -/
public structure ModuleOwner where
  moduleId : Int64
  writer : Fence.Writer

/-- The `module` row of `module`. -/
public def owner? (l : Live) (module : Name) : IO (Option ModuleOwner) := do
  let row? ← l.selectOwner.firstRow? #[.text module.toString] (·.row (Int64 × Nat × Nat))
  return row?.map fun (moduleId, worker, version) => { moduleId, writer := { worker, version } }

/-- Makes `w` the owner of the rows of the module `moduleId`, which are not final yet. -/
public def setOwner (l : Live) (moduleId : Int64) (w : Fence.Writer) : IO Unit :=
  l.updateOwner.run #[Value.ofNat w.worker, Value.ofNat w.version, .int moduleId]

/-- Marks the rows of the module `moduleId` as final, with their largest line span. -/
public def markFinal (l : Live) (moduleId : Int64) (maxLineSpan : Nat) : IO Unit :=
  l.updateFinal.run #[Value.ofNat maxLineSpan, .int moduleId]

/-- The writer of the final record of `module`. -/
public def finalRecord? (l : Live) (module : Name) : IO (Option Fence.Writer) := do
  let row? ← l.selectFinal.firstRow? #[.text module.toString] (·.row (Nat × Nat))
  return row?.map fun (worker, version) => { worker, version }

/-- Sets the final record of the module named `moduleNameId` to `w`. -/
public def setFinalRecord (l : Live) (moduleNameId : Int64) (w : Fence.Writer) : IO Unit :=
  l.upsertFinalRecord.run #[.int moduleNameId, Value.ofNat w.worker, Value.ofNat w.version]

/-- Raises the largest line span of the module `moduleId` to at least `span`. -/
public def extendSpan (l : Live) (moduleId : Int64) (span : Nat) : IO Unit :=
  l.updateLineSpan.run #[Value.ofNat span, .int moduleId]

/-- The modules whose rows the worker `worker` owns. -/
public def modulesOf (db : Connection) (worker : Nat) : IO (Array Name) := do
  let st ←
    db.prepare "SELECT n.value FROM module m JOIN name n ON n.id = m.name_id WHERE m.worker_id = ?"
  collectRows st #[.int (Int64.ofNat worker)] fun s => return (← s.columnText 0).toName

/-- Deletes the final records of the worker `worker`. -/
public def deleteFinalRecords (db : Connection) (worker : Nat) : IO Unit :=
  db.run "DELETE FROM worker_final WHERE worker_id = ?" #[Value.ofNat worker]

/-- The last version of `module` that the worker `worker` finalized. -/
public def finalizedVersion? (db : Connection) (module : Name) (worker : Nat)
    : IO (Option Nat) := do
  let r? ←
    db.queryInt64?
      "SELECT f.version FROM name n JOIN worker_final f \
        ON f.module_name_id = n.id WHERE n.value = ? AND f.worker_id = ?"
      #[.text module.toString, Value.ofNat worker]
  return r?.map (·.toNatClampNeg)

end Store.Live

/-- The lookup of the content hashes of modules in a layer. Not for concurrent use. -/
public structure Store.Hashes where
  select : Statement

/-- Prepares the lookup of content hashes in the layer of `db`. -/
public def Store.Hashes.new (db : Connection) : IO Store.Hashes := do
  return {
    select :=
      ← prepareReadOnly db
        "SELECT m.content_hash FROM name n JOIN module m ON m.name_id = n.id \
          WHERE n.value = ?"
  }

/--
The content hash of `module`: `none` if the layer does not hold the module, `some none` for a
`module` row without data.
-/
public def Store.Hashes.hash? (h : Store.Hashes) (module : Name) : IO (Option (Option UInt64)) :=
  h.select.firstRow? #[.text module.toString] fun s => do
    return (← s.columnInt64? 0).map (·.toUInt64)

/--
The statements for reads from a layer, each checked not to write: the reader also opens the delta
and the live layer for writing. Not for concurrent use: it holds prepared statements.
-/
public structure Store.Reader where
  db : Connection
  selectModuleByName : Statement
  selectModuleName : Statement
  selectRefsInLines : Statement
  selectIdentInfo : Statement
  selectConstIdent : Statement
  selectLocalIdent : Statement
  selectRefsOfIdent : Statement
  selectDefinitionOfIdent : Statement
  selectOutgoing : Statement
  selectImportsOf : Statement
  selectImportedBy : Statement
  selectModules : Statement
  selectSymbolCandidates : Statement
  selectDefinitionRange : Statement
  selectDefinitionsNamed : Statement
  selectLiveDefinitions : Statement

namespace Store.Reader

/-- Prepares the statements for reads from the layer of `db`. -/
public def new (db : Connection) : IO Reader := do
  let p := prepareReadOnly db
  let parentCols :=
    "p.value, d.start_line, d.start_char, d.end_line, d.end_char, \
      d.sel_start_line, d.sel_start_char, d.sel_end_line, d.sel_end_char"
  let parentJoin :=
    "LEFT JOIN name p ON p.id = r.parent_name_id \
      LEFT JOIN decl d ON d.module_id = r.module_id AND d.name_id = r.parent_name_id"
  return {
    db
    selectModuleByName :=
      ← p "SELECT m.id, m.max_line_span FROM name n JOIN module m ON m.name_id = n.id \
        WHERE n.value = ?"
    selectModuleName :=
      ← p "SELECT n.value FROM module m JOIN name n ON n.id = m.name_id WHERE m.id = ?"
    selectRefsInLines :=
      ← p "SELECT start_line, start_char, end_line, end_char, ident_id, is_def FROM ref \
        WHERE module_id = ? AND start_line BETWEEN ? AND ?"
    selectIdentInfo :=
      ← p "SELECT mn.value, n.value, i.local_number FROM ident i \
        JOIN name mn ON mn.id = i.module_name_id LEFT JOIN name n ON n.id = i.name_id \
        WHERE i.id = ?"
    selectConstIdent :=
      ← p "SELECT i.id FROM name n, name mn, ident i WHERE n.value = ? AND mn.value = ? \
        AND i.name_id = n.id AND i.module_name_id = mn.id AND i.local_number IS NULL"
    selectLocalIdent :=
      ← p "SELECT i.id FROM name mn, ident i WHERE mn.value = ? \
        AND i.name_id IS NULL AND i.module_name_id = mn.id AND i.local_number = ?"
    selectRefsOfIdent :=
      ← p s!"SELECT r.module_id, r.start_line, r.start_char, r.end_line, r.end_char, \
        r.is_def, {parentCols} FROM ref r {parentJoin} WHERE r.ident_id = ? AND r.is_def <= ? \
        ORDER BY r.module_id"
    selectDefinitionOfIdent :=
      ← p s!"SELECT r.module_id, r.start_line, r.start_char, r.end_line, r.end_char, \
        r.is_def, {parentCols} FROM ref r {parentJoin} WHERE r.ident_id = ? AND r.is_def = 1 \
        LIMIT 1"
    selectOutgoing :=
      ← p "SELECT r.ident_id, r.start_line, r.start_char, r.end_line, r.end_char FROM ref r \
        WHERE r.module_id = ? AND r.is_def = 0 \
        AND r.parent_name_id = (SELECT id FROM name WHERE value = ?)"
    selectImportsOf :=
      ← p "SELECT n.value, mi.is_private, mi.is_all, mi.meta_kind FROM module_import mi \
        JOIN name n ON n.id = mi.imported_name_id WHERE mi.module_id = ?"
    selectImportedBy :=
      ← p "SELECT mi.module_id, mi.is_private, mi.is_all, mi.meta_kind \
        FROM module_import mi WHERE mi.imported_name_id = (SELECT id FROM name WHERE value = ?)"
    selectModules := ← p "SELECT n.value FROM module m JOIN name n ON n.id = m.name_id"
    selectSymbolCandidates :=
      ← p "SELECT t.rowid, s.module_id, s.ident_id, s.is_private, n.value \
        FROM symbol_trigram t JOIN symbol s ON s.trigram_rowid = t.rowid \
        JOIN ident i ON i.id = s.ident_id JOIN name n ON n.id = i.name_id \
        WHERE symbol_trigram MATCH ? ORDER BY t.rowid"
    selectDefinitionRange :=
      ← p "SELECT start_line, start_char, end_line, end_char FROM ref \
        WHERE ident_id = ? AND is_def = 1 AND module_id = ? LIMIT 1"
    selectDefinitionsNamed :=
      ← p "SELECT r.module_id, r.start_line, r.start_char, r.end_line, r.end_char \
        FROM name n JOIN ident i ON i.name_id = n.id AND i.local_number IS NULL \
        JOIN ref r ON r.ident_id = i.id AND r.is_def = 1 WHERE n.value = ?"
    selectLiveDefinitions :=
      ← p "SELECT r.module_id, n.value, r.start_line, r.start_char, r.end_line, \
        r.end_char FROM ref r JOIN ident i ON i.id = r.ident_id JOIN name n ON n.id = i.name_id \
        WHERE r.is_def = 1"
  }

/--
The id and the largest line span of the `module` row of the module named `module`, if the layer
holds it.
-/
public def moduleRow? (r : Reader) (module : String) : IO (Option ModuleRow) :=
  r.selectModuleByName.firstRow? #[.text module] fun s => do
    let (moduleId, maxLineSpan) ← s.row (Int64 × Nat)
    return { moduleId, maxLineSpan }

/-- The name of the module with id `moduleId`. -/
public def moduleName? (r : Reader) (moduleId : Int64) : IO (Option Name) :=
  r.selectModuleName.firstRow? #[.int moduleId] fun s => return (← s.columnText 0).toName

/-- The modules of the layer. -/
public def moduleNames (r : Reader) : IO (Array Name) :=
  collectRows r.selectModules #[] fun s => return (← s.columnText 0).toName

/-- A reference row: its range, the id of its ident and whether it is a definition. -/
public structure RefRow where
  range : Lsp.Range
  identId : Int64
  isDef : Bool

/-- The references of the module `moduleId` that start in the lines `first` to `last`. -/
public def refsInLines (r : Reader) (moduleId : Int64) (first last : Nat) : IO (Array RefRow) :=
  collectRows r.selectRefsInLines #[.int moduleId, Value.ofNat first, Value.ofNat last] fun s => do
    let (range, identId, isDef) ← s.row (Lsp.Range × Int64 × Bool)
    return { range, identId, isDef }

/-- The id of `ident` in this layer, if the layer has it. -/
public def identId? (r : Reader) (ident : RefIdent) : IO (Option Int64) :=
  match ident with
  | .const m n => r.selectConstIdent.firstRow? #[.text n, .text m] (·.columnInt64 0)
  | .fvar m k =>
    match k.toNat? with
    | some k => r.selectLocalIdent.firstRow? #[.text m, Value.ofNat k] (·.columnInt64 0)
    | none => return none

/-- The `RefIdent` of the ident with id `identId`. -/
public def refIdent? (r : Reader) (identId : Int64) : IO (Option RefIdent) :=
  r.selectIdentInfo.firstRow? #[.int identId] fun s => do
    match ← s.row (String × Option String × Nat) with
    | (m, some n, _) => return .const m n
    | (m, none, k) => return .fvar m (toString k)

/-- Reads a reference from the columns after the module id in column 0. -/
def readLocation (st : Statement) (module : Name) : IO RefLocation := do
  let (range, isDef, parentName?) ← st.row (Lsp.Range × Bool × Option String) (first := 1)
  let parent? ←
    match parentName? with
    | some name =>
      -- The ranges of the parent are `NULL` if its module has no `decl` row for it.
      if ← st.columnIsNull 7 then
        pure none
      else
        let (range, selectionRange) ← st.row (Lsp.Range × Lsp.Range) (first := 7)
        pure (some { name, range, selectionRange })
    | none => pure none
  return { module, range, isDef, parentName?, parent? }

/-- A reference of an ident: the id of its module and a function that reads the reference. -/
public structure RefOfIdent where
  moduleId : Int64
  /-- Reads the reference for a module name. It is valid only until the next iteration. -/
  read : Name → IO RefLocation

/-- The references of an ident (`Reader.refsOfIdent`), for `for … in`. -/
public structure RefsOfIdent where
  reader : Reader
  identId : Int64
  includeDefinition : Bool

/-- The references of the ident `identId`, ordered by module id. -/
public def refsOfIdent (r : Reader) (identId : Int64) (includeDefinition : Bool) : RefsOfIdent := {
  reader := r
  identId
  includeDefinition
}

/--
Steps through the rows. It passes the state of the loop on as an argument: a `let mut` variable in a
`while` loop with an early `return` keeps a second reference to it, and then each change of an array
in the state copies the array.
-/
partial def RefsOfIdent.loop
    {Acc : Type} (st : Statement) (f : RefOfIdent → Acc → IO (ForInStep Acc)) (acc : Acc)
    : IO Acc := do
  if !(← st.step) then
    return acc
  match ← f { moduleId := ← st.columnInt64 0, read := readLocation st } acc with
  | .done acc => return acc
  | .yield acc => RefsOfIdent.loop st f acc

/-- Steps through the rows. The statement is reset also when the loop stops early. -/
public def RefsOfIdent.forIn
    {Acc : Type} (refs : RefsOfIdent) (init : Acc) (f : RefOfIdent → Acc → IO (ForInStep Acc))
    : IO Acc := do
  let st := refs.reader.selectRefsOfIdent
  st.reset
  st.bindAll #[.int refs.identId, Value.ofBool refs.includeDefinition]
  try RefsOfIdent.loop st f init finally st.reset

public instance : ForIn IO RefsOfIdent RefOfIdent where
  forIn refs init f := RefsOfIdent.forIn refs init f

/-- The definition of the ident `identId`, with the id of its module. -/
public def definitionOf? (r : Reader) (identId : Int64) (module : Int64 → IO Name)
    : IO (Option RefLocation) :=
  r.selectDefinitionOfIdent.firstRow? #[.int identId] fun st => do
    readLocation st (← module (← st.columnInt64 0))

/-- A reference that is not a definition, with the id of its ident. -/
public structure OutgoingRow where
  identId : Int64
  range : Lsp.Range

/--
The references of the module `moduleId` whose parent declaration is `parent` and that are not
definitions.
-/
public def outgoing (r : Reader) (moduleId : Int64) (parent : String) : IO (Array OutgoingRow) :=
  collectRows r.selectOutgoing #[.int moduleId, .text parent] fun s => do
    let (identId, range) ← s.row (Int64 × Lsp.Range)
    return { identId, range }

/-- The direct imports of the module `moduleId`, with merged flags. -/
public def importsOf (r : Reader) (moduleId : Int64) : IO (Array ImportRow) :=
  collectRows r.selectImportsOf #[.int moduleId] fun s => do
    let (module, isPrivate, isAll, kind) ← s.row (String × Bool × Bool × Nat)
    return { module := module.toName, isPrivate, isAll, metaKind := metaKindOf kind }

/-- A module that imports another one, with the flags of the import. -/
public structure ImporterRow where
  moduleId : Int64
  isPrivate : Bool
  isAll : Bool
  metaKind : LeanImportMetaKind

/-- The modules of the layer that import `module` directly, with the flags of the import. -/
public def importedBy (r : Reader) (module : Name) : IO (Array ImporterRow) :=
  collectRows r.selectImportedBy #[.text module.toString] fun s => do
    let (moduleId, isPrivate, isAll, kind) ← s.row (Int64 × Bool × Bool × Nat)
    return { moduleId, isPrivate, isAll, metaKind := metaKindOf kind }

/-- A definition of a constant: the id of its module and its range. -/
public structure DefinitionRow where
  moduleId : Int64
  range : Lsp.Range

/-- The definitions of constants with the full name `name`. -/
public def definitionsNamed (r : Reader) (name : String) : IO (Array DefinitionRow) :=
  collectRows r.selectDefinitionsNamed #[.text name] fun s => do
    let (moduleId, range) ← s.row (Int64 × Lsp.Range)
    return { moduleId, range }

/-- A definition of a constant with its full name. -/
public structure NamedDefinitionRow where
  moduleId : Int64
  name : String
  range : Lsp.Range

/-- All definitions of the layer. -/
public def liveDefinitions (r : Reader) : IO (Array NamedDefinitionRow) :=
  collectRows r.selectLiveDefinitions #[] fun s => do
    let (moduleId, name, range) ← s.row (Int64 × String × Lsp.Range)
    return { moduleId, name, range }

/-- A candidate of the symbol search: a row of `symbol` with the full name of its constant. -/
public structure SymbolCandidate where
  moduleId : Int64
  identId : Int64
  isPrivate : Bool
  name : String

/-- The symbol candidates of a query (`Reader.symbolCandidates`), for `for … in`. -/
public structure SymbolCandidates where
  reader : Reader
  fts : String

/-- The symbols whose user-facing names match the FTS5 query `fts`, shortest names first. -/
public def symbolCandidates (r : Reader) (fts : String) : SymbolCandidates := { reader := r, fts }

/-- Steps through the rows, as `RefsOfIdent.loop` does. -/
partial def SymbolCandidates.loop
    {Acc : Type} (st : Statement) (f : SymbolCandidate → Acc → IO (ForInStep Acc)) (acc : Acc)
    : IO Acc := do
  if !(← st.step) then
    return acc
  let (_, moduleId, identId, isPrivate, name) ← st.row (Int64 × Int64 × Int64 × Bool × String)
  match ← f { moduleId, identId, isPrivate, name } acc with
  | .done acc => return acc
  | .yield acc => SymbolCandidates.loop st f acc

/-- Steps through the rows. The statement is reset also when the loop stops early. -/
public def SymbolCandidates.forIn
    {Acc : Type}
    (cands : SymbolCandidates) (init : Acc) (f : SymbolCandidate → Acc → IO (ForInStep Acc))
    : IO Acc := do
  let st := cands.reader.selectSymbolCandidates
  st.reset
  st.bindText 1 cands.fts
  try SymbolCandidates.loop st f init finally st.reset

public instance : ForIn IO SymbolCandidates SymbolCandidate where
  forIn cands init f := SymbolCandidates.forIn cands init f

/-- The range of the definition of the ident `identId` in the module `moduleId`. -/
public def definitionRange? (r : Reader) (identId moduleId : Int64) : IO (Option Lsp.Range) :=
  r.selectDefinitionRange.firstRow? #[.int identId, .int moduleId] (·.row Lsp.Range)

end Store.Reader

end Lean.Server.ReferenceIndex
