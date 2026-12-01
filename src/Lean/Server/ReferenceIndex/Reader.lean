/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Schema
public import Lean.Data.Lsp.Internal
public import Lean.Data.Lsp.Extra
public import Std.Data.HashMap.Basic
public import Std.Data.TreeMap.Basic
public import Std.Sync.Mutex
public import Init.Data.Ord.SInt
import Init.Data.ToString.Macro
import Init.Data.Range
import Init.Data.String.Search
import Init.While

public section

/-!
# Reader

The reader answers queries over all layers of the reference index. A request opens a `Session`,
which takes one connection for each layer from a pool and returns them at its end. Mutable layers
are read in one read transaction each, so a request sees a fixed state of each file. Connections
that stay idle in the pool close after a while, because each one holds a page cache.

For each module, the precedence is: the live layer, then the delta, then the base files in
search-path order. A layer holds a module if its `module` table has a row for it, and the first
layer that holds a module owns it (`Session.owner?`). Queries over many modules keep a row only if
its layer owns its module (the row filter).

Layers store module names, not paths. Callers resolve the URIs of modules.
-/

namespace Lean.Server.ReferenceIndex
open Lean.SQLite Lean.Lsp

/-- A layer of the index, as the reader sees it. -/
structure LayerSpec where
  kind : LayerKind
  path : System.FilePath
deriving Inhabited, BEq, Repr

/-- A range in four columns: start line, start character, end line and end character. -/
instance : Row Lsp.Range where
  width := 4
  read stmt idx := do
    return ⟨
      ⟨← stmt.columnNat idx, ← stmt.columnNat (idx + 1)⟩,
      ⟨← stmt.columnNat (idx + 2), ← stmt.columnNat (idx + 3)⟩
    ⟩

/-- The stat of a file, to find out if it was replaced or changed in place. -/
structure FileStat where
  fileId : UInt64
  mtimeSec : Int
  mtimeNs : UInt32
  size : UInt64
deriving Inhabited, BEq, Repr

/-- The stat of the file at `path`. -/
def FileStat.of? (path : System.FilePath) : IO (Option FileStat) := do
  try
    let m ← path.metadata
    return some {
      fileId := m.fileId
      mtimeSec := m.modified.sec
      mtimeNs := m.modified.nsec
      size := m.byteSize
    }
  catch _ =>
    return none

/--
A connection to one layer, with its prepared statements and caches. Not for concurrent use: the
pool gives it to one session at a time.
-/
structure LayerConn where
  spec : LayerSpec
  db : Connection
  /-- For base files: the stat at open. -/
  stat? : Option FileStat
  moduleByName : Statement
  moduleName : Statement
  refsInLines : Statement
  identInfo : Statement
  constIdent : Statement
  localIdent : Statement
  refsOfIdent : Statement
  definitionOfIdent : Statement
  outgoing : Statement
  importsOf : Statement
  importedBy : Statement
  modules : Statement
  symbolCandidates : Statement
  definitionRange : Statement
  definitionsNamed : Statement
  liveDefinitions : Statement
  /--
  Module names by module id. Ids are local to one file, so the cache belongs to the connection.
  Mutable layers can reuse the id of a deleted module, so there it only lives for one session. A
  tree map, because the pool shares connections between threads.
  -/
  moduleNames : IO.Ref (Std.TreeMap Int64 Name)

namespace LayerConn

/-- Opens a connection to the layer `spec`. -/
def connect (spec : LayerSpec) : IO LayerConn := do
  let (db, stat?) ←
    match spec.kind with
    | .base =>
      let stat? ← FileStat.of? spec.path
      pure (← openBase spec.path, stat?)
    | kind =>
      let db ← Connection.open spec.path (create := false)
      configureMutable db kind
      unless ← hasCurrentFormat db do
        db.close
        throw <|
          .userError s!"{spec.path} is not a reference index of format version {formatVersion}"
      pure (db, none)
  let p (sql : String) := do
    let stmt ← db.prepare sql (persistent := true)
    -- The reader also opens the delta and the live layer for writing, so a statement that writes
    -- would not fail there.
    unless ← stmt.isReadOnly do
      throw <| .userError s!"a statement of the reader changes the database: {sql}"
    return stmt
  let parentCols :=
    "p.value, d.start_line, d.start_char, d.end_line, d.end_char, \
      d.sel_start_line, d.sel_start_char, d.sel_end_line, d.sel_end_char"
  let parentJoin :=
    "LEFT JOIN name p ON p.id = r.parent_name_id \
      LEFT JOIN decl d ON d.module_id = r.module_id AND d.name_id = r.parent_name_id"
  return {
    spec
    db
    stat?
    moduleByName :=
      ← p "SELECT m.id, m.max_line_span FROM name n JOIN module m ON m.name_id = n.id \
        WHERE n.value = ?"
    moduleName := ← p "SELECT n.value FROM module m JOIN name n ON n.id = m.name_id WHERE m.id = ?"
    refsInLines :=
      ← p "SELECT start_line, start_char, end_line, end_char, ident_id, is_def FROM ref \
        WHERE module_id = ? AND start_line BETWEEN ? AND ?"
    identInfo :=
      ← p "SELECT mn.value, n.value, i.local_number FROM ident i \
        JOIN name mn ON mn.id = i.module_name_id LEFT JOIN name n ON n.id = i.name_id WHERE i.id = \
        ?"
    constIdent :=
      ← p "SELECT i.id FROM name n, name mn, ident i WHERE n.value = ? AND mn.value = ? \
        AND i.name_id = n.id AND i.module_name_id = mn.id AND i.local_number IS NULL"
    localIdent :=
      ← p "SELECT i.id FROM name mn, ident i WHERE mn.value = ? \
        AND i.name_id IS NULL AND i.module_name_id = mn.id AND i.local_number = ?"
    refsOfIdent :=
      ← p s!"SELECT r.module_id, r.start_line, r.start_char, r.end_line, r.end_char, \
        r.is_def, {parentCols} FROM ref r {parentJoin} WHERE r.ident_id = ? AND r.is_def <= ? \
        ORDER BY r.module_id"
    definitionOfIdent :=
      ← p s!"SELECT r.module_id, r.start_line, r.start_char, r.end_line, \
        r.end_char, r.is_def, {parentCols} FROM ref r {parentJoin} WHERE r.ident_id = ? AND \
        r.is_def = 1 \
        LIMIT 1"
    outgoing :=
      ← p "SELECT r.ident_id, r.start_line, r.start_char, r.end_line, r.end_char FROM ref r \
        WHERE r.module_id = ? AND r.is_def = 0 \
        AND r.parent_name_id = (SELECT id FROM name WHERE value = ?)"
    importsOf :=
      ← p "SELECT n.value, mi.is_private, mi.is_all, mi.meta_kind FROM module_import mi \
        JOIN name n ON n.id = mi.imported_name_id WHERE mi.module_id = ?"
    importedBy :=
      ← p "SELECT mi.module_id, mi.is_private, mi.is_all, mi.meta_kind \
        FROM module_import mi WHERE mi.imported_name_id = (SELECT id FROM name WHERE value = ?)"
    modules := ← p "SELECT n.value FROM module m JOIN name n ON n.id = m.name_id"
    symbolCandidates :=
      ← p "SELECT t.rowid, s.module_id, s.ident_id, s.is_private, n.value \
        FROM symbol_trigram t JOIN symbol s ON s.trigram_rowid = t.rowid \
        JOIN ident i ON i.id = s.ident_id JOIN name n ON n.id = i.name_id \
        WHERE symbol_trigram MATCH ? ORDER BY t.rowid"
    definitionRange :=
      ← p "SELECT start_line, start_char, end_line, end_char FROM ref \
        WHERE ident_id = ? AND is_def = 1 AND module_id = ? LIMIT 1"
    definitionsNamed :=
      ← p "SELECT r.module_id, r.start_line, r.start_char, r.end_line, r.end_char \
        FROM name n JOIN ident i ON i.name_id = n.id AND i.local_number IS NULL \
        JOIN ref r ON r.ident_id = i.id AND r.is_def = 1 WHERE n.value = ?"
    liveDefinitions :=
      ← p "SELECT r.module_id, n.value, r.start_line, r.start_char, r.end_line, \
        r.end_char FROM ref r JOIN ident i ON i.id = r.ident_id JOIN name n ON n.id = i.name_id \
        WHERE r.is_def = 1"
    moduleNames := ← IO.mkRef {}
  }

/-- The name of the module with id `moduleId` in this layer. -/
def moduleNameOf? (c : LayerConn) (moduleId : Int64) : IO (Option Name) := do
  if let some n := (← c.moduleNames.get)[moduleId]? then
    return some n
  let n? ← c.moduleName.firstRow? #[.int moduleId] fun s => return (← s.columnText 0).toName
  if let some n := n? then
    c.moduleNames.modify (·.insert moduleId n)
  return n?

/-- The id of `ident` in this layer, if the layer has it. -/
def identId? (c : LayerConn) (ident : RefIdent) : IO (Option Int64) :=
  match ident with
  | .const m n => c.constIdent.firstRow? #[.text n, .text m] (·.columnInt64 0)
  | .fvar m k =>
    match k.toNat? with
    | some k => c.localIdent.firstRow? #[.text m, Value.ofNat k] (·.columnInt64 0)
    | none => return none

/-- The `RefIdent` of the ident with id `identId` in this layer. -/
def refIdentOf? (c : LayerConn) (identId : Int64) : IO (Option RefIdent) :=
  c.identInfo.firstRow? #[.int identId] fun s => do
    match ← s.row (String × Option String × Nat) with
    | (m, some n, _) => return .const m n
    | (m, none, k) => return .fvar m (toString k)

end LayerConn

/-- A parent declaration with its ranges. -/
structure ParentDecl where
  name : String
  range : Lsp.Range
  selectionRange : Lsp.Range
deriving Inhabited, BEq

/-- One reference in the result of a query. -/
structure RefLocation where
  module : Name
  range : Lsp.Range
  isDef : Bool
  /-- The name of the parent declaration of the reference. -/
  parentName? : Option String
  /-- The parent declaration with its ranges, if the module has ranges for it. -/
  parent? : Option ParentDecl
deriving Inhabited

/-- An import in the result of a query. -/
structure ImportRow where
  module : Name
  isPrivate : Bool
  isAll : Bool
  metaKind : LeanImportMetaKind

private def metaKindOf (code : Nat) : LeanImportMetaKind :=
  match code with
  | 0 => .nonMeta
  | 1 => .meta
  | _ => .full

/-- A map with file paths as keys. -/
abbrev PathMap (α : Type) := Std.TreeMap System.FilePath α (compareOn (·.toString))

/--
The reader of the reference index. Safe to use from many threads.

The maps that sessions update are tree maps in mutexes. Lean copies a hash map that several threads
can reach on each insert, but a tree map only on the path to the new entry.
-/
structure ReferenceIndex where
  /-- The layers in order of precedence. -/
  layers : Std.Mutex (Array LayerSpec)
  /-- Idle connections by layer path, each with the time of its return (`IO.monoMsNow`). -/
  pool : Std.Mutex (PathMap (Array (LayerConn × Nat)))
  /-- Base files that could not be read, with their stat at that time. -/
  broken : Std.Mutex (PathMap (Option FileStat))

/-- The number of idle connections that the pool keeps for each layer. -/
def maxIdleConnections : Nat := 4

/-- The time in milliseconds after which `ReferenceIndex.closeIdle` closes an idle connection. -/
def maxIdleMs : Nat := 60000

/-- Creates a reader for `layers`, in order of precedence. -/
def ReferenceIndex.new (layers : Array LayerSpec) : IO ReferenceIndex := do
  return {
    layers := ← Std.Mutex.new layers
    pool := ← Std.Mutex.new {}
    broken := ← Std.Mutex.new {}
  }

/-- Replaces the layers of the reader. Idle connections to removed layers close. -/
def ReferenceIndex.setLayers (idx : ReferenceIndex) (layers : Array LayerSpec) : IO Unit := do
  idx.layers.atomically (set layers)
  idx.pool.atomically do
    let pool ← get
    let mut pool' : PathMap (Array (LayerConn × Nat)) := {}
    for (path, conns) in pool do
      if layers.any (·.path == path) then
        pool' := pool'.insert path conns
      else
        for (c, _) in conns do
          c.db.close
    set pool'

/-- Closes the connections that have been idle in the pool for at least `maxIdleMs` milliseconds. -/
def ReferenceIndex.closeIdle (idx : ReferenceIndex) (maxIdleMs : Nat := maxIdleMs) : IO Unit := do
  let now ← IO.monoMsNow
  let old ←
    idx.pool.atomically do
      let pool ← get
      let mut pool' : PathMap (Array (LayerConn × Nat)) := {}
      let mut old := #[]
      for (path, conns) in pool do
        let (keep, close) := conns.partition fun (_, t) => now - t < maxIdleMs
        old := old ++ close
        unless keep.isEmpty do
          pool' := pool'.insert path keep
      set pool'
      return old
  for (c, _) in old do
    c.db.close

/-- The number of idle connections in the pool. -/
def ReferenceIndex.idleConnections (idx : ReferenceIndex) : IO Nat :=
  idx.pool.atomically do return (← get).foldl (init := 0) fun n _ conns => n + conns.size

/-- Starts a dedicated task that calls `closeIdle` every 10 seconds until the process exits. -/
def ReferenceIndex.startIdleTimer (idx : ReferenceIndex) : IO Unit := do
  discard <| IO.asTask (prio := .dedicated) do
    repeat
      IO.sleep 10000
      idx.closeIdle

/-- The layers of the reader in order of precedence. -/
def ReferenceIndex.getLayers (idx : ReferenceIndex) : IO (Array LayerSpec) :=
  idx.layers.atomically get

private def ReferenceIndex.acquire
    (idx : ReferenceIndex) (spec : LayerSpec) (stat? : Option FileStat)
    : IO LayerConn := do
  let pooled? ←
    idx.pool.atomically do
      modifyGet fun pool =>
        match pool[spec.path]?.bind (·.back?) with
        | some (c, _) => (some c, pool.modify spec.path (·.pop))
        | none => (none, pool)
  if let some c := pooled? then
    if c.spec.kind != .base then
      return c
    -- A producer replaces a base file with a rename, so its path can get a new file. The old file
    -- stays readable, but the reader switches to the new one.
    if stat? == c.stat? then
      return c
    c.db.close
  LayerConn.connect spec

private def ReferenceIndex.release (idx : ReferenceIndex) (c : LayerConn) : IO Unit := do
  let now ← IO.monoMsNow
  let keep ←
    idx.pool.atomically do
      modifyGet fun pool =>
        if (pool.getD c.spec.path #[]).size < maxIdleConnections then
          (true, pool.alter c.spec.path fun conns? => some ((conns?.getD #[]).push (c, now)))
        else
          (false, pool)
  unless keep do
    c.db.close

/-- An opened layer in a session. -/
structure SessionLayer where
  conn : LayerConn
  /-- The set of modules of the live layer, which is small. -/
  liveModules? : Option (Std.HashMap Name Unit)

/-- The owner of a module: the index of its layer, its module id and its largest line span. -/
structure Owner where
  layerIdx : Nat
  moduleId : Int64
  maxLineSpan : Nat
deriving Inhabited

/-- The state of one request. Not for concurrent use, because its connections are not. -/
structure Session where
  layers : Array SessionLayer
  /--
  The owners of the modules that the session looked up. A tree map, because the task that
  interrupts the session on cancellation can reach it.
  -/
  owners : IO.Ref (Std.TreeMap Name (Option Owner) Name.quickCmp)

/--
Starts the read transaction on `conn`. Returns `none` for a delta in its first build, after
returning it to the pool.
-/
private def ReferenceIndex.openLayer (idx : ReferenceIndex) (conn : LayerConn)
    : IO (Option SessionLayer) := do
  let spec := conn.spec
  if spec.kind != .base then
    conn.moduleNames.set {}
    conn.db.exec "BEGIN"
    if spec.kind == .delta then
      unless ← hasLookupIndexes conn.db do
        conn.db.exec "COMMIT"
        idx.release conn
        return none
  let liveModules? ←
    if spec.kind == .live then
      let mut ms := {}
      conn.modules.reset
      while ← conn.modules.step do
        ms := ms.insert (← conn.modules.columnText 0).toName ()
      conn.modules.reset
      pure (some ms)
    else
      pure none
  return some { conn, liveModules? }

/--
Whether the result code `code` means that a file is damaged or cannot be read. A base file with a
value above `baseValueLimit` counts as damaged.
-/
def isDamageCode (code : UInt32) : Bool :=
  code == ResultCode.corrupt || code == ResultCode.notADb || code == ResultCode.ioErr
    || code == ResultCode.tooBig

/--
Records that the base file at `path` with the stat `stat?` cannot be read. Returns whether this is
new, so that each damaged file is reported once.
-/
private def ReferenceIndex.markBroken
    (idx : ReferenceIndex) (path : System.FilePath) (stat? : Option FileStat)
    : IO Bool :=
  idx.broken.atomically (modifyGet fun b => (b[path]? != some stat?, b.insert path stat?))

private def ReferenceIndex.isBroken
    (idx : ReferenceIndex) (path : System.FilePath) (stat? : Option FileStat)
    : IO Bool :=
  idx.broken.atomically do return (← get)[path]? == some stat?

/--
Runs `act` in a new session. Mutable layers are read in one read transaction each. A delta that is
in its first build counts as empty. Layers that cannot be opened are skipped; `onError` gets their
errors.

A base file that cannot be opened, or that is damaged in a query, is skipped until its stat changes.
For base files, `onError` gets the error only once. The query that finds the damage fails.

When a task in `cancel` finishes, the running statements of the session stop with an
`SQLITE_INTERRUPT` error.
-/
def ReferenceIndex.withSession
    (idx : ReferenceIndex) (act : Session → IO α)
    (onError : LayerSpec → IO.Error → IO Unit := fun _ _ => pure ())
    (cancel : Array (Task Unit) := #[])
    : IO α := do
  let specs ← idx.layers.atomically get
  -- Not a `let mut`, because `catch` and `finally` see mutable variables as they were before
  -- `try`.
  let layers ← Std.Mutex.new #[]
  -- After the session, its connections can serve other sessions, which a late interrupt must not
  -- stop.
  let active ← Std.Mutex.new true
  try
    for spec in specs do
      let stat? ← if spec.kind == .base then FileStat.of? spec.path else pure none
      if spec.kind == .base && (← idx.isBroken spec.path stat?) then
        continue
      let fail (e : IO.Error) : IO Unit := do
        if spec.kind != .base || (← idx.markBroken spec.path stat?) then
          onError spec e
      let conn? ←
        (some <$> idx.acquire spec stat?).tryCatch fun e => do
          fail e
          return none
      let some conn := conn?
        | continue
      let layer? ←
        (idx.openLayer conn).tryCatch fun e => do
          try conn.db.exec "ROLLBACK" catch _ => pure ()
          conn.db.close
          fail e
          return none
      if let some layer := layer? then
        layers.atomically (modify (·.push layer))
    let session : Session := { layers := ← layers.atomically get, owners := ← IO.mkRef {} }
    for t in cancel do
      discard <| IO.mapTask (t := t) (sync := true) fun _ =>
        active.atomically do
          if ← get then
            for l in session.layers do
              l.conn.db.interrupt
    act session
  catch e =>
    if isDamageCode ((errorCode? e).getD 0) then
      for l in ← layers.atomically get do
        let c := l.conn
        if c.spec.kind == .base && isDamageCode (← c.db.errorCode) then
          if ← idx.markBroken c.spec.path c.stat? then
            onError c.spec e
    throw e
  finally
    active.atomically (set false)
    for l in ← layers.atomically get do
      let c := l.conn
      if c.spec.kind != .base then
        try c.db.exec "COMMIT" catch _ => pure ()
      if c.spec.kind == .base && (← idx.isBroken c.spec.path c.stat?) then
        c.db.close
      else
        idx.release c

namespace Session

/-- The first layer in order of precedence that holds `module`. Cached for the session. -/
def owner? (s : Session) (module : Name) : IO (Option Owner) := do
  if let some o := (← s.owners.get)[module]? then
    return o
  let mut result := none
  for h : i in [0:s.layers.size] do
    let l := s.layers[i]
    if let some ms := l.liveModules? then
      unless ms.contains module do
        continue
    let row? ← l.conn.moduleByName.firstRow? #[.text module.toString] (·.row (Int64 × Nat))
    if let some (moduleId, maxLineSpan) := row? then
      result := some { layerIdx := i, moduleId, maxLineSpan }
      break
  s.owners.modify (·.insert module result)
  return result

/-- Whether the row filter keeps a row of the module `moduleId` in the layer `layerIdx`. -/
def keepsRow? (s : Session) (layerIdx : Nat) (moduleId : Int64) : IO (Option Name) := do
  let some l := s.layers[layerIdx]?
    | return none
  let some module ← l.conn.moduleNameOf? moduleId
    | return none
  let some o ← s.owner? module
    | return none
  return if o.layerIdx == layerIdx then some module else none

private def contains (r : Lsp.Range) (pos : Lsp.Position) (includeStop : Bool) : Bool :=
  r.start ≤ pos && (if includeStop then pos ≤ r.end else pos < r.end)

/--
The idents with a reference in `module` whose range contains `pos`, with that range and whether
the reference is a definition. Definitions come first, then usages, each in position order.
-/
def findAt (s : Session) (module : Name) (pos : Lsp.Position) (includeStop := false)
    : IO (Array (RefIdent × Lsp.Range × Bool)) := do
  let some o ← s.owner? module
    | return #[]
  let some l := s.layers[o.layerIdx]?
    | return #[]
  let c := l.conn
  let mut hits := #[]
  c.refsInLines.reset
  c.refsInLines.bindAll #[
    .int o.moduleId, Value.ofNat (pos.line - o.maxLineSpan),
    Value.ofNat pos.line
  ]
  try
    while ← c.refsInLines.step do
      let (r, identId, isDef) ← c.refsInLines.row (Lsp.Range × Int64 × Bool)
      if contains r pos includeStop then
        hits := hits.push (identId, r, isDef)
  finally
    c.refsInLines.reset
  let sorted := hits.qsort fun (_, r1, d1) (_, r2, d2) => (d1 && !d2) || (d1 == d2 && r1 < r2)
  let mut result := #[]
  let mut seen : Std.HashMap Int64 Unit := {}
  for (identId, r, isDef) in sorted do
    if seen.contains identId then continue
    seen := seen.insert identId ()
    if let some ident ← c.refIdentOf? identId then
      result := result.push (ident, r, isDef)
  return result

/-- Reads a reference from the columns after the module id in column 0. -/
private def readLocation (st : Statement) (module : Name) : IO RefLocation := do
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

/-- The module that a `RefIdent` names. -/
def identModule (ident : RefIdent) : Name :=
  match ident with
  | .const m _ | .fvar m _ => m.toName

/--
The references to `ident` in all layers, after the row filter. Stops after `limit` locations that
`keep` accepts and then returns `true` as the second component. A local variable has references
only in the layer that owns its module.

The result is ordered by layer and module, and in each module the definition comes first and the
usages follow in position order.
-/
def references
    (s : Session) (ident : RefIdent)
    (includeDefinition := true) (limit : Nat := 100000)
    (keep : Name → IO Bool := fun _ => pure true)
    : IO (Array RefLocation × Bool) := do
  let layerIdxs ←
    match ident with
    | .const .. => pure (List.range s.layers.size).toArray
    | .fvar .. =>
      match ← s.owner? (identModule ident) with
      | some o => pure #[o.layerIdx]
      | none => pure #[]
  let mut result : Array (Nat × RefLocation) := #[]
  let mut truncated := false
  let mut keepCache : Std.HashMap (Nat × Int64) (Option Name) := {}
  for i in layerIdxs do
    if truncated then break
    let some l := s.layers[i]?
      | continue
    let c := l.conn
    let some identId ← c.identId? ident
      | continue
    c.refsOfIdent.reset
    c.refsOfIdent.bindAll #[.int identId, Value.ofBool includeDefinition]
    try
      while ← c.refsOfIdent.step do
        let moduleId ← c.refsOfIdent.columnInt64 0
        let module? ←
          match keepCache[(i, moduleId)]? with
          | some m? => pure m?
          | none =>
            let m? ←
              match ← s.keepsRow? i moduleId with
              | some m => pure (if ← keep m then some m else none)
              | none => pure none
            keepCache := keepCache.insert (i, moduleId) m?
            pure m?
        let some module := module?
          | continue
        if result.size ≥ limit then
          truncated := true
          break
        result := result.push (i, ← readLocation c.refsOfIdent module)
    finally
      c.refsOfIdent.reset
  let sorted :=
    result.qsort fun (i1, l1) (i2, l2) =>
      if i1 != i2 then
        i1 < i2
      else if l1.module != l2.module then
        Name.lt l1.module l2.module
      else if l1.isDef != l2.isDef then
        l1.isDef
      else
        l1.range < l2.range
  return (sorted.map (·.2), truncated)

/-- The definition of `ident`: the owner of the module that `ident` names holds it. -/
def definitionOf? (s : Session) (ident : RefIdent) : IO (Option RefLocation) := do
  let module := identModule ident
  let some o ← s.owner? module
    | return none
  let some l := s.layers[o.layerIdx]?
    | return none
  let c := l.conn
  let some identId ← c.identId? ident
    | return none
  c.definitionOfIdent.firstRow? #[.int identId] fun st => do
    let moduleId ← st.columnInt64 0
    let module ←
      match ← c.moduleNameOf? moduleId with
      | some m => pure m
      | none => pure module
    readLocation st module

/--
The references in `module` whose parent declaration is `parent` and that are not definitions, with
their idents.
-/
def outgoing (s : Session) (module : Name) (parent : String)
    : IO (Array (RefIdent × Lsp.Range)) := do
  let some o ← s.owner? module
    | return #[]
  let some l := s.layers[o.layerIdx]?
    | return #[]
  let c := l.conn
  let mut rows := #[]
  c.outgoing.reset
  c.outgoing.bindAll #[.int o.moduleId, .text parent]
  try
    while ← c.outgoing.step do
      rows := rows.push (← c.outgoing.row (Int64 × Lsp.Range))
  finally
    c.outgoing.reset
  let mut idents : Std.HashMap Int64 (Option RefIdent) := {}
  let mut result := #[]
  for (identId, r) in rows do
    let ident? ←
      match idents[identId]? with
      | some i? => pure i?
      | none =>
        let i? ← c.refIdentOf? identId
        idents := idents.insert identId i?
        pure i?
    if let some ident := ident? then
      result := result.push (ident, r)
  return result

/-- The direct imports of `module`, with merged flags. -/
def imports (s : Session) (module : Name) : IO (Array ImportRow) := do
  let some o ← s.owner? module
    | return #[]
  let some l := s.layers[o.layerIdx]?
    | return #[]
  let c := l.conn
  let mut result := #[]
  c.importsOf.reset
  c.importsOf.bindInt64 1 o.moduleId
  try
    while ← c.importsOf.step do
      let (module, isPrivate, isAll, kind) ← c.importsOf.row (String × Bool × Bool × Nat)
      result :=
        result.push { module := module.toName, isPrivate, isAll, metaKind := metaKindOf kind }
  finally
    c.importsOf.reset
  return result

/-- The modules that import `module` directly, after the row filter. -/
def importedBy (s : Session) (module : Name) : IO (Array ImportRow) := do
  let mut result := #[]
  for h : i in [0:s.layers.size] do
    let c := s.layers[i].conn
    let mut rows := #[]
    c.importedBy.reset
    c.importedBy.bindText 1 module.toString
    try
      while ← c.importedBy.step do
        rows := rows.push (← c.importedBy.row (Int64 × Bool × Bool × Nat))
    finally
      c.importedBy.reset
    for (moduleId, isPrivate, isAll, kind) in rows do
      if let some importer ← s.keepsRow? i moduleId then
        result := result.push { module := importer, isPrivate, isAll, metaKind := metaKindOf kind }
  return result

end Session

end Lean.Server.ReferenceIndex
