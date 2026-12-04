/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Store
public import Lean.Server.Storage.LayeredStore
public import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic
import Init.Data.ToString.Macro
import Init.Data.Range
import Init.While

/-!
# Reader

The reader answers queries over all layers of the reference index. It is a layered store
(`Lean.Server.Storage.LayeredStore`) whose keys are modules: the live layer, then the delta, then
the base files in search-path order. A layer holds a module if its `module` table has a row for it,
and the first layer that holds a module owns it. Queries over many modules keep a row only if its
layer owns its module (the row filter).

Base files are immutable layers. The delta and the live layer are mutable, so each session reads
them in one read transaction. A delta in its first build counts as empty.

Layers store module names, not paths. Callers resolve the URIs of modules.
-/

namespace Lean.Server.ReferenceIndex
open Lean.SQLite Lean.Lsp Lean.Server.Storage

/-- A layer of the index, as the reader sees it. -/
public abbrev LayerSpec := Storage.LayerSpec LayerKind

/--
A connection to one layer, with its statements and caches. Not for concurrent use: the pool gives
it to one session at a time.
-/
public structure LayerConn where
  db : Connection
  store : Store.Reader
  /--
  Module names by module id. Ids are local to one file, so the cache belongs to the connection.
  Mutable layers can reuse the id of a deleted module, so there it only lives for one session. A
  tree map, because the pool shares connections between threads.
  -/
  moduleNames : IO.Ref (Std.TreeMap Int64 Name)
  /-- The modules of the live layer in the current session, which are few. -/
  liveModules? : IO.Ref (Option (Std.HashSet String))

namespace LayerConn

/-- Opens a connection to the layer `spec`. -/
public def connect (spec : LayerSpec) : IO LayerConn := do
  let db ←
    match spec.kind with
    | .base => openBase spec.path
    | kind =>
      let db ← Connection.open spec.path (create := false)
      configureMutable db kind (cacheKiB := 512)
      if !(← hasCurrentFormat db) then
        db.close
        throw <|
          .userError s!"{spec.path} is not a reference index of format version {formatVersion}"
      pure db
  return {
    db
    store := ← Store.Reader.new db
    moduleNames := ← IO.mkRef {}
    liveModules? := ← IO.mkRef none
  }

/-- Prepares the connection for a session. A delta in its first build counts as empty. -/
public def startSession (spec : LayerSpec) (c : LayerConn) : IO Bool := do
  if spec.kind != .base then
    c.moduleNames.set {}
  if spec.kind == .delta && !(← hasLookupIndexes c.db) then
    return false
  if spec.kind == .live then
    let modules ← c.store.moduleNames
    c.liveModules?.set (some (.ofArray (modules.map (·.toString))))
  return true

/-- What the layer holds for `module`. -/
public def holds? (c : LayerConn) (module : String) : IO (Option ModuleRow) := do
  if let some ms ← c.liveModules?.get then
    if ! ms.contains module then
      return none
  c.store.moduleRow? module

/-- The name of the module with id `moduleId` in this layer. -/
public def moduleNameOf? (c : LayerConn) (moduleId : Int64) : IO (Option Name) := do
  if let some n := (← c.moduleNames.get)[moduleId]? then
    return some n
  let n? ← c.store.moduleName? moduleId
  if let some n := n? then
    c.moduleNames.modify (·.insert moduleId n)
  return n?

end LayerConn

/-- The layers of the reference index for the layered store. -/
public def layerOps : LayerOps LayerKind LayerConn ModuleRow where
  isImmutable kind := kind == .base
  connect := LayerConn.connect
  db c := c.db
  startSession := LayerConn.startSession
  holds? := LayerConn.holds?

/-- The reader of the reference index. Safe to use from many threads. -/
public structure ReferenceIndex where
  store : LayeredStore LayerKind LayerConn ModuleRow

/-- The state of one request. Not for concurrent use, because its connections are not. -/
public structure Session where
  store : Storage.Session LayerKind LayerConn ModuleRow

/-- The owner of a module: the index of its layer, its module id and its largest line span. -/
public structure Owner where
  layerIdx : Nat
  moduleId : Int64
  maxLineSpan : Nat
deriving Inhabited

/-- An ident with a reference at a position: the range of that reference and whether it defines. -/
public structure IdentAt where
  ident : RefIdent
  range : Lsp.Range
  isDef : Bool

/-- The references of `Session.references`, and whether the limit cut them. -/
public structure FoundReferences where
  locations : Array RefLocation
  isTruncated : Bool

/-- A reference that is not a definition, with its ident. -/
public structure OutgoingRef where
  ident : RefIdent
  range : Lsp.Range

namespace ReferenceIndex

/-- Creates a reader for `layers`, in order of precedence. -/
public def new (layers : Array LayerSpec) : BaseIO ReferenceIndex := do
  return { store := ← LayeredStore.new layerOps layers }

/--
Starts a dedicated task that closes connections after 60 seconds without use. `IO.cancel` on the
task stops it (`Pool.startIdleTimer`).
-/
public def startIdleTimer (idx : ReferenceIndex) : BaseIO (Task (Except IO.Error Unit)) :=
  idx.store.startIdleTimer

/--
Runs `act` in a new session (`LayeredStore.withSession`). A delta that is in its first build counts
as empty. A base file that cannot be read is skipped until its stat changes, and `onError` gets its
error once. A cancel request stops the session with `RequestCancellation`.
-/
public def withSession
    {Result : Type}
    (idx : ReferenceIndex) (act : Session → CancellableM Result)
    (onError : LayerSpec → IO.Error → IO Unit)
    : CancellableM Result :=
  idx.store.withSession (fun s => act { store := s }) onError

end ReferenceIndex

namespace Session

/-- The connections of the session, in order of precedence. -/
public def layers (s : Session) : Array (Storage.LayerConn LayerKind LayerConn) := s.store.layers

/-- The first layer in order of precedence that holds `module`. Cached for the session. -/
public def owner? (s : Session) (module : Name) : IO (Option Owner) := do
  return (← s.store.owner? module.toString).map fun o => {
    layerIdx := o.layer
    moduleId := o.info.moduleId
    maxLineSpan := o.info.maxLineSpan
  }

/-- The connection to the layer of the owner `o`. -/
def connOf? (s : Session) (o : Owner) : Option LayerConn := (s.store.layer? o.layerIdx).map (·.conn)

/-- Whether the row filter keeps a row of the module `moduleId` in the layer `layerIdx`. -/
public def keepsRow? (s : Session) (layerIdx : Nat) (moduleId : Int64) : IO (Option Name) := do
  let some l := s.store.layer? layerIdx
    | return none
  let some module ← l.conn.moduleNameOf? moduleId
    | return none
  return if ← s.store.owns layerIdx module.toString then some module else none

def contains (r : Lsp.Range) (pos : Lsp.Position) (includeStop : Bool) : Bool :=
  r.start ≤ pos && (if includeStop then pos ≤ r.end else pos < r.end)

/--
The idents with a reference in `module` whose range contains `pos`. Definitions come first, then
usages, each in position order.
-/
public def findAt (s : Session) (module : Name) (pos : Lsp.Position) (includeStop := false)
    : IO (Array IdentAt) := do
  let some o ← s.owner? module
    | return #[]
  let some c := s.connOf? o
    | return #[]
  let hits :=
    (← c.store.refsInLines o.moduleId (pos.line - o.maxLineSpan) pos.line).filter fun row =>
      contains row.range pos includeStop
  let sorted :=
    hits.qsort fun a b => (a.isDef && !b.isDef) || (a.isDef == b.isDef && a.range < b.range)
  let mut result := #[]
  let mut seen : Std.HashSet Int64 := {}
  for { range, identId, isDef } in sorted do
    if seen.contains identId then
      continue
    seen := seen.insert identId
    if let some ident ← c.store.refIdent? identId then
      result := result.push { ident, range, isDef }
  return result

/-- The module that a `RefIdent` names. -/
public def identModule (ident : RefIdent) : Name :=
  match ident with
  | .const m _ | .fvar m _ => m.toName

/-- `references` in `IO`. Stops before the next layer after a cancel request of `cancelTk`. -/
def findReferences
    (s : Session) (ident : RefIdent) (includeDefinition : Bool) (limit : Nat)
    (keep : Name → IO Bool) (cancelTk : RequestCancellationToken)
    : IO FoundReferences := do
  let layerIdxs ←
    match ident with
    | .const .. => pure (Array.range s.store.size)
    | .fvar .. =>
      match ← s.owner? (identModule ident) with
      | some o => pure #[o.layerIdx]
      | none => pure #[]
  let mut result : Array (Nat × RefLocation) := #[]
  let mut isTruncated := false
  let mut keepCache : Std.HashMap (Nat × Int64) (Option Name) := {}
  for i in layerIdxs do
    if ← cancelTk.wasCancelledByCancelRequest then
      break
    let some l := s.store.layer? i
      | continue
    let c := l.conn
    let some identId ← c.store.identId? ident
      | continue
    for { moduleId, read } in c.store.refsOfIdent identId includeDefinition do
      let module? ←
        match keepCache[(i, moduleId)]? with
        | some m? => pure m?
        | none =>
          let m? ← (← s.keepsRow? i moduleId).filterM keep
          keepCache := keepCache.insert (i, moduleId) m?
          pure m?
      let some module := module?
        | continue
      if result.size ≥ limit then
        isTruncated := true
        break
      result := result.push (i, ← read module)
    if isTruncated then
      break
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
  return { locations := sorted.map (·.2), isTruncated }

/--
The references to `ident` in all layers, after the row filter. Stops after `limit` locations that
`keep` accepts and then sets `isTruncated`. A local variable has references only in the layer that
owns its module. A cancel request ends it with `RequestCancellation`, also between layers.

The result is ordered by layer and module, and in each module the definition comes first and the
usages follow in position order.
-/
public def references
    (s : Session) (ident : RefIdent) (includeDefinition : Bool) (limit : Nat)
    (keep : Name → IO Bool)
    : CancellableM FoundReferences := do
  let found ← (findReferences s ident includeDefinition limit keep (← read) : IO _)
  -- `findReferences` stops before the next layer after a cancel request.
  CancellableM.checkCancelled
  return found

/-- The definition of `ident`: the owner of the module that `ident` names holds it. -/
public def definitionOf? (s : Session) (ident : RefIdent) : IO (Option RefLocation) := do
  let module := identModule ident
  let some o ← s.owner? module
    | return none
  let some c := s.connOf? o
    | return none
  let some identId ← c.store.identId? ident
    | return none
  c.store.definitionOf? identId fun moduleId => do return (← c.moduleNameOf? moduleId).getD module

/-- The references in `module` whose parent declaration is `parent` and that are not definitions. -/
public def outgoing (s : Session) (module : Name) (parent : String) : IO (Array OutgoingRef) := do
  let some o ← s.owner? module
    | return #[]
  let some c := s.connOf? o
    | return #[]
  let mut idents : Std.HashMap Int64 (Option RefIdent) := {}
  let mut result := #[]
  for { identId, range } in ← c.store.outgoing o.moduleId parent do
    let ident? ←
      match idents[identId]? with
      | some i? => pure i?
      | none =>
        let i? ← c.store.refIdent? identId
        idents := idents.insert identId i?
        pure i?
    if let some ident := ident? then
      result := result.push { ident, range }
  return result

/-- The direct imports of `module`, with merged flags. -/
public def imports (s : Session) (module : Name) : IO (Array ImportRow) := do
  let some o ← s.owner? module
    | return #[]
  let some c := s.connOf? o
    | return #[]
  c.store.importsOf o.moduleId

/-- The modules that import `module` directly, after the row filter. -/
public def importedBy (s : Session) (module : Name) : IO (Array ImportRow) := do
  let mut result := #[]
  for h : i in [0:s.layers.size] do
    let c := s.layers[i].conn
    for { moduleId, isPrivate, isAll, metaKind } in ← c.store.importedBy module do
      if let some importer ← s.keepsRow? i moduleId then
        result := result.push { module := importer, isPrivate, isAll, metaKind }
  return result

end Session

end Lean.Server.ReferenceIndex
