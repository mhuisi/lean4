/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Layout
public import Lean.Server.Storage.InternTable
public import Lean.Data.Name
public import Std.Data.TreeMap.Basic
public import Std.Data.TreeSet.Basic
import Lean.Util.Path
import Init.Data.ToString.Macro
import Init.Data.ToString.Name
import Init.Data.String.Search
import Init.Data.String.TakeDrop
import Init.Data.String.Length
import Init.Data.String.Legacy
import Init.Data.Range
import Init.While

/-!
# Artifact records of the delta

The delta records the module artifacts (`.ilean` files) of the library directories on the search
path: for each artifact its stat and the content hash of the version that the delta took over, and
for each directory the stat of its base file when the maintainer last checked it. A full stat scan
finds the artifacts that changed, appeared or disappeared since the last scan, also while no server
ran. File-watcher events name single artifacts in between.

The scan finds a change by the stat of an artifact: its file id, modification time and size.
`lean -i` replaces an artifact with a new file, which gives it a new file id, and Lake restores only
missing files. A rewrite in place with the same size within one tick of the clock of the file system
could go unnoticed.

As in module resolution, only the first library directory that has an artifact for a module counts.

The maintainer runs a full scan in steps: `Artifacts.startScan`, then `Artifacts.scanDir` for each
directory, which returns its changed and removed artifacts, and `Artifacts.finishDir` in the write
transaction in which the maintainer handles the removed artifacts. It records an artifact with
`Artifacts.record` once the delta took over its content.

The tables `artifact`, `library_dir` and `base_file` are part of `deltaSchema`.
-/

namespace Lean.Server.ReferenceIndex
open Lean.SQLite Lean.Server.Storage System

/-- A library directory on the search path. -/
public structure LibDir where
  /-- The directory as on the search path. -/
  path : FilePath
  /-- The path in `library_dir`: relative to the workspace root inside it, absolute outside it. -/
  key : String
  /-- The base file of the directory. -/
  base : FilePath
deriving Inhabited

/-- The key of the directory `dir` in `library_dir`, for the workspace root `root?`. -/
public def libDirKey (root? : Option FilePath) (dir : FilePath) : IO String := do
  let abs ← if dir.isAbsolute then pure dir else pure ((← IO.currentDir) / dir)
  let abs := abs.normalize
  if let some root := root? then
    let root := root.normalize
    let rootStr := root.toString
    let absStr := abs.toString
    let sep := String.singleton FilePath.pathSeparator
    if let some rel := absStr.dropPrefix? (rootStr ++ sep) then
      return rel.toString
  return abs.toString

/-- The record of an artifact: its stat and the content hash that the delta took over. -/
public structure ArtifactRecord where
  stat : FileStat
  hash : UInt64

/--
The artifact records of the delta, for the library directories of the search path. Not for
concurrent use: it holds prepared statements.
-/
public structure Artifacts where
  db : Connection
  /-- The intern table `name` of the delta. -/
  names : InternTable
  /-- The library directories in search-path order. -/
  dirs : Array LibDir
  /-- The workspace root, which `LibDir.key` is relative to. -/
  workspaceRoot? : Option FilePath
  /-- The ids of `dirs`, after a scan. -/
  dirIds : Array Int64
  selectDir : Statement
  insertDir : Statement
  upsertArtifact : Statement
  deleteArtifact : Statement
  selectArtifacts : Statement

namespace Artifacts

/-- The module of the artifact at `path` in the library directory `dir`. -/
def moduleOf? (dir path : FilePath) : Option Name := do
  guard (path.extension == some "ilean")
  let rel ← path.toString.dropPrefix? (dir.toString ++ String.singleton FilePath.pathSeparator)
  let mut module : Name := .anonymous
  for comp in (FilePath.mk rel.toString |>.withExtension "").components do
    module := module.str comp
  return module

/-- The artifacts below `dir`, recursively, without the index directory of a workspace. -/
partial def listArtifacts (dir : FilePath) : IO (Array FilePath) := do
  if !(← dir.isDir) then
    return #[]
  let mut result := #[]
  for e in ← dir.readDir do
    if e.fileName == indexDirName then
      continue
    let type? ← try pure (some (← e.path.metadata).type) catch _ => pure none
    match type? with
    | some .dir => result := result ++ (← listArtifacts e.path)
    | some _ =>
      if e.fileName.endsWith ".ilean" then
        result := result.push e.path
    | none => pure ()
  return result

/-- The directory of the key `key` of `library_dir`. -/
def dirOfKey (a : Artifacts) (key : String) : FilePath :=
  match a.workspaceRoot? with
  | some root => if (FilePath.mk key).isAbsolute then FilePath.mk key else root / key
  | none => FilePath.mk key

/-- The artifact records in the delta `db`, for the directories `dirs`. -/
public def new
    (db : Connection) (names : InternTable) (dirs : Array LibDir) (workspaceRoot? : Option FilePath)
    : IO Artifacts := do
  let p (sql : String) := db.prepare sql (persistent := true)
  return {
    db
    names
    dirs
    workspaceRoot?
    dirIds := #[]
    selectDir := ← p "SELECT id FROM library_dir WHERE path = ?"
    insertDir := ← p "INSERT INTO library_dir (path) VALUES (?)"
    upsertArtifact := ← p "INSERT OR REPLACE INTO artifact VALUES (?, ?, ?, ?, ?, ?)"
    deleteArtifact :=
      ← p s!"DELETE FROM artifact WHERE library_dir_id = ? \
        AND module_name_id = (SELECT id FROM {names.table} WHERE value = ?)"
    selectArtifacts :=
      ← p s!"SELECT n.value, a.inode, a.mtime_ns, a.size, a.content_hash FROM artifact a \
        JOIN {names.table} n ON n.id = a.module_name_id WHERE a.library_dir_id = ?"
  }

/-- Reads or adds the ids of all directories, in order. Run it in a write transaction. -/
def syncDirs (a : Artifacts) : IO (Array Int64) :=
  a.dirs.mapM fun dir => do
    if let some id ← a.selectDir.firstRow? #[.text dir.key] (·.columnInt64 0) then
      return id
    a.insertDir.run #[.text dir.key]
    a.db.lastInsertRowid

/-- The id of the directory `i`, after a scan. -/
public def dirId? (a : Artifacts) (i : Nat) : Option Int64 := a.dirIds[i]?

/-- A recorded artifact of a directory. -/
public structure RecordedArtifact where
  module : Name
  record : ArtifactRecord

/-- The recorded artifacts of the directory `dirId`. -/
public def records (a : Artifacts) (dirId : Int64) : IO (Array RecordedArtifact) :=
  collectRows a.selectArtifacts #[.int dirId] fun s => do
    let (name, fileId, mtimeNs, size, hash) ← s.row (String × Int64 × Int64 × Int64 × Int64)
    let stat := FileStat.ofColumns fileId mtimeNs size
    return { module := name.toName, record := { stat, hash := hash.toUInt64 } }

/-- Records the artifact of `module` in the directory `dirId`. -/
public def record (a : Artifacts) (dirId : Int64) (module : Name) (r : ArtifactRecord)
    : IO Unit := do
  a.upsertArtifact.run
    (#[.int dirId, .int (← a.names.id module.toString)] ++ r.stat.columns ++ #[.int r.hash.toInt64])

/-- Forgets the artifact of `module` in the directory `dirId`. -/
def forget (a : Artifacts) (dirId : Int64) (module : Name) : IO Unit :=
  a.deleteArtifact.run #[.int dirId, .text module.toString]

/-- The stat of the base file of the directory `dirId` when the maintainer last checked it. -/
public def baseFileStat? (a : Artifacts) (dirId : Int64) : IO (Option FileStat) := do
  let st ← a.db.prepare "SELECT inode, mtime_ns, size FROM base_file WHERE library_dir_id = ?"
  st.firstRow? #[.int dirId] fun s => do
    let (fileId, mtimeNs, size) ← s.row (Int64 × Int64 × Int64)
    return FileStat.ofColumns fileId mtimeNs size

/-- Records `stat?` as the stat of the base file of the directory `dirId`. -/
public def setBaseFileStat (a : Artifacts) (dirId : Int64) (stat? : Option FileStat) : IO Unit :=
  match stat? with
  | some stat =>
    a.db.run "INSERT OR REPLACE INTO base_file VALUES (?, ?, ?, ?)" (#[.int dirId] ++ stat.columns)
  | none => a.db.run "DELETE FROM base_file WHERE library_dir_id = ?" #[.int dirId]

/-- A directory of a full scan. -/
public structure ScanDir where
  /--
  The index of the directory in `Artifacts.dirs`, or `none` for a directory that is no longer on the
  search path and that is gone.
  -/
  index? : Option Nat
  /-- The id of the directory in `library_dir`. -/
  id : Int64

/-- A full scan, between its directories. -/
public structure Scan where
  /--
  The directories in order: those of the search path, then those that are no longer on it and that
  are gone.
  -/
  dirs : Array ScanDir
  /-- The modules that the directories so far have an artifact for. -/
  claimed : Std.TreeSet Name Name.quickCmp

/-- The start of a full scan: the records with the ids of their directories, and the scan. -/
public structure ScanStart where
  artifacts : Artifacts
  scan : Scan

/-- An artifact that the full scan found new, or whose stat changed. -/
public structure ChangedArtifact where
  module : Name
  path : FilePath
  stat : FileStat

/-- A recorded artifact that the full scan did not find. -/
public structure RemovedArtifact where
  module : Name
  /-- A directory earlier on the search path has an artifact for the module. -/
  isClaimedElsewhere : Bool

/-- What the full scan found in a directory. -/
public structure DirScan where
  dir : ScanDir
  changed : Array ChangedArtifact
  removed : Array RemovedArtifact

/--
Starts a full scan: reads or adds the records of the directories. Run it in a write transaction.
-/
public def startScan (a : Artifacts) : IO ScanStart := do
  let ids ← a.syncDirs
  let a := { a with dirIds := ids }
  let mut dirs := ids.zipIdx.map fun (id, i) => { index? := some i, id : ScanDir }
  -- A directory that is no longer on the search path keeps its records while it exists, because
  -- another watchdog of the delta or a later run can have it again. A directory that is gone from
  -- disk joins the scan, which reports all its artifacts as removed and drops it.
  let recordedDirs ← a.db.prepare "SELECT id, path FROM library_dir"
  for (id, path) in ← collectRows recordedDirs #[] (·.row (Int64 × String)) do
    if ! a.dirIds.contains id && !(← (a.dirOfKey path).isDir) then
      dirs := dirs.push { index? := none, id }
  return { artifacts := a, scan := { dirs, claimed := {} } }

/--
The changes in the directory `dir` since its last full scan: the artifacts whose stat differs from
their record, and the records without an artifact. Only the first directory with an artifact for a
module counts. All records of a gone directory count as removed.
-/
public def scanDir (a : Artifacts) (dir : ScanDir) : StateT Scan IO DirScan := do
  let records ← a.records dir.id
  let existing := Std.TreeMap.ofArray (records.map fun r => (r.module, r.record)) Name.quickCmp
  let mut claimed := (← get).claimed
  let mut seen : Std.TreeSet Name Name.quickCmp := {}
  let mut changed := #[]
  if let some libDir := dir.index?.bind (a.dirs[·]?) then
    for path in ← listArtifacts libDir.path do
      let some module := moduleOf? libDir.path path
        | continue
      if claimed.contains module then
        continue
      claimed := claimed.insert module
      seen := seen.insert module
      let some stat ← FileStat.of? path
        | continue
      if existing[module]?.any (·.stat == stat) then
        continue
      changed := changed.push { module, path, stat }
  modify fun s => { s with claimed }
  let unseen := existing.keysArray.filter (! seen.contains ·)
  let removed : Array RemovedArtifact :=
    unseen.map fun module => { module, isClaimedElsewhere := claimed.contains module }
  return { dir, changed, removed }

/--
Ends the scan of a directory: forgets the artifacts that `found` lists as removed, and drops a gone
directory with the record of its base file. Run it in the write transaction in which the maintainer
handles the removed artifacts, so that a crash cannot leave data of an artifact that is forgotten.
-/
public def finishDir (a : Artifacts) (found : DirScan) : IO Unit := do
  let dirId := found.dir.id
  for r in found.removed do
    a.forget dirId r.module
  if found.dir.index?.isNone then
    -- A later directory can get the id of a gone one, so the record of its base file goes too.
    a.setBaseFileStat dirId none
    a.db.run "DELETE FROM library_dir WHERE id = ?" #[.int dirId]

/-- An artifact on the search path, with the id of its directory, its module and its stat. -/
public structure ResolvedArtifact where
  dirId : Int64
  module : Name
  stat : FileStat

/--
The artifact at `path`, if it is in a library directory and no directory earlier on the search path
has an artifact for its module. `none` also for a missing file: its record stays until the next
full scan.
-/
public def resolve? (a : Artifacts) (path : FilePath) : BaseIO (Option ResolvedArtifact) := do
  let some (i, module) :=
      a.dirs.zipIdx.findSome? fun (dir, i) => (moduleOf? dir.path path).map (i, ·)
    | return none
  if ← a.dirs.anyM (stop := i) fun dir => (modToFilePath dir.path module "ilean").pathExists then
    return none
  let some dirId := a.dirId? i
    | return none
  let some stat ← FileStat.of? path
    | return none
  return some { dirId, module, stat }

end Artifacts

end Lean.Server.ReferenceIndex
