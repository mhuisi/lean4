import Lean.Server.ReferenceIndex
import Lean.Util.Path

/-!
Uses the reader of the reference index and the SQLite binding from several threads at once, for
the sanitizer jobs of CI: sessions of one reader on several tasks while another task closes idle
connections, statements on one connection that tasks prepare, run and drop, so that they are
finalized on these tasks, an interrupt from another thread, and calls of `setTempDirectory` while
sorts write temporary files. Only the first call, before the threads start, has an effect. The
output only says that each part ran; the sanitizers report the races.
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

def loadIleans : IO (Array Ilean) := do
  let some b ← IO.getEnv "BUILD_DIR"
    | throw <| .userError "BUILD_DIR is not set"
  let lib := System.FilePath.mk b / "lib" / "lean"
  #[`Init.Prelude, `Init.Core, `Init.Data.List.Basic].mapM fun m => do
    match ← Ilean.read (modToFilePath lib m "ilean") with
    | .ok (_, i) => return i
    | .error e => throw <| .userError s!"cannot read {m}: {e}"

def buildBase (path : System.FilePath) (ileans : Array Ilean) : IO Unit := do
  let db ← Connection.open path
  db.exec "PRAGMA journal_mode = DELETE"
  createSchema db .base
  let ix ← Indexer.new db .base
  ix.withBatch do
    for i in ileans do
      ix.writeModule i (some 0)
  ix.finishFirstBuild
  db.close

def onTasks {Result : Type} (n : Nat) (act : Nat → IO Result) : IO (Array Result) := do
  let tasks ← (Array.range n).mapM fun k => IO.asTask (prio := .dedicated) (act k)
  tasks.mapM fun t => do IO.ofExcept (← IO.wait t)

def main : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let tmpA := dir / "tmpA"
    let tmpB := dir / "tmpB"
    IO.FS.createDirAll tmpA
    IO.FS.createDirAll tmpB
    setTempDirectory tmpA.toString
    let ileans ← loadIleans
    let base := dir / "base.db"
    buildBase base ileans
    let idents := (ileans.flatMap (·.references.keysArray)).take 64
    check "idents" (idents.size == 64)

    -- Sessions of one reader on several tasks, while another task closes idle connections.
    let idx ← ReferenceIndex.new #[{ kind := .base, path := base }]
    let closer ←
      IO.asTask (prio := .dedicated) do
        for _ in [0:20] do
          idx.store.closeIdle (maxIdleMs := 0)
          IO.sleep 1
    let found ←
      onTasks 8 fun k => do
        let mut n := 0
        for j in [0:16] do
          let some ident := idents[(k * 16 + j) % idents.size]?
            | continue
          n :=
            n + (← uncancelled <| idx.withSession
              (onError := fun _ _ => pure ())
              fun s =>
                return (← s.references ident (includeDefinition := true) (limit := 100000)
                  (keep := fun _ => pure true)).locations.size)
        return n
    IO.ofExcept (← IO.wait closer)
    IO.println s!"sessions on 8 tasks: {decide (found.sum > 0)}"

    -- Statements on one connection, prepared, run and dropped on several tasks.
    let db ← Connection.open base (readOnly := true) (immutable := true)
    let counts ←
      onTasks 8 fun k => do
        let mut rows := 0
        for _ in [0:16] do
          let st ← db.prepare "SELECT count(*) FROM ref WHERE module_id = ?"
          rows :=
            rows + ((← st.firstRow? #[.int (Int64.ofNat (k % 3 + 1))] (·.columnInt64 0)).getD
              0).toNatClampNeg
        return rows
    IO.println s!"statements on 8 tasks: {decide (counts.sum > 0)}"

    -- An interrupt from another thread stops a long query.
    let mem ← Connection.openMemory
    let long ←
      IO.asTask (prio := .dedicated) do
        mem.queryInt64? "WITH RECURSIVE c(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM c) \
          SELECT count(*) FROM c"
    while !(← IO.hasFinished long) do
      mem.interrupt
      IO.sleep 1
    let stopped :=
      match ← IO.wait long with
      | .error e => isErrorCode e ResultCode.interrupt
      | .ok _ => false
    IO.println s!"interrupt from another thread: {stopped}"

    -- Later calls of `setTempDirectory` while sorts write temporary files have no effect.
    let sorter ←
      IO.asTask (prio := .dedicated) do
        let s ← Connection.openMemory
        -- A small cache makes the sorter spill to temporary files.
        s.exec "PRAGMA cache_size = 8; PRAGMA temp_store = FILE"
        let st ←
          s.prepare "WITH RECURSIVE c(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM c \
            WHERE x < 40000) SELECT x FROM c ORDER BY randomblob(64)"
        let mut total := 0
        for _ in [0:4] do
          while ← st.step do
            total := total + 1
          st.reset
        return total
    let mut flips := 0
    while !(← IO.hasFinished sorter) do
      setTempDirectory (if flips % 2 == 0 then tmpA else tmpB).toString
      flips := flips + 1
      IO.sleep 1
    let sorted ← IO.ofExcept (← IO.wait sorter)
    IO.println s!"temporary directory during sorts: {sorted == 160000}"
