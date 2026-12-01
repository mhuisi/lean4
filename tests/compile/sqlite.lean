import Lean.Data.SQLite

/-!
Tests the SQLite binding in `Lean.Data.SQLite`, compiled and in the interpreter: values and types,
errors with result codes, files with special characters in their path, read-only and immutable
opens, transactions, batch reads, FTS5, and the safety settings of each connection.
-/

open Lean SQLite

def check (msg : String) (b : Bool) : IO Unit := do
  unless b do
    throw <| .userError s!"check failed: {msg}"

def expectError (msg : String) (code : UInt32) (act : IO Unit) : IO Unit := do
  try
    act
    throw <| .userError s!"expected an error: {msg}"
  catch e =>
    match errorCode? e with
    | some c =>
      check s!"{msg}: code {c} instead of {code}" (c == code)
      IO.println s!"{msg}: error {c}"
    | none => throw e

def values : IO Unit := do
  let db ← Connection.openMemory
  db.exec "CREATE TABLE t (i INTEGER, f REAL, s TEXT, b BLOB, n INTEGER)"
  let ins ← db.prepare "INSERT INTO t VALUES (?, ?, ?, ?, ?)" (persistent := true)
  ins.run #[.int (-5), .float 2.5, "héllo", .blob ⟨#[0, 1, 255]⟩, .null]
  ins.run #[Value.ofNat (2 ^ 40), .float 0.0, "", .blob ⟨#[]⟩, .int 7]
  check "rowid" ((← db.lastInsertRowid) == 2)
  let sel ← db.prepare "SELECT i, f, s, b, n FROM t ORDER BY rowid"
  check "column count" ((← sel.columnCount) == 5)
  let mut rows := #[]
  while ← sel.step do
    rows :=
      rows.push (
        ← sel.columnInt64 0,
        ← sel.columnFloat 1,
        ← sel.columnText 2,
        (← sel.columnBlob 3).toList,
        ← sel.columnInt64? 4,
        ← sel.columnType 4
      )
  sel.reset
  IO.println (repr rows)
  -- invalid UTF-8 in a text value becomes a replacement character
  let bad ← db.prepare "SELECT CAST(x'ff41' AS TEXT)"
  let s ← bad.firstRow? #[] (·.columnText 0)
  check "invalid UTF-8" (s == some "�A")
  -- batch reads
  db.exec "CREATE TABLE nums (a INTEGER, b INTEGER)"
  let insertNum ← db.prepare "INSERT INTO nums VALUES (?, ?)"
  for i in [0:100] do
    insertNum.run #[Value.ofNat i, .int (-(Int64.ofNat i))]
  let selectNums ← db.prepare "SELECT a, b FROM nums ORDER BY a"
  let chunk1 ← selectNums.stepInt64Rows 2 64
  let chunk2 ← selectNums.stepInt64Rows 2 64
  selectNums.reset
  -- a short batch means that the statement is done
  check "batch sizes" (chunk1.size == 64 * 16 && chunk2.size == 36 * 16)
  -- little-endian: row 1 of chunk 2 is (65, -65)
  check "batch value" (chunk2[16]! == 65 && chunk2[24]! == 0xbf && chunk2[31]! == 0xff)
  IO.println "values ok"

def errors : IO Unit := do
  let db ← Connection.openMemory
  expectError "syntax" ResultCode.error (db.exec "SELEC 1")
  db.exec "CREATE TABLE u (k TEXT PRIMARY KEY)"
  db.run "INSERT INTO u VALUES ('a')"
  expectError "constraint" ResultCode.constraint (db.run "INSERT INTO u VALUES ('a')")
  check "error code of the connection" ((← db.errorCode) == ResultCode.constraint)
  -- views and triggers are off, so files cannot run code of their own
  db.exec "CREATE VIEW v AS SELECT 1"
  expectError "view" ResultCode.error (db.run "SELECT * FROM v")
  -- a failed transaction rolls back
  try
    db.withImmediateTransaction do
      db.run "INSERT INTO u VALUES ('b')"
      throw <| .userError "abort"
  catch _ =>
    pure ()
  check "rollback" ((← db.queryInt64? "SELECT count(*) FROM u") == some 1)
  check "autocommit" (← db.isAutocommit)
  -- a statement keeps its connection alive
  let stmt ←
    (do
        let db2 ← Connection.openMemory
        db2.prepare "SELECT 42"
      : IO Statement)
  check "statement outlives connection" ((← stmt.firstRow? #[] (·.columnInt64 0)) == some 42)
  db.close
  expectError "closed" 21 (db.exec "SELECT 1")
  IO.println "errors ok"

def files : IO Unit := do
  IO.FS.withTempDir fun dir => do
    setTempDirectory dir.toString
    -- Characters that a URI must escape, and a non-ASCII one. Windows forbids `?` in file names.
    let name := if System.Platform.isWindows then "a b#c%d&e=f+ä.db" else "a b?c#d%e&f=g+ä.db"
    let path := dir / name
    let db ← Connection.open path
    db.exec "PRAGMA journal_mode = DELETE"
    db.exec "CREATE TABLE t (x INTEGER)"
    db.withImmediateTransaction do
      for i in [0:10] do
        db.run "INSERT INTO t VALUES (?)" #[Value.ofNat i]
    db.close
    check "file exists" (← path.pathExists)
    let ro ← Connection.open path (readOnly := true) (immutable := true)
    check "read back" ((← ro.queryInt64? "SELECT sum(x) FROM t") == some 45)
    expectError "read-only" 8 (ro.run "INSERT INTO t VALUES (1)")
    -- a file that is not a database
    let junk := dir / "junk.db"
    IO.FS.writeFile junk (String.ofList (List.replicate 4096 'x'))
    let j ← Connection.open junk (readOnly := true) (immutable := true)
    try
      discard <| j.queryInt64? "SELECT count(*) FROM sqlite_schema"
      throw <| .userError "expected an error for a file that is not a database"
    catch e =>
      check "not a database" (isCorruptionError e)
    expectError "missing file" ResultCode.cantOpen
      (discard <| Connection.open (dir / "missing.db") (readOnly := true))
    -- a relative path resolves against the current directory
    let cwd ← IO.currentDir
    IO.Process.setCurrentDir dir
    try
      let rel ← Connection.open name (readOnly := true) (immutable := true)
      check "relative path" ((← rel.queryInt64? "SELECT sum(x) FROM t") == some 45)
    finally
      IO.Process.setCurrentDir cwd
  IO.println "files ok"

def fts5 : IO Unit := do
  let db ← Connection.openMemory
  db.exec "CREATE VIRTUAL TABLE s USING fts5 (name, tokenize = 'trigram', detail = 'none', \
    content = '', contentless_delete = 1)"
  let ins ← db.prepare "INSERT INTO s (rowid, name) VALUES (?, ?)"
  ins.run #[.int 3, "Finset.sum_comm"]
  ins.run #[.int 1, "mul_comm"]
  ins.run #[.int 2, "Nat.add_comm"]
  let q ← db.prepare "SELECT rowid FROM s WHERE s MATCH ? ORDER BY rowid"
  let mut ids := #[]
  q.bindText 1 "\"omm\""
  while ← q.step do
    ids := ids.push (← q.columnInt64 0)
  q.reset
  check "fts5 match" (ids == #[1, 2, 3])
  db.run "DELETE FROM s WHERE rowid = 2"
  ids := #[]
  while ← q.step do
    ids := ids.push (← q.columnInt64 0)
  q.reset
  check "fts5 delete" (ids == #[1, 3])
  IO.println "fts5 ok"

def showFloat (f : Float) : String :=
  if f.isNaN then
    "nan"
  else if f == 0 && 1 / f < 0 then
    "-0"
  else
    toString f

/-- Edge values, reads of other types and of missing columns, limits, and misuse of the API. -/
def edges : IO Unit := do
  let db ← Connection.openMemory
  db.exec "CREATE TABLE e (i INTEGER, f REAL, s TEXT, b BLOB)"
  let ins ← db.prepare "INSERT INTO e VALUES (?, ?, ?, ?)"
  let big : ByteArray := ⟨Array.replicate 1000000 7⟩
  ins.run #[.int Int64.minValue, .float (-0.0), "a\x00b", .blob big]
  ins.run #[.int Int64.maxValue, .float (1 / 0), "12abc", .blob .empty]
  ins.run #[Value.ofNat (2 ^ 64 + 3), .float (-1 / 0), "", .null]
  ins.run #[.int 0, .float (0 / 0), "x", .null]
  let sel ← db.prepare "SELECT i, f, s, b, typeof(f) FROM e ORDER BY rowid"
  while ← sel.step do
    let s ← sel.columnText 2
    IO.println s!"edge row: {← sel.columnInt64 0}, {showFloat (← sel.columnFloat 1)}, \
      {s.utf8ByteSize} bytes {repr s}, blob {(← sel.columnBlob 3).size} bytes, {← sel.columnText 4}"
    -- Reads of another type convert, and reads of a missing column give an empty value.
    IO.println s!"  as other types: {← sel.columnInt64 2}, {showFloat (← sel.columnFloat 2)}, \
      {repr (← sel.columnText 0)}; missing column: {← sel.columnInt64 99}, \
      {repr (← sel.columnText 99)}, {(← sel.columnBlob 99).size}"
  -- A limit on the size of values applies to queries and to bound parameters.
  let previous ← db.setLimit Limit.length 1000
  check "previous limit" (previous > 1000)
  expectError "too big result" ResultCode.tooBig (db.exec "SELECT zeroblob(2000)")
  expectError "too big parameter" ResultCode.tooBig
    (ins.run #[.int 1, .float 1, "", .blob ⟨Array.replicate 2000 0⟩])
  -- A statement keeps working after `close`, because `sqlite3_close_v2` waits for its statements.
  let db2 ← Connection.openMemory
  let st ← db2.prepare "SELECT 1"
  db2.close
  let r : String ←
    try
      pure s!"result {← st.step}"
    catch e =>
      pure s!"error {errorCode? e}"
  IO.println s!"statement of a closed connection: {r}"
  -- Only the first call sets the temporary directory, so later calls have no effect.
  IO.FS.withTempDir fun dir => do
    setTempDirectory dir.toString
    setTempDirectory dir.toString
  -- An error of a statement names its SQL text.
  db.exec "CREATE TABLE u2 (k TEXT PRIMARY KEY)"
  let dup ← db.prepare "INSERT INTO u2 VALUES (?)"
  dup.run #["a"]
  let msg : String ←
    try
      dup.run #["a"]
      pure ""
    catch e =>
      pure (toString e)
  check "SQL text in the error" ((msg.splitOn "(in: INSERT INTO u2 VALUES (?))").length > 1)
  check "read-only statements" ((← (← db.prepare "SELECT 1").isReadOnly) && !(← dup.isReadOnly))
  -- A typed row reads consecutive columns, and `NULL` gives `none`.
  let r ← db.prepare "SELECT 1, 'x', NULL, 2.5, 7"
  discard <| r.step
  let row ← r.row (Int64 × String × Option Nat × Float)
  let last ← r.row Nat (first := 4)
  check "typed row" (row == (1, "x", none, 2.5) && last == 7)
  IO.println "edges ok"

def main : IO Unit := do
  values
  errors
  files
  fts5
  edges
