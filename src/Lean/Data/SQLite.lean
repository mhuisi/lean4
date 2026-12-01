/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Init.System.IO
public import Init.Data.ByteArray.Basic
public import Init.Data.SInt.Basic
public import Init.Data.Float
public import Init.While
import Init.Data.Range
import Init.Data.String.Basic
import Init.Data.String.Csimp
import Init.System.Uri
import Init.Data.ToString.Macro

public section

/-!
A minimal binding to SQLite, which the language server uses for its reference index.

**Warning:** for a use case that can be security-sensitive, link SQLite separately instead of using
the copy in `Lean`. This copy changes only with Lean releases, so it gets security fixes late, and
its version, its build options and this binding serve the reference index. A separate copy does not
clash with this one, because this one has internal linkage. Do not open the same database file with
both copies in one process: on Unix, the file locks of SQLite do not work across two copies.

The C side (`src/library/sqlite.c`) includes the SQLite amalgamation with internal linkage, in
serialized threading mode. Connections and statements are external objects that close and finalize
themselves when the last reference goes away. A statement keeps its connection alive.

Errors are `IO.Error.otherError code message`, where `code` is the extended SQLite result code.
-/

namespace Lean.SQLite

-- Primary SQLite result codes. The extended codes keep these values in their lowest byte.
namespace ResultCode
/-- `SQLITE_ERROR` -/
def error : UInt32 := 1
/-- `SQLITE_BUSY` -/
def busy : UInt32 := 5
/-- `SQLITE_LOCKED` -/
def locked : UInt32 := 6
/-- `SQLITE_INTERRUPT` -/
def interrupt : UInt32 := 9
/-- `SQLITE_IOERR` -/
def ioErr : UInt32 := 10
/-- `SQLITE_CORRUPT` -/
def corrupt : UInt32 := 11
/-- `SQLITE_TOOBIG`: a string, a blob or a row is larger than `Limit.length`. -/
def tooBig : UInt32 := 18
/-- `SQLITE_FULL` -/
def full : UInt32 := 13
/-- `SQLITE_CANTOPEN` -/
def cantOpen : UInt32 := 14
/-- `SQLITE_CONSTRAINT` -/
def constraint : UInt32 := 19
/-- `SQLITE_NOTADB` -/
def notADb : UInt32 := 26
end ResultCode

/-- The primary SQLite result code of `e`, if `e` comes from this binding. -/
def errorCode? : IO.Error → Option UInt32
  | .otherError code _ => some (code &&& 0xff)
  | _ => none

/-- Whether `e` is an SQLite error with the primary result code `code`. -/
def isErrorCode (e : IO.Error) (code : UInt32) : Bool := errorCode? e == some code

/-- Whether `e` means that the file is damaged or is not an SQLite file. -/
def isCorruptionError (e : IO.Error) : Bool :=
  isErrorCode e ResultCode.corrupt || isErrorCode e ResultCode.notADb

opaque ConnectionImpl : NonemptyType.{0}

/-- A connection to an SQLite database. It closes when the last reference goes away. -/
def Connection : Type := ConnectionImpl.type

instance : Nonempty Connection := ConnectionImpl.property

opaque StatementImpl : NonemptyType.{0}

/-- A prepared statement. It is finalized when the last reference goes away. -/
def Statement : Type := StatementImpl.type

instance : Nonempty Statement := StatementImpl.property

namespace OpenFlags
/-- `SQLITE_OPEN_READONLY` -/
def readOnly : UInt32 := 0x1
/-- `SQLITE_OPEN_READWRITE` -/
def readWrite : UInt32 := 0x2
/-- `SQLITE_OPEN_CREATE` -/
def create : UInt32 := 0x4
end OpenFlags

/--
Opens the database at `uri` with the SQLite flags `flags`. `uri` is a file name or a `file:` URI.
All connections use serialized threading mode, defensive mode, `trusted_schema = OFF`, and no
views or triggers.
-/
@[extern "lean_sqlite_open"]
opaque Connection.openRaw (uri : @& String) (flags : UInt32) : IO Connection

/--
Sets the directory of SQLite's temporary files for this process, for example the files of the
sorter that builds an index. Without it, SQLite uses `SQLITE_TMPDIR`, `TMPDIR` or `/var/tmp`, which
can be a tmpfs. Only the first call has an effect, because SQLite reads the directory without a lock
when it creates some temporary files. Make this call before other threads use SQLite.
-/
@[extern "lean_sqlite_set_temp_directory"]
opaque setTempDirectory (dir : @& String) : IO Unit

/--
Closes `db` at once. Statements of `db` that still exist keep it open until they are finalized,
and other uses of `db` fail.
-/
@[extern "lean_sqlite_close"]
opaque Connection.close (db : @& Connection) : IO Unit

/-- Runs all SQL statements in `sql`. -/
@[extern "lean_sqlite_exec"]
opaque Connection.exec (db : @& Connection) (sql : @& String) : IO Unit

/--
Prepares the first statement in `sql`. Set `persistent` for statements that a caller keeps for
many uses.
-/
@[extern "lean_sqlite_prepare"]
opaque Connection.prepare (db : @& Connection) (sql : @& String) (persistent : Bool := false)
  : IO Statement

/-- Sets the time that a statement waits for a lock that another connection holds. -/
@[extern "lean_sqlite_busy_timeout"]
opaque Connection.setBusyTimeout (db : @& Connection) (ms : UInt32) : IO Unit

-- Identifiers of the run-time limits of a connection (`sqlite3_limit`).
namespace Limit
/-- `SQLITE_LIMIT_LENGTH`: the maximum size of a string, a blob or a row, in bytes. -/
def length : UInt32 := 0
end Limit

/--
Sets the run-time limit `id` of `db` (see `Limit`) to `value`, which must be below `2 ^ 31`, and
returns the previous value. SQLite lowers a value above its compile-time maximum.
-/
@[extern "lean_sqlite_limit"]
opaque Connection.setLimit (db : @& Connection) (id : UInt32) (value : UInt32) : BaseIO UInt32

/-- Stops the running statements of `db` with an `SQLITE_INTERRUPT` error. Safe on any thread. -/
@[extern "lean_sqlite_interrupt"]
opaque Connection.interrupt (db : @& Connection) : BaseIO Unit

/--
The primary result code of the last call on `db`. It is only defined right after a call that failed.
-/
@[extern "lean_sqlite_error_code"]
opaque Connection.errorCode (db : @& Connection) : BaseIO UInt32

/-- The number of rows that the last `INSERT`, `UPDATE` or `DELETE` changed. -/
@[extern "lean_sqlite_changes"]
opaque Connection.changes (db : @& Connection) : BaseIO UInt64

/-- The row id of the last successful `INSERT`. -/
@[extern "lean_sqlite_last_insert_rowid"]
opaque Connection.lastInsertRowid (db : @& Connection) : BaseIO Int64

/-- Whether `db` is outside of an explicit transaction. -/
@[extern "lean_sqlite_get_autocommit"]
opaque Connection.isAutocommit (db : @& Connection) : BaseIO Bool

/-- Binds the 1-based parameter `idx` to `v`. -/
@[extern "lean_sqlite_bind_int64"]
opaque Statement.bindInt64 (stmt : @& Statement) (idx : UInt32) (v : Int64) : IO Unit

/-- Binds the 1-based parameter `idx` to `v`. -/
@[extern "lean_sqlite_bind_double"]
opaque Statement.bindFloat (stmt : @& Statement) (idx : UInt32) (v : Float) : IO Unit

/-- Binds the 1-based parameter `idx` to `v`. -/
@[extern "lean_sqlite_bind_text"]
opaque Statement.bindText (stmt : @& Statement) (idx : UInt32) (v : @& String) : IO Unit

/-- Binds the 1-based parameter `idx` to `v`. -/
@[extern "lean_sqlite_bind_blob"]
opaque Statement.bindBlob (stmt : @& Statement) (idx : UInt32) (v : @& ByteArray) : IO Unit

/-- Binds the 1-based parameter `idx` to `NULL`. -/
@[extern "lean_sqlite_bind_null"]
opaque Statement.bindNull (stmt : @& Statement) (idx : UInt32) : IO Unit

/-- Sets all parameters to `NULL`. -/
@[extern "lean_sqlite_clear_bindings"]
opaque Statement.clearBindings (stmt : @& Statement) : BaseIO Unit

/-- Whether `stmt` does not change the database (`sqlite3_stmt_readonly`). -/
@[extern "lean_sqlite_stmt_readonly"]
opaque Statement.isReadOnly (stmt : @& Statement) : BaseIO Bool

/--
Runs `stmt` to its next row. Returns `true` if a row is available, and `false` if `stmt` is done.
After an error, the statement is reset.
-/
@[extern "lean_sqlite_step"]
opaque Statement.step (stmt : @& Statement) : IO Bool

/-- Resets `stmt` for another run. Keeps the bindings. -/
@[extern "lean_sqlite_reset"]
opaque Statement.reset (stmt : @& Statement) : BaseIO Unit

/-- The number of columns in the result of `stmt`. -/
@[extern "lean_sqlite_column_count"]
opaque Statement.columnCount (stmt : @& Statement) : BaseIO UInt32

@[extern "lean_sqlite_column_type"]
private opaque Statement.columnTypeRaw (stmt : @& Statement) (idx : UInt32) : BaseIO UInt8

/-- The value of the 0-based column `idx` of the current row. -/
@[extern "lean_sqlite_column_int64"]
opaque Statement.columnInt64 (stmt : @& Statement) (idx : UInt32) : BaseIO Int64

/-- The value of the 0-based column `idx` of the current row. -/
@[extern "lean_sqlite_column_double"]
opaque Statement.columnFloat (stmt : @& Statement) (idx : UInt32) : BaseIO Float

/--
The value of the 0-based column `idx` of the current row. Invalid UTF-8 becomes replacement
characters.
-/
@[extern "lean_sqlite_column_text"]
opaque Statement.columnText (stmt : @& Statement) (idx : UInt32) : BaseIO String

/-- The value of the 0-based column `idx` of the current row. -/
@[extern "lean_sqlite_column_blob"]
opaque Statement.columnBlob (stmt : @& Statement) (idx : UInt32) : BaseIO ByteArray

/--
Runs `stmt` for up to `maxRows` rows and reads the first `ncols` columns of each row as 64-bit
integers into one byte array: little-endian, row by row. The result is shorter if `stmt` is done
earlier. This reads many rows in one call.
-/
@[extern "lean_sqlite_step_int64_rows"]
opaque Statement.stepInt64Rows (stmt : @& Statement) (ncols : UInt32) (maxRows : UInt32)
  : IO ByteArray

/-- The storage class of a column value. -/
inductive ColumnType where
  | integer
  | float
  | text
  | blob
  | null
deriving Inhabited, BEq, Repr

/-- The storage class of the 0-based column `idx` of the current row. -/
def Statement.columnType (stmt : Statement) (idx : UInt32) : BaseIO ColumnType := do
  match ← stmt.columnTypeRaw idx with
  | 1 => return .integer
  | 2 => return .float
  | 3 => return .text
  | 4 => return .blob
  | _ => return .null

/-- Whether the 0-based column `idx` of the current row is `NULL`. -/
def Statement.columnIsNull (stmt : Statement) (idx : UInt32) : BaseIO Bool := do
  return (← stmt.columnTypeRaw idx) == 5

/-- The value of the 0-based column `idx` of the current row, or `none` if it is `NULL`. -/
def Statement.columnInt64? (stmt : Statement) (idx : UInt32) : BaseIO (Option Int64) := do
  if ← stmt.columnIsNull idx then
    return none
  return some (← stmt.columnInt64 idx)

/-- The value of the 0-based column `idx` of the current row, or `none` if it is `NULL`. -/
def Statement.columnText? (stmt : Statement) (idx : UInt32) : BaseIO (Option String) := do
  if ← stmt.columnIsNull idx then
    return none
  return some (← stmt.columnText idx)

/-- The value of the 0-based column `idx` as a natural number. Negative values give `0`. -/
def Statement.columnNat (stmt : Statement) (idx : UInt32) : BaseIO Nat := do
  return (← stmt.columnInt64 idx).toNatClampNeg

/-- The value of the 0-based column `idx` as a `Bool`: `false` for `0` and `NULL`. -/
def Statement.columnBool (stmt : Statement) (idx : UInt32) : BaseIO Bool := do
  return (← stmt.columnInt64 idx) != 0

/-- Types whose values one column of a row holds. -/
class ResultColumn (α : Type) where
  /-- Reads the value of the 0-based column `idx` of the current row. -/
  read : Statement → UInt32 → BaseIO α

instance : ResultColumn Int64 := ⟨Statement.columnInt64⟩
instance : ResultColumn Nat := ⟨Statement.columnNat⟩
instance : ResultColumn Bool := ⟨Statement.columnBool⟩
instance : ResultColumn Float := ⟨Statement.columnFloat⟩
instance : ResultColumn String := ⟨Statement.columnText⟩
instance : ResultColumn ByteArray := ⟨Statement.columnBlob⟩

/-- `NULL` gives `none`. -/
instance [ResultColumn α] : ResultColumn (Option α) where
  read stmt idx := do
    if ← stmt.columnIsNull idx then
      return none
    return some (← ResultColumn.read stmt idx)

/--
Types whose values consecutive columns of a row hold. A pair reads its components from left to
right, so a tuple reads one column after the other, and a structure can give its own instance.
-/
class Row (α : Type) where
  /-- The number of columns. -/
  width : Nat
  /-- Reads the value from the columns that start at the 0-based column `idx` of the current row. -/
  read : Statement → UInt32 → BaseIO α

instance (priority := low) [ResultColumn α] : Row α := ⟨1, ResultColumn.read⟩

instance [Row α] [Row β] : Row (α × β) where
  width := Row.width α + Row.width β
  read stmt idx := do
    let a ← Row.read stmt idx
    let b ← Row.read stmt (idx + (Row.width α).toUInt32)
    return (a, b)

/-- Reads the current row of `stmt` as an `α`, from the 0-based column `first` on. -/
@[inline]
def Statement.row (stmt : Statement) (α : Type) [Row α] (first : UInt32 := 0) : BaseIO α :=
  Row.read stmt first

/-- A value for a statement parameter. -/
inductive Value where
  | null
  | int (v : Int64)
  | float (v : Float)
  | text (v : String)
  | blob (v : ByteArray)
deriving Inhabited

instance : Coe String Value := ⟨.text⟩
instance : Coe Int64 Value := ⟨.int⟩

/-- Converts `n` to an SQLite integer. Values beyond the range of `Int64` wrap around. -/
def Value.ofNat (n : Nat) : Value := .int (Int64.ofNat n)

/-- Converts `b` to the SQLite integer `0` or `1`. -/
def Value.ofBool (b : Bool) : Value := .int (if b then 1 else 0)

/-- Converts `o` to `NULL` for `none`. -/
def Value.ofOption (f : α → Value) : Option α → Value
  | none => .null
  | some a => f a

/-- Binds the 1-based parameter `idx` to `v`. -/
def Statement.bind (stmt : Statement) (idx : UInt32) : Value → IO Unit
  | .null => stmt.bindNull idx
  | .int v => stmt.bindInt64 idx v
  | .float v => stmt.bindFloat idx v
  | .text v => stmt.bindText idx v
  | .blob v => stmt.bindBlob idx v

/-- Binds the parameters `1` to `vs.size` to `vs`. -/
def Statement.bindAll (stmt : Statement) (vs : Array Value) : IO Unit := do
  for h : i in [0:vs.size] do
    stmt.bind (i + 1).toUInt32 vs[i]

/-- Resets `stmt`, binds `vs`, and runs it to the end. Resets `stmt` again afterwards. -/
def Statement.run (stmt : Statement) (vs : Array Value := #[]) : IO Unit := do
  stmt.reset
  stmt.bindAll vs
  try
    while ← stmt.step do
      pure ()
  finally
    stmt.reset

/-- Resets `stmt`, binds `vs`, and calls `f` for each row. Resets `stmt` again afterwards. -/
@[specialize]
def Statement.forEachRow (stmt : Statement) (vs : Array Value) (f : Statement → IO Unit)
    : IO Unit := do
  stmt.reset
  stmt.bindAll vs
  try
    while ← stmt.step do
      f stmt
  finally
    stmt.reset

/--
Resets `stmt`, binds `vs`, and calls `f` on the first row if there is one. Resets `stmt` again
afterwards.
-/
@[specialize]
def Statement.firstRow? (stmt : Statement) (vs : Array Value) (f : Statement → IO α)
    : IO (Option α) := do
  stmt.reset
  stmt.bindAll vs
  try
    if ← stmt.step then
      return some (← f stmt)
    return none
  finally
    stmt.reset

/--
Builds a `file:` URI for `path`, with the query parameters `params`, for example
`[("immutable", "1")]`. SQLite interprets it because all connections open with `SQLITE_OPEN_URI`.
A relative `path` is resolved against the current directory, because a `file:` URI from
`System.Uri.pathToUri` is always absolute.
-/
def fileUri (path : System.FilePath) (params : List (String × String) := []) : IO String := do
  let path ← if path.isAbsolute then pure path else (· / path) <$> IO.currentDir
  let uri := System.Uri.pathToUri path
  let query := params.map fun (k, v) => s!"{k}={v}"
  return if query.isEmpty then uri else uri ++ "?" ++ "&".intercalate query

/--
Opens the database file at `path`. With `immutable`, SQLite takes no locks and ignores `-wal` files,
which is only correct for files that never change.
-/
def Connection.open
    (path : System.FilePath) (readOnly := false) (create := !readOnly) (immutable := false)
    : IO Connection := do
  let flags :=
    (if readOnly then OpenFlags.readOnly else OpenFlags.readWrite)
      ||| (if create && !readOnly then OpenFlags.create else 0)
  let params := if immutable then [("immutable", "1")] else []
  Connection.openRaw (← fileUri path params) flags

/-- Opens a private in-memory database. -/
def Connection.openMemory : IO Connection :=
  Connection.openRaw ":memory:" (OpenFlags.readWrite ||| OpenFlags.create)

/-- Prepares `sql`, binds `vs` and runs it to the end. -/
def Connection.run (db : Connection) (sql : String) (vs : Array Value := #[]) : IO Unit := do
  let stmt ← db.prepare sql
  stmt.run vs

/-- Runs a query that returns one integer, for example a `PRAGMA`. -/
def Connection.queryInt64? (db : Connection) (sql : String) (vs : Array Value := #[])
    : IO (Option Int64) := do
  let stmt ← db.prepare sql
  stmt.firstRow? vs (·.columnInt64 0)

/--
Runs `act` in a transaction that starts with `BEGIN IMMEDIATE`. Commits if `act` succeeds and
rolls back otherwise.
-/
@[specialize]
def Connection.withImmediateTransaction (db : Connection) (act : IO α) : IO α := do
  db.exec "BEGIN IMMEDIATE"
  try
    let r ← act
    db.exec "COMMIT"
    return r
  catch e =>
    -- Also after a failed `COMMIT`, which leaves the transaction open.
    if !(← db.isAutocommit) then
      try db.exec "ROLLBACK" catch _ => pure ()
    throw e

/-- Runs `act` in a read transaction, so that all its reads see one state of the file. -/
@[specialize]
def Connection.withReadTransaction (db : Connection) (act : IO α) : IO α := do
  db.exec "BEGIN"
  try
    act
  finally
    try db.exec "COMMIT" catch _ => pure ()

end Lean.SQLite
