/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Data.SQLite
public import Std.Data.TreeMap.Basic
public import Init.Data.String.Compare
import Init.Data.ToString.Macro
import Init.While

/-!
# Storage basics

Small helpers for the SQLite storage of the language server: file stats that show whether a file
was replaced, maps with file paths as keys, the result codes that mean a damaged database, the
deletion of a database with its side files, and statements that must not write.
-/

namespace Lean.Server.Storage
open Lean.SQLite

/-- The stat of a file, to find out if it was replaced or changed in place. -/
public structure FileStat where
  fileId : UInt64
  modified : IO.FS.SystemTime
  size : UInt64
deriving Inhabited, BEq, Repr

/-- The stat of the file at `path`, or `none` if it cannot be read. -/
public def FileStat.of? (path : System.FilePath) : BaseIO (Option FileStat) := do
  return (← path.metadata.toBaseIO).toOption.map fun m => {
    fileId := m.fileId
    modified := m.modified
    size := m.byteSize
  }

/-- The modification time in nanoseconds since the Unix epoch. -/
public def FileStat.mtimeNsTotal (s : FileStat) : Int :=
  s.modified.sec * 1000000000 + s.modified.nsec.toNat

/-- The columns of the stat in a table: file id, modification time in nanoseconds and size. -/
public def FileStat.columns (s : FileStat) : Array Value :=
  #[.int s.fileId.toInt64, .int (Int64.ofInt s.mtimeNsTotal), .int s.size.toInt64]

/-- A stat from its columns in a table (`FileStat.columns`). -/
public def FileStat.ofColumns (fileId mtimeNs size : Int64) : FileStat := {
  fileId := fileId.toUInt64
  modified := {
    sec := mtimeNs.toInt / 1000000000
    nsec := (mtimeNs.toInt % 1000000000).toNat.toUInt32
  }
  size := size.toUInt64
}

/-- A map with file paths as keys. -/
public abbrev PathMap (Value : Type) := Std.TreeMap System.FilePath Value (compareOn (·.toString))

/--
Whether the result code `code` means that a database file is damaged or cannot be read. A value
above the length limit of the connection (`SQLITE_TOOBIG`) counts as damage: readers lower that
limit for files that they do not trust.
-/
public def isDamageCode (code : UInt32) : Bool :=
  code == ResultCode.corrupt || code == ResultCode.notADb || code == ResultCode.ioErr
    || code == ResultCode.tooBig

/-- Deletes the file at `path` if it exists. -/
public def removeFileIfExists (path : System.FilePath) : IO Unit := do
  try
    IO.FS.removeFile path
  catch
    | .noFileOrDirectory .. => pure ()
    | e => throw e

/-- Runs `stmt` with `values` and collects `f` of each row. Resets `stmt` before and after. -/
public def collectRows
    {Result : Type} (stmt : Statement) (values : Array Value) (f : Statement → IO Result)
    : IO (Array Result) := do
  let mut result := #[]
  stmt.reset
  stmt.bindAll values
  try
    while ← stmt.step do
      result := result.push (← f stmt)
  finally
    stmt.reset
  return result

/--
Deletes the files of the SQLite database at `path`: the database, its WAL and its shared memory.
-/
public def removeDatabase (path : System.FilePath) : IO Unit := do
  removeFileIfExists path
  removeFileIfExists (path.toString ++ "-wal")
  removeFileIfExists (path.toString ++ "-shm")

/--
Prepares the persistent statement `sql` on `db` and checks that it does not change the database. A
reader that also opens databases for writing uses it, so that a statement that writes fails at
once.
-/
public def prepareReadOnly (db : Connection) (sql : String) : IO Statement := do
  let stmt ← db.prepare sql (persistent := true)
  if !(← stmt.isReadOnly) then
    throw <| .userError s!"a statement of a reader changes the database: {sql}"
  return stmt

/-- Reads the little-endian 64-bit integer at `pos` of a result of `Statement.stepInt64Rows`. -/
public def int64At (b : ByteArray) (pos : Nat) : Int64 :=
  let byte (i : Nat) : UInt64 := b[pos + i]!.toUInt64 <<< (8 * i).toUInt64
  (byte 0 ||| byte 1 ||| byte 2 ||| byte 3 ||| byte 4 ||| byte 5 ||| byte 6 ||| byte 7).toInt64

end Lean.Server.Storage
