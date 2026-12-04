/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.Storage.Basic
import Init.Data.ToString.Macro
import Init.While

/-!
# Intern tables

An intern table stores each string once and gives it an integer id, so that other tables refer to
the string by its id. The table has this form:

```
CREATE TABLE <table> (id INTEGER PRIMARY KEY, value TEXT NOT NULL UNIQUE)
```

Rewrites of the rows that use the ids leave entries that no row uses any more.
`InternTable.sweep` removes them: it reads each column that holds ids once, marks the ids in a
bitmap, and deletes the entries without a mark.
-/

namespace Lean.Server.Storage
open Lean.SQLite

/-- A column of a table that holds ids of an intern table. -/
public structure IdColumn where
  table : String
  column : String

/--
An intern table of a database. Not for concurrent use: it holds prepared statements. It keeps no
cache: an owner that caches ids decides how long they stay valid.
-/
public structure InternTable where
  db : Connection
  /-- The name of the table. -/
  table : String
  selectId : Statement
  insert : Statement

namespace InternTable

/-- The intern table `table` of `db`. The table must exist. -/
public def new (db : Connection) (table : String) : IO InternTable := do
  return {
    db
    table
    selectId := ← db.prepare s!"SELECT id FROM {table} WHERE value = ?" (persistent := true)
    insert := ← db.prepare s!"INSERT INTO {table} (value) VALUES (?)" (persistent := true)
  }

/-- The id of `s`, if the table holds it. -/
public def id? (t : InternTable) (s : String) : IO (Option Int64) :=
  t.selectId.firstRow? #[.text s] (·.columnInt64 0)

/-- The id of `s`. Adds `s` if the table does not hold it. -/
public def id (t : InternTable) (s : String) : IO Int64 := do
  if let some id ← t.id? s then
    return id
  t.insert.run #[.text s]
  t.db.lastInsertRowid

/--
Deletes the entries whose id none of the columns `refs` holds. `refs` must list every column that
holds ids of the table: the sweep deletes an entry that only other columns use.

The sweep has two phases:
- The mark phase reads each column of `refs` once and marks the ids that it finds in a bitmap. It
  needs no index on the columns. The bitmap has one bit for each id up to the largest id, for
  example 125 KB for one million ids.
- The sweep phase reads the ids of the table and deletes the entries without a mark.

The caller runs the sweep in a write transaction. Otherwise, a write between the two phases can add
a row that uses an entry without a mark, and the sweep phase then deletes this entry.

Afterwards, ids that a caller cached can belong to deleted entries, so the caller forgets them.
-/
public def sweep (t : InternTable) (refs : Array IdColumn) : IO Unit := do
  -- The table assigns the ids from 1 up. The write transaction prevents new entries, so no entry
  -- gets an id larger than `maxId` during the sweep.
  let maxId := ((← t.db.queryInt64? s!"SELECT max(id) FROM {t.table}").getD 0).toNatClampNeg
  -- Bit `id % 8` of byte `id / 8` marks the id `id`. Only this function holds `marked`, so `set!`
  -- changes it in place.
  let mut marked := ByteArray.mk (Array.replicate (maxId / 8 + 1) 0)
  -- The mark phase.
  for { table, column } in refs do
    let stmt ← t.db.prepare s!"SELECT {column} FROM {table} WHERE {column} IS NOT NULL"
    repeat
      -- Up to 4096 values, each as 8 bytes. A shorter chunk is the last one.
      let chunk ← stmt.stepInt64Rows 1 4096
      let mut i := 0
      while i + 8 ≤ chunk.size do
        let id := (int64At chunk i).toNatClampNeg
        -- A value larger than `maxId` refers to no entry and has no bit. A negative value, which is
        -- no id, becomes 0, and no entry has the id 0.
        if id ≤ maxId then
          marked := marked.set! (id / 8) (marked[id / 8]! ||| (1 <<< (id % 8).toUInt8))
        i := i + 8
      if chunk.size < 4096 * 8 then
        break
    stmt.reset
  -- The sweep phase. It collects the unused ids first and deletes them after `sel` is done, so that
  -- the deletes do not change the table while `sel` reads it.
  let del ← t.db.prepare s!"DELETE FROM {t.table} WHERE id = ?"
  let sel ← t.db.prepare s!"SELECT id FROM {t.table}"
  let mut unused := #[]
  repeat
    let chunk ← sel.stepInt64Rows 1 4096
    let mut i := 0
    while i + 8 ≤ chunk.size do
      let id := (int64At chunk i).toNatClampNeg
      -- The write transaction keeps all ids at most `maxId`. The first condition only keeps the
      -- read of `marked` in bounds.
      if id > maxId || marked[id / 8]! &&& (1 <<< (id % 8).toUInt8) == 0 then
        unused := unused.push id
      i := i + 8
    if chunk.size < 4096 * 8 then
      break
  sel.reset
  for id in unused do
    del.run #[Value.ofNat id]

end InternTable

end Lean.Server.Storage
