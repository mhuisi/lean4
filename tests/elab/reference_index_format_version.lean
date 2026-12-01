import Lean.Server.ReferenceIndex

/-!
Guards the format version of the reference index (`PRAGMA user_version`). It indexes fixed module
artifacts into a new layer and compares a hash of a dump of all tables with the hash recorded for the
current format version. The dump has names instead of ids and sorted rows, so a new order of inserts
is not a change, and it holds rows instead of the file, so a new page layout of SQLite is not a
change either. A change of the schema or of the rules of the indexer changes the hash. It then needs
a new `formatVersion` with a new entry in `knownHashes`, because toolchains with the same version
share base files.
-/

open Lean Server Lsp ReferenceIndex SQLite

/-- The hash of all rows for each format version. -/
def knownHashes : List (Int64 × UInt64) := [(1, 16779889299880310272)]

def loc (sl sc el ec : Nat) (parent? : Option String := none) : RefInfo.Location :=
  .mk ⟨⟨sl, sc⟩, ⟨el, ec⟩⟩ parent?

def mkRefs (l : List (RefIdent × Lsp.RefInfo)) : Lsp.ModuleRefs :=
  l.foldl (init := {}) fun m (k, v) => Std.TreeMap.insert (α := RefIdent) (β := Lsp.RefInfo) m k v

def mkDecls (l : List (String × DeclInfo)) : Decls :=
  l.foldl (init := {}) fun m (k, v) => Std.TreeMap.insert (α := String) (β := DeclInfo) m k v

def decl (line : Nat) : DeclInfo where
  rangeStartPosLine := line
  rangeStartPosCharacter := 0
  rangeEndPosLine := line + 2
  rangeEndPosCharacter := 10
  selectionRangeStartPosLine := line
  selectionRangeStartPosCharacter := 4
  selectionRangeEndPosLine := line
  selectionRangeEndPosCharacter := 7

def artifacts : Array Ilean := #[
  {
    module := `Fixed.A
    directImports := #[{ module := "Init", isPrivate := false, isAll := false, isMeta := false }]
    references :=
      mkRefs [
        (
          .const "Fixed.A" "Fixed.A.foo",
          { definition? := some (loc 1 4 1 7), usages := #[loc 5 2 5 5 "Fixed.A.bar"] }
        ),
        (.const "Fixed.A" "Fixed.A.bar", { definition? := some (loc 4 4 4 7), usages := #[] }),
        (
          .const "Fixed.A" "_private.Fixed.A.0.Fixed.A.secret",
          { definition? := some (loc 8 12 8 18), usages := #[] }
        ),
        (
          .const "Init.Prelude" "Nat",
          {
            definition? := none
            usages := #[loc 1 10 1 13 "Fixed.A.foo", loc 4 10 4 13 "Fixed.A.bar"]
          }
        )
      ]
    decls := mkDecls [("Fixed.A.foo", decl 1), ("Fixed.A.bar", decl 4)]
  },
  {
    module := `Fixed.B
    directImports := #[
      { module := "Fixed.A", isPrivate := true, isAll := false, isMeta := false },
      { module := "Fixed.A", isPrivate := false, isAll := true, isMeta := true }
    ]
    references :=
      mkRefs [
        (
          .const "Fixed.A" "Fixed.A.foo",
          { definition? := none, usages := #[loc 3 8 3 11 "Fixed.B.baz"] }
        ),
        (.const "Fixed.B" "Fixed.B.baz", { definition? := some (loc 3 4 3 7), usages := #[] })
      ]
    decls := mkDecls [("Fixed.B.baz", decl 3)]
  }
]

/-- The rows of `sql`, each as one line of `label` and its values. -/
def rows (db : Connection) (label : String) (sql : String) : IO (Array String) := do
  let stmt ← db.prepare sql
  let n ← stmt.columnCount
  let mut result := #[]
  while ← stmt.step do
    let mut row := label ++ ":"
    for i in [0:n.toNat] do
      let i := i.toUInt32
      let value ←
        match ← stmt.columnType i with
        | .integer => do pure s!"{← stmt.columnInt64 i}"
        | .text => do pure s!"'{← stmt.columnText i}'"
        | .blob => do pure s!"x{(← stmt.columnBlob i).toList}"
        | .float => do pure s!"{← stmt.columnFloat i}"
        | .null => pure "null"
      row := row ++ " " ++ value
    result := result.push row
  return result

/--
A dump of the index in a layer: its tables, columns and indexes, and all rows with names instead of
ids, sorted. It does not depend on the order of inserts or on the file layout of SQLite, but it
does depend on the user-facing names of symbols, through their trigrams.
-/
def dump (db : Connection) : IO String := do
  let mut lines := #[]
  let objects ←
    rows db "object"
      "SELECT type, name, tbl_name FROM sqlite_schema \
        WHERE name NOT LIKE 'sqlite_%' AND name NOT LIKE 'symbol_trigram_%'"
  lines := lines ++ objects
  let names ←
    db.prepare "SELECT type, name, sql FROM sqlite_schema WHERE name NOT LIKE 'sqlite_%' \
      AND name NOT LIKE 'symbol_trigram_%'"
  while ← names.step do
    let type ← names.columnText 0
    let name ← names.columnText 1
    if type == "table" then
      if (← names.columnText 2).startsWith "CREATE VIRTUAL TABLE" then
        -- The options of the FTS5 table, without the layout of the statement.
        let words :=
          (← names.columnText 2).splitOn " " |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
        let sql := " ".intercalate words
        lines := lines.push s!"virtual table {name}: {sql}"
      else
        lines :=
          lines ++ (← rows db s!"column of {name}"
            s!"SELECT name, type, \"notnull\", pk FROM pragma_table_info('{name}')")
    else if type == "index" then
      lines :=
        lines
          ++ (← rows db s!"index {name}" s!"SELECT seqno, name FROM pragma_index_info('{name}')")
  lines := lines ++ (← rows db "name" "SELECT value FROM name")
  lines :=
    lines ++ (← rows db "module"
      "SELECT n.value, m.content_hash, m.max_line_span \
        FROM module m JOIN name n ON n.id = m.name_id")
  lines :=
    lines ++ (← rows db "ident"
      "SELECT mn.value, n.value, i.local_number FROM ident i \
        JOIN name mn ON mn.id = i.module_name_id LEFT JOIN name n ON n.id = i.name_id")
  lines :=
    lines ++ (← rows db "ref"
      "SELECT mn.value, r.start_line, r.start_char, r.end_line, \
        r.end_char, im.value, inm.value, i.local_number, r.is_def, p.value FROM ref r \
        JOIN module m ON m.id = r.module_id JOIN name mn ON mn.id = m.name_id \
        JOIN ident i ON i.id = r.ident_id JOIN name im ON im.id = i.module_name_id \
        LEFT JOIN name inm ON inm.id = i.name_id LEFT JOIN name p ON p.id = r.parent_name_id")
  lines :=
    lines ++ (← rows db "decl"
      "SELECT mn.value, n.value, d.start_line, d.start_char, \
        d.end_line, d.end_char, d.sel_start_line, d.sel_start_char, d.sel_end_line, d.sel_end_char \
        FROM decl d JOIN module m ON m.id = d.module_id JOIN name mn ON mn.id = m.name_id \
        JOIN name n ON n.id = d.name_id")
  lines :=
    lines ++ (← rows db "module_import"
      "SELECT mn.value, n.value, mi.is_private, mi.is_all, \
        mi.meta_kind FROM module_import mi JOIN module m ON m.id = mi.module_id \
        JOIN name mn ON mn.id = m.name_id JOIN name n ON n.id = mi.imported_name_id")
  -- The counter part of a row id depends on the order of inserts, the length part does not.
  db.exec "CREATE VIRTUAL TABLE temp.trigrams USING fts5vocab(main, 'symbol_trigram', 'instance')"
  lines :=
    lines ++ (← rows db "symbol"
      "SELECT mn.value, im.value, inm.value, s.is_private, \
        s.trigram_rowid >> 40, (SELECT group_concat(term, ' ') FROM (SELECT term FROM \
        temp.trigrams t \
        WHERE t.doc = s.trigram_rowid ORDER BY term)) FROM symbol s \
        JOIN module m ON m.id = s.module_id JOIN name mn ON mn.id = m.name_id \
        JOIN ident i ON i.id = s.ident_id JOIN name im ON im.id = i.module_name_id \
        LEFT JOIN name inm ON inm.id = i.name_id")
  return "\n".intercalate (lines.qsort (fun a b => decide (a < b))).toList

/-- Indexes `ileans` into a new base file at `path` and returns the dump. -/
def indexAndDump (path : System.FilePath) (ileans : Array Ilean) : IO String := do
  let db ← Connection.open path
  db.exec "PRAGMA journal_mode = DELETE"
  createSchema db .base
  let ix ← Indexer.new db .base
  ix.withBatch do
    for i in ileans do
      ix.writeModule i (some (Ilean.encodeBody i).hash)
  ix.finishFirstBuild
  dump db

def check : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let d ← indexAndDump (dir / "core.db") artifacts
    -- Another order of inserts gives other ids, but the same dump.
    let reversed ← indexAndDump (dir / "reversed.db") artifacts.reverse
    IO.println s!"independent of the order of inserts: {d == reversed}"
    let h := d.toUTF8.hash
    match knownHashes.lookup formatVersion with
    | some known =>
      if known == h then
        IO.println s!"format version {formatVersion}: rows match"
      else
        IO.println
          s!"format version {formatVersion}: rows changed to hash {h}; raise `formatVersion`"
    | none => IO.println s!"format version {formatVersion} has no recorded hash; record {h}"

/--
info: independent of the order of inserts: true
format version 1: rows match
-/
#guard_msgs in
#eval check
