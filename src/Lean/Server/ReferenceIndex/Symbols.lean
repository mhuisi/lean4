/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Reader
import Lean.PrivateName
import Init.Data.String.Search
import Init.Data.String.Modify
import Init.Data.String.Length
import Init.Data.String.Csimp
import Init.Data.Range
import Init.While

public section

/-!
# Symbol search

A query is split into words at separators and at segment heads. A name matches if each word is a
substring of its user-facing name, in the order of the query, with other text between them. ASCII
letters match without regard to case, and other characters must be equal.

The candidates come from the FTS5 table `symbol_trigram` of each layer, which holds the trigrams of
the user-facing names. FTS5 only uses words with 3 or more characters. If no word has 3 or more
characters, the whole query must be a substring of the name instead. A query with fewer than 3
characters finds only the definitions whose full name equals it.

The row ids of `symbol_trigram` start with the name length, so each layer returns the shortest
names first, and the `k` shortest matches of all layers are among the first `k` of each layer.
The live layer has no symbol index; its definitions are tested directly.
-/

namespace Lean.Server.ReferenceIndex
open Lean.SQLite Lean.Lsp

/-- The user-facing name of the full name `name`: private names lose their private prefix. -/
def userFacingName (name : String) : String :=
  let n := name.toName
  match privateToUserName? n with
  | some u => u.toString
  | none => name

private inductive CharKind where
  | lower
  | upper
  | separator
deriving BEq

/-- Separators are ASCII characters that are neither letters nor digits. -/
private def charKind (c : Char) : CharKind :=
  if c.val < 128 && !c.isAlphanum then
    .separator
  else if c.isUpper then
    .upper
  else
    .lower

/-- A parsed symbol query. -/
structure SymbolQuery where
  /-- The words of the query, with lowercase ASCII letters. -/
  words : Array String
  /-- The whole query with lowercase ASCII letters, for queries without a word of 3 characters. -/
  substring? : Option String
  /-- The query itself if it has fewer than 3 characters. -/
  exact? : Option String
deriving Inhabited, Repr

/--
Splits `q` into words at separators and at segment heads, as `FuzzyMatching.charRole` defines them:
`sumComm` gives `sum` and `comm`, and `HTTPServer` gives `http` and `server`.
-/
def splitWords (q : String) : Array String := Id.run do
  let cs := q.toList.toArray
  let mut words := #[]
  let mut cur := ""
  for h : i in [0:cs.size] do
    let c := cs[i]
    let kind := charKind c
    if kind == .separator then
      if !cur.isEmpty then words := words.push cur
      cur := ""
      continue
    let prev? := if i == 0 then none else cs[i - 1]?.map charKind
    let next? := cs[i + 1]?.map charKind
    let isHead :=
      if prev?.isNone || prev? == some .separator then
        true
      else if kind == .lower then
        false
      else if prev? == some .upper && next? != some .lower then
        false
      else
        true
    if isHead && !cur.isEmpty then
      words := words.push cur
      cur := ""
    cur := cur.push c.toLower
  if !cur.isEmpty then words := words.push cur
  return words

/-- Parses a symbol query. -/
def SymbolQuery.parse (q : String) : SymbolQuery :=
  if q.length < 3 then {
    words := #[]
    substring? := none
    exact? := some q
  }
  else
    let words := splitWords q
    if words.any (·.length ≥ 3) then {
      words
      substring? := none
      exact? := none
    }
    else {
      words := #[]
      substring? := some q.toLower
      exact? := none
    }

/-- Whether `needle` occurs in `haystack` at or after the character position `start`. -/
private def findFrom (haystack needle : Array Char) (start : Nat) : Option Nat := Id.run do
  if needle.isEmpty then return some start
  if haystack.size < needle.size then return none
  for i in [start:haystack.size - needle.size + 1] do
    let mut ok := true
    for h : j in [0:needle.size] do
      if haystack[i + j]! != needle[j] then
        ok := false
        break
    if ok then return some i
  return none

/-- Whether the user-facing name `name` matches the query. -/
def SymbolQuery.matches (q : SymbolQuery) (name : String) : Bool := Id.run do
  let hay := name.toLower.toList.toArray
  if let some sub := q.substring? then
    return (findFrom hay sub.toList.toArray 0).isSome
  if let some exact := q.exact? then
    return name.toLower == exact.toLower
  let mut pos := 0
  for w in q.words do
    let needle := w.toList.toArray
    match findFrom hay needle pos with
    | some i => pos := i + needle.size
    | none => return false
  return true

/-- The distinct trigrams of `w`. -/
private def trigrams (w : String) : Array String := Id.run do
  let cs := w.toList.toArray
  let mut result := #[]
  for i in [0:cs.size - 2] do
    let t := String.ofList [cs[i]!, cs[i + 1]!, cs[i + 2]!]
    unless result.contains t do
      result := result.push t
  return result

/--
The FTS5 query for the candidates of `q`, or `none` if the index cannot find them: the trigrams of
the words with 3 or more characters, joined by `AND`. With `detail = 'none'`, FTS5 supports no
phrases of several trigrams, so the candidates are a superset, and `SymbolQuery.matches` decides.
-/
def SymbolQuery.ftsQuery? (q : SymbolQuery) : Option String :=
  let token (t : String) := "\"" ++ t.replace "\"" "\"\"" ++ "\""
  let ws :=
    match q.substring? with
    | some sub => #[sub]
    | none => q.words.filter (·.length ≥ 3)
  let ts := ws.flatMap trigrams
  if ts.isEmpty then none else some (" AND ".intercalate (ts.map token).toList)

/-- All spellings of `s` with other cases of ASCII letters. -/
private def caseVariants (s : String) : Array String :=
  s.toList.foldl (init := #[""]) fun acc c =>
    if c.isAlpha then
      acc.flatMap fun p => #[p.push c.toLower, p.push c.toUpper]
    else
      acc.map (·.push c)

/-- A definition that matches a symbol query. -/
structure SymbolMatch where
  module : Name
  /-- The full name of the definition. -/
  name : String
  /-- The user-facing name of the definition. -/
  userName : String
  range : Lsp.Range
  isPrivate : Bool
deriving Inhabited

namespace Session

/--
The definitions in all layers whose full name is one of `names`, after the row filter. Used for the
exact candidates of auto-import and for queries with fewer than 3 characters.
-/
def definitionsNamed
    (s : Session) (names : Array String) (keep : Name → IO Bool := fun _ => pure true)
    : IO (Array SymbolMatch) := do
  let mut result := #[]
  for h : i in [0:s.layers.size] do
    let c := s.layers[i].conn
    for name in names do
      let mut rows := #[]
      c.definitionsNamed.reset
      c.definitionsNamed.bindText 1 name
      try
        while ← c.definitionsNamed.step do
          rows := rows.push (← c.definitionsNamed.row (Int64 × Lsp.Range))
      finally
        c.definitionsNamed.reset
      for (moduleId, range) in rows do
        let some module ← s.keepsRow? i moduleId
          | continue
        unless ← keep module do
          continue
        result :=
          result.push {
            module
            name
            userName := userFacingName name
            range
            isPrivate := isPrivateName name.toName
          }
  return result

/-- The definitions of the live layer that match `q`, after the row filter. -/
private def liveMatches
    (s : Session) (i : Nat) (q : SymbolQuery) (includePrivate : Bool) (keep : Name → IO Bool)
    : IO (Array SymbolMatch) := do
  let some l := s.layers[i]?
    | return #[]
  let c := l.conn
  let mut rows := #[]
  c.liveDefinitions.reset
  try
    while ← c.liveDefinitions.step do
      rows := rows.push (← c.liveDefinitions.row (Int64 × String × Lsp.Range))
  finally
    c.liveDefinitions.reset
  let mut result := #[]
  for (moduleId, name, range) in rows do
    let isPrivate := isPrivateName name.toName
    if isPrivate && !includePrivate then continue
    let userName := userFacingName name
    unless q.matches userName do
      continue
    let some module ← s.keepsRow? i moduleId
      | continue
    unless ← keep module do
      continue
    result := result.push { module, name, userName, range, isPrivate }
  return result

/--
The `k` shortest definitions whose user-facing names match `query`, over all layers and after the
row filter. Stops after testing `cap` candidates in total; the result then holds all matches below
some name length. Polls `cancelled` between candidates.
-/
def symbols
    (s : Session) (query : String)
    (k : Nat := 1000) (cap : Nat := 100000) (includePrivate := true)
    (keep : Name → IO Bool := fun _ => pure true) (cancelled : IO Bool := pure false)
    : IO (Array SymbolMatch) := do
  let q := SymbolQuery.parse query
  if let some exact := q.exact? then
    let found ← s.definitionsNamed (caseVariants exact) keep
    return found.filter (includePrivate || !·.isPrivate) |>.extract 0 k
  let some fts := q.ftsQuery?
    | return #[]
  let mut budget := cap
  let mut all : Array (Nat × SymbolMatch) := #[]
  for h : i in [0:s.layers.size] do
    let l := s.layers[i]
    if l.conn.spec.kind == .live then
      all := all ++ (← liveMatches s i q includePrivate keep).map fun m => (m.userName.length, m)
      continue
    let c := l.conn
    let st := c.symbolCandidates
    let mut found := 0
    st.reset
    st.bindText 1 fts
    try
      -- Results that the row filter or `keep` drops do not count toward `k`.
      while found < k && budget > 0 do
        unless ← st.step do
          break
        budget := budget - 1
        if budget % 256 == 0 && (← cancelled) then break
        let isPrivate ← st.columnBool 3
        if isPrivate && !includePrivate then continue
        let name ← st.columnText 4
        let userName := userFacingName name
        unless q.matches userName do
          continue
        let moduleId ← st.columnInt64 1
        let identId ← st.columnInt64 2
        let some module ← s.keepsRow? i moduleId
          | continue
        unless ← keep module do
          continue
        let some range ←
            c.definitionRange.firstRow? #[.int identId, .int moduleId] (·.row Lsp.Range)
          | continue
        all := all.push (userName.length, { module, name, userName, range, isPrivate })
        found := found + 1
    finally
      st.reset
  let sorted := all.qsort fun (l1, m1) (l2, m2) => l1 < l2 || (l1 == l2 && m1.name < m2.name)
  return sorted.extract 0 k |>.map (·.2)

end Session

end Lean.Server.ReferenceIndex
