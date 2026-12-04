/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Reader
import Lean.PrivateName
import Lean.Data.FuzzyMatching
import Init.Data.String.Search
import Init.Data.String.Modify
import Init.Data.String.Length
import Init.Data.String.Csimp
import Init.Data.Range
import Init.While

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
public def userFacingName (name : String) : String :=
  let n := name.toName
  match privateToUserName? n with
  | some u => u.toString
  | none => name

/--
The type of `c` for `FuzzyMatching.charRole`. Unlike in `FuzzyMatching.charType`, separators are
only ASCII characters that are neither letters nor digits.
-/
def charType (c : Char) : FuzzyMatching.CharType :=
  if c.val < 128 && !c.isAlphanum then
    .separator
  else if c.isUpper then
    .upper
  else
    .lower

/-- A parsed symbol query. -/
public structure SymbolQuery where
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
public def splitWords (q : String) : Array String := Id.run do
  let cs := q.toList.toArray
  let mut words := #[]
  let mut cur := ""
  for h : i in [0:cs.size] do
    let c := cs[i]
    let prev? := if i == 0 then none else cs[i - 1]?.map charType
    let next? := cs[i + 1]?.map charType
    let role := FuzzyMatching.charRole prev? (charType c) next?
    if role matches .separator then
      if !cur.isEmpty then
        words := words.push cur
      cur := ""
      continue
    if (role matches .head) && !cur.isEmpty then
      words := words.push cur
      cur := ""
    cur := cur.push c.toLower
  if !cur.isEmpty then
    words := words.push cur
  return words

/-- Parses a symbol query. -/
public def SymbolQuery.parse (q : String) : SymbolQuery :=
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

/-- Whether the user-facing name `name` matches the query. -/
public def SymbolQuery.matches (q : SymbolQuery) (name : String) : Bool := Id.run do
  let hay := name.toLower
  if let some sub := q.substring? then
    return hay.contains sub
  if let some exact := q.exact? then
    return hay == exact.toLower
  -- The words in order, each after the match of the previous one.
  let mut rest := hay.toSlice
  for w in q.words do
    let some p := rest.find? w
      | return false
    rest := (rest.sliceFrom p).drop w.length
  return true

/-- The distinct trigrams of `w`. -/
def trigrams (w : String) : Array String := Id.run do
  let cs := w.toList.toArray
  let mut result := #[]
  for i in [0:cs.size - 2] do
    let t := String.ofList [cs[i]!, cs[i + 1]!, cs[i + 2]!]
    if ! result.contains t then
      result := result.push t
  return result

/--
The FTS5 query for the candidates of `q`, or `none` if the index cannot find them: the trigrams of
the words with 3 or more characters, joined by `AND`. With `detail = 'none'`, FTS5 supports no
phrases of several trigrams, so the candidates are a superset, and `SymbolQuery.matches` decides.
-/
public def SymbolQuery.ftsQuery? (q : SymbolQuery) : Option String :=
  let token (t : String) := "\"" ++ t.replace "\"" "\"\"" ++ "\""
  let ws :=
    match q.substring? with
    | some sub => #[sub]
    | none => q.words.filter (·.length ≥ 3)
  let ts := ws.flatMap trigrams
  if ts.isEmpty then none else some (" AND ".intercalate (ts.map token).toList)

/-- All spellings of `s` with other cases of ASCII letters. -/
def caseVariants (s : String) : Array String := Id.run do
  let mut variants := #[""]
  for c in s do
    if c.isAlpha then
      variants := variants.flatMap fun p => #[p.push c.toLower, p.push c.toUpper]
    else
      variants := variants.map (·.push c)
  return variants

/-- A definition that matches a symbol query. -/
public structure SymbolMatch where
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
public def definitionsNamed (s : Session) (names : Array String) (keep : Name → IO Bool)
    : IO (Array SymbolMatch) := do
  let mut result := #[]
  for h : i in [0:s.layers.size] do
    let c := s.layers[i].conn
    for name in names do
      for { moduleId, range } in ← c.store.definitionsNamed name do
        let some module ← s.keepsRow? i moduleId
          | continue
        if !(← keep module) then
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
def liveMatches
    (s : Session) (i : Nat) (q : SymbolQuery) (includePrivate : Bool) (keep : Name → IO Bool)
    : IO (Array SymbolMatch) := do
  let some l := s.layers[i]?
    | return #[]
  let mut result := #[]
  for { moduleId, name, range } in ← l.conn.store.liveDefinitions do
    let isPrivate := isPrivateName name.toName
    if isPrivate && !includePrivate then
      continue
    let userName := userFacingName name
    if ! q.matches userName then
      continue
    let some module ← s.keepsRow? i moduleId
      | continue
    if !(← keep module) then
      continue
    result := result.push { module, name, userName, range, isPrivate }
  return result

/-- `symbols` in `IO`. Stops early after a cancel request of `cancelTk`. -/
def findSymbols
    (s : Session) (query : String) (k : Nat) (includePrivate : Bool) (keep : Name → IO Bool)
    (cap : Nat) (cancelTk : RequestCancellationToken)
    : IO (Array SymbolMatch) := do
  let q := SymbolQuery.parse query
  if let some exact := q.exact? then
    let found ← s.definitionsNamed (caseVariants exact) keep
    return found.filter (includePrivate || !·.isPrivate) |>.take k
  let some fts := q.ftsQuery?
    | return #[]
  let mut budget := cap
  let mut all : Array (Nat × SymbolMatch) := #[]
  for h : i in [0:s.layers.size] do
    let l := s.layers[i]
    if l.spec.kind == .live then
      let live ← liveMatches s i q includePrivate keep
      all := all ++ live.map fun m => (m.userName.length, m)
      continue
    let c := l.conn
    let mut found := 0
    for cand in c.store.symbolCandidates fts do
      -- Results that the row filter or `keep` drops do not count toward `k`.
      if found ≥ k || budget == 0 then
        break
      budget := budget - 1
      if budget % 256 == 0 && (← cancelTk.wasCancelledByCancelRequest) then
        break
      if cand.isPrivate && !includePrivate then
        continue
      let userName := userFacingName cand.name
      if ! q.matches userName then
        continue
      let some module ← s.keepsRow? i cand.moduleId
        | continue
      if !(← keep module) then
        continue
      let some range ← c.store.definitionRange? cand.identId cand.moduleId
        | continue
      all :=
        all.push (
          userName.length,
          { module, name := cand.name, userName, range, isPrivate := cand.isPrivate }
        )
      found := found + 1
  let sorted := all.qsort fun (l1, m1) (l2, m2) => l1 < l2 || (l1 == l2 && m1.name < m2.name)
  return sorted.take k |>.map (·.2)

/--
The `k` shortest definitions whose user-facing names match `query`, over all layers and after the
row filter. Stops after testing `cap` candidates in total; the result then holds all matches below
some name length. A cancel request ends it with `RequestCancellation`.
-/
public def symbols
    (s : Session) (query : String) (k : Nat) (includePrivate : Bool) (keep : Name → IO Bool)
    (cap : Nat := 100000)
    : CancellableM (Array SymbolMatch) := do
  let found ← (findSymbols s query k includePrivate keep cap (← read) : IO _)
  -- `findSymbols` stops early after a cancel request.
  CancellableM.checkCancelled
  return found
end Session

end Lean.Server.ReferenceIndex
