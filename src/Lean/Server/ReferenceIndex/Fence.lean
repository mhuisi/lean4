/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Init.Data.Nat.Basic
public import Init.Data.Option.Basic
public import Init.Data.Ord.Basic

/-!
# Fence of the live layer

File workers write the data of their open files into the live layer. Several writers can write for
the same module: the reporting tasks of an old and a new document version of one worker, and an old
worker that still writes after a restart while its successor already does. Each write carries its
writer, a worker ID and a document version, and the fence compares it with the writer that owns the
module, or that wrote its final record:

- Worker IDs grow, so a newer worker always has a larger ID. An older worker never takes over a
  module or a final record from a newer one.
- Within one worker, document versions grow. A write of an older version never replaces the rows of
  a newer one.
- A batch adds rows only to the rows of its own writer, and a worker deletes only its own rows.
-/

namespace Lean.Server.ReferenceIndex.Fence

/-- The writer of live rows: a file worker and the document version that it writes. -/
public structure Writer where
  worker : Nat
  version : Nat
deriving BEq, Ord, Inhabited

/--
Whether `w` may replace the rows or the final record that `owner?` wrote: only if the owner is not
newer, by worker and then by version.
-/
public def mayReplace (owner? : Option Writer) (w : Writer) : Bool :=
  owner?.all (compare · w != .gt)

/-- Whether `w` may add rows to the rows that `owner?` wrote: only to its own. -/
public def mayExtend (owner? : Option Writer) (w : Writer) : Bool := owner? == some w

/-- Whether the worker `worker` may delete the rows that `owner?` wrote: only its own. -/
public def mayDelete (owner? : Option Writer) (worker : Nat) : Bool :=
  owner?.any (·.worker == worker)

end Lean.Server.ReferenceIndex.Fence
