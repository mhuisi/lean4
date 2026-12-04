import Lean.Server.ReferenceIndex

/-!
Tests `lean --ilean-index`: it writes a base file of the reference index from the module artifacts
in a list file, fails for a missing artifact, and keeps the first of two artifacts of the same module.
-/

open Lean Server ReferenceIndex

/-- Runs `act` for a request that nobody cancels. -/
def uncancelled {Result : Type} (act : CancellableM Result) : IO Result := do
  match ← CancellableM.run (← RequestCancellationToken.new) act with
  | .ok result => return result
  | .error _ => throw <| .userError "the request was cancelled"

def lean (args : Array String) : IO IO.Process.Output := do
  IO.Process.output { cmd := (← IO.appPath).toString, args }

def cli : IO Unit :=
  IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "A.lean") "def foo : Nat := 1\n"
    IO.FS.writeFile (dir / "B.lean") "def bar : Nat := 2\n"
    for m in ["A", "B"] do
      let r ←
        lean #[
          "--root", dir.toString, "-i", (dir / s!"{m}.ilean").toString,
          (dir / s!"{m}.lean").toString
        ]
      unless r.exitCode == 0 do
        throw <| .userError r.stderr
    let list := dir / "list"
    IO.FS.writeFile list
      s!"{dir / "A.ilean"}\
        \n{dir / "B.ilean"}\n"
    let out := dir / "lean-index" / "core.db"
    IO.FS.createDirAll (dir / "lean-index")
    let r ← lean #["--ilean-index", out.toString, list.toString]
    IO.println s!"exit code: {r.exitCode}"
    let idx ← ReferenceIndex.new #[{ kind := .base, path := out }]
    uncancelled <| idx.withSession
      (onError := fun _ _ => pure ())
      fun s => do
        for (m, d) in [("A", "foo"), ("B", "bar")] do
          let loc? ← s.definitionOf? (.const m d)
          IO.println s!"{m}.{d}: {loc?.map (·.range.start.line)}"
    -- a missing artifact
    IO.FS.writeFile list
      s!"{dir / "A.ilean"}\
        \n{dir / "C.ilean"}\n"
    let r ← lean #["--ilean-index", out.toString, list.toString]
    IO.println s!"missing artifact: {r.exitCode}, {r.stderr.startsWith "error: cannot read"}"
    -- two artifacts of the same module: the first one counts
    IO.FS.writeFile list
      s!"{dir / "B.ilean"}\
        \n{dir / "A.ilean"}\
        \n{dir / "A.ilean"}\n"
    let r ← lean #["--ilean-index", out.toString, list.toString]
    IO.println s!"duplicate module: {r.exitCode}, \
      {(r.stderr.splitOn "already holds the module").length == 2}"
    -- the runs leave no temporary files
    IO.println s!"files: {(← (dir / "lean-index").readDir).map (·.fileName) |>.qsort (· < ·)}"

/--
info: exit code: 0
A.foo: (some 0)
B.bar: (some 0)
missing artifact: 1, true
duplicate module: 0, true
files: #[core.db]
-/
#guard_msgs in
#eval cli
