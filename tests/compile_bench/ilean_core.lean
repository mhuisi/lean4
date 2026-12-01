import Lean.Server.Ilean
import Lean.Data.Json

/-!
Measures the encoding and the decoding of the module artifacts (`.ilean` files) of core in the
binary format, as `lean -i` and the language server use them. Tests use the artifacts below
`Init/Data/List`, benchmarks all artifacts of the build (`TEST_BENCH`).
-/

open Lean Server

def libDir : IO System.FilePath := do
  let some b ← IO.getEnv "BUILD_DIR"
    | throw <| .userError "BUILD_DIR is not set"
  return System.FilePath.mk b / "lib" / "lean"

def load (path : System.FilePath) : IO Ilean := do
  match ← Ilean.read path with
  | .ok (_, i) => return i
  | .error .badMagic =>
    -- Until stage0 writes the binary format, the build writes the core artifacts as JSON.
    let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    IO.ofExcept (fromJson? json : Except String Ilean)
  | .error e => throw <| .userError s!"{path}: {e}"

@[noinline]
def encodeAll (ileans : Array Ilean) : IO (Array ByteArray) := return ileans.map Ilean.encode

@[noinline]
def decodeAll (artifacts : Array ByteArray) : IO (Array Ilean) :=
  artifacts.mapM fun b => do
    match Ilean.decode b with
    | .ok (_, i) => return i
    | .error e => throw <| .userError s!"cannot decode an encoded artifact: {e}"

def main : IO Unit := do
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let lib ← libDir
  let root := if bench then lib else lib / "Init" / "Data" / "List"
  let paths := (← root.walkDir).filter (·.extension == some "ilean")
  let ileans ← paths.mapM load
  let rounds := if bench then 5 else 1
  let mut encodeNs := 0
  let mut decodeNs := 0
  let mut artifacts := #[]
  let mut decoded := #[]
  for _ in [0:rounds] do
    let t0 ← IO.monoNanosNow
    artifacts ← encodeAll ileans
    let t1 ← IO.monoNanosNow
    decoded ← decodeAll artifacts
    let t2 ← IO.monoNanosNow
    encodeNs := encodeNs + (t1 - t0)
    decodeNs := decodeNs + (t2 - t1)
  let seconds (ns : Nat) : Float := ns.toFloat / 1e9 / rounds.toFloat
  IO.println s!"measurement: encode {seconds encodeNs} s"
  IO.println s!"measurement: decode {seconds decodeNs} s"
  IO.println s!"measurement: size {artifacts.foldl (fun n (b : ByteArray) => n + b.size) 0} B"
  -- Encoding the decoded artifacts again must give the same bytes.
  let again ← encodeAll decoded
  IO.println s!"artifacts: {decide (paths.size > 10)}, stable: {again == artifacts}"
