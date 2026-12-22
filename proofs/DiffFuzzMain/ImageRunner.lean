/-
How the proofs read a compiled program, run on what the production pipeline ends return (`U-ENCODE-ENDS`,
`META-EXTRACT-ENCODE`): `Image.ofProgram` (`Top/Pipeline.lean`) of each `CompiledProgram`, field by field.

usage: lake env lean --run DiffFuzzMain/ImageRunner.lean <cases.jsonl> <out.jsonl>
(`scripts/image-diff.py` writes the cases and compares the output with the tables read back from the
object the driver writes, as the runtime reads them.)

`Image.ofProgram` itself cannot run: this runs `ImageRun.image`, proved equal to it
(`BeamcProofs/DiffFuzz/ImageRun.lean`, `image_eq`). Executable only: nothing here is a proof.
-/
import BeamcProofs.DiffFuzz.FromJson
import BeamcProofs.DiffFuzz.ImageRun

open Lean Aeneas Aeneas.Std Aeneas.Std.Result
open BeamcProofs.DiffFuzz.LeanSource BeamcProofs.DiffFuzz.ImageRun

namespace ImageRunner

/-- Where the fields of an `Image` that are functions are asked. -/
structure Case where
  id : String
  program : Program
  pcs : List Nat
  entries : List (Nat × Nat × Nat)
  funs : List (Nat × Nat)
  syms : List String
  deriving FromJson

def run (c : Case) : Json :=
  let img := image c.program
  Json.mkObj [
    ("id", toJson c.id),
    ("text", toJson img.text),
    ("stackMap", toJson (c.pcs.map fun pc => img.stackMap pc)),
    ("redsSites", toJson (c.pcs.map img.redsSites)),
    ("entries", toJson (c.entries.map fun (m, f, a) => img.entries m f a)),
    ("relocs", toJson img.relocs),
    ("atoms", toJson img.atoms),
    ("funcs", toJson img.funcs),
    ("funs", toJson (c.funs.map fun (m, i) =>
      (img.funs m i).map fun s : BeamcProofs.Spec.FunSignature => (s.arity, s.captures))),
    ("localFuns", toJson img.localFuns),
    ("xret", toJson img.xret),
    ("dataSyms", toJson (c.syms.map img.dataSyms))]

/-- `cases.jsonl` holds one case a line. -/
def main (args : List String) : IO UInt32 := do
  let [cases, out] := args | IO.eprintln "usage: ImageRunner <cases.jsonl> <out.jsonl>"; return 2
  let h ← IO.FS.Handle.mk out .write
  for line in ← IO.FS.lines cases do
    match Json.parse line >>= fromJson? (α := Case) with
    | .error e => IO.eprintln s!"unreadable case: {e}"; return 2
    | .ok c =>
      let t0 ← IO.monoMsNow
      h.putStrLn (run c).compress
      h.flush
      IO.println s!"{c.id} {(← IO.monoMsNow) - t0} ms"
      (← IO.getStdout).flush
  return 0

end ImageRunner

def main := ImageRunner.main
