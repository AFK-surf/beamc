/-
The extracted orchestration of the certified build, run and compared with the Rust one (`U-ORCH-GLUE`):
`compile_program_with` (`BeamcCore/Orch`) over the hand-written cross-slice glue
(`BeamcCore/Orch/FunsExternal.lean`) and `listModules` (`Top/Pipeline.lean`), in the certified mode, or for a case with certificates with
CUT-SWITCH too (`compile_program_certified_cut`).

usage: lake env lean --run DiffFuzzMain/OrchRunner.lean <cases.json> <out.jsonl>
(`scripts/orch-diff.py` writes the cases from a Rust run and compares the output with it.)

The production ends (the encoder, the reflection data) are not extracted. They answer here with what
they answered in the Rust run, so the orchestration's own steps run to the end: decoding, lifting and
its checks, lowering, selection, the linear check, the encoding validator, the export-table lookup,
the reflection link and the local fun rows. What each end was given is kept and written out: the
selected program and the validated image are compared, not assumed.

The encoding validator calls a few encoder functions that Lean only declares (`opaque`,
`BeamcCore/Verify/FunsExternal.lean`), which cannot run. `clone_with` (`DiffFuzz/RunEncoder.lean`) copies
`compile_program_with` and every definition between it and those, term by term, with `Encoder`'s in their
place (what is proved of the original holds for every implementation of them, so for these). Where a
certified x86-64 image should not need an answer, `Encoder` gives none and the run panics.
Executable only: nothing here is a proof.
-/
import BeamcProofs.DiffFuzz.F0Stages
import BeamcProofs.DiffFuzz.FromJson
import BeamcProofs.DiffFuzz.RunEncoder

open Lean Elab Command Aeneas Aeneas.Std Aeneas.Std.Result
open BeamcProofs.DiffFuzz.LeanSource BeamcProofs.DiffFuzz.F0Stages

derive_missing Lean.FromJson BeamcCore.Opt.certfmt.Cert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
open BeamcProofs.DiffFuzz.RunEncoder in
clone_with BeamcCore.Orch.compile_program_with
  encode.native.cold_copies.Sites.with_tables Encoder.with_tables
  encode.native.cold_copies.Sites Encoder.Sites
  encode.native.cold_copies.Sites.sync Encoder.sync
  encode.native.cold_copies.Sites.emit_checked Encoder.emit_checked
  encode.sym_ref_name Encoder.sym_ref_name
  encode.native.stub_kind Encoder.stub_kind

namespace OrchRunner

abbrev Image := BeamcCore.Verify.encode.CompiledProgram
abbrev Encoded := Image × BeamcCore.Verify.encode.EncodeWitness
abbrev Reflected := alloc.vec.Vec String × alloc.vec.Vec Std.U8 × Bool

/-- An end's answer in the Rust run: its value, or its error's message. -/
inductive Answer (α : Type) where
  | value (a : α)
  | error (message : String)

structure Case where
  id : String
  modules : List (Slice Std.U8)
  extra : List Nat
  /-- With them, the build is the one with CUT-SWITCH. -/
  cutCerts : Option (alloc.vec.Vec BeamcCore.Opt.certfmt.Cert)
  encoded : Option (Answer Encoded)
  reflected : Option (Answer Reflected)

/-- What the ends saw. `uncalled` names an end the Rust run did not call. -/
structure Seen where
  recorded : List (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8) := []
  mach : Option BeamcCore.Mach.mach.PhysMachProgram := none
  validated : Option Image := none
  uncalled : Option String := none

def refuse (α : Type) (message : String) : core.result.Result α BeamcCore.Opt.CompileError :=
  .Err { stage := toStr "trace", message }

def answer {α : Type} (end_ : String) (seen : Seen) : Option (Answer α) →
    core.result.Result α BeamcCore.Opt.CompileError × Seen
  | some (.value a) => (.Ok a, seen)
  | some (.error m) => (refuse _ m, seen)
  | none => (refuse _ "not called in the Rust run", { seen with uncalled := some end_ })

def ends (c : Case) : BeamcCore.Orch.PipelineEnds Seen where
  record s _ attributes compile _ := ok { s with recorded := s.recorded ++ [(attributes, compile)] }
  extra_external _ _ := ok (vec (c.extra.map fun n => (⟨BitVec.ofNat _ n⟩ : Std.U32)))
  encode s m _ := ok (answer "encode" { s with mach := some m } c.encoded)
  reflection s out := ok (answer "reflection" { s with validated := some out } c.reflected)

def run (c : Case) : Json :=
  let mode := if c.cutCerts.isSome then BeamcProofs.Top.certifiedMode ||| BeamcCore.Orch.build_mode.CUT_SWITCH
    else BeamcProofs.Top.certifiedMode
  let certs := c.cutCerts.getD (alloc.vec.Vec.new _)
  let (result, seen) : Json × Option Seen :=
    match (Ran.BeamcCore.Orch.compile_program_with BeamcProofs.Top.listModules (ends c) c.modules
        .LinuxX86_64 { witness with cut_certs := certs } mode ({} : Seen)).match with
    | .ok (.Ok out, seen) => (Json.mkObj [("Ok", toJson out)], some seen)
    | .ok (.Err e, seen) => (Json.mkObj [("Err", toJson e.message)], some seen)
    | .vis _ _ => (Json.str "panic", none)
    | .div => (Json.str "diverged", none)
  let seen := seen.getD {}
  Json.mkObj [("id", toJson c.id), ("recorded", toJson seen.recorded), ("mach", toJson seen.mach),
    ("validated", toJson seen.validated), ("uncalled", toJson seen.uncalled), ("result", result)]

def parseAnswer {α : Type} [FromJson α] (j : Json) : Except String (Option (Answer α)) := do
  if j.isNull then return none
  match j.getObjVal? "Ok" with
  | .ok v => return some (.value (← fromJson? v))
  | .error _ => return some (.error (← (← j.getObjVal? "Err").getStr?))

def parseCase (j : Json) : Except String Case := do
  let modules ← (← (← j.getObjVal? "modules").getArr?).toList.mapM fun m => do
    let v : alloc.vec.Vec Std.U8 ← fromJson? m
    return slice v.val
  let extra ← (← (← j.getObjVal? "extra").getArr?).toList.mapM Json.getNat?
  let certs ← j.getObjVal? "cut_certs"
  let cutCerts ← if certs.isNull then pure none else some <$> fromJson? certs
  return { id := ← (← j.getObjVal? "id").getStr?, modules, extra, cutCerts
           encoded := ← parseAnswer (← j.getObjVal? "encoded")
           reflected := ← parseAnswer (← j.getObjVal? "reflected") }

/-- `cases.json` holds one case a line. -/
def main (args : List String) : IO UInt32 := do
  let [cases, out] := args | IO.eprintln "usage: OrchRunner <cases.jsonl> <out.jsonl>"; return 2
  let h ← IO.FS.Handle.mk out .write
  for line in ← IO.FS.lines cases do
    match Json.parse line >>= parseCase with
    | .error e => IO.eprintln s!"unreadable case: {e}"; return 2
    | .ok c =>
      let t0 ← IO.monoMsNow
      h.putStrLn (run c).compress
      h.flush
      IO.println s!"{c.id} {(← IO.monoMsNow) - t0} ms"
      (← IO.getStdout).flush
  return 0

end OrchRunner

def main := OrchRunner.main
