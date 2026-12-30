/-
`lake env lean DiffFuzzMain/F0RunData.lean`: run the F0 sample through the extracted stages
(`DiffFuzz/F0Stages.lean`) on x86-64 and AArch64, outside the kernel (the interpreter runs the
compiled extracted functions; no `native_decide`), and print the values as the Lean source of
`Top/F0/RunData.lean` / `RunDataA64.lean` (`proofs/scripts/f0-rundata.sh` assembles them).
Inputs: `F0_BEAM` (path of `f0.beam`), `F0_TRACE` (the Rust run, `tests/fixtures/f0/f0-trace.txt`:
`extra_external`, the encoder's steps and function offsets, the `beamc_xret` offsets, which are
not extracted).
-/
import BeamcProofs.DiffFuzz.F0Stages

open Lean Meta Aeneas Aeneas.Std
open BeamcProofs.DiffFuzz.LeanSource

open BeamcProofs.DiffFuzz.F0Stages

def run : MetaM Unit := do
  let path := (← IO.getEnv "F0_BEAM").getD "../tests/fixtures/f0/f0.beam"
  let trace ← readTrace
  let extra := traceExtra trace
  let raw ← readRaw path
  let t0 ← IO.monoMsNow
  match stages .LinuxX86_64 [raw] extra, stages .LinuxAArch64 [raw] extra with
  | .error e, _ | _, .error e => IO.println s!"STAGE-ERROR {e}"
  | .ok st, .ok a64 =>
    let t1 ← IO.monoMsNow
    -- Every stage before selection is target-independent: the AArch64 run shares them.
    unless toJson a64.modules == toJson st.modules && toJson a64.beam == toJson st.beam &&
        toJson a64.core == toJson st.core && toJson a64.optimized == toJson st.optimized &&
        toJson a64.low == toJson st.low do
      IO.println "STAGE-ERROR the AArch64 run differs from the x86-64 run before selection"
      return
    IO.println s!"STAGES-OK {t1 - t0} ms"
    let impSrc ← source (mkApp (mkConst ``List [Level.zero]) (← Meta.mkAppM ``Prod
      #[mkConst ``Nat, ← Meta.mkAppM ``Prod #[mkConst ``Nat, mkConst ``Nat]])) (toJson (imports st))
    let stSrc ← source (mkConst ``BeamcProofs.Top.Stages) (toJson st)
    let a64Src ← source (mkConst ``BeamcCore.Mach.mach.PhysMachProgram) (toJson a64.mach)
    let wSrc ← source (mkConst ``BeamcCore.Opt.witness.ProgramWitness) (toJson witness)
    let rawSrc ← source (mkApp (mkConst ``List [Level.zero]) (mkApp (mkConst ``Slice [Level.zero]) (mkConst ``Std.U8)))
      (toJson [raw])
    let exSrc ← source (mkApp (mkConst ``alloc.vec.Vec [Level.zero]) (mkConst ``BeamcCore.Opt.ssa.FuncId))
      (toJson (extra.toArray))
    IO.println "BEGIN"
    IO.println s!"/-- The raw modules: the bytes of `f0.beam`. -/\ndef rawF0 : List (Slice Std.U8) :=\n  {rawSrc}\n"
    IO.println s!"/-- The default witness (no oracle). -/\ndef witnessF0 : BeamcCore.Opt.witness.ProgramWitness :=\n  {wSrc}\n"
    IO.println s!"/-- `extra_external` of the Rust run (not extracted). -/\ndef extraF0 : alloc.vec.Vec BeamcCore.Opt.ssa.FuncId :=\n  {exSrc}\n"
    IO.println s!"/-- The stages on x86-64. -/\ndef stF0 : Stages :=\n  {stSrc}\n"
    let some planF0 := (plan st).toOption
      | IO.println "STAGE-ERROR lift_prepare"; return
    IO.println s!"/-- `lift_prepare stF0.beam`: the plan `lift_program` lifts `stF0.core` from (the extracted\n`BeamcCore.Lift.ssa.program.lift_prepare`, evaluated outside the kernel). -/\ndef planF0 : BeamcCore.Lift.ssa.program.LiftPlan :=\n  {← source (mkConst ``BeamcCore.Lift.ssa.program.LiftPlan) (toJson planF0)}\n"
    IO.println s!"/-- The functions `f0` imports (`ImpT`), as atom ids of `stF0.core.atom_table`. -/\ndef f0Imports : List (Nat × Nat × Nat) :=\n  {impSrc}\n"
    let stepsTy := mkApp (mkConst ``alloc.vec.Vec [Level.zero])
      (mkApp (mkConst ``alloc.vec.Vec [Level.zero]) (mkConst ``BeamcCore.Verify.encode.verify.Step))
    let steps := traceSteps trace "x86" st.mach.functions.val.length
    let stepsA64 := traceSteps trace "a64" a64.mach.functions.val.length
    unless stepsCover st.mach steps && stepsCover a64.mach stepsA64 &&
        traceStepRows trace "x86" == stepsRows steps && traceStepRows trace "a64" == stepsRows stepsA64 &&
        (traceFuncOffsets trace "x86").length == st.mach.functions.val.length &&
        (traceFuncOffsets trace "a64").length == a64.mach.functions.val.length &&
        (traceXret trace "x86").isSome && (traceXret trace "a64").isSome do
      IO.println "STAGE-ERROR the encoder steps or offsets do not match the selected functions"
      return
    let natList := mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)
    IO.println s!"/-- The encoder's steps of each selected function: the Rust run's `STEP x86` lines\n(`encode_program_witness`, not extracted). Checked: `first` / `count` cover the function's ops.\nNot checked: `kind`, `out`, `phase`, `aux`, `off`; a proof using an address from `off` must check\nthe bytes there itself. -/\ndef stepsF0 : alloc.vec.Vec (alloc.vec.Vec BeamcCore.Verify.encode.verify.Step) :=\n  {← source stepsTy (toJson steps)}\n"
    IO.println s!"/-- Each selected function's `text_offset` in the x86-64 text: the Rust run's `FUNCOFF x86`, not\nextracted; checked equal to the certified build's (`FUNC`). -/\ndef funcOffsetsF0 : List Nat :=\n  {← source natList (toJson (traceFuncOffsets trace "x86"))}\n"
    IO.println s!"/-- The offset of the `beamc_xret` symbol (`mach::SYM_XRET`, the x-return stub) in the x86-64\ntext: the Rust run's `XRET x86`, read from the certified build's symbol table (not extracted). The\nvalue `Prog.xret` takes for the F0 program; `objF0.xret` (read back from the object's symbol\ntable) is it (`objF0_xret`). -/\ndef xretOffF0 : Nat :=\n  {((traceXret trace "x86").getD (0, 0)).1}\n"
    IO.println "END"
    IO.println "BEGIN-A64"
    IO.println s!"/-- The stages on AArch64: those of x86-64 up to `lower_rt` (target-independent, checked\nwhen generated), then AArch64 selection. -/\ndef stF0A64 : Stages :=\n  \{ stF0 with mach := {a64Src} }\n"
    IO.println s!"/-- The encoder's steps on AArch64: the Rust run's `STEP a64` lines, not extracted. Checked:\n`first` / `count` cover the function's ops. Not checked: `kind`, `out`, `phase`, `aux`, `off`;\na proof using an address from `off` must check the bytes there itself. -/\ndef stepsF0A64 : alloc.vec.Vec (alloc.vec.Vec BeamcCore.Verify.encode.verify.Step) :=\n  {← source stepsTy (toJson stepsA64)}\n"
    IO.println s!"/-- Each selected function's `text_offset` in the AArch64 text: the AArch64 encoder's own\n(`FUNCOFF a64`), not extracted; `f0-trace` asserts they are the certified AArch64 build's. -/\ndef funcOffsetsF0A64 : List Nat :=\n  {← source natList (toJson (traceFuncOffsets trace "a64"))}\n"
    IO.println s!"/-- The offset of the `beamc_xret` symbol in the AArch64 text: the Rust run's `XRET a64`, read\nfrom the certified AArch64 build's symbol table (not extracted). -/\ndef xretOffF0A64 : Nat :=\n  {((traceXret trace "a64").getD (0, 0)).1}\n"
    IO.println "END-A64"

/-- `lake env lean --run DiffFuzzMain/F0RunData.lean` (no `#eval`, as `audit.sh` asks of runners). -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `BeamcProofs.DiffFuzz.F0Stages }] {}
  let _ ← run.run' {} |>.toIO { fileName := "F0RunData", fileMap := default } { env }
