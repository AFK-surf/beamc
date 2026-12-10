/-
`lake env lean DiffFuzzMain/F0RunData.lean`: run the F0 sample through the extracted stages
(`DiffFuzz/F0Stages.lean`) on x86-64 and AArch64, outside the kernel (the interpreter runs the
compiled extracted functions; no `native_decide`), and print the values as the Lean source of
`Top/F0/RunData.lean` / `RunDataA64.lean` (`proofs/scripts/f0-rundata.sh` assembles them).
Inputs: `F0_BEAM` (path of `f0.beam`), `F0_EXTRA` (the function ids of `extra_external`,
comma-separated, may be empty).
-/
import BeamcProofs.DiffFuzz.F0Stages

open Lean Meta Aeneas Aeneas.Std
open BeamcProofs.DiffFuzz.LeanSource

open BeamcProofs.DiffFuzz.F0Stages in
#eval show MetaM Unit from do
  let path := (← IO.getEnv "F0_BEAM").getD "../tests/fixtures/f0/f0.beam"
  let extra := ((← IO.getEnv "F0_EXTRA").getD "").splitOn "," |>.filter (· ≠ "") |>.map String.toNat!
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
    IO.println s!"/-- The functions `f0` imports (`ImpT`), as atom ids of `stF0.core.atom_table`. -/\ndef f0Imports : List (Nat × Nat × Nat) :=\n  {impSrc}\n"
    IO.println "END"
    IO.println "BEGIN-A64"
    IO.println s!"/-- The stages on AArch64: those of x86-64 up to `lower_rt` (target-independent, checked\nwhen generated), then AArch64 selection. -/\ndef stF0A64 : Stages :=\n  \{ stF0 with mach := {a64Src} }\n"
    IO.println "END-A64"
