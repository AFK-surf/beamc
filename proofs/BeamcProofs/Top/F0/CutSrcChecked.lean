import BeamcProofs.CertCheck.EvalSparse
import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.FullPassSound.TypedWf
import BeamcProofs.Sim.F0.WitnessStF0
import BeamcProofs.Top.MachSimNarrow

/-!
# The optimizer's checks accept the F0 sample's lowered functions

What a certified build's `recheck_lowered` runs on every lowered function (`verify_code` and `check_function`),
evaluated in the kernel on the three of `stF0.low`. `CutStats` reads them where the compiler's run gives them from
`CompileSpec`, which the kernel cannot evaluate for the sample (`F0-RUN-TRACE`).
-/

namespace BeamcProofs.Top.F0.CutSrcChecked

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.Preserve (VerifiedFacts)
open BeamcProofs.Sim.F0.WitnessStF0 (fnA fnB fnC)
open BeamcProofs.SsaSym (WfTyped sigsOf)
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.F0.RunData (stF0)
open scoped BeamcProofs.CertCheck.Eval BeamcProofs.CertCheck.EvalSparse

set_option maxRecDepth 1048576
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 200000000

attribute [local cbv_eval] BeamcProofs.CertCheck.EvalSparse.from_sl

theorem low_functions : (lowOf stF0).functions.val = [fnA, fnB, fnC] :=
  BeamcProofs.Sim.F0.WitnessStF0.functions_eq

/-- A lowered function of the sample is one of the three. -/
theorem fn_cases {g : Nat} {f : ssa.SsaFunction} (h : (lowOf stF0).functions.val[g]? = some f) :
    (g = 0 ∧ f = fnA) ∨ (g = 1 ∧ f = fnB) ∨ (g = 2 ∧ f = fnC) := by
  rw [low_functions] at h
  match g, h with
  | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
  | 2, h => exact .inr (.inr ⟨rfl, (Option.some.inj h).symm⟩)
  | _ + 3, h => exact absurd h (by simp)

/-! ## `verify_code` -/

theorem verified_A : ssa.verify.verify_code fnA = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals (conv_lhs => cbv)
  all_goals with_unfolding_all rfl

theorem verified_B : ssa.verify.verify_code fnB = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals (conv_lhs => cbv)
  all_goals with_unfolding_all rfl

theorem verified_C : ssa.verify.verify_code fnC = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals (conv_lhs => cbv)
  all_goals with_unfolding_all rfl

/-- **Every lowered function is verified.** -/
theorem ver_f0 {g : Nat} {f : ssa.SsaFunction} (h : (lowOf stF0).functions.val[g]? = some f) : VerifiedFacts f := by
  rcases fn_cases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact .of_verify verified_A
  · exact .of_verify verified_B
  · exact .of_verify verified_C

/-! ## `check_function` -/

theorem checked_0 : opt.wf.check_function (lowOf stF0) 0#usize = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals (conv_lhs => cbv)
  all_goals with_unfolding_all rfl

theorem checked_1 : opt.wf.check_function (lowOf stF0) 1#usize = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals (conv_lhs => cbv)
  all_goals with_unfolding_all rfl

theorem checked_2 : opt.wf.check_function (lowOf stF0) 2#usize = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals (conv_lhs => cbv)
  all_goals with_unfolding_all rfl

/-- **Every lowered function is typed** (`progStat_of`'s `wf`). -/
theorem wf_f0 (g : Nat) (f : ssa.SsaFunction) (h : (lowOf stF0).functions.val[g]? = some f) :
    WfTyped (sigsOf (lowOf stF0)) f := by
  rcases fn_cases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact BeamcProofs.SsaSym.wfTyped_of_check_function checked_0 h
  · exact BeamcProofs.SsaSym.wfTyped_of_check_function checked_1 h
  · exact BeamcProofs.SsaSym.wfTyped_of_check_function checked_2 h

end BeamcProofs.Top.F0.CutSrcChecked
