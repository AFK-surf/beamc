import BeamcProofs.CertCheck.EvalSparse
import BeamcProofs.Opt.FullPassSound.TypedWf
import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Top.Pipeline
import BeamcProofs.Top.R10.Sample

/-!
# The optimizer's checks of the second sample's lowered functions

`ver_r10`: `verify_code` takes each; `wf_r10`: so does `check_function`. Evaluated with `cbv`, as `F0.CutSrcChecked`.
-/

namespace BeamcProofs.Top.R10.SrcChecked

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.Preserve (VerifiedFacts)
open BeamcProofs.SsaSym (WfTyped sigsOf)
open BeamcProofs.Top.F0.RunData (vec)
open BeamcProofs.Top.R10.Sample
open scoped BeamcProofs.CertCheck.Eval BeamcProofs.CertCheck.EvalSparse

set_option maxRecDepth 1048576
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 200000000

attribute [local cbv_eval] BeamcProofs.CertCheck.EvalSparse.from_sl

/-- The lowered SSA program: the lowered functions' code under the lowered program's tables. -/
def progR : ssa.SsaProgram :=
  loweredProgram ⟨atoms, vec [], exports, vec [], vec [], vec []⟩ lowR

theorem functions_low : progR.functions.val = lowR.functions.val.map (·.ssa) := by
  simp [progR, loweredProgram]

theorem functions_eq : progR.functions.val = [low0.ssa, low1.ssa, low2.ssa, low3.ssa, low4.ssa] :=
  functions_low.trans rfl

/-- A lowered function of the sample is one of the five. -/
theorem fn_cases {g : Nat} {f : ssa.SsaFunction} (h : progR.functions.val[g]? = some f) :
    (g = 0 ∧ f = low0.ssa) ∨ (g = 1 ∧ f = low1.ssa) ∨ (g = 2 ∧ f = low2.ssa) ∨ (g = 3 ∧ f = low3.ssa) ∨
      (g = 4 ∧ f = low4.ssa) := by
  rw [functions_eq] at h
  match g, h with
  | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
  | 2, h => exact .inr (.inr (.inl ⟨rfl, (Option.some.inj h).symm⟩))
  | 3, h => exact .inr (.inr (.inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)))
  | 4, h => exact .inr (.inr (.inr (.inr ⟨rfl, (Option.some.inj h).symm⟩)))
  | _ + 5, h => exact absurd h (by simp)

/-! ## `verify_code` -/

theorem verified_0 : ssa.verify.verify_code low0.ssa = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals (conv_lhs => cbv)
  all_goals with_unfolding_all rfl

theorem verified_1 : ssa.verify.verify_code low1.ssa = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals (conv_lhs => cbv)
  all_goals with_unfolding_all rfl

theorem verified_2 : ssa.verify.verify_code low2.ssa = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals (conv_lhs => cbv)
  all_goals with_unfolding_all rfl

theorem verified_3 : ssa.verify.verify_code low3.ssa = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals (conv_lhs => cbv)
  all_goals with_unfolding_all rfl

theorem verified_4 : ssa.verify.verify_code low4.ssa = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals (conv_lhs => cbv)
  all_goals with_unfolding_all rfl

/-- **Every lowered function is verified.** -/
theorem ver_r10 {g : Nat} {f : ssa.SsaFunction} (h : progR.functions.val[g]? = some f) : VerifiedFacts f := by
  rcases fn_cases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact .of_verify verified_0
  · exact .of_verify verified_1
  · exact .of_verify verified_2
  · exact .of_verify verified_3
  · exact .of_verify verified_4

/-! ## `check_function` -/

theorem checked_0 : opt.wf.check_function progR 0#usize = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals (conv_lhs => cbv)
  all_goals with_unfolding_all rfl

theorem checked_1 : opt.wf.check_function progR 1#usize = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals (conv_lhs => cbv)
  all_goals with_unfolding_all rfl

theorem checked_2 : opt.wf.check_function progR 2#usize = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals (conv_lhs => cbv)
  all_goals with_unfolding_all rfl

theorem checked_3 : opt.wf.check_function progR 3#usize = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals (conv_lhs => cbv)
  all_goals with_unfolding_all rfl

theorem checked_4 : opt.wf.check_function progR 4#usize = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals (conv_lhs => cbv)
  all_goals with_unfolding_all rfl

/-- **Every lowered function is typed** (`progStat_of`'s `wf`). -/
theorem wf_r10 (g : Nat) (f : ssa.SsaFunction) (h : progR.functions.val[g]? = some f) : WfTyped (sigsOf progR) f := by
  rcases fn_cases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact BeamcProofs.SsaSym.wfTyped_of_check_function checked_0 h
  · exact BeamcProofs.SsaSym.wfTyped_of_check_function checked_1 h
  · exact BeamcProofs.SsaSym.wfTyped_of_check_function checked_2 h
  · exact BeamcProofs.SsaSym.wfTyped_of_check_function checked_3 h
  · exact BeamcProofs.SsaSym.wfTyped_of_check_function checked_4 h

end BeamcProofs.Top.R10.SrcChecked
