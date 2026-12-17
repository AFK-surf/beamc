import BeamcProofs.Opt.FullPassSound.All12.FoldLiteralVerifyExample
import BeamcProofs.Opt.Extracted.KernelEvalHelpers
import BeamcProofs.Opt.Extracted.ValidatedSteps

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 1000000

namespace BeamcProofs.Opt.FullPassSound.OptFoldExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted FoldLiteralExample
open EmittedIsaYieldAndMultiPass (mkCoreProg)
open KernelEval (k_prod_cases)
open scoped OptimizerFixture.Evaluation

def cleanedFn : ssa.SsaFunction :=
  { afterFn with blocks := vector [row (vector [folded])] }

def cleaned : ssa.SsaProgram := mkCoreProg cleanedFn

theorem prune_preserves_block : opt.rewrite.remove_unreachable afterFn = ok afterFn := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem merge_preserves_block : opt.rewrite.merge_blocks afterFn = ok (0#u32, afterFn) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem dce_removes_raw : opt.rewrite.dce afterFn = ok cleanedFn := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem dce_keeps_result : opt.rewrite.dce cleanedFn = ok cleanedFn := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem schedule_keeps_result :
    opt.rewrite.schedule_coalesce_adjacent_arith cleanedFn = ok (0#u32, cleanedFn) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem cleanup_core_removes_raw : opt.rewrite.cleanup afterFn = ok cleanedFn := by
  simp only [opt.rewrite.cleanup, prune_preserves_block, merge_preserves_block, dce_removes_raw,
    dce_keeps_result, bind_ok, k_prod_cases]

theorem cleanup_removes_raw {st : opt.OptStats} (off : st.opt_verify_on = false) :
    opt.rewrite.cleanup_then_schedule afterFn st = ok (cleanedFn, st) :=
  ValidatedSteps.cleanup_then_schedule_off off cleanup_core_removes_raw schedule_keeps_result

theorem cleaned_verified : ssa.verify.verify_code cleanedFn = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem lower_cleaned : ∃ target, CoreToFullSsa.program (funIndex := none) cleaned external = some target :=
  ⟨_, by conv_lhs => cbv⟩

end BeamcProofs.Opt.FullPassSound.OptFoldExample
