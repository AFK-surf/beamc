import BeamcProofs.Opt.FullPassSound.All12.DceStageExample
import BeamcProofs.Opt.Extracted.KernelEvalHelpers

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 1000000

namespace BeamcProofs.Opt.FullPassSound.CleanupStaticExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa Extracted
open Dce.ProductionExample
open KernelEval (k_prod_cases)
open scoped OptimizerFixture.Evaluation

theorem prune_preserves_entry : opt.rewrite.remove_unreachable beforeFn = ok beforeFn := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem merge_preserves_entry : opt.rewrite.merge_blocks beforeFn = ok (0#u32, beforeFn) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem retains_return : opt.rewrite.dce afterFn = ok afterFn := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem schedule_preserves_return :
    opt.rewrite.schedule_coalesce_adjacent_arith afterFn = ok (0#u32, afterFn) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

/-- Actual cleanup of the fixture removes its unused constant. -/
theorem cleanup_core_removes_constant : opt.rewrite.cleanup beforeFn = ok afterFn := by
  simp only [opt.rewrite.cleanup, prune_preserves_entry, merge_preserves_entry,
    removes_dead_constant, retains_return, bind_ok, k_prod_cases]

/-- The stage-boundary cleanup (with the scheduler) of the fixture. -/
theorem cleanup_removes_constant : opt.rewrite.cleanup_then_schedule beforeFn = ok afterFn := by
  simp only [opt.rewrite.cleanup_then_schedule, opt.rewrite.cleanup, prune_preserves_entry, merge_preserves_entry,
    removes_dead_constant, retains_return, schedule_preserves_return, bind_ok, k_prod_cases]

theorem after_verified : ssa.verify.verify_code afterFn = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem lower_output : ∃ target, CoreToFullSsa.program output external = some target :=
  ⟨_, by conv_lhs => cbv⟩

end BeamcProofs.Opt.FullPassSound.CleanupStaticExample
