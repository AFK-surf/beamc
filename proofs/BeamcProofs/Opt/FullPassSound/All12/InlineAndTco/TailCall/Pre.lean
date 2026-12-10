import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.PreFacts
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.ScalarEvaluation

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall

open Aeneas Aeneas.Std Result BeamcCore.Opt
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation
open scoped BeamcProofs.Opt.FullPassSound.InlineAndTco.ScalarEvaluation

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] tcoAtomTable

theorem preFirst :
    opt.scalar_pre prepared.p prepared.fx 0#usize prepared.st =
      ok (stable.p, stable.fx, stable.st) := by
  rw [opt.scalar_pre, resetFirst, bind_ok, canonFirst, bind_ok]
  change Aeneas.Std.bind (opt.fold.local_fixpoint prepared.p 0#usize prepared.fx) _ = _
  rw [fixpointFirst, bind_ok]
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem keepLoopReachability : opt.rewrite.remove_unreachable withLoopHeader = ok withLoopHeader := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem keepLoopBlocks : opt.rewrite.merge_blocks withLoopHeader = ok (0#u32, withLoopHeader) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem removeDeadLoopParameter : opt.rewrite.dce withLoopHeader = ok tcoAfterFn := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem cleanupCoreLoopHeader : opt.rewrite.cleanup withLoopHeader = ok tcoAfterFn := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem cleanupLoopHeader : opt.rewrite.cleanup_then_schedule withLoopHeader = ok tcoAfterFn := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall
