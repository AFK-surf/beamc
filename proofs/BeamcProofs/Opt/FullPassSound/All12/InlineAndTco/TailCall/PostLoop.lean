import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.RunStates
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.ScalarEvaluation
import BeamcProofs.Opt.Extracted.ValidatedSteps

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall

open Aeneas Aeneas.Std Result BeamcCore.Opt
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation
open scoped BeamcProofs.Opt.FullPassSound.InlineAndTco.ScalarEvaluation

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] tcoAtomTable

theorem cleanupCoreStable : opt.rewrite.cleanup tcoAfterFn = ok tcoAfterFn := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem scheduleStable :
    opt.rewrite.schedule_coalesce_adjacent_arith tcoAfterFn = ok (0#u32, tcoAfterFn) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem cleanupStable {st : opt.OptStats} (off : st.opt_verify_on = false) :
    opt.rewrite.cleanup_then_schedule tcoAfterFn st = ok (tcoAfterFn, st) :=
  BeamcProofs.Opt.Extracted.ValidatedSteps.cleanup_then_schedule_off off cleanupCoreStable scheduleStable

theorem licmStable : opt.licm.licm stable.p 0#usize stable.fx =
    ok (0#u32, stable.p, stable.fx) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem sinkStable : opt.sink.sink_boxes tcoAfterFn = ok (0#u32, tcoAfterFn) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem dceStable : opt.rewrite.dce tcoAfterFn = ok tcoAfterFn := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall
