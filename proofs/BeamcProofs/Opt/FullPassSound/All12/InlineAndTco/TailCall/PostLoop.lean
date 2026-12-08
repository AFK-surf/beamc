import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.RunStates
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.ScalarEvaluation

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall

open Aeneas Aeneas.Std Result BeamcCore.Opt
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation
open scoped BeamcProofs.Opt.FullPassSound.InlineAndTco.ScalarEvaluation

set_option maxHeartbeats 4000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] tcoAtomTable

theorem cleanupStable : opt.rewrite.cleanup tcoAfterFn = ok tcoAfterFn := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem licmStable : opt.licm.licm stable.p 0#usize stable.fx =
    ok (0#u32, stable.p, stable.fx) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem sinkStable : opt.sink.sink_boxes tcoAfterFn = ok (0#u32, tcoAfterFn) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall
