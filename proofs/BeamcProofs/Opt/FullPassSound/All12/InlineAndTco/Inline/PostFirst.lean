import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.RunStates
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.ScalarEvaluation

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation
open scoped BeamcProofs.Opt.FullPassSound.InlineAndTco.ScalarEvaluation

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] inlineAtomTable

theorem postMainFirst :
    opt.scalar_post collapsed.p collapsed.fx 0#usize collapsed.st =
      ok (collapsed.p, collapsed.fx, collapsed.st) := by
  rcases System.Platform.numBits_eq with h | h
  all_goals
    conv_lhs => cbv
    rfl

end BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline
