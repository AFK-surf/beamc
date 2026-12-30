import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.RunStates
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

theorem specStable : opt.scalar_spec stable 0#usize = ok stable := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem specScanStable : opt.spec.spec_loops stable.p 0#usize stable.fx stable.no_spec =
    ok (alloc.vec.Vec.new Usize, stable.p, stable.fx) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall
