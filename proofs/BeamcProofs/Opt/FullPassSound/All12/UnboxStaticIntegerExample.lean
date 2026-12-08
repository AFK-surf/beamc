import BeamcProofs.Opt.FullPassSound.All12.UnboxStaticFactsExample

namespace BeamcProofs.Opt.FullPassSound.UnboxStaticExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.Extracted.UnboxScalar
open scoped OptimizerFixture.Evaluation

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 1000000

theorem integer_run :
    opt.unbox.unbox_ints intPhiProg 0#usize initialFacts = ok (1#u32, intPhiTargetProg, updatedFacts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end BeamcProofs.Opt.FullPassSound.UnboxStaticExample
