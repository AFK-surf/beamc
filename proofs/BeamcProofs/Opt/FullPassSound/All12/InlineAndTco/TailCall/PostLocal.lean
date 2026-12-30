import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.RunStates
import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall

open Aeneas Aeneas.Std Result BeamcCore.Opt
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] tcoAtomTable

theorem peepholeStable : opt.fold.peephole stable.p 0#usize stable.fx =
    ok (stable.p, stable.fx) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem gvnStable : opt.gvn.gvn stable.p 0#usize = ok (0#u32, stable.p) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem localFixpointStable : opt.fold.local_fixpoint stable.p 0#usize stable.fx =
    ok (true, stable.fx) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall
