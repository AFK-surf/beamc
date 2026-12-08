import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.PreFacts
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.ScalarEvaluation

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall

open Aeneas Aeneas.Std Result BeamcCore.Opt
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation
open scoped BeamcProofs.Opt.FullPassSound.InlineAndTco.ScalarEvaluation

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

end BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall
