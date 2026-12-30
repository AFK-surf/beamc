import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.RunStates
import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] inlineAtomTable

theorem resetFirst : opt.facts.Facts.reset_exec_one prepared.fx prepared.p 0#usize = ok prepared.fx := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem canonFirst : opt.fold.canon_cmps prepared.p 0#usize prepared.fx =
    ok (0#u32, prepared.p, prepared.fx) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Forward the callee's constant through the copied return join. -/
theorem fixpointFirst : opt.fold.local_fixpoint prepared.p 0#usize prepared.fx =
    ok (true, collapsed.fx) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline
