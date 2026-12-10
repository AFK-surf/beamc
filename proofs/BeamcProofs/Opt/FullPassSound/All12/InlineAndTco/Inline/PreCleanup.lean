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

theorem noPhisFirst : opt.sroa.sroa_phis collapsed.p 0#usize collapsed.fx =
    ok (0#u32, collapsed.p, collapsed.fx) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem noUnboxFirst : opt.unbox.unbox collapsed.p 0#usize collapsed.fx =
    ok (0#u32, collapsed.p, collapsed.fx) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem cleanupCollapsed : opt.rewrite.cleanup_then_schedule inlineMainAfterFn = ok inlineMainAfterFn := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline
