import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.RunStates
import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] inlineAtomTable

theorem foldFirst : opt.fold.fold_function prepared.p 0#usize collapsed.fx false =
    ok (prepared.p, collapsed.fx) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem cleanupCoreFirst : opt.rewrite.cleanup inlinedMain = ok inlineMainAfterFn := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem scheduleCollapsed :
    opt.rewrite.schedule_coalesce_adjacent_arith inlineMainAfterFn = ok (0#u32, inlineMainAfterFn) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline
