import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.RunStates
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.ScalarEvaluation

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation
open scoped BeamcProofs.Opt.FullPassSound.InlineAndTco.ScalarEvaluation

set_option maxHeartbeats 4000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] inlineAtomTable

theorem preMainStable :
    opt.scalar_pre stable.p stable.fx 0#usize stable.st =
      ok (stable.p, stable.fx, stable.st) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Subsequent visits use the same scalar proof after recomputing executability. -/
theorem preMainNext :
    opt.scalar_pre collapsed.p collapsed.fx 0#usize collapsed.st =
      ok (stable.p, stable.fx, stable.st) := by
  have resetCollapsed : opt.facts.Facts.reset_exec_one collapsed.fx collapsed.p 0#usize =
      ok stable.fx := by
    rcases System.Platform.numBits_eq with h | h <;> cbv
  have resetStable : opt.facts.Facts.reset_exec_one stable.fx stable.p 0#usize =
      ok stable.fx := by
    rcases System.Platform.numBits_eq with h | h <;> cbv
  rw [opt.scalar_pre, resetCollapsed, bind_ok]
  rw [show collapsed.p = stable.p from rfl, show collapsed.st = stable.st from rfl]
  simpa only [opt.scalar_pre, resetStable, bind_ok] using preMainStable

end BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline
