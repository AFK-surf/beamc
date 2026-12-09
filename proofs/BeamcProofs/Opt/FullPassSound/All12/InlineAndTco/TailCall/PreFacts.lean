import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.RunStates
import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall

open Aeneas Aeneas.Std Result BeamcCore.Opt
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] tcoAtomTable

theorem resetFirst : opt.facts.Facts.reset_exec_one prepared.fx prepared.p 0#usize = ok prepared.fx := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem canonFirst : opt.fold.canon_cmps prepared.p 0#usize prepared.fx =
    ok (0#u32, prepared.p, prepared.fx) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem fixpointFirst : opt.fold.local_fixpoint prepared.p 0#usize prepared.fx =
    ok (true, prepared.fx) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem foldFirst : opt.fold.fold_function prepared.p 0#usize prepared.fx false =
    ok (prepared.p, prepared.fx) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem phiStable : opt.sroa.sroa_phis stable.p 0#usize stable.fx =
    ok (0#u32, stable.p, stable.fx) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall
