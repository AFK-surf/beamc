import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.RunStates
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.DriverSteps
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Inline.FinalCheck

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgram (emptyProgramWitness)
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] inlineAtomTable

private theorem finishStep0 : opt.opt_finish_loop.body stable 0#usize = ok (.cont (stable, 1#usize)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem finishStep1 : opt.opt_finish_loop.body stable 1#usize = ok (.cont (stable, 2#usize)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem flagsEval : opt.opt_finish_flags stable inlineWitness = ok stable := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem finishEval : opt.opt_finish stable inlineBeforeProg inlineWitness =
    ok (inlineAfterProg, inlineExpectedStats) := by
  have length : stable.p.functions.length = 2 := rfl
  have outside : ¬(2#usize : Usize) < stable.p.functions.len := by scalar_tac
  exact finishFromEnd ((finishLoopNext finishStep0).trans (finishLoopNext finishStep1)) outside rfl flagsEval verifyFinal rfl

end BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline
