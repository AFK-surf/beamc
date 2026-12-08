import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.RunStates
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.DriverSteps
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.FinalCheck

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgram (emptyProgramWitness)
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option maxHeartbeats 4000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] tcoAtomTable

private theorem finishStep0 : opt.opt_finish_loop.body stable 0#usize = ok (.cont (stable, 1#usize)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem flagsEval : opt.opt_finish_flags stable emptyProgramWitness = ok stable := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem finishEval : opt.opt_finish stable tcoBeforeProg emptyProgramWitness =
    ok (tcoAfterProg, tcoExpectedStats) := by
  have length : stable.p.functions.length = 1 := rfl
  have outside : ¬(1#usize : Usize) < stable.p.functions.len := by scalar_tac
  exact finishFromEnd (finishLoopNext finishStep0) outside rfl flagsEval verifyFinal rfl

end BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall
