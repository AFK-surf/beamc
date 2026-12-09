import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.Setup
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.Apply
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.Prepared
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.Rounds
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.Finish

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound.OptimizerFixture
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgram (emptyProgramWitness)

/-- Check the full optimizer run using only the tail-call fixtures. -/
theorem withStats_eval :
    opt.optimize_program_with_stats tcoBeforeProg emptyProgramWitness =
      ok (core.result.Result.Ok (tcoAfterProg, tcoExpectedStats)) := by
  have foldCheck : opt.opt_checkpoint folded = ok folded :=
    checkpointOfCheck checkInput
  have tcoCheck : opt.opt_checkpoint converted = ok converted :=
    checkpointOfCheck checkConverted
  have active : opt.rounds_enabled prepared = ok true := by
    have skip : opt.skip prepared = ok false := rfl
    simp [opt.rounds_enabled, skip, bind_ok]
  exact optimizeProgramOfStages checkInput beginEval foldEval foldCheck
    tcoEval tcoCheck replaceEval tcoCheck prepareEval
    active roundsEval finishEval

end BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall
