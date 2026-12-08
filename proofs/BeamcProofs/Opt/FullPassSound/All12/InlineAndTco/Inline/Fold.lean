import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.RunStates
import BeamcProofs.Opt.FullPassSound.All12.OptimizerFixture

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option maxHeartbeats 4000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] inlineAtomTable

theorem checkInput : opt.wf.check_program inlineBeforeProg = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem foldEval : opt.opt_fold begun = ok folded := by
  rcases System.Platform.numBits_eq with h | h <;> cbv
end BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline
