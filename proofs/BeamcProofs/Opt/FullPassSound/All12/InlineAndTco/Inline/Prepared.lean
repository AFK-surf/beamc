import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.RunStates
import BeamcProofs.Opt.FullPassSound.All12.OptimizerFixture

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] inlineAtomTable

theorem checkInlined : opt.wf.check_program inlined.p = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem replaceEval : opt.opt_sroa_dualabi inlined inlineWitness = ok inlined := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem prepareEval : opt.opt_prepare_rounds inlined = ok prepared := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline
