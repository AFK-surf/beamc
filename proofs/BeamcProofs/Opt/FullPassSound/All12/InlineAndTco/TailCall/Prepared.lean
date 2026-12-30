import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.RunStates
import BeamcProofs.Opt.FullPassSound.All12.OptimizerFixture

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgram (emptyProgramWitness)
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] tcoAtomTable

theorem checkConverted : opt.wf.check_program converted.p = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem replaceEval : opt.opt_sroa_dualabi converted emptyProgramWitness = ok converted := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem prepareEval : opt.opt_prepare_rounds converted = ok prepared := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall
