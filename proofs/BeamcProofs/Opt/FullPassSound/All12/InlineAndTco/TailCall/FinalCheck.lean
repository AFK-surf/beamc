import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.FinalWf
import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall

open Aeneas Aeneas.Std Result BeamcCore.Opt
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] tcoAtomTable

theorem codeVerified : opt.verify_all stable.p = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem reductionsPreserved :
    opt.soft_rt_preserved stable.input_bad stable.p stable.origin.deref = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem verifyFinal : opt.opt_verify_final stable = ok true := by
  simp [opt.opt_verify_final, wellFormedFinal, codeVerified, reductionsPreserved, bind_ok]

end BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall
