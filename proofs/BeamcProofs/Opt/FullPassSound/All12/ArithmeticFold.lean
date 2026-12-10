import BeamcProofs.Opt.FullPassSound.All12.ArithmeticRun
import BeamcProofs.Opt.FullPassSound.All12.OptimizerFixture
import BeamcProofs.Opt.Extracted.ValidatedSteps

namespace BeamcProofs.Opt.FullPassSound.ProductionDriverStages

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] arithAtomTable

/-- Real Aeneas-extracted `opt.fold_one` (`opt.fold.fold_function` + `opt.rewrite.cleanup_then_schedule`)
evaluated on the arithmetic fixture: folds `ConstSmall 15 + ConstSmall 12` into
`ConstSmall 27` and eliminates the dead operand definitions. -/
theorem arithFold_eval :
    opt.fold_one arithFoldBeforeProg arithFoldInitFacts 0#usize
        BeamcProofs.Opt.Extracted.ValidatedSteps.offStats =
      ok (arithFoldAfterProg, arithFoldAfterFacts, BeamcProofs.Opt.Extracted.ValidatedSteps.offStats) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.ProductionDriverStages
