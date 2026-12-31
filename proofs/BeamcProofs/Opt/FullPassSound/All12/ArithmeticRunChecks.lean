import BeamcProofs.Opt.FullPassSound.All12.ArithmeticRun
import BeamcProofs.Opt.FullPassSound.All12.OptimizerFixture

namespace BeamcProofs.Opt.FullPassSound.RealOptimizeProgram

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound.ProductionDriverStages
open BeamcProofs.Opt.FullPassSound.OptimizerFixture

open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

attribute [local cbv_opaque] arithAtomTable

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

/-- Real Aeneas-extracted production validator `opt.wf.check_program` accepts
the well-formed `arithFoldBeforeProg`. -/
theorem realWfCheck_accepts_arithFoldBefore :
    opt.wf.check_program arithFoldBeforeProg = ok (core.result.Result.Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Real Aeneas-extracted production validator `opt.wf.check_program` rejects
`illFormedExportProg` (out-of-range export function id `99`). -/
theorem realWfCheck_rejects_illFormedExport_isErr :
    (do
      let r ← opt.wf.check_program illFormedExportProg
      match r with
      | .Ok () => ok false
      | .Err _ => ok true) = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem realWfCheck_accepts_arithFoldAfter :
    opt.wf.check_program arithFoldAfterProg = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.RealOptimizeProgram
