import BeamcProofs.Opt.FullPassSound.All12.ArithmeticRun
import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval

namespace BeamcProofs.Opt.FullPassSound.RealOptimizeProgram

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound.ProductionDriverStages

namespace ArithmeticRun

open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

attribute [local cbv_opaque] arithAtomTable
attribute [local cbv_opaque] opt.sink.sinkable_dst

@[local cbv_eval] private theorem constantHasNoBoxDestination (v : ssa.ValId) (n : I64) :
    opt.sink.sinkable_dst (.ConstSmall v n) = ok none := rfl

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

theorem scalarPostEval :
    opt.scalar_post readyRun.p readyRun.fx 0#usize readyRun.st =
      ok (readyRun.p, readyRun.fx, readyRun.st) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem scalarSpecEval : opt.scalar_spec readyRun 0#usize = ok readyRun := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end ArithmeticRun

end BeamcProofs.Opt.FullPassSound.RealOptimizeProgram
