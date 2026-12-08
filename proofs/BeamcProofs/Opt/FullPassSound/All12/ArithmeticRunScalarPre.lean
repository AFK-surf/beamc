import BeamcProofs.Opt.FullPassSound.All12.ArithmeticRun
import BeamcProofs.Opt.FullPassSound.All12.OptimizerFixture

namespace BeamcProofs.Opt.FullPassSound.RealOptimizeProgram

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound.ProductionDriverStages
open BeamcProofs.Opt.FullPassSound.OptimizerFixture

namespace ArithmeticRun

open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

attribute [local cbv_opaque] arithAtomTable
attribute [local cbv_opaque] opt.unbox.float_cmp_operands

@[local cbv_eval] private theorem constantHasNoFloatComparison (v : ssa.ValId) (n : I64)
    (kinds : Slice opt.unbox.FKind) (flags : opt.util.BitSet) (facts : opt.facts.Facts)
    (fi : Usize) :
    opt.unbox.float_cmp_operands (.ConstSmall v n) kinds flags facts fi = ok none := rfl

set_option maxHeartbeats 4000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

theorem scalarPreEval :
    opt.scalar_pre readyRun.p readyRun.fx 0#usize readyRun.st =
      ok (readyRun.p, readyRun.fx, readyRun.st) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end ArithmeticRun

end BeamcProofs.Opt.FullPassSound.RealOptimizeProgram
