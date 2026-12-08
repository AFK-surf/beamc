import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval
import BeamcCore.Opt.Stages

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.ScalarEvaluation

open Aeneas Aeneas.Std Result BeamcCore.Opt

attribute [scoped cbv_opaque] opt.unbox.float_cmp_operands opt.sink.sinkable_dst

@[scoped cbv_eval] private theorem constSmallHasNoFloatCmp (v : ssa.ValId) (n : I64)
    (kinds : Slice opt.unbox.FKind) (flags : opt.util.BitSet) (facts : opt.facts.Facts)
    (fi : Usize) :
    opt.unbox.float_cmp_operands (.ConstSmall v n) kinds flags facts fi = ok none := rfl

@[scoped cbv_eval] private theorem redsCheckHasNoFloatCmp (cost : U32)
    (kinds : Slice opt.unbox.FKind) (flags : opt.util.BitSet) (facts : opt.facts.Facts)
    (fi : Usize) :
    opt.unbox.float_cmp_operands (.RedsCheck cost) kinds flags facts fi = ok none := rfl

@[scoped cbv_eval] private theorem constSmallHasNoBoxDst (v : ssa.ValId) (n : I64) :
    opt.sink.sinkable_dst (.ConstSmall v n) = ok none := rfl

@[scoped cbv_eval] private theorem redsCheckHasNoBoxDst (cost : U32) :
    opt.sink.sinkable_dst (.RedsCheck cost) = ok none := rfl

end BeamcProofs.Opt.FullPassSound.InlineAndTco.ScalarEvaluation
