import BeamcCore.Opt.Stages
import BeamcProofs.Opt.FullPassSound.All12.FoldLiteralRunExample

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 1000000

namespace BeamcProofs.Opt.FullPassSound.FoldLiteralExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open scoped OptimizerFixture.Evaluation

def witnesses : Slice witness.FuncFactsWitness := (vector []).deref

theorem checked_facts : opt.facts.check input witnesses = ok initialFacts := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem before_verified : ssa.verify.verify_code beforeFn = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem program_verified : opt.wf.check_program input = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv

end BeamcProofs.Opt.FullPassSound.FoldLiteralExample
