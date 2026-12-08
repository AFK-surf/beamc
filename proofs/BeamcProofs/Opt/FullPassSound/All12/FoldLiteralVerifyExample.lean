import BeamcProofs.Opt.FullPassSound.All12.FoldLiteralRunExample
import BeamcProofs.Opt.FullPassSound.Dce.Closure
import BeamcProofs.Opt.Extracted.CoreToFullSsa

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 1000000

namespace BeamcProofs.Opt.FullPassSound.FoldLiteralExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa Extracted
open scoped OptimizerFixture.Evaluation

def external : Exports := fun _ _ _ => .undefined

theorem after_verified : ssa.verify.verify_code afterFn = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem declarations_check : Dce.checkClosureDeclarations input output = true := by
  cbv

theorem lower_before : ∃ source, CoreToFullSsa.program input external = some source :=
  ⟨_, by conv_lhs => cbv⟩

theorem lower_after : ∃ target, CoreToFullSsa.program output external = some target :=
  ⟨_, by conv_lhs => cbv⟩

end BeamcProofs.Opt.FullPassSound.FoldLiteralExample
