import BeamcProofs.Opt.FullPassSound.All12.MultiPassModel
import BeamcProofs.Opt.Extracted.ForwardParamsStage

namespace BeamcProofs.Opt.FullPassSound.ForwardParams.ProductionExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open EmittedIsaYieldAndMultiPass
open scoped OptimizerFixture.Evaluation

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 600000

theorem before_verified : ssa.verify.verify_code afterRemoveUnreachableFn = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem after_verified : ssa.verify.verify_code afterForwardParamsFn = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

/-- The extracted routine forwards exactly one block parameter and removes
its edge copy. The source and result both pass the SSA verifier and lower. -/
theorem forward_params_stage (contract : ProgramPassContract) :
    opt.rewrite.forward_single_pred_params afterRemoveUnreachableFn =
      ok (1#u32, afterForwardParamsFn) ∧
    afterRemoveUnreachableFn ≠ afterForwardParamsFn ∧
    ssa.verify.verify_code afterRemoveUnreachableFn = ok 0#u8 ∧
    ssa.verify.verify_code afterForwardParamsFn = ok 0#u8 ∧
    CoreToFullSsa.program (mkCoreProg afterRemoveUnreachableFn) (fun _ _ _ => .undefined) =
      some afterRemoveUnreachableFullSsa ∧
    CoreToFullSsa.program (mkCoreProg afterForwardParamsFn) (fun _ _ _ => .undefined) =
      some afterForwardParamsFullSsa ∧
    ProductionOptStage contract afterRemoveUnreachableFullSsa afterForwardParamsFullSsa := by
  refine ⟨multiPass_forward_params_run, afterRemoveUnreachable_ne_afterForwardParams,
    before_verified, after_verified, afterRemoveUnreachable_lower, afterForwardParams_lower, ?_⟩
  apply ProductionOptStage.ofForwardParamsVerified (fi := 0#usize)
    (input := mkCoreProg afterRemoveUnreachableFn)
    (atoms := (mkCoreProg afterRemoveUnreachableFn).atom_table) (exportName := 1#u32)
    rfl rfl multiPass_forward_params_run afterRemoveUnreachable_lower
  have installed :
      { mkCoreProg afterRemoveUnreachableFn with
        functions := (mkCoreProg afterRemoveUnreachableFn).functions.set 0#usize afterForwardParamsFn } =
        mkCoreProg afterForwardParamsFn := by
    rfl
  rw [installed]
  exact afterForwardParams_lower

end BeamcProofs.Opt.FullPassSound.ForwardParams.ProductionExample
