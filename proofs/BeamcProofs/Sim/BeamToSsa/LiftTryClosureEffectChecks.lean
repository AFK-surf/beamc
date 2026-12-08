import BeamcProofs.Sim.BeamToSsa.LiftTryClosureEffects

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000
set_option pp.maxSteps 600

private theorem callee_effects (raises : Bool) :
    FnLift.compute_effects (layout raises false) (input raises) = ok (.Ok (), effects raises false) := by
  cases raises <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem effects_ok (raises isCaller : Bool) :
    FnLift.compute_effects (layout raises isCaller) (input raises) = ok (.Ok (), effects raises isCaller) := by
  cases isCaller
  · exact callee_effects raises
  · exact caller_effects raises

theorem pruned_ok (raises isCaller : Bool) :
    FnLift.prune_guard_failures (effects raises isCaller) (input raises) = ok (.Ok (), effects raises isCaller) := by
  cases isCaller
  · cases raises <;> rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  · rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl


end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure
