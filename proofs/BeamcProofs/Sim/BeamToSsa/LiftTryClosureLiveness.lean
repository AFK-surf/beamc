import BeamcProofs.Sim.BeamToSsa.LiftTryClosureEffectChecks

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000
set_option pp.maxSteps 600

private def handled (raises isCaller : Bool) : FnLift :=
  { effects raises isCaller with
    entry_state := if isCaller then vec [some (vec []), some (vec []), some (vec [tryRow])]
      else vec [some (vec []), some (vec [])] }

def ready (raises isCaller : Bool) : FnLift :=
  { handled raises isCaller with
    live := if isCaller then vec [0#u64, 3#u64, 8#u64] else vec [0#u64, 1#u64] }

private theorem handled_ok (raises isCaller : Bool) :
    FnLift.handler_analysis (effects raises isCaller) (input raises) = ok (.Ok (), handled raises isCaller) := by
  cases isCaller
  · cases raises <;> rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  · rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl

private theorem live_ok (raises isCaller : Bool) :
    FnLift.liveness (handled raises isCaller) = ok (ready raises isCaller) := by
  cases isCaller
  · cases raises <;> rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  · rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl

theorem prepared (raises isCaller : Bool) :
    LiftFunction.Prepared (input raises) (info isCaller) (ready raises isCaller) :=
  ⟨labels, split raises isCaller, layout raises isCaller, effects raises isCaller,
    effects raises isCaller, handled raises isCaller, labels_ok raises, split_ok raises isCaller,
    layout_ok raises isCaller, effects_ok raises isCaller, pruned_ok raises isCaller,
    handled_ok raises isCaller, live_ok raises isCaller⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure
