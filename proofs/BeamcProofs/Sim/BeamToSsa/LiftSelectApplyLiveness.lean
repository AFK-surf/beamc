import BeamcProofs.Sim.BeamToSsa.LiftSelectApplyAnalysis

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.SelectApply

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private def handled (isCaller : Bool) : FnLift :=
  { effects isCaller with
    entry_state := vec (List.replicate (if isCaller then 5 else 2) (some (vec []))) (by
      cases isCaller <;> scalar_tac) }

def ready (isCaller : Bool) : FnLift :=
  { handled isCaller with
    live := if isCaller then vec [0#u64, 7#u64, 0#u64, 0#u64, 7#u64] else vec [0#u64, 1#u64] }

private theorem pruned (isCaller : Bool) :
    FnLift.prune_guard_failures (effects isCaller) input = ok (.Ok (), effects isCaller) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem handlers (isCaller : Bool) :
    FnLift.handler_analysis (effects isCaller) input = ok (.Ok (), handled isCaller) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem liveRegisters (isCaller : Bool) : FnLift.liveness (handled isCaller) = ok (ready isCaller) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem prepared (isCaller : Bool) : LiftFunction.Prepared input (info isCaller) (ready isCaller) := by
  obtain ⟨labelRows, blockRows, registerLayout⟩ := analyzed isCaller
  exact ⟨labels, split isCaller, layout isCaller, effects isCaller, effects isCaller, handled isCaller,
    labelRows, blockRows, registerLayout, effects_ok isCaller, pruned isCaller, handlers isCaller,
    liveRegisters isCaller⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.SelectApply
