import BeamcProofs.Sim.BeamToSsa.LiftNestedRaiseEffects

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.NestedRaise

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

def handled : FnLift :=
  { effects with entry_state := vec [some (vec []), some (vec []), some (vec [outerRow, innerRow]), some (vec [outerRow])] }

theorem pruned : FnLift.prune_guard_failures effects input = ok (.Ok (), effects) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem handlers : FnLift.handler_analysis effects input = ok (.Ok (), handled) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.NestedRaise
