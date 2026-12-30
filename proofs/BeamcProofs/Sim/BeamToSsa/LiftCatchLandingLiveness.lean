import BeamcProofs.Sim.BeamToSsa.LiftCatchLandingAnalysis

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchExample

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput Eff)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

theorem prune_ok : FnLift.prune_guard_failures effects input = ok (.Ok (), effects) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem handlers_ok : FnLift.handler_analysis effects input = ok (.Ok (), handlers) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem live_ok : FnLift.liveness handlers = ok analyzed := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem prepared : LiftFunction.Prepared input info analyzed := by
  refine ⟨labels, split, layout, effects, effects, handlers, ?_, split_ok, layout_ok, effects_ok,
    prune_ok, handlers_ok, live_ok⟩
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchExample
