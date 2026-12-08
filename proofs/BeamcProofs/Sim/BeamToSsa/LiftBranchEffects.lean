import BeamcProofs.Sim.BeamToSsa.LiftBranchRows

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program

open scoped Evaluation
open Evaluation (replicateValTypes)

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted

namespace Branch

theorem analyzeEffects (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := liftInput plan mc
    FnLift.compute_effects (layout l) l = ok (.Ok (), effects l) ∧
    FnLift.prune_guard_failures (effects l) l = ok (.Ok (), effects l) ∧
    FnLift.handler_analysis (effects l) l = ok (.Ok (), handlers l) ∧
    FnLift.liveness (handlers l) = ok (analyzed l) := by
  dsimp only
  rcases System.Platform.numBits_eq with bits | bits <;> refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    conv_lhs => cbv
    first | with_unfolding_all rfl | finish_lift_reduction

end Branch

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
