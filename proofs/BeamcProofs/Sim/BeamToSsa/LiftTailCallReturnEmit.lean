import BeamcProofs.Sim.BeamToSsa.LiftTailCallReturnData

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program

open scoped Evaluation
open Evaluation (replicateValTypes)

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted

namespace TailCall

theorem calleeEmitAll (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_all (calleeAnalyzed (calleeInput plan mc)) (calleeInput plan mc) =
      ok (.Ok (), calleeEmitted plan mc) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

end TailCall

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
