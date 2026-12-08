import BeamcProofs.Sim.BeamToSsa.LiftBranchBlockEmission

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

namespace Branch

attribute [local cbv_eval] emitInfoBlock emitSelectBlock emitDefaultBlock emitHitBlock

theorem emitAll64 (bits : System.Platform.numBits = 64) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := liftInput plan mc
    FnLift.lift_all (analyzed l) l = ok (.Ok (), emitted l) := by
  dsimp only
  conv_lhs => cbv
  finish_lift_reduction

end Branch

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
