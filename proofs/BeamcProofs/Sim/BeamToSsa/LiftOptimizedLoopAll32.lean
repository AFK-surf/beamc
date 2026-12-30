import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopEmission

/-! The loop example's `lift_all`, evaluated on 32-bit platforms; the
64-bit half is in `LiftOptimizedLoopAll`, split off to keep each module's
memory low. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open scoped Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Loop
attribute [local cbv_eval] emitInfo emitJump emitFall emitBack

theorem emitAllNarrow (plan : LiftPlan) (mc : ssa.program.ModCtx) (bits : System.Platform.numBits = 32) :
    let l := liftInput plan mc
    FnLift.lift_all (analyzed l) l = ok (.Ok (), emitted l) := by
  dsimp only
  conv_lhs => cbv
  finish_lift_reduction


end Loop

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
