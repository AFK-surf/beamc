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
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted

namespace Branch

theorem dispatchSelect (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_instr (beforeSelect (liftInput plan mc)) (liftInput plan mc) 3#usize 1#usize =
      ok (.Ok 0#usize, afterSelect (liftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

theorem dispatchDefault (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_instr (beforeDefault (liftInput plan mc)) (liftInput plan mc) 5#usize 2#usize =
      ok (.Ok 0#usize, defaultReturn (liftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

theorem dispatchHit (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_instr (beforeHit (liftInput plan mc)) (liftInput plan mc) 8#usize 3#usize =
      ok (.Ok 0#usize, hitReturn (liftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

theorem dispatchReturnDefault (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_instr (defaultReturn (liftInput plan mc)) (liftInput plan mc) 6#usize 2#usize =
      ok (.Ok 0#usize, afterDefault (liftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

theorem dispatchReturnHit (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_instr (hitReturn (liftInput plan mc)) (liftInput plan mc) 9#usize 3#usize =
      ok (.Ok 0#usize, emitted (liftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

end Branch

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
