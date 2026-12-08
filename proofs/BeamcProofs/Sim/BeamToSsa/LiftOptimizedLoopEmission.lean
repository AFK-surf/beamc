import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopStates

/-! The loop example's block emission, evaluated. -/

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
theorem dispatchJump (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_instr (beforeJump (liftInput plan mc)) (liftInput plan mc) 3#usize 1#usize =
      ok (.Ok 0#usize, afterJump (liftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

theorem dispatchBack (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_instr (beforeBack (liftInput plan mc)) (liftInput plan mc) 6#usize 3#usize =
      ok (.Ok 0#usize, emitted (liftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

attribute [local cbv_eval] dispatchJump dispatchBack

theorem emitInfo (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (scheduled (liftInput plan mc)) (liftInput plan mc) 0#usize =
      ok (.Ok (), afterInfo (liftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

theorem emitJump (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (afterInfo (liftInput plan mc)) (liftInput plan mc) 1#usize =
      ok (.Ok (), afterJump (liftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

theorem emitFall (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (afterJump (liftInput plan mc)) (liftInput plan mc) 2#usize =
      ok (.Ok (), afterFall (liftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

theorem emitBack (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (afterFall (liftInput plan mc)) (liftInput plan mc) 3#usize =
      ok (.Ok (), emitted (liftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction
