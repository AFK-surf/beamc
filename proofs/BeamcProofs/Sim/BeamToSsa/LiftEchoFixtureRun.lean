import BeamcProofs.Sim.BeamToSsa.LiftEchoFixtureRows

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

theorem echoAnalysis (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftFunction.Prepared (echoLiftInput plan mc) echoInfo (echoAnalyzed (echoLiftInput plan mc)) := by
  let l := echoLiftInput plan mc
  rcases System.Platform.numBits_eq with bits | bits <;>
    refine ⟨vec (List.replicate 3 BeamcCore.Lift.ssa.program.NONE), echoSplit l, echoLayoutState l,
      echoEffects l, echoEffects l, echoHandlers l, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem echoFirstBlock (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (echoScheduled (echoLiftInput plan mc)) (echoLiftInput plan mc) 0#usize =
      ok (.Ok (), echoAfterInfo (echoLiftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

theorem echoReturnBlock (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (echoAfterInfo (echoLiftInput plan mc)) (echoLiftInput plan mc) 1#usize =
      ok (.Ok (), echoEmitted (echoLiftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

theorem echoEmitAll (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_all (echoAnalyzed (echoLiftInput plan mc)) (echoLiftInput plan mc) =
      ok (.Ok (), echoEmitted (echoLiftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
