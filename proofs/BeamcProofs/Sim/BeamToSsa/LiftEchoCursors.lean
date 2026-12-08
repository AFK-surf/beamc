import BeamcProofs.Sim.BeamToSsa.LiftEchoFixtureRows
import BeamcProofs.Sim.BeamToSsa.LiftLiteral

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

theorem echoStarted (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftLiteral.BlockStarts (echoAfterInfo (echoLiftInput plan mc)) 1#usize
      (echoReturnCursor (echoLiftInput plan mc), 3#usize) := by
  unfold LiftLiteral.BlockStarts
  refine ⟨vec [none, none, none], ?_, ?_⟩
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      with_unfolding_all rfl

theorem echoReturnSteps (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := echoLiftInput plan mc
    LiftCfgSim.EmissionSteps l 1#usize (echoReturnCursor l, 3#usize) (echoEmitted l, 4#usize) := by
  dsimp only
  refine .next (skip := 0#usize) .refl ?_ ?_ rfl
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

theorem echoReturnDone (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := echoLiftInput plan mc
    LiftCfgSim.blockBody l 1#usize (echoEmitted l, 4#usize) = ok (.done (.Ok (), echoEmitted l)) := by
  dsimp only
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
