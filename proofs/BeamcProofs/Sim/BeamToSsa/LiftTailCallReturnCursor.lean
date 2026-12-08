import BeamcProofs.Sim.BeamToSsa.LiftLiteral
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
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted

namespace TailCall

theorem calleeStarted (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftLiteral.BlockStarts (calleeAfterInfo (calleeInput plan mc)) 1#usize
      (returnCursor plan mc, 7#usize) := by
  unfold LiftLiteral.BlockStarts
  refine ⟨vec [none, none, none], ?_, ?_⟩
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      with_unfolding_all rfl

theorem calleeReturnSteps (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftCfgSim.EmissionSteps (calleeInput plan mc) 1#usize
      (returnCursor plan mc, 7#usize) (calleeEmitted plan mc, 8#usize) := by
  refine .next (skip := 0#usize) .refl ?_ ?_ rfl
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

theorem calleeReturnDone (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftCfgSim.blockBody (calleeInput plan mc) 1#usize (calleeEmitted plan mc, 8#usize) =
      ok (.done (.Ok (), calleeEmitted plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end TailCall

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
