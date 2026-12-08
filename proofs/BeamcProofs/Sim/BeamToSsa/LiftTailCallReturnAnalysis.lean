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

theorem calleeAnalysis (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftFunction.Prepared (calleeInput plan mc) calleeInfo (calleeAnalyzed (calleeInput plan mc)) := by
  let l := calleeInput plan mc
  rcases System.Platform.numBits_eq with bits | bits <;>
    refine ⟨vec (List.replicate 5 BeamcCore.Lift.ssa.program.NONE), calleeSplit l, calleeLayout l,
      calleeEffects l, calleeEffects l, calleeHandlers l, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end TailCall

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
