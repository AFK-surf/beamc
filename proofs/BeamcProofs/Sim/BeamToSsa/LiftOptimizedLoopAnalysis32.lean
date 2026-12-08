import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopStates

/-! The loop example's analysis phases, evaluated on 32-bit platforms; the
64-bit half is in `LiftOptimizedLoopAnalysis`, split off to keep each
module's memory low. -/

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
theorem analysisNarrow (plan : LiftPlan) (mc : ssa.program.ModCtx) (bits : System.Platform.numBits = 32) :
    LiftFunction.Prepared (liftInput plan mc) info (analyzed (liftInput plan mc)) := by
  let l := liftInput plan mc
  refine ⟨vec (List.replicate 5 BeamcCore.Lift.ssa.program.NONE), split l, layout l,
    effects l, effects l, handlers l, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl


end Loop

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
