import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailRows

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450

namespace NonTailSum

theorem callerAnalysis32 (bits : System.Platform.numBits = 32) (prep : Prepared) :
    LiftFunction.Prepared (input prep) (functionInfo true) (analyzed true (input prep)) := by
  let l := input prep
  refine ⟨vec (List.replicate 5 ssa.program.NONE), split true l, layout true l,
    effects true l, effects true l, handlers true l, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    conv_lhs => cbv
    first | with_unfolding_all rfl | finish_lift_reduction

end NonTailSum

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
