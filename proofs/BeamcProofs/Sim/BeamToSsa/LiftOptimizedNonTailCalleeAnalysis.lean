import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailRows

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450

namespace NonTailSum

theorem calleeAnalysis (prep : Prepared) :
    LiftFunction.Prepared (input prep) (functionInfo false) (analyzed false (input prep)) := by
  let l := input prep
  refine ⟨vec (List.replicate 5 ssa.program.NONE), split false l, layout false l,
    effects false l, effects false l, handlers false l, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end NonTailSum

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
