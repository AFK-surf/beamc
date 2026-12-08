import BeamcProofs.Sim.BeamToSsa.LiftTailCallRows

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TailCall

open Aeneas Aeneas.Std Result
open BeamcCore.Lift BeamcCore.Opt beamc_core BeamcCore.Lift.ssa.program
open ssa.lift (FnLift LiftInput)
open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem analyzeCallee (table : ssa.atoms.AtomTable) :
    let l := inputFromAtoms table
    LiftFunction.Prepared l (functionInfo false) (analyzedState false l) := by
  let l := inputFromAtoms table
  refine ⟨initialLabels, splitState false l, layoutState false l,
    effectState false l, effectState false l, handlerState false l,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TailCall
