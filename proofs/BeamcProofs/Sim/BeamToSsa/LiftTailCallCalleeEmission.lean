import BeamcProofs.Sim.BeamToSsa.LiftTailCallRows

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TailCall

open Aeneas Aeneas.Std Result
open BeamcCore.Lift BeamcCore.Opt beamc_core BeamcCore.Lift.ssa.program
open ssa.lift (FnLift LiftInput)
open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem emitCallee32 (bits : System.Platform.numBits = 32)
    (table : ssa.atoms.AtomTable) :
    let l := inputFromAtoms table
    FnLift.lift_all (analyzedState false l) l = ok (.Ok (), emittedState false l) := by
  dsimp only
  conv_lhs => cbv
  finish_lift_reduction

theorem emitCallee64 (bits : System.Platform.numBits = 64)
    (table : ssa.atoms.AtomTable) :
    let l := inputFromAtoms table
    FnLift.lift_all (analyzedState false l) l = ok (.Ok (), emittedState false l) := by
  dsimp only
  conv_lhs => cbv
  finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TailCall
