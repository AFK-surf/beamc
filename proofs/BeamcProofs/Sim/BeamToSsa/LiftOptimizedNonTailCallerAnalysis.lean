import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailCallerAnalysis32
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailCallerAnalysis64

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

theorem callerAnalysis (prep : Prepared) :
    LiftFunction.Prepared (input prep) (functionInfo true) (analyzed true (input prep)) :=
  System.Platform.numBits_eq.elim
    (fun bits => callerAnalysis32 bits prep) (fun bits => callerAnalysis64 bits prep)

end NonTailSum

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
