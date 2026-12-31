import BeamcProofs.Sim.BeamToSsa.LiftTryCallFixture

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

private theorem caller_verified32 (bits : System.Platform.numBits = 32) :
    ssa.verify.verify_function caller = ok (.Ok ()) := by
  conv_lhs => cbv

private theorem caller_verified64 (bits : System.Platform.numBits = 64) :
    ssa.verify.verify_function caller = ok (.Ok ()) := by
  conv_lhs => cbv

theorem caller_verified : ssa.verify.verify_function caller = ok (.Ok ()) :=
  System.Platform.numBits_eq.elim caller_verified32 caller_verified64

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
