import BeamcProofs.Top.Rt.Run

/-!
# The lift hop's witness: `f/1`, the verifier

Each equation is one stage of the extracted lifter, evaluated on each host word width.
-/

namespace BeamcProofs.Top.Rt.F0

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture (vec)
open BeamcProofs.Top.Rt BeamcProofs.Top.Rt.Data BeamcProofs.Top.Rt.States BeamcProofs.Top.Rt.Run
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

private theorem f0_verified32 (bits : System.Platform.numBits = 32) :
    ssa.verify.verify_function fn0 = ok (.Ok ()) := by
  check_fixture_stage

private theorem f0_verified64 (bits : System.Platform.numBits = 64) :
    ssa.verify.verify_function fn0 = ok (.Ok ()) := by
  check_fixture_stage

theorem f0_verified :
    ssa.verify.verify_function fn0 = ok (.Ok ()) :=
  System.Platform.numBits_eq.elim f0_verified32 f0_verified64

end BeamcProofs.Top.Rt.F0
