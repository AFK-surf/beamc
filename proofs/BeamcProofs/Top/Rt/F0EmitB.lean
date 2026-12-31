import BeamcProofs.Top.Rt.Run

/-!
# The lift hop's witness: `f/1`, blocks 3 and 4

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

private theorem f0_block332 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block f0.after2 input 3#usize = ok (.Ok (), f0.after3) := by
  check_fixture_stage

private theorem f0_block364 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block f0.after2 input 3#usize = ok (.Ok (), f0.after3) := by
  check_fixture_stage

theorem f0_block3 :
    FnLift.lift_block f0.after2 input 3#usize = ok (.Ok (), f0.after3) :=
  System.Platform.numBits_eq.elim f0_block332 f0_block364

private theorem f0_block432 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block f0.after3 input 4#usize = ok (.Ok (), f0.after4) := by
  check_fixture_stage

private theorem f0_block464 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block f0.after3 input 4#usize = ok (.Ok (), f0.after4) := by
  check_fixture_stage

theorem f0_block4 :
    FnLift.lift_block f0.after3 input 4#usize = ok (.Ok (), f0.after4) :=
  System.Platform.numBits_eq.elim f0_block432 f0_block464

end BeamcProofs.Top.Rt.F0
