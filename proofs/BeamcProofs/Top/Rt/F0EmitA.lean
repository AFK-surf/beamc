import BeamcProofs.Top.Rt.Run

/-!
# The lift hop's witness: `f/1`, blocks 0 to 2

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

private theorem f0_block032 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block f0.scheduled input 0#usize = ok (.Ok (), f0.after0) := by
  check_fixture_stage

private theorem f0_block064 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block f0.scheduled input 0#usize = ok (.Ok (), f0.after0) := by
  check_fixture_stage

theorem f0_block0 :
    FnLift.lift_block f0.scheduled input 0#usize = ok (.Ok (), f0.after0) :=
  System.Platform.numBits_eq.elim f0_block032 f0_block064

private theorem f0_block132 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block f0.after0 input 1#usize = ok (.Ok (), f0.after1) := by
  check_fixture_stage

private theorem f0_block164 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block f0.after0 input 1#usize = ok (.Ok (), f0.after1) := by
  check_fixture_stage

theorem f0_block1 :
    FnLift.lift_block f0.after0 input 1#usize = ok (.Ok (), f0.after1) :=
  System.Platform.numBits_eq.elim f0_block132 f0_block164

private theorem f0_block232 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block f0.after1 input 2#usize = ok (.Ok (), f0.after2) := by
  check_fixture_stage

private theorem f0_block264 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block f0.after1 input 2#usize = ok (.Ok (), f0.after2) := by
  check_fixture_stage

theorem f0_block2 :
    FnLift.lift_block f0.after1 input 2#usize = ok (.Ok (), f0.after2) :=
  System.Platform.numBits_eq.elim f0_block232 f0_block264

end BeamcProofs.Top.Rt.F0
