import BeamcProofs.Top.Rt.Run

/-!
# The lift hop's witness: `f/1`, the analysis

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

private theorem f0_split32 (bits : System.Platform.numBits = 32) :
    FnLift.split_blocks (LiftFunction.initialState input info0 labels) input = ok (.Ok (), f0.split) := by
  check_fixture_stage

private theorem f0_split64 (bits : System.Platform.numBits = 64) :
    FnLift.split_blocks (LiftFunction.initialState input info0 labels) input = ok (.Ok (), f0.split) := by
  check_fixture_stage

theorem f0_split :
    FnLift.split_blocks (LiftFunction.initialState input info0 labels) input = ok (.Ok (), f0.split) :=
  System.Platform.numBits_eq.elim f0_split32 f0_split64

private theorem f0_layout32 (bits : System.Platform.numBits = 32) :
    FnLift.compute_layout f0.split input = ok f0.layout := by
  check_fixture_stage

private theorem f0_layout64 (bits : System.Platform.numBits = 64) :
    FnLift.compute_layout f0.split input = ok f0.layout := by
  check_fixture_stage

theorem f0_layout :
    FnLift.compute_layout f0.split input = ok f0.layout :=
  System.Platform.numBits_eq.elim f0_layout32 f0_layout64

private theorem f0_pruned32 (bits : System.Platform.numBits = 32) :
    FnLift.prune_guard_failures f0.effects input = ok (.Ok (), f0.pruned) := by
  check_fixture_stage

private theorem f0_pruned64 (bits : System.Platform.numBits = 64) :
    FnLift.prune_guard_failures f0.effects input = ok (.Ok (), f0.pruned) := by
  check_fixture_stage

theorem f0_pruned :
    FnLift.prune_guard_failures f0.effects input = ok (.Ok (), f0.pruned) :=
  System.Platform.numBits_eq.elim f0_pruned32 f0_pruned64

private theorem f0_handled32 (bits : System.Platform.numBits = 32) :
    FnLift.handler_analysis f0.pruned input = ok (.Ok (), f0.handled) := by
  check_fixture_stage

private theorem f0_handled64 (bits : System.Platform.numBits = 64) :
    FnLift.handler_analysis f0.pruned input = ok (.Ok (), f0.handled) := by
  check_fixture_stage

theorem f0_handled :
    FnLift.handler_analysis f0.pruned input = ok (.Ok (), f0.handled) :=
  System.Platform.numBits_eq.elim f0_handled32 f0_handled64

private theorem f0_live32 (bits : System.Platform.numBits = 32) :
    FnLift.liveness f0.handled = ok f0.ready := by
  check_fixture_stage

private theorem f0_live64 (bits : System.Platform.numBits = 64) :
    FnLift.liveness f0.handled = ok f0.ready := by
  check_fixture_stage

theorem f0_live :
    FnLift.liveness f0.handled = ok f0.ready :=
  System.Platform.numBits_eq.elim f0_live32 f0_live64

end BeamcProofs.Top.Rt.F0
