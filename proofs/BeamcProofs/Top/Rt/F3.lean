import BeamcProofs.Top.Rt.Run

/-!
# The lift hop's witness: `module_info/1`, its lift

Each equation is one stage of the extracted lifter, evaluated on each host word width.
-/

namespace BeamcProofs.Top.Rt.F3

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

private theorem f3_split32 (bits : System.Platform.numBits = 32) :
    FnLift.split_blocks (LiftFunction.initialState input info3 labels) input = ok (.Ok (), f3.split) := by
  check_fixture_stage

private theorem f3_split64 (bits : System.Platform.numBits = 64) :
    FnLift.split_blocks (LiftFunction.initialState input info3 labels) input = ok (.Ok (), f3.split) := by
  check_fixture_stage

theorem f3_split :
    FnLift.split_blocks (LiftFunction.initialState input info3 labels) input = ok (.Ok (), f3.split) :=
  System.Platform.numBits_eq.elim f3_split32 f3_split64

private theorem f3_layout32 (bits : System.Platform.numBits = 32) :
    FnLift.compute_layout f3.split input = ok f3.layout := by
  check_fixture_stage

private theorem f3_layout64 (bits : System.Platform.numBits = 64) :
    FnLift.compute_layout f3.split input = ok f3.layout := by
  check_fixture_stage

theorem f3_layout :
    FnLift.compute_layout f3.split input = ok f3.layout :=
  System.Platform.numBits_eq.elim f3_layout32 f3_layout64

private theorem f3_pruned32 (bits : System.Platform.numBits = 32) :
    FnLift.prune_guard_failures f3.effects input = ok (.Ok (), f3.pruned) := by
  check_fixture_stage

private theorem f3_pruned64 (bits : System.Platform.numBits = 64) :
    FnLift.prune_guard_failures f3.effects input = ok (.Ok (), f3.pruned) := by
  check_fixture_stage

theorem f3_pruned :
    FnLift.prune_guard_failures f3.effects input = ok (.Ok (), f3.pruned) :=
  System.Platform.numBits_eq.elim f3_pruned32 f3_pruned64

private theorem f3_handled32 (bits : System.Platform.numBits = 32) :
    FnLift.handler_analysis f3.pruned input = ok (.Ok (), f3.handled) := by
  check_fixture_stage

private theorem f3_handled64 (bits : System.Platform.numBits = 64) :
    FnLift.handler_analysis f3.pruned input = ok (.Ok (), f3.handled) := by
  check_fixture_stage

theorem f3_handled :
    FnLift.handler_analysis f3.pruned input = ok (.Ok (), f3.handled) :=
  System.Platform.numBits_eq.elim f3_handled32 f3_handled64

private theorem f3_live32 (bits : System.Platform.numBits = 32) :
    FnLift.liveness f3.handled = ok f3.ready := by
  check_fixture_stage

private theorem f3_live64 (bits : System.Platform.numBits = 64) :
    FnLift.liveness f3.handled = ok f3.ready := by
  check_fixture_stage

theorem f3_live :
    FnLift.liveness f3.handled = ok f3.ready :=
  System.Platform.numBits_eq.elim f3_live32 f3_live64

private theorem f3_effects32 (bits : System.Platform.numBits = 32) :
    FnLift.compute_effects f3.layout input = ok (.Ok (), f3.effects) := by
  check_fixture_stage

private theorem f3_effects64 (bits : System.Platform.numBits = 64) :
    FnLift.compute_effects f3.layout input = ok (.Ok (), f3.effects) := by
  check_fixture_stage

theorem f3_effects :
    FnLift.compute_effects f3.layout input = ok (.Ok (), f3.effects) :=
  System.Platform.numBits_eq.elim f3_effects32 f3_effects64

private theorem f3_block032 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block f3.scheduled input 0#usize = ok (.Ok (), f3.after0) := by
  check_fixture_stage

private theorem f3_block064 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block f3.scheduled input 0#usize = ok (.Ok (), f3.after0) := by
  check_fixture_stage

theorem f3_block0 :
    FnLift.lift_block f3.scheduled input 0#usize = ok (.Ok (), f3.after0) :=
  System.Platform.numBits_eq.elim f3_block032 f3_block064

private theorem f3_block132 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block f3.after0 input 1#usize = ok (.Ok (), f3.after1) := by
  check_fixture_stage

private theorem f3_block164 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block f3.after0 input 1#usize = ok (.Ok (), f3.after1) := by
  check_fixture_stage

theorem f3_block1 :
    FnLift.lift_block f3.after0 input 1#usize = ok (.Ok (), f3.after1) :=
  System.Platform.numBits_eq.elim f3_block132 f3_block164

theorem f3_prepared : LiftFunction.Prepared input info3 f3.ready :=
  ⟨labels, f3.split, f3.layout, f3.effects, f3.pruned, f3.handled, labels_made, f3_split, f3_layout, f3_effects,
    f3_pruned, f3_handled, f3_live⟩

section
attribute [local cbv_opaque] FnLift.lift_all_loop2

private theorem f3_start32 (bits : System.Platform.numBits = 32) :
    FnLift.lift_all f3.ready input = loop (LiftCfgSim.functionBody input 2#usize) (f3.scheduled, 0#usize) := by
  check_fixture_stage

private theorem f3_start64 (bits : System.Platform.numBits = 64) :
    FnLift.lift_all f3.ready input = loop (LiftCfgSim.functionBody input 2#usize) (f3.scheduled, 0#usize) := by
  check_fixture_stage

theorem f3_start :
    FnLift.lift_all f3.ready input = loop (LiftCfgSim.functionBody input 2#usize) (f3.scheduled, 0#usize) :=
  System.Platform.numBits_eq.elim f3_start32 f3_start64

end

theorem f3_emitted : FnLift.lift_all f3.ready input = ok (.Ok (), f3.after1) := by
  rw [f3_start,
    next_block (id := 1#u32) (next := 1#usize) (by scalar_tac) (by with_unfolding_all rfl)
      (by with_unfolding_all decide) f3_block0 (add_one (by simp)),
    next_block (id := 2#u32) (next := 2#usize) (by scalar_tac) (by with_unfolding_all rfl)
      (by with_unfolding_all decide) f3_block1 (add_one (by simp)),
    blocks_done]

private theorem f3_compact32 (bits : System.Platform.numBits = 32) :
    ssa.verify.compact_and_mark_loops_core f3.after1.blocks = ok (.Ok fn3.blocks) := by
  check_fixture_stage

private theorem f3_compact64 (bits : System.Platform.numBits = 64) :
    ssa.verify.compact_and_mark_loops_core f3.after1.blocks = ok (.Ok fn3.blocks) := by
  check_fixture_stage

theorem f3_compact :
    ssa.verify.compact_and_mark_loops_core f3.after1.blocks = ok (.Ok fn3.blocks) :=
  System.Platform.numBits_eq.elim f3_compact32 f3_compact64

theorem f3_lifted : ssa.lift.lift_function plan.prog plan.ctx plan.literals.deref 3#u32 = ok (.Ok (fn3, vec [])) := by
  have castIndex : UScalar.cast .Usize (3#u32) = 3#usize := UScalar.eq_of_val_eq (by simp)
  have castModule : UScalar.cast .Usize (0#u32) = 0#usize := UScalar.eq_of_val_eq (by simp)
  refine (LiftFunction.lift_function_of_emission (info := info3) (m := beamModule) (mc := moduleContext)
    (ready := f3.ready) (emitted := f3.after1) (blocks := fn3.blocks) (params := fn3.param_types)
    ?readInfo ?readModule ?readContext ?prepared ?emission ?compacted ?parameters).trans ?result
  case result => with_unfolding_all rfl
  case readInfo => rw [castIndex]; with_unfolding_all rfl
  case readModule =>
    change alloc.vec.Vec.index _ _ (UScalar.cast .Usize (0#u32)) = _
    rw [castModule]
    with_unfolding_all rfl
  case readContext =>
    change alloc.vec.Vec.index _ _ (UScalar.cast .Usize (0#u32)) = _
    rw [castModule]
    with_unfolding_all rfl
  case prepared => exact f3_prepared
  case emission => exact f3_emitted
  case compacted => exact f3_compact
  case parameters =>
    rw [LiftOptimizedEcho.Fixture.Evaluation.replicateValTypes]
    apply congrArg ok
    apply (alloc.vec.Vec.eq_iff _ _).mpr
    simp only [alloc.vec.Vec.from_val, BeamcProofs.Ssa.cast_usize]
    rfl

private theorem f3_verified32 (bits : System.Platform.numBits = 32) :
    ssa.verify.verify_function fn3 = ok (.Ok ()) := by
  check_fixture_stage

private theorem f3_verified64 (bits : System.Platform.numBits = 64) :
    ssa.verify.verify_function fn3 = ok (.Ok ()) := by
  check_fixture_stage

theorem f3_verified :
    ssa.verify.verify_function fn3 = ok (.Ok ()) :=
  System.Platform.numBits_eq.elim f3_verified32 f3_verified64

theorem f3_planned : ssa.program.lift_planned plan 3#usize = ok (.Ok (fn3, vec [])) := by
  apply LiftOptimizedEcho.Fixture.planned_of_verified _ f3_verified
  rw [show UScalar.cast .U32 (3#usize) = 3#u32 from UScalar.eq_of_val_eq (by simp)]
  exact f3_lifted

end BeamcProofs.Top.Rt.F3
