import BeamcProofs.Top.Rt.Run

/-!
# The lift hop's witness: `module_info/0`, its lift

Each equation is one stage of the extracted lifter, evaluated on each host word width.
-/

namespace BeamcProofs.Top.Rt.F2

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

private theorem f2_split32 (bits : System.Platform.numBits = 32) :
    FnLift.split_blocks (LiftFunction.initialState input info2 labels) input = ok (.Ok (), f2.split) := by
  check_fixture_stage

private theorem f2_split64 (bits : System.Platform.numBits = 64) :
    FnLift.split_blocks (LiftFunction.initialState input info2 labels) input = ok (.Ok (), f2.split) := by
  check_fixture_stage

theorem f2_split :
    FnLift.split_blocks (LiftFunction.initialState input info2 labels) input = ok (.Ok (), f2.split) :=
  System.Platform.numBits_eq.elim f2_split32 f2_split64

private theorem f2_layout32 (bits : System.Platform.numBits = 32) :
    FnLift.compute_layout f2.split input = ok f2.layout := by
  check_fixture_stage

private theorem f2_layout64 (bits : System.Platform.numBits = 64) :
    FnLift.compute_layout f2.split input = ok f2.layout := by
  check_fixture_stage

theorem f2_layout :
    FnLift.compute_layout f2.split input = ok f2.layout :=
  System.Platform.numBits_eq.elim f2_layout32 f2_layout64

private theorem f2_pruned32 (bits : System.Platform.numBits = 32) :
    FnLift.prune_guard_failures f2.effects input = ok (.Ok (), f2.pruned) := by
  check_fixture_stage

private theorem f2_pruned64 (bits : System.Platform.numBits = 64) :
    FnLift.prune_guard_failures f2.effects input = ok (.Ok (), f2.pruned) := by
  check_fixture_stage

theorem f2_pruned :
    FnLift.prune_guard_failures f2.effects input = ok (.Ok (), f2.pruned) :=
  System.Platform.numBits_eq.elim f2_pruned32 f2_pruned64

private theorem f2_handled32 (bits : System.Platform.numBits = 32) :
    FnLift.handler_analysis f2.pruned input = ok (.Ok (), f2.handled) := by
  check_fixture_stage

private theorem f2_handled64 (bits : System.Platform.numBits = 64) :
    FnLift.handler_analysis f2.pruned input = ok (.Ok (), f2.handled) := by
  check_fixture_stage

theorem f2_handled :
    FnLift.handler_analysis f2.pruned input = ok (.Ok (), f2.handled) :=
  System.Platform.numBits_eq.elim f2_handled32 f2_handled64

private theorem f2_live32 (bits : System.Platform.numBits = 32) :
    FnLift.liveness f2.handled = ok f2.ready := by
  check_fixture_stage

private theorem f2_live64 (bits : System.Platform.numBits = 64) :
    FnLift.liveness f2.handled = ok f2.ready := by
  check_fixture_stage

theorem f2_live :
    FnLift.liveness f2.handled = ok f2.ready :=
  System.Platform.numBits_eq.elim f2_live32 f2_live64

private theorem f2_effects32 (bits : System.Platform.numBits = 32) :
    FnLift.compute_effects f2.layout input = ok (.Ok (), f2.effects) := by
  check_fixture_stage

private theorem f2_effects64 (bits : System.Platform.numBits = 64) :
    FnLift.compute_effects f2.layout input = ok (.Ok (), f2.effects) := by
  check_fixture_stage

theorem f2_effects :
    FnLift.compute_effects f2.layout input = ok (.Ok (), f2.effects) :=
  System.Platform.numBits_eq.elim f2_effects32 f2_effects64

private theorem f2_block032 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block f2.scheduled input 0#usize = ok (.Ok (), f2.after0) := by
  check_fixture_stage

private theorem f2_block064 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block f2.scheduled input 0#usize = ok (.Ok (), f2.after0) := by
  check_fixture_stage

theorem f2_block0 :
    FnLift.lift_block f2.scheduled input 0#usize = ok (.Ok (), f2.after0) :=
  System.Platform.numBits_eq.elim f2_block032 f2_block064

private theorem f2_block132 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block f2.after0 input 1#usize = ok (.Ok (), f2.after1) := by
  check_fixture_stage

private theorem f2_block164 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block f2.after0 input 1#usize = ok (.Ok (), f2.after1) := by
  check_fixture_stage

theorem f2_block1 :
    FnLift.lift_block f2.after0 input 1#usize = ok (.Ok (), f2.after1) :=
  System.Platform.numBits_eq.elim f2_block132 f2_block164

theorem f2_prepared : LiftFunction.Prepared input info2 f2.ready :=
  ⟨labels, f2.split, f2.layout, f2.effects, f2.pruned, f2.handled, labels_made, f2_split, f2_layout, f2_effects,
    f2_pruned, f2_handled, f2_live⟩

section
attribute [local cbv_opaque] FnLift.lift_all_loop2

private theorem f2_start32 (bits : System.Platform.numBits = 32) :
    FnLift.lift_all f2.ready input = loop (LiftCfgSim.functionBody input 2#usize) (f2.scheduled, 0#usize) := by
  check_fixture_stage

private theorem f2_start64 (bits : System.Platform.numBits = 64) :
    FnLift.lift_all f2.ready input = loop (LiftCfgSim.functionBody input 2#usize) (f2.scheduled, 0#usize) := by
  check_fixture_stage

theorem f2_start :
    FnLift.lift_all f2.ready input = loop (LiftCfgSim.functionBody input 2#usize) (f2.scheduled, 0#usize) :=
  System.Platform.numBits_eq.elim f2_start32 f2_start64

end

theorem f2_emitted : FnLift.lift_all f2.ready input = ok (.Ok (), f2.after1) := by
  rw [f2_start,
    next_block (id := 1#u32) (next := 1#usize) (by scalar_tac) (by with_unfolding_all rfl)
      (by with_unfolding_all decide) f2_block0 (add_one (by simp)),
    next_block (id := 2#u32) (next := 2#usize) (by scalar_tac) (by with_unfolding_all rfl)
      (by with_unfolding_all decide) f2_block1 (add_one (by simp)),
    blocks_done]

private theorem f2_compact32 (bits : System.Platform.numBits = 32) :
    ssa.verify.compact_and_mark_loops_core f2.after1.blocks = ok (.Ok fn2.blocks) := by
  check_fixture_stage

private theorem f2_compact64 (bits : System.Platform.numBits = 64) :
    ssa.verify.compact_and_mark_loops_core f2.after1.blocks = ok (.Ok fn2.blocks) := by
  check_fixture_stage

theorem f2_compact :
    ssa.verify.compact_and_mark_loops_core f2.after1.blocks = ok (.Ok fn2.blocks) :=
  System.Platform.numBits_eq.elim f2_compact32 f2_compact64

theorem f2_lifted : ssa.lift.lift_function plan.prog plan.ctx plan.literals.deref 2#u32 = ok (.Ok (fn2, vec [])) := by
  have castIndex : UScalar.cast .Usize (2#u32) = 2#usize := UScalar.eq_of_val_eq (by simp)
  have castModule : UScalar.cast .Usize (0#u32) = 0#usize := UScalar.eq_of_val_eq (by simp)
  refine (LiftFunction.lift_function_of_emission (info := info2) (m := beamModule) (mc := moduleContext)
    (ready := f2.ready) (emitted := f2.after1) (blocks := fn2.blocks) (params := fn2.param_types)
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
  case prepared => exact f2_prepared
  case emission => exact f2_emitted
  case compacted => exact f2_compact
  case parameters =>
    rw [LiftOptimizedEcho.Fixture.Evaluation.replicateValTypes]
    apply congrArg ok
    apply (alloc.vec.Vec.eq_iff _ _).mpr
    simp only [alloc.vec.Vec.from_val, BeamcProofs.Ssa.cast_usize]
    rfl

private theorem f2_verified32 (bits : System.Platform.numBits = 32) :
    ssa.verify.verify_function fn2 = ok (.Ok ()) := by
  check_fixture_stage

private theorem f2_verified64 (bits : System.Platform.numBits = 64) :
    ssa.verify.verify_function fn2 = ok (.Ok ()) := by
  check_fixture_stage

theorem f2_verified :
    ssa.verify.verify_function fn2 = ok (.Ok ()) :=
  System.Platform.numBits_eq.elim f2_verified32 f2_verified64

theorem f2_planned : ssa.program.lift_planned plan 2#usize = ok (.Ok (fn2, vec [])) := by
  apply LiftOptimizedEcho.Fixture.planned_of_verified _ f2_verified
  rw [show UScalar.cast .U32 (2#usize) = 2#u32 from UScalar.eq_of_val_eq (by simp)]
  exact f2_lifted

end BeamcProofs.Top.Rt.F2
