import BeamcProofs.Top.Rt.Run

/-!
# The lift hop's witness: `g/1`, its lift

Each equation is one stage of the extracted lifter, evaluated on each host word width.
-/

namespace BeamcProofs.Top.Rt.F1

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

private theorem f1_split32 (bits : System.Platform.numBits = 32) :
    FnLift.split_blocks (LiftFunction.initialState input info1 labels) input = ok (.Ok (), f1.split) := by
  check_fixture_stage

private theorem f1_split64 (bits : System.Platform.numBits = 64) :
    FnLift.split_blocks (LiftFunction.initialState input info1 labels) input = ok (.Ok (), f1.split) := by
  check_fixture_stage

theorem f1_split :
    FnLift.split_blocks (LiftFunction.initialState input info1 labels) input = ok (.Ok (), f1.split) :=
  System.Platform.numBits_eq.elim f1_split32 f1_split64

private theorem f1_layout32 (bits : System.Platform.numBits = 32) :
    FnLift.compute_layout f1.split input = ok f1.layout := by
  check_fixture_stage

private theorem f1_layout64 (bits : System.Platform.numBits = 64) :
    FnLift.compute_layout f1.split input = ok f1.layout := by
  check_fixture_stage

theorem f1_layout :
    FnLift.compute_layout f1.split input = ok f1.layout :=
  System.Platform.numBits_eq.elim f1_layout32 f1_layout64

private theorem f1_pruned32 (bits : System.Platform.numBits = 32) :
    FnLift.prune_guard_failures f1.effects input = ok (.Ok (), f1.pruned) := by
  check_fixture_stage

private theorem f1_pruned64 (bits : System.Platform.numBits = 64) :
    FnLift.prune_guard_failures f1.effects input = ok (.Ok (), f1.pruned) := by
  check_fixture_stage

theorem f1_pruned :
    FnLift.prune_guard_failures f1.effects input = ok (.Ok (), f1.pruned) :=
  System.Platform.numBits_eq.elim f1_pruned32 f1_pruned64

private theorem f1_handled32 (bits : System.Platform.numBits = 32) :
    FnLift.handler_analysis f1.pruned input = ok (.Ok (), f1.handled) := by
  check_fixture_stage

private theorem f1_handled64 (bits : System.Platform.numBits = 64) :
    FnLift.handler_analysis f1.pruned input = ok (.Ok (), f1.handled) := by
  check_fixture_stage

theorem f1_handled :
    FnLift.handler_analysis f1.pruned input = ok (.Ok (), f1.handled) :=
  System.Platform.numBits_eq.elim f1_handled32 f1_handled64

private theorem f1_live32 (bits : System.Platform.numBits = 32) :
    FnLift.liveness f1.handled = ok f1.ready := by
  check_fixture_stage

private theorem f1_live64 (bits : System.Platform.numBits = 64) :
    FnLift.liveness f1.handled = ok f1.ready := by
  check_fixture_stage

theorem f1_live :
    FnLift.liveness f1.handled = ok f1.ready :=
  System.Platform.numBits_eq.elim f1_live32 f1_live64

private theorem f1_effects32 (bits : System.Platform.numBits = 32) :
    FnLift.compute_effects f1.layout input = ok (.Ok (), f1.effects) := by
  check_fixture_stage

private theorem f1_effects64 (bits : System.Platform.numBits = 64) :
    FnLift.compute_effects f1.layout input = ok (.Ok (), f1.effects) := by
  check_fixture_stage

theorem f1_effects :
    FnLift.compute_effects f1.layout input = ok (.Ok (), f1.effects) :=
  System.Platform.numBits_eq.elim f1_effects32 f1_effects64

private theorem f1_block032 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block f1.scheduled input 0#usize = ok (.Ok (), f1.after0) := by
  check_fixture_stage

private theorem f1_block064 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block f1.scheduled input 0#usize = ok (.Ok (), f1.after0) := by
  check_fixture_stage

theorem f1_block0 :
    FnLift.lift_block f1.scheduled input 0#usize = ok (.Ok (), f1.after0) :=
  System.Platform.numBits_eq.elim f1_block032 f1_block064

private theorem f1_block132 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block f1.after0 input 1#usize = ok (.Ok (), f1.after1) := by
  check_fixture_stage

private theorem f1_block164 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block f1.after0 input 1#usize = ok (.Ok (), f1.after1) := by
  check_fixture_stage

theorem f1_block1 :
    FnLift.lift_block f1.after0 input 1#usize = ok (.Ok (), f1.after1) :=
  System.Platform.numBits_eq.elim f1_block132 f1_block164

theorem f1_prepared : LiftFunction.Prepared input info1 f1.ready :=
  ⟨labels, f1.split, f1.layout, f1.effects, f1.pruned, f1.handled, labels_made, f1_split, f1_layout, f1_effects,
    f1_pruned, f1_handled, f1_live⟩

section
attribute [local cbv_opaque] FnLift.lift_all_loop2

private theorem f1_start32 (bits : System.Platform.numBits = 32) :
    FnLift.lift_all f1.ready input = loop (LiftCfgSim.functionBody input 2#usize) (f1.scheduled, 0#usize) := by
  check_fixture_stage

private theorem f1_start64 (bits : System.Platform.numBits = 64) :
    FnLift.lift_all f1.ready input = loop (LiftCfgSim.functionBody input 2#usize) (f1.scheduled, 0#usize) := by
  check_fixture_stage

theorem f1_start :
    FnLift.lift_all f1.ready input = loop (LiftCfgSim.functionBody input 2#usize) (f1.scheduled, 0#usize) :=
  System.Platform.numBits_eq.elim f1_start32 f1_start64

end

theorem f1_emitted : FnLift.lift_all f1.ready input = ok (.Ok (), f1.after1) := by
  rw [f1_start,
    next_block (id := 1#u32) (next := 1#usize) (by scalar_tac) (by with_unfolding_all rfl)
      (by with_unfolding_all decide) f1_block0 (add_one (by simp)),
    next_block (id := 2#u32) (next := 2#usize) (by scalar_tac) (by with_unfolding_all rfl)
      (by with_unfolding_all decide) f1_block1 (add_one (by simp)),
    blocks_done]

private theorem f1_compact32 (bits : System.Platform.numBits = 32) :
    ssa.verify.compact_and_mark_loops_core f1.after1.blocks = ok (.Ok fn1.blocks) := by
  check_fixture_stage

private theorem f1_compact64 (bits : System.Platform.numBits = 64) :
    ssa.verify.compact_and_mark_loops_core f1.after1.blocks = ok (.Ok fn1.blocks) := by
  check_fixture_stage

theorem f1_compact :
    ssa.verify.compact_and_mark_loops_core f1.after1.blocks = ok (.Ok fn1.blocks) :=
  System.Platform.numBits_eq.elim f1_compact32 f1_compact64

theorem f1_lifted : ssa.lift.lift_function plan.prog plan.ctx plan.literals.deref 1#u32 = ok (.Ok (fn1, vec [])) := by
  have castIndex : UScalar.cast .Usize (1#u32) = 1#usize := UScalar.eq_of_val_eq (by simp)
  have castModule : UScalar.cast .Usize (0#u32) = 0#usize := UScalar.eq_of_val_eq (by simp)
  refine (LiftFunction.lift_function_of_emission (info := info1) (m := beamModule) (mc := moduleContext)
    (ready := f1.ready) (emitted := f1.after1) (blocks := fn1.blocks) (params := fn1.param_types)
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
  case prepared => exact f1_prepared
  case emission => exact f1_emitted
  case compacted => exact f1_compact
  case parameters =>
    rw [LiftOptimizedEcho.Fixture.Evaluation.replicateValTypes]
    apply congrArg ok
    apply (alloc.vec.Vec.eq_iff _ _).mpr
    simp only [alloc.vec.Vec.from_val, BeamcProofs.Ssa.cast_usize]
    rfl

private theorem f1_verified32 (bits : System.Platform.numBits = 32) :
    ssa.verify.verify_function fn1 = ok (.Ok ()) := by
  check_fixture_stage

private theorem f1_verified64 (bits : System.Platform.numBits = 64) :
    ssa.verify.verify_function fn1 = ok (.Ok ()) := by
  check_fixture_stage

theorem f1_verified :
    ssa.verify.verify_function fn1 = ok (.Ok ()) :=
  System.Platform.numBits_eq.elim f1_verified32 f1_verified64

theorem f1_planned : ssa.program.lift_planned plan 1#usize = ok (.Ok (fn1, vec [])) := by
  apply LiftOptimizedEcho.Fixture.planned_of_verified _ f1_verified
  rw [show UScalar.cast .U32 (1#usize) = 1#u32 from UScalar.eq_of_val_eq (by simp)]
  exact f1_lifted

end BeamcProofs.Top.Rt.F1
