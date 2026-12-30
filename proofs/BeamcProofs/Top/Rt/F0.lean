import BeamcProofs.Top.Rt.F0Analysis
import BeamcProofs.Top.Rt.F0Effects
import BeamcProofs.Top.Rt.F0EmitA
import BeamcProofs.Top.Rt.F0EmitB
import BeamcProofs.Top.Rt.F0Verify

/-!
# The lift hop's witness: `f/1`, its lift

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

theorem f0_prepared : LiftFunction.Prepared input info0 f0.ready :=
  ⟨labels, f0.split, f0.layout, f0.effects, f0.pruned, f0.handled, labels_made, f0_split, f0_layout, f0_effects,
    f0_pruned, f0_handled, f0_live⟩

section
attribute [local cbv_opaque] FnLift.lift_all_loop2

private theorem f0_start32 (bits : System.Platform.numBits = 32) :
    FnLift.lift_all f0.ready input = loop (LiftCfgSim.functionBody input 5#usize) (f0.scheduled, 0#usize) := by
  check_fixture_stage

private theorem f0_start64 (bits : System.Platform.numBits = 64) :
    FnLift.lift_all f0.ready input = loop (LiftCfgSim.functionBody input 5#usize) (f0.scheduled, 0#usize) := by
  check_fixture_stage

theorem f0_start :
    FnLift.lift_all f0.ready input = loop (LiftCfgSim.functionBody input 5#usize) (f0.scheduled, 0#usize) :=
  System.Platform.numBits_eq.elim f0_start32 f0_start64

end

theorem f0_emitted : FnLift.lift_all f0.ready input = ok (.Ok (), f0.after4) := by
  rw [f0_start,
    next_block (id := 1#u32) (next := 1#usize) (by scalar_tac) (by with_unfolding_all rfl)
      (by with_unfolding_all decide) f0_block0 (add_one (by simp)),
    next_block (id := 2#u32) (next := 2#usize) (by scalar_tac) (by with_unfolding_all rfl)
      (by with_unfolding_all decide) f0_block1 (add_one (by simp)),
    next_block (id := 3#u32) (next := 3#usize) (by scalar_tac) (by with_unfolding_all rfl)
      (by with_unfolding_all decide) f0_block2 (add_one (by simp)),
    next_block (id := 4#u32) (next := 4#usize) (by scalar_tac) (by with_unfolding_all rfl)
      (by with_unfolding_all decide) f0_block3 (add_one (by simp)),
    next_block (id := 5#u32) (next := 5#usize) (by scalar_tac) (by with_unfolding_all rfl)
      (by with_unfolding_all decide) f0_block4 (add_one (by simp)),
    blocks_done]

private theorem f0_compact32 (bits : System.Platform.numBits = 32) :
    ssa.verify.compact_and_mark_loops_core f0.after4.blocks = ok (.Ok fn0.blocks) := by
  check_fixture_stage

private theorem f0_compact64 (bits : System.Platform.numBits = 64) :
    ssa.verify.compact_and_mark_loops_core f0.after4.blocks = ok (.Ok fn0.blocks) := by
  check_fixture_stage

theorem f0_compact :
    ssa.verify.compact_and_mark_loops_core f0.after4.blocks = ok (.Ok fn0.blocks) :=
  System.Platform.numBits_eq.elim f0_compact32 f0_compact64

theorem f0_lifted : ssa.lift.lift_function plan.prog plan.ctx plan.literals.deref 0#u32 = ok (.Ok (fn0, vec [])) := by
  have castIndex : UScalar.cast .Usize (0#u32) = 0#usize := UScalar.eq_of_val_eq (by simp)
  have castModule : UScalar.cast .Usize (0#u32) = 0#usize := UScalar.eq_of_val_eq (by simp)
  refine (LiftFunction.lift_function_of_emission (info := info0) (m := beamModule) (mc := moduleContext)
    (ready := f0.ready) (emitted := f0.after4) (blocks := fn0.blocks) (params := fn0.param_types)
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
  case prepared => exact f0_prepared
  case emission => exact f0_emitted
  case compacted => exact f0_compact
  case parameters =>
    rw [LiftOptimizedEcho.Fixture.Evaluation.replicateValTypes]
    apply congrArg ok
    apply (alloc.vec.Vec.eq_iff _ _).mpr
    simp only [alloc.vec.Vec.from_val, BeamcProofs.Ssa.cast_usize]
    rfl

theorem f0_planned : ssa.program.lift_planned plan 0#usize = ok (.Ok (fn0, vec [])) := by
  apply LiftOptimizedEcho.Fixture.planned_of_verified _ f0_verified
  rw [show UScalar.cast .U32 (0#usize) = 0#u32 from UScalar.eq_of_val_eq (by simp)]
  exact f0_lifted

end BeamcProofs.Top.Rt.F0
