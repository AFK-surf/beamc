import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedMiddleAnalysis

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt beamc_core
open BeamcCore.Lift.ssa.program
open BeamcCore.Lift.ssa.lift (FnLift LiftInput lift_function)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

open MiddleAnalysis

private noncomputable def emission32 (bits : System.Platform.numBits = 32) :
    Σ' emitted, FnLift.lift_all (analysis32 bits).1 leafInput = ok (.Ok (), emitted) :=
  ⟨_, by
    conv_lhs => cbv
    finish_lift_reduction⟩

private theorem lifted32 (bits : System.Platform.numBits = 32) :
    lift_function plan.prog plan.ctx plan.literals.deref 1#u32 = ok (.Ok (forward, vec [])) := by
  have castIndex : UScalar.cast .Usize (1#u32) = 1#usize := UScalar.eq_of_val_eq (by simp)
  have castModule : UScalar.cast .Usize (0#u32) = 0#usize := UScalar.eq_of_val_eq (by simp)
  refine (LiftFunction.lift_function_of_emission
    (info := leafInfo) (m := beamModule) (mc := moduleContext)
    (ready := (analysis32 bits).1) (emitted := (emission32 bits).1)
    (blocks := forward.blocks) (params := forward.param_types)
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
  case prepared => exact (analysis32 bits).2
  case emission => exact (emission32 bits).2
  case compacted =>
    conv_lhs => cbv
    with_unfolding_all rfl
  case parameters =>
    rw [Evaluation.replicateValTypes]
    apply congrArg ok
    apply (alloc.vec.Vec.eq_iff _ _).mpr
    simp only [alloc.vec.Vec.from_val, BeamcProofs.Ssa.cast_usize]
    rfl

private noncomputable def emission64 (bits : System.Platform.numBits = 64) :
    Σ' emitted, FnLift.lift_all (analysis64 bits).1 leafInput = ok (.Ok (), emitted) :=
  ⟨_, by
    conv_lhs => cbv
    finish_lift_reduction⟩

private theorem lifted64 (bits : System.Platform.numBits = 64) :
    lift_function plan.prog plan.ctx plan.literals.deref 1#u32 = ok (.Ok (forward, vec [])) := by
  have castIndex : UScalar.cast .Usize (1#u32) = 1#usize := UScalar.eq_of_val_eq (by simp)
  have castModule : UScalar.cast .Usize (0#u32) = 0#usize := UScalar.eq_of_val_eq (by simp)
  refine (LiftFunction.lift_function_of_emission
    (info := leafInfo) (m := beamModule) (mc := moduleContext)
    (ready := (analysis64 bits).1) (emitted := (emission64 bits).1)
    (blocks := forward.blocks) (params := forward.param_types)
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
  case prepared => exact (analysis64 bits).2
  case emission => exact (emission64 bits).2
  case compacted =>
    conv_lhs => cbv
    with_unfolding_all rfl
  case parameters =>
    rw [Evaluation.replicateValTypes]
    apply congrArg ok
    apply (alloc.vec.Vec.eq_iff _ _).mpr
    simp only [alloc.vec.Vec.from_val, BeamcProofs.Ssa.cast_usize]
    rfl

private theorem verified : ssa.verify.verify_function forward = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv

theorem planned_middle : lift_planned plan 1#usize = ok (.Ok (forward, vec [])) := by
  apply planned_of_verified _ verified
  rw [show UScalar.cast .U32 (1#usize) = 1#u32 from UScalar.eq_of_val_eq (by simp)]
  exact System.Platform.numBits_eq.elim lifted32 lifted64

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
