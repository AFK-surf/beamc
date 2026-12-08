import BeamcProofs.Sim.BeamToSsa.LiftTryCallCompile
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedCallerEmission

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Aeneas Aeneas.Std Result BeamcCore.Lift beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift lift_function)
open BeamcCore.Lift.ssa.program (lift_planned)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

open CallerEmission

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem lift_caller : lift_function plan.prog plan.ctx plan.literals.deref 0#u32 = ok (.Ok (caller, vec [])) := by
  have index : UScalar.cast .Usize (0#u32) = 0#usize := UScalar.eq_of_val_eq (by simp)
  apply LiftFunction.lift_function_of_emission
    (info := callerInfo) (m := beamModule) (mc := moduleContext) (ready := analyzed) (emitted := emitted)
    (blocks := caller.blocks) (params := caller.param_types)
  case prepared => exact caller_analysis
  case emission => exact caller_emits
  case compacted => exact compact_rows
  case readInfo => rw [index]; with_unfolding_all rfl
  case readModule =>
    change alloc.vec.Vec.index _ _ (UScalar.cast .Usize (0#u32)) = _
    rw [index]
    with_unfolding_all rfl
  case readContext =>
    change alloc.vec.Vec.index _ _ (UScalar.cast .Usize (0#u32)) = _
    rw [index]
    with_unfolding_all rfl
  case parameters =>
    rw [Evaluation.replicateValTypes]
    apply congrArg ok
    apply (alloc.vec.Vec.eq_iff _ _).mpr
    simp only [alloc.vec.Vec.from_val, BeamcProofs.Ssa.cast_usize]
    rfl

theorem planned_caller : lift_planned plan 0#usize = ok (.Ok (caller, vec [])) := by
  have cast : UScalar.cast .U32 (0#usize) = 0#u32 := UScalar.eq_of_val_eq (by simp)
  have verified := (LiftProgram.planned_function_verified TryCall.planned_caller).2
  simp only [lift_planned, cast, lift, bind_ok, lift_caller,
    core.result.Result.Insts.CoreOpsTry.branch]
  change Std.bind (ssa.verify.verify_function caller) _ = _
  simp only [verified, bind_ok]

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
