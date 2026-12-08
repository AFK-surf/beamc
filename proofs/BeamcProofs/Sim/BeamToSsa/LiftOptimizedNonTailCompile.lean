import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailVerify
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailCallerAnalysis
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailCalleeAnalysis
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailCallerEmission
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailCalleeEmission

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program
open BeamcCore.Lift.ssa.lift (lift_function)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450

namespace NonTailSum

def Compiles : Prop :=
  ∃ prep : Prepared,
    lift_planned prep.plan 0#usize = ok (.Ok (caller, vec [])) ∧
    lift_planned prep.plan 1#usize = ok (.Ok (callee, vec [])) ∧
    lift_finish prep.plan functions pools = ok (.Ok (core prep.plan.ctx.atoms.names))

private theorem lift_caller (prep : Prepared) (plan : prep.plan = planned)
    (context : prep.context = plannedContext) :
    lift_function prep.plan.prog prep.plan.ctx prep.plan.literals.deref 0#u32 =
      ok (.Ok (caller, vec [])) := by
  have inputEq : input prep =
      ⟨prep.plan.ctx.atoms.names.deref, prep.plan.ctx.extra, beamModule,
        plannedContext, prep.plan.literals.deref⟩ := by
    rw [checkedInput prep, context]
  apply LiftFunction.lift_function_of_emission
    (info := functionInfo true) (m := beamModule) (mc := plannedContext)
    (ready := analyzed true (input prep)) (emitted := emitted true (input prep))
    (blocks := caller.blocks) (params := caller.param_types)
  case prepared => rw [← inputEq]; exact callerAnalysis prep
  case emission => rw [← inputEq]; exact callerEmission prep
  case compacted => exact compact true
  all_goals try rw [plan]
  all_goals rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem lift_callee (prep : Prepared) (plan : prep.plan = planned)
    (context : prep.context = plannedContext) :
    lift_function prep.plan.prog prep.plan.ctx prep.plan.literals.deref 1#u32 =
      ok (.Ok (callee, vec [])) := by
  have inputEq : input prep =
      ⟨prep.plan.ctx.atoms.names.deref, prep.plan.ctx.extra, beamModule,
        plannedContext, prep.plan.literals.deref⟩ := by
    rw [checkedInput prep, context]
  apply LiftFunction.lift_function_of_emission
    (info := functionInfo false) (m := beamModule) (mc := plannedContext)
    (ready := analyzed false (input prep)) (emitted := emitted false (input prep))
    (blocks := callee.blocks) (params := callee.param_types)
  case prepared => rw [← inputEq]; exact calleeAnalysis prep
  case emission => rw [← inputEq]; exact calleeEmission prep
  case compacted => exact compact false
  all_goals try rw [plan]
  all_goals rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem compiles_prepared (prep : Prepared) (plan : prep.plan = planned)
    (context : prep.context = plannedContext) : Compiles := by
  have castZero : UScalar.cast .U32 (0#usize) = 0#u32 := by
    apply UScalar.eq_of_val_eq
    simp
  have castOne : UScalar.cast .U32 (1#usize) = 1#u32 := by
    apply UScalar.eq_of_val_eq
    simp
  refine ⟨prep, ?_, ?_, ?_⟩
  · simp only [lift_planned, castZero, lift, bind_ok, lift_caller prep plan context,
      core.result.Result.Insts.CoreOpsTry.branch]
    change (ssa.verify.verify_function caller >>= _) = _
    rw [caller_verified]
    conv_lhs => cbv
    with_unfolding_all rfl
  · simp only [lift_planned, castOne, lift, bind_ok, lift_callee prep plan context,
      core.result.Result.Insts.CoreOpsTry.branch]
    change (ssa.verify.verify_function callee >>= _) = _
    rw [callee_verified]
    conv_lhs => cbv
    with_unfolding_all rfl
  · simpa only [plan] using finish_verified

theorem compiles : Compiles := by
  rcases System.Platform.numBits_eq with bits | bits
  · exact compiles_prepared (prepared32 bits) rfl rfl
  · exact compiles_prepared (prepared64 bits) rfl rfl

end NonTailSum

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
