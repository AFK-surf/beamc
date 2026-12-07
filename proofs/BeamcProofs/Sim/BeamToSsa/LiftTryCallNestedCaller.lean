import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedCallerAnalysis
import BeamcProofs.Sim.BeamToSsa.LiftTryCallEmission

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Aeneas Aeneas.Std Result BeamcCore.Lift beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift lift_function)
open BeamcCore.Lift.ssa.program (lift_planned)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

private def emitted : FnLift := { TryCall.linked.emitted with label_block := analyzed.label_block }

private theorem caller_emits : FnLift.lift_all analyzed input = ok (.Ok (), emitted) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem lift_caller : lift_function plan.prog plan.ctx plan.literals.deref 0#u32 = ok (.Ok (caller, vec [])) := by
  apply LiftFunction.lift_function_of_emission
    (info := callerInfo) (m := beamModule) (mc := moduleContext) (ready := analyzed) (emitted := emitted)
    (blocks := caller.blocks) (params := caller.param_types)
  case prepared => exact caller_analysis
  case emission => exact caller_emits
  case compacted => exact compact_rows
  all_goals rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem planned_caller : lift_planned plan 0#usize = ok (.Ok (caller, vec [])) := by
  have cast : UScalar.cast .U32 (0#usize) = 0#u32 := UScalar.eq_of_val_eq (by simp)
  simp only [lift_planned, cast, lift, bind_ok, lift_caller, core.result.Result.Insts.CoreOpsTry.branch]
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
