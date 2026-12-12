import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedCallerAnalysis
import BeamcProofs.Sim.BeamToSsa.LiftTryCallEmission

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Aeneas Aeneas.Std Result BeamcCore.Lift beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift lift_function)
open BeamcCore.Lift.ssa.program (lift_planned)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace CallerEmission

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftTryCallNestedCallerEmission (a) : LiftMixed.ProgOf (TryCall.core a) := ⟨none⟩

def emitted : FnLift := { TryCall.linked.emitted with label_block := analyzed.label_block }

private def scheduled : FnLift := { TryCall.scheduled with label_block := analyzed.label_block }
private def afterInfo : FnLift := { TryCall.afterInfo with label_block := analyzed.label_block }
private def afterBody : FnLift := { TryCall.afterBody with label_block := analyzed.label_block }

private abbrev emissionBody := LiftCfgSim.functionBody input 3#usize

attribute [local cbv_opaque] FnLift.lift_all_loop2 in
private theorem emission_start :
    FnLift.lift_all analyzed input = loop emissionBody (scheduled, 0#usize) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem info_emits :
    emissionBody (scheduled, 0#usize) = ok (.cont (afterInfo, 1#usize)) := by
  unfold emissionBody
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem body_emits32 (bits : System.Platform.numBits = 32) :
    emissionBody (afterInfo, 1#usize) = ok (.cont (afterBody, 2#usize)) := by
  unfold emissionBody
  conv_lhs => cbv
  finish_lift_reduction

private theorem body_emits64 (bits : System.Platform.numBits = 64) :
    emissionBody (afterInfo, 1#usize) = ok (.cont (afterBody, 2#usize)) := by
  unfold emissionBody
  conv_lhs => cbv
  finish_lift_reduction

private theorem body_emits :
    emissionBody (afterInfo, 1#usize) = ok (.cont (afterBody, 2#usize)) :=
  System.Platform.numBits_eq.elim body_emits32 body_emits64

private theorem handler_emits :
    emissionBody (afterBody, 2#usize) = ok (.cont (emitted, 3#usize)) := by
  unfold emissionBody
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem emission_next {before after : FnLift × Usize}
    (step : emissionBody before = ok (.cont after)) :
    loop emissionBody before = loop emissionBody after := by
  conv_lhs => rw [loop.eq_1]
  rw [step, bind_ok]

private theorem emission_done : loop emissionBody (emitted, 3#usize) = ok (.Ok (), emitted) := by
  have stop : emissionBody (emitted, 3#usize) = ok (.done (.Ok (), emitted)) := by
    with_unfolding_all rfl
  conv_lhs => rw [loop.eq_1]
  rw [stop, bind_ok]

theorem caller_emits : FnLift.lift_all analyzed input = ok (.Ok (), emitted) :=
  emission_start.trans ((emission_next info_emits).trans
    ((emission_next body_emits).trans ((emission_next handler_emits).trans emission_done)))

end CallerEmission

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
