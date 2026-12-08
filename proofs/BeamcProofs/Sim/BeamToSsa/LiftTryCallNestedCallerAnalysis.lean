import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedCallerEffects

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Aeneas Aeneas.Std Result BeamcCore.Lift beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

open CallerEffects

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def labels : alloc.vec.Vec U32 := vec (List.replicate 8 ssa.program.NONE)

private def split : FnLift := { layout with lay := ⟨0#u32, 0#u32, 0#u32⟩ }

local macro "check_analysis_phase" : tactic =>
  `(tactic| (rcases System.Platform.numBits_eq with bits | bits <;>
    (conv_lhs => cbv) <;> (first | with_unfolding_all rfl | finish_lift_reduction)))

private theorem labels_ready :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (UScalar.cast .Usize input.m.label_count) ssa.program.NONE = ok labels := by
  check_analysis_phase

private theorem split_ready :
    FnLift.split_blocks (LiftFunction.initialState input callerInfo labels) input =
      ok (.Ok (), split) := by
  check_analysis_phase

private theorem layout_ready : FnLift.compute_layout split input = ok layout := by
  check_analysis_phase

private theorem pruned_ready_32 (bits : System.Platform.numBits = 32) :
    FnLift.prune_guard_failures effects input = ok (.Ok (), effects) := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem pruned_ready_64 (bits : System.Platform.numBits = 64) :
    FnLift.prune_guard_failures effects input = ok (.Ok (), effects) := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem pruned_ready :
    FnLift.prune_guard_failures effects input = ok (.Ok (), effects) :=
  System.Platform.numBits_eq.elim pruned_ready_32 pruned_ready_64

private theorem handlers_ready_32 (bits : System.Platform.numBits = 32) :
    FnLift.handler_analysis effects input = ok (.Ok (), handled) := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem handlers_ready_64 (bits : System.Platform.numBits = 64) :
    FnLift.handler_analysis effects input = ok (.Ok (), handled) := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem handlers_ready :
    FnLift.handler_analysis effects input = ok (.Ok (), handled) :=
  System.Platform.numBits_eq.elim handlers_ready_32 handlers_ready_64

private theorem liveness_ready_32 (bits : System.Platform.numBits = 32) : FnLift.liveness handled = ok analyzed := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem liveness_ready_64 (bits : System.Platform.numBits = 64) : FnLift.liveness handled = ok analyzed := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem liveness_ready : FnLift.liveness handled = ok analyzed :=
  System.Platform.numBits_eq.elim liveness_ready_32 liveness_ready_64

theorem caller_analysis : LiftFunction.Prepared input callerInfo analyzed :=
  ⟨labels, split, layout, effects, effects, handled, labels_ready, split_ready, layout_ready,
    effects_ready, pruned_ready, handlers_ready, liveness_ready⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
