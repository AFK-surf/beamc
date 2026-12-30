import BeamcProofs.Sim.BeamToSsa.LiftTryCallEvalEffects

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

theorem caller_labels : alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
    (UScalar.cast .Usize input.m.label_count) ssa.program.NONE = ok callerLabels := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem caller_split : FnLift.split_blocks callerInitial input = ok (.Ok (), callerSplit) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem caller_layout : FnLift.compute_layout callerSplit input = ok callerLayout := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem caller_pruned : FnLift.prune_guard_failures callerEffects input = ok (.Ok (), callerEffects) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem caller_handlers : FnLift.handler_analysis callerEffects input = ok (.Ok (), callerHandlers) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem caller_liveness : FnLift.liveness callerHandlers = ok analyzed := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl


end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
