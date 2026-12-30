import BeamcProofs.Sim.BeamToSsa.LiftCatchArityEffects

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchArity

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private def handled : FnLift :=
  let active := some (vec [handlerRow])
  { effects with entry_state := vec [some (vec []), some (vec []), active, active, active, active] }

def ready : FnLift := { handled with live := vec [0#u64, 1#u64, 0#u64, 0#u64, 1#u64, 1#u64] }

private theorem pruned : FnLift.prune_guard_failures effects input = ok (.Ok (), effects) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem handlers : FnLift.handler_analysis effects input = ok (.Ok (), handled) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem liveRegisters : FnLift.liveness handled = ok ready := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem prepared : LiftFunction.Prepared input info ready :=
  ⟨labels, split, layout, effects, effects, handled, analyzed.1, analyzed.2.1, analyzed.2.2,
    effects_ok, pruned, handlers, liveRegisters⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchArity
