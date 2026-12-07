import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedSort

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Aeneas Aeneas.Std Result BeamcCore.Lift beamc_core
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

private theorem initial_order :
    ssa.atoms.AtomCollector.finish_loop0 39#usize (alloc.vec.Vec.with_capacity U32 39#usize) 0#usize =
      ok order1 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem atoms_ready : ssa.atoms.AtomCollector.finish ⟨appearances⟩ = ok plan.ctx.atoms := by
  have size : alloc.vec.Vec.len appearances = 39#usize := rfl
  simp only [ssa.atoms.AtomCollector.finish, size, initial_order, bind_ok, lift]
  change Std.bind (ssa.atoms.sort_by_name order1.deref appearances.deref) _ = _
  rw [sorted_appearances, bind_ok]
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
