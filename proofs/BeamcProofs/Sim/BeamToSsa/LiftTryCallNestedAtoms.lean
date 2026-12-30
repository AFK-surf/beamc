import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedAtomRepresentatives

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Aeneas Aeneas.Std Result BeamcCore.Lift beamc_core
open BeamcProofs.Ssa (deref_val)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.AtomOrdering.AtomComparison

open AtomRepresentatives

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem initial_order :
    ssa.atoms.AtomCollector.finish_loop0 39#usize (alloc.vec.Vec.with_capacity U32 39#usize) 0#usize =
      ok order1 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem zeros_ready :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) 39#usize 0#u32 =
      ok emptySortBuffer := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem names_ready_32 (bits : System.Platform.numBits = 32) :
    ssa.atoms.AtomCollector.finish_loop2 appearances 39#usize 0#usize representatives
      emptySortBuffer (alloc.vec.Vec.new String) =
        ok (plan.ctx.atoms.appearance_ids, plan.ctx.atoms.names) := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem names_ready_64 (bits : System.Platform.numBits = 64) :
    ssa.atoms.AtomCollector.finish_loop2 appearances 39#usize 0#usize representatives
      emptySortBuffer (alloc.vec.Vec.new String) =
        ok (plan.ctx.atoms.appearance_ids, plan.ctx.atoms.names) := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem names_ready :
    ssa.atoms.AtomCollector.finish_loop2 appearances 39#usize 0#usize representatives
      emptySortBuffer (alloc.vec.Vec.new String) =
        ok (plan.ctx.atoms.appearance_ids, plan.ctx.atoms.names) :=
  System.Platform.numBits_eq.elim names_ready_32 names_ready_64

private theorem indices_ready_32 (bits : System.Platform.numBits = 32) :
    ssa.atoms.AtomCollector.finish_loop3 39#usize order64 representatives 0#usize
      plan.ctx.atoms.appearance_ids (alloc.vec.Vec.with_capacity U32 37#usize) =
        ok plan.ctx.atoms.sorted := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem indices_ready_64 (bits : System.Platform.numBits = 64) :
    ssa.atoms.AtomCollector.finish_loop3 39#usize order64 representatives 0#usize
      plan.ctx.atoms.appearance_ids (alloc.vec.Vec.with_capacity U32 37#usize) =
        ok plan.ctx.atoms.sorted := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem indices_ready :
    ssa.atoms.AtomCollector.finish_loop3 39#usize order64 representatives 0#usize
      plan.ctx.atoms.appearance_ids (alloc.vec.Vec.with_capacity U32 37#usize) =
        ok plan.ctx.atoms.sorted :=
  System.Platform.numBits_eq.elim indices_ready_32 indices_ready_64

private theorem atomsOfStages {items : alloc.vec.Vec String}
    {n count : Usize} {initial order zero reps : alloc.vec.Vec U32}
    {table : ssa.atoms.AtomTable}
    (size : items.len = n) (namesSize : table.names.len = count)
    (indices : ssa.atoms.AtomCollector.finish_loop0 n (alloc.vec.Vec.with_capacity U32 n) 0#usize =
      ok initial)
    (sorted : ssa.atoms.sort_by_name initial.deref items.deref = ok order.deref)
    (zeros : alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) n 0#u32 = ok zero)
    (marked : ssa.atoms.AtomCollector.finish_loop1 items n order zero 0#usize = ok reps)
    (assigned : ssa.atoms.AtomCollector.finish_loop2 items n 0#usize reps zero
      (alloc.vec.Vec.new String) = ok (table.appearance_ids, table.names))
    (ordered : ssa.atoms.AtomCollector.finish_loop3 n order reps 0#usize
      table.appearance_ids (alloc.vec.Vec.with_capacity U32 count) = ok table.sorted) :
    ssa.atoms.AtomCollector.finish ⟨items⟩ = ok table := by
  have initialSlice : initial.slice = initial.deref := by
    apply Slice.ext
    rw [deref_val]
    rfl
  have orderVec : (⟨order.deref⟩ : alloc.vec.Vec U32) = order := by
    apply alloc.vec.Vec.ext
    change order.deref.val = order.val
    exact deref_val order
  simp only [ssa.atoms.AtomCollector.finish, size, indices, bind_ok, lift,
    alloc.vec.Vec.deref_mut, initialSlice]
  change Std.bind (ssa.atoms.sort_by_name initial.deref items.deref) _ = _
  simp only [sorted, bind_ok, orderVec, zeros, marked, assigned]
  change Std.bind (ssa.atoms.AtomCollector.finish_loop3 n order reps 0#usize
    table.appearance_ids (alloc.vec.Vec.with_capacity U32 table.names.len)) _ = _
  rw [namesSize, ordered, bind_ok]

theorem atoms_ready : ssa.atoms.AtomCollector.finish ⟨appearances⟩ = ok plan.ctx.atoms :=
  atomsOfStages rfl rfl initial_order sorted_appearances zeros_ready representatives_ready
    names_ready indices_ready

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
