import BeamcProofs.Sim.BeamToSsa.LiftArithmeticGuardsAtomRepresentatives

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ArithmeticGuards

open Aeneas Aeneas.Std Result BeamcCore.Lift beamc_core
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

def atomTable : ssa.atoms.AtomTable :=
  ⟨atoms, vec [26#u32, 36#u32, 34#u32, 35#u32, 28#u32, 5#u32, 6#u32, 12#u32, 13#u32, 15#u32,
    14#u32, 7#u32, 16#u32, 9#u32, 24#u32, 25#u32, 3#u32, 29#u32, 21#u32, 32#u32,
    0#u32, 8#u32, 10#u32, 19#u32, 20#u32, 33#u32, 31#u32, 23#u32, 18#u32, 2#u32,
    17#u32, 22#u32, 1#u32, 27#u32, 11#u32, 4#u32, 30#u32],
    vec [0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 5#u32, 6#u32, 7#u32, 8#u32, 9#u32,
    10#u32, 11#u32, 12#u32, 13#u32, 14#u32, 15#u32, 16#u32, 17#u32, 18#u32, 19#u32,
    20#u32, 21#u32, 22#u32, 23#u32, 24#u32, 25#u32, 26#u32, 27#u32, 28#u32, 4#u32,
    29#u32, 30#u32, 31#u32, 32#u32, 33#u32, 25#u32, 34#u32, 35#u32, 36#u32]⟩

private theorem collect_names :
    ssa.atoms.AtomCollector.finish_loop2 appearances 39#usize 0#usize representatives emptySortBuffer
      (alloc.vec.Vec.new String) = ok (atomTable.appearance_ids, atoms) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem rank_names :
    ssa.atoms.AtomCollector.finish_loop3 39#usize order64 representatives 0#usize atomTable.appearance_ids
      (alloc.vec.Vec.with_capacity U32 37#usize) = ok atomTable.sorted := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem atoms_ready : ssa.atoms.AtomCollector.finish ⟨appearances⟩ = ok atomTable := by
  have size : alloc.vec.Vec.len appearances = 39#usize := rfl
  simp only [ssa.atoms.AtomCollector.finish, size, initial_order, bind_ok, lift]
  change Std.bind (ssa.atoms.sort_by_name order1.deref appearances.deref) _ = _
  rw [sorted_appearances, bind_ok]
  rw [alloc_indexes, bind_ok]
  change Std.bind (ssa.atoms.AtomCollector.finish_loop1 appearances 39#usize order64 emptySortBuffer 0#usize) _ = _
  rw [deduplicate]
  simp only [bind_ok]
  change Std.bind (ssa.atoms.AtomCollector.finish_loop2 appearances 39#usize 0#usize representatives emptySortBuffer
    (alloc.vec.Vec.new String)) _ = _
  rw [collect_names, bind_ok]
  change Std.bind (ssa.atoms.AtomCollector.finish_loop3 39#usize order64 representatives 0#usize atomTable.appearance_ids
    (alloc.vec.Vec.with_capacity U32 37#usize)) _ = _
  rw [rank_names, bind_ok]
  rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ArithmeticGuards
