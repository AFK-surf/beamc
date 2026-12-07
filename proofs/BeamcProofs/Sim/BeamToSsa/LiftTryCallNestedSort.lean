import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedSortRuns

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Aeneas Aeneas.Std Result BeamcCore.Lift beamc_core
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

private def order16 : alloc.vec.Vec U32 :=
  vec [5#u32, 6#u32, 12#u32, 13#u32, 15#u32, 14#u32, 7#u32, 9#u32, 3#u32, 0#u32,
    8#u32, 10#u32, 2#u32, 1#u32, 11#u32, 4#u32, 26#u32, 28#u32, 16#u32, 24#u32,
    25#u32, 30#u32, 21#u32, 19#u32, 20#u32, 23#u32, 18#u32, 17#u32, 22#u32, 27#u32,
    29#u32, 31#u32, 37#u32, 36#u32, 33#u32, 34#u32, 38#u32, 35#u32, 32#u32]

private def order32 : alloc.vec.Vec U32 :=
  vec [26#u32, 28#u32, 5#u32, 6#u32, 12#u32, 13#u32, 15#u32, 14#u32, 7#u32, 16#u32,
    9#u32, 24#u32, 25#u32, 3#u32, 30#u32, 21#u32, 0#u32, 8#u32, 10#u32, 19#u32,
    20#u32, 23#u32, 18#u32, 2#u32, 17#u32, 22#u32, 1#u32, 27#u32, 11#u32, 4#u32,
    29#u32, 31#u32, 37#u32, 36#u32, 33#u32, 34#u32, 38#u32, 35#u32, 32#u32]

private def order64 : alloc.vec.Vec U32 :=
  vec [26#u32, 37#u32, 28#u32, 5#u32, 6#u32, 12#u32, 13#u32, 15#u32, 14#u32, 7#u32,
    16#u32, 9#u32, 24#u32, 25#u32, 36#u32, 3#u32, 30#u32, 21#u32, 33#u32, 0#u32,
    8#u32, 34#u32, 38#u32, 10#u32, 19#u32, 20#u32, 35#u32, 32#u32, 23#u32, 18#u32,
    2#u32, 17#u32, 22#u32, 1#u32, 27#u32, 11#u32, 4#u32, 29#u32, 31#u32]

private theorem sort_round_8 :
    ssa.atoms.sort_by_name_loop0.body appearances.deref 39#usize order8.deref order8 8#usize =
      ok (.cont (order16.deref, order16, 16#usize)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem sort_round_16 :
    ssa.atoms.sort_by_name_loop0.body appearances.deref 39#usize order16.deref order16 16#usize =
      ok (.cont (order32.deref, order32, 32#usize)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem sort_round_32 :
    ssa.atoms.sort_by_name_loop0.body appearances.deref 39#usize order32.deref order32 32#usize =
      ok (.cont (order64.deref, order64, 64#usize)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem sort_finished :
    ssa.atoms.sort_by_name_loop0 order64.deref appearances.deref 39#usize order64 64#usize = ok order64.deref := by
  unfold ssa.atoms.sort_by_name_loop0
  conv_lhs => rw [loop.eq_1]
  have stop : ssa.atoms.sort_by_name_loop0.body appearances.deref 39#usize order64.deref order64 64#usize =
      ok (.done order64.deref) := by with_unfolding_all rfl
  simp only [stop, bind_ok]

theorem sorted_appearances : ssa.atoms.sort_by_name order1.deref appearances.deref = ok order64.deref := by
  have buffer : alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      39#usize 0#u32 = ok emptySortBuffer := by
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      with_unfolding_all rfl
  change Std.bind (alloc.vec.Vec.resize _ _ 39#usize _) (fun buf =>
    ssa.atoms.sort_by_name_loop0 order1.deref appearances.deref 39#usize buf 1#usize) = _
  rw [buffer, bind_ok, sort_first_runs, sort_progress _ _ sort_round_8,
    sort_progress _ _ sort_round_16, sort_progress _ _ sort_round_32, sort_finished]

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
