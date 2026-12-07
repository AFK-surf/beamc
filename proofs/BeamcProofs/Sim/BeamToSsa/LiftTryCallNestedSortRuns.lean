import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedFixture

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Aeneas Aeneas.Std Result BeamcCore.Lift beamc_core
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

/-- Atom appearances before deduplication, including the seeded and module occurrences. -/
def appearances : alloc.vec.Vec String :=
  vec (echoAtoms.take 29 ++ ["undefined", "error_handler", "undefined_function"] ++ beamModule.atoms.val)
    (by change 39 ≤ Usize.max; scalar_tac)

def emptySortBuffer : alloc.vec.Vec U32 := vec (List.replicate 39 0#u32) (by
  change 39 ≤ Usize.max
  scalar_tac)

def order1 : alloc.vec.Vec U32 :=
  vec [0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 5#u32, 6#u32, 7#u32, 8#u32, 9#u32,
    10#u32, 11#u32, 12#u32, 13#u32, 14#u32, 15#u32, 16#u32, 17#u32, 18#u32, 19#u32,
    20#u32, 21#u32, 22#u32, 23#u32, 24#u32, 25#u32, 26#u32, 27#u32, 28#u32, 29#u32,
    30#u32, 31#u32, 32#u32, 33#u32, 34#u32, 35#u32, 36#u32, 37#u32, 38#u32]

private def order2 : alloc.vec.Vec U32 :=
  vec [0#u32, 1#u32, 3#u32, 2#u32, 5#u32, 4#u32, 6#u32, 7#u32, 9#u32, 8#u32,
    10#u32, 11#u32, 12#u32, 13#u32, 15#u32, 14#u32, 16#u32, 17#u32, 19#u32, 18#u32,
    21#u32, 20#u32, 23#u32, 22#u32, 24#u32, 25#u32, 26#u32, 27#u32, 28#u32, 29#u32,
    30#u32, 31#u32, 33#u32, 32#u32, 34#u32, 35#u32, 37#u32, 36#u32, 38#u32]

private def order4 : alloc.vec.Vec U32 :=
  vec [3#u32, 0#u32, 2#u32, 1#u32, 5#u32, 6#u32, 7#u32, 4#u32, 9#u32, 8#u32,
    10#u32, 11#u32, 12#u32, 13#u32, 15#u32, 14#u32, 16#u32, 19#u32, 18#u32, 17#u32,
    21#u32, 20#u32, 23#u32, 22#u32, 26#u32, 24#u32, 25#u32, 27#u32, 28#u32, 30#u32,
    29#u32, 31#u32, 33#u32, 34#u32, 35#u32, 32#u32, 37#u32, 36#u32, 38#u32]

def order8 : alloc.vec.Vec U32 :=
  vec [5#u32, 6#u32, 7#u32, 3#u32, 0#u32, 2#u32, 1#u32, 4#u32, 12#u32, 13#u32,
    15#u32, 14#u32, 9#u32, 8#u32, 10#u32, 11#u32, 16#u32, 21#u32, 19#u32, 20#u32,
    23#u32, 18#u32, 17#u32, 22#u32, 26#u32, 28#u32, 24#u32, 25#u32, 30#u32, 27#u32,
    29#u32, 31#u32, 37#u32, 36#u32, 33#u32, 34#u32, 38#u32, 35#u32, 32#u32]

theorem sort_progress (names : Slice String) (n : Usize)
    {before after : Slice U32} {buf next : alloc.vec.Vec U32} {width width' : Usize}
    (one : ssa.atoms.sort_by_name_loop0.body names n before buf width =
      ok (.cont (after, next, width'))) :
    ssa.atoms.sort_by_name_loop0 before names n buf width =
      ssa.atoms.sort_by_name_loop0 after names n next width' := by
  unfold ssa.atoms.sort_by_name_loop0
  conv_lhs => rw [loop.eq_1]
  simp only [one, bind_ok]


private theorem sort_round_1 :
    ssa.atoms.sort_by_name_loop0.body appearances.deref 39#usize order1.deref emptySortBuffer 1#usize =
      ok (.cont (order2.deref, order2, 2#usize)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem sort_round_2 :
    ssa.atoms.sort_by_name_loop0.body appearances.deref 39#usize order2.deref order2 2#usize =
      ok (.cont (order4.deref, order4, 4#usize)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem sort_round_4 :
    ssa.atoms.sort_by_name_loop0.body appearances.deref 39#usize order4.deref order4 4#usize =
      ok (.cont (order8.deref, order8, 8#usize)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem sort_first_runs :
    ssa.atoms.sort_by_name_loop0 order1.deref appearances.deref 39#usize emptySortBuffer 1#usize =
      ssa.atoms.sort_by_name_loop0 order8.deref appearances.deref 39#usize order8 8#usize :=
  (sort_progress _ _ sort_round_1).trans
    ((sort_progress _ _ sort_round_2).trans (sort_progress _ _ sort_round_4))

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
