import BeamcProofs.Sim.BeamToSsa.LiftArithmeticGuardsFixture
import BeamcProofs.Sim.BeamToSsa.LiftAtomOrderEvaluation

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ArithmeticGuards

open Aeneas Aeneas.Std Result BeamcCore.Lift beamc_core
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.AtomOrdering.AtomComparison

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private def order4 : alloc.vec.Vec U32 :=
  vec [3#u32, 0#u32, 2#u32, 1#u32, 5#u32, 6#u32, 7#u32, 4#u32, 9#u32, 8#u32,
    10#u32, 11#u32, 12#u32, 13#u32, 15#u32, 14#u32, 16#u32, 19#u32, 18#u32, 17#u32,
    21#u32, 20#u32, 23#u32, 22#u32, 26#u32, 24#u32, 25#u32, 27#u32, 28#u32, 30#u32,
    29#u32, 31#u32, 35#u32, 33#u32, 34#u32, 32#u32, 38#u32, 36#u32, 37#u32]

def order8 : alloc.vec.Vec U32 :=
  vec [5#u32, 6#u32, 7#u32, 3#u32, 0#u32, 2#u32, 1#u32, 4#u32, 12#u32, 13#u32,
    15#u32, 14#u32, 9#u32, 8#u32, 10#u32, 11#u32, 16#u32, 21#u32, 19#u32, 20#u32,
    23#u32, 18#u32, 17#u32, 22#u32, 26#u32, 28#u32, 24#u32, 25#u32, 30#u32, 27#u32,
    29#u32, 31#u32, 38#u32, 36#u32, 37#u32, 35#u32, 33#u32, 34#u32, 32#u32]

theorem sort_progress {before after : Slice U32} {buf next : alloc.vec.Vec U32} {width width' : Usize}
    (one : ssa.atoms.sort_by_name_loop0.body appearances.deref 39#usize before buf width =
      ok (.cont (after, next, width'))) :
    ssa.atoms.sort_by_name_loop0 before appearances.deref 39#usize buf width =
      ssa.atoms.sort_by_name_loop0 after appearances.deref 39#usize next width' := by
  unfold ssa.atoms.sort_by_name_loop0
  conv_lhs => rw [loop.eq_1]
  simp only [one, bind_ok]

private theorem sort_round_2_32 (bits : System.Platform.numBits = 32) :
    MergePass order2 order2 order4 2#usize 4#usize := by
  apply mergePass_of_buffer (by with_unfolding_all decide) (by rfl) (by rfl)
  · conv_lhs => cbv
    with_unfolding_all rfl
  · conv_lhs => cbv
    with_unfolding_all rfl

private theorem sort_round_2_64 (bits : System.Platform.numBits = 64) :
    MergePass order2 order2 order4 2#usize 4#usize := by
  apply mergePass_of_buffer (by with_unfolding_all decide) (by rfl) (by rfl)
  · conv_lhs => cbv
    with_unfolding_all rfl
  · conv_lhs => cbv
    with_unfolding_all rfl

private theorem sort_round_2 : MergePass order2 order2 order4 2#usize 4#usize :=
  System.Platform.numBits_eq.elim sort_round_2_32 sort_round_2_64

private theorem sort_round_4_32 (bits : System.Platform.numBits = 32) :
    MergePass order4 order4 order8 4#usize 8#usize := by
  apply mergePass_of_buffer (by with_unfolding_all decide) (by rfl) (by rfl)
  · conv_lhs => cbv
    with_unfolding_all rfl
  · conv_lhs => cbv
    with_unfolding_all rfl

private theorem sort_round_4_64 (bits : System.Platform.numBits = 64) :
    MergePass order4 order4 order8 4#usize 8#usize := by
  apply mergePass_of_buffer (by with_unfolding_all decide) (by rfl) (by rfl)
  · conv_lhs => cbv
    with_unfolding_all rfl
  · conv_lhs => cbv
    with_unfolding_all rfl

private theorem sort_round_4 : MergePass order4 order4 order8 4#usize 8#usize :=
  System.Platform.numBits_eq.elim sort_round_4_32 sort_round_4_64

theorem sort_first_runs :
    ssa.atoms.sort_by_name_loop0 order1.deref appearances.deref 39#usize emptySortBuffer 1#usize =
      ssa.atoms.sort_by_name_loop0 order8.deref appearances.deref 39#usize order8 8#usize :=
  (sort_progress sort_round_1).trans
    ((sort_progress sort_round_2).trans (sort_progress sort_round_4))

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ArithmeticGuards
