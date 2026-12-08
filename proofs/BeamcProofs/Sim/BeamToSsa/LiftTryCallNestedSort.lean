import BeamcProofs.Sim.BeamToSsa.LiftAtomOrderEvaluation
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedSortRuns

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Aeneas Aeneas.Std Result BeamcCore.Lift beamc_core
open BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.AtomOrdering (copyBuffer)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.AtomOrdering.AtomComparison

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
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

/-- The appearance indices after all merge passes. -/
def order64 : alloc.vec.Vec U32 :=
  vec [26#u32, 37#u32, 28#u32, 5#u32, 6#u32, 12#u32, 13#u32, 15#u32, 14#u32, 7#u32,
    16#u32, 9#u32, 24#u32, 25#u32, 36#u32, 3#u32, 30#u32, 21#u32, 33#u32, 0#u32,
    8#u32, 34#u32, 38#u32, 10#u32, 19#u32, 20#u32, 35#u32, 32#u32, 23#u32, 18#u32,
    2#u32, 17#u32, 22#u32, 1#u32, 27#u32, 11#u32, 4#u32, 29#u32, 31#u32]

/-- The checked result of one merge pass over the fixture appearances. -/
private abbrev MergePass (src buffer next : alloc.vec.Vec U32) (width nextWidth : Usize) : Prop :=
  ssa.atoms.sort_by_name_loop0.body appearances.deref 39#usize src.deref buffer width =
    ok (.cont (next.deref, next, nextWidth))

/-- Assemble a merge pass without reevaluating the buffer copy for each fixture. -/
private theorem mergePass_of_buffer {src buffer next : alloc.vec.Vec U32} {width nextWidth : Usize}
    (active : width < 39#usize) (srcLen : src.val.length = 39)
    (nextLen : next.val.length = 39)
    (merged : ssa.atoms.sort_by_name_loop0_loop0 src.deref appearances.deref
      39#usize buffer width 0#usize = ok next)
    (doubled : width * 2#usize = ok nextWidth) :
    MergePass src buffer next width nextWidth := by
  have copied := copyBuffer next src.deref 39#usize 0#usize
    (by simpa using nextLen) (by simpa using srcLen) (by simp)
  simp only [MergePass, ssa.atoms.sort_by_name_loop0.body, ite_eq_left active, merged,
    bind_ok, copied, doubled]

private theorem sort_round_8_32 (bits : System.Platform.numBits = 32) :
    MergePass order8 order8 order16 8#usize 16#usize := by
  apply mergePass_of_buffer (by with_unfolding_all decide) (by rfl) (by rfl)
  · conv_lhs => cbv
    with_unfolding_all rfl
  · conv_lhs => cbv
    with_unfolding_all rfl

private theorem sort_round_8_64 (bits : System.Platform.numBits = 64) :
    MergePass order8 order8 order16 8#usize 16#usize := by
  apply mergePass_of_buffer (by with_unfolding_all decide) (by rfl) (by rfl)
  · conv_lhs => cbv
    with_unfolding_all rfl
  · conv_lhs => cbv
    with_unfolding_all rfl

private theorem sort_round_8 : MergePass order8 order8 order16 8#usize 16#usize :=
  System.Platform.numBits_eq.elim sort_round_8_32 sort_round_8_64

private theorem sort_round_16_32 (bits : System.Platform.numBits = 32) :
    MergePass order16 order16 order32 16#usize 32#usize := by
  apply mergePass_of_buffer (by with_unfolding_all decide) (by rfl) (by rfl)
  · conv_lhs => cbv
    with_unfolding_all rfl
  · conv_lhs => cbv
    with_unfolding_all rfl

private theorem sort_round_16_64 (bits : System.Platform.numBits = 64) :
    MergePass order16 order16 order32 16#usize 32#usize := by
  apply mergePass_of_buffer (by with_unfolding_all decide) (by rfl) (by rfl)
  · conv_lhs => cbv
    with_unfolding_all rfl
  · conv_lhs => cbv
    with_unfolding_all rfl

private theorem sort_round_16 : MergePass order16 order16 order32 16#usize 32#usize :=
  System.Platform.numBits_eq.elim sort_round_16_32 sort_round_16_64

private theorem sort_round_32_32 (bits : System.Platform.numBits = 32) :
    MergePass order32 order32 order64 32#usize 64#usize := by
  apply mergePass_of_buffer (by with_unfolding_all decide) (by rfl) (by rfl)
  · conv_lhs => cbv
    with_unfolding_all rfl
  · conv_lhs => cbv
    with_unfolding_all rfl

private theorem sort_round_32_64 (bits : System.Platform.numBits = 64) :
    MergePass order32 order32 order64 32#usize 64#usize := by
  apply mergePass_of_buffer (by with_unfolding_all decide) (by rfl) (by rfl)
  · conv_lhs => cbv
    with_unfolding_all rfl
  · conv_lhs => cbv
    with_unfolding_all rfl

private theorem sort_round_32 : MergePass order32 order32 order64 32#usize 64#usize :=
  System.Platform.numBits_eq.elim sort_round_32_32 sort_round_32_64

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
