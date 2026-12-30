import BeamcProofs.Sim.BeamToSsa.LiftAtomOrderEvaluation
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedFixture

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Aeneas Aeneas.Std Result BeamcCore.Lift beamc_core
open BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.AtomOrdering (copyBuffer)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.AtomOrdering.AtomComparison
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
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

def order2 : alloc.vec.Vec U32 :=
  vec [0#u32, 1#u32, 3#u32, 2#u32, 5#u32, 4#u32, 6#u32, 7#u32, 9#u32, 8#u32,
    10#u32, 11#u32, 12#u32, 13#u32, 15#u32, 14#u32, 16#u32, 17#u32, 19#u32, 18#u32,
    21#u32, 20#u32, 23#u32, 22#u32, 24#u32, 25#u32, 26#u32, 27#u32, 28#u32, 29#u32,
    30#u32, 31#u32, 33#u32, 32#u32, 34#u32, 35#u32, 37#u32, 36#u32, 38#u32]

def order4 : alloc.vec.Vec U32 :=
  vec [3#u32, 0#u32, 2#u32, 1#u32, 5#u32, 6#u32, 7#u32, 4#u32, 9#u32, 8#u32,
    10#u32, 11#u32, 12#u32, 13#u32, 15#u32, 14#u32, 16#u32, 19#u32, 18#u32, 17#u32,
    21#u32, 20#u32, 23#u32, 22#u32, 26#u32, 24#u32, 25#u32, 27#u32, 28#u32, 30#u32,
    29#u32, 31#u32, 33#u32, 34#u32, 35#u32, 32#u32, 37#u32, 36#u32, 38#u32]

/-- The checked result of one merge pass over the fixture appearances. -/
abbrev MergePass (src buffer next : alloc.vec.Vec U32) (width nextWidth : Usize) : Prop :=
  ssa.atoms.sort_by_name_loop0.body appearances.deref 39#usize src.deref buffer width =
    ok (.cont (next.deref, next, nextWidth))

/-- Assemble a merge pass without reevaluating the buffer copy for each fixture. -/
theorem mergePass_of_buffer {src buffer next : alloc.vec.Vec U32} {width nextWidth : Usize}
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

private theorem sort_round_1_32 (bits : System.Platform.numBits = 32) :
    MergePass order1 emptySortBuffer order2 1#usize 2#usize := by
  apply mergePass_of_buffer (by with_unfolding_all decide) (by rfl) (by rfl)
  · conv_lhs => cbv
    with_unfolding_all rfl
  · conv_lhs => cbv
    with_unfolding_all rfl

private theorem sort_round_1_64 (bits : System.Platform.numBits = 64) :
    MergePass order1 emptySortBuffer order2 1#usize 2#usize := by
  apply mergePass_of_buffer (by with_unfolding_all decide) (by rfl) (by rfl)
  · conv_lhs => cbv
    with_unfolding_all rfl
  · conv_lhs => cbv
    with_unfolding_all rfl

theorem sort_round_1 : MergePass order1 emptySortBuffer order2 1#usize 2#usize :=
  System.Platform.numBits_eq.elim sort_round_1_32 sort_round_1_64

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

theorem sort_round_2 : MergePass order2 order2 order4 2#usize 4#usize :=
  System.Platform.numBits_eq.elim sort_round_2_32 sort_round_2_64


end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
