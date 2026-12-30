import BeamcProofs.Sim.BeamToSsa.LiftArithmeticGuardsSort

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ArithmeticGuards

open Aeneas Aeneas.Std Result BeamcCore.Lift beamc_core
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.AtomOrdering.AtomComparison

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

def representatives : alloc.vec.Vec U32 :=
  vec [0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 5#u32, 6#u32, 7#u32, 8#u32, 9#u32,
    10#u32, 11#u32, 12#u32, 13#u32, 14#u32, 15#u32, 16#u32, 17#u32, 18#u32, 19#u32,
    20#u32, 21#u32, 22#u32, 23#u32, 24#u32, 25#u32, 26#u32, 27#u32, 28#u32, 4#u32,
    30#u32, 31#u32, 32#u32, 33#u32, 34#u32, 25#u32, 36#u32, 37#u32, 38#u32]

theorem initial_order :
    ssa.atoms.AtomCollector.finish_loop0 39#usize (alloc.vec.Vec.with_capacity U32 39#usize) 0#usize =
      ok order1 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem alloc_indexes :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) 39#usize 0#u32 = ok emptySortBuffer := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem deduplicate32 (bits : System.Platform.numBits = 32) :
    ssa.atoms.AtomCollector.finish_loop1 appearances 39#usize order64 emptySortBuffer 0#usize =
      ok representatives := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem deduplicate64 (bits : System.Platform.numBits = 64) :
    ssa.atoms.AtomCollector.finish_loop1 appearances 39#usize order64 emptySortBuffer 0#usize =
      ok representatives := by
  conv_lhs => cbv
  with_unfolding_all rfl

theorem deduplicate :
    ssa.atoms.AtomCollector.finish_loop1 appearances 39#usize order64 emptySortBuffer 0#usize =
      ok representatives :=
  System.Platform.numBits_eq.elim deduplicate32 deduplicate64

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ArithmeticGuards
