import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedSort

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Aeneas Aeneas.Std Result BeamcCore.Lift beamc_core
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.AtomOrdering.AtomComparison

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace AtomRepresentatives

/-- Earliest appearance index of each atom in the fixture. -/
def representatives : alloc.vec.Vec U32 :=
  vec [0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 5#u32, 6#u32, 7#u32, 8#u32, 9#u32,
    10#u32, 11#u32, 12#u32, 13#u32, 14#u32, 15#u32, 16#u32, 17#u32, 18#u32, 19#u32,
    20#u32, 21#u32, 22#u32, 23#u32, 24#u32, 25#u32, 26#u32, 27#u32, 28#u32, 4#u32,
    30#u32, 31#u32, 32#u32, 33#u32, 34#u32, 35#u32, 25#u32, 37#u32, 38#u32]

private theorem representatives_ready_32 (bits : System.Platform.numBits = 32) :
    ssa.atoms.AtomCollector.finish_loop1 appearances 39#usize order64 emptySortBuffer 0#usize =
      ok representatives := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem representatives_ready_64 (bits : System.Platform.numBits = 64) :
    ssa.atoms.AtomCollector.finish_loop1 appearances 39#usize order64 emptySortBuffer 0#usize =
      ok representatives := by
  conv_lhs => cbv
  with_unfolding_all rfl

theorem representatives_ready :
    ssa.atoms.AtomCollector.finish_loop1 appearances 39#usize order64 emptySortBuffer 0#usize =
      ok representatives :=
  System.Platform.numBits_eq.elim representatives_ready_32 representatives_ready_64

end AtomRepresentatives

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
