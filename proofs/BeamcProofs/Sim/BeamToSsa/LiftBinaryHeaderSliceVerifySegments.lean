import BeamcProofs.Sim.BeamToSsa.LiftBinaryHeaderSliceFixture

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryHeaderSlice

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Opt.ssa.verify
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

/-- Each guarded extraction contributes a failure segment and a successor
segment where its destination is available. -/
def graph : SegGraph where
  base := vec [0#u32, 1#u32, 6#u32, 7#u32, 8#u32, 9#u32, 10#u32, 11#u32]
  ibase := vec [0#u32, 1#u32, 8#u32, 9#u32, 9#u32, 9#u32, 9#u32, 9#u32, 10#u32]
  seg := vec [0#u32, 0#u32, 1#u32, 1#u32, 2#u32, 2#u32, 3#u32, 4#u32, 0#u32, 0#u32]
  sstart := vec [0#u32, 1#u32, 3#u32, 5#u32, 7#u32, 9#u32, 11#u32, 11#u32, 12#u32, 13#u32, 14#u32, 15#u32, 15#u32]
  slist := vec [1#u32, 7#u32, 2#u32, 8#u32, 3#u32, 9#u32, 4#u32, 10#u32, 5#u32, 11#u32, 6#u32, 6#u32, 6#u32, 6#u32, 6#u32]
  pstart := vec [0#u32, 0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 5#u32, 10#u32, 11#u32, 12#u32, 13#u32, 14#u32, 15#u32]
  plist := vec [0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 5#u32, 7#u32, 8#u32, 9#u32, 10#u32, 1#u32, 2#u32, 3#u32, 4#u32, 5#u32]

private theorem build_graph32 (bits : System.Platform.numBits = 32) :
    build_segments function = ok graph := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem build_graph64 (bits : System.Platform.numBits = 64) :
    build_segments function = ok graph := by
  conv_lhs => cbv
  with_unfolding_all rfl

theorem build_graph : build_segments function = ok graph :=
  System.Platform.numBits_eq.elim build_graph32 build_graph64

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryHeaderSlice
