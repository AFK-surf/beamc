import BeamcProofs.Sim.BeamToSsa.LiftMapMultiFixture

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapMulti

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Opt.ssa.verify
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

/-- The lookup segment has a miss edge and a successor where both results
are defined. The map guard selects the normal block or the rejecting update. -/
def graph : SegGraph where
  base := vec [0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 6#u32]
  ibase := vec [0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 7#u32, 7#u32]
  seg := vec [0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 1#u32]
  sstart := vec [0#u32, 1#u32, 3#u32, 3#u32, 3#u32, 5#u32, 5#u32, 6#u32]
  slist := vec [1#u32, 4#u32, 3#u32, 6#u32, 5#u32, 2#u32]
  pstart := vec [0#u32, 0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 5#u32, 6#u32]
  plist := vec [0#u32, 6#u32, 1#u32, 1#u32, 4#u32, 4#u32]

def dom : DomInfo :=
  ⟨vec [0#u32, 0#u32, 0#u32, 0#u32, 1#u32, 1#u32, 1#u32, 1#u32,
      2#u32, 2#u32, 3#u32, 3#u32, 3#u32, NONE, 1#u32, 4#u32, 5#u32, 5#u32, 5#u32, 2#u32, 3#u32],
    vec [(-1)#i64, (-1)#i64, (-1)#i64, (-1)#i64, (-1)#i64, (-1)#i64, (-1)#i64, (-1)#i64,
      (-1)#i64, (-1)#i64, (-1)#i64, (-1)#i64, (-1)#i64, 0#i64, 0#i64, 0#i64, (-1)#i64, (-1)#i64,
      2#i64, 0#i64, 0#i64],
    vec [0#u32, 1#u32, 8#u32, 2#u32, 4#u32, 5#u32, 7#u32],
    vec [13#u32, 12#u32, 9#u32, 3#u32, 11#u32, 6#u32, 10#u32]⟩

def idom : alloc.vec.Vec U32 := vec [0#u32, 0#u32, 6#u32, 1#u32, 1#u32, 4#u32, 4#u32]

theorem build_graph : build_segments function = ok graph := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem definitions : collect_defs function graph = ok (some ⟨dom.def_node, dom.def_pos⟩) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem dominator_tree :
    dominators graph = ok (idom, vec [0#u32, 1#u32, 6#u32, 2#u32, 3#u32, 4#u32, 5#u32]) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem intervals : dom_intervals idom.deref = ok (dom.pre, dom.post) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapMulti
