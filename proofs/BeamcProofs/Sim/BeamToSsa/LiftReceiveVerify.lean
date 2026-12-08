import BeamcProofs.Sim.BeamToSsa.LiftReceiveVerifyGraph

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Receive

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Opt.ssa.verify
open scoped Evaluation

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private theorem verify_code_ok : verify_code function = ok VERIFY_OK := by
  unfold verify_code
  have header : check_header function = ok VERIFY_OK := by
    rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  rw [header]
  simp only [bind_ok, bne_self_eq_false, Bool.false_eq_true, ite_false,
    build_graph, definitions, dominator_tree]
  change Aeneas.Std.bind (dom_intervals idom.deref) _ = _
  rw [intervals, bind_ok]
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

/-- Verify the compacted production rows, including the receive backedge. -/
theorem verified : ssa.verify.verify_function function = ok (.Ok ()) := by
  simp [ssa.verify.verify_function, verify_code_ok, bind_ok]

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Receive
