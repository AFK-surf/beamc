import BeamcProofs.Sim.BeamToSsa.LiftIndirectCallVerifyGraph
import BeamcProofs.Sim.BeamToSsa.LiftClosureVerify

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.IndirectCall

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Opt.ssa.verify
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private theorem header_ok : check_header caller = ok VERIFY_OK := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem uses_ok : check_all_uses caller graph dom = ok VERIFY_OK := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem certificate_ok : check_dom_certificate graph idom.deref dom.pre.deref dom.post.deref = ok true := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv

private theorem reductions_ok : check_reductions caller = ok VERIFY_OK := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem verify_code_ok : verify_code caller = ok VERIFY_OK := by
  unfold verify_code
  simp only [header_ok, bind_ok, bne_self_eq_false, Bool.false_eq_true, ite_false,
    build_graph, definitions, dominator_tree]
  change Aeneas.Std.bind (dom_intervals idom.deref) _ = _
  rw [intervals, bind_ok]
  change Aeneas.Std.bind (check_all_uses caller graph dom) _ = _
  simp only [uses_ok, bind_ok, bne_self_eq_false, Bool.false_eq_true, ite_false, certificate_ok,
    ite_true, reductions_ok]

private theorem verified_caller : ssa.verify.verify_function caller = ok (.Ok ()) := by
  simp [ssa.verify.verify_function, verify_code_ok, bind_ok]

theorem verified (isCaller : Bool) : ssa.verify.verify_function (function isCaller) = ok (.Ok ()) := by
  cases isCaller
  · exact TailCall.verifyCallee
  · exact verified_caller

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.IndirectCall
