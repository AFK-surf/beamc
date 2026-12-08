import BeamcProofs.Sim.BeamToSsa.LiftTryClosureLambda
import BeamcProofs.Sim.BeamToSsa.LiftTailCallVerify

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Opt.ssa.verify
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private def callerGraph : SegGraph where
  base := vec [0#u32, 1#u32, 3#u32, 4#u32]
  ibase := vec [0#u32, 1#u32, 3#u32, 5#u32, 5#u32]
  seg := vec (List.replicate 5 0#u32)
  sstart := vec [0#u32, 1#u32, 3#u32, 3#u32, 3#u32, 4#u32]
  slist := vec [1#u32, 4#u32, 2#u32, 3#u32]
  pstart := vec [0#u32, 0#u32, 1#u32, 2#u32, 3#u32, 4#u32]
  plist := vec [0#u32, 1#u32, 4#u32, 1#u32]

private theorem build_graph : build_segments caller = ok callerGraph := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem check_caller_header : check_header caller = ok VERIFY_OK := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem verify_caller_code32 (bits : System.Platform.numBits = 32) :
    verify_code caller = ok VERIFY_OK := by
  unfold verify_code
  rw [check_caller_header]
  simp only [bind_ok, bne_self_eq_false, Bool.false_eq_true, ite_false, build_graph]
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem verify_caller_code64 (bits : System.Platform.numBits = 64) :
    verify_code caller = ok VERIFY_OK := by
  unfold verify_code
  rw [check_caller_header]
  simp only [bind_ok, bne_self_eq_false, Bool.false_eq_true, ite_false, build_graph]
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem verify_caller_code : verify_code caller = ok VERIFY_OK := by
  rcases System.Platform.numBits_eq with bits | bits
  · exact verify_caller_code32 bits
  · exact verify_caller_code64 bits

private theorem verifyCaller : ssa.verify.verify_function caller = ok (.Ok ()) := by
  simp [ssa.verify.verify_function, verify_caller_code, bind_ok]

theorem verified (raises isCaller : Bool) : ssa.verify.verify_function (function raises isCaller) = ok (.Ok ()) := by
  cases isCaller
  · cases raises
    · exact TailCall.verifyCallee
    · exact verifyRaisingCallee
  · exact verifyCaller

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure
