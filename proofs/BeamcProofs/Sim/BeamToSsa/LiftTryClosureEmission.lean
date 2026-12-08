import BeamcProofs.Sim.BeamToSsa.LiftTryClosureLiveness

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000
set_option pp.maxSteps 700

private def rawEntry (isCaller : Bool) : ssa.SsaBlock :=
  if isCaller then { callerEntry with term := .Jump 2#u32 (vec [0#u32, 1#u32]) } else echoRawEntry

private def emptyInfo : ssa.SsaBlock := ⟨1#u32, vec [], vec [], .Unreachable⟩
private def emptyBody (isCaller : Bool) : ssa.SsaBlock :=
  if isCaller then ⟨2#u32, vec [2#u32, 3#u32], vec [], .Unreachable⟩ else echoRawBefore
private def emptyHandler : ssa.SsaBlock := ⟨3#u32, vec [4#u32], vec [], .Unreachable⟩
private def deadInfo (isCaller : Bool) : ssa.SsaBlock :=
  if isCaller then ⟨1#u32, vec [], vec [.ConstAtom 5#u32 8#u32], .Raise 2#u64 5#u32⟩ else echoRawDead

def scheduled (raises isCaller : Bool) : FnLift :=
  { ready raises isCaller with
    blocks := if isCaller then vec [rawEntry true, emptyInfo, emptyBody true, emptyHandler]
      else vec [echoRawEntry, emptyInfo, echoRawBefore]
    val_types := if isCaller then vec (List.replicate 5 .Term) else vec [.Term, .Term]
    ssa_of := if isCaller then vec [1#u32, 2#u32, 3#u32] else vec [1#u32, 2#u32]
    param_regs := if isCaller then vec [vec [], vec [0#u32, 1#u32], vec [3#u32]]
      else vec [vec [], vec [0#u32]]
    regs := if isCaller then vec [some 0#u32, some 1#u32, none, none, none]
      else vec [some 0#u32, none, none] }

def afterInfo (raises isCaller : Bool) : FnLift :=
  { scheduled raises isCaller with
    blocks := if isCaller then vec [rawEntry true, deadInfo true, emptyBody true, emptyHandler]
      else vec [echoRawEntry, echoRawDead, echoRawBefore]
    val_types := if isCaller then vec (List.replicate 6 .Term) else vec [.Term, .Term, .Term]
    regs := if isCaller then vec [none, none, none, none, none] else vec [none, none, none] }

private def rawBody : ssa.SsaBlock := { callerBody 4#u32 with id := 2#u32 }
private def trampoline : ssa.SsaBlock := ⟨4#u32, vec [], vec [], .Jump 3#u32 (vec [3#u32])⟩

def afterBody (raises isCaller : Bool) : FnLift :=
  { afterInfo raises isCaller with
    blocks := if isCaller then vec [rawEntry true, deadInfo true, rawBody, emptyHandler, trampoline]
      else vec [echoRawEntry, echoRawDead, { calleeBody raises with id := 2#u32 }]
    val_types := if isCaller then vec (List.replicate 8 .Term) else (callee raises).val_types
    regs := if isCaller then vec [some 7#u32, none, none, none, none] else vec [some 1#u32, none, none] }

def emitted (raises isCaller : Bool) : FnLift :=
  if isCaller then
    { afterBody raises true with
      blocks := vec [rawEntry true, deadInfo true, rawBody, { callerHandler with id := 3#u32 }, trampoline]
      val_types := caller.val_types
      regs := vec [some 11#u32, some 9#u32, some 10#u32, none, none] }
  else afterBody raises false

private theorem emit_caller_info (raises : Bool) :
    FnLift.lift_block (scheduled raises true) (input raises) 0#usize = ok (.Ok (), afterInfo raises true) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

private theorem emit_callee_info (raises : Bool) :
    FnLift.lift_block (scheduled raises false) (input raises) 0#usize = ok (.Ok (), afterInfo raises false) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem emit_info (raises isCaller : Bool) :
    FnLift.lift_block (scheduled raises isCaller) (input raises) 0#usize = ok (.Ok (), afterInfo raises isCaller) := by
  cases isCaller
  · exact emit_callee_info raises
  · exact emit_caller_info raises

private theorem emit_protected32 (raises : Bool) (bits : System.Platform.numBits = 32) :
    FnLift.lift_block (afterInfo raises true) (input raises) 1#usize =
      ok (.Ok (), afterBody raises true) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem emit_protected64 (raises : Bool) (bits : System.Platform.numBits = 64) :
    FnLift.lift_block (afterInfo raises true) (input raises) 1#usize =
      ok (.Ok (), afterBody raises true) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem emit_protected (raises : Bool) :
    FnLift.lift_block (afterInfo raises true) (input raises) 1#usize =
      ok (.Ok (), afterBody raises true) := by
  rcases System.Platform.numBits_eq with bits | bits
  · exact emit_protected32 raises bits
  · exact emit_protected64 raises bits

private theorem emit_handler32 (raises : Bool) (bits : System.Platform.numBits = 32) :
    FnLift.lift_block (afterBody raises true) (input raises) 2#usize =
      ok (.Ok (), emitted raises true) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem emit_handler64 (raises : Bool) (bits : System.Platform.numBits = 64) :
    FnLift.lift_block (afterBody raises true) (input raises) 2#usize =
      ok (.Ok (), emitted raises true) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem emit_handler (raises : Bool) :
    FnLift.lift_block (afterBody raises true) (input raises) 2#usize =
      ok (.Ok (), emitted raises true) := by
  rcases System.Platform.numBits_eq with bits | bits
  · exact emit_handler32 raises bits
  · exact emit_handler64 raises bits

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure
