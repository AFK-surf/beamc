import BeamcProofs.Sim.BeamToSsa.LiftSelectApplyLiveness

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.SelectApply

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private def entry : ssa.SsaBlock := { callerEntry with term := .Jump 2#u32 (vec [0#u32, 1#u32, 2#u32]) }

private def blank (id : U32) (params : alloc.vec.Vec U32 := vec []) : ssa.SsaBlock :=
  ⟨id, params, vec [], .Unreachable⟩

private def dispatch : ssa.SsaBlock :=
  { callerSelect with
    id := 2#u32
    term := .Switch 3#u32 .Exact (vec [⟨.Small 1#i64, 3#u32, vec []⟩, ⟨.Small 2#i64, 4#u32, vec []⟩])
      5#u32 (vec [3#u32, 4#u32, 5#u32]) }

private def infoBlock : ssa.SsaBlock :=
  ⟨1#u32, vec [], vec [.ConstAtom 9#u32 8#u32], .Raise 2#u64 9#u32⟩

private def blankDispatch : ssa.SsaBlock := blank 2#u32 (vec [3#u32, 4#u32, 5#u32])
private def blankDefault : ssa.SsaBlock := blank 5#u32 (vec [6#u32, 7#u32, 8#u32])
private def firstCase : ssa.SsaBlock := callerCase 3#u32 10#u32 11#i64
private def secondCase : ssa.SsaBlock := callerCase 4#u32 11#u32 22#i64

def scheduled (isCaller : Bool) : FnLift :=
  { ready isCaller with
    blocks := if isCaller then vec [entry, blank 1#u32, blankDispatch, blank 3#u32, blank 4#u32, blankDefault]
      else vec [echoRawEntry, blank 1#u32, echoRawBefore]
    val_types := if isCaller then vec (List.replicate 9 .Term) else vec [.Term, .Term]
    ssa_of := if isCaller then vec [1#u32, 2#u32, 3#u32, 4#u32, 5#u32] else vec [1#u32, 2#u32]
    param_regs := if isCaller then vec [vec [], vec [0#u32, 1#u32, 2#u32], vec [], vec [], vec [0#u32, 1#u32, 2#u32]]
      else vec [vec [], vec [0#u32]]
    regs := if isCaller then vec [some 0#u32, some 1#u32, some 2#u32] else vec [some 0#u32, none, none] }

def afterInfo (isCaller : Bool) : FnLift :=
  { scheduled isCaller with
    blocks := if isCaller then vec [entry, infoBlock, blankDispatch, blank 3#u32, blank 4#u32, blankDefault]
      else vec [echoRawEntry, echoRawDead, echoRawBefore]
    val_types := if isCaller then vec (List.replicate 10 .Term) else TailCall.callee.val_types
    regs := vec [none, none, none] }

def afterDispatch : FnLift :=
  { afterInfo true with
    blocks := vec [entry, infoBlock, dispatch, blank 3#u32, blank 4#u32, blankDefault]
    regs := vec [some 3#u32, some 4#u32, some 5#u32] }

def afterFirst : FnLift :=
  { afterDispatch with
    blocks := vec [entry, infoBlock, dispatch, firstCase, blank 4#u32, blankDefault]
    val_types := vec (List.replicate 11 .Term)
    regs := vec [some 10#u32, none, none] }

def afterSecond : FnLift :=
  { afterFirst with
    blocks := vec [entry, infoBlock, dispatch, firstCase, secondCase, blankDefault]
    val_types := vec (List.replicate 12 .Term)
    regs := vec [some 11#u32, none, none] }

def emitted (isCaller : Bool) : FnLift :=
  if isCaller then
    { afterSecond with
      blocks := vec [entry, infoBlock, dispatch, firstCase, secondCase, { callerDefault with id := 5#u32 }]
      val_types := caller.val_types
      regs := vec [some 13#u32, none, none] }
  else
    { afterInfo false with
      blocks := vec [echoRawEntry, echoRawDead, echoRawReturn]
      regs := vec [some 1#u32, none, none] }

theorem emit_info (isCaller : Bool) :
    FnLift.lift_block (scheduled isCaller) input 0#usize = ok (.Ok (), afterInfo isCaller) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem emit_dispatch : FnLift.lift_block (afterInfo true) input 1#usize = ok (.Ok (), afterDispatch) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem emit_first : FnLift.lift_block afterDispatch input 2#usize = ok (.Ok (), afterFirst) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem emit_second : FnLift.lift_block afterFirst input 3#usize = ok (.Ok (), afterSecond) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem emit_default : FnLift.lift_block afterSecond input 4#usize = ok (.Ok (), emitted true) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem emit_callee : FnLift.lift_block (afterInfo false) input 1#usize = ok (.Ok (), emitted false) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.SelectApply
