import BeamcProofs.Sim.BeamToSsa.LiftIndirectCallLiveness

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.IndirectCall

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000
set_option pp.maxSteps 600

private def blank (id : U32) (params : alloc.vec.Vec U32 := vec []) : ssa.SsaBlock :=
  ⟨id, params, vec [], .Unreachable⟩

def blockCount (isCaller : Bool) : Usize := if isCaller then 4#usize else 2#usize

def scheduled (isCaller : Bool) : FnLift :=
  { ready isCaller with
    blocks := if isCaller then vec [entry 2#u32, blank 1#u32, blank 2#u32 (vec [2#u32, 3#u32]),
      blank 3#u32 (vec [4#u32]), blank 4#u32 (vec [5#u32])]
      else vec [echoRawEntry, blank 1#u32, echoRawBefore]
    val_types := if isCaller then vec [.Term, .Term, .Term, .Term, .Term, .Term] else vec [.Term, .Term]
    ssa_of := if isCaller then vec [1#u32, 2#u32, 3#u32, 4#u32] else vec [1#u32, 2#u32]
    param_regs := if isCaller then vec [vec [], vec [0#u32, 1#u32], vec [1#u32], vec [0#u32]]
      else vec [vec [], vec [0#u32]]
    regs := if isCaller then vec [some 0#u32, some 1#u32, none] else vec [some 0#u32, none, none] }

def rawInfo : ssa.SsaBlock := ⟨1#u32, vec [], vec [.ConstAtom 6#u32 8#u32], .Raise 2#u64 6#u32⟩

def afterInfo (isCaller : Bool) : FnLift :=
  { scheduled isCaller with
    blocks := if isCaller then vec [entry 2#u32, rawInfo, blank 2#u32 (vec [2#u32, 3#u32]),
      blank 3#u32 (vec [4#u32]), blank 4#u32 (vec [5#u32])]
      else vec [echoRawEntry, echoRawDead, echoRawBefore]
    val_types := if isCaller then vec (List.replicate 7 .Term) else vec [.Term, .Term, .Term]
    regs := vec [none, none, none] }

theorem emit_info (isCaller : Bool) :
    FnLift.lift_block (scheduled isCaller) input 0#usize = ok (.Ok (), afterInfo isCaller) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

def afterChoice : FnLift :=
  { afterInfo true with
    blocks := vec [entry 2#u32, rawInfo, choose 2#u32 5#u32 3#u32,
      blank 3#u32 (vec [4#u32]), blank 4#u32 (vec [5#u32]), captureBlock 5#u32 4#u32]
    val_types := vec [.Term, .Term, .Term, .Term, .Term, .Term, .Term, .Bool, .Term]
    regs := vec [some 8#u32, some 3#u32, none] }

def afterSupplied : FnLift :=
  { afterChoice with
    blocks := vec [entry 2#u32, rawInfo, choose 2#u32 5#u32 3#u32,
      supplied 3#u32 4#u32, blank 4#u32 (vec [5#u32]), captureBlock 5#u32 4#u32]
    regs := vec [some 4#u32, some 4#u32, none] }

def emitted (isCaller : Bool) : FnLift :=
  if isCaller then
    { afterSupplied with
      blocks := vec [entry 2#u32, rawInfo, choose 2#u32 5#u32 3#u32,
        supplied 3#u32 4#u32, invoke 4#u32, captureBlock 5#u32 4#u32]
      val_types := caller.val_types
      regs := vec [some 11#u32, none, none] }
  else
    { afterInfo false with
      blocks := vec [echoRawEntry, echoRawDead, echoRawReturn]
      regs := vec [some 1#u32, none, none] }

private theorem emit_supplied32 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block afterChoice input 2#usize = ok (.Ok (), afterSupplied) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem emit_supplied64 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block afterChoice input 2#usize = ok (.Ok (), afterSupplied) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem emit_supplied : FnLift.lift_block afterChoice input 2#usize = ok (.Ok (), afterSupplied) :=
  System.Platform.numBits_eq.elim emit_supplied32 emit_supplied64

private theorem emit_callee32 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block (afterInfo false) input 1#usize = ok (.Ok (), emitted false) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem emit_callee64 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block (afterInfo false) input 1#usize = ok (.Ok (), emitted false) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem emit_callee : FnLift.lift_block (afterInfo false) input 1#usize = ok (.Ok (), emitted false) :=
  System.Platform.numBits_eq.elim emit_callee32 emit_callee64

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.IndirectCall
