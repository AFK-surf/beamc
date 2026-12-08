import BeamcProofs.Sim.BeamToSsa.LiftBinaryMatchLiveness

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryMatch

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private def rawEntry : ssa.SsaBlock := { entry with term := .Jump 2#u32 (vec [0#u32]) }
private def blank (id : U32) (params : alloc.vec.Vec U32 := vec []) : ssa.SsaBlock :=
  ⟨id, params, vec [], .Unreachable⟩
private def rawInfo : ssa.SsaBlock := ⟨1#u32, vec [], vec [.ConstAtom 2#u32 8#u32], .Raise 2#u64 2#u32⟩
private def blankBody : ssa.SsaBlock := blank 2#u32 (vec [1#u32])
private def rawBody : ssa.SsaBlock := { guard 5#u32 6#u32 4#u32 with id := 2#u32 }
private def rawEdge : ssa.SsaBlock := edge 5#u32 3#u32
private def rawTail : ssa.SsaBlock := { takeTail with id := 6#u32 }

def scheduled : FnLift :=
  { ready with
    blocks := vec [rawEntry, blank 1#u32, blankBody, blank 3#u32, blank 4#u32]
    val_types := vec [.Term, .Term]
    ssa_of := vec [1#u32, 2#u32, 3#u32, 4#u32]
    param_regs := vec [vec [], vec [0#u32], vec [], vec []]
    regs := vec [some 0#u32, none, none] }

def afterInfo : FnLift :=
  { scheduled with
    blocks := vec [rawEntry, rawInfo, blankBody, blank 3#u32, blank 4#u32]
    val_types := vec [.Term, .Term, .Term]
    regs := vec [none, none, none] }

def afterBody : FnLift :=
  { afterInfo with
    blocks := vec [rawEntry, rawInfo, rawBody, blank 3#u32, blank 4#u32, rawEdge, rawTail]
    val_types := vec [.Term, .Term, .Term, .Term, .Bool, .Term, .Term]
    regs := vec [some 6#u32, none, none] }

def afterNonbit : FnLift :=
  { afterBody with
    blocks := vec [rawEntry, rawInfo, rawBody, resultBlock 3#u32 7#u32 (-1)#i64,
      blank 4#u32, rawEdge, rawTail]
    val_types := vec [.Term, .Term, .Term, .Term, .Bool, .Term, .Term, .Term]
    regs := vec [some 7#u32, none, none] }

def emitted : FnLift :=
  { afterNonbit with
    blocks := vec [rawEntry, rawInfo, rawBody, resultBlock 3#u32 7#u32 (-1)#i64,
      resultBlock 4#u32 8#u32 (-2)#i64, rawEdge, rawTail]
    val_types := function.val_types
    regs := vec [some 8#u32, none, none] }

theorem emit_info : FnLift.lift_block scheduled input 0#usize = ok (.Ok (), afterInfo) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

private theorem body32 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block afterInfo input 1#usize = ok (.Ok (), afterBody) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem body64 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block afterInfo input 1#usize = ok (.Ok (), afterBody) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem emit_body : FnLift.lift_block afterInfo input 1#usize = ok (.Ok (), afterBody) :=
  System.Platform.numBits_eq.elim body32 body64


theorem emit_nonbit : FnLift.lift_block afterBody input 2#usize = ok (.Ok (), afterNonbit) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem emit_short : FnLift.lift_block afterNonbit input 3#usize = ok (.Ok (), emitted) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryMatch
