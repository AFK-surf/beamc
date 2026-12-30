import BeamcProofs.Sim.BeamToSsa.LiftListReverseLiveness

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ListReverse

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private def rawEntry : ssa.SsaBlock := { entry with term := .Jump 2#u32 (vec [0#u32, 1#u32]) }
private def blank (id : U32) (params : alloc.vec.Vec U32 := vec []) : ssa.SsaBlock :=
  ⟨id, params, vec [], .Unreachable⟩
private def rawInfo : ssa.SsaBlock := ⟨1#u32, vec [], vec [.ConstAtom 6#u32 8#u32], .Raise 2#u64 6#u32⟩
private def blankBody : ssa.SsaBlock := blank 2#u32 (vec [2#u32, 3#u32])
private def blankNil : ssa.SsaBlock := blank 3#u32 (vec [4#u32, 5#u32])
private def rawBody : ssa.SsaBlock := { consGuard 3#u32 5#u32 with id := 2#u32 }
private def rawNil : ssa.SsaBlock := { nilGuard 4#u32 6#u32 with id := 3#u32 }

def scheduled : FnLift :=
  { ready with
    blocks := vec [rawEntry, blank 1#u32, blankBody, blankNil, blank 4#u32]
    val_types := vec (List.replicate 6 .Term)
    ssa_of := vec [1#u32, 2#u32, 3#u32, 4#u32]
    param_regs := vec [vec [], vec [0#u32, 1#u32], vec [0#u32, 1#u32], vec []]
    regs := vec [some 0#u32, some 1#u32, none] }

def afterInfo : FnLift :=
  { scheduled with
    blocks := vec [rawEntry, rawInfo, blankBody, blankNil, blank 4#u32]
    val_types := vec (List.replicate 7 .Term)
    regs := vec [none, none, none] }

def afterBody : FnLift :=
  { afterInfo with
    blocks := vec [rawEntry, rawInfo, rawBody, blankNil, blank 4#u32, recurse 5#u32]
    val_types := vec [.Term, .Term, .Term, .Term, .Term, .Term, .Term, .Bool, .Term, .Term, .Term]
    regs := vec [some 9#u32, some 10#u32, some 8#u32] }

def afterNil : FnLift :=
  { afterBody with
    blocks := vec [rawEntry, rawInfo, rawBody, rawNil, blank 4#u32, recurse 5#u32, done 6#u32]
    val_types := vec [.Term, .Term, .Term, .Term, .Term, .Term, .Term, .Bool, .Term, .Term, .Term, .Bool]
    regs := vec [some 5#u32, some 5#u32, none] }

def emitted : FnLift :=
  { afterNil with
    blocks := vec [rawEntry, rawInfo, rawBody, rawNil, invalid 4#u32, recurse 5#u32, done 6#u32]
    val_types := function.val_types
    regs := vec [some 12#u32, none, none] }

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


theorem emit_nil : FnLift.lift_block afterBody input 2#usize = ok (.Ok (), afterNil) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem emit_invalid : FnLift.lift_block afterNil input 3#usize = ok (.Ok (), emitted) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ListReverse
