import BeamcProofs.Sim.BeamToSsa.LiftExceptionClassesLiveness

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ExceptionClasses

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private def rawEntry : ssa.SsaBlock :=
  { entry with term := .Jump 2#u32 (vec [0#u32, 1#u32, 2#u32, 3#u32]) }
private def blank (id : U32) (params : alloc.vec.Vec U32 := vec []) : ssa.SsaBlock :=
  ⟨id, params, vec [], .Unreachable⟩
private def rawInfo : ssa.SsaBlock := ⟨1#u32, vec [], vec [.ConstAtom 11#u32 8#u32], .Raise 2#u64 11#u32⟩
private def blankBody : ssa.SsaBlock := blank 2#u32 (vec [4#u32, 5#u32, 6#u32, 7#u32])
private def blankHandler : ssa.SsaBlock := blank 3#u32 (vec [8#u32])
private def blankRethrow : ssa.SsaBlock := blank 4#u32 (vec [9#u32, 10#u32])
private def rawBody : ssa.SsaBlock := { raiseRaw 5#u32 with id := 2#u32 }
private def rawHandler : ssa.SsaBlock := { classify 6#u32 4#u32 with id := 3#u32 }
private def rawRethrow : ssa.SsaBlock := { rethrow with id := 4#u32 }
private def rawEdge : ssa.SsaBlock := caughtEdge 5#u32 3#u32
private def rawMatched : ssa.SsaBlock := { materialize with id := 6#u32 }

def scheduled : FnLift :=
  { ready with
    blocks := vec [rawEntry, blank 1#u32, blankBody, blankHandler, blankRethrow]
    val_types := vec (List.replicate 11 .Term)
    ssa_of := vec [1#u32, 2#u32, 3#u32, 4#u32]
    param_regs := vec [vec [], vec [0#u32, 1#u32, 2#u32, 3#u32], vec [5#u32], vec [1#u32, 2#u32]]
    regs := vec [some 0#u32, some 1#u32, some 2#u32, some 3#u32, none, none] }

def afterInfo : FnLift :=
  { scheduled with
    blocks := vec [rawEntry, rawInfo, blankBody, blankHandler, blankRethrow]
    val_types := vec (List.replicate 12 .Term)
    regs := vec [none, none, none, none, none, none] }

def afterBody : FnLift :=
  { afterInfo with
    blocks := vec [rawEntry, rawInfo, rawBody, blankHandler, blankRethrow, rawEdge]
    val_types := vec (List.replicate 13 .Term)
    regs := vec [some 5#u32, some 5#u32, some 6#u32, some 7#u32, none, none] }

def afterHandler : FnLift :=
  { afterBody with
    blocks := vec [rawEntry, rawInfo, rawBody, rawHandler, blankRethrow, rawEdge, rawMatched]
    val_types := function.val_types
    regs := vec [some 19#u32, none, none, none, none, none] }

def emitted : FnLift :=
  { afterHandler with
    blocks := vec [rawEntry, rawInfo, rawBody, rawHandler, rawRethrow, rawEdge, rawMatched]
    regs := vec [none, some 9#u32, some 10#u32, none, none, none] }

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

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ExceptionClasses
