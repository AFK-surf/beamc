import BeamcProofs.Sim.BeamToSsa.LiftReceiveAnalysis

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Receive

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000
set_option pp.maxSteps 450

private def blank (id : U32) : ssa.SsaBlock := ⟨id, vec [], vec [], .Unreachable⟩
private def noRegs : alloc.vec.Vec (Option U32) := vec [none, none, none]

private def entry : ssa.SsaBlock :=
  ⟨0#u32, vec [], vec [.RedsCheck 1#u32], .Jump 2#u32 (vec [])⟩
private def dead : ssa.SsaBlock :=
  ⟨1#u32, vec [], vec [.ConstAtom 0#u32 8#u32], .Raise 2#u64 0#u32⟩
private def peek : ssa.SsaBlock :=
  ⟨2#u32, vec [], vec [.RecvPeek 1#u32 2#u32], .Branch 2#u32 5#u32 (vec []) 4#u32 (vec [])⟩
private def skip : ssa.SsaBlock :=
  ⟨3#u32, vec [], vec [.Prim (vec []) .RecvNext (vec []) none], .Jump 2#u32 (vec [])⟩
private def empty : ssa.SsaBlock := { function.blocks.val[3] with id := 4#u32 }
private def test : ssa.SsaBlock :=
  { function.blocks.val[4] with
    id := 5#u32
    term := .Branch 4#u32 6#u32 (vec []) 3#u32 (vec []) }
private def take : ssa.SsaBlock := { function.blocks.val[5] with id := 6#u32 }

def scheduled : FnLift :=
  { ready with
    blocks := vec [entry, blank 1#u32, blank 2#u32, blank 3#u32, blank 4#u32]
    ssa_of := vec [1#u32, 2#u32, 3#u32, 4#u32]
    param_regs := vec [vec [], vec [], vec [], vec []]
    regs := noRegs }

def afterInfo : FnLift :=
  { scheduled with
    blocks := vec [entry, dead, blank 2#u32, blank 3#u32, blank 4#u32]
    val_types := vec [.Term] }

def afterMatch : FnLift :=
  { afterInfo with
    blocks := vec [entry, dead, peek, blank 3#u32, blank 4#u32, test, take]
    val_types := vec [.Term, .Term, .Bool, .Term, .Bool]
    regs := vec [some 1#u32, none, none] }

def afterSkip : FnLift :=
  { afterMatch with blocks := vec [entry, dead, peek, skip, blank 4#u32, test, take], regs := noRegs }

def emitted : FnLift :=
  { afterSkip with
    blocks := vec [entry, dead, peek, skip, empty, test, take]
    val_types := function.val_types
    regs := vec [some 5#u32, none, none] }

theorem emit_info : FnLift.lift_block scheduled input 0#usize = ok (.Ok (), afterInfo) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem emit_match : FnLift.lift_block afterInfo input 1#usize = ok (.Ok (), afterMatch) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem emit_skip : FnLift.lift_block afterMatch input 2#usize = ok (.Ok (), afterSkip) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem emit_empty : FnLift.lift_block afterSkip input 3#usize = ok (.Ok (), emitted) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Receive
