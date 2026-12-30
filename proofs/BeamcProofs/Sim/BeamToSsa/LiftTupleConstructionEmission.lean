import BeamcProofs.Sim.BeamToSsa.LiftTupleConstructionLiveness

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TupleConstruction

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private def rawEntry : ssa.SsaBlock :=
  { entry with term := .Jump 2#u32 (vec [0#u32]) }

private def blank (id : U32) (params : alloc.vec.Vec U32 := vec []) : ssa.SsaBlock :=
  ⟨id, params, vec [], .Unreachable⟩

private def rawInfo : ssa.SsaBlock := ⟨1#u32, vec [], vec [.ConstAtom 5#u32 8#u32], .Raise 2#u64 5#u32⟩
private def blankDispatch : ssa.SsaBlock := blank 2#u32 (vec [1#u32])
private def blankPair : ssa.SsaBlock := blank 3#u32 (vec [2#u32])
private def blankTriple : ssa.SsaBlock := blank 4#u32 (vec [3#u32])
private def blankFallback : ssa.SsaBlock := blank 5#u32 (vec [4#u32])
private def rawDispatch : ssa.SsaBlock := { dispatch 3#u32 4#u32 5#u32 with id := 2#u32 }
private def rawPair : ssa.SsaBlock := { pairBlock with id := 3#u32 }
private def rawTriple : ssa.SsaBlock := { tripleBlock with id := 4#u32 }
private def rawFallback : ssa.SsaBlock := { fallbackBlock with id := 5#u32 }

def scheduled : FnLift :=
  { ready with
    blocks := vec [rawEntry, blank 1#u32, blankDispatch, blankPair, blankTriple, blankFallback]
    val_types := vec (List.replicate 5 .Term)
    ssa_of := vec [1#u32, 2#u32, 3#u32, 4#u32, 5#u32]
    param_regs := vec [vec [], vec [0#u32], vec [0#u32], vec [0#u32], vec [0#u32]]
    regs := vec [some 0#u32, none, none, none] }

def afterInfo : FnLift :=
  { scheduled with
    blocks := vec [rawEntry, rawInfo, blankDispatch, blankPair, blankTriple, blankFallback]
    val_types := vec (List.replicate 6 .Term)
    regs := vec [none, none, none, none] }

def afterDispatch : FnLift :=
  { afterInfo with
    blocks := vec [rawEntry, rawInfo, rawDispatch, blankPair, blankTriple, blankFallback]
    regs := vec [some 1#u32, none, none, none] }

def afterPair : FnLift :=
  { afterDispatch with
    blocks := vec [rawEntry, rawInfo, rawDispatch, rawPair, blankTriple, blankFallback]
    val_types := vec (List.replicate 9 .Term)
    regs := vec [some 8#u32, some 6#u32, some 7#u32, none] }

def afterTriple : FnLift :=
  { afterPair with
    blocks := vec [rawEntry, rawInfo, rawDispatch, rawPair, rawTriple, blankFallback]
    val_types := vec (List.replicate 13 .Term)
    regs := vec [some 12#u32, some 9#u32, some 10#u32, some 11#u32] }

def emitted : FnLift :=
  { afterTriple with
    blocks := vec [rawEntry, rawInfo, rawDispatch, rawPair, rawTriple, rawFallback]
    val_types := function.val_types
    regs := vec [some 4#u32, none, none, none] }

theorem emit_info : FnLift.lift_block scheduled input 0#usize = ok (.Ok (), afterInfo) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem emit_dispatch : FnLift.lift_block afterInfo input 1#usize = ok (.Ok (), afterDispatch) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem emit_pair : FnLift.lift_block afterDispatch input 2#usize = ok (.Ok (), afterPair) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem emit_triple : FnLift.lift_block afterPair input 3#usize = ok (.Ok (), afterTriple) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem emit_fallback : FnLift.lift_block afterTriple input 4#usize = ok (.Ok (), emitted) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TupleConstruction
