import BeamcProofs.Sim.BeamToSsa.LiftMarkerReceiveEffects

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MarkerReceive

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000
set_option pp.maxSteps 450

private def blank (id : U32) (carriesReference : Bool := false) : ssa.SsaBlock :=
  ⟨id, (if carriesReference then vec [1#u32] else vec []), vec [], .Unreachable⟩

private def rawEntry : ssa.SsaBlock := entry 2#u32
private def dead : ssa.SsaBlock := ⟨1#u32, vec [], vec [.ConstAtom 2#u32 8#u32], .Raise 2#u64 2#u32⟩
private def rawMark : ssa.SsaBlock := mark 2#u32 3#u32
private def rawPeek : ssa.SsaBlock := peek 3#u32 6#u32 5#u32 false
private def rawSkip : ssa.SsaBlock := skip 4#u32 3#u32
private def rawCompare : ssa.SsaBlock := compare 6#u32 7#u32 4#u32
private def rawTake : ssa.SsaBlock := take 7#u32

def scheduled : FnLift :=
  { ready with
    blocks := vec [rawEntry, blank 1#u32, blank 2#u32 true, blank 3#u32, blank 4#u32, blank 5#u32]
    ssa_of := vec [1#u32, 2#u32, 3#u32, 4#u32, 5#u32]
    param_regs := vec [vec [], vec [0#u32], vec [], vec [], vec []]
    regs := vec [some 0#u32, none, none]
    val_types := vec [.Term, .Term] }

def afterInfo : FnLift :=
  { scheduled with
    blocks := vec [rawEntry, dead, blank 2#u32 true, blank 3#u32, blank 4#u32, blank 5#u32]
    val_types := vec [.Term, .Term, .Term]
    regs := vec [none, none, none] }

def afterMark : FnLift :=
  { afterInfo with
    blocks := vec [rawEntry, dead, rawMark, blank 3#u32, blank 4#u32, blank 5#u32]
    val_types := vec [.Term, .Term, .Term, .Term]
    regs := vec [some 1#u32, some 3#u32, none] }

def afterMatch : FnLift :=
  { afterMark with
    blocks := vec [rawEntry, dead, rawMark, rawPeek, blank 4#u32, blank 5#u32, rawCompare, rawTake]
    val_types := vec [.Term, .Term, .Term, .Term, .Term, .Bool, .Term, .Bool]
    regs := vec [some 4#u32, none, none] }

def afterSkip : FnLift :=
  { afterMatch with
    blocks := vec [rawEntry, dead, rawMark, rawPeek, rawSkip, blank 5#u32, rawCompare, rawTake]
    regs := vec [none, none, none] }

def emitted : FnLift :=
  { afterSkip with
    blocks := vec [rawEntry, dead, rawMark, rawPeek, rawSkip, wait 5#u32 3#u32 8#u32,
      rawCompare, rawTake, expired 8#u32]
    val_types := function.val_types
    regs := vec [some 9#u32, none, none] }

theorem emit_info : FnLift.lift_block scheduled input 0#usize = ok (.Ok (), afterInfo) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem emit_mark : FnLift.lift_block afterInfo input 1#usize = ok (.Ok (), afterMark) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MarkerReceive
