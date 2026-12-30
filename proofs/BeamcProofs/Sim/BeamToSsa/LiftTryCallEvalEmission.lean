import BeamcProofs.Sim.BeamToSsa.LiftTryCallEvalAnalysis

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

def emptyRegs : alloc.vec.Vec (Option U32) := vec [none, none, none, none, none]

def bodyStart : ssa.SsaBlock := echoRawBefore

def handlerStart : ssa.SsaBlock :=
  ⟨3#u32, vec [2#u32], vec [], .Unreachable⟩

def infoStart : ssa.SsaBlock := ⟨1#u32, vec [], vec [], .Unreachable⟩

def infoEnd : ssa.SsaBlock :=
  ⟨1#u32, vec [], vec [.ConstAtom 3#u32 8#u32], .Raise 2#u64 3#u32⟩

def nilRow : ssa.SsaBlock := { bodyStart with instrs := vec [.ConstNil 4#u32] }

def resumeRow : ssa.SsaBlock :=
  { bodyStart with instrs := vec [.ConstNil 4#u32,
      .CallDirect (vec [5#u32]) 1#u32 (vec [4#u32]) (some 4#u32)] }

def trampoline : ssa.SsaBlock := ⟨4#u32, vec [], vec [], .Jump 3#u32 (vec [1#u32])⟩

def bodyEnd : ssa.SsaBlock := { resumeRow with term := .Return (vec [5#u32]) }

def handlerEnd : ssa.SsaBlock := { caller.blocks.val[2] with id := 3#u32 }

def rawRows : alloc.vec.Vec ssa.SsaBlock :=
  vec [echoRawEntry, infoEnd, bodyEnd, handlerEnd, trampoline]

def scheduled : FnLift :=
  { analyzed with
    blocks := vec [echoRawEntry, infoStart, bodyStart, handlerStart]
    val_types := vec [.Term, .Term, .Term]
    ssa_of := vec [1#u32, 2#u32, 3#u32]
    param_regs := vec [vec [], vec [0#u32], vec [3#u32]]
    regs := vec [some 0#u32, none, none, none, none] }

def afterInfo : FnLift :=
  { scheduled with
    blocks := vec [echoRawEntry, infoEnd, bodyStart, handlerStart]
    val_types := vec [.Term, .Term, .Term, .Term]
    regs := emptyRegs }

def beforeBody : FnLift :=
  { afterInfo with regs := vec [some 1#u32, none, none, none, none], cur := some 2#u32 }

def saved : FnLift := { beforeBody with regs := vec [some 1#u32, none, none, some 1#u32, none] }

def protectedFrame : FnLift := { saved with hstack := vec [tryRow] }

def beforeCall : FnLift :=
  { protectedFrame with
    blocks := vec [echoRawEntry, infoEnd, nilRow, handlerStart]
    val_types := vec [.Term, .Term, .Term, .Term, .Term]
    regs := vec [some 4#u32, none, none, some 1#u32, none] }

def resumeCursor : FnLift :=
  { beforeCall with
    blocks := vec [echoRawEntry, infoEnd, resumeRow, handlerStart, trampoline]
    val_types := vec [.Term, .Term, .Term, .Term, .Term, .Term]
    regs := vec [some 5#u32, none, none, some 1#u32, none] }

def afterEnd : FnLift := { resumeCursor with hstack := vec [] }

def beforeReturn : FnLift :=
  { afterEnd with regs := vec [some 5#u32, none, none, none, none] }

def afterBody : FnLift :=
  { beforeReturn with
    blocks := vec [echoRawEntry, infoEnd, bodyEnd, handlerStart, trampoline]
    cur := none }

def callerEmitted : FnLift :=
  { afterBody with
    blocks := rawRows
    val_types := caller.val_types
    regs := vec [some 2#u32, some 7#u32, some 8#u32, none, none] }

private theorem info_emit32 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block scheduled input 0#usize = ok (.Ok (), afterInfo) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem info_emit64 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block scheduled input 0#usize = ok (.Ok (), afterInfo) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem info_emit : FnLift.lift_block scheduled input 0#usize = ok (.Ok (), afterInfo) :=
  System.Platform.numBits_eq.elim info_emit32 info_emit64

private theorem body_emit32 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block afterInfo input 1#usize = ok (.Ok (), afterBody) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem body_emit64 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block afterInfo input 1#usize = ok (.Ok (), afterBody) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem body_emit : FnLift.lift_block afterInfo input 1#usize = ok (.Ok (), afterBody) :=
  System.Platform.numBits_eq.elim body_emit32 body_emit64

private theorem handler_emit32 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block afterBody input 2#usize = ok (.Ok (), callerEmitted) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem handler_emit64 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block afterBody input 2#usize = ok (.Ok (), callerEmitted) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem handler_emit : FnLift.lift_block afterBody input 2#usize = ok (.Ok (), callerEmitted) :=
  System.Platform.numBits_eq.elim handler_emit32 handler_emit64

theorem compact_rows : ssa.verify.compact_and_mark_loops_core rawRows = ok (.Ok caller.blocks) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
