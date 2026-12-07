import BeamcProofs.Sim.BeamToSsa.LiftTryCallFixture
import BeamcProofs.Sim.BeamToSsa.LiftEchoRows

/-!
Concrete evaluations of the TRY fixture's caller: the analysis phases, the
block emissions and each dispatch step of the protected body. They only
need the extracted compiler, so changes to the simulation and optimizer
proofs do not rerun them.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

def callerInfo : ssa.program.FuncInfo := infos.val[0]

def callerLabels : alloc.vec.Vec U32 := vec (List.replicate 6 ssa.program.NONE)

/-- The state `LiftFunction.initialState` builds for the caller. -/
def callerInitial : FnLift :=
  { new_lits := alloc.vec.Vec.new _, lit_base := UScalar.cast .U32 (Slice.len input.lits), fi := callerInfo,
    lay := ⟨0#u32, 0#u32, 0#u32⟩, bstart := alloc.vec.Vec.new _, bend := alloc.vec.Vec.new _,
    label_block := callerLabels, effs := alloc.vec.Vec.new _, entry_state := alloc.vec.Vec.new _,
    live := alloc.vec.Vec.new _, blocks := alloc.vec.Vec.new _, val_types := alloc.vec.Vec.new _,
    ssa_of := alloc.vec.Vec.new _, param_regs := alloc.vec.Vec.new _, regs := alloc.vec.Vec.new _,
    cur := none, hstack := alloc.vec.Vec.new _ }

def callerSplit : FnLift :=
  let noBlock := ssa.program.NONE
  { callerInitial with
    lit_base := 0#u32
    bstart := vec [0#usize, 2#usize, 11#usize]
    bend := vec [2#usize, 11#usize, 16#usize]
    label_block := vec [noBlock, 0#u32, 1#u32, 2#u32, noBlock, noBlock] }

def callerLayout : FnLift := { callerSplit with lay := ⟨3#u32, 2#u32, 0#u32⟩ }

def tryRow : U32 × U32 × Bool := (1#u32, 3#u32, false)

def commonEffects : List Eff :=
  [echoEffect, { echoEffect with terminator := true }, echoEffect,
    { echoEffect with kill_y := true },
    { echoEffect with uses := vec [0#u32], defs := vec [3#u32] },
    { echoEffect with defs := vec [4#u32], push := some tryRow },
    { echoEffect with defs := vec [0#u32] },
    { echoEffect with uses := vec [0#u32], defs := vec [0#u32], kill_x := true, raises := true },
    { echoEffect with kills := vec [4#u32], pop := some 1#u32 }]

def restoreEffect : Eff := { echoEffect with uses := vec [3#u32], defs := vec [0#u32] }
def resetEffect : Eff := { echoEffect with kill_y := true }
def returnEffect : Eff := { echoEffect with uses := vec [0#u32], terminator := true }

def caseEffect : Eff :=
  { echoEffect with
    defs := vec [0#u32, 1#u32, 2#u32]
    kills := vec [4#u32]
    kill_x := true
    pop := some 1#u32 }

def callerEffects : FnLift :=
  { callerLayout with
    effs := vec (commonEffects ++
      [resetEffect, returnEffect, echoEffect, caseEffect, restoreEffect, resetEffect, returnEffect]) (by
        change 16 ≤ Usize.max
        scalar_tac) }

def callerHandlers : FnLift :=
  { callerEffects with entry_state := vec [some (vec []), some (vec []), some (vec [tryRow])] }

def analyzed : FnLift := { callerHandlers with live := vec [0#u64, 1#u64, 8#u64] }

theorem caller_labels : alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
    (UScalar.cast .Usize input.m.label_count) ssa.program.NONE = ok callerLabels := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem caller_split : FnLift.split_blocks callerInitial input = ok (.Ok (), callerSplit) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem caller_layout : FnLift.compute_layout callerSplit input = ok callerLayout := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem caller_effects : FnLift.compute_effects callerLayout input = ok (.Ok (), callerEffects) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

theorem caller_pruned : FnLift.prune_guard_failures callerEffects input = ok (.Ok (), callerEffects) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem caller_handlers : FnLift.handler_analysis callerEffects input = ok (.Ok (), callerHandlers) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem caller_liveness : FnLift.liveness callerHandlers = ok analyzed := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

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

theorem info_emit : FnLift.lift_block scheduled input 0#usize = ok (.Ok (), afterInfo) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

theorem body_emit : FnLift.lift_block afterInfo input 1#usize = ok (.Ok (), afterBody) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

theorem handler_emit : FnLift.lift_block afterBody input 2#usize = ok (.Ok (), callerEmitted) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

theorem all_emit : FnLift.lift_all analyzed input = ok (.Ok (), callerEmitted) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

theorem compact_rows : ssa.verify.compact_and_mark_loops_core rawRows = ok (.Ok caller.blocks) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

def bodyCursor : Nat → FnLift
  | 0 | 1 => beforeBody
  | 2 => saved
  | 3 => protectedFrame
  | 4 => beforeCall
  | 5 => resumeCursor
  | 6 => afterEnd
  | 7 => beforeReturn
  | _ => afterBody

def bodyIndex : Nat → Usize
  | 0 => 3#usize
  | 1 => 4#usize
  | 2 => 5#usize
  | 3 => 6#usize
  | 4 => 7#usize
  | 5 => 8#usize
  | 6 => 9#usize
  | 7 => 10#usize
  | _ => 11#usize

/-- One production dispatch step of the protected body, as reduced by the
block loop. -/
theorem body_block (i : Nat) (inside : i < 8) :
    FnLift.lift_block_loop2.body input.atoms input.extra input.m input.mc input.lits 1#usize
      (bodyCursor i) (bodyIndex i) = ok (.cont (bodyCursor (i + 1), bodyIndex (i + 1))) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals try omega
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
