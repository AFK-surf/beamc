import BeamcProofs.Sim.BeamToSsa.LiftTryCallAnalyze
import BeamcProofs.Sim.BeamToSsa.LiftMixed

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift lift_function)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

private def emptyRegs : alloc.vec.Vec (Option U32) := vec [none, none, none, none, none]

def bodyStart : ssa.SsaBlock := echoRawBefore

private def handlerStart : ssa.SsaBlock :=
  ⟨3#u32, vec [2#u32], vec [], .Unreachable⟩

private def infoStart : ssa.SsaBlock := ⟨1#u32, vec [], vec [], .Unreachable⟩

private def infoEnd : ssa.SsaBlock :=
  ⟨1#u32, vec [], vec [.ConstAtom 3#u32 8#u32], .Raise 2#u64 3#u32⟩

private def nilRow : ssa.SsaBlock := { bodyStart with instrs := vec [.ConstNil 4#u32] }

def resumeRow : ssa.SsaBlock :=
  { bodyStart with instrs := vec [.ConstNil 4#u32,
      .CallDirect (vec [5#u32]) 1#u32 (vec [4#u32]) (some 4#u32)] }

private def trampoline : ssa.SsaBlock := ⟨4#u32, vec [], vec [], .Jump 3#u32 (vec [1#u32])⟩

def bodyEnd : ssa.SsaBlock := { resumeRow with term := .Return (vec [5#u32]) }

private def handlerEnd : ssa.SsaBlock := { caller.blocks.val[2] with id := 3#u32 }

def rawRows : alloc.vec.Vec ssa.SsaBlock :=
  vec [echoRawEntry, infoEnd, bodyEnd, handlerEnd, trampoline]

private def scheduled : FnLift :=
  { analyzed with
    blocks := vec [echoRawEntry, infoStart, bodyStart, handlerStart]
    val_types := vec [.Term, .Term, .Term]
    ssa_of := vec [1#u32, 2#u32, 3#u32]
    param_regs := vec [vec [], vec [0#u32], vec [3#u32]]
    regs := vec [some 0#u32, none, none, none, none] }

private def afterInfo : FnLift :=
  { scheduled with
    blocks := vec [echoRawEntry, infoEnd, bodyStart, handlerStart]
    val_types := vec [.Term, .Term, .Term, .Term]
    regs := emptyRegs }

private def beforeBody : FnLift :=
  { afterInfo with regs := vec [some 1#u32, none, none, none, none], cur := some 2#u32 }

private def saved : FnLift := { beforeBody with regs := vec [some 1#u32, none, none, some 1#u32, none] }

private def protectedFrame : FnLift := { saved with hstack := vec [tryRow] }

private def beforeCall : FnLift :=
  { protectedFrame with
    blocks := vec [echoRawEntry, infoEnd, nilRow, handlerStart]
    val_types := vec [.Term, .Term, .Term, .Term, .Term]
    regs := vec [some 4#u32, none, none, some 1#u32, none] }

def resumeCursor : FnLift :=
  { beforeCall with
    blocks := vec [echoRawEntry, infoEnd, resumeRow, handlerStart, trampoline]
    val_types := vec [.Term, .Term, .Term, .Term, .Term, .Term]
    regs := vec [some 5#u32, none, none, some 1#u32, none] }

private def afterEnd : FnLift := { resumeCursor with hstack := vec [] }

private def beforeReturn : FnLift :=
  { afterEnd with regs := vec [some 5#u32, none, none, none, none] }

private def afterBody : FnLift :=
  { beforeReturn with
    blocks := vec [echoRawEntry, infoEnd, bodyEnd, handlerStart, trampoline]
    cur := none }

private def emitted : FnLift :=
  { afterBody with
    blocks := rawRows
    val_types := caller.val_types
    regs := vec [some 2#u32, some 7#u32, some 8#u32, none, none] }

private theorem info_emit : FnLift.lift_block scheduled input 0#usize = ok (.Ok (), afterInfo) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem body_emit : FnLift.lift_block afterInfo input 1#usize = ok (.Ok (), afterBody) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem handler_emit : FnLift.lift_block afterBody input 2#usize = ok (.Ok (), emitted) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem all_emit : FnLift.lift_all analyzed input = ok (.Ok (), emitted) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

theorem compact_rows : ssa.verify.compact_and_mark_loops_core rawRows = ok (.Ok caller.blocks) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem started : LiftLiteral.BlockStarts afterInfo 1#usize (beforeBody, 3#usize) := by
  refine ⟨emptyRegs, ?_, ?_⟩
  all_goals rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem body_done : LiftCfgSim.blockBody input 1#usize (afterBody, 11#usize) =
    ok (.done (.Ok (), afterBody)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private def bodyCursor : Nat → FnLift
  | 0 | 1 => beforeBody
  | 2 => saved
  | 3 => protectedFrame
  | 4 => beforeCall
  | 5 => resumeCursor
  | 6 => afterEnd
  | 7 => beforeReturn
  | _ => afterBody

private def bodyIndex : Nat → Usize
  | 0 => 3#usize
  | 1 => 4#usize
  | 2 => 5#usize
  | 3 => 6#usize
  | 4 => 7#usize
  | 5 => 8#usize
  | 6 => 9#usize
  | 7 => 10#usize
  | _ => 11#usize

private theorem continuing_step {before after : FnLift} {i j : Usize}
    (bound : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) before.bend 1#usize =
      ok 11#usize)
    (inside : i < 11#usize) (active : core.option.Option.is_some before.cur = true)
    (ran : LiftCfgSim.blockBody input 1#usize (before, i) = ok (.cont (after, j))) :
    LiftCfgSim.EmissionSteps input 1#usize (before, i) (after, j) := by
  have dispatch := ran
  simp only [LiftCfgSim.blockBody, FnLift.lift_block_loop2.body, bound, bind_ok, ite_eq_left inside,
    active, ite_true] at dispatch
  obtain ⟨⟨outcome, updated⟩, emitted, dispatch⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp dispatch
  cases outcome with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at dispatch
  | Ok consumed =>
    change Aeneas.Std.bind (ok (core.ops.control_flow.ControlFlow.Continue consumed)) _ = _ at dispatch
    rw [bind_ok] at dispatch
    obtain ⟨width, widthRun, dispatch⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp dispatch
    obtain ⟨index, indexRun, dispatched⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp dispatch
    have pair : (updated, index) = (after, j) := by simpa using dispatched
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    have widthEq := UScalar.add_equiv 1#usize consumed
    have indexEq := UScalar.add_equiv i width
    rw [widthRun] at widthEq
    rw [indexRun] at indexEq
    refine .next .refl ran emitted ?_
    simp at widthEq indexEq
    change index.val = i.val + 1 + consumed.val
    omega

private theorem body_step (i : Nat) (inside : i < 8) :
    LiftCfgSim.EmissionSteps input 1#usize (bodyCursor i, bodyIndex i)
      (bodyCursor (i + 1), bodyIndex (i + 1)) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals try omega
  all_goals
    refine continuing_step (by with_unfolding_all rfl) (by with_unfolding_all decide) rfl ?_
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

private theorem body_path (a n : Nat) (inside : a + n ≤ 8) :
    LiftCfgSim.EmissionSteps input 1#usize (bodyCursor a, bodyIndex a)
      (bodyCursor (a + n), bodyIndex (a + n)) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    exact Branch.append_emission (ih (by omega)) (body_step (a + n) (by omega))

private theorem info_schedule :
    LiftCfgSim.FunctionEmissionSteps input (scheduled, 0#usize) (afterInfo, 1#usize) :=
  .emit .refl ⟨1#u32, rfl, by with_unfolding_all decide⟩ info_emit rfl

private theorem body_schedule :
    LiftCfgSim.FunctionEmissionSteps input (scheduled, 0#usize) (afterBody, 2#usize) :=
  .emit info_schedule ⟨2#u32, rfl, by with_unfolding_all decide⟩ body_emit rfl

def linked : LiftMixed.LinkedLift (core atomVector) caller where
  input := input
  ready := analyzed
  emitted := emitted
  installed := by simp [core, functions, vec]
  prepared := ⟨callerInfo, caller_analysis⟩
  liftAll := all_emit
  compaction := compact_rows
  start := scheduled
  startEffects := rfl
  stop := 3#usize
  schedule := .emit body_schedule ⟨3#u32, rfl, by with_unfolding_all decide⟩ handler_emit rfl

theorem resume_emits : linked.emitsIn 1#usize 8#usize resumeCursor := by
  exact ⟨2#usize, afterInfo, afterBody, (beforeBody, 3#usize), (afterBody, 11#usize),
    info_schedule, body_emit, rfl, .emit .refl ⟨3#u32, rfl, by with_unfolding_all decide⟩ handler_emit rfl,
    started, body_path 0 5 (by decide), body_path 5 3 (by decide), body_done⟩

theorem lift_caller : lift_function plan.prog plan.ctx plan.literals.deref 0#u32 = ok (.Ok (caller, vec [])) := by
  apply LiftFunction.lift_function_of_emission
    (info := callerInfo) (m := beamModule) (mc := moduleContext) (ready := analyzed) (emitted := emitted)
    (blocks := caller.blocks) (params := caller.param_types)
  case prepared => exact caller_analysis
  case emission => exact all_emit
  case compacted => exact compact_rows
  all_goals rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
