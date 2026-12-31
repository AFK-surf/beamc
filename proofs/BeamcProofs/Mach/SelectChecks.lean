import BeamcProofs.Mach.SelectFunction
import BeamcProofs.Mach.SafepointOwners

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.Sim (MState IsGpr MachStep LabelAt machLTS effOp effAluRI)
open BeamcProofs.Spec.Mach (Star)
open BeamcProofs.Sim.SsaToMach.MachLowerMoves (parallel_move_extension)

private theorem coldRegsAppend {before after : alloc.vec.Vec mach.MachOp}
    {regs : Slice U8} {offsets : Slice I32} {sp : U8} {save : Bool}
    (run : mach.emit_cold_regs_into before regs offsets sp save = ok after) :
    ∃ rows, after.val = before.val ++ rows := by
  let body := fun (v, i) => mach.emit_cold_regs_into_loop.body regs offsets sp save v i
  let I := fun s : alloc.vec.Vec mach.MachOp × Usize =>
    ∃ rows, s.1.val = before.val ++ rows
  refine loop_success body I (fun v => ∃ rows, v.val = before.val ++ rows) ?_ ?_
    (before, 0#usize) after ⟨[], by simp⟩ run
  · rintro ⟨v, i⟩ ⟨next, j⟩ ⟨rows, priorRows⟩ step
    simp only [body, mach.emit_cold_regs_into_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨op, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨out, push, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      exact ⟨rows ++ [op], by rw [push_ok _ _ _ push, priorRows, List.append_assoc]⟩
    · cases Result.ok_injective step
  · rintro ⟨v, i⟩ next ⟨rows, priorRows⟩ step
    simp only [body, mach.emit_cold_regs_into_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · cases Result.ok_injective step
      exact ⟨rows, priorRows⟩

private theorem rtArgsAppend {before after : alloc.vec.Vec mach.MachOp}
    {args : Slice mach.RtArg} {registers : Slice U8} {regs : mach.MoveRegs}
    {skipDef : Slice Bool} {consts : Slice (Option U64)} {skipCtx : Bool}
    (run : mach.emit_rt_args_tail before args registers regs skipDef consts skipCtx = ok after) :
    ∃ rows, after.val = before.val ++ rows := by
  let body := fun (v, i) =>
    mach.emit_rt_args_tail_loop.body args registers regs skipDef consts skipCtx v i
  let I := fun s : alloc.vec.Vec mach.MachOp × Usize =>
    ∃ rows, s.1.val = before.val ++ rows
  refine loop_success body I (fun v => ∃ rows, v.val = before.val ++ rows) ?_ ?_
    (before, 0#usize) after ⟨[], by simp⟩ run
  · rintro ⟨v, i⟩ ⟨next, j⟩ ⟨rows, priorRows⟩ step
    simp only [body, mach.emit_rt_args_tail_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨op, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨out, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      cases op with
      | none =>
        cases Result.ok_injective pushed
        exact ⟨rows, priorRows⟩
      | some op =>
        exact ⟨rows ++ [op], by rw [push_ok _ _ _ pushed, priorRows, List.append_assoc]⟩
    · cases Result.ok_injective step
  · rintro ⟨v, i⟩ next ⟨rows, priorRows⟩ step
    simp only [body, mach.emit_rt_args_tail_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · cases Result.ok_injective step
      exact ⟨rows, priorRows⟩

private def KeepsHot (s out : mach.Sel) : Prop :=
  out.ops = s.ops ∧ out.in_cold = true

private theorem coldEmit {s out : mach.Sel} {op : mach.MachOp}
    (cold : s.in_cold = true) (run : mach.emit s op = ok out) :
    KeepsHot s out ∧ out.cold.val = s.cold.val ++ [op] := by
  have emitRun : mach.emit_mach_op (emission s) op = ok (emission out) := by
    simp only [mach.emit, cold, ite_true] at run
    obtain ⟨⟨rows, used⟩, emitted, finish⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective finish
    simp [mach.emit_mach_op, emission, cold, emitted, bind_ok]
  have rows := (emit_mach_op_append emitRun).2
  change (if s.in_cold then
    out.ops.val = s.ops.val ∧ out.cold.val = s.cold.val ++ [op]
    else out.ops.val = s.ops.val ++ [op] ∧ out.cold.val = s.cold.val) at rows
  simp only [cold, ite_true] at rows
  simp only [mach.emit, cold, ite_true] at run
  obtain ⟨⟨_, _⟩, _, finish⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective finish
  exact ⟨⟨rfl, rfl⟩, rows.2⟩

private theorem hotEmitKeepsCold {s out : mach.Sel} {op : mach.MachOp}
    (hot : s.in_cold = false) (run : mach.emit s op = ok out) : out.cold = s.cold := by
  simp only [mach.emit, hot, Bool.false_eq_true, ite_false] at run
  obtain ⟨⟨_, _⟩, _, finish⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective finish
  rfl

private theorem coldRegisters {s out : mach.Sel} {regs : Slice U8} {save : Bool}
    (cold : s.in_cold = true) (run : mach.emit_cold_regs s regs save = ok out) :
    KeepsHot s out ∧ ∃ rows, out.cold.val = s.cold.val ++ rows := by
  simp only [mach.emit_cold_regs, cold, ite_true] at run
  obtain ⟨_, regsRun, finish⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective finish
  exact ⟨⟨rfl, rfl⟩, coldRegsAppend regsRun⟩

private theorem coldArguments {s out : mach.Sel} {args : Slice mach.RtArg} {skip : Bool}
    (cold : s.in_cold = true)
    (run : mach.prepare_rt_args_inner s args skip = ok (core.result.Result.Ok (), out)) :
    KeepsHot s out ∧ ∃ rows, out.cold.val = s.cold.val ++ rows := by
  simp only [mach.prepare_rt_args_inner] at run
  split at run
  · obtain ⟨_, _, finish⟩ := (bind_eq_ok _ _ _).mp run
    cases congrArg Prod.fst (Result.ok_injective finish)
  · obtain ⟨⟨plan, srcs, dsts, failure, n⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases failure with
    | some error => cases congrArg Prod.fst (Result.ok_injective run)
    | none =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨moved, moveRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have h := parallel_move_extension moveRun
      change (if s.in_cold then _ else _) at h
      simp only [cold, ite_true] at h
      have movedCold : moved.in_cold = true := congrArg (fun state : mach.Sel => state.in_cold) h.1
      have ops := congrArg (fun state : mach.Sel => state.ops) h.1
      change moved.ops = s.ops at ops
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      simp only [movedCold, ite_true] at run
      obtain ⟨_, tailRun, finish⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective finish
      obtain ⟨copies, copied⟩ := h.2
      obtain ⟨args, appended⟩ := rtArgsAppend tailRun
      exact ⟨⟨ops, rfl⟩, copies ++ args, by rw [appended, copied.1, List.append_assoc]⟩

private theorem coldCall {s out : mach.Sel} {sym : mach.RtSym} {args : Slice mach.RtArg} {point : U32}
    (ordinary : mach.RtSym.Insts.CoreCmpPartialEqRtSym.eq sym .ApplyMfa = ok false)
    (cold : s.in_cold = true) (run : mach.call_rt s sym args point = ok (core.result.Result.Ok (), out)) :
    KeepsHot s out ∧ ∃ setup, out.cold.val = s.cold.val ++ setup ++ [.CallRt sym point] := by
  simp only [mach.call_rt, ordinary, bind_ok, Bool.false_eq_true, ite_false] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨result, ready⟩, argsRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases result with
  | Err error =>
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Break
      (core.result.Result.Err error))) _ = _ at run
    rw [bind_ok] at run
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      bind_tc_eq, bind_ok, core.convert.FromSame.from] at run
    change ok (core.result.Result.Err error, ready) = ok (core.result.Result.Ok (), out) at run
    cases congrArg Prod.fst (Result.ok_injective run)
  | Ok success =>
    cases success
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at run
    rw [bind_ok] at run
    change (do let next ← mach.emit ready (.CallRt sym point); ok (core.result.Result.Ok (), next)) = _ at run
    obtain ⟨_, emitted, finish⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective finish
    obtain ⟨⟨ops, mode⟩, setup, argsRows⟩ := coldArguments cold argsRun
    obtain ⟨⟨more, mode⟩, callRows⟩ := coldEmit mode emitted
    exact ⟨⟨more.trans ops, mode⟩, setup, by rw [callRows, argsRows]⟩

private theorem coldRuntimeRows {s out : mach.Sel} {sym : mach.RtSym} {args : Slice mach.RtArg}
    {slow back point : U32}
    (ordinary : mach.RtSym.Insts.CoreCmpPartialEqRtSym.eq sym .ApplyMfa = ok false)
    (run : mach.sel_cold_runtime s sym args slow back point = ok (core.result.Result.Ok (), out)) :
    out.ops = s.ops ∧ out.in_cold = false ∧
      ∃ setup restores, out.cold.val =
        s.cold.val ++ [.Label slow] ++ setup ++ [.CallRt sym point] ++ restores ++ [.Jmp back] := by
  unfold mach.sel_cold_runtime at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨labelled, labelledRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨saved, saveRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨result, called⟩, callRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases result with
  | Err error =>
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Break
      (core.result.Result.Err error))) _ = _ at run
    rw [bind_ok] at run
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      bind_tc_eq, bind_ok, core.convert.FromSame.from] at run
    change ok (core.result.Result.Err error, called) = ok (core.result.Result.Ok (), out) at run
    cases congrArg Prod.fst (Result.ok_injective run)
  | Ok success =>
    cases success
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at run
    rw [bind_ok] at run
    change (do
      let restored ← mach.emit_restores called _
      let next ← mach.emit restored (.Jmp back)
      ok (core.result.Result.Ok (), { next with in_cold := false })) = _ at run
    obtain ⟨_, restoreRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, jumpRun, finish⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective finish
    have atSlow := coldEmit rfl labelledRun
    obtain ⟨⟨saveHot, saveCold⟩, saves, saveRows⟩ := coldRegisters atSlow.1.2 saveRun
    obtain ⟨⟨callHot, callCold⟩, args, callRows⟩ := coldCall ordinary saveCold callRun
    obtain ⟨⟨restoreHot, restoreCold⟩, restores, restoreRows⟩ := coldRegisters callCold restoreRun
    obtain ⟨⟨jumpHot, _⟩, jumpRows⟩ := coldEmit restoreCold jumpRun
    refine ⟨jumpHot.trans (restoreHot.trans (callHot.trans (saveHot.trans atSlow.1.1))),
      rfl, saves ++ args, restores, ?_⟩
    rw [jumpRows, restoreRows, callRows, saveRows, atSlow.2]
    simp only [List.append_assoc]

def redsCheckOps (reds : U8) (debit : I32) (slow back : U32) : List mach.MachOp :=
  [.AluRI .Sub reds debit, .Jcc .Le slow, .Label back]

private theorem labelKeepsCode {s out : mach.Sel} {label : U32}
    (run : mach.new_label s = ok (label, out)) :
    out.ops = s.ops ∧ out.in_cold = s.in_cold ∧ out.cold = s.cold := by
  unfold mach.new_label at run
  obtain ⟨_, _, finish⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective finish
  exact ⟨rfl, rfl, rfl⟩

private theorem safepointKeepsCode {s out : mach.Sel} {point : U32}
    (run : mach.next_safepoint s = ok (point, out)) :
    out.ops = s.ops ∧ out.in_cold = s.in_cold ∧ out.cold = s.cold := by
  unfold mach.next_safepoint at run
  obtain ⟨s1, recorded, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, finish⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective finish
  obtain ⟨_, rfl⟩ := BeamcProofs.Mach.record_safepoint_owner_shape recorded
  exact ⟨rfl, rfl, rfl⟩

private theorem yieldOrdinary :
    mach.RtSym.Insts.CoreCmpPartialEqRtSym.eq .Yield .ApplyMfa = ok false := by
  unfold mach.RtSym.Insts.CoreCmpPartialEqRtSym.eq
  change ok (decide ((0#isize : Isize) = 4#isize)) = ok false
  apply congrArg Result.ok
  apply decide_eq_false
  intro equal
  have atVal := congrArg (fun x : Isize => x.val) equal
  scalar_tac

/-- On an acyclic bounded entry, selection may omit the initial debit. -/
def RetainedRedsCheck (s : mach.Sel) : Prop :=
  s.elide_entry_reds = false ∨ s.cur_b ≠ 0#usize ∨ s.cur_k ≠ 0#usize

/-- Retained production reduction checks perform the clamped debit, jump to the
    yield stub when required, and return to hot emission after that stub. -/
theorem sel_instr_reds_check {s out : mach.Sel} {cost : U32}
    (hot : s.in_cold = false) (retained : RetainedRedsCheck s)
    (run : mach.sel_instr s (.RedsCheck cost) = ok (.Ok (), out)) :
    let debit := if cost > 4095#u32 then 4095#i32 else UScalar.hcast .I32 cost
    ∃ slow back point args atRejoin,
      out.ops.val = s.ops.val ++ redsCheckOps s.ri.reds debit slow back ∧
      out.in_cold = false ∧ atRejoin.cold = s.cold ∧
      mach.sel_cold_runtime atRejoin .Yield args slow back point = ok (.Ok (), out) := by
  dsimp only
  have amount : (if cost > 4095#u32 then ok 4095#i32 else ok (UScalar.hcast .I32 cost)) =
      ok (if cost > 4095#u32 then 4095#i32 else UScalar.hcast .I32 cost) := by
    split <;> simp_all
  rcases retained with disabled | block | instr
  all_goals
    first
    | simp only [mach.sel_instr, disabled, Bool.false_eq_true, ite_false, amount, bind_ok] at run
    | simp only [mach.sel_instr, ite_eq_right block, ite_self, amount, bind_ok] at run
    | simp only [mach.sel_instr, ite_eq_right instr, ite_self, amount, bind_ok] at run
  all_goals
    obtain ⟨⟨slow, labelled⟩, labelRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨back, rejoin⟩, rejoinRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨point, numbered⟩, pointRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, debitRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, branchRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨atRejoin, backRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨args, _, run⟩ := (bind_eq_ok _ _ _).mp run
    have first := labelKeepsCode labelRun
    have second := labelKeepsCode rejoinRun
    have numbered := safepointKeepsCode pointRun
    have numberedHot := numbered.2.1.trans (second.2.1.trans (first.2.1.trans hot))
    obtain ⟨debitRows, debitHot, _⟩ := emit_hot_append numberedHot debitRun
    obtain ⟨branchRows, branchHot, _⟩ := emit_hot_append debitHot branchRun
    obtain ⟨backRows, _, _⟩ := emit_hot_append branchHot backRun
    obtain ⟨kept, outHot, _⟩ := coldRuntimeRows yieldOrdinary run
    refine ⟨slow, back, point, args, atRejoin, ?_, outHot, ?_, run⟩
    · rw [kept, backRows, branchRows, debitRows, numbered.1, second.1, first.1]
      simp [redsCheckOps, List.append_assoc]
    · rw [hotEmitKeepsCold branchHot backRun, hotEmitKeepsCold debitHot branchRun,
        hotEmitKeepsCold numberedHot debitRun, numbered.2.2, second.2.2, first.2.2]

/-- With enough reductions, the selected instructions fall through to the
    next hot instruction with exactly the production debit applied. -/
theorem reds_check_fast_path {s out : mach.Sel} {cost : U32} {m : MState} {tail : List mach.MachOp}
    (hot : s.in_cold = false) (retained : RetainedRedsCheck s)
    (run : mach.sel_instr s (.RedsCheck cost) = ok (.Ok (), out))
    (entry : m.pc = s.ops.val.length) (reds : IsGpr s.ri.reds)
    (enough : (m.regs s.ri.reds.val).sle
      ((if cost > 4095#u32 then 4095#i32 else UScalar.hcast .I32 cost).bv.signExtend 64) = false) :
    let debit := if cost > 4095#u32 then 4095#i32 else UScalar.hcast .I32 cost
    ∃ finish, Star (machLTS (out.ops.val ++ tail)) m [] finish ∧ finish.pc = out.ops.val.length ∧
      finish.regs s.ri.reds.val = m.regs s.ri.reds.val - debit.bv.signExtend 64 ∧
      finish.mem = m.mem ∧
      (∀ r, r ≠ s.ri.reds.val → finish.regs r = m.regs r) ∧ out.in_cold = false := by
  let debit := if cost > 4095#u32 then 4095#i32 else UScalar.hcast .I32 cost
  obtain ⟨slow, back, _, _, _, rows, outHot, _, _⟩ := sel_instr_reds_check hot retained run
  have valid : FragmentFallsThrough m (redsCheckOps s.ri.reds debit slow back) := by
    refine ⟨reds, ?_, trivial, trivial⟩
    simpa only [FallsThrough, effOp, effAluRI, BeamcProofs.Sim.effAluRI3, MState.alu,
      MState.adv, MState.setFlags, MState.condition, BeamcProofs.Sim.cmpCond,
      BeamcProofs.Sim.aluFlags, Option.bind_some] using congrArg some enough
  obtain ⟨trace, pc⟩ := fallthrough_fragment (rest := tail) (congrArg (· ++ tail) rows) entry valid
  refine ⟨_, trace, by simpa only [rows, List.length_append] using pc, ?_, ?_, ?_, outHot⟩
  · simp [redsCheckOps, fragmentState, effOp, effAluRI, BeamcProofs.Sim.effAluRI3, MState.alu,
      BeamcProofs.Sim.aluVal, MState.adv, MState.setFlags, MState.set]
  · rfl
  · intro r untouched
    simp [redsCheckOps, fragmentState, effOp, effAluRI, BeamcProofs.Sim.effAluRI3, MState.alu,
      MState.adv, MState.setFlags, MState.set, untouched]

def heapCheckPrep (ri : mach.RegInfo) (bytes : I32) : List mach.MachOp :=
  [.Lea ri.s0 ri.heap bytes, .Load ri.s1 ri.ctx abi.CTX_OFF_HEAP_LIMIT, .CmpRR ri.s0 ri.s1]

def heapCheckExceeds (ri : mach.RegInfo) (bytes : I32) (m : MState) : Bool :=
  (m.mem.read64 (m.addr ri.ctx.val abi.CTX_OFF_HEAP_LIMIT)).ult (m.addr ri.heap.val bytes)

def RetainedHeapCheck (s : mach.Sel) (words : U32) : Prop :=
  mach.effective_heap_check_words s.f s.plan.consts.deref s.webs s.plan.box_zero_alloc.deref
    s.no_tables s.cur_b s.cur_k words = ok words ∧ words ≠ 0#u32

/-- An elided heap check (effective words = 0) skips its safepoint and emits no code. -/
theorem sel_instr_heap_check_elided {s out : mach.Sel} {words : U32}
    (elided : mach.effective_heap_check_words s.f s.plan.consts.deref s.webs
      s.plan.box_zero_alloc.deref s.no_tables s.cur_b s.cur_k words = ok 0#u32)
    (run : mach.sel_instr s (.HeapCheck words) = ok (.Ok (), out)) :
    out.ops.val = s.ops.val ∧ out.cold.val = s.cold.val ∧ out.in_cold = s.in_cold := by
  simp only [mach.sel_instr, elided, bind_ok, ite_true, mach.skip_safepoint] at run
  obtain ⟨s3, skipRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, s1⟩, pointRun, skipRun⟩ := (bind_eq_ok _ _ _).mp skipRun
  obtain ⟨_, _, skipRun⟩ := (bind_eq_ok _ _ _).mp skipRun
  cases Result.ok_injective skipRun
  cases (Prod.mk.inj (Result.ok_injective run)).2
  have kept := safepointKeepsCode pointRun
  exact ⟨by rw [kept.1], by rw [kept.2.2], kept.2.1⟩

/-- Both streams are those of the production check. The cold call retains its
    complete setup and restore suffix, including the matching rejoin jump. -/
theorem sel_instr_heap_check {s out : mach.Sel} {words : U32}
    (hot : s.in_cold = false) (retained : RetainedHeapCheck s words)
    (run : mach.sel_instr s (.HeapCheck words) = ok (.Ok (), out)) :
    ∃ bytes slow back point setup restores,
      8#i32 * UScalar.hcast .I32 words = ok bytes ∧
      out.ops.val = s.ops.val ++ heapCheckPrep s.ri bytes ++ [.Jcc .Ugt slow, .Label back] ∧
      out.cold.val = s.cold.val ++ [.Label slow] ++ setup ++
        [.CallRt .GcAlloc point] ++ restores ++ [.Jmp back] ∧ out.in_cold = false := by
  simp only [mach.sel_instr, retained.1, bind_ok, ite_eq_right retained.2] at run
  have signedCast : lift (UScalar.hcast .I32 words) = ok (UScalar.hcast .I32 words) := rfl
  have wideCast : lift (UScalar.cast .U64 words) = ok (UScalar.cast .U64 words) := rfl
  simp only [signedCast, wideCast, bind_ok] at run
  obtain ⟨⟨slow, labelled⟩, labelRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨back, rejoin⟩, rejoinRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨point, numbered⟩, pointRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨bytes, amount, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, leaRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, loadRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, cmpRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, branchRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, backRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := labelKeepsCode labelRun
  have second := labelKeepsCode rejoinRun
  have numbered := safepointKeepsCode pointRun
  have numberedHot := numbered.2.1.trans (second.2.1.trans (first.2.1.trans hot))
  obtain ⟨leaRows, leaHot, _⟩ := emit_hot_append numberedHot leaRun
  obtain ⟨loadRows, loadHot, _⟩ := emit_hot_append leaHot loadRun
  obtain ⟨cmpRows, cmpHot, _⟩ := emit_hot_append loadHot cmpRun
  obtain ⟨branchRows, branchHot, _⟩ := emit_hot_append cmpHot branchRun
  obtain ⟨backRows, _, _⟩ := emit_hot_append branchHot backRun
  obtain ⟨kept, outHot, setup, restores, coldRows⟩ := coldRuntimeRows (sym := .GcAlloc)
    (by unfold mach.RtSym.Insts.CoreCmpPartialEqRtSym.eq
        change ok (decide ((1#isize : Isize) = 4#isize)) = ok false
        apply congrArg Result.ok
        apply decide_eq_false
        intro equal
        have atVal := congrArg (fun x : Isize => x.val) equal
        scalar_tac) run
  refine ⟨bytes, slow, back, point, setup, restores, amount, ?_, ?_, outHot⟩
  · rw [kept, backRows, branchRows, cmpRows, loadRows, leaRows, numbered.1, second.1, first.1]
    simp [heapCheckPrep, List.append_assoc]
  · rw [coldRows, hotEmitKeepsCold branchHot backRun, hotEmitKeepsCold cmpHot branchRun,
      hotEmitKeepsCold loadHot cmpRun, hotEmitKeepsCold leaHot loadRun,
      hotEmitKeepsCold numberedHot leaRun, numbered.2.2, second.2.2, first.2.2]

private theorem heapCheckCondition {ri : mach.RegInfo} {bytes : I32} {m : MState}
    (distinct : ri.s0.val ≠ ri.s1.val) (ctxPreserved : ri.ctx.val ≠ ri.s0.val) :
    (fragmentState m (heapCheckPrep ri bytes)).condition .Ugt =
      some (heapCheckExceeds ri bytes m) := by
  simp [heapCheckPrep, heapCheckExceeds, fragmentState, effOp, BeamcProofs.Sim.effCmp,
    BeamcProofs.Sim.cmpCond, MState.adv, MState.load64, MState.addr, MState.condition,
    MState.set, MState.setFlags, distinct, ctxPreserved]

/-- With enough heap, execution reaches the end of the hot check.
    The caller supplies the complete code suffix, including any cold stubs. -/
theorem heap_check_fast_path {s out : mach.Sel} {words : U32} {bytes : I32}
    {m : MState} {tail : List mach.MachOp}
    (hot : s.in_cold = false) (retained : RetainedHeapCheck s words)
    (run : mach.sel_instr s (.HeapCheck words) = ok (.Ok (), out))
    (amount : 8#i32 * UScalar.hcast .I32 words = ok bytes)
    (entry : m.pc = s.ops.val.length)
    (heap : IsGpr s.ri.heap) (ctx : IsGpr s.ri.ctx) (s0 : IsGpr s.ri.s0) (s1 : IsGpr s.ri.s1)
    (distinct : s.ri.s0.val ≠ s.ri.s1.val) (ctxPreserved : s.ri.ctx.val ≠ s.ri.s0.val)
    (enough : heapCheckExceeds s.ri bytes m = false) :
    ∃ finish, Star (machLTS (out.ops.val ++ tail)) m [] finish ∧
      finish.pc = out.ops.val.length ∧ finish.mem = m.mem ∧
      (∀ r, r ≠ s.ri.s0.val → r ≠ s.ri.s1.val → finish.regs r = m.regs r) ∧
      out.in_cold = false := by
  obtain ⟨emitted, slow, back, _, _, _, amount', rows, _, outHot⟩ := sel_instr_heap_check hot retained run
  cases Result.ok_injective (amount'.symm.trans amount)
  let ops := heapCheckPrep s.ri bytes ++ [.Jcc .Ugt slow, .Label back]
  have valid : FragmentFallsThrough m ops := by
    refine ⟨⟨s0, heap⟩, ⟨s1, ctx⟩, ⟨s0, s1⟩, ?_, trivial, trivial⟩
    exact (heapCheckCondition distinct ctxPreserved).trans (congrArg some enough)
  have layout : out.ops.val ++ tail = s.ops.val ++ ops ++ tail := by
    simp only [rows, ops, List.append_assoc]
  obtain ⟨trace, pc⟩ := fallthrough_fragment layout entry valid
  refine ⟨_, trace, by simpa [rows, ops] using pc, ?_, ?_, outHot⟩
  · simp [ops, heapCheckPrep, fragmentState, effOp, BeamcProofs.Sim.effCmp,
      MState.adv, MState.setFlags, MState.load64, MState.set]
  · intro r first second
    simp [ops, heapCheckPrep, fragmentState, effOp, BeamcProofs.Sim.effCmp,
      MState.adv, MState.setFlags, MState.load64, MState.set, first, second]

/-- Replay two successive selections in a hot block. The second fragment
    can use the original memory and every non-scratch register when proving
    its preconditions and result. -/
theorem heap_check_then_instruction
    {s checked out : mach.Sel} {words : U32} {bytes : I32} {ins : ssa.SsaInstr}
    {m : MState} {ops tail : List mach.MachOp} {Q : MState → Prop}
    (hot : s.in_cold = false) (retained : RetainedHeapCheck s words)
    (check : mach.sel_instr s (.HeapCheck words) = ok (.Ok (), checked))
    (amount : 8#i32 * UScalar.hcast .I32 words = ok bytes)
    (entry : m.pc = s.ops.val.length)
    (heap : IsGpr s.ri.heap) (ctx : IsGpr s.ri.ctx) (s0 : IsGpr s.ri.s0) (s1 : IsGpr s.ri.s1)
    (distinct : s.ri.s0.val ≠ s.ri.s1.val) (ctxPreserved : s.ri.ctx.val ≠ s.ri.s0.val)
    (enough : heapCheckExceeds s.ri bytes m = false)
    (select : mach.sel_instr checked ins = ok (.Ok (), out))
    (emitted : out.ops.val = checked.ops.val ++ ops) (outHot : out.in_cold = false)
    (body : ∀ mid, mid.mem = m.mem →
      (∀ r, r ≠ s.ri.s0.val → r ≠ s.ri.s1.val → mid.regs r = m.regs r) →
      FragmentFallsThrough mid ops ∧ Q (fragmentState mid ops)) :
    mach.sel_instr checked ins = ok (.Ok (), out) ∧ out.in_cold = false ∧
    ∃ finish, Star (machLTS (out.ops.val ++ tail)) m [] finish ∧
      finish.pc = out.ops.val.length ∧ Q finish := by
  obtain ⟨mid, steps, atMid, mem, regs, _⟩ := heap_check_fast_path (tail := ops ++ tail)
    hot retained check amount entry heap ctx s0 s1 distinct ctxPreserved enough
  obtain ⟨safe, effect⟩ := body mid mem regs
  obtain ⟨finish, atFinish⟩ := fallthrough_fragment (code := checked.ops.val ++ (ops ++ tail))
    (rest := tail) (List.append_assoc _ _ _).symm atMid safe
  rw [emitted, List.append_assoc]
  refine ⟨select, outHot, _, steps.trans ?_, ?_, effect⟩
  · exact finish
  · simpa only [List.length_append] using atFinish

private theorem coldCheckTaken {before prep oldCold setup restores : List mach.MachOp}
    {m : MState} {cc : mach.Cond} {slow back point : U32} {sym : mach.RtSym}
    (entry : m.pc = before.length) (valid : FragmentFallsThrough m prep)
    (taken : (fragmentState m prep).condition cc = some true) :
    let hot := before ++ prep ++ [.Jcc cc slow, .Label back]
    let k := hot.length + oldCold.length
    let code := hot ++ (oldCold ++ [.Label slow] ++ setup ++
      [.CallRt sym point] ++ restores ++ [.Jmp back])
    ∃ stub, Star (machLTS code) m [] stub ∧ stub.pc = k ∧ LabelAt code slow stub.pc ∧
      code[stub.pc + 1 + setup.length]? = some (.CallRt sym point) ∧
      code[stub.pc + 1 + setup.length + 1 + restores.length]? = some (.Jmp back) ∧
      LabelAt code back (hot.length - 1) := by
  dsimp only
  let head := before ++ prep
  let coldHead := head ++ [.Jcc cc slow, .Label back] ++ oldCold
  let code := coldHead ++ [.Label slow] ++ setup ++ [.CallRt sym point] ++ restores ++ [.Jmp back]
  let checked := fragmentState m prep
  have codeEq : (before ++ prep ++ [.Jcc cc slow, .Label back]) ++
      (oldCold ++ [.Label slow] ++ setup ++ [.CallRt sym point] ++ restores ++ [.Jmp back]) =
      code := by simp only [code, coldHead, head, List.append_assoc]
  rw [codeEq]
  have layout : code = before ++ prep ++
      ([.Jcc cc slow, .Label back] ++ oldCold ++ [.Label slow] ++ setup ++
        [.CallRt sym point] ++ restores ++ [.Jmp back]) := by
    simp only [code, coldHead, head, List.append_assoc]
  obtain ⟨trace, pc⟩ := fallthrough_fragment layout entry valid
  have branch : code[checked.pc]? = some (.Jcc cc slow) := by
    rw [pc, layout, ← List.length_append]
    simp
  have label : LabelAt code slow coldHead.length := by
    unfold LabelAt
    simp only [code, List.append_assoc]
    simp
  have jumped := MachStep.jccTaken branch taken label
  refine ⟨checked.goto coldHead.length, trace.trans (.single (e := none) ⟨rfl, jumped⟩),
    by simp [coldHead, head, MState.goto, Nat.add_left_comm, Nat.add_comm], label, ?_, ?_, ?_⟩
  · change code[coldHead.length + 1 + setup.length]? = _
    have atCall : (coldHead ++ [mach.MachOp.Label slow] ++ setup).length =
        coldHead.length + 1 + setup.length := by simp [Nat.add_assoc, Nat.add_comm]
    rw [← atCall]
    change ((coldHead ++ [mach.MachOp.Label slow] ++ setup) ++
      [mach.MachOp.CallRt sym point] ++ restores ++ [mach.MachOp.Jmp back])[_]? = _
    rw [List.append_assoc, List.append_assoc]
    simp
  · change code[coldHead.length + 1 + setup.length + 1 + restores.length]? = _
    have atJump : (coldHead ++ [mach.MachOp.Label slow] ++ setup ++ [mach.MachOp.CallRt sym point] ++ restores).length =
        coldHead.length + 1 + setup.length + 1 + restores.length := by
      simp only [List.length_append, List.length_singleton]
    rw [← atJump]
    simp [code]
  · unfold LabelAt
    have backPc : (before ++ prep ++ [mach.MachOp.Jcc cc slow, .Label back]).length - 1 =
        (head ++ [mach.MachOp.Jcc cc slow]).length := by simp [head]
    rw [backPc]
    have splitCode : code = (head ++ [mach.MachOp.Jcc cc slow]) ++
        [mach.MachOp.Label back] ++ oldCold ++ [.Label slow] ++ setup ++
        [.CallRt sym point] ++ restores ++ [.Jmp back] := by
      simp [code, coldHead, List.append_assoc]
    rw [splitCode]
    simp [List.append_assoc]

/-- A failed heap check takes the branch to its emitted GC stub. The call
    and rejoin jump are at their concrete offsets in the combined streams. -/
theorem heap_check_cold_path {s out : mach.Sel} {words : U32} {bytes : I32} {m : MState}
    (hot : s.in_cold = false) (retained : RetainedHeapCheck s words)
    (run : mach.sel_instr s (.HeapCheck words) = ok (.Ok (), out))
    (amount : 8#i32 * UScalar.hcast .I32 words = ok bytes) (entry : m.pc = s.ops.val.length)
    (heap : IsGpr s.ri.heap) (ctx : IsGpr s.ri.ctx) (s0 : IsGpr s.ri.s0) (s1 : IsGpr s.ri.s1)
    (distinct : s.ri.s0.val ≠ s.ri.s1.val) (ctxPreserved : s.ri.ctx.val ≠ s.ri.s0.val)
    (full : heapCheckExceeds s.ri bytes m = true) :
    let code := out.ops.val ++ out.cold.val
    ∃ stub slow back point, ∃ setup restores : List mach.MachOp,
      Star (machLTS code) m [] stub ∧ stub.pc = out.ops.val.length + s.cold.val.length ∧
      LabelAt code slow stub.pc ∧ code[stub.pc + 1 + setup.length]? = some (.CallRt .GcAlloc point) ∧
      code[stub.pc + 1 + setup.length + 1 + restores.length]? = some (.Jmp back) ∧
      LabelAt code back (out.ops.val.length - 1) ∧
      out.cold.val = s.cold.val ++ [.Label slow] ++ setup ++
        [.CallRt .GcAlloc point] ++ restores ++ [.Jmp back] := by
  dsimp only
  obtain ⟨emitted, slow, back, point, setup, restores, amount', hotRows, coldRows, _⟩ :=
    sel_instr_heap_check hot retained run
  cases Result.ok_injective (amount'.symm.trans amount)
  have valid : FragmentFallsThrough m (heapCheckPrep s.ri bytes) :=
    ⟨⟨s0, heap⟩, ⟨s1, ctx⟩, ⟨s0, s1⟩, trivial⟩
  have taken := (heapCheckCondition distinct ctxPreserved).trans (congrArg some full)
  obtain ⟨stub, trace, pc, atLabel, atCall, atJump, atBack⟩ := coldCheckTaken
    (oldCold := s.cold.val) (setup := setup) (restores := restores)
    (slow := slow) (back := back) (point := point) (sym := .GcAlloc) entry valid taken
  refine ⟨stub, slow, back, point, setup, restores, ?_⟩
  rw [hotRows, coldRows]
  exact ⟨trace, pc, atLabel, atCall, atJump, atBack, rfl⟩

/-- When the reductions test branches, it enters the emitted Yield stub.
    The same cold code contains the safepointed runtime call and its rejoin jump. -/
theorem reds_check_cold_path {s out : mach.Sel} {cost : U32} {m : MState}
    (hot : s.in_cold = false) (retained : RetainedRedsCheck s)
    (run : mach.sel_instr s (.RedsCheck cost) = ok (.Ok (), out))
    (entry : m.pc = s.ops.val.length) (reds : IsGpr s.ri.reds)
    (spent : (m.regs s.ri.reds.val).sle
      ((if cost > 4095#u32 then 4095#i32 else UScalar.hcast .I32 cost).bv.signExtend 64) = true) :
    let code := out.ops.val ++ out.cold.val
    ∃ stub slow back point, ∃ setup restores : List mach.MachOp,
      Star (machLTS code) m [] stub ∧ stub.pc = out.ops.val.length + s.cold.val.length ∧
      LabelAt code slow stub.pc ∧ code[stub.pc + 1 + setup.length]? = some (.CallRt .Yield point) ∧
      code[stub.pc + 1 + setup.length + 1 + restores.length]? = some (.Jmp back) ∧
      LabelAt code back (out.ops.val.length - 1) ∧
      out.cold.val = s.cold.val ++ [.Label slow] ++ setup ++
        [.CallRt .Yield point] ++ restores ++ [.Jmp back] := by
  dsimp only
  let debit := if cost > 4095#u32 then 4095#i32 else UScalar.hcast .I32 cost
  let prep := [mach.MachOp.AluRI .Sub s.ri.reds debit]
  obtain ⟨slow, back, point, _, _, hotRows, _, oldCold, coldRun⟩ := sel_instr_reds_check hot retained run
  obtain ⟨_, _, setup, restores, coldRows⟩ := coldRuntimeRows yieldOrdinary coldRun
  rw [oldCold] at coldRows
  have valid : FragmentFallsThrough m prep := ⟨reds, trivial⟩
  have taken : (fragmentState m prep).condition .Le = some true := by
    simpa only [prep, fragmentState, List.foldl_cons, List.foldl_nil, effOp, effAluRI, BeamcProofs.Sim.effAluRI3, MState.alu,
      MState.adv, MState.setFlags, MState.condition, BeamcProofs.Sim.cmpCond,
      BeamcProofs.Sim.aluFlags, Option.bind_some] using congrArg some spent
  obtain ⟨stub, trace, pc, atLabel, atCall, atJump, atBack⟩ := coldCheckTaken
    (oldCold := s.cold.val) (setup := setup) (restores := restores)
    (slow := slow) (back := back) (point := point) (sym := .Yield) entry valid taken
  refine ⟨stub, slow, back, point, setup, restores, ?_⟩
  have concreteHot : out.ops.val = s.ops.val ++ prep ++ [.Jcc .Le slow, .Label back] := by
    rw [hotRows, List.append_assoc]
    rfl
  rw [concreteHot, coldRows]
  exact ⟨trace, pc, atLabel, atCall, atJump, atBack, rfl⟩

end BeamcProofs.Mach.SelectRefinement
