import BeamcProofs.Mach.SelectFunction

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim (MState IsGpr machLTS effOp effAluRI)
open BeamcProofs.Spec.Mach (Star)
open BeamcProofs.Sim.SsaToMach.MachLowerMoves (parallel_move_extension)

private def KeepsHot (s out : mach.Sel) : Prop :=
  out.ops = s.ops ∧ out.in_cold = true

private theorem coldEmit {s out : mach.Sel} {op : mach.MachOp}
    (cold : s.in_cold = true) (run : mach.emit s op = ok out) : KeepsHot s out := by
  simp only [mach.emit, cold, ite_true] at run
  obtain ⟨⟨_, _⟩, _, finish⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective finish
  exact ⟨rfl, rfl⟩

private theorem hotEmitKeepsCold {s out : mach.Sel} {op : mach.MachOp}
    (hot : s.in_cold = false) (run : mach.emit s op = ok out) : out.cold = s.cold := by
  simp only [mach.emit, hot, Bool.false_eq_true, ite_false] at run
  obtain ⟨⟨_, _⟩, _, finish⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective finish
  rfl

private theorem coldRegisters {s out : mach.Sel} {regs : Slice U8} {save : Bool}
    (cold : s.in_cold = true) (run : mach.emit_cold_regs s regs save = ok out) : KeepsHot s out := by
  simp only [mach.emit_cold_regs, cold, ite_true] at run
  obtain ⟨_, _, finish⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective finish
  exact ⟨rfl, rfl⟩

private theorem coldArguments {s out : mach.Sel} {args : Slice mach.RtArg} {skip : Bool}
    (cold : s.in_cold = true)
    (run : mach.prepare_rt_args_inner s args skip = ok (core.result.Result.Ok (), out)) : KeepsHot s out := by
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
      obtain ⟨_, _, finish⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective finish
      exact ⟨ops, rfl⟩

private theorem coldCall {s out : mach.Sel} {sym : mach.RtSym} {args : Slice mach.RtArg} {point : U32}
    (ordinary : mach.RtSym.Insts.CoreCmpPartialEqRtSym.eq sym .ApplyMfa = ok false)
    (cold : s.in_cold = true) (run : mach.call_rt s sym args point = ok (core.result.Result.Ok (), out)) :
    KeepsHot s out := by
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
    obtain ⟨ops, mode⟩ := coldArguments cold argsRun
    obtain ⟨more, mode⟩ := coldEmit mode emitted
    exact ⟨more.trans ops, mode⟩

private theorem coldRuntimeReturnsHot {s out : mach.Sel} {sym : mach.RtSym} {args : Slice mach.RtArg}
    {slow back point : U32}
    (ordinary : mach.RtSym.Insts.CoreCmpPartialEqRtSym.eq sym .ApplyMfa = ok false)
    (run : mach.sel_cold_runtime s sym args slow back point = ok (core.result.Result.Ok (), out)) :
    out.ops = s.ops ∧ out.in_cold = false := by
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
    have saved := coldRegisters atSlow.2 saveRun
    have called := coldCall ordinary saved.2 callRun
    have restored := coldRegisters called.2 restoreRun
    have back := coldEmit restored.2 jumpRun
    exact ⟨back.1.trans (restored.1.trans (called.1.trans (saved.1.trans atSlow.1))), rfl⟩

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
  obtain ⟨_, _, finish⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective finish
  exact ⟨rfl, rfl, rfl⟩

/-- Production reduction checks perform the clamped debit, jump to the
    yield stub when required, and return to hot emission after that stub. -/
theorem sel_instr_reds_check {s out : mach.Sel} {cost : U32}
    (hot : s.in_cold = false) (run : mach.sel_instr s (.RedsCheck cost) = ok (.Ok (), out)) :
    let debit := if cost > 4095#u32 then 4095#i32 else UScalar.hcast .I32 cost
    ∃ slow back point args atRejoin,
      out.ops.val = s.ops.val ++ redsCheckOps s.ri.reds debit slow back ∧
      out.in_cold = false ∧ atRejoin.cold = s.cold ∧
      mach.sel_cold_runtime atRejoin .Yield args slow back point = ok (.Ok (), out) := by
  dsimp only
  have amount : (if cost > 4095#u32 then ok 4095#i32 else ok (UScalar.hcast .I32 cost)) =
      ok (if cost > 4095#u32 then 4095#i32 else UScalar.hcast .I32 cost) := by
    split <;> simp_all
  simp only [mach.sel_instr, amount, bind_ok] at run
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
  obtain ⟨kept, outHot⟩ := coldRuntimeReturnsHot (sym := .Yield)
    (by unfold mach.RtSym.Insts.CoreCmpPartialEqRtSym.eq
        change ok (decide (read_discriminant mach.RtSym.Yield =
          read_discriminant mach.RtSym.ApplyMfa)) = ok false
        change ok (decide ((0#isize : Isize) = 4#isize)) = ok false
        apply congrArg Result.ok
        apply decide_eq_false
        intro equal
        have atVal := congrArg (fun x : Isize => x.val) equal
        scalar_tac) run
  refine ⟨slow, back, point, args, atRejoin, ?_, outHot, ?_, run⟩
  · rw [kept, backRows, branchRows, debitRows, numbered.1, second.1, first.1]
    simp [redsCheckOps, List.append_assoc]
  · rw [hotEmitKeepsCold branchHot backRun, hotEmitKeepsCold debitHot branchRun,
      hotEmitKeepsCold numberedHot debitRun, numbered.2.2, second.2.2, first.2.2]

/-- With enough reductions, the selected instructions fall through to the
    next hot instruction with exactly the production debit applied. -/
theorem reds_check_fast_path {s out : mach.Sel} {cost : U32} {m : MState}
    (hot : s.in_cold = false) (run : mach.sel_instr s (.RedsCheck cost) = ok (.Ok (), out))
    (entry : m.pc = s.ops.val.length) (reds : IsGpr s.ri.reds)
    (enough : (m.regs s.ri.reds.val).sle
      ((if cost > 4095#u32 then 4095#i32 else UScalar.hcast .I32 cost).bv.signExtend 64) = false) :
    let debit := if cost > 4095#u32 then 4095#i32 else UScalar.hcast .I32 cost
    ∃ finish, Star (machLTS out.ops.val) m [] finish ∧ finish.pc = out.ops.val.length ∧
      finish.regs s.ri.reds.val = m.regs s.ri.reds.val - debit.bv.signExtend 64 ∧
      out.in_cold = false := by
  let debit := if cost > 4095#u32 then 4095#i32 else UScalar.hcast .I32 cost
  obtain ⟨slow, back, _, _, _, rows, outHot, _, _⟩ := sel_instr_reds_check hot run
  have valid : FragmentFallsThrough m (redsCheckOps s.ri.reds debit slow back) := by
    refine ⟨reds, ?_, trivial, trivial⟩
    simpa only [FallsThrough, effOp, effAluRI, BeamcProofs.Sim.effAluRI3,
      MState.adv, MState.setFlags, MState.condition, BeamcProofs.Sim.cmpCond,
      BeamcProofs.Sim.aluFlags, Option.bind_some] using congrArg some enough
  obtain ⟨trace, pc⟩ := fallthrough_emitted_suffix rows entry valid
  exact ⟨_, trace, pc, by
    simp [redsCheckOps, fragmentState, effOp, effAluRI, BeamcProofs.Sim.effAluRI3,
      BeamcProofs.Sim.aluVal, MState.adv, MState.setFlags, MState.set], outHot⟩

end BeamcProofs.Mach.SelectRefinement
