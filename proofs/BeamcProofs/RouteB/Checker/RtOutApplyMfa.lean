import BeamcProofs.RouteB.Checker.ApplyMfaPreRun
import BeamcProofs.RouteB.Checker.ApplyMfaReturn
import BeamcProofs.RouteB.Checker.RtOutResolver

/-!
# What a dynamic apply's call did, on the run (`StepFacts.out` at `ApplyMfa`; TAIL-APPLY-RUN)

At a `.rtcall` step whose call is `CallRt ApplyMfa` the machine is at a tail resolver's call and the source, some signal
fetches behind, at the paired `TailCallApply`, whose operands the call's words represent (`apply_pair`). The resolver

* answered `0`: `ResolverSite`, the source ending its run with the same exception (`ApplyMfaRaise`);
* ran a builtin or found an export or a local fun's code: the macro step goes on to the `FrameExit` (`RtOutResolver.went_tail`,
  `back_resolver`), where the source still waits at its row. Its step is owed, and the answer in the return register is
  the one that step needs (`ApplyMfaReturn.tailW_xret`, `tailW_entered`).

`out_tailApply` is `RtcallClause.RtOut` there; the consumer is `RtOutApplyEnter.out_applyMfa`.

Named premises: `RtOutRun.BifLink`, `ResolverKey.Keys` and `callers`, as at the packed resolver, and `ApplyLink`, what
the image and the source's tables say of a name the runtime runs no builtin for and of a local fun.
-/

namespace BeamcProofs.RouteB.Checker.RtOutApplyMfa

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BifReturn (BifBack)
open BeamcProofs.CertCheck.BifVals (ApplyRow CallApplyRow bar_pair)
open BeamcProofs.CertCheck.CallMove
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.GcTgtWalk (step_tree_roots)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.SrcBif (Called charge_keeps)
open BeamcProofs.CertCheck.TailVals (entered)
open BeamcProofs.CertCheck.WorldAhead (Ahead BifCalled EffectAhead MboxRepr argsRepr_functional effect_of_call effect_of_quiet sync_state_of_ahead)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.RouteB.Checker.ApplyMfaPreRun
open BeamcProofs.RouteB.Checker.ApplyMfaRaise
open BeamcProofs.RouteB.Checker.ApplyMfaReturn
open BeamcProofs.RouteB.Checker.ApplyUnwrapRow
open BeamcProofs.RouteB.Checker.BarTgtRun (BarStep RetsOpen barrier_at)
open BeamcProofs.RouteB.Checker.BranchHopOf (cutLabels_of)
open BeamcProofs.RouteB.Checker.CallClause (BarHere)
open BeamcProofs.RouteB.Checker.CallHomes (bar_at homes_bar)
open BeamcProofs.RouteB.Checker.Callee (homeCsr)
open BeamcProofs.RouteB.Checker.CalleeRun (Kept SiteOk)
open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.RouteB.Checker.RaiseLand (StackLand)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptyWire (trajOf)
open BeamcProofs.RouteB.Checker.GcBifRun (BifStat)
open BeamcProofs.RouteB.Checker.GcRun (EpochOpens)
open BeamcProofs.RouteB.Checker.GuardPreRun (iter_args)
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.LeftArm (TailStep)
open BeamcProofs.RouteB.Checker.MachInv (RegHolds)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.ResolverKey (Keys)
open BeamcProofs.RouteB.Checker.ResolverTgt
open BeamcProofs.RouteB.Checker.RaiseFrom (RaisesFrom)
open BeamcProofs.RouteB.Checker.RetArm (low_done)
open BeamcProofs.RouteB.Checker.RtOutResolver
open BeamcProofs.RouteB.Checker.RtOutRun
open BeamcProofs.RouteB.Checker.RtcallArm (Answered AnsweredSync)
open BeamcProofs.RouteB.Checker.RtcallClause
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StayRunsOf (macro_at)
open BeamcProofs.RouteB.Checker.StoreRun (RunHere limFacts_of tblFacts_of)
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.RouteB.Checker.WalkStateAt (iter_grow good_of_event)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.RouteB.Cut.Word (sil_det)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.F0.CertBridge (MfIn)
open BeamcProofs.Sim.MachEv (Arch ArgsRepr ExcOf ctxWord heapView xWord xWord_lt)
open BeamcProofs.Ssa (deref_val)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep)
open BeamcProofs.SsaSym.W (Reads WArena)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-! ## The premise -/

/-- **What the image says of a name that is no admitted builtin**, of a local fun and of the code after a dynamic apply.
Its `erlang:apply/2,3` is the source's (`applies`). An address in
the resolver's export table is not null (`nonzero`) and is the x-entry of a compiled function, of term parameters, that
the source's export table has under that name (`function`); a name the table does not have, and that is not BIF first,
the source's does not have either (`missing`: the resolver returns for no other one, `MachEv.resolveMfa`). A lambda of
the image takes at most 256 parameters, captures included, and a function that has its module and FunT index and an
x-entry is the one the source's fun table has there, with that signature (`lambda`); no x-entry is null (`code0`). The
check after the call is against `0`, folded, and loads the non-value (`code`, as `BifLink.res`); and where the call is no tail
call the StackMap rows after the resolver and after its `CallInd` have the same roots (`rows`: the producer compares the
two safepoints, `segprod.rs` `same_safepoint`). -/
structure ApplyLink (P : WProg World) (exportOf : Nat → Nat → Nat → Option (BitVec 64)) : Prop where
  nonzero : ∀ m f a w, exportOf m f a = some w → w ≠ 0
  function : ∀ m f a w, ¬ F0Builtin (P.prog.atomName m) (P.prog.atomName f) a → exportOf m f a = some w →
    ∃ h, h < P.nfun ∧ P.prog.funcAt w = some h ∧ m = (P.X h).m ∧ P.code.exports m f a = .function (P.X h).base ∧
      (P.X h).f.param_types.val.length = a ∧ ∀ t ∈ (P.X h).f.param_types.val, t = .Term
  missing : ∀ m f a, ¬ F0Builtin (P.prog.atomName m) (P.prog.atomName f) a → exportOf m f a = none →
    ¬ P.prog.bifFirst m f a → P.code.exports m f a = .undefined
  applies : P.prog.isApply = P.runtime.isApply
  code0 : P.prog.funcAt 0 = none
  lambda : ∀ m index arity n code, P.prog.literals.lambda m index arity n = some code → arity + n ≤ 256 ∧
    ∀ w h, P.prog.funcAt w = some h → P.prog.modAtom h = m → P.prog.funIndexAt h = some index →
      h < P.nfun ∧ m = (P.X h).m ∧ P.code.funs m index = some ⟨(P.X h).base, ⟨arity, n⟩⟩ ∧
        (P.X h).f.param_types.val.length = arity + n ∧ ∀ t ∈ (P.X h).f.param_types.val, t = .Term
  code : ∀ g, g < P.nfun → ∀ ci j (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci j = some cl →
    ∀ n, cl.op = .CallRt .ApplyMfa n →
    ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), pcs.length ∈ P.ulens ∧ P.prog.funcs[g]? = some ops ∧
      PropCode P.arch P.prog g ops pcs ∧ pcs[0]? = some (cl.pos.val + 1) ∧ Loads ops pcs 0 ∧
      ∃ r imm, ops[cl.pos.val + 1]? = some (.CmpRI r imm) ∧ imm.bv.signExtend 64 = 0
  rows : ∀ g, g < P.nfun → ∀ ci j (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci j = some cl →
    ∀ n, cl.op = .CallRt .ApplyMfa n → ¬ TailRes (P.W g) cl →
      P.prog.stackRoots g (cl.pos.val + 1) = P.prog.stackRoots g (cl.pos.val + 4)
  codeFun : ∀ g, g < P.nfun → ∀ ci j (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci j = some cl →
    ∀ n, cl.op = .CallRt .ApplyFun n →
    ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), pcs.length ∈ P.ulens ∧ P.prog.funcs[g]? = some ops ∧
      PropCode P.arch P.prog g ops pcs ∧ pcs[0]? = some (cl.pos.val + 1) ∧ Loads ops pcs 0 ∧
      ∃ r imm, ops[cl.pos.val + 1]? = some (.CmpRI r imm) ∧ imm.bv.signExtend 64 = 0
  rowsFun : ∀ g, g < P.nfun → ∀ ci j (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci j = some cl →
    ∀ n, cl.op = .CallRt .ApplyFun n → ¬ TailRes (P.W g) cl →
      P.prog.stackRoots g (cl.pos.val + 1) = P.prog.stackRoots g (cl.pos.val + 4)
  codePacked : ∀ g, g < P.nfun → ∀ ci j (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci j = some cl →
    ∀ f n, cl.op = .CallFunc f n → mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f →
    ∀ op imm xs roots ws, cl.r = .Ok (.Step (.Barrier op imm xs roots) ws) →
    op = mach_verify.segprod.B_CALL_APPLY →
    ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), pcs.length ∈ P.ulens ∧ P.prog.funcs[g]? = some ops ∧
      PropCode P.arch P.prog g ops pcs ∧ pcs[0]? = some (cl.pos.val + 1) ∧ Loads ops pcs 0 ∧
      ∃ r imm', ops[cl.pos.val + 1]? = some (.CmpRI r imm') ∧ imm'.bv.signExtend 64 = 0
  rowsPacked : ∀ g, g < P.nfun → ∀ ci j (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci j = some cl →
    ∀ f n, cl.op = .CallFunc f n → mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f →
    ∀ op imm xs roots ws, cl.r = .Ok (.Step (.Barrier op imm xs roots) ws) →
    op = mach_verify.segprod.B_CALL_APPLY →
      P.prog.stackRoots g (cl.pos.val + 1) = P.prog.stackRoots g (cl.pos.val + 4)

/-- A call site where a non-tail packed MFA resolver emitted a `B_CALL_APPLY` export barrier. -/
def PackedExportAt (P : WProg World) (g pc : Nat) : Prop :=
  g < P.nfun ∧ ∃ ci j, ∃ (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms),
    ∃ f n op imm xs roots ws,
      (P.W g).C ci j = some cl ∧ cl.pos.val = pc ∧ cl.op = .CallFunc f n ∧
      mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f ∧
      cl.r = .Ok (.Step (.Barrier op imm xs roots) ws) ∧
      op = mach_verify.segprod.B_CALL_APPLY

/-- `ApplyLink`, where the program has a dynamic apply (`StepsOwed.steps_owed`'s premise). -/
def ApplyOk (P : WProg World) (exportOf : Nat → Nat → Nat → Option (BitVec 64)) : Prop :=
  ∀ g pc n, P.prog.opAt g pc = some (.CallRt .ApplyMfa n) ∨ P.prog.opAt g pc = some (.CallRt .ApplyFun n) ∨
      PackedExportAt P g pc →
    ApplyLink P exportOf

/-- A program that has none asks nothing of its image. -/
theorem applyOk_of_none {P : WProg World} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (no : ∀ g pc n, P.prog.opAt g pc ≠ some (.CallRt .ApplyMfa n) ∧
      P.prog.opAt g pc ≠ some (.CallRt .ApplyFun n))
    (noP : ∀ g pc, ¬ PackedExportAt P g pc) : ApplyOk P exportOf := by
  intro g pc n h
  rcases h with h | h | h
  · exact absurd h (no g pc n).1
  · exact absurd h (no g pc n).2
  · exact absurd h (noP g pc)

/-- The program and the source unwrap a call to the same one. -/
theorem ApplyLink.unwraps {P : WProg World} {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (AL : ApplyLink P exportOf)
    (m f : Nat) (vs : List FullVal) : unwrapApply P.runtime m f vs = unwrapApplyBy P.prog.isApply m f vs := by
  unfold unwrapApply
  rw [AL.applies]

/-- A local fun a word represents is a lambda of the image. -/
theorem lambda_of_shown {arch : MachEv.Arch} {prog : MachEv.Prog} {s : MachEv.State World} {m index arity : Nat}
    {caps : List FullVal} (sh : Shown (heapView arch prog s) (.fn (.local m index arity) caps)) :
    ∃ code, prog.literals.lambda m index arity caps.length = some code := by
  obtain ⟨w, r⟩ := sh
  cases r with
  | legacy hl _ =>
    obtain ⟨old, -, hof⟩ := hl
    cases old <;> simp [FullVal.ofVal] at hof
  | entity _ _ e => cases e
  | closure _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlam _ => exact ⟨_, hlam⟩

/-- An x register's word is read from memory and the process alone. -/
theorem xWord_congr {abi : MachEv.Abi} {s s' : MachEv.State World} (mem : s'.m.mem = s.m.mem) (proc : s'.proc = s.proc)
    (j : Nat) : xWord abi s' j = xWord abi s j := by
  simp only [xWord, MachEv.xExtraWord, ctxWord, mem, proc]

/-- **The resolver answered the x-entry of function `h`**, in `s'`: `ys`, the values the x registers there represent, are
its parameters, and the source enters it with them at the unwrapped call `u`, whatever its state. -/
structure EntersFn (P : WProg World) (u : Unwrapped) (s' : MachEv.State World) (h : Nat) (ys : List FullVal) :
    Prop where
  lt : h < P.nfun
  entry : P.prog.funcAt (s'.m.regs P.arch.retReg) = some h
  params : (P.X h).f.param_types.val.length = ys.length
  terms : ∀ t ∈ (P.X h).f.param_types.val, t = .Term
  words : ArgsRepr (heapView P.arch P.prog s') ((List.range ys.length).map fun j => xWord abiReal s' j) ys
  source : ∀ (s : State World) (mode : CallMode), run P.runtime P.code.exports P.code.funs s mode u =
    enterCall s ⟨(P.X h).m, (P.X h).base⟩ ys mode

/-! ## Both sides of a call that raised -/

/-- A dynamic apply collects. -/
theorem collects_tailApply : certcheck_mach.barrier_collects mach_verify.segprod.B_TAIL_APPLY = ok true := by
  rw [BeamcProofs.CertCheck.BarrierRow.barrier_collects_eq]
  simp (config := { decide := true }) [BeamcProofs.CertCheck.BarrierRow.IsArith, mach_verify.segprod.B_TAIL_APPLY,
    mach_verify.segprod.B_BIFCMP, mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB]

/-- **The resolver of terms that answered `0`** for two atoms: of what their call unwraps to, an admitted builtin raised,
any other name is not in the export table and not BIF first, and a local fun has another arity or, captures included,
more parameters than the x registers. -/
theorem terms_zero {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog} {runtime : Runtime World}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s s' : MachEv.State World} {tr : Trace} {w₁ : World}
    (h : MachEv.RowSem.holds arch abi prog runtime (.applyMfa .terms exportOf) s tr w₁ s') {m₀ f₀ : Nat}
    (rm : FullRepr (heapView arch prog s) (arch.arg s.m 1) (.atom m₀))
    (rf : FullRepr (heapView arch prog s) (arch.arg s.m 2) (.atom f₀)) {vs : List FullVal}
    (arity : (arch.arg s.m 3).toNat = vs.length) (small : vs.length < abi.xMax)
    (repr : ArgsRepr (heapView arch prog s) ((List.range vs.length).map fun i => xWord abi s i) vs)
    (xret0 : prog.xret ≠ 0) (nonzero : ∀ a f n w, exportOf a f n = some w → w ≠ 0) (code0 : prog.funcAt 0 = none)
    (zero : s'.m.regs arch.retReg = 0) :
    (∀ a f xs evs c, unwrapApplyBy prog.isApply m₀ f₀ vs = .call a f xs evs c →
        F0Builtin (prog.atomName a) (prog.atomName f) xs.length →
        ∃ e, runtime.bifStep s.proc.world (prog.modAtom s.func) a f xs = (.raised e, w₁, tr)) ∧
      (∀ a f xs evs c, unwrapApplyBy prog.isApply m₀ f₀ vs = .call a f xs evs c →
        ¬ F0Builtin (prog.atomName a) (prog.atomName f) xs.length →
        exportOf a f xs.length = none ∧ ¬ prog.bifFirst a f xs.length) ∧
      (∀ fv m index n caps xs evs c, unwrapApplyBy prog.isApply m₀ f₀ vs = .localFun fv m index n caps xs evs c →
        n = xs.length → abi.xMax < xs.length + caps.length) := by
  have u := resolveUnwrapped_of_terms h rm rf arity small repr
  refine ⟨fun a f xs evs c hu hb => ?_, fun a f xs evs c hu hb => ?_, fun fv m index n caps xs evs c hu hn => ?_⟩
  · rw [hu] at u
    obtain ⟨-, -, u⟩ := u
    rw [if_pos (Or.inl hb)] at u
    obtain ⟨outcome, -, step, ans⟩ := u
    cases outcome with
    | returned v => exact absurd (ans.1.symm.trans zero) xret0
    | raised e => exact ⟨e, step⟩
  · rw [hu] at u
    obtain ⟨byName, -, u⟩ := u
    rw [if_neg fun h => hb (h.elim id byName)] at u
    cases he : exportOf a f xs.length with
    | none =>
      rw [he] at u
      exact ⟨rfl, u.2.2.2.2⟩
    | some entry =>
      rw [he] at u
      exact absurd (u.2.2.1.symm.trans zero) (nonzero _ _ _ _ he)
  · rw [hu] at u
    have u : MachEv.resolveLocal arch abi prog s tr w₁ s' fv m index n caps xs := u
    unfold MachEv.resolveLocal at u
    rw [if_pos hn] at u
    split at u
    · rename_i big
      exact big
    · obtain ⟨-, -, fn, -, -, at_, -⟩ := u
      rw [zero, code0] at at_
      cases at_

/-- A dynamic apply that is no tail call collects. -/
theorem collects_callApply : certcheck_mach.barrier_collects mach_verify.segprod.B_CALL_APPLY = ok true := by
  rw [BeamcProofs.CertCheck.BarrierRow.barrier_collects_eq]
  simp (config := { decide := true }) [BeamcProofs.CertCheck.BarrierRow.IsArith, mach_verify.segprod.B_CALL_APPLY,
    mach_verify.segprod.B_BIFCMP, mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB]

/-- Every exception raised by `unwrapApplyBy` has an empty stacktrace. -/
theorem unwrapApplyBy_raise_nil (isApply : Nat → Nat → Nat → Bool) (m f : Nat) (args : List FullVal)
    {e : Exception} {evs : Trace} {c : Nat} (h : unwrapApplyBy isApply m f args = .raise e evs c) :
    e.stacktrace = .nil := by
  unfold unwrapApplyBy at h
  split at h
  · match hargs : args with
    | [modVal, funVal, argsVal] =>
      dsimp only at h
      split at h
      · rename_i xs hxs
        split at h
        · split at h
          · cases hu : unwrapApplyBy isApply _ _ xs <;> rw [hu] at h <;> simp [Unwrapped.after] at h
            obtain ⟨rfl, -, -⟩ := h
            exact unwrapApplyBy_raise_nil isApply _ _ xs hu
          · split at h <;> (simp only [Unwrapped.raise.injEq] at h; rw [← h.1]; try rfl)
        · simp only [Unwrapped.raise.injEq] at h; rw [← h.1]; try rfl
      · split at h
        · split at h <;> (simp only [Unwrapped.raise.injEq] at h; rw [← h.1]; try rfl)
        · simp only [Unwrapped.raise.injEq] at h; rw [← h.1]; try rfl
    | [funVal, argsVal] =>
      dsimp only at h
      split at h
      · rename_i xs hxs
        split at h
        · split at h
          · split at h
            · cases hu : unwrapApplyBy isApply _ _ xs <;> rw [hu] at h <;> simp [Unwrapped.after] at h
              obtain ⟨rfl, -, -⟩ := h
              exact unwrapApplyBy_raise_nil isApply _ _ xs hu
            · simp only [Unwrapped.raise.injEq] at h; rw [← h.1]; try rfl
          · simp at h
          · simp only [Unwrapped.raise.injEq] at h; rw [← h.1]; try rfl
          · simp only [Unwrapped.raise.injEq] at h; rw [← h.1]; try rfl
        · split at h
          · split at h <;> (simp only [Unwrapped.raise.injEq] at h; rw [← h.1]; try rfl)
          · simp only [Unwrapped.raise.injEq] at h; rw [← h.1]; try rfl
      · split at h <;> (simp only [Unwrapped.raise.injEq] at h; rw [← h.1]; try rfl)
    | [] | [_] | _ :: _ :: _ :: _ :: _ => simp at h
  · simp at h
termination_by sizeOf args
decreasing_by
  all_goals
    subst hargs
    have := FullVal.properList?_sizeOf _ _ (by assumption)
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]
    omega

/-- **The machine's builtin raised, so the source's does** (`BifRaise.raised_same` at a dynamic apply). -/
theorem apply_raised_same {X : CutCtx World} {σ : State World} {σt : MachEv.State World} {mode : CallMode}
    {m₀ f₀ a f c : Nat} {vs xs : List FullVal} {evs : Trace} (src : ApplyStep X σ (.atom m₀) (.atom f₀) vs mode)
    (md : σ.currentModule = X.m) (unwraps : unwrapApply X.runtime m₀ f₀ vs = .call a f xs evs c)
    (builtin : X.code.exports a f xs.length = .builtin) (hn : CutUnwindEntry.NoHandlers σ)
    (fa : X.runtime.FetchApart σt.proc.pid X.prog.f0Adm) (adm : X.prog.f0Adm a f xs.length) (ahead : Ahead X.runtime X.arch X.prog σ σt)
    (hmod : X.prog.modAtom σt.func = X.m) {ws : List (BitVec 64)}
    (same : ArgsRepr (heapView X.arch X.prog σt) ws xs) {e : Exception} {w₁ : World} {ev : Trace}
    (step : X.runtime.bifStep σt.proc.world (X.prog.modAtom σt.func) a f xs = (.raised e, w₁, ev)) :
    ∃ trs, eraseInternalEvents trs = eraseInternalEvents ev ∧
      FullSsa.step X.runtime X.code σ = .done (trs ++ [.evExit e]) (.exited e) := by
  obtain ⟨-, msgs, apart, -⟩ := ahead
  rw [hmod, ← md] at step
  have o := fa.builtin σ.currentModule a f _ adm apart
  have t := X.runtime.bifStep_trace_of_outcome o
  rw [step] at o t
  obtain ⟨trs, h1, h2⟩ := apply_raised src hn unwraps builtin (BeamcProofs.Sim.F0.argsRepr_no_ctx same) o.symm
  exact ⟨trs, h1.trans (congrArg eraseInternalEvents t.symm), h2⟩

/-! ## The source still at its row -/

/-- **`CallBack` at a `LeftTerm`**, where the source waits: how it leaves the function is known (`leaves`). -/
theorem callBack_left {X : CutCtx World} {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {A : WArena} {hv' : HeapView}
    {R' : Reads} {st2 : certcheck_mach.MState} {res : List Std.U32} {σ1 : State World}
    (hb : X.f.blocks.val[b]? = some sb)
    (pc : σ1.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ1)
    (leaves : SrcLeaves X σ1 fun v =>
      ∀ r, res = [r] → ∀ q, RegHolds st2 q r.val → LaneRepr hv' .Term (R'.reg q) v) :
    CallBack X A hv' R' st2 res σ1 σ1 := by
  refine ⟨fun b' k' sb' ins key hb' hins _ pc' => ?_, fun b' k' sb' ins hb' hins pc' => ?_,
    fun b' k' sb' _ _ _ hb' hins pc' => ?_,
    fun b' sb' _ _ pc' => ⟨safe, pc', leaves⟩⟩
  all_goals
    exfalso
    have hlt := (List.getElem?_eq_some_iff.mp hins).1
    obtain ⟨rfl, h⟩ := pos_uniq hb hb' (Nat.le_refl _) (Nat.le_of_lt hlt) (pc.symm.trans pc')
    omega

/-- **At a dynamic apply's row the frame holds no exception** (`RtOutRun.free_bif`). -/
theorem free_apply {X : CutCtx World} {σ : State World} {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {m fn : BeamcCore.Opt.ssa.ValId} {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {vm vf : FullVal} {vs : List FullVal}
    (row : ApplyRow X σ b sb m fn us vm vf vs) (md : σ.currentModule = X.m)
    (pos : BeamcProofs.CertCheck.CaughtPos.CaughtPos X.code σ) : σ.frame.caught = none := by
  obtain ⟨r, q, h1, h2⟩ := BeamcProofs.CertCheck.CaughtPos.term_at row.code row.hb
  have at_ : (X.code.blocks σ.currentModule)[σ.frame.point.pc]? = some r := by rw [md, row.pc]; exact h1
  obtain rfl : r = .control (.callApply (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry m)
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry fn)
      (us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry)) .tail) := by
    rw [row.term] at h2
    simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.termExt,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.term] using h2.symm
  refine pos.none_at_row at_ ?_ ?_ ?_ <;> intro h <;>
    first | (cases h; done) | (intro _ h; cases h; done) | (intro h; cases h; done)

/-! ## The walk at the call -/

section Here
variable {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs} {g c k0 i : Nat}
  {π : Nat → Nat} {p : CPath} {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {σt : MachEv.State World}
  {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {t : List (Nat × Nat)} {y : WState}
  {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
  {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64}
  {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}

/-- **The source's row at a dynamic apply's call** `cl`: a `TailCallApply` where the ops after the call are a tail
resolver's, a `CallApply` where the call handed its barrier back. -/
def ApplySrc (P : WProg World) (g : Nat) (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (σ1 : State World)
    (vm vf : FullVal) (vs : List FullVal) : Prop :=
  (TailRes (P.W g) cl ∧ ∃ b sb m fn us, ApplyRow (P.X g) σ1 b sb m fn us vm vf vs) ∨
    ((∃ op imm args roots ws, cl.r = .Ok (.Step (.Barrier op imm args roots) ws)) ∧
      ∃ b j sb dst m fn us, CallApplyRow (P.X g) σ1 b j sb dst m fn us vm vf vs) ∨
    ((∃ op imm args roots ws, cl.r = .Ok (.Step (.Barrier op imm args roots) ws)) ∧
      ∃ b j sb dst m fn bargs, vm = .atom m.val ∧ vf = .atom fn.val ∧
        BeamcProofs.CertCheck.BifVals.CallBifApplyRow (P.X g) σ1 b j sb dst m fn bargs vs)

/-- **Both sides at a dynamic apply's call** (SAME-REQUEST), `RtOutResolver.resolver_pair` with the module and the
function terms: the source is at its `TailCallApply` or its `CallApply`, its operands the call's words. -/
theorem apply_pair (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun) (G : MoveStat P g)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    {n : U32} (hop : cl.op = .CallRt .ApplyMfa n) (al8 : (σt.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false) :
    ∃ (a : SymStep) (op0 : U32) (imm0 : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32)
      (ro : alloc.vec.Vec opt_verify.seg.Loc) (a3 : U8) (k : U64) (σ1 : State World) (tr1 : Trace) (vm vf : FullVal)
      (vs : List FullVal),
      ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a ∧
      BarStep P g ci y.2.2.1.step.val cl a op0 imm0 xs ro ∧
      ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 ∧
      AtBarrier (P.X g).f (P.X g).base σ1 ∧ σ1.currentModule = (P.X g).m ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 ∧
      ApplySrc P g cl σ1 vm vf vs ∧
      (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
        ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term) ∧
      cl.pB.ri.args.val[3]? = some a3 ∧
      mach_verify.segprod.count_before (P.W g).mf cl.pos a3 = ok (some k) ∧ k.val ≤ 16 ∧
      FullRepr (heapView P.arch P.prog σt) (P.arch.arg σt.m 1) vm ∧
      FullRepr (heapView P.arch P.prog σt) (P.arch.arg σt.m 2) vf ∧
      ArgsRepr (heapView P.arch P.prog σt) ((List.range k.val).map fun j => xWord mabi σt j) vs := by
  have F := S.fn g hg
  have hs := H.hs
  have I := F.table.inv ci hs
  obtain ⟨eA, eP, -⟩ := S.shared g hg
  obtain ⟨-, a, ha⟩ := barrier_at H.iter
  obtain ⟨first, seenA, rc, rs, -⟩ := bar_at H
  obtain ⟨op0, a3, k, imm0, xs, ro, ar1, which, h3, hk3, hx, gr, hk, -, q0, r0, rets, arc, ard, hq0, hr0, hrets,
    hcc, hcr, gA⟩ := applyMfa_step I (F.table.noErr ci hs) H.call hop ha first
  have isA : IsApply op0 := which.imp And.left And.left
  obtain ⟨hopE, -, hres, nn⟩ := iter_args H.iter ha hk
  have hlen : args.val.length = k.val + 2 := by
    have h := (BeamcProofs.CertCheck.SameArgs.resolveAll_good R0 hres).1
    rw [deref_val] at h
    exact h.trans hx.count
  have pre := (F.grow i pi ci ar0 w0 y psT lits H.path.2.1 H.tgt).trans (iter_grow H.iter (good_of_event H.event)).1
  have hctx : pin.ctx = σt.proc.ctxAddr := by
    obtain ⟨_, _, _, -, -, ⟨h, -⟩, -⟩ := id H.body
    exact h
  obtain ⟨σ1, tr1, run, -, -, md, stop, safe, arms⟩ :=
    bar_pair R0 CutStepGlue.gcGrows H.path.2.1 H.tgt H.hpc hs H.iter H.event
      (by
        rw [hopE]
        rcases which with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;>
          simp only [BeamcProofs.CertCheck.BarrierRow.IsArith, mach_verify.segprod.B_TAIL_APPLY,
            mach_verify.segprod.B_CALL_APPLY, mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB] <;>
          decide)
      (by
        rw [hopE]
        rcases which with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;>
          simp only [mach_verify.segprod.B_TAIL_APPLY, mach_verify.segprod.B_CALL_APPLY,
            mach_verify.segprod.B_MUL] <;>
          decide)
      (by
        rw [hopE]
        rcases which with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;>
          simp only [mach_verify.segprod.B_TAIL_APPLY, mach_verify.segprod.B_CALL_APPLY,
            mach_verify.segprod.B_CALL_DIRECT] <;>
          decide) H.body seenA H.facts
      H.noNew F.call.lk F.call.lf F.call.stat F.call.small F.edge.wf F.edge.heap (by rw [eA]; exact al8) (by rw [eA]; exact hnc) hres nn
      (argWord := applyWord P.arch mabi σt)
      (fun coh e1 e2 => apply_words S.call.xr S.call.hoff hx (F.args ci _ cl H.call) hres nn H.facts.1 (gr.1.trans pre)
        (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr F.room) H.facts.2.2.2.1 coh (e1.trans hctx)
        ⟨rc.trans e1.symm, by rw [rs, e2]⟩)
  obtain ⟨vm, vf, vs, src, resTy, repr⟩ : ∃ vm vf vs, ApplySrc P g cl σ1 vm vf vs ∧
      (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
        ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term) ∧
      ArgsRepr (heapView (P.X g).arch (P.X g).prog σt) ((List.range args.val.length).map (applyWord P.arch mabi σt))
        (vm :: vf :: vs) := by
    rcases arms with ⟨b, n, sb, ins, key, r, hbop, -, -, -, resTy, reads⟩ | ⟨e, -⟩ |
      ⟨e, -, own, b, sb, m, fn, us, vm, vf, vs, aRow, repr⟩ | ⟨e, -⟩ |
      ⟨e, -, b, n, sb, dst, m, fn, bargs, vs, hlen_b, cRow, resTy, repr, rm0, rf0⟩
    · rcases which with ⟨e, -⟩ | ⟨e, ws, hr⟩
      · exact absurd (hbop.symm.trans (hopE.trans (e.trans tailApply_code))) (barrier_key_ne_tail r.hkey)
      · obtain ⟨dst, m, fn, us, vm, vf, vs, cRow, rfl, -, mem, ty, rd⟩ :=
          r.callApply (hbop.symm.trans (hopE.trans (e.trans callApply_code))) F.edge.wf md
            (BeamcProofs.SsaSym.Ext.safeFrom_now safe)
        exact ⟨vm, vf, vs, .inr (.inl ⟨⟨_, _, _, _, _, hr⟩, b, n, sb, dst, m, fn, us, cRow⟩),
          resTy (by intro _ _ _ h; cases h) (T := .Term) (fun d hd => by
            obtain rfl : d = dst := by simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hd
            exact cRow.ty)
            (F.fwd ci hs) _ H.path.2.2.1 H.facts2.2.2.1,
          reads.2.1 _ (by intro _ _ _; nofun) mem ty rd⟩
    · exact absurd (hopE.symm.trans e) isA.ne_bif
    · rcases which with ⟨-, hT⟩ | ⟨e', -⟩
      · exact ⟨vm, vf, vs, .inl ⟨hT, b, sb, m, fn, us, aRow⟩, fun bar hbar q hq u hu =>
          absurd hu (own (F.fwd ci hs) _ H.path.2.2.1 H.facts2.2.2.1 bar hbar q hq u), repr⟩
      · refine absurd (e'.symm.trans (hopE.symm.trans e)) ?_
        unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_TAIL_APPLY
        decide
    · exfalso
      rcases isA with h | h <;> rw [hopE, h] at e <;>
        first
        | exact absurd e (by unfold mach_verify.segprod.B_TAIL_APPLY certcheck_mach.path_check.B_TAIL_FUN; decide)
        | exact absurd e (by unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_TAIL_FUN; decide)
    · rcases which with ⟨e', -⟩ | ⟨-, ws, hr⟩
      · refine absurd (e'.symm.trans (hopE.symm.trans e)) ?_
        unfold mach_verify.segprod.B_TAIL_APPLY certcheck_mach.path_check.B_CALL_APPLY
        decide
      · refine ⟨.atom m.val, .atom fn.val, vs,
          .inr (.inr ⟨⟨_, _, _, _, _, hr⟩, b, n, sb, dst, m, fn, bargs, rfl, rfl, cRow⟩),
          resTy (F.fwd ci hs) _ H.path.2.2.1 H.facts2.2.2.1, ?_⟩
        rw [hlen_b]
        have hrange : (List.range (bargs.val.length + 2)).map (applyWord P.arch mabi σt) =
            applyWord P.arch mabi σt 0 :: applyWord P.arch mabi σt 1 ::
              (List.range bargs.val.length).map (fun j => applyWord P.arch mabi σt (2 + j)) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map,
              List.range_succ_eq_map, List.map_cons, List.map_map]
          simp only [Function.comp_def, Nat.zero_add, Nat.reduceAdd, List.map_map]
          congr 2; apply List.map_congr_left; intro j _; congr 1; omega
        rw [hrange]
        exact .cons rm0 (.cons rf0 repr)
  rw [hlen, eA, eP] at repr
  obtain ⟨rm, rf, rv⟩ := applyWord_split repr
  have noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ ro.val := by
    have h := BeamcProofs.CertCheck.SegprodGcInline.roots_ok_noNone
      (step_tree_roots (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps (G.chk ci hs) _ a ha).2 hk)
    rwa [deref_val] at h
  obtain ⟨r1, hr1, er1, -⟩ := F.rets ci _ cl H.call
  obtain rfl : r0 = r1 := Option.some.inj (hr0.symm.trans hr1)
  have col : certcheck_mach.barrier_collects op0 = ok true := by
    rcases isA with rfl | rfl
    · exact collects_tailApply
    · exact collects_callApply
  refine ⟨a, op0, imm0, xs, ro, a3, k, σ1, tr1, vm, vf, vs, ha,
    ⟨hk, col,
      .inl (by rcases isA with rfl | rfl <;>
        (simp only [mach_verify.segprod.B_TAIL_APPLY, mach_verify.segprod.B_CALL_APPLY, certcheck_mach.path_check.B_PRIM]; decide)),
      ⟨q0, rets, ar1, arc, ard, hq0, hcc, hcr, gA⟩, noNone, UScalar.cast .U32 r0, ?_, ?_⟩, run, stop, md, safe,
    src, resTy, h3, hk3, hx.le, rm, rf, rv⟩
  · exact (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)).trans er1
  · have h := BeamcProofs.CertCheck.BarRetReg.callClobbers_onlyRets hcc
    rwa [hrets] at h

end Here

/-! ## The call -/

section Call
variable {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

/-- **Both sides at a dynamic apply's call**, the machine there in `s` and the source at its row in `σ1`: the module
`vm`, the function `vf` and the arguments `vs` that the source's row reads are what the call's words represent, as many
as the count it passes. -/
structure ApplyAt (P : WProg World) (dep : Nat → Nat → Bool) (g : Nat)
    (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (s : MachEv.State World) (σ1 : State World) (vm vf : FullVal)
    (vs : List FullVal) : Prop where
  here : RunHere P dep s
  mod : FullRepr (heapView P.arch P.prog s) (P.arch.arg s.m 1) vm
  func : FullRepr (heapView P.arch P.prog s) (P.arch.arg s.m 2) vf
  args : ArgsRepr (heapView P.arch P.prog s) ((List.range vs.length).map fun j => xWord abiReal s j) vs
  arity : (P.arch.arg s.m 3).toNat = vs.length
  le : vs.length ≤ 16
  md : σ1.currentModule = (P.X g).m
  safe : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1
  ahead : Ahead P.runtime P.arch P.prog σ1 s
  src : ApplySrc P g cl σ1 vm vf vs

namespace ApplyAt
variable {dep : Nat → Nat → Bool} {g : Nat} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {s : MachEv.State World}
  {σ1 : State World} {vm vf : FullVal} {vs : List FullVal}

theorem small (h : ApplyAt P dep g cl s σ1 vm vf vs) : vs.length < abiReal.xMax := by
  have := h.le
  have e : abiReal.xMax = 256 := by simp [abiReal]
  omega

/-- **A resolver that did not answer `0`** at a dynamic apply of two atoms: of what their call unwraps to, it ran the
builtin, or it answered the x-entry of the function the source enters (`EntersFn`): an export, or a local fun's code. -/
theorem answer {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (X : ApplyAt P dep g cl s σ1 vm vf vs)
    (AL : ApplyLink P exportOf) {s' : MachEv.State World} {tr : Trace} {w₁ : World}
    (h : MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (.applyMfa .terms exportOf) s tr w₁ s')
    (value : s'.m.regs P.arch.retReg ≠ 0) :
    ∃ m₀ f₀, vm = .atom m₀ ∧ vf = .atom f₀ ∧
      ((∃ a f xs evs c, unwrapApply P.runtime m₀ f₀ vs = .call a f xs evs c ∧
          F0Builtin (P.prog.atomName a) (P.prog.atomName f) xs.length ∧ s'.m.regs P.arch.retReg = P.prog.xret ∧
          ∃ argWord v, BifBack P.arch P.prog P.runtime s s' tr w₁ argWord (ctxWord abiReal s' (.xReg 0)) a f xs.length
            xs v) ∨
        (tr = [] ∧ w₁ = s.proc.world ∧ ∃ h ys, EntersFn P (unwrapApply P.runtime m₀ f₀ vs) s' h ys)) := by
  obtain ⟨m₀, f₀, rfl, rfl, ans⟩ := terms_answer h X.mod X.func X.arity X.small X.args value
  refine ⟨m₀, f₀, rfl, rfl, ?_⟩
  rw [AL.unwraps]
  rcases ans with ans | ⟨htr, hw, ⟨a, f, xs, evs, c, hu, adm, hex, words⟩ |
    ⟨m, index, caps, xs, evs, c, hu, shown, fn, hm, hi, at_, words⟩⟩
  · exact .inl ans
  · obtain ⟨h1, lt, at_, hmX, hexp, plen, terms⟩ := AL.function a f _ _ adm hex
    refine .inr ⟨htr, hw, h1, xs, lt, at_, plen, terms, words, fun σ mode => ?_⟩
    rw [hu, ← hmX]
    exact run_function hexp σ mode
  · obtain ⟨code, hlam⟩ := lambda_of_shown shown
    obtain ⟨lt, hmX, hfun, plen, terms⟩ := (AL.lambda _ _ _ _ _ hlam).2 _ fn at_ hm hi
    refine .inr ⟨htr, hw, fn, xs ++ caps, lt, at_, by rw [List.length_append]; exact plen, terms, words,
      fun σ mode => ?_⟩
    rw [hu, ← hmX]
    exact run_local hfun σ mode

end ApplyAt

/-- What the row of `ApplyMfa` did. -/
theorem terms_holds {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (K : Keys P unpack exportOf) {s s1 : MachEv.State World} {tr : Trace}
    (h : MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row (.rt .ApplyMfa)) s tr s1) :
    ∃ w₁, MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (.applyMfa .terms exportOf) s tr w₁ s1 := by
  unfold MachEv.RowSat at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, h, -⟩ := h
  rw [K.terms] at h
  exact ⟨w₁, h⟩

/-- **A dynamic apply that raised** (`RtcallClause.ResolverSite`): the resolver at `s` answered `0`, and the source's
step, whatever it does with an answer (`mode`), ends its run with the same exception. -/
theorem apply_raised_site (S : ProgStat P abiReal row sigs) {g : Nat} (hg : g < P.nfun) {names : List String}
    {pid : EntityId} (BL : BifLink P names pid) {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (K : Keys P unpack exportOf) (AL : ApplyLink P exportOf)
    {dep : Nat → Nat → Bool} {ci : Usize} {j : Nat} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hC : (P.W g).C ci j = some cl) {n : U32} (hcop : cl.op = .CallRt .ApplyMfa n) {s s' : MachEv.State World}
    (hpid : s.proc.pid = pid)
    (fs : s.func = g) (ps : s.m.pc = cl.pos.val) (quiet : s.proc.pendingExit = none)
    (callers : ∀ fr ∈ s.frames, (∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp) ∨ LocalCheck P fr.func (fr.retOp - 1))
    (atR : AtResolver P s) {σ1 : State World} {vm vf : FullVal} {vs : List FullVal}
    (X : ApplyAt P dep g cl s σ1 vm vf vs)
    (notSync : ∀ m₀ f₀ a f xs evs c, vm = .atom m₀ → vf = .atom f₀ →
      unwrapApplyBy P.prog.isApply m₀ f₀ vs = .call a f xs evs c →
      (P.prog.atomName a, P.prog.atomName f, xs.length) ∉ f0SyncOnly)
    {mode : CallMode} (src : ApplyStep (P.X g) σ1 vm vf vs mode)
    (hn : StackLand P.code σ1) (hcal : P.tbl.calleeAt P.prog s.func s.m.pc = some (.rt .ApplyMfa)) {tr : Trace}
    (sat : MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row (.rt .ApplyMfa)) s tr s')
    (hz : s'.m.regs P.arch.retReg = 0) : ResolverSite P abiReal s σ1 := by
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  obtain ⟨w₁, hh⟩ := terms_holds K sat
  refine ⟨atR, ?_, RetSiteOf.not_stepAt_resolver (by rw [fs]; exact (S.fn g hg).table) S.uniq atR, fun cal h => ?_⟩
  · obtain ⟨ops, pcs, h1, h2, h3, h4, h5, h6⟩ := AL.code g hg _ _ cl hC n hcop
    exact ⟨ops, pcs, ⟨h1, by rw [fs]; exact h2, by rw [fs]; exact h3, by rw [ps]; exact h4, quiet, callers⟩, h5,
      by rw [ps]; exact h6⟩
  obtain rfl : cal = .rt .ApplyMfa := Option.some.inj (h.symm.trans hcal)
  have zero := fun (m₀ f₀ : Nat) (ea : vm = .atom m₀) (ef : vf = .atom f₀) =>
    terms_zero hh (ea ▸ X.mod) (ef ▸ X.func) X.arity X.small X.args BL.xret0 AL.nonzero AL.code0 hz
  have eU : ∀ m f, unwrapApply (P.X g).runtime m f vs = unwrapApplyBy P.prog.isApply m f vs := fun m f => by
    rw [e4]
    exact AL.unwraps m f vs
  have shown := fun (m₀ f₀ : Nat) => unwrapped_shown P.prog.isApply m₀ f₀ (shown_of_args X.args)
  refine rowRaises_terms K.terms X.mod X.func X.arity X.small X.args (fun bad => ?_) ?_ ?_ ?_ ?_
  · obtain ⟨trs, pr, t1, pk', t2⟩ := apply_badarg src hn.frame bad
    rw [e4, e5] at t2
    exact ⟨trs, _, t1, t2⟩
  · -- a builtin raised
    rintro m₀ f₀ rfl rfl a f xs evs c hu adm outcome w₂ tr' hst
    obtain ⟨e, hstep⟩ := (zero m₀ f₀ rfl rfl).1 _ _ _ _ _ hu adm
    have same3 := hstep.symm.trans hst
    have ho : BifOutcome.raised e = outcome := congrArg (fun q => q.1) same3
    have hev : tr = tr' := congrArg (fun q => q.2.2) same3
    have sh := shown m₀ f₀
    rw [hu] at sh
    obtain ⟨argWord, same⟩ := words_of_shown sh
    have admC : F0Commutes (P.prog.atomName a) (P.prog.atomName f) xs.length :=
      ⟨adm, notSync m₀ f₀ a f xs evs c rfl rfl hu⟩
    obtain ⟨-, buX, flX, ahX, modX, hmod, sameX⟩ :=
      own_ctx S hg BL hpid (s := s) X.md (fs.trans eF.symm) X.ahead admC rfl same
    obtain ⟨-, msgs, apart, -⟩ := ahX
    have hstX : (P.X g).runtime.bifStep s.proc.world σ1.currentModule a f xs = (.raised e, w₁, tr) := by
      rw [e4, ← hmod]
      exact hstep
    have o := flX.1.builtin σ1.currentModule a f _ flX.2 apart
    have trX := (P.X g).runtime.bifStep_trace_of_outcome o
    rw [hstX] at o trX
    obtain ⟨trs, pr, t1, t2, -⟩ := apply_raised_from src hn.frame ((eU _ _).trans hu) buX
      (BeamcProofs.Sim.F0.argsRepr_no_ctx sameX) (e := e) o.symm
    rw [e4, e5] at t2
    exact ⟨e, trs, _, ho.symm, (t1.trans (congrArg eraseInternalEvents trX.symm)).trans (by rw [hev]), t2⟩
  · -- a name the image does not have
    rintro m₀ f₀ rfl rfl a f xs evs c hu adm
    obtain ⟨none, notFirst⟩ := (zero m₀ f₀ rfl rfl).2.1 _ _ _ _ _ hu adm
    obtain ⟨trs, pr, t1, -, t2⟩ := apply_ends_from src hn.frame (e := ⟨.error, .atom atomUndef, .nil⟩) fun s => by
      rw [eU, hu]
      exact run_undefined (by rw [e5]; exact AL.missing a f _ adm none notFirst) s mode
    rw [e4, e5] at t2
    exact ⟨none, trs, _, t1, t2⟩
  · -- a local fun: the image's own has few parameters, so its arity is another one
    rintro m₀ f₀ rfl rfl fv m index n caps xs evs c hu
    have ne : n ≠ xs.length := by
      intro hn
      have big := (zero m₀ f₀ rfl rfl).2.2 _ _ _ _ _ _ _ _ hu hn
      have sh := shown m₀ f₀
      rw [hu] at sh
      obtain ⟨e, sh, -⟩ := sh
      rw [e] at sh
      obtain ⟨code, hlam⟩ := lambda_of_shown sh
      have few := (AL.lambda _ _ _ _ _ hlam).1
      have e256 : abiReal.xMax = 256 := by simp [abiReal]
      omega
    obtain ⟨trs, pr, t1, -, t2⟩ := apply_ends_from src hn.frame
      (e := ⟨.error, .tuple [.atom atomBadarity, .tuple [fv, xs.foldr FullVal.cons .nil]], .nil⟩) fun s => by
      rw [eU, hu]
      exact run_badarity ne s mode
    rw [e4, e5] at t2
    exact ⟨ne, trs, _, t1, t2⟩
  · -- the unwrapping failed
    rintro m₀ f₀ rfl rfl e evs c hu
    obtain ⟨trs, pr, t1, -, t2⟩ := apply_ends_from src hn.frame (e := e) fun s => by
      rw [eU, hu]
      rfl
    rw [e4, e5] at t2
    exact ⟨trs, _, t1, t2⟩

/-- **`apply_raised_site` after an explicit `SyncStep`** (`Wall 1 A2`, `f0SyncOnly` path): runs from `σsync`
standing at `s.proc.world` without `FetchApart` or `f0Adm`. -/
theorem apply_raised_site_sync (S : ProgStat P abiReal row sigs) {g : Nat} (hg : g < P.nfun) {names : List String}
    {pid : EntityId} (BL : BifLink P names pid) {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (K : Keys P unpack exportOf) (AL : ApplyLink P exportOf)
    {dep : Nat → Nat → Bool} {ci : Usize} {j : Nat} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hC : (P.W g).C ci j = some cl) {n : U32} (hcop : cl.op = .CallRt .ApplyMfa n) {s s' : MachEv.State World}
    (hpid : s.proc.pid = pid)
    (fs : s.func = g) (ps : s.m.pc = cl.pos.val) (quiet : s.proc.pendingExit = none)
    (callers : ∀ fr ∈ s.frames, (∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp) ∨ LocalCheck P fr.func (fr.retOp - 1))
    (atR : AtResolver P s) {σ1 σsync : State World} {vm vf : FullVal} {vs : List FullVal}
    (X : ApplyAt P dep g cl s σ1 vm vf vs)
    {m₀ f₀ a₀ f₀' : Nat} {xs₀ : List FullVal} {evs₀ : Trace} {c₀ : Nat}
    (hm0 : vm = .atom m₀) (hf0 : vf = .atom f₀)
    (hu0 : unwrapApplyBy P.prog.isApply m₀ f₀ vs = .call a₀ f₀' xs₀ evs₀ c₀)
    (adm0 : F0Builtin (P.prog.atomName a₀) (P.prog.atomName f₀') xs₀.length)
    (sameWorld : σsync.process.world = s.proc.world) (sameMod : σsync.currentModule = σ1.currentModule)
    {mode : CallMode} (src : ApplyStep (P.X g) σsync vm vf vs mode)
    (hn : StackLand P.code σsync) (hcal : P.tbl.calleeAt P.prog s.func s.m.pc = some (.rt .ApplyMfa)) {tr : Trace}
    (sat : MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row (.rt .ApplyMfa)) s tr s')
    (hz : s'.m.regs P.arch.retReg = 0) : ResolverSite P abiReal s σsync := by
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  obtain ⟨w₁, hh⟩ := terms_holds K sat
  refine ⟨atR, ?_, RetSiteOf.not_stepAt_resolver (by rw [fs]; exact (S.fn g hg).table) S.uniq atR, fun cal h => ?_⟩
  · obtain ⟨ops, pcs, h1, h2, h3, h4, h5, h6⟩ := AL.code g hg _ _ cl hC n hcop
    exact ⟨ops, pcs, ⟨h1, by rw [fs]; exact h2, by rw [fs]; exact h3, by rw [ps]; exact h4, quiet, callers⟩, h5,
      by rw [ps]; exact h6⟩
  obtain rfl : cal = .rt .ApplyMfa := Option.some.inj (h.symm.trans hcal)
  have zero := fun (m₀' f₀' : Nat) (ea : vm = .atom m₀') (ef : vf = .atom f₀') =>
    terms_zero hh (ea ▸ X.mod) (ef ▸ X.func) X.arity X.small X.args BL.xret0 AL.nonzero AL.code0 hz
  have eU : ∀ m f, unwrapApply (P.X g).runtime m f vs = unwrapApplyBy P.prog.isApply m f vs := fun m f => by
    rw [e4]
    exact AL.unwraps m f vs
  have shown := unwrapped_shown P.prog.isApply m₀ f₀ (shown_of_args X.args)
  refine rowRaises_terms K.terms X.mod X.func X.arity X.small X.args (fun bad => absurd ⟨hm0, hf0⟩ (bad m₀ f₀)) ?_ ?_ ?_ ?_
  · rintro m₀' f₀' ea ef a f xs evs c hu adm outcome w₂ tr' hst
    cases hm0.symm.trans ea
    cases hf0.symm.trans ef
    rw [hu0] at hu; cases hu
    obtain ⟨e, hstep⟩ := (zero m₀ f₀ hm0 hf0).1 _ _ _ _ _ hu0 adm
    have same3 := hstep.symm.trans hst
    have ho : BifOutcome.raised e = outcome := congrArg (fun q => q.1) same3
    have hev : tr = tr' := congrArg (fun q => q.2.2) same3
    rw [hu0] at shown
    obtain ⟨argWord, same⟩ := words_of_shown shown
    obtain ⟨-, buX, -, -, modX, hmod, sameX⟩ :=
      own_ctx_base S hg BL hpid (s := s) X.md (fs.trans eF.symm) X.ahead adm0 rfl same
    have o : ((P.X g).runtime.bifStep σsync.process.world σsync.currentModule a₀ f₀' xs₀).1 = .raised e := by
      rw [sameWorld, sameMod, ← hmod, e4, hstep]
    have src' : ApplyStep (P.X g) σsync (.atom m₀) (.atom f₀) vs mode := by rwa [← hm0, ← hf0]
    obtain ⟨trs, pr, t1, t2, -⟩ := apply_raised_from src' hn.frame ((eU _ _).trans hu0) buX
      (BeamcProofs.Sim.F0.argsRepr_no_ctx sameX) (e := e) o
    rw [e4, e5] at t2
    have htr_eq : ((P.X g).runtime.bifStep σsync.process.world σsync.currentModule a₀ f₀' xs₀).2.2 = tr := by
      rw [sameWorld, sameMod, ← hmod, e4, hstep]
    exact ⟨e, trs, _, ho.symm, (t1.trans (congrArg eraseInternalEvents htr_eq)).trans (by rw [hev]), t2⟩
  · rintro m₀' f₀' ea ef a f xs evs c hu nadm
    cases hm0.symm.trans ea
    cases hf0.symm.trans ef
    rw [hu0] at hu; cases hu
    exact absurd adm0 nadm
  · rintro m₀' f₀' ea ef _ _ _ _ _ _ _ _ hu
    cases hm0.symm.trans ea
    cases hf0.symm.trans ef
    rw [hu0] at hu; cases hu
  · rintro m₀' f₀' ea ef _ _ _ hu
    cases hm0.symm.trans ea
    cases hf0.symm.trans ef
    rw [hu0] at hu; cases hu

/-- **Both sides at a dynamic apply's call of the run** (`ApplyAt`), whatever the resolver answers. -/
theorem apply_at (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) {g : Nat} (hg : g < P.nfun)
    (G : MoveStat P g) {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool}
    (cs : CodeStatic P.prog P.tbl dep fl) {f0 : Nat} (init : MachEv.Init P.arch abiReal P.prog f0 (R.T.st 0))
    (here : ∀ m, InLen R.T.len m → (R.T.st m).outcome = .running → RunHere P dep (R.T.st m))
    {c k0 i : Nat} {k k' : Nat × Nat} {ev : List (semM P abiReal).Ev} (hop : R.T.hop R.B R.E k ev k')
    (trav : R.Trav g c k0 i k) {π : Nat → Nat} {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall)
    {ks : List (Kont World)} (stack : StackR P abiReal R row ks σs (R.T.st k.1)) {ci : Usize} {y : WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {σ1 : State World} {tr1 : Trace}
    (A : RtAt P g pin (R.T.st k.1) ci y cl) (he : k.2 = R.E k.1)
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch))
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) (pk : ProcKeep σs σ1) {n : U32}
    (hcop : cl.op = .CallRt .ApplyMfa n) :
    ∃ vm vf vs, ApplyAt P dep g cl (movePc (R.T.st k.1) cl.pos.val) σ1 vm vf vs := by
  have F := S.fn g hg
  have fk : (R.T.st k.1).func = g := A.pos.1.trans (S.shared g hg).2.2.2.2.2
  obtain ⟨hlt, hin', hB, -⟩ := macro_at r hop he
  have hin : InLen R.T.len k.1 := hin'.le (Nat.le_of_lt hlt)
  have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  obtain ⟨d, ab⟩ := A.absorb F.table
  obtain ⟨j, -, hjk, hsj, -⟩ := OpenTgtOf.to_call (τ := trajOf R) r.frames r.pc S.thunk F.table
    (cutLabels_of (S.facts g hg) F.entry) hlt hin' hB br fk ab (fun _ h => by rw [hcop] at h; cases h)
    (fun _ h => by rw [hcop] at h; cases h)
  have hsj : R.T.st j = movePc (R.T.st k.1) cl.pos.val := hsj
  have hinj : InLen R.T.len j := hin'.le (Nat.le_of_lt hjk)
  have hereS : RunHere P dep (movePc (R.T.st k.1) cl.pos.val) := by
    have h := here j hinj (by rw [hsj]; exact stack.1.1)
    rwa [hsj] at h
  have hm := r.mem k.1 hin
  have al8 := hm.al8
  have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → (R.T.st k.1).proc.ctxAddrs y = false := fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, H⟩ := bar_here S hg hp hx hl hk hI A ra
  obtain ⟨_, _, _, _, _, a3, nr, σ1', tr1', vm, vf, vs, -, -, run', stop', md, safe, src, -, h3, hk3, h16, rm,
    rf, same⟩ := apply_pair R0 S hg G H hcop al8 hnc
  obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
  rw [eσ] at md safe src
  have len : nr.val = vs.length := by
    have h := List.Forall₂.length_eq same
    simpa using h
  rw [len] at same h16
  refine ⟨vm, vf, vs, hereS, rm, rf, same, ?_, h16, md, safe,
    stack.2.2.1.keep pk.world pk.mailbox pk.pid rfl rfl rfl (BeamcProofs.CertCheck.CutWalk.viewLe_refl _), src⟩
  have h := arity_at (τ := trajOf R) (n := j) init hinj (by show (R.T.st j).outcome = _; rw [hsj]; exact stack.1.1)
    (by show (R.T.st j).func = _; rw [hsj]; exact fk) (S.facts g hg).code (c := cl)
    (congrArg (fun s => s.m.pc) hsj) hcop (F.args _ _ cl A.call) (fun cal h => cs.run.noPoll _ _ _ h) h3 hk3
  have h : P.arch.arg (R.T.st j).m 3 = nr.bv := h
  rw [hsj] at h
  rw [h, ← len]
  rfl

set_option maxHeartbeats 1000000 in
/-- **What a dynamic tail apply's call did** (`StepFacts.out` there): the resolver ran a builtin or found a function,
the source owing its step, or it raised, the source raising the same. -/
theorem out_tailApply (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
    (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) (epo : EpochOpens R)
    (pwo : RetsOpen R) {names : List String} {pid : EntityId}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (BL : BifLink P names pid) (BSync : BifSync P names pid drainPrefix)
    (hpid : ∀ m, InLen R.T.len m → (R.T.st m).proc.pid = pid) {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (K : Keys P unpack exportOf) (AL : ApplyLink P exportOf)
    {f0 : Nat} (init : MachEv.Init P.arch abiReal P.prog f0 (R.T.st 0))
    (here : ∀ m, InLen R.T.len m → (R.T.st m).outcome = .running → RunHere P dep (R.T.st m))
    (callers : ∀ m pc cal, InLen R.T.len m → P.tbl.calleeAt P.prog (R.T.st m).func pc = some cal →
      ¬ CallChecks.Quiet cal → ∀ fr ∈ (R.T.st m).frames, (∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧
        RetSite P fr.func fr.retOp) ∨ LocalCheck P fr.func (fr.retOp - 1))
    {c k0 i : Nat} {k k' : Nat × Nat} {ev : List (semM P abiReal).Ev} (hop : R.T.hop R.B R.E k ev k')
    (trav : R.Trav g c k0 i k) {π : Nat → Nat} (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k)
    {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall)
    (arm : OnArm (P.X g) eC pin c π i p (R.T.st k.1)) {ks : List (Kont World)}
    (stack : StackR P abiReal R row ks σs (R.T.st k.1)) (entC : EntryCsr P abiReal eC ks (R.T.st k.1))
    (pend : Pend P R ks k.1) {ci : Usize} {y : WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {σ1 : State World} {tr1 : Trace}
    (A : RtAt P g pin (R.T.st k.1) ci y cl) (he : k.2 = R.E k.1)
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch))
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) (pk : ProcKeep σs σ1)
    (safeSync : ∀ pending w',
      isSyncCallSite (P.X g).code σ1 →
      SyncStep (P.X g).runtime σ1.process.pid (P.X g).prog.f0Adm drainPrefix σ1.process.world pending w' →
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code)
        { σ1 with process := { σ1.process with
            world := w'
            mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } })
    {n : U32}
    (hcop : cl.op = .CallRt .ApplyMfa n) (hT : TailRes (P.W g) cl) :
    RtOutCut P abiReal R drainPrefix (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
      (movePc (R.T.st k.1) cl.pos.val) := by
  have F := S.fn g hg
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  have e0 : P.arch.retReg = 0 := by rw [x86]; rfl
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  have ft : (movePc (R.T.st k.1) cl.pos.val).func = g := fk
  obtain ⟨hlt, hin', hB, nB⟩ := macro_at r hop he
  have hin : InLen R.T.len k.1 := hin'.le (Nat.le_of_lt hlt)
  have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  obtain ⟨hs, -⟩ := id A.bar
  -- the row
  obtain ⟨coll, next⟩ : (P.tbl.row (.rt .ApplyMfa)).collects = true ∧ (P.tbl.row (.rt .ApplyMfa)).resumes = .next := by
    obtain ⟨thunkOf, unpack', exportOf', htbl⟩ := S.tbl
    rw [htbl]
    exact ⟨rfl, rfl⟩
  have opP : ∀ q, P.prog.opAt g q = (P.W g).mf.ops.val[q]? := by
    intro q
    simp [MachEv.Prog.opAt, F.table.code]
  have hopP : P.prog.opAt g cl.pos.val = some (.CallRt .ApplyMfa n) := by
    rw [opP]
    exact cl.atOp.trans (congrArg some hcop)
  have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.rt .ApplyMfa) := by
    simp [MachEv.AbiTable.calleeAt, hopP]
  -- the machine at the call: it gets there whatever the resolver does
  obtain ⟨d, ab⟩ := A.absorb F.table
  obtain ⟨j, hkj, hjk, hsj, -⟩ := OpenTgtOf.to_call (τ := trajOf R) r.frames r.pc S.thunk F.table
    (cutLabels_of (S.facts g hg) F.entry) hlt hin' hB br fk ab (fun _ h => by rw [hcop] at h; cases h)
    (fun _ h => by rw [hcop] at h; cases h)
  have hsj : R.T.st j = movePc (R.T.st k.1) cl.pos.val := hsj
  have hinj : InLen R.T.len j := hin'.le (Nat.le_of_lt hjk)
  have hereS : RunHere P dep (movePc (R.T.st k.1) cl.pos.val) := by
    have h := here j hinj (by rw [hsj]; exact stack.1.1)
    rwa [hsj] at h
  -- both sides at the call
  obtain ⟨vm, vf, vs, X⟩ := apply_at R0 S r hg G cs init here hop trav hI hp hx hl hk stack A he ra run stop pk hcop
  obtain ⟨b, sb, m, fn, xs, aRow⟩ : ∃ b sb m fn us, ApplyRow (P.X g) σ1 b sb m fn us vm vf vs := by
    rcases X.src with ⟨-, h⟩ | ⟨⟨_, _, _, _, _, h⟩, -⟩ | ⟨⟨_, _, _, _, _, h⟩, -⟩
    · exact h
    · rw [hT.1] at h
      cases h
    · rw [hT.1] at h
      cases h
  have hereS := X.here
  have md := X.md
  have hm := r.mem k.1 hin
  have al8 := hm.al8
  have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → (R.T.st k.1).proc.ctxAddrs y = false := fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)
  obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0, args0, H⟩ :=
    bar_here S hg hp hx hl hk hI A ra
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ha, BS, -, -, -, -, -, -, -, -, -, -, -, -⟩ := apply_pair R0 S hg G H hcop al8 hnc
  have free : σ1.frame.caught = none := free_apply aRow md (by
    rw [e5]
    exact pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk)
  have up : dep g cl.pos.val = true := by
    obtain ⟨-, -, l, n2, -, -, o3, -⟩ := id hT
    exact cs.run.callRt g _ _ _ hopP (cs.run.up _ _ (cs.run.depth.exit _ _ _ ((opP _).trans o3)).1)
  -- the homes
  have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
    obtain ⟨_, _, _, _, _, -, -, hcr, -⟩ := BS.clob
    have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BS.noNone
      fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
    rw [x86] at fr
    exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H ha BS.kind BS.col fr
  -- split on whether the resolved call is a `f0SyncOnly` builtin
  by_cases hsync : ∃ m₀ f₀ a f xs evs c, vm = .atom m₀ ∧ vf = .atom f₀ ∧
      unwrapApplyBy P.prog.isApply m₀ f₀ vs = .call a f xs evs c ∧
      (P.prog.atomName a, P.prog.atomName f, xs.length) ∈ f0SyncOnly
  · -- sync path (`f0SyncOnly`): emit explicit silent `SyncStep` to catch up `σ1` to `s.proc.world`
    obtain ⟨m₀, f₀, a₀, f₀', xs₀, evs₀, c₀, hm0, hf0, hu0, hmem⟩ := hsync
    have adm0 : F0Builtin (P.prog.atomName a₀) (P.prog.atomName f₀') xs₀.length := by
      unfold f0SyncOnly at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        (rw [h1, h2, h3]; unfold F0Builtin; decide)
    have hsyncX : (P.X g).runtime.Sync (movePc (R.T.st k.1) cl.pos.val).proc.pid (P.X g).prog.f0Adm drainPrefix := by
      rw [e4, eP, hpid k.1 hin, MachEv.Prog.f0Adm_eq_link BL.atoms]
      exact BSync.sync
    obtain ⟨pending, hsyncStep, -, -, -, mboxSync, samePid, sameWorld⟩ := sync_state_of_ahead hsyncX (by rw [e4, eP]; exact X.ahead)
    set σsync : State World :=
      { σ1 with process := { σ1.process with
          world := (movePc (R.T.st k.1) cl.pos.val).proc.world
          mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } }
    have hpid1 : σ1.process.pid = (movePc (R.T.st k.1) cl.pos.val).proc.pid := X.ahead.pid
    have atSync1' : isSyncCallSite (P.X g).code σ1 := by
      obtain ⟨blk', rws, hb', hbe, hcode⟩ := aRow.code
      rw [aRow.hb] at hb'; cases hb'
      obtain ⟨hlen, -, hback⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
      have hlt : rws.length - 1 < rws.length := by omega
      have hrw : rws[rws.length - 1]? = some (rws[rws.length - 1]'hlt) := List.getElem?_eq_getElem hlt
      rcases hback _ _ hrw with ⟨i, hi, _⟩ | ⟨heq, lowered⟩
      · exact absurd hi (by rw [List.getElem?_eq_none (by omega)]; simp)
      · rw [aRow.term] at lowered
        have hat := hcode _ _ hrw
        unfold isSyncCallSite; rw [X.md, aRow.pc, ← heq, hat]
        unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt at lowered
        simp only [Option.some.injEq] at lowered
        rw [← lowered]; trivial
    have safeS : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σsync :=
      safeSync pending (movePc (R.T.st k.1) cl.pos.val).proc.world atSync1' (hpid1 ▸ hsyncStep)
    have hsyncP : SyncStep P.runtime σ1.process.pid P.prog.f0Adm drainPrefix σ1.process.world pending
        (movePc (R.T.st k.1) cl.pos.val).proc.world := by
      rw [e4, eP] at hsyncStep
      rw [hpid1]
      exact hsyncStep
    have aRowS : ApplyRow (P.X g) σsync b sb m fn xs vm vf vs := by
      cases aRow with
      | mk hb hk pc code hm' hf' hargs => exact ⟨hb, hk, pc, code, hm', hf', hargs⟩
    by_cases raised : ∃ i, k.1 ≤ i ∧ i < k'.1 ∧ R.T.st i = movePc (R.T.st k.1) cl.pos.val ∧ AtResolver P (R.T.st i) ∧
        (R.T.st (i + 1)).m.regs P.arch.retReg = 0
    · obtain ⟨i, -, hik, hsi, atR, hz⟩ := raised
      rw [hsi] at atR
      have hcalS : P.tbl.calleeAt P.prog (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc =
          some (.rt .ApplyMfa) := by rw [ft]; exact hcal
      have sat := (BeamcProofs.Sim.F0.step_call' (by rw [hsi]; exact hcalS) (R.T.step i (hin'.le hik))).2
      rw [hsi] at sat
      have sat0 := sat
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hh, -⟩ := sat0
      rw [K.terms] at hh
      have hn : StackLand P.code σsync := stack.2.2.2.2.1.keep pk.handlers pk.stack
      have srcS := applyRow_step aRowS md
      have eU : ∀ m f, unwrapApply (P.X g).runtime m f vs = unwrapApplyBy P.prog.isApply m f vs := fun m f => by
        rw [e4]; exact AL.unwraps m f vs
      have u0 := resolveUnwrapped_of_terms hh (hm0 ▸ X.mod) (hf0 ▸ X.func) X.arity X.small X.args
      rw [hu0] at u0
      obtain ⟨-, -, u0⟩ := u0
      rw [ite_eq_left (Or.inl adm0)] at u0
      obtain ⟨outcome, -, hstep, ans⟩ := u0
      obtain ⟨e, rfl, htn⟩ : ∃ e, outcome = .raised e ∧ e.stacktrace = .nil := by
        cases outcome with
        | returned _ => exact absurd (ans.1.symm.trans hz) BL.xret0
        | raised e => exact ⟨e, rfl, ans.2.2.2⟩
      have shown := unwrapped_shown P.prog.isApply m₀ f₀ (shown_of_args X.args)
      rw [hu0] at shown
      obtain ⟨argWord, sameW⟩ := words_of_shown shown
      obtain ⟨-, buX, -, -, modX, hmod, sameX⟩ :=
        own_ctx_base S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) X.md A.pos.1 X.ahead adm0 rfl sameW
      have o : ((P.X g).runtime.bifStep σsync.process.world σsync.currentModule a₀ f₀' xs₀).1 = .raised e := by
        rw [sameWorld, show σsync.currentModule = σ1.currentModule from rfl, ← hmod, e4, hstep]
      have srcS' : ApplyStep (P.X g) σsync (.atom m₀) (.atom f₀) vs .tail := by rwa [← hm0, ← hf0]
      obtain ⟨trs, pr, -, rz, hpr⟩ := apply_raised_from srcS' hn.1 ((eU _ _).trans hu0) buX
        (BeamcProofs.Sim.F0.argsRepr_no_ctx sameX) (e := e) o
      have called : Called (P.X g).runtime σsync { σsync with process := pr } a₀ f₀' xs₀ := by
        obtain ⟨-, cm, cp, -⟩ := charge_keeps σsync P.runtime 1
        rw [hpr, e4]
        exact ⟨rfl, cm, cp⟩
      rw [e4] at called
      rw [e4, e5] at rz
      have atSyncP : isSyncCallSite P.code σ1 := by
        obtain ⟨blk', rws, hb', hbe, hcode⟩ := aRow.code
        rw [aRow.hb] at hb'; cases hb'
        obtain ⟨hlen, -, hback⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
        have hlt : rws.length - 1 < rws.length := by omega
        have hrw : rws[rws.length - 1]? = some (rws[rws.length - 1]'hlt) := List.getElem?_eq_getElem hlt
        rcases hback _ _ hrw with ⟨i, hi, _⟩ | ⟨heq, lowered⟩
        · exact absurd hi (by rw [List.getElem?_eq_none (by omega)]; simp)
        · rw [aRow.term] at lowered
          have hat := hcode _ _ hrw
          unfold isSyncCallSite; rw [← e5, X.md, aRow.pc, ← heq, hat]
          unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt at lowered
          simp only [Option.some.injEq] at lowered
          rw [← lowered]; trivial
      refine .resolver_sync atSyncP pending (movePc (R.T.st k.1) cl.pos.val).proc.world hsyncP
        (apply_raised_site_sync S hg BL K AL A.call hcop (s := movePc (R.T.st k.1) cl.pos.val) (hpid k.1 hin) ft rfl stack.1.2
          (callers k.1 cl.pos.val (.rt .ApplyMfa) hin (by rw [fk]; exact hcal) (fun h => h)) atR X hm0 hf0 hu0 adm0 sameWorld rfl srcS hn hcalS sat hz)
        fun q hq hkq => ?_
      have hin1 : InLen R.T.len (q + 1) := hkq ▸ hin'
      have satq := (BeamcProofs.Sim.F0.step_call' (by rw [hq]; exact hcalS) (R.T.step q hin1)).2
      rw [hq] at satq
      have cbq := CallContract.rowSat_callBack satq next hereS.extra
      have hereq : RunHere P dep (R.T.st (q + 1)) := here _ hin1 cbq.running
      have fq : (R.T.st (q + 1)).func = g := cbq.func.trans fk
      have pq : (R.T.st (q + 1)).m.pc = cl.pos.val + 1 := cbq.pc
      have upq : dep (R.T.st (q + 1)).func (R.T.st (q + 1)).m.pc = true := by
        rw [fq, pq]
        exact (cs.run.depth.next _ _ _ hopP (by unfold BeamcProofs.Top.DepthKeeping; simp)).trans up
      have ownq : ∀ a, SiteOk P.arch abiReal P.prog a →
          Kept P.arch abiReal P.prog a (movePc (R.T.st k.1) cl.pos.val) →
          Kept P.arch abiReal P.prog a (R.T.st (q + 1)) := fun a sa ka => by
        have fc := S.ret.fc
        have sat' := satq
        rw [x86] at fc sa ka sat' ⊢
        exact KeptStep.kept_row cs.run cs.probe (tblFacts_of S) (limFacts_of S) fc hereS.frames hereS.probe
          hereq.probe hereS.heap.sep hereS.extra hcalS next (by rw [K.terms]; rfl) sat' sa ka
      have stackq : StackR P abiReal R row ks { σsync with process := pr } (R.T.st (q + 1)) :=
        stack_past_sync (σsync := σsync) S x86 rfl hereS next (by rw [K.terms]; nofun) (by rw [K.terms]; rfl) satq
          ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩ ownq stack
          pk.stack pk.handlers rfl id samePid sameWorld (by rw [← eP]; exact mboxSync) free (.of_eq rfl)
          fun w₂ h => by
            rw [K.terms] at h
            have u := resolveUnwrapped_of_terms h (hm0 ▸ X.mod) (hf0 ▸ X.func) X.arity X.small X.args
            rw [hu0] at u
            obtain ⟨-, -, u⟩ := u
            rw [ite_eq_left (Or.inl adm0)] at u
            obtain ⟨_, -, hs2, -⟩ := u
            have hst := called.world
            rw [sameWorld, show σsync.currentModule = σ1.currentModule from rfl, ← hmod, hs2] at hst
            exact ⟨called.pid, called.mailbox, hst⟩
      have entq := GcRun.entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcalS next satq homes
        (fun h => by rw [coll] at h; cases h) stack.2.1 entC
      have len : (R.T.st k.1).frames.length ≤ (R.T.st k'.1).frames.length := by
        rw [hkq]; exact Nat.le_of_eq (congrArg List.length cbq.frames).symm
      have pendq := Pending.pend_hop S.ret.nr r.B hop len pend
      rw [hkq] at pendq
      exact unwStacked_here S x86 cs hereq (.inl upq) rz htn (by rw [← e4, ← e5]; exact safeS) stackq entq pendq
    have ret : ∀ i, k.1 ≤ i → i < k'.1 → R.T.st i = movePc (R.T.st k.1) cl.pos.val → AtResolver P (R.T.st i) →
        (R.T.st (i + 1)).m.regs P.arch.retReg ≠ 0 := fun i h1 h2 h3 h4 h5 => raised ⟨i, h1, h2, h3, h4, h5⟩
    obtain ⟨j1, V⟩ := went_tail S r x86 hg hlt hin' hB nB br A hT ret
    have hi1 : InLen R.T.len (j1 + 1) := hin'.le (by have := V.hi; omega)
    have hev : ev = R.T.ev j1 := by
      rcases id hop with ⟨h, -⟩ | ⟨-, -, -, -, -, -, h⟩
      · exact absurd he (Nat.ne_of_lt h)
      · rw [h]
        exact evs_at R.T V.lo (by have := V.hi; omega) hin' (fun m a b => (V.pass m a b).call)
          fun m a b => (V.mid m a b).quiet
    have sat := (BeamcProofs.Sim.F0.step_call' (c := .rt .ApplyMfa) (by rw [V.here, ft]; exact hcal)
      (R.T.step j1 hi1)).2
    rw [V.here] at sat
    have PP := V.past
    have cb0 := CallContract.rowSat_callBack sat next hereS.extra
    obtain ⟨w₁, hh⟩ := terms_holds K sat
    obtain ⟨m₀', f₀'', ea', ef', ans⟩ := X.answer AL hh V.res.2
    cases hm0.symm.trans ea'
    cases hf0.symm.trans ef'
    have view : heapView P.arch P.prog (R.T.st k'.1) = heapView P.arch P.prog (R.T.st (j1 + 1)) := by
      rw [x86]; exact PP.view
    have fE : (R.T.st k'.1).func = g := PP.func.trans (cb0.func.trans fk)
    obtain ⟨hm, hr, hpcE, n1, ho⟩ : (R.T.st k'.1).m.mem = (R.T.st (j1 + 1)).m.mem ∧
        (R.T.st k'.1).m.regs 0 = (R.T.st (j1 + 1)).m.regs 0 ∧ (R.T.st k'.1).m.pc = cl.pos.val + 3 ∧
        ∃ n, opOf P (R.T.st k'.1) = some (.FrameExit n) := by
      rcases V.shape with ⟨-, h⟩ | ⟨⟨_, _, _, _, _, h⟩, -⟩
      · exact h
      · rw [hT.1] at h; cases h
    have hr : (R.T.st k'.1).m.regs P.arch.retReg = (R.T.st (j1 + 1)).m.regs P.arch.retReg := by rw [e0, hr]
    have exit : AtTailExit P (R.T.st k'.1) := by
      refine ⟨cl.pos, ?_, ⟨.rt .ApplyMfa, by rw [fE]; exact hcal, .inr (.inl rfl)⟩, .inl hpcE⟩
      rw [fE]
      exact (MacroPred.tail_mfa_at_congr ((F.table.inv ci hs).ok _ _ A.call).pb.2 _ _).symm.trans (tailRes_mfa hT)
    have xretW : (R.T.st (j1 + 1)).m.regs P.arch.retReg = P.prog.xret →
        tailResult (P.X g) (R.T.st k'.1) = ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0) := fun isXret => by
      rw [tailResult_xret (X := P.X g) (σ := R.T.st k'.1) (by rw [eA, eP, hr, isXret]), F.mabi]
      unfold ctxWord; rw [hm, PP.proc]
    have named : n ≠ opt_verify.seg.NONE := by
      rcases (cs.run.rowRoots g cl.pos.val _ hcal (.inl coll)).1 with ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨s', n', h, hn⟩
      · cases h.symm.trans hopP
      · cases h.symm.trans hopP
      · cases Option.some.inj (h.symm.trans hopP)
        exact fun e => hn (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
    have contraQ : ∀ {h ys}, EntersFn P (unwrapApply P.runtime m₀ f₀ vs) (R.T.st (j1 + 1)) h ys → False := by
      intro h ys Q
      let s0 : State World := { σ1 with stack := [], frame := { σ1.frame with handlers := [] } }
      have hs' := Q.source s0 (.keep 0)
      rw [AL.unwraps, hu0] at hs'
      have bu := BL.exports a₀ f₀' xs₀.length adm0
      rw [ApplyUnwrapRow.run, invokeResolved, bu] at hs'
      cases hb : P.runtime.callBif s0.process s0.currentModule a₀ f₀' xs₀ with
      | mk o pr_tr =>
        cases pr_tr with
        | mk pr tr_ =>
          dsimp only at hs'
          rw [hb] at hs'
          cases o <;> simp [returnCall, enterCall, State.raise, unwind, TracedStep.prepend, s0] at hs'
          have hlen := congrArg (fun x => x.stack.length) hs'.2
          simp [State.withRegs, State.advance, State.atPc] at hlen
    have CL := cutLabels_of (S.facts g hg) F.entry
    have atT : AtTail (P.X g) σsync := ⟨_, _, aRowS.hb, aRowS.pc, .inr (.inl ⟨_, _, _, aRowS.term⟩)⟩
    have hv : ∃ v, FullRepr (heapView P.arch P.prog (R.T.st k'.1)) (tailResult (P.X g) (R.T.st k'.1)) v := by
      rcases ans with ⟨a, f, xs', evs, c', hu, -, isXret, argWord, v, back0⟩ | ⟨-, -, _, _, Q⟩
      · have hw0 := back0.word
        rw [AL.unwraps, hu0] at hu; cases hu
        exact ⟨v, by rw [xretW isXret, view]; exact hw0⟩
      · exact (contraQ Q).elim
    obtain ⟨land, own1, ent, tgt⟩ := back_resolver R0 S r x86 hg G B hmf frame cs epo pwo here hop trav ep hI hp hx hl hk
      arm stack A he ra hereS hcal next coll (.inr ⟨_, hcop⟩) named up V (noFail_op ho (by nofun)) hv
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H => by
        obtain ⟨a, op0, immB, xs, ro, _, _, _, _, _, _, _, ha, BS, -, -, -, -, -, resTy, -⟩ :=
          apply_pair R0 S hg G H hcop al8 hnc
        have hne : op0 ≠ certcheck_mach.path_check.B_PRIM := by
          obtain ⟨first, -⟩ := bar_at H
          obtain ⟨op1, _, _, _, _, _, _, which, -, -, -, -, hk, -⟩ :=
            applyMfa_step (F.table.inv _ H.hs) (F.table.noErr _ H.hs) H.call hcop ha first
          have hkind := BS.kind.symm.trans hk
          have hop_eq : op0 = op1 := (opt_verify.seg.StepKind.Barrier.inj hkind).1
          rw [hop_eq]
          rcases which with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · unfold mach_verify.segprod.B_TAIL_APPLY certcheck_mach.path_check.B_PRIM; decide
          · unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_PRIM; decide
        exact ⟨a, op0, immB, xs, ro, ha, BS, hne, resTy⟩)
      fun ci hs y y' a tpc sT spR ctxR => by
        rcases V.shape with ⟨hT, hm, hr, -⟩ | ⟨⟨_, _, _, _, _, hr⟩, -⟩
        · refine ⟨tgtPc_tailResolver (τ := trajOf R) r.frames r.pc S.prod F.table S.shared hg S.thunk CL hlt hin' hB nB br
            hs tpc sT spR ctxR hT ret, ?_⟩
          have e1 : (resultIn (P.X g) (R.T.st k'.1)).m =
              (R.T.st k'.1).m.set 0 (tailResult (P.X g) (R.T.st k'.1)) := by
            show (R.T.st k'.1).m.set (P.X g).arch.retReg (tailResult (P.X g) (R.T.st k'.1)) = _
            rw [eA, e0]
          rw [seen_tail F.table hs sT hT, e1]
          rfl
        · rw [hT.1] at hr; cases hr
    rcases ans with ⟨a, f, xs', evs, c', hu, adm, isXret, argWord, v, back0⟩ | ⟨-, -, _, _, Q⟩
    · rw [AL.unwraps, hu0] at hu; cases hu
      obtain ⟨-, buX, -, -, modX, hmod, sameX⟩ :=
        own_ctx_base S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) md A.pos.1 X.ahead adm0 rfl back0.repr
      have hw : FullRepr (heapView P.arch P.prog (R.T.st k'.1)) (tailResult (P.X g) (R.T.st k'.1)) v := by
        rw [xretW isXret, view]; exact back0.word
      have back : BifBack P.arch P.prog P.runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1) (R.T.ev j1) w₁
          argWord (tailResult (P.X g) (R.T.st k'.1)) a₀ f₀' xs₀.length xs₀ v :=
        ⟨back0.len, back0.adm, back0.repr, back0.step, hw⟩
      have backX : BifBack (P.X g).arch (P.X g).prog (P.X g).runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1)
          (R.T.ev j1) w₁ argWord (tailResult (P.X g) (R.T.st k'.1)) a₀ f₀' xs₀.length xs₀ v := by
        rw [eA, eP, e4]; exact back
      have eU : unwrapApply (P.X g).runtime m₀ f₀ vs = unwrapApplyBy P.prog.isApply m₀ f₀ vs := by
        rw [e4]; exact AL.unwraps m₀ f₀ vs
      have aRowS' : ApplyRow (P.X g) σsync b sb m fn xs (.atom m₀) (.atom f₀) vs := by rwa [← hm0, ← hf0]
      obtain ⟨pr, gone, called, ts⟩ := applyRow_both_sync aRowS' md safeS (eU.trans hu0) buX backX sameWorld modX sameX
      rw [e4] at called
      obtain ⟨_, hgone, -⟩ := id gone
      have atSync1 : isSyncCallSite (P.X g).code σ1 := by
        obtain ⟨blk', rws, hb', hbe, hcode⟩ := aRow.code
        rw [aRow.hb] at hb'; cases hb'
        obtain ⟨hlen, -, hback⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
        have hlt : rws.length - 1 < rws.length := by omega
        have hrw : rws[rws.length - 1]? = some (rws[rws.length - 1]'hlt) := List.getElem?_eq_getElem hlt
        rcases hback _ _ hrw with ⟨i, hi, _⟩ | ⟨heq, lowered⟩
        · exact absurd hi (by rw [List.getElem?_eq_none (by omega)]; simp)
        · rw [aRow.term] at lowered
          have hat := hcode _ _ hrw
          unfold isSyncCallSite; rw [X.md, aRow.pc, ← heq, hat]
          unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt at lowered
          simp only [Option.some.injEq] at lowered
          rw [← lowered]; trivial
      have hQ : AnsweredSync P abiReal (P.X g) drainPrefix (StackR P abiReal R row) ks (R.T.st k'.1) ev σ1 σsync :=
        ⟨atSync1, pending, (movePc (R.T.st k.1) cl.pos.val).proc.world, hpid1 ▸ hsyncStep, Or.inr ⟨atT, rfl, pr, _, ts, congrArg eraseInternalEvents hev,
          stack_past_sync (σsync := σsync) (σ' := { σsync with process := pr }) S x86 rfl hereS next (by rw [K.terms]; nofun) (by rw [K.terms]; rfl) sat PP own1 stack
            pk.stack pk.handlers rfl id samePid sameWorld (by rw [← eP]; exact mboxSync) free (.of_eq rfl) fun w₂ h => by
              rw [K.terms] at h
              obtain ⟨_, _, ea, ef, h⟩ := X.answer AL h V.res.2
              cases hm0.symm.trans ea
              cases hf0.symm.trans ef
              rcases h with ⟨_, _, _, _, _, hu', -, -, _, v', b'⟩ | ⟨-, -, _, _, Q⟩
              · rw [AL.unwraps, hu0] at hu'; cases hu'
                have hst := called.world
                rw [sameWorld, show σsync.currentModule = σ1.currentModule from rfl, ← hmod, b'.step] at hst
                exact ⟨called.pid, called.mailbox, hst⟩
              · exact (contraQ Q).elim,
          tailW_xret S.shared hg hgone exit (hr.trans isXret)⟩⟩
      exact .returned_sync land _ (runs_core_sync (Q := AnsweredSync P abiReal (P.X g) drainPrefix (StackR P abiReal R row) ks (R.T.st k'.1) ev) R0
        S hg hI H (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩) run stop (hpid1 ▸ hsyncStep) hQ
          (fun R' st2 res held one => .inl ⟨.inl (CallBack.of_sync (σsync := σsync) rfl rfl (callBack_tailBif aRowS.hb aRowS.pc held gone)), one⟩) tgt) ent
    · exact (contraQ Q).elim
  · -- fast path (`F0Commutes`): no `SyncStep`
    exact .base <| by
      by_cases raised : ∃ i, k.1 ≤ i ∧ i < k'.1 ∧ R.T.st i = movePc (R.T.st k.1) cl.pos.val ∧ AtResolver P (R.T.st i) ∧
          (R.T.st (i + 1)).m.regs P.arch.retReg = 0
      · -- the call raised
        obtain ⟨i, -, hik, hsi, atR, hz⟩ := raised
        rw [hsi] at atR
        have hcalS : P.tbl.calleeAt P.prog (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc =
            some (.rt .ApplyMfa) := by
          rw [ft]
          exact hcal
        have sat := (BeamcProofs.Sim.F0.step_call' (by rw [hsi]; exact hcalS) (R.T.step i (hin'.le hik))).2
        rw [hsi] at sat
        have sat0 := sat
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hh, -⟩ := sat0
        rw [K.terms] at hh
        have hn : StackLand P.code σ1 := stack.2.2.2.2.1.keep pk.handlers pk.stack
        have src := applyRow_step aRow md
        have eU : ∀ m f, unwrapApply (P.X g).runtime m f vs = unwrapApplyBy P.prog.isApply m f vs := fun m f => by
          rw [e4]
          exact AL.unwraps m f vs
        have shown := fun (m₀ f₀ : Nat) => unwrapped_shown P.prog.isApply m₀ f₀ (shown_of_args X.args)
        have zero := fun (m₀ f₀ : Nat) (ea : vm = .atom m₀) (ef : vf = .atom f₀) =>
          terms_zero hh (ea ▸ X.mod) (ef ▸ X.func) X.arity X.small X.args BL.xret0 AL.nonzero AL.code0 hz
        refine .resolver (apply_raised_site S hg BL K AL A.call hcop (s := movePc (R.T.st k.1) cl.pos.val) (hpid k.1 hin) ft rfl stack.1.2
          (callers k.1 cl.pos.val (.rt .ApplyMfa) hin (by rw [fk]; exact hcal) (fun h => h)) atR X
          (fun m₀ f₀ a f xs evs c hm0 hf0 hu h => hsync ⟨m₀, f₀, a, f, xs, evs, c, hm0, hf0, hu, h⟩)
          src hn hcalS sat hz)
          fun q hq hkq => ?_
        obtain ⟨trs, pr, e, tn, rz, eff⟩ : ∃ (trs : Trace) (pr : Process World) (e : Exception), e.stacktrace = .nil ∧
            RaisesFrom P.runtime P.code σ1 trs e { σ1 with process := pr } ∧
            ∀ {tr : Trace} {s1 : MachEv.State World} (w₂ : World),
              MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (.applyMfa .terms exportOf)
                (movePc (R.T.st k.1) cl.pos.val) tr w₂ s1 →
              EffectAhead P.runtime P.prog.f0Adm (R.T.st k.1).proc.pid σs
                { σ1 with process := pr } (movePc (R.T.st k.1) cl.pos.val).proc.world w₂ := by
          by_cases atoms : ∃ a f, vm = .atom a ∧ vf = .atom f
          · obtain ⟨m₀, f₀, rfl, rfl⟩ := atoms
            cases hu : unwrapApplyBy P.prog.isApply m₀ f₀ vs with
            | call a f xs evs c =>
              by_cases adm : F0Builtin (P.prog.atomName a) (P.prog.atomName f) xs.length
              · have admC : F0Commutes (P.prog.atomName a) (P.prog.atomName f) xs.length :=
                  ⟨adm, fun h => hsync ⟨m₀, f₀, a, f, xs, evs, c, rfl, rfl, hu, h⟩⟩
                have u0 := resolveUnwrapped_of_terms hh X.mod X.func X.arity X.small X.args
                rw [hu] at u0
                obtain ⟨-, -, u0⟩ := u0
                rw [ite_eq_left (Or.inl adm)] at u0
                obtain ⟨outcome, -, hstep, ans⟩ := u0
                obtain ⟨e, rfl, htn⟩ : ∃ e, outcome = .raised e ∧ e.stacktrace = .nil := by
                  cases outcome with
                  | returned _ => exact absurd (ans.1.symm.trans hz) BL.xret0
                  | raised e => exact ⟨e, rfl, ans.2.2.2⟩
                have sh := shown m₀ f₀
                rw [hu] at sh
                obtain ⟨argWord, sameW⟩ := words_of_shown sh
                obtain ⟨-, buX, flX, ahX, modX, hmod, sameX⟩ :=
                  own_ctx S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) X.md A.pos.1 X.ahead admC rfl sameW
                obtain ⟨-, msgs, apart, -⟩ := ahX
                have hstX : (P.X g).runtime.bifStep (movePc (R.T.st k.1) cl.pos.val).proc.world σ1.currentModule a f xs =
                    (.raised e, w₁, R.T.ev i) := by
                  rw [e4, ← hmod]
                  exact hstep
                obtain ⟨trs, pr, -, rz, hpr⟩ := apply_raised_from src hn.1 ((eU _ _).trans hu) buX
                  (BeamcProofs.Sim.F0.argsRepr_no_ctx sameX) (e := e) (by
                    have o := flX.1.builtin σ1.currentModule a f _ flX.2 apart
                    rw [hstX] at o
                    exact o.symm)
                have called : Called (P.X g).runtime σ1 { σ1 with process := pr } a f xs := by
                  obtain ⟨-, cm, cp, -⟩ := charge_keeps σ1 P.runtime 1
                  rw [hpr, e4]
                  exact ⟨rfl, cm, cp⟩
                rw [e4] at called
                rw [e4, e5] at rz
                exact ⟨trs, pr, e, htn, rz, fun w₂ h => by
                  have u := resolveUnwrapped_of_terms h X.mod X.func X.arity X.small X.args
                  rw [hu] at u
                  obtain ⟨-, -, u⟩ := u
                  rw [ite_eq_left (Or.inl adm)] at u
                  obtain ⟨o2, -, hs2, -⟩ := u
                  exact effect_of_call pk called ⟨xs, o2, rfl, Or.inl adm, sameW, hs2⟩ admC hmod sameW⟩
              · obtain ⟨none, notFirst⟩ := (zero m₀ f₀ rfl rfl).2.1 _ _ _ _ _ hu adm
                obtain ⟨trs, pr, -, keep, rz⟩ := apply_ends_from src hn.1 (e := ⟨.error, .atom atomUndef, .nil⟩) fun s => by
                  rw [eU, hu]
                  exact run_undefined (by rw [e5]; exact AL.missing a f _ adm none notFirst) s .tail
                rw [e4, e5] at rz
                exact ⟨trs, pr, ⟨.error, .atom atomUndef, .nil⟩, rfl, rz, fun w₂ h => effect_of_quiet (pk.trans keep) (by
                  have u := resolveUnwrapped_of_terms h X.mod X.func X.arity X.small X.args
                  rw [hu] at u
                  obtain ⟨byName, -, u⟩ := u
                  rw [ite_eq_right fun h' => adm (h'.elim id byName), none] at u
                  exact u.2.1)⟩
            | localFun fv m index n caps xs evs c =>
              have ne : n ≠ xs.length := by
                intro hn'
                have big := (zero m₀ f₀ rfl rfl).2.2 _ _ _ _ _ _ _ _ hu hn'
                have sh := shown m₀ f₀
                rw [hu] at sh
                obtain ⟨e, sh, -⟩ := sh
                rw [e] at sh
                obtain ⟨code, hlam⟩ := lambda_of_shown sh
                have few := (AL.lambda _ _ _ _ _ hlam).1
                have e256 : abiReal.xMax = 256 := by simp [abiReal]
                omega
              obtain ⟨trs, pr, -, keep, rz⟩ := apply_ends_from src hn.1
                (e := ⟨.error, .tuple [.atom atomBadarity, .tuple [fv, xs.foldr FullVal.cons .nil]], .nil⟩) fun s => by
                  rw [eU, hu]
                  exact run_badarity ne s .tail
              rw [e4, e5] at rz
              exact ⟨trs, pr, _, rfl, rz, fun w₂ h => effect_of_quiet (pk.trans keep) (by
                have u := resolveUnwrapped_of_terms h X.mod X.func X.arity X.small X.args
                rw [hu] at u
                have u : MachEv.resolveLocal P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val) _ w₂ _ fv m index n caps xs := u
                unfold MachEv.resolveLocal at u
                rw [ite_eq_right ne] at u
                exact u.2.1)⟩
            | raise e evs c =>
              obtain ⟨trs, pr, -, keep, rz⟩ := apply_ends_from src hn.1 (e := e) fun s => by
                rw [eU, hu]
                rfl
              rw [e4, e5] at rz
              exact ⟨trs, pr, e, unwrapApplyBy_raise_nil _ _ _ _ hu, rz, fun w₂ h => effect_of_quiet (pk.trans keep) (by
                have u := resolveUnwrapped_of_terms h X.mod X.func X.arity X.small X.args
                rw [hu] at u
                exact u.2.1)⟩
          · have no : ∀ a f, ¬ (vm = .atom a ∧ vf = .atom f) := fun a f h => atoms ⟨a, f, h⟩
            obtain ⟨trs, pr, -, keep, rz⟩ := apply_badarg src hn.1 no
            rw [e4, e5] at rz
            exact ⟨trs, pr, badarg, rfl, rz, fun w₂ h => effect_of_quiet (pk.trans keep) (by
              simp only [MachEv.RowSem.holds] at h
              obtain ⟨vm', vf', rm', rf', h⟩ := h
              obtain rfl : vm = vm' := FullRepr.functional X.mod rm'
              obtain rfl : vf = vf' := FullRepr.functional X.func rf'
              split at h
              · exact absurd ⟨rfl, rfl⟩ (no _ _)
              · exact h.2.1)⟩
        have hin1 : InLen R.T.len (q + 1) := hkq ▸ hin'
        have satq := (BeamcProofs.Sim.F0.step_call' (by rw [hq]; exact hcalS) (R.T.step q hin1)).2
        rw [hq] at satq
        have cbq := CallContract.rowSat_callBack satq next hereS.extra
        have hereq : RunHere P dep (R.T.st (q + 1)) := here _ hin1 cbq.running
        have fq : (R.T.st (q + 1)).func = g := cbq.func.trans fk
        have pq : (R.T.st (q + 1)).m.pc = cl.pos.val + 1 := cbq.pc
        have upq : dep (R.T.st (q + 1)).func (R.T.st (q + 1)).m.pc = true := by
          rw [fq, pq]
          exact (cs.run.depth.next _ _ _ hopP (by unfold BeamcProofs.Top.DepthKeeping; simp)).trans up
        have ownq : ∀ a, SiteOk P.arch abiReal P.prog a →
            Kept P.arch abiReal P.prog a (movePc (R.T.st k.1) cl.pos.val) →
            Kept P.arch abiReal P.prog a (R.T.st (q + 1)) := fun a sa ka => by
          have fc := S.ret.fc
          have sat' := satq
          rw [x86] at fc sa ka sat' ⊢
          exact KeptStep.kept_row cs.run cs.probe (tblFacts_of S) (limFacts_of S) fc hereS.frames hereS.probe
            hereq.probe hereS.heap.sep hereS.extra hcalS next (by rw [K.terms]; rfl) sat' sa ka
        have stackq : StackR P abiReal R row ks { σ1 with process := pr } (R.T.st (q + 1)) :=
          stack_past S x86 BL (hpid k.1 hin) rfl hereS next (by rw [K.terms]; nofun) (by rw [K.terms]; rfl) satq
            ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩ ownq stack pk rfl id free (.of_eq rfl)
            fun w₂ h => eff w₂ (by rw [K.terms] at h; exact h)
        have entq := GcRun.entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcalS next satq homes
          (fun h => by rw [coll] at h; cases h) stack.2.1 entC
        have len : (R.T.st k.1).frames.length ≤ (R.T.st k'.1).frames.length := by
          rw [hkq]
          exact Nat.le_of_eq (congrArg List.length cbq.frames).symm
        have pendq := Pending.pend_hop S.ret.nr r.B hop len pend
        rw [hkq] at pendq
        exact unwStacked_here S x86 cs hereq (.inl upq) rz tn (by rw [← e4, ← e5]; exact X.safe) stackq entq pendq
      -- the resolver ran a builtin or found an export
      have ret : ∀ i, k.1 ≤ i → i < k'.1 → R.T.st i = movePc (R.T.st k.1) cl.pos.val → AtResolver P (R.T.st i) →
          (R.T.st (i + 1)).m.regs P.arch.retReg ≠ 0 := fun i h1 h2 h3 h4 h5 => raised ⟨i, h1, h2, h3, h4, h5⟩
      obtain ⟨j1, V⟩ := went_tail S r x86 hg hlt hin' hB nB br A hT ret
      have hi1 : InLen R.T.len (j1 + 1) := hin'.le (by have := V.hi; omega)
      have hev : ev = R.T.ev j1 := by
        rcases id hop with ⟨h, -⟩ | ⟨-, -, -, -, -, -, h⟩
        · exact absurd he (Nat.ne_of_lt h)
        · rw [h]
          exact evs_at R.T V.lo (by have := V.hi; omega) hin' (fun m a b => (V.pass m a b).call)
            fun m a b => (V.mid m a b).quiet
      have sat := (BeamcProofs.Sim.F0.step_call' (c := .rt .ApplyMfa) (by rw [V.here, ft]; exact hcal)
        (R.T.step j1 hi1)).2
      rw [V.here] at sat
      have PP := V.past
      have cb0 := CallContract.rowSat_callBack sat next hereS.extra
      obtain ⟨w₁, hh⟩ := terms_holds K sat
      obtain ⟨m₀, f₀, rfl, rfl, ans⟩ := X.answer AL hh V.res.2
      have view : heapView P.arch P.prog (R.T.st k'.1) = heapView P.arch P.prog (R.T.st (j1 + 1)) := by
        rw [x86]
        exact PP.view
      have fE : (R.T.st k'.1).func = g := PP.func.trans (cb0.func.trans fk)
      obtain ⟨hm, hr, hpcE, n1, ho⟩ : (R.T.st k'.1).m.mem = (R.T.st (j1 + 1)).m.mem ∧
          (R.T.st k'.1).m.regs 0 = (R.T.st (j1 + 1)).m.regs 0 ∧ (R.T.st k'.1).m.pc = cl.pos.val + 3 ∧
          ∃ n, opOf P (R.T.st k'.1) = some (.FrameExit n) := by
        rcases V.shape with ⟨-, h⟩ | ⟨⟨_, _, _, _, _, h⟩, -⟩
        · exact h
        · rw [hT.1] at h
          cases h
      have hr : (R.T.st k'.1).m.regs P.arch.retReg = (R.T.st (j1 + 1)).m.regs P.arch.retReg := by rw [e0, hr]
      have xw : ∀ j, xWord abiReal (R.T.st k'.1) j = xWord abiReal (R.T.st (j1 + 1)) j := xWord_congr hm PP.proc
      have exit : AtTailExit P (R.T.st k'.1) := by
        refine ⟨cl.pos, ?_, ⟨.rt .ApplyMfa, by rw [fE]; exact hcal, .inr (.inl rfl)⟩, .inl hpcE⟩
        rw [fE]
        exact (MacroPred.tail_mfa_at_congr ((F.table.inv ci hs).ok _ _ A.call).pb.2 _ _).symm.trans (tailRes_mfa hT)
      -- the word the walk reads there
      have xretW : (R.T.st (j1 + 1)).m.regs P.arch.retReg = P.prog.xret →
          tailResult (P.X g) (R.T.st k'.1) = ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0) := by
        intro h
        rw [tailResult_xret (X := P.X g) (σ := R.T.st k'.1) (by rw [eA, eP, hr]; exact h), F.mabi]
        unfold ctxWord
        rw [hm, PP.proc]
      have hv : ∃ v, FullRepr (heapView P.arch P.prog (R.T.st k'.1)) (tailResult (P.X g) (R.T.st k'.1)) v := by
        rcases ans with ⟨_, _, _, _, _, -, -, h, _, v, back⟩ | ⟨-, -, _, _, Q⟩
        · exact ⟨v, by rw [xretW h, view]; exact back.word⟩
        · have at_ := Q.entry
          have ne : (R.T.st k'.1).m.regs (P.X g).arch.retReg ≠ (P.X g).prog.xret := by
            rw [eA, eP, hr]
            intro e
            rw [e, S.xret] at at_
            cases at_
          refine ⟨.nil, ?_⟩
          unfold tailResult
          rw [if_neg ne]
          exact fullRepr_nil
      have named : n ≠ opt_verify.seg.NONE := by
        rcases (cs.run.rowRoots g cl.pos.val _ hcal (.inl coll)).1 with ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨s', n', h, hn⟩
        · cases h.symm.trans hopP
        · cases h.symm.trans hopP
        · cases Option.some.inj (h.symm.trans hopP)
          exact fun e => hn (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
      have CL := cutLabels_of (S.facts g hg) F.entry
      -- the machine's half
      obtain ⟨land, own1, ent, tgt⟩ := back_resolver R0 S r x86 hg G B hmf frame cs epo pwo here hop trav ep hI hp hx hl hk
        arm stack A he ra hereS hcal next coll (.inr ⟨_, hcop⟩) named up V (noFail_op ho (by nofun)) hv
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H => by
          obtain ⟨a, op0, immB, xs, ro, _, _, _, _, _, _, _, ha, BS, -, -, -, -, -, resTy, -⟩ :=
            apply_pair R0 S hg G H hcop al8 hnc
          have hne : op0 ≠ certcheck_mach.path_check.B_PRIM := by
            obtain ⟨first, -⟩ := bar_at H
            obtain ⟨op1, _, _, _, _, _, _, which, -, -, -, -, hk, -⟩ :=
              applyMfa_step (F.table.inv _ H.hs) (F.table.noErr _ H.hs) H.call hcop ha first
            have hkind := BS.kind.symm.trans hk
            have hop_eq : op0 = op1 := (opt_verify.seg.StepKind.Barrier.inj hkind).1
            rw [hop_eq]
            rcases which with ⟨rfl, -⟩ | ⟨rfl, -⟩
            · unfold mach_verify.segprod.B_TAIL_APPLY certcheck_mach.path_check.B_PRIM; decide
            · unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_PRIM; decide
          exact ⟨a, op0, immB, xs, ro, ha, BS, hne, resTy⟩)
        fun ci hs y y' a tpc sT spR ctxR => by
          refine ⟨tgtPc_tailResolver (τ := trajOf R) r.frames r.pc S.prod F.table S.shared hg S.thunk CL hlt hin' hB nB br
            hs tpc sT spR ctxR hT ret, ?_⟩
          have e1 : (resultIn (P.X g) (R.T.st k'.1)).m =
              (R.T.st k'.1).m.set 0 (tailResult (P.X g) (R.T.st k'.1)) := by
            show (R.T.st k'.1).m.set (P.X g).arch.retReg (tailResult (P.X g) (R.T.st k'.1)) = _
            rw [eA, e0]
          rw [seen_tail F.table hs sT hT, e1]
          rfl
      -- the source waits at its row
      have atT : AtTail (P.X g) σ1 := ⟨_, _, aRow.hb, aRow.pc, .inr (.inl ⟨_, _, _, aRow.term⟩)⟩
      have after : ∀ pr : Process World, (∀ w₂,
          MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (.applyMfa .terms exportOf)
            (movePc (R.T.st k.1) cl.pos.val) (R.T.ev j1) w₂ (R.T.st (j1 + 1)) →
          BeamcProofs.CertCheck.WorldAhead.EffectAhead P.runtime
            P.prog.f0Adm (R.T.st k.1).proc.pid σs { σ1 with process := pr }
            (movePc (R.T.st k.1) cl.pos.val).proc.world w₂) →
          StackR P abiReal R row ks { σ1 with process := pr } (R.T.st k'.1) := fun pr eff =>
        stack_past S x86 BL (hpid k.1 hin) rfl hereS next (by rw [K.terms]; nofun) (by rw [K.terms]; rfl) sat PP own1 stack
          pk rfl id free (.of_eq rfl) fun w₂ h => eff w₂ (by rw [K.terms] at h; exact h)
      have eU : unwrapApply (P.X g).runtime m₀ f₀ vs = unwrapApply P.runtime m₀ f₀ vs := by rw [e4]
      rcases ans with ⟨a, f, xs', evs, c', hu, adm, isXret, argWord, v, back0⟩ | ⟨htr, -, h, ys, Q⟩
      · -- a builtin returned
        have admC : F0Commutes (P.prog.atomName a) (P.prog.atomName f) xs'.length :=
          ⟨adm, fun h => hsync ⟨m₀, f₀, a, f, xs', evs, c', rfl, rfl, (AL.unwraps m₀ f₀ vs).symm.trans hu, h⟩⟩
        obtain ⟨-, buX, flX, ahX, modX, hmod, sameX⟩ :=
          own_ctx S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) md A.pos.1 X.ahead admC rfl back0.repr
        have hw : FullRepr (heapView P.arch P.prog (R.T.st k'.1)) (tailResult (P.X g) (R.T.st k'.1)) v := by
          rw [xretW isXret, view]
          exact back0.word
        have back : BifBack P.arch P.prog P.runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1) (R.T.ev j1) w₁
            argWord (tailResult (P.X g) (R.T.st k'.1)) a f xs'.length xs' v :=
          ⟨back0.len, back0.adm, back0.repr, back0.step, hw⟩
        have backX : BifBack (P.X g).arch (P.X g).prog (P.X g).runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1)
            (R.T.ev j1) w₁ argWord (tailResult (P.X g) (R.T.st k'.1)) a f xs'.length xs' v := by
          rw [eA, eP, e4]
          exact back
        obtain ⟨pr, gone, called, ts⟩ := applyRow_both aRow md X.safe (eU.trans hu) buX backX flX.1 flX.2 ahX modX sameX
        rw [e4] at called
        obtain ⟨_, hgone, -⟩ := id gone
        have hQ : Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev σ1 σ1 :=
          Or.inr ⟨atT, rfl, pr, _, ts, congrArg eraseInternalEvents hev, (after pr fun w₂ h => by
            obtain ⟨_, _, ea, ef, h⟩ := X.answer AL h V.res.2
            cases ea
            cases ef
            rcases h with ⟨_, _, _, _, _, hu', -, -, _, v', b'⟩ | ⟨-, -, _, _, Q⟩
            · cases hu.symm.trans hu'
              exact effect_of_call pk called ⟨_, .returned v', b'.len, b'.adm, b'.repr, b'.step⟩ admC hmod b'.repr
            · have at_ := Q.entry
              rw [isXret, S.xret] at at_
              cases at_), tailW_xret S.shared hg hgone exit (hr.trans isXret)⟩
        exact .returned land _ (runs_core (Q := Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev) R0
          S hg hI H (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩) run stop hQ
            (fun R' st2 res held one => .inl ⟨.inl (callBack_tailBif aRow.hb aRow.pc held gone), one⟩) tgt) ent
      · -- a function is about to be entered
        obtain ⟨evs, her, hstep⟩ := applyRow_entered aRow md (a := (P.X h).m) (pc := (P.X h).base) (ys := ys)
          fun s mode => by
            rw [eU, e4, e5]
            exact Q.source s mode
        obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ1 (P.X g).runtime 1
        have enter : EnterW P abiReal (R.T.st k'.1) (P.X h).m (P.X h).base ys := by
          refine ⟨exit, h, Q.lt, by rw [hr]; exact Q.entry, rfl, rfl, Q.params.symm, fun j h1 h3 => ?_⟩
          rw [Q.terms _ (List.getElem_mem h1)]
          show FullRepr (heapView P.arch P.prog (R.T.st k'.1)) (xWord abiReal (R.T.st k'.1) j) ys[j]
          rw [view, xw j]
          have h := (List.forall₂_iff_get.mp Q.words).2 j (by simpa using h3) h3
          simpa using h
        have ts : TailStep (P.X g) σ1 (σ1.charge (P.X g).runtime 1).2.process [] := .inl ⟨evs, _, hstep, rfl, her⟩
        have hQ : Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev σ1 σ1 :=
          Or.inr ⟨atT, rfl, _, _, ts, congrArg eraseInternalEvents (hev.trans htr), (after _ fun w₂ h => by
            obtain ⟨_, _, ea, ef, h⟩ := X.answer AL h V.res.2
            cases ea
            cases ef
            rcases h with ⟨_, _, _, _, _, -, -, isXret, -⟩ | ⟨-, hw₂, -⟩
            · have at_ := Q.entry
              rw [isXret, S.xret] at at_
              cases at_
            · exact effect_of_quiet (pk.trans ⟨c1, c2, c3, rfl, id, fun _ => id⟩) hw₂),
            tailW_entered S.shared hg hstep enter⟩
        exact .returned land _ (runs_core (Q := Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev) R0
          S hg hI H (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩) run stop hQ (fun R' st2 res _ one =>
            .inl ⟨.inl (callBack_left aRow.hb aRow.pc X.safe (.inr ⟨_, _, _, _, hstep⟩)), one⟩) tgt) ent

end Call

end BeamcProofs.RouteB.Checker.RtOutApplyMfa
