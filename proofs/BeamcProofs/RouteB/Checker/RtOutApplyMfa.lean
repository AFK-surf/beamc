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
open BeamcProofs.CertCheck.WorldAhead (Ahead BifCalled EffectAhead argsRepr_functional effect_of_call effect_of_quiet)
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
open BeamcProofs.RouteB.Checker.RtcallArm (Answered)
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
  ∀ g pc n,
    (P.prog.opAt g pc = some (.CallRt .ApplyMfa n) ∨
      P.prog.opAt g pc = some (.CallRt .ApplyFun n) ∨
      PackedExportAt P g pc ∨
      ∃ f, P.prog.opAt g pc = some (.CallFunc f n) ∧ P.tbl.thunkOf f.val = some .applyMfaPacked) →
    ApplyLink P exportOf

/-- A program that has none asks nothing of its image. -/
theorem applyOk_of_none {P : WProg World} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (no : ∀ g pc n, P.prog.opAt g pc ≠ some (.CallRt .ApplyMfa n) ∧
      P.prog.opAt g pc ≠ some (.CallRt .ApplyFun n))
    (noP : ∀ g pc, ¬ PackedExportAt P g pc)
    (noT : ∀ g pc f n, P.prog.opAt g pc = some (.CallFunc f n) → P.tbl.thunkOf f.val ≠ some .applyMfaPacked) :
    ApplyOk P exportOf := by
  intro g pc n h
  rcases h with h | h | h | ⟨f, h1, h2⟩
  · exact absurd h (no g pc n).1
  · exact absurd h (no g pc n).2
  · exact absurd h (noP g pc)
  · exact absurd h2 (noT g pc f n h1)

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
  simp (config := { decide := true }) [BeamcProofs.CertCheck.BarrierRow.IsArith,
    mach_verify.segprod.B_TAIL_APPLY, mach_verify.segprod.B_BIFCMP, mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB,
    mach_verify.segprod.B_BS_START]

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
  simp (config := { decide := true }) [BeamcProofs.CertCheck.BarrierRow.IsArith,
    mach_verify.segprod.B_CALL_APPLY, mach_verify.segprod.B_BIFCMP, mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB,
    mach_verify.segprod.B_BS_START]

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
  obtain ⟨op0, a3, k, imm0, xs, ro, ar1, which, h3, hk3, hx, gr, hk, himm0, q0, r0, rets, arc, ard, hq0, hr0, hrets,
    hcc, hcr, gA⟩ := applyMfa_step I (F.table.noErr ci hs) H.call hop ha first
  have isA : IsApply op0 := which.imp And.left And.left
  obtain ⟨hopE, hii, hres, nn⟩ := iter_args H.iter ha hk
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
          decide)
      (by
        rintro ⟨ho, -⟩
        rw [hopE] at ho
        rcases which with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at ho <;>
          (simp only [certcheck_mach.path_check.B_PRIM, mach_verify.segprod.B_TAIL_APPLY,
             mach_verify.segprod.B_CALL_APPLY] at ho
           exact absurd ho (by decide)))
      (fun _ => hii.trans himm0) H.body seenA H.facts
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
    (X : ApplyAt P dep g cl s σ1 vm vf vs) {mode : CallMode} (src : ApplyStep (P.X g) σ1 vm vf vs mode)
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
    obtain ⟨-, buX, flX, ahX, modX, hmod, sameX⟩ :=
      own_ctx S hg BL hpid (s := s) X.md (fs.trans eF.symm) X.ahead adm rfl same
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
    (congrArg (fun s => s.m.pc) hsj) hcop (F.args _ _ cl A.call)
    (cs.run.noPoll_at_of (op := cl.op)
      (by show P.prog.opAt (R.T.st j).func (R.T.st j).m.pc = _; rw [hsj, fk]; simp [MachEv.Prog.opAt, (S.facts g hg).code, movePc, MState.goto, cl.atOp])
      (by rw [hcop]; simp)) h3 hk3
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
    (pwo : RetsOpen R) {names : List String} {pid : EntityId} (BL : BifLink P names pid)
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
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) (pk : ProcKeep σs σ1) {n : U32}
    (hcop : cl.op = .CallRt .ApplyMfa n) (hT : TailRes (P.W g) cl) :
    RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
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
      (callers k.1 cl.pos.val (.rt .ApplyMfa) hin (by rw [fk]; exact hcal) (fun h => h)) atR X src hn hcalS sat hz)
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
          · have u0 := resolveUnwrapped_of_terms hh X.mod X.func X.arity X.small X.args
            rw [hu] at u0
            obtain ⟨-, -, u0⟩ := u0
            rw [if_pos (Or.inl adm)] at u0
            obtain ⟨outcome, -, hstep, ans⟩ := u0
            obtain ⟨e, rfl, htn⟩ : ∃ e, outcome = .raised e ∧ e.stacktrace = .nil := by
              cases outcome with
              | returned _ => exact absurd (ans.1.symm.trans hz) BL.xret0
              | raised e => exact ⟨e, rfl, ans.2.2.2⟩
            have sh := shown m₀ f₀
            rw [hu] at sh
            obtain ⟨argWord, sameW⟩ := words_of_shown sh
            obtain ⟨-, buX, flX, ahX, modX, hmod, sameX⟩ :=
              own_ctx S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) X.md A.pos.1 X.ahead adm rfl sameW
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
              exact effect_of_call pk called ⟨xs, o2, rfl, Or.inl adm, sameW, hs2⟩ adm hmod sameW⟩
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
      exact KeptStep.kept_row cs.run cs.probe (tblFacts_of S x86) (limFacts_of S) fc hereS.frames hereS.probe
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
    arm stack A he ra hereS hcal next coll ⟨by nofun, by nofun⟩ (.inr ⟨_, hcop⟩) named up V (noFail_op ho (by nofun)) hv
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
    obtain ⟨-, buX, flX, ahX, modX, hmod, sameX⟩ :=
      own_ctx S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) md A.pos.1 X.ahead adm rfl back0.repr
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
          exact effect_of_call pk called ⟨_, .returned v', b'.len, b'.adm, b'.repr, b'.step⟩ adm hmod b'.repr
        · have at_ := Q.entry
          rw [isXret, S.xret] at at_
          cases at_), tailW_xret S.shared hg hgone exit (hr.trans isXret)⟩
    exact .returned land _ (runs_core (Q := Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev) R0
      S hg hI H (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩) (BeamcProofs.RouteB.Checker.CallResume.notFunArity_of_ne_prim hcop nofun) run stop hQ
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
      S hg hI H (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩) (BeamcProofs.RouteB.Checker.CallResume.notFunArity_of_ne_prim hcop nofun) run stop hQ (fun R' st2 res _ one =>
        .inl ⟨.inl (callBack_left aRow.hb aRow.pc X.safe (.inr ⟨_, _, _, _, hstep⟩)), one⟩) tgt) ent

/-! ## Static packed-MFA tail calls (`B_TAIL_APPLY` with `[m, f]` imm) -/

/-- A `TailCallBif` row stepping into an exported function. -/
private theorem tailBif_entered {X : CutCtx World} {σ : State World} {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {m fn : U32} {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {vs : List FullVal} {pc : Nat}
    (code : BeamcProofs.SsaSym.Ext.RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb)
    (hbif : sb.term = .TailCallBif m fn us) (pc0 : σ.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length)
    (reads : (us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry)).mapM
      (BeamcProofs.Spec.FullSsa.Operand.read σ.frame.regs) = some vs)
    (md : σ.currentModule = X.m) (notApply : X.runtime.isApply m.val fn.val vs.length = false)
    (function : X.code.exports m.val fn.val vs.length = .function pc) :
    ∃ evs, BeamcProofs.Opt.FullPassSound.eraseInternalEvents evs = [] ∧
      FullSsa.step X.runtime X.code σ = .next evs (entered X.runtime σ m.val pc vs) := by
  have hstk : (σ.charge X.runtime 1).2.stack = σ.stack := by unfold State.charge; rfl
  refine ⟨(σ.charge X.runtime 1).1, BeamcProofs.SsaSym.Ext.charge_erase X.runtime σ 1, ?_⟩
  rw [BeamcProofs.CertCheck.BifReturn.step_tailBif code hb md pc0 hbif]
  simp only [BeamcProofs.Spec.FullSsa.execTerm, reads, callExt, invokeExport_of_not_apply _ _ _ _ _ notApply,
    invokeResolved, function, enterCall, entered, TracedStep.prepend, List.append_nil, hstk]

/-- A `TailCallBif` row whose export is `undefined` unwinds `undef` from its charged process. -/
private theorem tailBif_undef_from {X : CutCtx World} {σ : State World} {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {m fn : U32} {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {vs : List FullVal}
    (code : BeamcProofs.SsaSym.Ext.RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb)
    (hbif : sb.term = .TailCallBif m fn us) (pc0 : σ.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length)
    (reads : (us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry)).mapM
      (BeamcProofs.Spec.FullSsa.Operand.read σ.frame.regs) = some vs)
    (md : σ.currentModule = X.m) (clear : σ.frame.handlers = [])
    (notApply : X.runtime.isApply m.val fn.val vs.length = false)
    (undefined : X.code.exports m.val fn.val vs.length = .undefined) :
    ∃ trs pr, BeamcProofs.Opt.FullPassSound.eraseInternalEvents trs = [] ∧ ProcKeep σ { σ with process := pr } ∧
      RaisesFrom X.runtime X.code σ trs ⟨.error, .atom atomUndef, .nil⟩ { σ with process := pr } := by
  obtain ⟨c1, c2, c3, -⟩ := BeamcProofs.CertCheck.SrcBif.charge_keeps σ X.runtime 1
  refine ⟨(σ.charge X.runtime 1).1, (σ.charge X.runtime 1).2.process, BeamcProofs.SsaSym.Ext.charge_erase X.runtime σ 1,
    ⟨c1, c2, c3, rfl, id, fun _ => id⟩, BeamcProofs.RouteB.Checker.RaiseFrom.low_of_unwind ?_ clear⟩
  rw [BeamcProofs.CertCheck.BifReturn.step_tailBif code hb md pc0 hbif]
  simp only [BeamcProofs.Spec.FullSsa.execTerm, reads, callExt, invokeExport_of_not_apply _ _ _ _ _ notApply,
    invokeResolved, undefined]
  rfl

/-- Either a `TailCallBif` row or a constant-atom `TailCallApply` row for the same `(m, fn, vs)`. -/
private def StaticTail (X : CutCtx World) (σ : State World) (m fn : U32) (vs : List FullVal) : Prop :=
  (BeamcProofs.CertCheck.BifVals.BifRow X σ m fn vs false ∧
    ∃ (b : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId),
      BeamcProofs.SsaSym.Ext.RowsAt X.names X.code X.m X.f X.base X.entry X.link b ∧
      X.f.blocks.val[b]? = some sb ∧ sb.term = .TailCallBif m fn us ∧
      σ.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length ∧
      (us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry)).mapM
        (BeamcProofs.Spec.FullSsa.Operand.read σ.frame.regs) = some vs) ∨
  (∃ (b : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (mv fv : BeamcCore.Opt.ssa.ValId)
      (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId),
    BeamcProofs.CertCheck.BifVals.ApplyRow X σ b sb mv fv us (.atom m.val) (.atom fn.val) vs)

private theorem unwrap_of_notApply {rt : Runtime World} {m fn : Nat} {vs : List FullVal}
    (na : rt.isApply m fn vs.length = false) :
    unwrapApply rt m fn vs = .call m fn vs [] 0 := by
  unfold unwrapApply unwrapApplyBy
  simp [na]

private theorem staticTail_free {X : CutCtx World} {σ : State World} {m fn : U32} {vs : List FullVal}
    (st : StaticTail X σ m fn vs) (md : σ.currentModule = X.m)
    (pos : BeamcProofs.CertCheck.CaughtPos.CaughtPos X.code σ) : σ.frame.caught = none := by
  rcases st with ⟨br, -⟩ | ⟨_, _, _, _, _, ar⟩
  · exact RtOutRun.free_bif br md pos
  · exact free_apply ar md pos

private theorem staticTail_atTail {X : CutCtx World} {σ : State World} {m fn : U32} {vs : List FullVal}
    (st : StaticTail X σ m fn vs) : AtTail X σ := by
  rcases st with ⟨-, b, sb, us, -, hb, hbif, pcs, -⟩ | ⟨b, sb, mv, fv, us, ar⟩
  · exact ⟨b, sb, hb, pcs, .inl ⟨m, fn, us, hbif⟩⟩
  · exact ⟨b, sb, ar.hb, ar.pc, .inr (.inl ⟨mv, fv, us, ar.term⟩)⟩

private theorem staticTail_raised_from {X : CutCtx World} {σ : State World} {m fn : U32} {vs : List FullVal}
    {σt : MachEv.State World} {tr : Trace} {w₁ : World} {argWord : Nat → BitVec 64} {e : Exception}
    (st : StaticTail X σ m fn vs) (md : σ.currentModule = X.m)
    (na : X.runtime.isApply m.val fn.val vs.length = false)
    (bu : X.code.exports m.val fn.val vs.length = .builtin) (clear : σ.frame.handlers = [])
    (fa : X.runtime.FetchApart σt.proc.pid X.prog.f0Adm) (adm : X.prog.f0Adm m.val fn.val vs.length)
    (ah : BeamcProofs.CertCheck.WorldAhead.Ahead X.runtime X.arch X.prog σ σt)
    (hmod : X.prog.modAtom σt.func = X.m)
    (same : ArgsRepr (heapView X.arch X.prog σt) ((List.range vs.length).map argWord) vs)
    {us : List FullVal}
    (repr : ArgsRepr (heapView X.arch X.prog σt) ((List.range vs.length).map argWord) us)
    (hstep : X.runtime.bifStep σt.proc.world (X.prog.modAtom σt.func) m.val fn.val us = (.raised e, w₁, tr)) :
    ∃ trs pr, BeamcProofs.Opt.FullPassSound.eraseInternalEvents trs = BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr ∧
      Called X.runtime σ { σ with process := pr } m.val fn.val vs ∧
      RaisesFrom X.runtime X.code σ trs e { σ with process := pr } := by
  rcases st with ⟨br, -⟩ | ⟨_, _, _, _, _, ar⟩
  · exact BifRaise.raised_from br md na bu clear fa adm ah hmod same repr hstep
  · obtain ⟨_, _, apart, -⟩ := ah
    obtain rfl := argsRepr_functional repr same
    rw [hmod, ← md] at hstep
    have o := fa.builtin σ.currentModule m.val fn.val _ adm apart
    have t := X.runtime.bifStep_trace_of_outcome o
    rw [hstep] at o t
    obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ X.runtime 1
    have plain := BeamcProofs.Sim.F0.argsRepr_no_ctx same
    obtain ⟨trs, pr, h1, h2, h3⟩ := BeamcProofs.RouteB.Checker.ApplyMfaRaise.apply_raised_from
      (BeamcProofs.RouteB.Checker.ApplyMfaRaise.applyRow_step ar md) clear (unwrap_of_notApply na) bu plain o.symm
    exact ⟨trs, pr, h1.trans (congrArg eraseInternalEvents t.symm),
      ⟨by rw [h3], by rw [h3]; exact c2, by rw [h3]; exact c3⟩, h2⟩

private theorem staticTail_undef_from {X : CutCtx World} {σ : State World} {m fn : U32} {vs : List FullVal}
    (st : StaticTail X σ m fn vs) (md : σ.currentModule = X.m) (clear : σ.frame.handlers = [])
    (notApply : X.runtime.isApply m.val fn.val vs.length = false)
    (undefined : X.code.exports m.val fn.val vs.length = .undefined) :
    ∃ trs pr, BeamcProofs.Opt.FullPassSound.eraseInternalEvents trs = [] ∧ ProcKeep σ { σ with process := pr } ∧
      RaisesFrom X.runtime X.code σ trs ⟨.error, .atom atomUndef, .nil⟩ { σ with process := pr } := by
  rcases st with ⟨-, b, sb, us, code, hb, hbif, pcs, reads⟩ | ⟨_, _, _, _, _, ar⟩
  · exact tailBif_undef_from code hb hbif pcs reads md clear notApply undefined
  · exact BeamcProofs.RouteB.Checker.ApplyMfaRaise.apply_ends_from
      (BeamcProofs.RouteB.Checker.ApplyMfaRaise.applyRow_step ar md) clear (fun s => by
        rw [unwrap_of_notApply notApply]
        simp [run, invokeResolved, undefined])

private theorem staticTail_entered {X : CutCtx World} {σ : State World} {m fn : U32} {vs : List FullVal} {pc : Nat}
    (st : StaticTail X σ m fn vs) (md : σ.currentModule = X.m)
    (notApply : X.runtime.isApply m.val fn.val vs.length = false)
    (function : X.code.exports m.val fn.val vs.length = .function pc) :
    ∃ evs, BeamcProofs.Opt.FullPassSound.eraseInternalEvents evs = [] ∧
      FullSsa.step X.runtime X.code σ = .next evs (entered X.runtime σ m.val pc vs) := by
  rcases st with ⟨-, b, sb, us, code, hb, hbif, pcs, reads⟩ | ⟨_, _, _, _, _, ar⟩
  · exact tailBif_entered code hb hbif pcs reads md notApply function
  · exact BeamcProofs.RouteB.Checker.ApplyMfaReturn.applyRow_entered ar md (fun s mode => by
      rw [unwrap_of_notApply notApply]
      simp [run, invokeResolved, function, entered, enterCall])

/-- **Both sides at a static packed-MFA tail call (`B_TAIL_APPLY` with `[m, f]` imm).** -/
theorem staticTail_pair {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (G : MoveStat P g) (K : Keys P unpack exportOf)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    {f n : U32} (hop : cl.op = .CallFunc f n) (hf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f)
    (hta : op = mach_verify.segprod.B_TAIL_APPLY) (al8 : (σt.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    (key1 : ∀ (a1 : U8) (k : U64), cl.pB.ri.args.val[1]? = some a1 →
      mach_verify.segprod.const_before (P.W g).mf cl.pos a1 = ok (some k) → P.arch.arg σt.m 1 = k.bv) :
    ∃ (a : SymStep) (imm0 : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32) (ro : alloc.vec.Vec opt_verify.seg.Loc)
      (σ1 : State World) (tr1 : Trace) (m fn nr : U32) (vs : List FullVal),
      ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a ∧
      BarStep P g ci y.2.2.1.step.val cl a mach_verify.segprod.B_TAIL_APPLY imm0 xs ro ∧
      ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 ∧
      AtBarrier (P.X g).f (P.X g).base σ1 ∧ σ1.currentModule = (P.X g).m ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 ∧
      StaticTail (P.X g) σ1 m fn vs ∧
      (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
        ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term) ∧
      unpack (P.arch.arg σt.m 1) = some (m.val, fn.val, nr.val) ∧
      mach_verify.segprod.packed_tail_apply_ok (P.W g).atoms m fn nr = ok true ∧
      nr.val ≤ 16 ∧
      ArgsRepr (heapView P.arch P.prog σt) ((List.range nr.val).map fun j => xWord mabi σt j) vs := by
  have F := S.fn g hg
  have hs := H.hs
  have I := F.table.inv ci hs
  have ne := F.table.noErr ci hs
  obtain ⟨eA, eP, -⟩ := S.shared g hg
  obtain ⟨-, a, ha⟩ := barrier_at H.iter
  obtain ⟨first, seenA, -⟩ := BeamcProofs.RouteB.Checker.CallHomes.bar_at H
  obtain ⟨a1, k, m, fn, nr, barOp, imm0, xs, ro, arX, ar1, h1, h2, h3, hxw, gr, hk, himm, admDisj, q, r0, rets,
    arC, arc, ard, hq, hr0, hrets, hcc, hcr, gA⟩ :=
    BeamcProofs.RouteB.Checker.GuardPreRun.resolver_step I ne H.call hf hop ha first
      (fun op' imm' xs' roots' ws' hr => by
        exfalso
        have e := cl.eq
        rw [hr, hop] at e
        obtain ⟨_, _, _, _, _, _, _, _, _, hpA', -, -, -, hbr⟩ :=
          BeamcProofs.RouteB.E2.one_op_applyMfaPacked_barrier_or_export hf e
        obtain ⟨hk', -, -⟩ := BeamcProofs.RouteB.Checker.GuardPreRun.kind_of_step I H.call ha hr
          (congrArg (·.steps) hpA')
        have hopE := (BeamcProofs.RouteB.Checker.GuardPreRun.iter_args H.iter ha hk').1
        rcases hbr with ⟨hcb, -⟩ | ⟨hca, -⟩
        · have : mach_verify.segprod.B_TAIL_APPLY = mach_verify.segprod.B_CALL_BIF := hta.symm.trans (hopE.trans hcb)
          unfold mach_verify.segprod.B_TAIL_APPLY mach_verify.segprod.B_CALL_BIF at this; cases this
        · have : mach_verify.segprod.B_TAIL_APPLY = mach_verify.segprod.B_CALL_APPLY := hta.symm.trans (hopE.trans hca)
          unfold mach_verify.segprod.B_TAIL_APPLY mach_verify.segprod.B_CALL_APPLY at this; cases this)
  obtain ⟨hopE, hii, hres, nn⟩ := BeamcProofs.RouteB.Checker.GuardPreRun.iter_args H.iter ha hk
  obtain ⟨rfl, hpk⟩ : barOp = mach_verify.segprod.B_TAIL_APPLY ∧
      mach_verify.segprod.packed_tail_apply_ok (P.W g).atoms m fn nr = ok true := by
    rcases admDisj with ⟨h, -⟩ | h
    · exfalso
      have : mach_verify.segprod.B_TAIL_APPLY = mach_verify.segprod.B_CALL_BIF := hta.symm.trans (hopE.trans h)
      unfold mach_verify.segprod.B_TAIL_APPLY mach_verify.segprod.B_CALL_BIF at this
      cases this
    · exact h
  obtain ⟨hxl, h16, -⟩ := BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hxw
  have hlen : args.val.length = nr.val := by
    have h := (BeamcProofs.CertCheck.SameArgs.resolveAll_good R0 hres).1
    rw [deref_val] at h
    exact h.trans hxl
  have pre := (F.grow i pi ci ar0 w0 y psT lits H.path.2.1 H.tgt).trans (iter_grow H.iter (good_of_event H.event)).1
  have hctx : pin.ctx = σt.proc.ctxAddr := by
    obtain ⟨_, _, _, -, -, ⟨h, -⟩, -⟩ := id H.body
    exact h
  have hopP : op = certcheck_mach.path_check.B_TAIL_APPLY := hta.trans tailApply_code
  obtain ⟨σ1, tr1, run, -, -, md, stop, safe, arms⟩ :=
    BeamcProofs.CertCheck.BifVals.bar_pair_gen R0 CutStepGlue.gcGrows H.path.2.1 H.tgt H.hpc hs H.iter H.event
      (by
        rw [hopP]
        unfold BeamcProofs.CertCheck.BarrierRow.IsArith certcheck_mach.path_check.B_TAIL_APPLY mach_verify.segprod.B_ADD
          mach_verify.segprod.B_SUB
        decide)
      (by
        rw [hopP]
        unfold certcheck_mach.path_check.B_TAIL_APPLY mach_verify.segprod.B_MUL
        decide)
      (by
        rw [hopP]
        unfold certcheck_mach.path_check.B_TAIL_APPLY mach_verify.segprod.B_CALL_DIRECT
        decide)
      (by
        rintro ⟨ho, -⟩
        rw [hopP] at ho
        unfold certcheck_mach.path_check.B_TAIL_APPLY certcheck_mach.path_check.B_PRIM at ho
        exact absurd ho (by decide))
      H.body seenA H.facts H.noNew F.call.lk F.call.lf F.call.stat F.call.small F.edge.wf F.edge.heap
      (by rw [eA]; exact al8) (by rw [eA]; exact hnc) hres nn (argWord := fun j => xWord mabi σt j)
      (fun coh e1 _ => BeamcProofs.CertCheck.SameArgs.resolver_words S.call.xr S.call.hoff hxw hres nn H.facts.1
        (gr.1.trans pre) (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr F.room) H.facts.2.2.2.1 coh (e1.trans hctx))
  rcases arms with ⟨_, _, _, ins, key, r, hbop, -⟩ |
    ⟨-, m', fn', vs, own, him, bifRow, -, resTy, repr, isTail⟩ |
    ⟨-, hown, b', sb', mv, fv, bargs, vm, vf, vs, arow, ⟨hnil, -⟩ | ⟨ma, fa, himm', hvm, hvf, repr⟩⟩ |
    ⟨-, hnil, -⟩ |
    ⟨hca, -⟩
  · exfalso
    have hko : key.1 = 8#u32 := by
      have := hbop.symm.trans hopP
      unfold certcheck_mach.path_check.B_TAIL_APPLY at this
      exact this
    have hk' := r.hkey
    unfold certcheck_mach.path_check.barrier_key at hk'
    have hne8 : certcheck_mach.path_check.B_CALL_DIRECT ≠ 8#u32 ∧
        certcheck_mach.path_check.B_CALL_BIF ≠ 8#u32 ∧
        certcheck_mach.path_check.B_CALL_APPLY ≠ 8#u32 ∧
        certcheck_mach.path_check.B_SEND ≠ 8#u32 ∧
        certcheck_mach.path_check.B_CALL_FUN ≠ 8#u32 ∧
        certcheck_mach.path_check.B_MAKE_FUN ≠ 8#u32 ∧
        certcheck_mach.path_check.B_PRIM ≠ 8#u32 ∧
        certcheck_mach.path_check.B_ADD ≠ 8#u32 ∧
        certcheck_mach.path_check.B_SUB ≠ 8#u32 ∧
        certcheck_mach.path_check.B_MUL ≠ 8#u32 := by
      unfold certcheck_mach.path_check.B_CALL_DIRECT certcheck_mach.path_check.B_CALL_BIF
        certcheck_mach.path_check.B_CALL_APPLY certcheck_mach.path_check.B_SEND
        certcheck_mach.path_check.B_CALL_FUN certcheck_mach.path_check.B_MAKE_FUN
        certcheck_mach.path_check.B_PRIM certcheck_mach.path_check.B_ADD
        certcheck_mach.path_check.B_SUB certcheck_mach.path_check.B_MUL
      decide
    cases ins
    all_goals try (exact absurd (Result.ok_injective hk') (by simp))
    case Prim _ _ _ o =>
      dsimp only at hk'
      obtain ⟨_, -, hk'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk'
      split at hk'
      swap
      · exact absurd (Result.ok_injective hk') (by simp)
      obtain ⟨o1, -, hk'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk'
      cases o1 with
      | none => exact absurd (Result.ok_injective hk') (by simp)
      | some _ =>
        obtain ⟨_, -, hk'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk'
        have e := Option.some.inj (Result.ok_injective hk')
        subst e
        exact absurd hko hne8.2.2.2.2.2.2.1
    case CallBif _ _ _ _ _ =>
      obtain ⟨_, -, hk'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk'
      obtain ⟨_, -, hk'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk'
      obtain ⟨_, -, hk'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk'
      have e := Option.some.inj (Result.ok_injective hk')
      subst e
      exact absurd hko hne8.2.1
    all_goals
      iterate 6 (try (rw [BeamcProofs.Ssa.bind_eq_ok] at hk'; obtain ⟨_, _, hk'⟩ := hk'))
      have e := Option.some.inj (Result.ok_injective hk')
      subst e
      first
        | exact absurd hko hne8.1
        | exact absurd hko hne8.2.1
        | exact absurd hko hne8.2.2.1
        | exact absurd hko hne8.2.2.2.1
        | exact absurd hko hne8.2.2.2.2.1
        | exact absurd hko hne8.2.2.2.2.2.1
        | exact absurd hko hne8.2.2.2.2.2.2.1
        | exact absurd hko hne8.2.2.2.2.2.2.2.1
        | exact absurd hko hne8.2.2.2.2.2.2.2.2.1
        | exact absurd hko hne8.2.2.2.2.2.2.2.2.2
  · have e := him.symm.trans (hii.trans himm)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    have em : m' = m := UScalar.eq_of_val_eq (by
      have h := congrArg (fun x : U64 => x.val) e.1
      simp only [UScalar.cast_val_eq] at h
      scalar_tac)
    have ef : fn' = fn := UScalar.eq_of_val_eq (by
      have h := congrArg (fun x : U64 => x.val) e.2.1
      simp only [UScalar.cast_val_eq] at h
      scalar_tac)
    have eo : own = false := by
      have h := e.2.2
      cases own <;> simp at h ⊢
    rw [em, ef, eo] at bifRow
    rw [hlen, eA, eP] at repr
    have noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ ro.val := by
      have h := BeamcProofs.CertCheck.SegprodGcInline.roots_ok_noNone
        (step_tree_roots (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps (G.chk ci hs) _ a ha).2 hk)
      rwa [deref_val] at h
    obtain ⟨r1, hr1, er1, -⟩ := F.rets ci _ cl H.call
    obtain rfl : r0 = r1 := Option.some.inj (hr0.symm.trans hr1)
    have tailInfo := isTail hopP
    rw [em, ef] at tailInfo
    refine ⟨a, imm0, xs, ro, σ1, tr1, m, fn, nr, vs, ha, ⟨hk, collects_tailApply,
      Or.inl (by unfold mach_verify.segprod.B_TAIL_APPLY certcheck_mach.path_check.B_PRIM; decide),
      ⟨q, rets, arC, arc, ard, hq, hcc, hcr, gA⟩, noNone, UScalar.cast .U32 r0, ?_, ?_⟩,
      run, stop, md, safe, .inl ⟨bifRow, tailInfo⟩, resTy (F.fwd ci hs) _ H.path.2.2.1 H.facts2.2.2.1, ?_, hpk, h16, repr⟩
    · exact (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)).trans er1
    · have h := BeamcProofs.CertCheck.BarRetReg.callClobbers_onlyRets hcc
      rwa [hrets] at h
    · rw [key1 a1 k h1 h2, K.unpack, BeamcProofs.RouteB.E2.AdmittedF0.mfaDecode_vals h3]
  · exfalso
    have e := hnil.symm.trans (hii.trans himm)
    simp at e
  · have e := himm'.symm.trans (hii.trans himm)
    simp only [List.cons.injEq] at e
    have em : ma.val = m.val := by
      have h := congrArg (fun x : U64 => x.val) e.1
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by have := m.hBounds; exact Nat.lt_trans this (by decide))] at h
      exact h
    have ef : fa.val = fn.val := by
      have h := congrArg (fun x : U64 => x.val) e.2.1
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by have := fn.hBounds; exact Nat.lt_trans this (by decide))] at h
      exact h
    rw [em] at hvm
    rw [ef] at hvf
    rw [hvm, hvf] at arow
    rw [hlen, eA, eP] at repr
    have noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ ro.val := by
      have h := BeamcProofs.CertCheck.SegprodGcInline.roots_ok_noNone
        (step_tree_roots (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps (G.chk ci hs) _ a ha).2 hk)
      rwa [deref_val] at h
    obtain ⟨r1, hr1, er1, -⟩ := F.rets ci _ cl H.call
    obtain rfl : r0 = r1 := Option.some.inj (hr0.symm.trans hr1)
    refine ⟨a, imm0, xs, ro, σ1, tr1, m, fn, nr, vs, ha, ⟨hk, collects_tailApply,
      Or.inl (by unfold mach_verify.segprod.B_TAIL_APPLY certcheck_mach.path_check.B_PRIM; decide),
      ⟨q, rets, arC, arc, ard, hq, hcc, hcr, gA⟩, noNone, UScalar.cast .U32 r0, ?_, ?_⟩,
      run, stop, md, safe, .inr ⟨b', sb', mv, fv, bargs, arow⟩,
      fun bar hbT q hq u hu => absurd hu (hown (F.fwd ci hs) _ H.path.2.2.1 H.facts2.2.2.1 bar hbT q hq u),
      ?_, hpk, h16, repr⟩
    · exact (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)).trans er1
    · have h := BeamcProofs.CertCheck.BarRetReg.callClobbers_onlyRets hcc
      rwa [hrets] at h
    · rw [key1 a1 k h1 h2, K.unpack, BeamcProofs.RouteB.E2.AdmittedF0.mfaDecode_vals h3]
  · exfalso
    have e := hnil.symm.trans (hii.trans himm)
    simp at e
  · exfalso
    have e := hopP.symm.trans hca
    unfold certcheck_mach.path_check.B_TAIL_APPLY certcheck_mach.path_check.B_CALL_APPLY at e
    cases e

set_option maxHeartbeats 1000000 in
private theorem arg_row_from_none_not_argBuiltin {sm sf : String} {s3 s5 : Str} {n : Usize}
    (h3 : s3.val = beamc_core.utf8Bytes sm) (h5 : s5.val = beamc_core.utf8Bytes sf)
    (hnone : mach_verify.linear.table.arg_row_from s3 s5 n 0#usize = ok none) :
    ¬ F0ArgBuiltin sm sf n.val := by
  intro harg
  have hmem : (sm, sf, n.val) = ("erlang", "finish_loading", 1) ∨
      (sm, sf, n.val) = ("erlang", "process_flag", 2) := by
    unfold F0ArgBuiltin BeamcProofs.Spec.f0ArgBuiltins BeamcProofs.Spec.argRowName at harg
    simp only [List.map, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at harg
    rcases harg with ⟨h1, h2, h4⟩ | ⟨h1, h2, h4⟩ | ⟨h1, h2, h4⟩ | ⟨h1, h2, h4⟩ |
      ⟨h1, h2, h4⟩ | ⟨h1, h2, h4⟩ | ⟨h1, h2, h4⟩ | ⟨h1, h2, h4⟩
    · exact Or.inl (by simp [h1, h2, h4])
    · exact Or.inr (by simp [h1, h2, h4])
    · exact Or.inr (by simp [h1, h2, h4])
    · exact Or.inr (by simp [h1, h2, h4])
    · exact Or.inr (by simp [h1, h2, h4])
    · exact Or.inr (by simp [h1, h2, h4])
    · exact Or.inr (by simp [h1, h2, h4])
    · exact Or.inr (by simp [h1, h2, h4])
  have hcmp_eq : ∀ (a b : Slice U8), a.val = b.val → beam.keys.cmp_bytes a b = ok 0#i32 := by
    intro a b hab
    have e : @beam.keys.cmp_bytes = @BeamcCore.Lift.ssa.atoms.cmp_bytes := rfl
    rw [e]
    have hr := BeamcProofs.Sim.BeamToSsa.LiftBifSearch.cmpBytes_eq a b
    rcases BeamcProofs.Lift.AtomSort.cmp_bytes_spec hr with ⟨_, lt⟩ | ⟨z, _⟩ | ⟨_, gt⟩
    · exfalso; simp [BeamcProofs.Lift.AtomSort.BLt, BeamcProofs.Lift.AtomSort.bytesOf, hab] at lt
    · rwa [z] at hr
    · exfalso; simp [BeamcProofs.Lift.AtomSort.BLt, BeamcProofs.Lift.AtomSort.bytesOf, hab] at gt
  have hcheck : ∀ (i : Usize) (hi : i.val < 8),
      mach_verify.linear.table.arg_row_from_loop s3 s5 n i = ok none →
      mach_verify.linear.table.arg_admitted_at i s3 s5 n = ok false ∧
      ∃ i1, i + 1#usize = ok i1 ∧ mach_verify.linear.table.arg_row_from_loop s3 s5 n i1 = ok none := by
    intro i hi hl
    unfold mach_verify.linear.table.arg_row_from_loop at hl
    rw [loop.eq_1] at hl
    unfold mach_verify.linear.table.arg_row_from_loop.body at hl
    have hlt : ¬ (i >= mach_verify.linear.table.ARG_ADMITTED_COUNT) := by
      unfold mach_verify.linear.table.ARG_ADMITTED_COUNT
      scalar_tac
    rw [ite_eq_right hlt] at hl
    obtain ⟨r, hr, hl⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl
    obtain ⟨b, hb, hr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hr
      obtain ⟨i1, hi1, hr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr
      have hrc : r = cont i1 := Result.ok_injective hr.symm
      rw [hrc] at hl
      exact ⟨hb, i1, hi1, hl⟩
    · simp only [↓reduceIte] at hr
      have hrd : r = done (some i) := Result.ok_injective hr.symm
      rw [hrd] at hl
      cases Result.ok_injective hl
  unfold mach_verify.linear.table.arg_row_from at hnone
  obtain ⟨h0, i1, hi1, hl1⟩ := hcheck 0#usize (by decide) hnone
  have hi1_eq : i1 = 1#usize := by
    have h := UScalar.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac)
    rw [hi1] at h
    have hv : i1.val = (0#usize).val + (1#usize).val := (Aeneas.Std.WP.spec_ok i1).mp h
    exact UScalar.eq_of_val_eq (by scalar_tac)
  rw [hi1_eq] at hl1
  obtain ⟨h1, -, -, -⟩ := hcheck 1#usize (by decide) hl1
  rcases hmem with hmem1 | hmem2
  · have hm : sm = "erlang" := congrArg (·.1) hmem1
    have hf : sf = "finish_loading" := congrArg (·.2.1) hmem1
    have hn1 : n = 1#usize := UScalar.eq_of_val_eq (congrArg (·.2.2) hmem1)
    rw [hn1] at h0
    unfold mach_verify.linear.table.arg_admitted_at at h0
    obtain ⟨aa, haa, h0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h0
    have haa_eq : aa.module = toStr "erlang" ∧ aa.function = toStr "finish_loading" ∧ aa.arity = 1#usize := by
      unfold Array.index_usize mach_verify.linear.table.ARG_ADMITTED at haa
      simp only [Array.make, List.getElem?_cons_zero, ↓reduceIte] at haa
      have h := Result.ok_injective haa
      subst h
      exact ⟨rfl, rfl, rfl⟩
    rw [haa_eq.2.2, if_pos rfl, haa_eq.1, haa_eq.2.1] at h0
    obtain ⟨bm1, hbm1, h0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h0
    obtain ⟨bm2, hbm2, h0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h0
    have hcm : beam.keys.cmp_bytes bm1 bm2 = ok 0#i32 := hcmp_eq bm1 bm2 (by
      simp only [BeamcCore.CertCheck.core.str.Str.as_bytes, _root_.core.str.Str.as_bytes] at hbm1 hbm2
      rw [← Result.ok_injective hbm1, ← Result.ok_injective hbm2, h3, hm]
      decide +kernel)
    rw [hcm] at h0
    simp only [bind_ok, ↓reduceIte] at h0
    obtain ⟨bf1, hbf1, h0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h0
    obtain ⟨bf2, hbf2, h0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h0
    have hcf : beam.keys.cmp_bytes bf1 bf2 = ok 0#i32 := hcmp_eq bf1 bf2 (by
      simp only [BeamcCore.CertCheck.core.str.Str.as_bytes, _root_.core.str.Str.as_bytes] at hbf1 hbf2
      rw [← Result.ok_injective hbf1, ← Result.ok_injective hbf2, h5, hf]
      decide +kernel)
    rw [hcf] at h0
    simp only [bind_ok, ↓reduceIte] at h0
    cases Result.ok_injective h0
  · have hm : sm = "erlang" := congrArg (·.1) hmem2
    have hf : sf = "process_flag" := congrArg (·.2.1) hmem2
    have hn2 : n = 2#usize := UScalar.eq_of_val_eq (congrArg (·.2.2) hmem2)
    rw [hn2] at h1
    unfold mach_verify.linear.table.arg_admitted_at at h1
    obtain ⟨aa, haa, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
    have haa_eq : aa.module = toStr "erlang" ∧ aa.function = toStr "process_flag" ∧ aa.arity = 2#usize := by
      unfold Array.index_usize mach_verify.linear.table.ARG_ADMITTED at haa
      simp only [Array.make, List.getElem?_cons_succ, List.getElem?_cons_zero, ↓reduceIte] at haa
      have h := Result.ok_injective haa
      subst h
      exact ⟨rfl, rfl, rfl⟩
    rw [haa_eq.2.2, if_pos rfl, haa_eq.1, haa_eq.2.1] at h1
    obtain ⟨bm1, hbm1, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
    obtain ⟨bm2, hbm2, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
    have hcm : beam.keys.cmp_bytes bm1 bm2 = ok 0#i32 := hcmp_eq bm1 bm2 (by
      simp only [BeamcCore.CertCheck.core.str.Str.as_bytes, _root_.core.str.Str.as_bytes] at hbm1 hbm2
      rw [← Result.ok_injective hbm1, ← Result.ok_injective hbm2, h3, hm]
      decide +kernel)
    rw [hcm] at h1
    simp only [bind_ok, ↓reduceIte] at h1
    obtain ⟨bf1, hbf1, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
    obtain ⟨bf2, hbf2, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
    have hcf : beam.keys.cmp_bytes bf1 bf2 = ok 0#i32 := hcmp_eq bf1 bf2 (by
      simp only [BeamcCore.CertCheck.core.str.Str.as_bytes, _root_.core.str.Str.as_bytes] at hbf1 hbf2
      rw [← Result.ok_injective hbf1, ← Result.ok_injective hbf2, h5, hf]
      decide +kernel)
    rw [hcf] at h1
    simp only [bind_ok, ↓reduceIte] at h1
    cases Result.ok_injective h1

private theorem packed_tail_apply_ok_facts {atoms : Slice String} {m fn nr : U32}
    {atomName : Nat → String} (hat : ∀ i s, atoms.val[i]? = some s → s = atomName i)
    (hpk : mach_verify.segprod.packed_tail_apply_ok atoms m fn nr = ok true) :
    ¬ (atomName m.val = "erlang" ∧ atomName fn.val = "apply" ∧ (nr.val = 2 ∨ nr.val = 3)) ∧
    ¬ F0ArgBuiltin (atomName m.val) (atomName fn.val) nr.val := by
  have htail_none : ∀ (hres : (do
      let i7 ← lift (UScalar.cast .Usize m)
      let s2 ← Slice.index_usize atoms i7
      let s3 ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s2
      let i8 ← lift (UScalar.cast .Usize fn)
      let s4 ← Slice.index_usize atoms i8
      let s5 ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s4
      let i9 ← lift (UScalar.cast .Usize nr)
      let o ← mach_verify.linear.table.arg_row_from s3 s5 i9 0#usize
      ok (core.option.Option.is_none o)) = ok true),
      ¬ F0ArgBuiltin (atomName m.val) (atomName fn.val) nr.val := by
    intro hres
    obtain ⟨i7, hi7, hres⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hres
    obtain ⟨s2, hs2, hres⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hres
    obtain ⟨s3, hs3, hres⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hres
    obtain ⟨i8, hi8, hres⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hres
    obtain ⟨s4, hs4, hres⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hres
    obtain ⟨s5, hs5, hres⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hres
    obtain ⟨i9, hi9, hres⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hres
    obtain ⟨o, ho, hres⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hres
    have hon : o = none := by
      have h' := Result.ok_injective hres
      cases o <;> simp [core.option.Option.is_none] at h' ⊢
    rw [hon] at ho
    have h7v : i7.val = m.val := BeamcProofs.SsaSym.Ext.cast_usize_val hi7
    have h8v : i8.val = fn.val := BeamcProofs.SsaSym.Ext.cast_usize_val hi8
    have h9v : i9.val = nr.val := BeamcProofs.SsaSym.Ext.cast_usize_val hi9
    have hs2' : atoms.val[m.val]? = some s2 := by
      obtain ⟨l, e0⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hs2
      simp only [h7v] at l e0
      exact List.getElem?_eq_some_iff.mpr ⟨l, e0.symm⟩
    have hs4' : atoms.val[fn.val]? = some s4 := by
      obtain ⟨l, e0⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hs4
      simp only [h8v] at l e0
      exact List.getElem?_eq_some_iff.mpr ⟨l, e0.symm⟩
    have hs3v : s3.val = beamc_core.utf8Bytes (atomName m.val) := by
      rw [← hat m.val s2 hs2']
      unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref at hs3
      split at hs3
      · rw [← Result.ok_injective hs3]; exact Slice.from_val _ _
      · simp at hs3
    have hs5v : s5.val = beamc_core.utf8Bytes (atomName fn.val) := by
      rw [← hat fn.val s4 hs4']
      unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref at hs5
      split at hs5
      · rw [← Result.ok_injective hs5]; exact Slice.from_val _ _
      · simp at hs5
    have hna := arg_row_from_none_not_argBuiltin hs3v hs5v ho
    rwa [h9v] at hna
  unfold mach_verify.segprod.packed_tail_apply_ok at hpk
  obtain ⟨i1, hi1, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
  by_cases c1 : i1 >= Slice.len atoms
  · rw [if_pos c1] at hpk; simp at hpk
  rw [if_neg c1] at hpk
  obtain ⟨i2, hi2, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
  by_cases c2 : i2 >= Slice.len atoms
  · rw [if_pos c2] at hpk; simp at hpk
  rw [if_neg c2] at hpk
  obtain ⟨i4, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
  by_cases c3 : nr > i4
  · rw [if_pos c3] at hpk; simp at hpk
  rw [if_neg c3] at hpk
  obtain ⟨i5, hi5, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
  have h5v : i5.val = m.val := BeamcProofs.SsaSym.Ext.cast_usize_val hi5
  obtain ⟨sm, hsm, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
  obtain ⟨b0, hb0, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
  have hsm' : atoms.val[m.val]? = some sm := by
    obtain ⟨l, e0⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hsm
    simp only [h5v] at l e0
    exact List.getElem?_eq_some_iff.mpr ⟨l, e0.symm⟩
  cases b0
  · rw [if_neg Bool.false_ne_true] at hpk
    refine ⟨?_, htail_none hpk⟩
    rintro ⟨n1, -, -⟩
    have hsm_eq : sm = "erlang" := (hat m.val sm hsm').trans n1
    have h' := Result.ok_injective hb0.symm
    have hbytes : beamc_core.utf8Bytes sm = (toStr "erlang").val := by
      rw [hsm_eq]; first | rfl | decide +kernel
    simpa [hbytes] using h'
  · rw [if_pos rfl] at hpk
    obtain ⟨i6, hi6, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
    have h6v : i6.val = fn.val := BeamcProofs.SsaSym.Ext.cast_usize_val hi6
    obtain ⟨sf, hsf, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
    obtain ⟨b1, hb1, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
    have hsf' : atoms.val[fn.val]? = some sf := by
      obtain ⟨l, e0⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hsf
      simp only [h6v] at l e0
      exact List.getElem?_eq_some_iff.mpr ⟨l, e0.symm⟩
    cases b1
    · rw [if_neg Bool.false_ne_true] at hpk
      refine ⟨?_, htail_none hpk⟩
      rintro ⟨-, n2, -⟩
      have hsf_eq : sf = "apply" := (hat fn.val sf hsf').trans n2
      have h' := Result.ok_injective hb1.symm
      have hbytes : beamc_core.utf8Bytes sf = (toStr "apply").val := by
        rw [hsf_eq]; first | rfl | decide +kernel
      simpa [hbytes] using h'
    · rw [if_pos rfl] at hpk
      by_cases h2 : nr = 2#u32
      · rw [if_pos h2] at hpk; simp at hpk
      rw [if_neg h2] at hpk
      by_cases h3 : nr = 3#u32
      · rw [if_pos h3] at hpk; simp at hpk
      rw [if_neg h3] at hpk
      refine ⟨?_, htail_none hpk⟩
      rintro ⟨-, -, h2' | h3'⟩
      · exact h2 (UScalar.eq_of_val_eq h2')
      · exact h3 (UScalar.eq_of_val_eq h3')

/-- **What a static packed-MFA tail call (`B_TAIL_APPLY` with `[m, f]` imm) did** (`StepFacts.out` there). -/
theorem out_staticTail (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
    (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) (epo : EpochOpens R)
    (pwo : RetsOpen R) {names : List String} {pid : EntityId} (BL : BifLink P names pid)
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
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) (pk : ProcKeep σs σ1) {f n : U32} (hcop : cl.op = .CallFunc f n)
    (hf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f)
    (hbif : ∀ op imm xs roots ws, cl.r = .Ok (.Step (.Barrier op imm xs roots) ws) →
      op = mach_verify.segprod.B_CALL_BIF)
    (hta : ∀ {a : SymStep} {barOp : U32} {imm0 : alloc.vec.Vec U64}
      {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc},
      ((P.X g).segs.val[ci.val]?.bind fun s => s.steps.val[y.2.2.1.step.val]?) = some a →
      a.kind = .Barrier barOp imm0 xs ro → barOp ≠ mach_verify.segprod.B_CALL_BIF) :
    RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
      (movePc (R.T.st k.1) cl.pos.val) := by
  have F := S.fn g hg
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  have e0 : P.arch.retReg = 0 := by rw [x86]; rfl
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  have ft : (movePc (R.T.st k.1) cl.pos.val).func = g := fk
  have hth := S.thunk f hf
  obtain ⟨hlt, hin', hB, nB⟩ := macro_at r hop he
  have hin : InLen R.T.len k.1 := hin'.le (Nat.le_of_lt hlt)
  have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  obtain ⟨hs, -⟩ := id A.bar
  have hT : TailRes (P.W g) cl := by
    have ne := F.table.noErr ci hs
    rcases BeamcProofs.RouteB.Checker.EventTgt.rt_answer A.call ne (.inr (.inr ⟨f, n, hcop⟩)) with ⟨_, ws, hr⟩ | ⟨hr, -⟩
    · exfalso
      obtain ⟨_, a0, _, _, _, _, ha0, hk0, -⟩ := A.bar
      have I := F.table.inv ci hs
      have e := cl.eq
      rw [hr, hcop] at e
      obtain ⟨op, imm, args, roots, rfl⟩ := BeamcProofs.CertCheck.SegprodTrace.callFunc_bar e _ _ rfl
      obtain ⟨_, _, _, _, _, _, _, _, _, h6, _, _, _, _, _, hcb, -⟩ :=
        BeamcProofs.RouteB.E2.one_op_applyMfaPacked_barrier hf e (hbif op imm args roots ws hr)
      obtain ⟨hk', -, -⟩ := BeamcProofs.RouteB.Checker.GuardPreRun.kind_of_step I A.call ha0 hr (congrArg (fun p => p.steps) h6)
      have hstep : ((P.X g).segs.val[ci.val]?.bind fun s => s.steps.val[y.2.2.1.step.val]?) = some a0 := by
        simp [List.getElem?_eq_getElem hs, ha0]
      exact hta hstep hk' hcb
    · exact BeamcProofs.RouteB.Checker.EventTgt.tailRes_of hr (.inl ⟨_, _, hf, hcop⟩)
  -- the row
  have next := S.prod.next _ (.inl rfl)
  have coll : (P.tbl.row (.thunk .applyMfaPacked)).collects = true := by
    obtain ⟨thunkOf, unpack', exportOf', htbl⟩ := S.tbl
    rw [htbl]; rfl
  have hopP : P.prog.opAt g cl.pos.val = some (.CallFunc f n) := by
    simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]
    exact cl.atOp.trans (congrArg some hcop)
  have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.thunk .applyMfaPacked) := by
    simp [MachEv.AbiTable.calleeAt, hopP, hth]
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
  have hm := r.mem k.1 hin
  have al8 := hm.al8
  have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → (R.T.st k.1).proc.ctxAddrs y = false := fun a h1 h2 y hy1 hy2 =>
      hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)
  have key1 : ∀ (a1 : U8) (kk : U64), cl.pB.ri.args.val[1]? = some a1 →
      mach_verify.segprod.const_before (P.W g).mf cl.pos a1 = ok (some kk) →
      P.arch.arg (R.T.st k.1).m 1 = kk.bv := by
    intro a1 kk h1 h2
    have h := BeamcProofs.RouteB.Checker.GuardPreRun.arg1_run (σ := R.T.st) (ev := R.T.ev) (n := j) (g := g)
      (fun q hq => R.T.step q (hinj.le (by omega))) init
      (by rw [hsj]; exact stack.1.1) (by rw [hsj]; exact fk) (S.facts g hg).code (c := cl)
      (congrArg (fun s => s.m.pc) hsj) hcop (F.args _ _ cl A.call)
      (cs.run.noPoll_at_of (op := cl.op)
        (by rw [hsj, fk]; simp [MachEv.Prog.opAt, (S.facts g hg).code, movePc, MState.goto, cl.atOp])
        (by rw [hcop]; simp)) h1 h2
    rw [hsj] at h; exact h
  obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0, args0, H⟩ :=
    bar_here S hg hp hx hl hk hI A ra
  have hta_of : ∀ {pi' ci' : Usize} {ar0' : BeamcCore.Opt.ssa_sym.sym.Arena} {w0' : U64} {t' : List (Nat × Nat)}
      {y' : WState} {psT' ps'' : certcheck_mach.path_check.P} {lits' : certcheck_word.Lits}
      {ar' ar2' : BeamcCore.Opt.ssa_sym.sym.Arena} {st' st2' : certcheck_mach.MState}
      {cur' cur2' : certcheck_mach.Cursor} {step' op' : U32} {imm' : alloc.vec.Vec U64}
      {args' : alloc.vec.Vec U32}
      (H' : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi' ci' ar0' w0' t' y' psT' ps'' lits' ar' ar2'
        st' st2' cur' cur2' step' op' imm' args' cl), op' = mach_verify.segprod.B_TAIL_APPLY := by
    intro pi' ci' ar0' w0' t' y' psT' ps'' lits' ar' ar2' st' st2' cur' cur2' step' op' imm' args' H'
    obtain ⟨_, a', ha'⟩ := BeamcProofs.RouteB.Checker.BarTgtRun.barrier_at H'.iter
    obtain ⟨first', -⟩ := BeamcProofs.RouteB.Checker.CallHomes.bar_at H'
    obtain ⟨_, _, _, _, _, barOp', imm'', xs'', ro'', _, _, -, -, -, -, -, hk', -, admDisj, -⟩ :=
      BeamcProofs.RouteB.Checker.GuardPreRun.resolver_step (F.table.inv ci' H'.hs) (F.table.noErr ci' H'.hs)
        H'.call hf hcop ha' first' (fun _ _ _ _ _ hr => by rw [hT.1] at hr; cases hr)
    obtain ⟨hopE, -⟩ := BeamcProofs.RouteB.Checker.GuardPreRun.iter_args H'.iter ha' hk'
    obtain ⟨piR, ar0R, w0R, tR, chR, raR, hnR⟩ := ra
    obtain ⟨ch', hn'⟩ := H'.here
    obtain ⟨eci, estep⟩ := BeamcProofs.RouteB.Checker.CallResume.same_step H'.run raR hn' hnR
    have hstep : ((P.X g).segs.val[ci.val]?.bind fun s => s.steps.val[y.2.2.1.step.val]?) = some a' := by
      rw [← eci, ← estep]
      simp [List.getElem?_eq_getElem H'.hs, ha']
    rcases admDisj with ⟨hcb', -⟩ | ⟨hta', -⟩
    · exact absurd hcb' (hta hstep hk')
    · exact hopE.trans hta'
  obtain ⟨a, immB, xs, ro, σ1', tr1', m, fn, nr, vs, ha, BS, run', stop', md, safe, srcTail, -, key, hpk, h16, same⟩ :=
    staticTail_pair R0 S hg G K H hcop hf (hta_of H) al8 hnc key1
  obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
  rw [eσ] at md safe srcTail
  have free : σ1.frame.caught = none := staticTail_free srcTail md (by
    rw [e5]
    exact pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk)
  have srcTail0 := srcTail
  · have small : nr.val < abiReal.xMax := by simp [abiReal]; omega
    have vlen : vs.length = nr.val := by
      have h := List.Forall₂.length_eq same
      simpa using h.symm
    obtain ⟨hneApply, notArg⟩ := packed_tail_apply_ok_facts (fun i s h => (K.atoms g hg i s h).symm) hpk
    have notApply : (P.X g).runtime.isApply m.val fn.val vs.length = false :=
      Runtime.isApply_false_of_names (names := names) (by rw [e4]; exact BL.rtNames) (by
        rw [vlen]
        rintro ⟨hm', hf', ha'⟩
        exact hneApply ⟨by rw [BL.atoms m.val, List.getD_eq_getElem?_getD, hm']; rfl,
          by rw [BL.atoms fn.val, List.getD_eq_getElem?_getD, hf']; rfl, ha'⟩)
    have ah1 : Ahead P.runtime P.arch P.prog σ1 (movePc (R.T.st k.1) cl.pos.val) :=
      stack.2.2.1.keep pk.world pk.mailbox pk.pid rfl rfl rfl (BeamcProofs.CertCheck.CutWalk.viewLe_refl _)
    have key_at : ∀ {w₁ : World} {s1 : MachEv.State World} {tr : Trace},
        MachEv.resolveMfa P.arch abiReal P.prog P.runtime exportOf (movePc (R.T.st k.1) cl.pos.val) tr w₁ s1 m.val
          fn.val nr.val → True := fun _ => trivial
    by_cases raised : ∃ i, k.1 ≤ i ∧ i < k'.1 ∧ R.T.st i = movePc (R.T.st k.1) cl.pos.val ∧ AtResolver P (R.T.st i) ∧
        (R.T.st (i + 1)).m.regs P.arch.retReg = 0
    · obtain ⟨i, -, hik, hsi, atR, hz⟩ := raised
      rw [hsi] at atR
      have hcalS : P.tbl.calleeAt P.prog (movePc (R.T.st k.1) cl.pos.val).func
          (movePc (R.T.st k.1) cl.pos.val).m.pc = some (.thunk .applyMfaPacked) := by
        rw [ft]; exact hcal
      have sat := (BeamcProofs.Sim.F0.step_call' (by rw [hsi]; exact hcalS) (R.T.step i (hin'.le hik))).2
      rw [hsi] at sat
      obtain ⟨w₁, hh⟩ := RtOutResolver.resolver_holds sat K.sem key small
      simp only [MachEv.resolveMfa] at hh
      obtain ⟨-, -, hh⟩ := hh
      have hn : StackLand P.code σ1 := stack.2.2.2.2.1.keep pk.handlers pk.stack
      have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
        obtain ⟨_, _, _, _, _, -, -, hcr, -⟩ := BS.clob
        have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BS.noNone
          fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
        rw [x86] at fr
        exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H ha BS.kind BS.col fr
      have coll : (P.tbl.row (.thunk .applyMfaPacked)).collects = true := by
        obtain ⟨thunkOf, unpack', exportOf', htbl⟩ := S.tbl
        rw [htbl]; rfl
      refine .resolver ⟨atR, ?_, RetSiteOf.not_stepAt_resolver (by rw [ft]; exact F.table) S.uniq atR, fun cal h => ?_⟩
        fun q hq hkq => ?_
      · obtain ⟨ops, pcs', h1, h2, h3, h4, h5, h6⟩ := BL.res g cl.pos.val f n hopP hth
        refine ⟨ops, pcs', ⟨h1, ?_, ?_, h4, stack.1.2, ?_⟩, h5, h6⟩
        · show P.prog.funcs[(R.T.st k.1).func]? = some ops; rw [fk]; exact h2
        · show PropCode P.arch P.prog (R.T.st k.1).func ops pcs'; rw [fk]; exact h3
        · exact callers k.1 cl.pos.val (.thunk .applyMfaPacked) hin (by rw [fk]; exact hcal) (fun h => h)
      · obtain rfl : cal = .thunk .applyMfaPacked := Option.some.inj (h.symm.trans hcalS)
        by_cases adm : F0Builtin (P.prog.atomName m.val) (P.prog.atomName fn.val) nr.val
        · obtain ⟨-, buX, flX, ahX, modX, -, sameX⟩ :=
            own_ctx S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) md A.pos.1 ah1 adm vlen same
          rw [ite_eq_left (Or.inl adm)] at hh
          obtain ⟨us, outcome, repr, -, hstep, ans⟩ := hh
          cases outcome with
          | returned v => exact absurd (ans.1.symm.trans hz) BL.xret0
          | raised e =>
            refine CutUnwindEntry.rowRaises_packed K.sem ?_ ?_
            · intro m' f' a' hkey
              have e := key.symm.trans hkey
              simp only [Option.some.injEq, Prod.mk.injEq] at e
              obtain ⟨rfl, rfl, rfl⟩ := e
              exact ⟨small, adm⟩
            · intro m' f' a' vals outcome w₂ evs hkey hrepr hst
              have e := key.symm.trans hkey
              simp only [Option.some.injEq, Prod.mk.injEq] at e
              obtain ⟨rfl, rfl, rfl⟩ := e
              rw [argsRepr_functional hrepr repr] at hst
              have ho := hstep.symm.trans hst
              simp only [Prod.mk.injEq] at ho
              obtain ⟨ho, -, hev⟩ := ho
              have reprX : ArgsRepr (heapView (P.X g).arch (P.X g).prog (movePc (R.T.st k.1) cl.pos.val))
                  ((List.range nr.val).map fun j => xWord abiReal (movePc (R.T.st k.1) cl.pos.val) j) us := by
                rw [eA, eP]; exact repr
              have stepX : (P.X g).runtime.bifStep (movePc (R.T.st k.1) cl.pos.val).proc.world
                  ((P.X g).prog.modAtom (movePc (R.T.st k.1) cl.pos.val).func) m.val fn.val us =
                    (.raised e, w₁, R.T.ev i) := by
                rw [e4, eP]; exact hstep
              obtain ⟨trs, pr, t1, -, rf⟩ := staticTail_raised_from srcTail0 md
                (by rw [e4, vlen]; exact BL.notApply _ _ _ adm) buX hn.frame flX.1 (by rw [vlen]; exact flX.2)
                ahX modX (by rw [vlen]; exact sameX) (by rw [vlen]; exact reprX) stepX
              rw [e4, e5] at rf
              exact ⟨e, trs, { σ1 with process := pr }, ho.symm, t1, rf⟩
        · rw [if_neg fun h => h.elim adm notArg] at hh
          cases he : exportOf m.val fn.val nr.val with
          | some entry =>
            rw [he] at hh
            exact absurd (hh.2.2.1.symm.trans hz) (AL.nonzero m.val fn.val nr.val _ he)
          | none =>
            rw [he] at hh
            have hnotf := hh.2.2.2.2
            have hundef : (P.X g).code.exports m.val fn.val vs.length = .undefined := by
              rw [e5, vlen]; exact AL.missing m.val fn.val nr.val adm he hnotf
            obtain ⟨trs, pr, t1, -, rf⟩ := staticTail_undef_from srcTail0 md hn.frame notApply hundef
            rw [e4, e5] at rf
            refine ⟨by rw [K.sem]; nofun, fun tr σt' hrs => ?_⟩
            obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁', hS, -⟩ := hrs
            rw [K.sem] at hS
            simp only [MachEv.RowSem.holds] at hS
            obtain ⟨m', f', a', hkey, hS⟩ := hS
            have e := key.symm.trans hkey
            simp only [Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, rfl⟩ := e
            simp only [small, ↓reduceIte, MachEv.resolveMfa] at hS
            obtain ⟨-, -, hS⟩ := hS
            rw [if_neg fun h => h.elim adm notArg, he] at hS
            obtain ⟨htr, -, hret, exc, -⟩ := hS
            exact ⟨hret, ⟨.error, .atom atomUndef, .nil⟩, trs, { σ1 with process := pr },
              t1.trans (by rw [htr]; rfl), rf, exc⟩
      · -- the callers at the row's end
        obtain ⟨pr, trs, e, tn, rz, eff⟩ : ∃ pr trs e, e.stacktrace = .nil ∧
            RaisesFrom P.runtime P.code σ1 trs e { σ1 with process := pr } ∧
            ∀ {tr : Trace} {s1 : MachEv.State World} w₂,
              MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (P.tbl.row (.thunk .applyMfaPacked)).sem
                (movePc (R.T.st k.1) cl.pos.val) tr w₂ s1 →
              EffectAhead P.runtime P.prog.f0Adm (movePc (R.T.st k.1) cl.pos.val).proc.pid σs
                { σ1 with process := pr } (movePc (R.T.st k.1) cl.pos.val).proc.world w₂ := by
          by_cases adm : F0Builtin (P.prog.atomName m.val) (P.prog.atomName fn.val) nr.val
          · obtain ⟨-, buX, flX, ahX, modX, hmod, sameX⟩ :=
              own_ctx S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) md A.pos.1 ah1 adm vlen same
            rw [ite_eq_left (Or.inl adm)] at hh
            obtain ⟨us, outcome, repr, -, hstep, ans⟩ := hh
            cases outcome with
            | returned v => exact absurd (ans.1.symm.trans hz) BL.xret0
            | raised e =>
              have reprX : ArgsRepr (heapView (P.X g).arch (P.X g).prog (movePc (R.T.st k.1) cl.pos.val))
                  ((List.range nr.val).map fun j => xWord abiReal (movePc (R.T.st k.1) cl.pos.val) j) us := by
                rw [eA, eP]; exact repr
              have stepX : (P.X g).runtime.bifStep (movePc (R.T.st k.1) cl.pos.val).proc.world
                  ((P.X g).prog.modAtom (movePc (R.T.st k.1) cl.pos.val).func) m.val fn.val us =
                    (.raised e, w₁, R.T.ev i) := by
                rw [e4, eP]; exact hstep
              obtain ⟨trs, pr, -, called, rz⟩ := staticTail_raised_from srcTail0 md
                (by rw [e4, vlen]; exact BL.notApply _ _ _ adm) buX hn.frame flX.1 (by rw [vlen]; exact flX.2)
                ahX modX (by rw [vlen]; exact sameX) (by rw [vlen]; exact reprX) stepX
              rw [e4] at called
              rw [e4, e5] at rz
              refine ⟨pr, trs, e, ans.2.2.2, rz, fun {tr s1} w₂ hh2 => ?_⟩
              rw [K.sem] at hh2
              obtain ⟨m', f', a', key', hh2⟩ := hh2
              have ek := key.symm.trans key'
              simp only [Option.some.injEq, Prod.mk.injEq] at ek
              obtain ⟨rfl, rfl, rfl⟩ := ek
              rw [if_pos small] at hh2
              obtain ⟨-, -, hh2⟩ := hh2
              rw [if_pos (Or.inl adm)] at hh2
              obtain ⟨us', outcome', repr', call', step', -⟩ := hh2
              exact effect_of_call pk called
                ⟨us', outcome', by simpa using (List.Forall₂.length_eq repr').symm, call', repr', step'⟩
                adm hmod same
          · rw [if_neg fun h => h.elim adm notArg] at hh
            cases he : exportOf m.val fn.val nr.val with
            | some entry =>
              rw [he] at hh
              exact absurd (hh.2.2.1.symm.trans hz) (AL.nonzero m.val fn.val nr.val _ he)
            | none =>
              rw [he] at hh
              have hnotf := hh.2.2.2.2
              have hundef : (P.X g).code.exports m.val fn.val vs.length = .undefined := by
                rw [e5, vlen]; exact AL.missing m.val fn.val nr.val adm he hnotf
              obtain ⟨trs, pr, -, keep, rz⟩ := staticTail_undef_from srcTail0 md hn.frame notApply hundef
              rw [e4, e5] at rz
              refine ⟨pr, trs, ⟨.error, .atom atomUndef, .nil⟩, rfl, rz, fun {tr s1} w₂ hh2 => ?_⟩
              rw [K.sem] at hh2
              obtain ⟨m', f', a', key', hh2⟩ := hh2
              have ek := key.symm.trans key'
              simp only [Option.some.injEq, Prod.mk.injEq] at ek
              obtain ⟨rfl, rfl, rfl⟩ := ek
              rw [if_pos small] at hh2
              obtain ⟨-, -, hh2⟩ := hh2
              rw [if_neg fun h => h.elim adm notArg, he] at hh2
              exact effect_of_quiet (pk.trans keep) hh2.2.1
        have hin1 : InLen R.T.len (q + 1) := hkq ▸ hin'
        have satq := (BeamcProofs.Sim.F0.step_call' (by rw [hq]; exact hcalS) (R.T.step q hin1)).2
        rw [hq] at satq
        have cbq := CallContract.rowSat_callBack satq next hereS.extra
        have hereq : RunHere P dep (R.T.st (q + 1)) := here _ hin1 cbq.running
        have fq : (R.T.st (q + 1)).func = g := cbq.func.trans fk
        have pq : (R.T.st (q + 1)).m.pc = cl.pos.val + 1 := cbq.pc
        have upq : dep (R.T.st (q + 1)).func (R.T.st (q + 1)).m.pc = true := by
          rw [fq, pq]
          exact (cs.run.depth.next _ _ _ hopP (by unfold BeamcProofs.Top.DepthKeeping; simp)).trans
            (cs.run.depth.callFunc _ _ _ _ hopP)
        have ownq : ∀ a, SiteOk P.arch abiReal P.prog a →
            Kept P.arch abiReal P.prog a (movePc (R.T.st k.1) cl.pos.val) →
            Kept P.arch abiReal P.prog a (R.T.st (q + 1)) := fun a sa ka => by
          have fc := S.ret.fc
          have sat' := satq
          rw [x86] at fc sa ka sat' ⊢
          exact KeptStep.kept_row cs.run cs.probe (tblFacts_of S x86) (limFacts_of S) fc hereS.frames hereS.probe
            hereq.probe hereS.heap.sep hereS.extra hcalS next (by rw [K.sem]; rfl) sat' sa ka
        have stackq : StackR P abiReal R row ks { σ1 with process := pr } (R.T.st (q + 1)) :=
          stack_past S x86 BL (hpid k.1 hin) rfl hereS next (by rw [K.sem]; nofun) (by rw [K.sem]; rfl) satq
            ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩ ownq stack pk rfl id free (.of_eq rfl)
            (fun w₂ h => eff w₂ h)
        have entq := GcRun.entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcalS next satq homes
          (fun h => by rw [coll] at h; cases h) stack.2.1 entC
        have len : (R.T.st k.1).frames.length ≤ (R.T.st k'.1).frames.length := by
          rw [hkq]
          exact Nat.le_of_eq (congrArg List.length cbq.frames).symm
        have pendq := Pending.pend_hop S.ret.nr r.B hop len pend
        rw [hkq] at pendq
        exact unwStacked_here S x86 cs hereq (.inl upq) rz tn (by rw [← e4, ← e5]; exact safe) stackq entq pendq
    · -- the resolver ran a builtin or found an export
      have ret : ∀ i, k.1 ≤ i → i < k'.1 → R.T.st i = movePc (R.T.st k.1) cl.pos.val → AtResolver P (R.T.st i) →
          (R.T.st (i + 1)).m.regs P.arch.retReg ≠ 0 := fun i h1 h2 h3 h4 h5 => raised ⟨i, h1, h2, h3, h4, h5⟩
      obtain ⟨j1, V⟩ := RtOutResolver.went_tail S r x86 hg hlt hin' hB nB br A hT ret
      have hi1 : InLen R.T.len (j1 + 1) := hin'.le (by have := V.hi; omega)
      have hev : ev = R.T.ev j1 := by
        rcases id hop with ⟨h, -⟩ | ⟨-, -, -, -, -, -, h⟩
        · exact absurd he (Nat.ne_of_lt h)
        · rw [h]
          exact RtOutResolver.evs_at R.T V.lo (by have := V.hi; omega) hin' (fun m a b => (V.pass m a b).call)
            fun m a b => (V.mid m a b).quiet
      have sat := (BeamcProofs.Sim.F0.step_call' (c := .thunk .applyMfaPacked) (by rw [V.here, ft]; exact hcal)
        (R.T.step j1 hi1)).2
      rw [V.here] at sat
      have PP := V.past
      have cb0 := CallContract.rowSat_callBack sat next hereS.extra
      obtain ⟨w₁, hh⟩ := RtOutResolver.resolver_holds sat K.sem key small
      simp only [MachEv.resolveMfa] at hh
      obtain ⟨-, -, hh⟩ := hh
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
      have xw : ∀ j, j < 16 → xWord abiReal (R.T.st k'.1) j = xWord abiReal (R.T.st (j1 + 1)) j := by
        intro j hj
        rw [xWord_lt (Nat.lt_of_lt_of_le hj S.call.xr), xWord_lt (Nat.lt_of_lt_of_le hj S.call.xr)]
        unfold ctxWord; rw [hm, PP.proc]
      have exit : AtTailExit P (R.T.st k'.1) := by
        refine ⟨cl.pos, ?_, ⟨.thunk .applyMfaPacked, by rw [fE]; exact hcal, .inl rfl⟩, .inl hpcE⟩
        rw [fE]
        exact (MacroPred.tail_mfa_at_congr ((F.table.inv ci hs).ok _ _ A.call).pb.2 _ _).symm.trans (tailRes_mfa hT)
      have xretW : (R.T.st (j1 + 1)).m.regs P.arch.retReg = P.prog.xret →
          tailResult (P.X g) (R.T.st k'.1) = ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0) := by
        intro h
        rw [tailResult_xret (X := P.X g) (σ := R.T.st k'.1) (by rw [eA, eP, hr]; exact h), F.mabi]
        unfold ctxWord; rw [hm, PP.proc]
      have atR : AtResolver P (movePc (R.T.st k.1) cl.pos.val) :=
        ⟨⟨.thunk .applyMfaPacked, by rw [ft]; exact hcal, .inl rfl⟩, cl.pos, rfl, .inr (by
          rw [ft]
          exact (MacroPred.tail_mfa_at_congr ((F.table.inv ci hs).ok _ _ A.call).pb.2 _ _).symm.trans (tailRes_mfa hT))⟩
      have hv : ∃ v, FullRepr (heapView P.arch P.prog (R.T.st k'.1)) (tailResult (P.X g) (R.T.st k'.1)) v := by
        by_cases adm : F0Builtin (P.prog.atomName m.val) (P.prog.atomName fn.val) nr.val
        · rw [if_pos (Or.inl adm)] at hh
          obtain ⟨us, outcome, repr, -, hstep, ans⟩ := hh
          cases outcome with
          | raised e => exact absurd ans.1 (ret j1 V.lo (by have := V.hi; omega) V.here (by rw [V.here]; exact atR))
          | returned v => exact ⟨v, by rw [xretW ans.1, view]; exact ans.2⟩
        · rw [if_neg fun h => h.elim adm notArg] at hh
          cases he : exportOf m.val fn.val nr.val with
          | none =>
            rw [he] at hh
            exact absurd hh.2.2.1 (ret j1 V.lo (by have := V.hi; omega) V.here (by rw [V.here]; exact atR))
          | some entry =>
            rw [he] at hh
            obtain ⟨h1, -, at_, -⟩ := AL.function m.val fn.val nr.val _ adm he
            have ne : (R.T.st k'.1).m.regs (P.X g).arch.retReg ≠ (P.X g).prog.xret := by
              rw [eA, eP, hr, hh.2.2.1]; intro e; rw [e, S.xret] at at_; cases at_
            refine ⟨.nil, ?_⟩
            unfold tailResult; rw [ite_eq_right ne]; exact fullRepr_nil
      have named : n ≠ opt_verify.seg.NONE := by
        rcases (cs.run.rowRoots g cl.pos.val _ hcal (.inl coll)).1 with ⟨f', n', h, hn⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩
        · cases Option.some.inj (h.symm.trans hopP)
          exact fun e => hn (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
        · cases h.symm.trans hopP
        · cases h.symm.trans hopP
      have up : dep g cl.pos.val = true := cs.run.depth.callFunc _ _ _ _ hopP
      have CL := cutLabels_of (S.facts g hg) F.entry
      obtain ⟨land, own1, ent, tgt⟩ := RtOutResolver.back_resolver R0 S r x86 hg G B hmf frame cs epo pwo here hop
        trav ep hI hp hx hl hk arm stack A he ra hereS hcal next coll ⟨by nofun, by nofun⟩ (.inl ⟨f, hcop⟩) named up V
        (noFail_op ho (by nofun)) hv
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H' => by
          obtain ⟨a, immB, xs, ro, _, _, _, _, _, _, ha, BS, -, -, -, -, -, resTy, -⟩ :=
            staticTail_pair R0 S hg G K H' hcop hf (hta_of H') al8 hnc key1
          exact ⟨a, _, immB, xs, ro, ha, BS,
            by unfold mach_verify.segprod.B_TAIL_APPLY certcheck_mach.path_check.B_PRIM; decide, resTy⟩)
        fun ci hs y y' a tpc sT spR ctxR => by
          refine ⟨tgtPc_tailResolver (τ := trajOf R) r.frames r.pc S.prod F.table S.shared hg S.thunk CL hlt hin' hB
            nB br hs tpc sT spR ctxR hT ret, ?_⟩
          have e1 : (resultIn (P.X g) (R.T.st k'.1)).m =
              (R.T.st k'.1).m.set 0 (tailResult (P.X g) (R.T.st k'.1)) := by
            show (R.T.st k'.1).m.set (P.X g).arch.retReg (tailResult (P.X g) (R.T.st k'.1)) = _
            rw [eA, e0]
          rw [RtOutResolver.seen_tail F.table hs sT hT, e1]; rfl
      have atT : AtTail (P.X g) σ1 := staticTail_atTail srcTail0
      have after : ∀ pr : Process World, (∀ w₂,
          MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (.applyMfa (.packed unpack) exportOf)
            (movePc (R.T.st k.1) cl.pos.val) (R.T.ev j1) w₂ (R.T.st (j1 + 1)) →
          BeamcProofs.CertCheck.WorldAhead.EffectAhead P.runtime P.prog.f0Adm (R.T.st k.1).proc.pid σs
            { σ1 with process := pr } (movePc (R.T.st k.1) cl.pos.val).proc.world w₂) →
          StackR P abiReal R row ks { σ1 with process := pr } (R.T.st k'.1) := fun pr eff =>
        RtOutResolver.stack_past S x86 BL (hpid k.1 hin) rfl hereS next (by rw [K.sem]; nofun) (by rw [K.sem]; rfl)
          sat PP own1 stack pk rfl id free (.of_eq rfl) fun w₂ h => eff w₂ (by rw [K.sem] at h; exact h)
      by_cases adm : F0Builtin (P.prog.atomName m.val) (P.prog.atomName fn.val) nr.val
      · rw [if_pos (Or.inl adm)] at hh
        obtain ⟨us, outcome, repr, -, hstep, ans⟩ := hh
        cases outcome with
        | raised e => exact absurd ans.1 (ret j1 V.lo (by have := V.hi; omega) V.here (by rw [V.here]; exact atR))
        | returned v =>
          obtain ⟨-, buX, flX, ahX, modX, hmod, sameX⟩ :=
            own_ctx S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) md A.pos.1 ah1 adm vlen same
          have hw : FullRepr (heapView P.arch P.prog (R.T.st k'.1)) (tailResult (P.X g) (R.T.st k'.1)) v := by
            rw [xretW ans.1, view]; exact ans.2
          have back : BifBack P.arch P.prog P.runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1) (R.T.ev j1) w₁
              (fun j => xWord abiReal (movePc (R.T.st k.1) cl.pos.val) j)
              (tailResult (P.X g) (R.T.st k'.1)) m.val fn.val nr.val us v :=
            ⟨by simpa using (List.Forall₂.length_eq repr).symm,
              Or.inl (by simpa [show us.length = nr.val by simpa using (List.Forall₂.length_eq repr).symm] using adm),
              repr, hstep, hw⟩
          have backX : BifBack (P.X g).arch (P.X g).prog (P.X g).runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1)
              (R.T.ev j1) w₁ (fun j => xWord abiReal (movePc (R.T.st k.1) cl.pos.val) j)
              (tailResult (P.X g) (R.T.st k'.1)) m.val fn.val nr.val us v := by
            rw [eA, eP, e4]; exact back
          rcases srcTail0 with ⟨-, b, sb, us, code, hb, hbif, pcs, reads⟩ | ⟨b, sb, mv, fv, us, ar⟩
          · obtain ⟨pr, gone, called, ts⟩ :=
              BeamcProofs.CertCheck.BifReturn.tailBif_both code hb md pcs safe hbif reads
                (by rw [e4, vlen]; exact BL.notApply _ _ _ adm) buX backX flX.1 flX.2 ahX modX sameX
            rw [e4] at called
            obtain ⟨_, hgone, -⟩ := id gone
            have hQ : Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev σ1 σ1 :=
              Or.inr ⟨atT, rfl, pr, _, ts, congrArg eraseInternalEvents hev, after pr fun w₂ h => by
                obtain ⟨m', f', a', key', h⟩ := h
                have e := key.symm.trans key'; simp only [Option.some.injEq, Prod.mk.injEq] at e
                obtain ⟨rfl, rfl, rfl⟩ := e; simp only [ite_eq_left small, MachEv.resolveMfa] at h
                obtain ⟨-, -, h⟩ := h
                rw [if_pos (Or.inl adm)] at h
                obtain ⟨us', outcome', repr', -, hstep', ans'⟩ := h
                exact effect_of_call pk called ⟨us', outcome', by simpa using (List.Forall₂.length_eq repr').symm,
                  Or.inl (by simpa [show us'.length = nr.val by simpa using (List.Forall₂.length_eq repr').symm] using adm), repr', hstep'⟩ adm hmod same, tailW_xret S.shared hg hgone exit (hr.trans ans.1)⟩
            exact .returned land _ (runs_core (Q := Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev)
              R0 S hg hI H (fun s n h => by rw [hcop] at h; cases h)
              (BeamcProofs.RouteB.Checker.CallResume.notFunArity_func hcop) run stop hQ (fun R' st2 res held hreg => .inl ⟨.inl (callBack_tailBif hb pcs held gone), hreg⟩) tgt) ent
          · obtain ⟨pr, gone, called, ts⟩ :=
              BeamcProofs.RouteB.Checker.ApplyMfaReturn.applyRow_both ar md safe
                (unwrap_of_notApply (by rw [e4, vlen]; exact BL.notApply _ _ _ adm)) buX backX flX.1 flX.2 ahX modX sameX
            rw [e4] at called
            obtain ⟨_, hgone, -⟩ := id gone
            have hQ : Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev σ1 σ1 :=
              Or.inr ⟨atT, rfl, pr, _, ts, congrArg eraseInternalEvents hev, after pr fun w₂ h => by
                obtain ⟨m', f', a', key', h⟩ := h
                have e := key.symm.trans key'; simp only [Option.some.injEq, Prod.mk.injEq] at e
                obtain ⟨rfl, rfl, rfl⟩ := e; simp only [ite_eq_left small, MachEv.resolveMfa] at h
                obtain ⟨-, -, h⟩ := h
                rw [if_pos (Or.inl adm)] at h
                obtain ⟨us', outcome', repr', -, hstep', ans'⟩ := h
                exact effect_of_call pk called ⟨us', outcome', by simpa using (List.Forall₂.length_eq repr').symm,
                  Or.inl (by simpa [show us'.length = nr.val by simpa using (List.Forall₂.length_eq repr').symm] using adm), repr', hstep'⟩ adm hmod same, tailW_xret S.shared hg hgone exit (hr.trans ans.1)⟩
            exact .returned land _ (runs_core (Q := Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev)
              R0 S hg hI H (fun s n h => by rw [hcop] at h; cases h)
              (BeamcProofs.RouteB.Checker.CallResume.notFunArity_func hcop) run stop hQ (fun R' st2 res held hreg => .inl ⟨.inl (callBack_tailBif ar.hb ar.pc held gone), hreg⟩) tgt) ent
      · rw [if_neg fun h => h.elim adm notArg] at hh
        cases he : exportOf m.val fn.val nr.val with
        | none =>
          rw [he] at hh
          exact absurd hh.2.2.1 (ret j1 V.lo (by have := V.hi; omega) V.here (by rw [V.here]; exact atR))
        | some entry =>
          rw [he] at hh
          obtain ⟨h, hh1, at_, hmX, hexp, plen, terms⟩ := AL.function m.val fn.val nr.val _ adm he
          obtain ⟨evs, her, hstep⟩ := staticTail_entered srcTail0 md notApply (pc := (P.X h).base) (by
            rw [e5, vlen]; exact hexp)
          obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ1 (P.X g).runtime 1
          have enter : EnterW P abiReal (R.T.st k'.1) m.val (P.X h).base vs := by
            refine ⟨exit, h, hh1, by rw [hr, hh.2.2.1]; exact at_, hmX, rfl, vlen.trans plen.symm, fun j h1 h3 => ?_⟩
            have hj : j < nr.val := by omega
            rw [terms _ (List.getElem_mem h1)]
            show FullRepr (heapView P.arch P.prog (R.T.st k'.1)) (xWord abiReal (R.T.st k'.1) j) vs[j]
            rw [view, xw j (by omega)]
            have h := (List.forall₂_iff_get.mp same).2 j (by simpa using hj) h3
            exact hh.2.2.2 j hj _ (by simpa [movePc, heapView, xWord, MachEv.xExtraWord, ctxWord, MState.goto] using h)
          have ts : TailStep (P.X g) σ1 (σ1.charge (P.X g).runtime 1).2.process [] := .inl ⟨evs, _, hstep, rfl, her⟩
          have hQ : Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev σ1 σ1 :=
            Or.inr ⟨atT, rfl, _, _, ts, congrArg eraseInternalEvents (hev.trans hh.1), after _ fun w₂ h => by
              obtain ⟨m', f', a', key', h⟩ := h
              have e := key.symm.trans key'; simp only [Option.some.injEq, Prod.mk.injEq] at e
              obtain ⟨rfl, rfl, rfl⟩ := e; simp only [ite_eq_left small, MachEv.resolveMfa] at h
              obtain ⟨-, -, h⟩ := h
              rw [if_neg fun h => h.elim adm notArg, he] at h
              obtain ⟨-, hw₂, -, -⟩ := h
              exact effect_of_quiet (pk.trans ⟨c1, c2, c3, rfl, id, fun _ => id⟩) hw₂,
              tailW_entered S.shared hg hstep enter⟩
          exact .returned land _ (runs_core (Q := Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev)
            R0 S hg hI H (fun s n h => by rw [hcop] at h; cases h)
            (BeamcProofs.RouteB.Checker.CallResume.notFunArity_func hcop) run stop hQ (fun R' st2 res _ hreg => by
              rcases srcTail0 with ⟨-, b, sb, us, code, hb, hbif, pcs, reads⟩ | ⟨b, sb, mv, fv, us, ar⟩
              · exact .inl ⟨.inl (callBack_left hb pcs safe (.inr ⟨_, _, _, _, hstep⟩)), hreg⟩
              · exact .inl ⟨.inl (callBack_left ar.hb ar.pc safe (.inr ⟨_, _, _, _, hstep⟩)), hreg⟩) tgt) ent

end Call

end BeamcProofs.RouteB.Checker.RtOutApplyMfa
