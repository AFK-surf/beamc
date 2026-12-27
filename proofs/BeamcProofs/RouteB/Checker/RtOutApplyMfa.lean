import BeamcProofs.RouteB.Checker.ApplyMfaPreRun
import BeamcProofs.RouteB.Checker.ApplyMfaReturn
import BeamcProofs.RouteB.Checker.RtOutResolver

/-!
# What a dynamic apply's call did, on the run (`StepFacts.out` at `ApplyMfa`; TAIL-APPLY-RUN)

At a `.rtcall` step whose call is `CallRt ApplyMfa` the machine is at a tail resolver's call and the source, some signal
fetches behind, at the paired `TailCallApply`, whose operands the call's words represent (`apply_pair`). The resolver

* answered `0`: `ResolverSite`, the source raising the same exception (`ApplyMfaRaise`), and what the unwinding carries
  from the row's end (`UnwStacked`) by `RtOutRun.unwStacked_here`;
* ran a builtin or found an export: the macro step goes on to the `FrameExit` (`RtOutResolver.went_tail`,
  `back_resolver`), where the source still waits at its row. Its step is owed, and the answer in the return register is
  the one that step needs (`ApplyMfaReturn.tailW_xret`, `tailW_entered`).

`out_tailApply` is `RtcallClause.RtOut` there; the consumer is `RtOutApplyEnter.out_applyMfa`.

Named premises: `RtOutRun.BifLink`, `ResolverKey.Keys` and `callers`, as at the packed resolver, and `ApplyLink`, what
the image and the source's export table say of a name the runtime runs no builtin for.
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
open BeamcProofs.RouteB.Checker.BarTgtRun (BarStep RetsOpen barrier_at)
open BeamcProofs.RouteB.Checker.BranchHopOf (cutLabels_of)
open BeamcProofs.RouteB.Checker.CallClause (BarHere)
open BeamcProofs.RouteB.Checker.CallHomes (bar_at homes_bar)
open BeamcProofs.RouteB.Checker.Callee (homeCsr)
open BeamcProofs.RouteB.Checker.CalleeRun (Kept SiteOk)
open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.RouteB.Checker.CutUnwindEntry (NoHandlers)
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

/-- **What the image says of a name that is no admitted builtin** and of the code after a dynamic apply. An address in
the resolver's export table is not null (`nonzero`) and is the x-entry of a compiled function, of term parameters, that
the source's export table has under that name (`function`); a name the table does not have, and that is not BIF first,
the source's does not have either (`missing`: the resolver returns for no other one, `MachEv.resolveMfa`); the check
after the call is against `0`, folded, and loads the non-value (`code`, as `BifLink.res`); and where the call is no tail
call the StackMap rows after the resolver and after its `CallInd` have the same roots (`rows`: the producer compares the
two safepoints, `segprod.rs` `same_safepoint`). -/
structure ApplyLink (P : WProg World) (exportOf : Nat → Nat → Nat → Option (BitVec 64)) : Prop where
  nonzero : ∀ m f a w, exportOf m f a = some w → w ≠ 0
  function : ∀ m f a w, ¬ F0Builtin (P.prog.atomName m) (P.prog.atomName f) a → exportOf m f a = some w →
    ∃ h, h < P.nfun ∧ P.prog.funcAt w = some h ∧ m = (P.X h).m ∧ P.code.exports m f a = .function (P.X h).base ∧
      (P.X h).f.param_types.val.length = a ∧ ∀ t ∈ (P.X h).f.param_types.val, t = .Term
  missing : ∀ m f a, ¬ F0Builtin (P.prog.atomName m) (P.prog.atomName f) a → exportOf m f a = none →
    ¬ P.prog.bifFirst m f a → P.code.exports m f a = .undefined
  code : ∀ g, g < P.nfun → ∀ ci j (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci j = some cl →
    ∀ n, cl.op = .CallRt .ApplyMfa n →
    ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), pcs.length ∈ P.ulens ∧ P.prog.funcs[g]? = some ops ∧
      PropCode P.arch P.prog g ops pcs ∧ pcs[0]? = some (cl.pos.val + 1) ∧ Loads ops pcs 0 ∧
      ∃ r imm, ops[cl.pos.val + 1]? = some (.CmpRI r imm) ∧ imm.bv.signExtend 64 = 0
  rows : ∀ g, g < P.nfun → ∀ ci j (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci j = some cl →
    ∀ n, cl.op = .CallRt .ApplyMfa n → ¬ TailRes (P.W g) cl →
      P.prog.stackRoots g (cl.pos.val + 1) = P.prog.stackRoots g (cl.pos.val + 4)

/-- `ApplyLink`, where the program has a dynamic apply (`StepsOwed.steps_owed`'s premise). -/
def ApplyOk (P : WProg World) (exportOf : Nat → Nat → Nat → Option (BitVec 64)) : Prop :=
  ∀ g pc n, P.prog.opAt g pc = some (.CallRt .ApplyMfa n) → ApplyLink P exportOf

/-- A program that has none asks nothing of its image. -/
theorem applyOk_of_none {P : WProg World} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (no : ∀ g pc n, P.prog.opAt g pc ≠ some (.CallRt .ApplyMfa n)) : ApplyOk P exportOf :=
  fun g pc n h => absurd h (no g pc n)

/-! ## Both sides of a call that raised -/

/-- A dynamic apply collects. -/
theorem collects_tailApply : certcheck_mach.barrier_collects mach_verify.segprod.B_TAIL_APPLY = ok true := by
  rw [BeamcProofs.CertCheck.BarrierRow.barrier_collects_eq]
  simp (config := { decide := true }) [BeamcProofs.CertCheck.BarrierRow.IsArith, mach_verify.segprod.B_TAIL_APPLY,
    mach_verify.segprod.B_BIFCMP, mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB]

/-- A call with an argument count other than 2 and 3 is no `erlang:apply/2,3`. -/
theorem isApply_arity (runtime : Runtime World) (a f : Nat) {n : Nat} (n2 : n ≠ 2) (n3 : n ≠ 3) :
    runtime.isApply a f n = false := by
  unfold Runtime.isApply
  simp [n2, n3]

/-- **The resolver of terms that answered `0`** for two atoms: an admitted builtin raised, and any other name is not in
the export table and not BIF first. -/
theorem terms_zero {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog} {runtime : Runtime World}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s s' : MachEv.State World} {tr : Trace} {w₁ : World}
    (h : MachEv.RowSem.holds arch abi prog runtime (.applyMfa .terms exportOf) s tr w₁ s') {a f : Nat}
    (rm : FullRepr (heapView arch prog s) (arch.arg s.m 1) (.atom a))
    (rf : FullRepr (heapView arch prog s) (arch.arg s.m 2) (.atom f)) {n : Nat} (arity : (arch.arg s.m 3).toNat = n)
    (small : n < abi.xMax) (xret0 : prog.xret ≠ 0) (nonzero : ∀ w, exportOf a f n = some w → w ≠ 0)
    (zero : s'.m.regs arch.retReg = 0) :
    (F0Builtin (prog.atomName a) (prog.atomName f) n → ∃ us e,
        ArgsRepr (heapView arch prog s) ((List.range n).map fun i => xWord abi s i) us ∧
        runtime.bifStep s.proc.world (prog.modAtom s.func) a f us = (.raised e, w₁, tr) ∧ ExcOf arch abi prog s' e) ∧
      (¬ F0Builtin (prog.atomName a) (prog.atomName f) n → exportOf a f n = none ∧ ¬ prog.bifFirst a f n) := by
  simp only [MachEv.RowSem.holds, arity] at h
  obtain ⟨vm', vf', rm', rf', h⟩ := h
  obtain rfl : FullVal.atom a = vm' := FullRepr.functional rm rm'
  obtain rfl : FullVal.atom f = vf' := FullRepr.functional rf rf'
  simp only [small, ↓reduceIte, MachEv.resolveMfa] at h
  obtain ⟨byName, -, -, h⟩ := h
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · rw [if_pos (Or.inl hb)] at h
    obtain ⟨us, outcome, repr, -, step, ans⟩ := h
    cases outcome with
    | returned v => exact absurd (ans.1.symm.trans zero) xret0
    | raised e => exact ⟨us, e, repr, step, ans.2⟩
  · rw [if_neg fun h => hb (h.elim id byName)] at h
    cases he : exportOf a f n with
    | none =>
      rw [he] at h
      exact ⟨rfl, h.2.2.2.2⟩
    | some entry =>
      rw [he] at h
      exact absurd (h.2.2.1.symm.trans zero) (nonzero _ he)

/-- A dynamic apply that is no tail call collects. -/
theorem collects_callApply : certcheck_mach.barrier_collects mach_verify.segprod.B_CALL_APPLY = ok true := by
  rw [BeamcProofs.CertCheck.BarrierRow.barrier_collects_eq]
  simp (config := { decide := true }) [BeamcProofs.CertCheck.BarrierRow.IsArith, mach_verify.segprod.B_CALL_APPLY,
    mach_verify.segprod.B_BIFCMP, mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB]

/-- **The resolver of terms at an admitted builtin's name** called it. -/
theorem terms_called {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog} {runtime : Runtime World}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s s' : MachEv.State World} {tr : Trace} {w₁ : World}
    (h : MachEv.RowSem.holds arch abi prog runtime (.applyMfa .terms exportOf) s tr w₁ s') {a f : Nat}
    (rm : FullRepr (heapView arch prog s) (arch.arg s.m 1) (.atom a))
    (rf : FullRepr (heapView arch prog s) (arch.arg s.m 2) (.atom f)) {n : Nat} (arity : (arch.arg s.m 3).toNat = n)
    (small : n < abi.xMax) (adm : F0Builtin (prog.atomName a) (prog.atomName f) n) :
    BifCalled arch prog runtime s tr w₁ (fun i => xWord abi s i) a f n := by
  simp only [MachEv.RowSem.holds, arity] at h
  obtain ⟨vm', vf', rm', rf', h⟩ := h
  obtain rfl : FullVal.atom a = vm' := FullRepr.functional rm rm'
  obtain rfl : FullVal.atom f = vf' := FullRepr.functional rf rf'
  simp only [small, ↓reduceIte, MachEv.resolveMfa] at h
  obtain ⟨-, -, -, h⟩ := h
  rw [if_pos (Or.inl adm)] at h
  obtain ⟨us, outcome, repr, call, step, -⟩ := h
  exact ⟨us, outcome, by simpa using (List.Forall₂.length_eq repr).symm, call, repr, step⟩

/-- **The resolver of terms at anything else** leaves the world. -/
theorem terms_still {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog} {runtime : Runtime World}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s s' : MachEv.State World} {tr : Trace} {w₁ : World}
    (h : MachEv.RowSem.holds arch abi prog runtime (.applyMfa .terms exportOf) s tr w₁ s') {vm vf : FullVal}
    (rm : FullRepr (heapView arch prog s) (arch.arg s.m 1) vm)
    (rf : FullRepr (heapView arch prog s) (arch.arg s.m 2) vf) {n : Nat} (arity : (arch.arg s.m 3).toNat = n)
    (small : n < abi.xMax)
    (no : ∀ a f, vm = .atom a → vf = .atom f → ¬ F0Builtin (prog.atomName a) (prog.atomName f) n) :
    w₁ = s.proc.world := by
  simp only [MachEv.RowSem.holds, arity] at h
  obtain ⟨vm', vf', rm', rf', h⟩ := h
  obtain rfl : vm = vm' := FullRepr.functional rm rm'
  obtain rfl : vf = vf' := FullRepr.functional rf rf'
  split at h
  · rename_i a f
    rw [if_pos small] at h
    obtain ⟨byName, -, -, h⟩ := h
    rw [if_neg fun hb => no a f rfl rfl (hb.elim id byName)] at h
    split at h <;> exact h.2.1
  · exact h.2.1

/-- **The machine's builtin raised, so the source's does** (`BifRaise.raised_from` at a `TailCallApply`). -/
theorem apply_raised_from {X : CutCtx World} {σ : State World} {σt : MachEv.State World} {b : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {m fn : BeamcCore.Opt.ssa.ValId} {xs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {a f : Nat} {vs us : List FullVal} (row : ApplyRow X σ b sb m fn xs (.atom a) (.atom f) vs)
    (md : σ.currentModule = X.m) (notApply : X.runtime.isApply a f vs.length = false)
    (builtin : X.code.exports a f vs.length = .builtin) (clear : σ.frame.handlers = [])
    (fa : X.runtime.FetchApart σt.proc.pid X.prog.f0Adm) (adm : X.prog.f0Adm a f vs.length)
    (ahead : Ahead X.runtime X.arch X.prog σ σt) (hmod : X.prog.modAtom σt.func = X.m) {ws : List (BitVec 64)}
    (same : ArgsRepr (heapView X.arch X.prog σt) ws vs) (repr : ArgsRepr (heapView X.arch X.prog σt) ws us)
    {e : Exception} {w₁ : World} {ev : Trace}
    (step : X.runtime.bifStep σt.proc.world (X.prog.modAtom σt.func) a f us = (.raised e, w₁, ev)) :
    ∃ trs pr, eraseInternalEvents trs = eraseInternalEvents ev ∧
      Called X.runtime σ { σ with process := pr } a f vs ∧
      RaisesFrom X.runtime X.code σ trs e { σ with process := pr } := by
  obtain rfl := argsRepr_functional repr same
  obtain ⟨-, msgs, apart, -⟩ := ahead
  rw [hmod, ← md] at step
  have o := fa.builtin σ.currentModule a f _ adm apart
  have t := X.runtime.bifStep_trace_of_outcome o
  rw [step] at o t
  obtain ⟨trs, pr, h1, h2, h3⟩ := applyRow_raised row md clear notApply builtin
    (BeamcProofs.Sim.F0.argsRepr_no_ctx same) o.symm
  exact ⟨trs, pr, h1.trans (congrArg eraseInternalEvents t.symm), h2, h3⟩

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
      ∃ b j sb dst m fn us, CallApplyRow (P.X g) σ1 b j sb dst m fn us vm vf vs)

/-- **Both sides at a dynamic apply's call** (SAME-REQUEST), `RtOutResolver.resolver_pair` with the module and the
function terms: the source is at its `TailCallApply` or its `CallApply`, its operands the call's words. -/
theorem apply_pair (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun) (G : MoveStat P g)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    {n : U32} (hop : cl.op = .CallRt .ApplyMfa n) (al8 : (σt.m.regs P.arch.heapReg).toNat % 8 = 0) :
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
      mach_verify.segprod.count_before (P.W g).mf cl.pos a3 = ok (some k) ∧ k.val ≠ 2 ∧ k.val ≠ 3 ∧ k.val ≤ 16 ∧
      FullRepr (heapView P.arch P.prog σt) (P.arch.arg σt.m 1) vm ∧
      FullRepr (heapView P.arch P.prog σt) (P.arch.arg σt.m 2) vf ∧
      ArgsRepr (heapView P.arch P.prog σt) ((List.range k.val).map fun j => xWord mabi σt j) vs := by
  have F := S.fn g hg
  have hs := H.hs
  have I := F.table.inv ci hs
  obtain ⟨eA, eP, -⟩ := S.shared g hg
  obtain ⟨-, a, ha⟩ := barrier_at H.iter
  obtain ⟨first, seenA, rc, rs, -⟩ := bar_at H
  obtain ⟨op0, a3, k, imm0, xs, ro, ar1, which, h3, hk3, n2, n3, hx, gr, hk, -, q0, r0, rets, arc, ard, hq0, hr0, hrets,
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
        unfold BeamcProofs.CertCheck.BarrierRow.IsArith certcheck_mach.path_check.B_TAIL_APPLY mach_verify.segprod.B_ADD
          mach_verify.segprod.B_SUB
        decide) H.body seenA H.facts
      H.noNew F.call.lk F.call.lf F.call.stat F.call.small F.edge.wf F.edge.heap (by rw [eA]; exact al8) hres nn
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
      ⟨e, -, own, b, sb, m, fn, us, vm, vf, vs, aRow, repr⟩
    · rcases which with ⟨e, -⟩ | ⟨e, ws, hr⟩
      · exact absurd (hbop.symm.trans (hopE.trans (e.trans tailApply_code))) (barrier_key_ne_tail r.hkey)
      · obtain ⟨dst, m, fn, us, vm, vf, vs, cRow, rfl, -, mem, ty, rd⟩ :=
          r.callApply (hbop.symm.trans (hopE.trans (e.trans callApply_code))) F.edge.wf md
            (BeamcProofs.SsaSym.Ext.safeFrom_now safe)
        exact ⟨vm, vf, vs, .inr ⟨⟨_, _, _, _, _, hr⟩, b, n, sb, dst, m, fn, us, cRow⟩,
          resTy (fun d hd => by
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
    ⟨hk, col, ⟨q0, rets, ar1, arc, ard, hq0, hcc, hcr, gA⟩, noNone, UScalar.cast .U32 r0, ?_, ?_⟩, run, stop, md, safe,
    src, resTy, h3, hk3, n2, n3, hx.le, rm, rf, rv⟩
  · exact (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)).trans er1
  · have h := BeamcProofs.CertCheck.BarRetReg.callClobbers_onlyRets hcc
    rwa [hrets] at h

end Here

/-! ## The call -/

section Call
variable {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

/-- **Both sides at a dynamic apply's call**, the machine there in `s` and the source at its row in `σ1`: the module
`vm`, the function `vf` and the `n` arguments `vs` that the source's row reads are what the call's words represent, and
`n` is the count it passes, not that of `erlang:apply/2,3`. -/
structure ApplyAt (P : WProg World) (dep : Nat → Nat → Bool) (g : Nat)
    (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (s : MachEv.State World) (σ1 : State World) (vm vf : FullVal)
    (vs : List FullVal) (n : Nat) : Prop where
  here : RunHere P dep s
  mod : FullRepr (heapView P.arch P.prog s) (P.arch.arg s.m 1) vm
  func : FullRepr (heapView P.arch P.prog s) (P.arch.arg s.m 2) vf
  args : ArgsRepr (heapView P.arch P.prog s) ((List.range n).map fun j => xWord abiReal s j) vs
  arity : (P.arch.arg s.m 3).toNat = n
  ne2 : n ≠ 2
  ne3 : n ≠ 3
  le : n ≤ 16
  md : σ1.currentModule = (P.X g).m
  safe : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1
  ahead : Ahead P.runtime P.arch P.prog σ1 s
  src : ApplySrc P g cl σ1 vm vf vs

namespace ApplyAt
variable {dep : Nat → Nat → Bool} {g : Nat} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {s : MachEv.State World}
  {σ1 : State World} {vm vf : FullVal} {vs : List FullVal} {n : Nat}

theorem small (h : ApplyAt P dep g cl s σ1 vm vf vs n) : n < abiReal.xMax := by
  have := h.le
  have e : abiReal.xMax = 256 := by simp [abiReal]
  omega

theorem length (h : ApplyAt P dep g cl s σ1 vm vf vs n) : vs.length = n := by
  have h := List.Forall₂.length_eq h.args
  simpa using h.symm

theorem notApply (h : ApplyAt P dep g cl s σ1 vm vf vs n) (a f : Nat) :
    (P.X g).runtime.isApply a f vs.length = false :=
  isApply_arity _ a f (by rw [h.length]; exact h.ne2) (by rw [h.length]; exact h.ne3)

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
    (callers : ∀ fr ∈ s.frames, ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp)
    (atR : AtResolver P s) {σ1 : State World} {vm vf : FullVal} {vs : List FullVal} {nr : Nat}
    (X : ApplyAt P dep g cl s σ1 vm vf vs nr) {mode : CallMode} (src : ApplyStep (P.X g) σ1 vm vf vs mode)
    (hn : NoHandlers σ1) (hcal : P.tbl.calleeAt P.prog s.func s.m.pc = some (.rt .ApplyMfa)) {tr : Trace}
    (sat : MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row (.rt .ApplyMfa)) s tr s')
    (hz : s'.m.regs P.arch.retReg = 0) : ResolverSite P abiReal s σ1 := by
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  obtain ⟨w₁, hh⟩ := terms_holds K sat
  refine ⟨atR, ?_, RetSiteOf.not_stepAt_resolver (by rw [fs]; exact (S.fn g hg).table) S.uniq atR, fun cal h => ?_⟩
  · obtain ⟨ops, pcs, h1, h2, h3, h4, h5, h6⟩ := AL.code g hg _ _ cl hC n hcop
    exact ⟨ops, pcs, ⟨h1, by rw [fs]; exact h2, by rw [fs]; exact h3, by rw [ps]; exact h4, quiet, callers⟩, h5,
      by rw [ps]; exact h6⟩
  obtain rfl : cal = .rt .ApplyMfa := Option.some.inj (h.symm.trans hcal)
  have zero := fun (a f : Nat) (ea : vm = .atom a) (ef : vf = .atom f) =>
    terms_zero hh (ea ▸ X.mod) (ef ▸ X.func) X.arity X.small BL.xret0 (AL.nonzero a f nr) hz
  refine rowRaises_terms K.terms X.mod X.func X.arity X.small (fun bad => ?_) ?_ ?_
  · obtain ⟨trs, t1, t2⟩ := apply_badarg src hn bad
    exact ⟨trs, t1, low_done S.shared hg t2⟩
  · rintro a f rfl rfl adm vals outcome w₂ evs hrepr hst
    obtain ⟨us, e, repr, hstep⟩ := (zero a f rfl rfl).1 adm
    rw [argsRepr_functional hrepr repr] at hst
    have same3 := hstep.symm.trans hst
    have ho : BifOutcome.raised e = outcome := congrArg (fun q => q.1) same3
    have hev : tr = evs := congrArg (fun q => q.2.2) same3
    obtain ⟨-, buX, flX, ahX, modX, -, sameX⟩ :=
      own_ctx S hg BL hpid (s := s) X.md (fs.trans eF.symm) X.ahead adm X.length X.args
    obtain ⟨trs, t1, t2⟩ := apply_raised_same src X.md (X.notApply a f) buX hn flX.1 (by rw [X.length]; exact flX.2) ahX
      modX sameX (us := us) (by rw [eA, eP]; exact repr) (e := e) (w₁ := w₁) (ev := tr) (by rw [e4, eP]; exact hstep)
    exact ⟨e, trs, ho.symm, by rw [t1, hev], low_done S.shared hg t2⟩
  · rintro a f rfl rfl adm
    obtain ⟨none, notFirst⟩ := (zero a f rfl rfl).2 adm
    obtain ⟨trs, t1, t2⟩ := apply_undef src hn (X.notApply a f) (by
      rw [e5, X.length]
      exact AL.missing a f nr adm none notFirst)
    exact ⟨none, trs, t1, low_done S.shared hg t2⟩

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
    ∃ vm vf vs nr, ApplyAt P dep g cl (movePc (R.T.st k.1) cl.pos.val) σ1 vm vf vs nr := by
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
  have al8 := (r.mem k.1 hin).al8
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, H⟩ := bar_here S hg hp hx hl hk hI A ra
  obtain ⟨_, _, _, _, _, a3, nr, σ1', tr1', vm, vf, vs, -, -, run', stop', md, safe, src, -, h3, hk3, n2, n3, h16, rm,
    rf, same⟩ := apply_pair R0 S hg G H hcop al8
  obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
  rw [eσ] at md safe src
  refine ⟨vm, vf, vs, nr.val, hereS, rm, rf, same, ?_, n2, n3, h16, md, safe,
    stack.2.2.1.keep pk.world pk.mailbox pk.pid rfl rfl rfl (BeamcProofs.CertCheck.CutWalk.viewLe_refl _), src⟩
  have h := arity_at (τ := trajOf R) (n := j) init hinj (by show (R.T.st j).outcome = _; rw [hsj]; exact stack.1.1)
    (by show (R.T.st j).func = _; rw [hsj]; exact fk) (S.facts g hg).code (c := cl)
    (congrArg (fun s => s.m.pc) hsj) hcop (F.args _ _ cl A.call) (fun cal h => cs.run.noPoll _ _ _ h) h3 hk3
  have h : P.arch.arg (R.T.st j).m 3 = nr.bv := h
  rw [hsj] at h
  rw [h]
  rfl

set_option maxHeartbeats 1000000 in
/-- **What a dynamic tail apply's call did** (`StepFacts.out` there): the resolver ran a builtin or found an export, the
source owing its step, or it raised, the source raising the same. -/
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
      ¬ CallChecks.Quiet cal → ∀ fr ∈ (R.T.st m).frames, ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧
        RetSite P fr.func fr.retOp)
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
  have al8 := (r.mem k.1 hin).al8
  obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0, args0, H⟩ :=
    bar_here S hg hp hx hl hk hI A ra
  obtain ⟨a, _, _, _, a3, nr, σ1', tr1', b, sb, m, fn, xs, vm, vf, vs, ha, BS, run', stop', md, safe, aRow, -, h3, hk3,
    n2, n3, h16, rm, rf, same⟩ := apply_pair R0 S hg G H hcop al8
  obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
  rw [eσ] at md safe aRow
  have rm : FullRepr (heapView P.arch P.prog (movePc (R.T.st k.1) cl.pos.val))
      (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1) vm := rm
  have rf : FullRepr (heapView P.arch P.prog (movePc (R.T.st k.1) cl.pos.val))
      (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 2) vf := rf
  have same : ArgsRepr (heapView P.arch P.prog (movePc (R.T.st k.1) cl.pos.val))
      ((List.range nr.val).map fun j => xWord abiReal (movePc (R.T.st k.1) cl.pos.val) j) vs := same
  have arity : (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 3).toNat = nr.val := by
    have h := arity_at (τ := trajOf R) (n := j) init hinj (by show (R.T.st j).outcome = _; rw [hsj]; exact stack.1.1)
      (by show (R.T.st j).func = _; rw [hsj]; exact fk) (S.facts g hg).code (c := cl)
      (congrArg (fun s => s.m.pc) hsj) hcop (F.args _ _ cl A.call) (fun cal h => cs.run.noPoll _ _ _ h) h3 hk3
    have h : P.arch.arg (R.T.st j).m 3 = nr.bv := h
    rw [hsj] at h
    rw [h]
    rfl
  have small : nr.val < abiReal.xMax := by
    have h : abiReal.xMax = 256 := by simp [abiReal]
    omega
  have vlen : vs.length = nr.val := by
    have h := List.Forall₂.length_eq same
    simpa using h.symm
  have notApply : ∀ a f, (P.X g).runtime.isApply a f vs.length = false := fun a f =>
    isApply_arity _ a f (by omega) (by omega)
  have ah1 : Ahead P.runtime P.arch P.prog σ1 (movePc (R.T.st k.1) cl.pos.val) :=
    stack.2.2.1.keep pk.world pk.mailbox pk.pid rfl rfl rfl (BeamcProofs.CertCheck.CutWalk.viewLe_refl _)
  have holds_of : ∀ {tr : Trace} {s1 : MachEv.State World}, MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals
      (P.tbl.row (.rt .ApplyMfa)) (movePc (R.T.st k.1) cl.pos.val) tr s1 →
      ∃ w₁, MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (.applyMfa .terms exportOf)
        (movePc (R.T.st k.1) cl.pos.val) tr w₁ s1 := by
    intro tr s1 h
    unfold MachEv.RowSat at h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, h, -⟩ := h
    rw [K.terms] at h
    exact ⟨w₁, h⟩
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
    obtain ⟨w₁, hh⟩ := holds_of sat
    have hn : NoHandlers σ1 := stack.2.2.2.2.1.keep pk.handlers pk.stack
    -- the source's step, in each of the three cases
    have badMfa : (∀ a f, ¬ (vm = .atom a ∧ vf = .atom f)) → ∃ trs pr, eraseInternalEvents trs = [] ∧
        ProcKeep σ1 { σ1 with process := pr } ∧
        RaisesFrom P.runtime P.code σ1 trs badarg { σ1 with process := pr } := fun bad => by
      have h := applyRow_badarg aRow md hn.1 bad
      rwa [e4, e5] at h
    have builtin : ∀ a f, vm = .atom a → vf = .atom f →
        F0Builtin (P.prog.atomName a) (P.prog.atomName f) nr.val → ∃ us e trs pr,
          ArgsRepr (heapView P.arch P.prog (movePc (R.T.st k.1) cl.pos.val))
            ((List.range nr.val).map fun j => xWord abiReal (movePc (R.T.st k.1) cl.pos.val) j) us ∧
          P.runtime.bifStep (movePc (R.T.st k.1) cl.pos.val).proc.world
            (P.prog.modAtom (movePc (R.T.st k.1) cl.pos.val).func) a f us = (.raised e, w₁, R.T.ev i) ∧
          e.stacktrace = .nil ∧ eraseInternalEvents trs = eraseInternalEvents (R.T.ev i : Trace) ∧
          Called P.runtime σ1 { σ1 with process := pr } a f vs ∧
          P.prog.modAtom (movePc (R.T.st k.1) cl.pos.val).func = σ1.currentModule ∧
          RaisesFrom P.runtime P.code σ1 trs e { σ1 with process := pr } := by
      rintro a f rfl rfl adm
      obtain ⟨us, e, repr, hstep, exc⟩ := (terms_zero hh rm rf arity small BL.xret0 (AL.nonzero a f nr.val) hz).1 adm
      obtain ⟨-, buX, flX, ahX, modX, hmod, sameX⟩ :=
        own_ctx S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) md A.pos.1 ah1 adm vlen same
      obtain ⟨trs, pr, t1, called, rz⟩ := apply_raised_from aRow md (notApply a f) buX hn.1 flX.1
        (by rw [vlen]; exact flX.2) ahX modX sameX (us := us) (by rw [eA, eP]; exact repr) (e := e) (w₁ := w₁)
        (ev := R.T.ev i) (by rw [e4, eP]; exact hstep)
      rw [e4] at called
      rw [e4, e5] at rz
      exact ⟨us, e, trs, pr, repr, hstep, exc.2.2, t1, called, hmod, rz⟩
    have missing : ∀ a f, vm = .atom a → vf = .atom f →
        ¬ F0Builtin (P.prog.atomName a) (P.prog.atomName f) nr.val → exportOf a f nr.val = none ∧
          ∃ trs pr, eraseInternalEvents trs = [] ∧ ProcKeep σ1 { σ1 with process := pr } ∧
            RaisesFrom P.runtime P.code σ1 trs ⟨.error, .atom atomUndef, .nil⟩ { σ1 with process := pr } := by
      rintro a f rfl rfl adm
      obtain ⟨none, notFirst⟩ := (terms_zero hh rm rf arity small BL.xret0 (AL.nonzero a f nr.val) hz).2 adm
      have h := applyRow_undef aRow md hn.1 (notApply a f) (by
        rw [e5, vlen]
        exact AL.missing a f nr.val adm none notFirst)
      rw [e4, e5] at h
      exact ⟨none, h⟩
    refine .resolver ⟨atR, ?_, RetSiteOf.not_stepAt_resolver (by rw [ft]; exact F.table) S.uniq atR, fun cal h => ?_⟩
      fun q hq hkq => ?_
    · obtain ⟨ops, pcs, h1, h2, h3, h4, h5, h6⟩ := AL.code g hg _ _ cl A.call n hcop
      refine ⟨ops, pcs, ⟨h1, ?_, ?_, h4, stack.1.2, ?_⟩, h5, h6⟩
      · show P.prog.funcs[(R.T.st k.1).func]? = some ops
        rw [fk]
        exact h2
      · show PropCode P.arch P.prog (R.T.st k.1).func ops pcs
        rw [fk]
        exact h3
      · exact callers k.1 cl.pos.val (.rt .ApplyMfa) hin (by rw [fk]; exact hcal) (fun h => h)
    · obtain rfl : cal = .rt .ApplyMfa := Option.some.inj (h.symm.trans hcalS)
      refine rowRaises_terms K.terms rm rf arity small ?_ ?_ ?_
      · intro bad
        obtain ⟨trs, pr, t1, -, rz⟩ := badMfa bad
        exact ⟨trs, t1, BifRaise.ends_noHandlers rz hn⟩
      · intro a f ea ef adm vals outcome w₂ evs hrepr hst
        obtain ⟨us, e, trs, pr, repr, hstep, -, t1, -, -, rz⟩ := builtin a f ea ef adm
        rw [argsRepr_functional hrepr repr] at hst
        have same3 := hstep.symm.trans hst
        have ho : BifOutcome.raised e = outcome := congrArg (fun q => q.1) same3
        have hev : R.T.ev i = evs := congrArg (fun q => q.2.2) same3
        exact ⟨e, trs, ho.symm, by rw [t1, hev], BifRaise.ends_noHandlers rz hn⟩
      · intro a f ea ef adm
        obtain ⟨none, trs, pr, t1, -, rz⟩ := missing a f ea ef adm
        exact ⟨none, trs, t1, BifRaise.ends_noHandlers rz hn⟩
    · -- the callers at the row's end
      obtain ⟨trs, pr, e, tn, rz, eff⟩ : ∃ (trs : Trace) (pr : Process World) (e : Exception), e.stacktrace = .nil ∧
          RaisesFrom P.runtime P.code σ1 trs e { σ1 with process := pr } ∧
          ∀ {tr : Trace} {s1 : MachEv.State World} (w₂ : World),
            MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (.applyMfa .terms exportOf)
              (movePc (R.T.st k.1) cl.pos.val) tr w₂ s1 →
            EffectAhead P.runtime P.prog.f0Adm (movePc (R.T.st k.1) cl.pos.val).proc.pid σs
              { σ1 with process := pr } (movePc (R.T.st k.1) cl.pos.val).proc.world w₂ := by
        by_cases atoms : ∃ a f, vm = .atom a ∧ vf = .atom f
        · obtain ⟨a, f, ea, ef⟩ := atoms
          by_cases adm : F0Builtin (P.prog.atomName a) (P.prog.atomName f) nr.val
          · obtain ⟨_, e, trs, pr, -, -, tn, -, called, hmod, rz⟩ := builtin a f ea ef adm
            exact ⟨trs, pr, e, tn, rz, fun w₂ h => effect_of_call pk called
              (terms_called h (ea ▸ rm) (ef ▸ rf) arity small adm) adm hmod same⟩
          · obtain ⟨-, trs, pr, -, keep, rz⟩ := missing a f ea ef adm
            refine ⟨trs, pr, ⟨.error, .atom atomUndef, .nil⟩, rfl, rz, fun w₂ h => effect_of_quiet (pk.trans keep)
              (terms_still h rm rf arity small fun a' f' ea' ef' => ?_)⟩
            cases ea.symm.trans ea'
            cases ef.symm.trans ef'
            exact adm
        · obtain ⟨trs, pr, -, keep, rz⟩ := badMfa fun a f h => atoms ⟨a, f, h⟩
          exact ⟨trs, pr, badarg, rfl, rz, fun w₂ h => effect_of_quiet (pk.trans keep)
            (terms_still h rm rf arity small fun a f ea ef _ => atoms ⟨a, f, ea, ef⟩)⟩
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
      exact unwStacked_here S x86 cs hereq (.inl upq) rz tn stackq entq pendq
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
  obtain ⟨a, f, rfl, rfl, ans⟩ := terms_answer hh X.mod X.func X.arity small V.res.2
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
  have xw : ∀ j, j < 16 → xWord abiReal (R.T.st k'.1) j = xWord abiReal (R.T.st (j1 + 1)) j := by
    intro j hj
    rw [xWord_lt (Nat.lt_of_lt_of_le hj S.call.xr), xWord_lt (Nat.lt_of_lt_of_le hj S.call.xr)]
    unfold ctxWord
    rw [hm, PP.proc]
  have exit : AtTailExit P (R.T.st k'.1) := by
    refine ⟨cl.pos, ?_, ⟨.rt .ApplyMfa, by rw [fE]; exact hcal, .inr rfl⟩, .inl hpcE⟩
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
    rcases ans with ⟨-, h, us, v, back⟩ | ⟨adm, -, -, h, -⟩
    · exact ⟨v, by rw [xretW h, view]; exact back.word⟩
    · obtain ⟨h1, -, at_, -⟩ := AL.function a f nr _ adm h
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
      obtain ⟨a, _, immB, xs, ro, _, _, _, _, _, _, _, ha, BS, -, -, -, -, -, resTy, -⟩ :=
        apply_pair R0 S hg G H hcop al8
      exact ⟨a, _, immB, xs, ro, ha, BS, resTy⟩)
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
  have atT : AtTail (P.X g) σ1 := ⟨_, _, aRow.hb, aRow.pc, .inr ⟨_, _, _, aRow.term⟩⟩
  have after : ∀ pr : Process World, (∀ w₂,
      MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (.applyMfa .terms exportOf)
        (movePc (R.T.st k.1) cl.pos.val) (R.T.ev j1) w₂ (R.T.st (j1 + 1)) →
      BeamcProofs.CertCheck.WorldAhead.EffectAhead P.runtime
        P.prog.f0Adm (R.T.st k.1).proc.pid σs { σ1 with process := pr }
        (movePc (R.T.st k.1) cl.pos.val).proc.world w₂) →
      StackR P abiReal R row ks { σ1 with process := pr } (R.T.st k'.1) := fun pr eff =>
    stack_past S x86 BL (hpid k.1 hin) rfl hereS next (by rw [K.terms]; nofun) (by rw [K.terms]; rfl) sat PP own1 stack
      pk rfl id free (.of_eq rfl) fun w₂ h => eff w₂ (by rw [K.terms] at h; exact h)
  rcases ans with ⟨adm, isXret, us, v, back0⟩ | ⟨adm, htr, -, hex, args1⟩
  · -- a builtin returned
    obtain ⟨-, buX, flX, ahX, modX, hmod, sameX⟩ :=
      own_ctx S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) md A.pos.1 X.ahead adm vlen X.args
    have hw : FullRepr (heapView P.arch P.prog (R.T.st k'.1)) (tailResult (P.X g) (R.T.st k'.1)) v := by
      rw [xretW isXret, view]
      exact back0.word
    have back : BifBack P.arch P.prog P.runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1) (R.T.ev j1) w₁
        (fun j => xWord abiReal (movePc (R.T.st k.1) cl.pos.val) j)
        (tailResult (P.X g) (R.T.st k'.1)) a f nr us v :=
      ⟨back0.len, back0.adm, back0.repr, back0.step, hw⟩
    have backX : BifBack (P.X g).arch (P.X g).prog (P.X g).runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1)
        (R.T.ev j1) w₁ (fun j => xWord abiReal (movePc (R.T.st k.1) cl.pos.val) j)
        (tailResult (P.X g) (R.T.st k'.1)) a f nr us v := by
      rw [eA, eP, e4]
      exact back
    obtain ⟨pr, gone, called, ts⟩ := applyRow_both aRow md X.safe (X.notApply a f) buX backX flX.1 flX.2 ahX modX sameX
    rw [e4] at called
    obtain ⟨_, hgone, -⟩ := id gone
    have hQ : Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev σ1 σ1 :=
      Or.inr ⟨atT, rfl, pr, _, ts, congrArg eraseInternalEvents hev, after pr fun w₂ h => by
        obtain ⟨a', f', ea, ef, h⟩ := terms_answer h X.mod X.func X.arity small V.res.2
        cases ea
        cases ef
        rcases h with ⟨-, -, us', v', b'⟩ | ⟨na, -⟩
        · exact effect_of_call pk called ⟨us', .returned v', b'.len, b'.adm, b'.repr, b'.step⟩ adm hmod X.args
        · exact absurd adm na, tailW_xret S.shared hg hgone exit (hr.trans isXret)⟩
    exact .returned land _ (runs_core (Q := Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev) R0
      S hg hI H (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun⟩) run stop hQ (fun R' st2 res held => .inl (callBack_tailBif aRow.hb aRow.pc held gone)) tgt) ent
  · -- an exported function is about to be entered
    obtain ⟨h, hh1, at_, hmX, hexp, plen, terms⟩ := AL.function a f nr _ adm hex
    obtain ⟨evs, her, hstep⟩ := applyRow_entered aRow md (X.notApply a f) (pc := (P.X h).base) (by
      rw [e5, vlen]
      exact hexp)
    obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ1 (P.X g).runtime 1
    have enter : EnterW P abiReal (R.T.st k'.1) a (P.X h).base vs := by
      refine ⟨exit, h, hh1, by rw [hr]; exact at_, hmX, rfl, vlen.trans plen.symm, fun j h1 h3 => ?_⟩
      have hj : j < nr := by omega
      rw [terms _ (List.getElem_mem h1)]
      show FullRepr (heapView P.arch P.prog (R.T.st k'.1)) (xWord abiReal (R.T.st k'.1) j) vs[j]
      rw [view, xw j (by have := X.le; omega)]
      refine args1 j hj _ ?_
      have h := (List.forall₂_iff_get.mp X.args).2 j (by simpa using hj) h3
      simpa using h
    have ts : TailStep (P.X g) σ1 (σ1.charge (P.X g).runtime 1).2.process [] := .inl ⟨evs, _, hstep, rfl, her⟩
    have hQ : Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev σ1 σ1 :=
      Or.inr ⟨atT, rfl, _, _, ts, congrArg eraseInternalEvents (hev.trans htr), after _ fun w₂ h => by
        obtain ⟨a', f', ea, ef, h⟩ := terms_answer h X.mod X.func X.arity small V.res.2
        cases ea
        cases ef
        rcases h with ⟨na, -⟩ | ⟨-, -, hw₂, -⟩
        · exact absurd na adm
        · exact effect_of_quiet (pk.trans ⟨c1, c2, c3, rfl, id, fun _ => id⟩) hw₂,
        tailW_entered S.shared hg hstep enter⟩
    exact .returned land _ (runs_core (Q := Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev) R0
      S hg hI H (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun⟩) run stop hQ (fun R' st2 res _ =>
        .inl (callBack_left aRow.hb aRow.pc safe (.inr ⟨_, _, _, _, hstep⟩))) tgt) ent

end Call

end BeamcProofs.RouteB.Checker.RtOutApplyMfa
