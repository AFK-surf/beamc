import BeamcProofs.RouteB.Checker.ApplyFunPreRun
import BeamcProofs.RouteB.Checker.ApplyFunRaise
import BeamcProofs.RouteB.Checker.ApplyFunReturn
import BeamcProofs.RouteB.Checker.RtOutApplyEnter

/-!
# What a dynamic fun call did, on the run (`StepFacts.out` at `ApplyFun`; CALL-FUN-RUN; x86-64)

At a `.rtcall` step whose call is `CallRt ApplyFun` the machine is at a resolver's call (tail or not) and the source,
some signal fetches behind, at the paired `TailCallFun` or `CallFun`, whose operands the call's words represent
(`fun_pair`). The resolver

* answered `0`: `ResolverSite`, the source ending its run with the same exception (`ApplyFunRaise`);
* ran a builtin or found an export or a local fun's code:
  - in a tail call (`out_tailFun`), the macro step goes on to the `FrameExit` (`RtOutResolver.went_tail`,
    `back_resolver`), where the source waits at its row (`ApplyFunReturn.funRow_both`, `funRow_entered`);
  - in a non-tail call (`out_callFun`), `beamc_xret` comes straight back with the result (`callFunRow_both`), and an
    entry enters the function at its `CallInd` (`enter_fun_function`, `callFunRow_entered`), the caller pending with
    `resume_fun_function`.

`out_applyFun` is `RtcallClause.RtOut` at every `ApplyFun`; the consumer is `StepsOwed.steps_owed`.
-/

namespace BeamcProofs.RouteB.Checker.RtOutApplyFun

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BifReturn (BifBack)
open BeamcProofs.CertCheck.BifVals (CallFunRow FunRow bar_pair)
open BeamcProofs.CertCheck.CallMove
open BeamcProofs.CertCheck.CallRet (dests_uniq)
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutFrame (cutFrame_entry cutHeap_of)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.GcTgtWalk (step_tree_roots)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.SrcBif (Called charge_keeps)
open BeamcProofs.CertCheck.TailVals (entered)
open BeamcProofs.CertCheck.WorldAhead (Ahead EffectAhead argsRepr_functional effect_of_call effect_of_quiet)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc slot)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.CertCheck.CutWalk (barrier_key_ne_tailFun)
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.ApplyEnterEdge (Entered callInd_enters)
open BeamcProofs.RouteB.Checker.ApplyFunPreRun
open BeamcProofs.RouteB.Checker.ApplyFunRaise
open BeamcProofs.RouteB.Checker.ApplyFunReturn
open BeamcProofs.RouteB.Checker.ApplyFunRow
open BeamcProofs.RouteB.Checker.ApplyMfaPreRun (arity_at)
open BeamcProofs.RouteB.Checker.ApplyMfaReturn (applyCont tailW_entered tailW_xret)
open BeamcProofs.RouteB.Checker.ApplyUnwrapRow
open BeamcProofs.RouteB.Checker.BarTgtRun (BarStep RetsOpen barTgt_core bar_lt barrier_at)
open BeamcProofs.RouteB.Checker.BranchHopOf (cutLabels_of onGoto_noStub)
open BeamcProofs.RouteB.Checker.CallClause (BarHere)
open BeamcProofs.RouteB.Checker.CallHomes (bar_at homes_bar)
open BeamcProofs.RouteB.Checker.Callee (AtCall SameRoots homeCsr saveLayout_x86)
open BeamcProofs.RouteB.Checker.CalleeRun (EntryBack Kept SiteOk)
open BeamcProofs.RouteB.Checker.CutBoot (EntryRegions)
open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.RouteB.Checker.CutUnwindEntry (NoHandlers)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptyCall (mem_resumes shiftCh_chOf)
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.EmptyWire (trajOf)
open BeamcProofs.RouteB.Checker.EnterArm (xreg_apart)
open BeamcProofs.RouteB.Checker.GcBifRun (BifStat)
open BeamcProofs.RouteB.Checker.GcRun (EpochOpens)
open BeamcProofs.RouteB.Checker.GuardPreRun (iter_args)
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.LeftArm (TailStep)
open BeamcProofs.RouteB.Checker.MachInv (RegHolds)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.OpenTgtOf (stepTo_of)
open BeamcProofs.RouteB.Checker.Pending
open BeamcProofs.RouteB.Checker.RaiseFrom (RaisesFrom)
open BeamcProofs.RouteB.Checker.ResolverKey (Keys)
open BeamcProofs.RouteB.Checker.ResolverTgt
open BeamcProofs.RouteB.Checker.RetArm (low_done)
open BeamcProofs.RouteB.Checker.RtOutApplyMfa (ApplyLink EntersFn callBack_left lambda_of_shown unwrapApplyBy_raise_nil xWord_congr)
open BeamcProofs.RouteB.Checker.RtOutResolver
open BeamcProofs.RouteB.Checker.RtOutRun
open BeamcProofs.RouteB.Checker.RtcallArm (Answered AnsweredSync src_rtcall)
open BeamcProofs.RouteB.Checker.RtcallClause
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.RunProbe (lim)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StayRunsOf (macro_at)
open BeamcProofs.RouteB.Checker.StoreRun (RunHere limFacts_of tblFacts_of)
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.RouteB.Checker.WalkStateAt (good_of_event iter_grow)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.RouteB.Cut.Word (sil_det)
open BeamcProofs.Sim
open BeamcProofs.CertCheck.WorldAhead (sync_state_of_ahead)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.F0.CertBridge (MfIn)
open BeamcProofs.Sim.MachEv (Arch ArgsRepr ctxWord heapView xWord xWord_lt)
open BeamcProofs.Ssa (deref_val)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (AtBarrier ProcKeep Quiet ResVia)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-! ## Barrier collection and zero answers -/

/-- A tail fun call collects. -/
theorem collects_tailFun : certcheck_mach.barrier_collects mach_verify.segprod.B_TAIL_FUN = ok true := by
  rw [BeamcProofs.CertCheck.BarrierRow.barrier_collects_eq]
  simp (config := { decide := true }) [BeamcProofs.CertCheck.BarrierRow.IsArith, mach_verify.segprod.B_TAIL_FUN,
    mach_verify.segprod.B_BIFCMP, mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB]

/-- A non-tail fun call collects. -/
theorem collects_callFun : certcheck_mach.barrier_collects mach_verify.segprod.B_CALL_FUN = ok true := by
  rw [BeamcProofs.CertCheck.BarrierRow.barrier_collects_eq]
  simp (config := { decide := true }) [BeamcProofs.CertCheck.BarrierRow.IsArith, mach_verify.segprod.B_CALL_FUN,
    mach_verify.segprod.B_BIFCMP, mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB]

/-- Every exception raised by `funUnwrap` has an empty stacktrace. -/
private theorem funUnwrap_raise_nil (isApply : Nat → Nat → Nat → Bool) (fv : FullVal) (vals : List FullVal)
    {e : Exception} {evs : Trace} {c : Nat} (h : funUnwrap isApply fv vals = .raise e evs c) :
    e.stacktrace = .nil := by
  unfold funUnwrap at h
  split at h
  · cases h
  · split at h
    · exact unwrapApplyBy_raise_nil isApply _ _ vals h
    · simp only [Unwrapped.raise.injEq] at h; rw [← h.1]
  · simp only [Unwrapped.raise.injEq] at h; rw [← h.1]; rfl
  · simp only [Unwrapped.raise.injEq] at h; rw [← h.1]

/-- **A closure call that answered `0`**: of what `funUnwrap` produces, an admitted builtin raised, any other name is
not in the export table and not BIF first, and a local fun has another arity or, captures included, more parameters
than the x registers. -/
theorem fun_zero {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog} {runtime : Runtime World}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s s' : MachEv.State World} {tr : Trace} {w₁ : World}
    (h : MachEv.RowSem.holds arch abi prog runtime (.applyFun exportOf) s tr w₁ s') {vf : FullVal}
    (rf : FullRepr (heapView arch prog s) (arch.arg s.m 1) vf) {vs : List FullVal}
    (arity : (arch.arg s.m 2).toNat = vs.length)
    (repr : ArgsRepr (heapView arch prog s) ((List.range vs.length).map fun i => xWord abi s i) vs)
    (xret0 : prog.xret ≠ 0) (nonzero : ∀ a f n w, exportOf a f n = some w → w ≠ 0) (code0 : prog.funcAt 0 = none)
    (zero : s'.m.regs arch.retReg = 0) :
    (∀ a f xs evs c, funUnwrap prog.isApply vf vs = .call a f xs evs c →
        F0Builtin (prog.atomName a) (prog.atomName f) xs.length →
        ∃ e, runtime.bifStep s.proc.world (prog.modAtom s.func) a f xs = (.raised e, w₁, tr)) ∧
      (∀ a f xs evs c, funUnwrap prog.isApply vf vs = .call a f xs evs c →
        ¬ F0Builtin (prog.atomName a) (prog.atomName f) xs.length →
        exportOf a f xs.length = none ∧ ¬ prog.bifFirst a f xs.length) ∧
      (∀ fv m index n caps xs evs c, funUnwrap prog.isApply vf vs = .localFun fv m index n caps xs evs c →
        n = xs.length → abi.xMax < xs.length + caps.length) := by
  have u := resolveUnwrapped_of_applyFun h rf arity repr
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

/-! ## The walk at the call -/

section Here
variable {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs} {g c k0 i : Nat}
  {π : Nat → Nat} {p : CPath} {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {σt : MachEv.State World}
  {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {t : List (Nat × Nat)} {y : WState}
  {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
  {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64}
  {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}

/-- **The source's row at a dynamic fun call** `cl`: a `TailCallFun` where the ops after the call are a tail
resolver's, a `CallFun` where the call handed its barrier back. -/
def FunSrc (P : WProg World) (g : Nat) (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (σ1 : State World)
    (vf : FullVal) (vs : List FullVal) : Prop :=
  (TailRes (P.W g) cl ∧ ∃ b sb fn us, FunRow (P.X g) σ1 b sb fn us vf vs) ∨
    ((∃ op imm args roots ws, cl.r = .Ok (.Step (.Barrier op imm args roots) ws)) ∧
      ∃ b j sb dst fn us, CallFunRow (P.X g) σ1 b j sb dst fn us vf vs)

/-- **Both sides at a dynamic fun call** (SAME-REQUEST): the source is at its `TailCallFun` or its `CallFun`, its
operands the call's words. -/
theorem fun_pair (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun) (G : MoveStat P g)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    {n : U32} (hop : cl.op = .CallRt .ApplyFun n) (al8 : (σt.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false) :
    ∃ (a : SymStep) (op0 : U32) (imm0 : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32)
      (ro : alloc.vec.Vec opt_verify.seg.Loc) (a2 : U8) (k : U64) (σ1 : State World) (tr1 : Trace) (vf : FullVal)
      (vs : List FullVal),
      ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a ∧
      BarStep P g ci y.2.2.1.step.val cl a op0 imm0 xs ro ∧
      ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 ∧
      AtBarrier (P.X g).f (P.X g).base σ1 ∧ σ1.currentModule = (P.X g).m ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 ∧
      FunSrc P g cl σ1 vf vs ∧
      (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
        ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term) ∧
      cl.pB.ri.args.val[2]? = some a2 ∧
      mach_verify.segprod.count_before (P.W g).mf cl.pos a2 = ok (some k) ∧ k.val ≤ 16 ∧
      FullRepr (heapView P.arch P.prog σt) (P.arch.arg σt.m 1) vf ∧
      ArgsRepr (heapView P.arch P.prog σt) ((List.range k.val).map fun j => xWord mabi σt j) vs := by
  have F := S.fn g hg
  have hs := H.hs
  have I := F.table.inv ci hs
  obtain ⟨eA, eP, -⟩ := S.shared g hg
  obtain ⟨-, a, ha⟩ := barrier_at H.iter
  obtain ⟨first, seenA, rc, rs, -⟩ := bar_at H
  obtain ⟨op0, a2, k, imm0, xs, ro, ar1, which, h2, hk2, hx, gr, hk, -, q0, r0, rets, arc, ard, hq0, hr0, hrets,
    hcc, hcr, gA⟩ := applyFun_step I (F.table.noErr ci hs) H.call hop ha first
  have isF : IsFun op0 := which.imp And.left And.left
  obtain ⟨hopE, -, hres, nn⟩ := iter_args H.iter ha hk
  have hlen : args.val.length = k.val + 1 := by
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
        rcases isF with rfl | rfl <;>
          (simp only [BeamcProofs.CertCheck.BarrierRow.IsArith,
             mach_verify.segprod.B_TAIL_FUN, mach_verify.segprod.B_CALL_FUN,
             mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB]
           decide))
      (by
        rw [hopE]
        rcases isF with rfl | rfl <;>
          (simp only [mach_verify.segprod.B_TAIL_FUN, mach_verify.segprod.B_CALL_FUN,
             mach_verify.segprod.B_MUL]
           decide))
      (by
        rw [hopE]
        rcases isF with rfl | rfl <;>
          (simp only [mach_verify.segprod.B_TAIL_FUN, mach_verify.segprod.B_CALL_FUN,
             mach_verify.segprod.B_CALL_DIRECT]
           decide)) H.body seenA H.facts H.noNew
      F.call.lk F.call.lf F.call.stat F.call.small F.edge.wf F.edge.heap (by rw [eA]; exact al8) (by rw [eA]; exact hnc) hres nn
      (argWord := funWord P.arch mabi σt)
      (fun coh e1 e2 => fun_words S.call.xr S.call.hoff hx (F.args ci _ cl H.call) hres nn H.facts.1 (gr.1.trans pre)
        (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr F.room) H.facts.2.2.2.1 coh (e1.trans hctx)
        ⟨rc.trans e1.symm, by rw [rs, e2]⟩)
  obtain ⟨vf, vs, src, resTy, repr⟩ : ∃ vf vs, FunSrc P g cl σ1 vf vs ∧
      (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
        ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term) ∧
      ArgsRepr (heapView (P.X g).arch (P.X g).prog σt) ((List.range args.val.length).map (funWord P.arch mabi σt))
        (vf :: vs) := by
    rcases arms with ⟨b, n, sb, ins, key, r, hbop, -, -, -, resTy, reads⟩ | ⟨e, -⟩ |
      ⟨e, -⟩ | ⟨e, -, own, b, sb, fn, us, vf, vs, fRow, repr⟩ | ⟨e, -⟩
    · rcases which with ⟨e, -⟩ | ⟨e, ws, hr⟩
      · exact absurd (hbop.symm.trans (hopE.trans (e.trans tailFun_code)))
          (barrier_key_ne_tailFun r.hkey)
      · obtain ⟨dst, fn, us, vf, vs, cRow, rfl, -, mem, ty, rd⟩ :=
          r.callFun (hbop.symm.trans (hopE.trans (e.trans callFun_code))) F.edge.wf md
            (BeamcProofs.SsaSym.Ext.safeFrom_now safe)
        exact ⟨vf, vs, .inr ⟨⟨_, _, _, _, _, hr⟩, b, n, sb, dst, fn, us, cRow⟩,
          resTy (by intro _ _ _ h; cases h) (T := .Term) (fun d hd => by
            obtain rfl : d = dst := by simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hd
            exact cRow.ty)
            (F.fwd ci hs) _ H.path.2.2.1 H.facts2.2.2.1,
          reads.2.1 _ (by intro _ _ _; nofun) mem ty rd⟩
    · exact absurd (hopE.symm.trans e) isF.ne_bif
    · exact absurd (hopE.symm.trans e) isF.ne_tailApply
    · rcases which with ⟨-, hT⟩ | ⟨e', -⟩
      · exact ⟨vf, vs, .inl ⟨hT, b, sb, fn, us, fRow⟩, fun bar hbar q hq u hu =>
          absurd hu (own (F.fwd ci hs) _ H.path.2.2.1 H.facts2.2.2.1 bar hbar q hq u), repr⟩
      · refine absurd (e'.symm.trans (hopE.symm.trans e)) ?_
        unfold mach_verify.segprod.B_CALL_FUN certcheck_mach.path_check.B_TAIL_FUN
        decide
    · rcases isF with rfl | rfl <;>
        exact absurd (hopE.symm.trans e) (by
          simp only [mach_verify.segprod.B_CALL_FUN, mach_verify.segprod.B_TAIL_FUN,
            certcheck_mach.path_check.B_CALL_APPLY]
          decide)
  rw [hlen, eA, eP] at repr
  obtain ⟨rf, rv⟩ := funWord_split repr
  have noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ ro.val := by
    have h := BeamcProofs.CertCheck.SegprodGcInline.roots_ok_noNone
      (step_tree_roots (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps (G.chk ci hs) _ a ha).2 hk)
    rwa [deref_val] at h
  obtain ⟨r1, hr1, er1, -⟩ := F.rets ci _ cl H.call
  obtain rfl : r0 = r1 := Option.some.inj (hr0.symm.trans hr1)
  have col : certcheck_mach.barrier_collects op0 = ok true := by
    rcases isF with rfl | rfl
    · exact collects_tailFun
    · exact collects_callFun
  refine ⟨a, op0, imm0, xs, ro, a2, k, σ1, tr1, vf, vs, ha,
    ⟨hk, col,
      .inl (by rcases isF with rfl | rfl <;>
        (simp only [mach_verify.segprod.B_TAIL_FUN, mach_verify.segprod.B_CALL_FUN, certcheck_mach.path_check.B_PRIM]; decide)),
      ⟨q0, rets, ar1, arc, ard, hq0, hcc, hcr, gA⟩, noNone, UScalar.cast .U32 r0, ?_, ?_⟩, run, stop, md, safe,
    src, resTy, h2, hk2, hx.le, rf, rv⟩
  · exact (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)).trans er1
  · have h := BeamcProofs.CertCheck.BarRetReg.callClobbers_onlyRets hcc
    rwa [hrets] at h

end Here

/-! ## The call -/

section Call
variable {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

/-- **Both sides at a dynamic fun call**, the machine there in `s` and the source at its row in `σ1`. -/
structure FunAt (P : WProg World) (dep : Nat → Nat → Bool) (g : Nat)
    (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (s : MachEv.State World) (σ1 : State World) (vf : FullVal)
    (vs : List FullVal) : Prop where
  here : RunHere P dep s
  func : FullRepr (heapView P.arch P.prog s) (P.arch.arg s.m 1) vf
  args : ArgsRepr (heapView P.arch P.prog s) ((List.range vs.length).map fun j => xWord abiReal s j) vs
  arity : (P.arch.arg s.m 2).toNat = vs.length
  le : vs.length ≤ 16
  md : σ1.currentModule = (P.X g).m
  safe : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1
  ahead : Ahead P.runtime P.arch P.prog σ1 s
  src : FunSrc P g cl σ1 vf vs

namespace FunAt
variable {dep : Nat → Nat → Bool} {g : Nat} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {s : MachEv.State World}
  {σ1 : State World} {vf : FullVal} {vs : List FullVal}

/-- **A resolver that did not answer `0`** at a dynamic fun call: of what `funUnwrap` produces, it ran the builtin, or
it answered the x-entry of the function the source enters (`EntersFn`): an export, or a local fun's code. -/
theorem answer {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (X : FunAt P dep g cl s σ1 vf vs)
    (AL : ApplyLink P exportOf) {s' : MachEv.State World} {tr : Trace} {w₁ : World}
    (h : MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (.applyFun exportOf) s tr w₁ s')
    (value : s'.m.regs P.arch.retReg ≠ 0) :
    (∃ a f xs evs c, funUnwrap P.runtime.isApply vf vs = .call a f xs evs c ∧
        F0Builtin (P.prog.atomName a) (P.prog.atomName f) xs.length ∧ s'.m.regs P.arch.retReg = P.prog.xret ∧
        ∃ argWord v, BifBack P.arch P.prog P.runtime s s' tr w₁ argWord (ctxWord abiReal s' (.xReg 0)) a f xs.length
          xs v) ∨
      (tr = [] ∧ w₁ = s.proc.world ∧ ∃ h ys, EntersFn P (funUnwrap P.runtime.isApply vf vs) s' h ys) := by
  have ans := fun_answer h X.func X.arity X.args value
  rw [← AL.applies]
  rcases ans with ans | ⟨htr, hw, ⟨a, f, xs, evs, c, hu, adm, hex, words⟩ |
    ⟨fv, m, index, caps, xs, evs, c, hu, shown, fn, hm, hi, at_, words⟩⟩
  · exact .inl ans
  · obtain ⟨h1, lt, at_, hmX, hexp, plen, terms⟩ := AL.function a f _ _ adm hex
    refine .inr ⟨htr, hw, h1, xs, lt, at_, plen, terms, words, fun σ mode => ?_⟩
    rw [hu, ← hmX]
    exact run_function hexp σ mode
  · have sh := funUnwrap_shown P.prog.isApply ⟨_, X.func⟩ (shown_of_args X.args)
    rw [hu] at sh
    obtain ⟨e, sh, -⟩ := sh
    rw [e] at sh
    obtain ⟨code, hlam⟩ := lambda_of_shown sh
    obtain ⟨lt, hmX, hfun, plen, terms⟩ := (AL.lambda _ _ _ _ _ hlam).2 _ fn at_ hm hi
    refine .inr ⟨htr, hw, fn, xs ++ caps, lt, at_, by rw [List.length_append]; exact plen, terms, words,
      fun σ mode => ?_⟩
    rw [hu, ← hmX]
    exact run_local hfun σ mode

end FunAt

/-- What the row of `ApplyFun` did. -/
theorem fun_holds {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (hfun : (P.tbl.row (.rt .ApplyFun)).sem = .applyFun exportOf) {s s1 : MachEv.State World} {tr : Trace}
    (h : MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row (.rt .ApplyFun)) s tr s1) :
    ∃ w₁, MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (.applyFun exportOf) s tr w₁ s1 := by
  unfold MachEv.RowSat at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, h, -⟩ := h
  rw [hfun] at h
  exact ⟨w₁, h⟩

/-- **The `ApplyFun` row's semantics**, extracted from `S.tbl` and `K.terms`. -/
theorem fun_sem_of (S : ProgStat P abiReal row sigs) {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (K : Keys P unpack exportOf) :
    (P.tbl.row (.rt .ApplyFun)).sem = .applyFun exportOf := by
  obtain ⟨thunkOf, unpack', exportOf', htbl⟩ := S.tbl
  have hm := K.terms
  rw [htbl] at hm ⊢
  cases hm
  rfl

/-- **A dynamic fun call that raised** (`RtcallClause.ResolverSite`). -/
theorem fun_raised_site (S : ProgStat P abiReal row sigs) {g : Nat} (hg : g < P.nfun) {names : List String}
    {pid : EntityId} (BL : BifLink P names pid) {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (K : Keys P unpack exportOf) (AL : ApplyLink P exportOf)
    {dep : Nat → Nat → Bool} {ci : Usize} {j : Nat} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hC : (P.W g).C ci j = some cl) {n : U32} (hcop : cl.op = .CallRt .ApplyFun n) {s s' : MachEv.State World}
    (hpid : s.proc.pid = pid)
    (fs : s.func = g) (ps : s.m.pc = cl.pos.val) (quiet : s.proc.pendingExit = none)
    (callers : ∀ fr ∈ s.frames, (∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp) ∨ LocalCheck P fr.func (fr.retOp - 1))
    (atR : AtResolver P s) {σ1 : State World} {vf : FullVal} {vs : List FullVal}
    (X : FunAt P dep g cl s σ1 vf vs)
    (notSync : ∀ a f xs evs c, funUnwrap P.prog.isApply vf vs = .call a f xs evs c →
      (P.prog.atomName a, P.prog.atomName f, xs.length) ∉ f0SyncOnly)
    {mode : CallMode} (src : FunStep (P.X g) σ1 vf vs mode)
    (hn : RaiseLand.StackLand P.code σ1) (hcal : P.tbl.calleeAt P.prog s.func s.m.pc = some (.rt .ApplyFun)) {tr : Trace}
    (sat : MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row (.rt .ApplyFun)) s tr s')
    (hz : s'.m.regs P.arch.retReg = 0) : ResolverSite P abiReal s σ1 := by
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  have hfun := fun_sem_of S K
  obtain ⟨w₁, hh⟩ := fun_holds hfun sat
  refine ⟨atR, ?_, RetSiteOf.not_stepAt_resolver (by rw [fs]; exact (S.fn g hg).table) S.uniq atR, fun cal h => ?_⟩
  · obtain ⟨ops, pcs, h1, h2, h3, h4, h5, h6⟩ := AL.codeFun g hg _ _ cl hC n hcop
    exact ⟨ops, pcs, ⟨h1, by rw [fs]; exact h2, by rw [fs]; exact h3, by rw [ps]; exact h4, quiet, callers⟩, h5,
      by rw [ps]; exact h6⟩
  obtain rfl : cal = .rt .ApplyFun := Option.some.inj (h.symm.trans hcal)
  have zero := fun_zero hh X.func X.arity X.args BL.xret0 AL.nonzero AL.code0 hz
  have notLegacy : ∀ e caps, vf ≠ .fn (.legacy e) caps := fun e _ hv =>
    MachEv.FullRepr.not_legacy (hv ▸ X.func) e rfl
  have eU : (P.X g).runtime.isApply = P.prog.isApply := by rw [e4]; exact AL.applies.symm
  have sh := funUnwrap_shown P.prog.isApply ⟨_, X.func⟩ (shown_of_args X.args)
  refine rowRaises_fun hfun X.func X.arity X.args ?_ ?_ ?_ ?_
  · -- a builtin raised
    rintro a f xs evs c hu adm outcome w₂ tr' hst
    obtain ⟨e, hstep⟩ := zero.1 _ _ _ _ _ hu adm
    have same3 := hstep.symm.trans hst
    have ho : BifOutcome.raised e = outcome := congrArg (fun q => q.1) same3
    have hev : tr = tr' := congrArg (fun q => q.2.2) same3
    rw [hu] at sh
    obtain ⟨argWord, same⟩ := words_of_shown sh
    have admC : F0Commutes (P.prog.atomName a) (P.prog.atomName f) xs.length := ⟨adm, notSync a f xs evs c hu⟩
    obtain ⟨-, buX, flX, ahX, modX, hmod, sameX⟩ :=
      own_ctx S hg BL hpid (s := s) X.md (fs.trans eF.symm) X.ahead admC rfl same
    obtain ⟨-, msgs, apart, -⟩ := ahX
    have hstepX : (P.X g).runtime.bifStep s.proc.world ((P.X g).prog.modAtom s.func) a f xs =
        (.raised e, w₁, tr) := by
      rw [e4, eP]
      exact hstep
    rw [modX, ← X.md] at hstepX
    have o := flX.1.builtin σ1.currentModule a f _ flX.2 apart
    have trX := (P.X g).runtime.bifStep_trace_of_outcome o
    rw [hstepX] at o trX
    obtain ⟨trs, pr, t1, t2, -⟩ := fun_raised_from src hn.frame notLegacy (by rw [eU]; exact hu) buX
      (BeamcProofs.Sim.F0.argsRepr_no_ctx sameX) o.symm
    rw [e4, e5] at t2
    exact ⟨e, trs, _, ho.symm, (t1.trans (congrArg eraseInternalEvents trX.symm)).trans (by rw [hev]), t2⟩
  · -- a name the image does not have
    rintro a f xs evs c hu adm
    obtain ⟨none, notFirst⟩ := zero.2.1 _ _ _ _ _ hu adm
    obtain ⟨trs, pr, t1, -, t2⟩ := fun_ends_from src hn.frame notLegacy (e := ⟨.error, .atom atomUndef, .nil⟩) fun s => by
      rw [eU, hu]
      exact run_undefined (by rw [e5]; exact AL.missing a f _ adm none notFirst) s mode
    rw [e4, e5] at t2
    exact ⟨none, trs, _, t1, t2⟩
  · -- a local fun: the image's own has few parameters, so its arity is another one
    rintro fv m index n caps xs evs c hu
    have ne : n ≠ xs.length := by
      intro hn
      have big := zero.2.2 _ _ _ _ _ _ _ _ hu hn
      rw [hu] at sh
      obtain ⟨e, sh, -⟩ := sh
      rw [e] at sh
      obtain ⟨code, hlam⟩ := lambda_of_shown sh
      have few := (AL.lambda _ _ _ _ _ hlam).1
      have e256 : abiReal.xMax = 256 := by simp [abiReal]
      omega
    obtain ⟨trs, pr, t1, -, t2⟩ := fun_ends_from src hn.frame notLegacy
      (e := ⟨.error, .tuple [.atom atomBadarity, .tuple [fv, xs.foldr FullVal.cons .nil]], .nil⟩) fun s => by
      rw [eU, hu]
      exact run_badarity ne s mode
    rw [e4, e5] at t2
    exact ⟨ne, trs, _, t1, t2⟩
  · -- the unwrapping failed
    rintro e evs c hu
    obtain ⟨trs, pr, t1, -, t2⟩ := fun_ends_from src hn.frame notLegacy (e := e) fun s => by
      rw [eU, hu]
      rfl
    rw [e4, e5] at t2
    exact ⟨trs, _, t1, t2⟩

/-- **A dynamic fun call that raised on the `f0SyncOnly` path** (`Wall 1 A2`). -/
theorem fun_raised_site_sync (S : ProgStat P abiReal row sigs) {g : Nat} (hg : g < P.nfun) {names : List String}
    {pid : EntityId} (BL : BifLink P names pid) {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (K : Keys P unpack exportOf) (AL : ApplyLink P exportOf)
    {dep : Nat → Nat → Bool} {ci : Usize} {j : Nat} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hC : (P.W g).C ci j = some cl) {n : U32} (hcop : cl.op = .CallRt .ApplyFun n) {s s' : MachEv.State World}
    (hpid : s.proc.pid = pid)
    (fs : s.func = g) (ps : s.m.pc = cl.pos.val) (quiet : s.proc.pendingExit = none)
    (callers : ∀ fr ∈ s.frames, (∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp) ∨ LocalCheck P fr.func (fr.retOp - 1))
    (atR : AtResolver P s) {σ1 σsync : State World} {vf : FullVal} {vs : List FullVal}
    (X : FunAt P dep g cl s σ1 vf vs)
    {a₀ f₀ : Nat} {xs₀ : List FullVal} {evs₀ : Trace} {c₀ : Nat}
    (hu0 : funUnwrap P.prog.isApply vf vs = .call a₀ f₀ xs₀ evs₀ c₀)
    (adm0 : F0Builtin (P.prog.atomName a₀) (P.prog.atomName f₀) xs₀.length)
    (sameWorld : σsync.process.world = s.proc.world) (sameMod : σsync.currentModule = σ1.currentModule)
    {mode : CallMode} (src : FunStep (P.X g) σsync vf vs mode)
    (hn : RaiseLand.StackLand P.code σsync) (hcal : P.tbl.calleeAt P.prog s.func s.m.pc = some (.rt .ApplyFun)) {tr : Trace}
    (sat : MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row (.rt .ApplyFun)) s tr s')
    (hz : s'.m.regs P.arch.retReg = 0) : ResolverSite P abiReal s σsync := by
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  have hfun := fun_sem_of S K
  obtain ⟨w₁, hh⟩ := fun_holds hfun sat
  refine ⟨atR, ?_, RetSiteOf.not_stepAt_resolver (by rw [fs]; exact (S.fn g hg).table) S.uniq atR, fun cal h => ?_⟩
  · obtain ⟨ops, pcs, h1, h2, h3, h4, h5, h6⟩ := AL.codeFun g hg _ _ cl hC n hcop
    exact ⟨ops, pcs, ⟨h1, by rw [fs]; exact h2, by rw [fs]; exact h3, by rw [ps]; exact h4, quiet, callers⟩, h5,
      by rw [ps]; exact h6⟩
  obtain rfl : cal = .rt .ApplyFun := Option.some.inj (h.symm.trans hcal)
  have zero := fun_zero hh X.func X.arity X.args BL.xret0 AL.nonzero AL.code0 hz
  have notLegacy : ∀ e caps, vf ≠ .fn (.legacy e) caps := fun e _ hv =>
    MachEv.FullRepr.not_legacy (hv ▸ X.func) e rfl
  have eU : (P.X g).runtime.isApply = P.prog.isApply := by rw [e4]; exact AL.applies.symm
  have sh := funUnwrap_shown P.prog.isApply ⟨_, X.func⟩ (shown_of_args X.args)
  refine rowRaises_fun hfun X.func X.arity X.args ?_ ?_ ?_ ?_
  · rintro a f xs evs c hu adm outcome w₂ tr' hst
    rw [hu0] at hu; cases hu
    obtain ⟨e, hstep⟩ := zero.1 _ _ _ _ _ hu0 adm0
    have same3 := hstep.symm.trans hst
    have ho : BifOutcome.raised e = outcome := congrArg (fun q => q.1) same3
    have hev : tr = tr' := congrArg (fun q => q.2.2) same3
    rw [hu0] at sh
    obtain ⟨argWord, same⟩ := words_of_shown sh
    obtain ⟨-, buX, -, -, modX, hmod, sameX⟩ :=
      own_ctx_base S hg BL hpid (s := s) X.md (fs.trans eF.symm) X.ahead adm0 rfl same
    have hstepX : (P.X g).runtime.bifStep σsync.process.world σsync.currentModule a₀ f₀ xs₀ =
        (.raised e, w₁, tr) := by
      rw [sameWorld, sameMod, X.md, ← modX, e4, eP]
      exact hstep
    obtain ⟨trs, pr, t1, t2, -⟩ := fun_raised_from src hn.frame notLegacy (by rw [eU]; exact hu0) buX
      (BeamcProofs.Sim.F0.argsRepr_no_ctx sameX) (e := e) (congrArg Prod.fst hstepX)
    rw [e4, e5] at t2
    exact ⟨e, trs, _, ho.symm, (t1.trans (congrArg eraseInternalEvents (by rw [hstepX]))).trans (by rw [hev]), t2⟩
  · rintro a f xs evs c hu adm
    rw [hu0] at hu; cases hu; exact absurd adm0 adm
  · rintro fv m index n caps xs evs c hu
    rw [hu0] at hu; cases hu
  · rintro e evs c hu
    rw [hu0] at hu; cases hu

/-- **Both sides at a dynamic fun call of the run** (`FunAt`), whatever the resolver answers. -/
theorem fun_at (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) {g : Nat} (hg : g < P.nfun)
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
    (hcop : cl.op = .CallRt .ApplyFun n) :
    ∃ vf vs, FunAt P dep g cl (movePc (R.T.st k.1) cl.pos.val) σ1 vf vs := by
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
  obtain ⟨_, _, _, _, _, a2, nr, σ1', tr1', vf, vs, -, -, run', stop', md, safe, src, -, h2, hk2, h16, rf, same⟩ :=
    fun_pair R0 S hg G H hcop al8 hnc
  obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
  rw [eσ] at md safe src
  have len : nr.val = vs.length := by
    have h := List.Forall₂.length_eq same
    simpa using h
  rw [len] at same h16
  refine ⟨vf, vs, hereS, rf, same, ?_, h16, md, safe,
    stack.2.2.1.keep pk.world pk.mailbox pk.pid rfl rfl rfl (BeamcProofs.CertCheck.CutWalk.viewLe_refl _), src⟩
  have h := funArity_at (τ := trajOf R) (n := j) init hinj (by show (R.T.st j).outcome = _; rw [hsj]; exact stack.1.1)
    (by show (R.T.st j).func = _; rw [hsj]; exact fk) (S.facts g hg).code (c := cl)
    (congrArg (fun s => s.m.pc) hsj) hcop (F.args _ _ cl A.call) (fun cal h => cs.run.noPoll _ _ _ h) h2 hk2
  have h : P.arch.arg (R.T.st j).m 2 = nr.bv := h
  rw [hsj] at h
  rw [h, ← len]
  rfl

set_option maxHeartbeats 1000000 in
/-- **What a dynamic tail fun call did** (`StepFacts.out` there). -/
theorem out_tailFun (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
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
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) (pk : ProcKeep σs σ1) {n : U32}
    (hcop : cl.op = .CallRt .ApplyFun n)
    (safeSync : ∀ pending w',
      isSyncCallSite (P.X g).code σ1 →
      SyncStep (P.X g).runtime σ1.process.pid (P.X g).prog.f0Adm drainPrefix σ1.process.world pending w' →
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code)
        { σ1 with process := { σ1.process with
            world := w'
            mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } })
    (hT : TailRes (P.W g) cl) :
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
  obtain ⟨coll, next⟩ : (P.tbl.row (.rt .ApplyFun)).collects = true ∧ (P.tbl.row (.rt .ApplyFun)).resumes = .next := by
    obtain ⟨thunkOf, unpack', exportOf', htbl⟩ := S.tbl
    rw [htbl]
    exact ⟨rfl, rfl⟩
  have opP : ∀ q, P.prog.opAt g q = (P.W g).mf.ops.val[q]? := by
    intro q
    simp [MachEv.Prog.opAt, F.table.code]
  have hopP : P.prog.opAt g cl.pos.val = some (.CallRt .ApplyFun n) := by
    rw [opP]
    exact cl.atOp.trans (congrArg some hcop)
  have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.rt .ApplyFun) := by
    simp [MachEv.AbiTable.calleeAt, hopP]
  obtain ⟨vf, vs, X⟩ := fun_at R0 S r hg G cs init here hop trav hI hp hx hl hk stack A he ra run stop pk hcop
  obtain ⟨b, sb, fn, xs, fRow⟩ : ∃ b sb fn us, FunRow (P.X g) σ1 b sb fn us vf vs := by
    rcases X.src with ⟨-, h⟩ | ⟨⟨_, _, _, _, _, h⟩, -⟩
    · exact h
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
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha, BS, -, -, -, -, -, -, -⟩ := fun_pair R0 S hg G H hcop al8 hnc
  have free : σ1.frame.caught = none := by
    have pos := pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk
    obtain ⟨rq, qq, h1, h2⟩ := BeamcProofs.CertCheck.CaughtPos.term_at fRow.code fRow.hb
    have at_ : (P.code.blocks σ1.currentModule)[σ1.frame.point.pc]? = some rq := by
      rw [← e5, md, fRow.pc]
      exact h1
    have erq : rq = .control (.callClosure (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry fn)
        (xs.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)) .tail) := by
      rw [fRow.term] at h2
      simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.termExt,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.term] using h2.symm
    rw [erq] at at_
    refine pos.none_at_row at_ ?_ ?_ ?_ <;> intro h <;>
      first | (cases h; done) | (intro _ h; cases h; done) | (intro h; cases h; done)
  have up : dep g cl.pos.val = true := by
    obtain ⟨-, -, l, n2, -, -, o3, -⟩ := id hT
    exact cs.run.callRt g _ _ _ hopP (cs.run.up _ _ (cs.run.depth.exit _ _ _ ((opP _).trans o3)).1)
  have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
    obtain ⟨_, _, _, _, _, -, -, hcr, -⟩ := BS.clob
    have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BS.noNone
      fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
    rw [x86] at fr
    exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H ha BS.kind BS.col fr
  by_cases raised : ∃ i, k.1 ≤ i ∧ i < k'.1 ∧ R.T.st i = movePc (R.T.st k.1) cl.pos.val ∧ AtResolver P (R.T.st i) ∧
      (R.T.st (i + 1)).m.regs P.arch.retReg = 0
  · obtain ⟨i, -, hik, hsi, atR, hz⟩ := raised
    rw [hsi] at atR
    have hcalS : P.tbl.calleeAt P.prog (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc =
        some (.rt .ApplyFun) := by
      rw [ft]
      exact hcal
    have sat := (BeamcProofs.Sim.F0.step_call' (by rw [hsi]; exact hcalS) (R.T.step i (hin'.le hik))).2
    rw [hsi] at sat
    have hfun := fun_sem_of S K
    obtain ⟨w₁, hh⟩ := fun_holds hfun sat
    have hn : RaiseLand.StackLand P.code σ1 := stack.2.2.2.2.1.keep pk.handlers pk.stack
    have src := funRow_step fRow md
    have eU : (P.X g).runtime.isApply = P.prog.isApply := by rw [e4]; exact AL.applies.symm
    have notLegacy : ∀ e caps, vf ≠ .fn (.legacy e) caps := fun e caps hv =>
      MachEv.FullRepr.not_legacy (hv ▸ X.func) e rfl
    have shown := funUnwrap_shown P.prog.isApply ⟨_, X.func⟩ (shown_of_args X.args)
    have zero := fun_zero hh X.func X.arity X.args BL.xret0 AL.nonzero AL.code0 hz
    by_cases hsync : ∃ a f xs evs c, funUnwrap P.prog.isApply vf vs = .call a f xs evs c ∧
        (P.prog.atomName a, P.prog.atomName f, xs.length) ∈ f0SyncOnly
    · obtain ⟨a₀, f₀, xs₀, evs₀, c₀, hu0, hmem⟩ := hsync
      have adm0 : F0Builtin (P.prog.atomName a₀) (P.prog.atomName f₀) xs₀.length := by
        unfold f0SyncOnly at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
          (rw [h1, h2, h3]; unfold F0Builtin; decide)
      have hsyncX : (P.X g).runtime.Sync (movePc (R.T.st k.1) cl.pos.val).proc.pid (P.X g).prog.f0Adm drainPrefix := by
        rw [e4, eP, hpid k.1 hin, MachEv.Prog.f0Adm_eq_link BL.atoms]
        exact BSync.sync
      obtain ⟨pending, hsyncStep, -, -, -, mboxSync, samePid, sameWorld⟩ :=
        sync_state_of_ahead hsyncX (by rw [e4, eP]; exact X.ahead)
      set σsync : State World :=
        { σ1 with process := { σ1.process with
            world := (movePc (R.T.st k.1) cl.pos.val).proc.world
            mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } }
      have hpid1 : σ1.process.pid = (movePc (R.T.st k.1) cl.pos.val).proc.pid := X.ahead.pid
      have atSync1' : isSyncCallSite (P.X g).code σ1 := by
        obtain ⟨blk', rws, hb', hbe, hcode⟩ := fRow.code
        rw [fRow.hb] at hb'; cases hb'
        obtain ⟨hlen, -, hback⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
        have hlt : rws.length - 1 < rws.length := by omega
        have hrw : rws[rws.length - 1]? = some (rws[rws.length - 1]'hlt) := List.getElem?_eq_getElem hlt
        rcases hback _ _ hrw with ⟨i, hi, _⟩ | ⟨heq, lowered⟩
        · exact absurd hi (by rw [List.getElem?_eq_none (by omega)]; simp)
        · rw [fRow.term] at lowered
          have hat := hcode _ _ hrw
          unfold isSyncCallSite; rw [X.md, fRow.pc, ← heq, hat]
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
      have fRowS : FunRow (P.X g) σsync _ _ _ _ _ _ :=
        ⟨fRow.code, fRow.hb, fRow.term, fRow.pc, fRow.func, fRow.args⟩
      have srcS := funRow_step fRowS md
      have u0 := resolveUnwrapped_of_applyFun hh X.func X.arity X.args
      rw [hu0] at u0
      obtain ⟨-, -, u0⟩ := u0
      rw [ite_eq_left (Or.inl adm0)] at u0
      obtain ⟨outcome, -, hstep, ans⟩ := u0
      obtain ⟨e, rfl, htn⟩ : ∃ e, outcome = .raised e ∧ e.stacktrace = .nil := by
        cases outcome with
        | returned _ => exact absurd (ans.1.symm.trans hz) BL.xret0
        | raised e => exact ⟨e, rfl, ans.2.2.2⟩
      have sh := shown
      rw [hu0] at sh
      obtain ⟨argWord, sameW⟩ := words_of_shown sh
      obtain ⟨-, buX, -, -, modX, hmod, sameX⟩ :=
        own_ctx_base S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) X.md A.pos.1 X.ahead adm0 rfl sameW
      have hstX : (P.X g).runtime.bifStep σsync.process.world σsync.currentModule a₀ f₀ xs₀ =
          (.raised e, w₁, R.T.ev i) := by
        rw [sameWorld, show σsync.currentModule = σ1.currentModule from rfl, md, ← modX, e4, eP]
        exact hstep
      have hnS : RaiseLand.StackLand P.code σsync := stack.2.2.2.2.1.keep pk.handlers pk.stack
      obtain ⟨trs, pr, -, rz, hpr⟩ := fun_raised_from srcS hnS.1 notLegacy (by rw [eU]; exact hu0) buX
        (BeamcProofs.Sim.F0.argsRepr_no_ctx sameX) (e := e) (congrArg Prod.fst hstX)
      have called : Called (P.X g).runtime σsync { σsync with process := pr } a₀ f₀ xs₀ := by
        obtain ⟨-, cm, cp, -⟩ := charge_keeps σsync P.runtime 1
        rw [hpr, e4]
        exact ⟨rfl, cm, cp⟩
      rw [e4] at called
      rw [e4, e5] at rz
      have atSyncP : isSyncCallSite P.code σ1 := by
        obtain ⟨blk', rws, hb', hbe, hcode⟩ := fRow.code
        rw [fRow.hb] at hb'; cases hb'
        obtain ⟨hlen, -, hback⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
        have hlt : rws.length - 1 < rws.length := by omega
        have hrw : rws[rws.length - 1]? = some (rws[rws.length - 1]'hlt) := List.getElem?_eq_getElem hlt
        rcases hback _ _ hrw with ⟨i, hi, _⟩ | ⟨heq, lowered⟩
        · exact absurd hi (by rw [List.getElem?_eq_none (by omega)]; simp)
        · rw [fRow.term] at lowered
          have hat := hcode _ _ hrw
          unfold isSyncCallSite; rw [← e5, X.md, fRow.pc, ← heq, hat]
          unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt at lowered
          simp only [Option.some.injEq] at lowered
          rw [← lowered]; trivial
      refine .resolver_sync atSyncP pending (movePc (R.T.st k.1) cl.pos.val).proc.world hsyncP
        (fun_raised_site_sync S hg BL K AL A.call hcop (s := movePc (R.T.st k.1) cl.pos.val) (hpid k.1 hin) ft rfl stack.1.2
          (callers k.1 cl.pos.val (.rt .ApplyFun) hin (by rw [fk]; exact hcal) (fun h => h)) atR X hu0 adm0 sameWorld rfl srcS hnS hcalS sat hz)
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
          hereq.probe hereS.heap.sep hereS.extra hcalS next (by rw [hfun]; rfl) sat' sa ka
      have stackq : StackR P abiReal R row ks { σsync with process := pr } (R.T.st (q + 1)) :=
        stack_past_sync (σsync := σsync) S x86 rfl hereS next (by rw [hfun]; nofun) (by rw [hfun]; rfl) satq
          ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩ ownq stack
          pk.stack pk.handlers rfl id samePid sameWorld (by rw [← eP]; exact mboxSync) free (.of_eq rfl)
          fun w₂ h => by
            rw [hfun] at h
            have u := resolveUnwrapped_of_applyFun h X.func X.arity X.args
            rw [hu0] at u
            obtain ⟨-, -, u⟩ := u
            rw [ite_eq_left (Or.inl adm0)] at u
            obtain ⟨o2, -, hs2, -⟩ := u
            have hst := called.world
            rw [sameWorld, show σsync.currentModule = σ1.currentModule from rfl, md, ← modX, eP, hs2] at hst
            exact ⟨called.pid, called.mailbox, hst⟩
      have entq := GcRun.entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcalS next satq homes
        (fun h => by rw [coll] at h; cases h) stack.2.1 entC
      have len : (R.T.st k.1).frames.length ≤ (R.T.st k'.1).frames.length := by
        rw [hkq]
        exact Nat.le_of_eq (congrArg List.length cbq.frames).symm
      have pendq := Pending.pend_hop S.ret.nr r.B hop len pend
      rw [hkq] at pendq
      exact unwStacked_here S x86 cs hereq (.inl upq) rz htn (by rw [← e4, ← e5]; exact safeS) stackq entq pendq
    refine .base (.resolver (fun_raised_site S hg BL K AL A.call hcop (s := movePc (R.T.st k.1) cl.pos.val) (hpid k.1 hin) ft rfl stack.1.2
      (callers k.1 cl.pos.val (.rt .ApplyFun) hin (by rw [fk]; exact hcal) (fun h => h)) atR X
      (fun a f xs evs c hu hmem => hsync ⟨a, f, xs, evs, c, hu, hmem⟩) src hn hcalS sat hz)
      fun q hq hkq => ?_)
    obtain ⟨trs, pr, e, tn, rz, eff⟩ : ∃ (trs : Trace) (pr : Process World) (e : Exception), e.stacktrace = .nil ∧
        RaisesFrom P.runtime P.code σ1 trs e { σ1 with process := pr } ∧
        ∀ {tr : Trace} {s1 : MachEv.State World} (w₂ : World),
          MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (.applyFun exportOf)
            (movePc (R.T.st k.1) cl.pos.val) tr w₂ s1 →
          EffectAhead P.runtime P.prog.f0Adm (R.T.st k.1).proc.pid σs
            { σ1 with process := pr } (movePc (R.T.st k.1) cl.pos.val).proc.world w₂ := by
      cases hu : funUnwrap P.prog.isApply vf vs with
      | call a f xs evs c =>
        by_cases adm : F0Builtin (P.prog.atomName a) (P.prog.atomName f) xs.length
        · have u0 := resolveUnwrapped_of_applyFun hh X.func X.arity X.args
          rw [hu] at u0
          obtain ⟨-, -, u0⟩ := u0
          rw [ite_eq_left (Or.inl adm)] at u0
          obtain ⟨outcome, -, hstep, ans⟩ := u0
          obtain ⟨e, rfl, htn⟩ : ∃ e, outcome = .raised e ∧ e.stacktrace = .nil := by
            cases outcome with
            | returned _ => exact absurd (ans.1.symm.trans hz) BL.xret0
            | raised e => exact ⟨e, rfl, ans.2.2.2⟩
          have sh := shown
          rw [hu] at sh
          obtain ⟨argWord, sameW⟩ := words_of_shown sh
          have admC : F0Commutes (P.prog.atomName a) (P.prog.atomName f) xs.length :=
            ⟨adm, fun hmem => hsync ⟨a, f, xs, evs, c, hu, hmem⟩⟩
          obtain ⟨-, buX, flX, ahX, modX, hmod, sameX⟩ :=
            own_ctx S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) X.md A.pos.1 X.ahead admC rfl sameW
          obtain ⟨-, msgs, apart, -⟩ := ahX
          have hstX : (P.X g).runtime.bifStep (movePc (R.T.st k.1) cl.pos.val).proc.world σ1.currentModule a f xs =
              (.raised e, w₁, R.T.ev i) := by
            rw [e4, ← hmod]
            exact hstep
          obtain ⟨trs, pr, -, rz, hpr⟩ := fun_raised_from src hn.1 notLegacy (by rw [eU]; exact hu) buX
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
            have u := resolveUnwrapped_of_applyFun h X.func X.arity X.args
            rw [hu] at u
            obtain ⟨-, -, u⟩ := u
            rw [ite_eq_left (Or.inl adm)] at u
            obtain ⟨o2, -, hs2, -⟩ := u
            exact effect_of_call pk called ⟨xs, o2, rfl, Or.inl adm, sameW, hs2⟩ admC hmod sameW⟩
        · obtain ⟨none, notFirst⟩ := zero.2.1 _ _ _ _ _ hu adm
          obtain ⟨trs, pr, -, keep, rz⟩ := fun_ends_from src hn.1 notLegacy (e := ⟨.error, .atom atomUndef, .nil⟩) fun s => by
            rw [eU, hu]
            exact run_undefined (by rw [e5]; exact AL.missing a f _ adm none notFirst) s .tail
          rw [e4, e5] at rz
          exact ⟨trs, pr, ⟨.error, .atom atomUndef, .nil⟩, rfl, rz, fun w₂ h => effect_of_quiet (pk.trans keep) (by
            have u := resolveUnwrapped_of_applyFun h X.func X.arity X.args
            rw [hu] at u
            obtain ⟨byName, -, u⟩ := u
            rw [ite_eq_right fun h' => adm (h'.elim id byName), none] at u
            exact u.2.1)⟩
      | localFun fv m index n caps xs evs c =>
        have ne : n ≠ xs.length := by
          intro hn'
          have big := zero.2.2 _ _ _ _ _ _ _ _ hu hn'
          have sh := shown
          rw [hu] at sh
          obtain ⟨e, sh, -⟩ := sh
          rw [e] at sh
          obtain ⟨code, hlam⟩ := lambda_of_shown sh
          have few := (AL.lambda _ _ _ _ _ hlam).1
          have e256 : abiReal.xMax = 256 := by simp [abiReal]
          omega
        obtain ⟨trs, pr, -, keep, rz⟩ := fun_ends_from src hn.1 notLegacy
          (e := ⟨.error, .tuple [.atom atomBadarity, .tuple [fv, xs.foldr FullVal.cons .nil]], .nil⟩) fun s => by
            rw [eU, hu]
            exact run_badarity ne s .tail
        rw [e4, e5] at rz
        exact ⟨trs, pr, _, rfl, rz, fun w₂ h => effect_of_quiet (pk.trans keep) (by
          have u := resolveUnwrapped_of_applyFun h X.func X.arity X.args
          rw [hu] at u
          have u : MachEv.resolveLocal P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val) _ w₂ _ fv m index n caps xs := u
          unfold MachEv.resolveLocal at u
          rw [ite_eq_right ne] at u
          exact u.2.1)⟩
      | raise e evs c =>
        obtain ⟨trs, pr, -, keep, rz⟩ := fun_ends_from src hn.1 notLegacy (e := e) fun s => by
          rw [eU, hu]
          rfl
        rw [e4, e5] at rz
        exact ⟨trs, pr, e, funUnwrap_raise_nil _ _ _ hu, rz, fun w₂ h => effect_of_quiet (pk.trans keep) (by
          have u := resolveUnwrapped_of_applyFun h X.func X.arity X.args
          rw [hu] at u
          exact u.2.1)⟩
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
        hereq.probe hereS.heap.sep hereS.extra hcalS next (by rw [hfun]; rfl) sat' sa ka
    have stackq : StackR P abiReal R row ks { σ1 with process := pr } (R.T.st (q + 1)) :=
      stack_past S x86 BL (hpid k.1 hin) rfl hereS next (by rw [hfun]; nofun) (by rw [hfun]; rfl) satq
        ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩ ownq stack pk rfl id free (.of_eq rfl)
        fun w₂ h => eff w₂ (by rw [hfun] at h; exact h)
    have entq := GcRun.entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcalS next satq homes
      (fun h => by rw [coll] at h; cases h) stack.2.1 entC
    have len : (R.T.st k.1).frames.length ≤ (R.T.st k'.1).frames.length := by
      rw [hkq]
      exact Nat.le_of_eq (congrArg List.length cbq.frames).symm
    have pendq := Pending.pend_hop S.ret.nr r.B hop len pend
    rw [hkq] at pendq
    exact unwStacked_here S x86 cs hereq (.inl upq) rz tn (by rw [← e4, ← e5]; exact X.safe) stackq entq pendq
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
  have sat := (BeamcProofs.Sim.F0.step_call' (c := .rt .ApplyFun) (by rw [V.here, ft]; exact hcal)
    (R.T.step j1 hi1)).2
  rw [V.here] at sat
  have PP := V.past
  have cb0 := CallContract.rowSat_callBack sat next hereS.extra
  have hfun := fun_sem_of S K
  obtain ⟨w₁, hh⟩ := fun_holds hfun sat
  have ans := X.answer AL hh V.res.2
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
    refine ⟨cl.pos, ?_, ⟨.rt .ApplyFun, by rw [fE]; exact hcal, .inr (.inr rfl)⟩, .inl hpcE⟩
    rw [fE]
    exact (MacroPred.tail_mfa_at_congr ((F.table.inv ci hs).ok _ _ A.call).pb.2 _ _).symm.trans (tailRes_mfa hT)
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
  have up : dep g cl.pos.val = true := by
    obtain ⟨-, -, l, n2, -, -, o3, -⟩ := id hT
    exact cs.run.callRt g _ _ _ hopP (cs.run.up _ _ (cs.run.depth.exit _ _ _ ((opP _).trans o3)).1)
  have CL := cutLabels_of (S.facts g hg) F.entry
  obtain ⟨land, own1, ent, tgt⟩ := back_resolver R0 S r x86 hg G B hmf frame cs epo pwo here hop trav ep hI hp hx hl hk
    arm stack A he ra hereS hcal next coll (.inr ⟨_, hcop⟩) named up V (noFail_op ho (by nofun)) hv
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H => by
      obtain ⟨a, op0, immB, xs, ro, _, _, _, _, _, _, ha, BS, -, -, -, -, -, resTy, -⟩ :=
        fun_pair R0 S hg G H hcop al8 hnc
      have hne : op0 ≠ certcheck_mach.path_check.B_PRIM := by
        obtain ⟨first, -⟩ := bar_at H
        obtain ⟨op1, _, _, _, _, _, _, which, -, -, -, -, hk, -⟩ :=
          applyFun_step (F.table.inv _ H.hs) (F.table.noErr _ H.hs) H.call hcop ha first
        have hop_eq : op0 = op1 := (opt_verify.seg.StepKind.Barrier.inj (BS.kind.symm.trans hk)).1
        rw [hop_eq]
        rcases which with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · unfold mach_verify.segprod.B_TAIL_FUN certcheck_mach.path_check.B_PRIM; decide
        · unfold mach_verify.segprod.B_CALL_FUN certcheck_mach.path_check.B_PRIM; decide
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
  have atT : AtTail (P.X g) σ1 := ⟨_, _, fRow.hb, fRow.pc, .inr (.inr ⟨_, _, fRow.term⟩)⟩
  have free : σ1.frame.caught = none := by
    have pos := BeamcProofs.RouteB.Checker.StackRun.pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk
    obtain ⟨r, q, h1, h2⟩ := BeamcProofs.CertCheck.CaughtPos.term_at fRow.code fRow.hb
    have at_ : (P.code.blocks σ1.currentModule)[σ1.frame.point.pc]? = some r := by
      rw [← e5, md, fRow.pc]
      exact h1
    obtain rfl : r = .control (.callClosure (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry fn)
        (xs.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)) .tail) := by
      rw [fRow.term] at h2
      simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.termExt,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.term] using h2.symm
    exact pos.none_at_row at_ (by intro h; cases h) (by intro _ _ h; cases h) (by intro _ h; cases h)
  have after : ∀ pr : Process World, (∀ w₂,
      MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (.applyFun exportOf)
        (movePc (R.T.st k.1) cl.pos.val) (R.T.ev j1) w₂ (R.T.st (j1 + 1)) →
      BeamcProofs.CertCheck.WorldAhead.EffectAhead P.runtime
        P.prog.f0Adm (R.T.st k.1).proc.pid σs { σ1 with process := pr }
        (movePc (R.T.st k.1) cl.pos.val).proc.world w₂) →
      StackR P abiReal R row ks { σ1 with process := pr } (R.T.st k'.1) := fun pr eff =>
    stack_past S x86 BL (hpid k.1 hin) rfl hereS next (by rw [hfun]; nofun) (by rw [hfun]; rfl) sat PP own1 stack
      pk rfl id free (.of_eq rfl) fun w₂ h => eff w₂ (by rw [hfun] at h; exact h)
  have eU : (P.X g).runtime.isApply = P.runtime.isApply := by rw [e4]
  have notLegacy : ∀ e caps, vf ≠ .fn (.legacy e) caps := fun e _ hv =>
    MachEv.FullRepr.not_legacy (hv ▸ X.func) e rfl
  rcases ans with ⟨a, f, xs', evs, c', hu, adm, isXret, argWord, v, back0⟩ | ⟨htr, -, h, ys, Q⟩
  · have hw : FullRepr (heapView P.arch P.prog (R.T.st k'.1)) (tailResult (P.X g) (R.T.st k'.1)) v := by
      rw [xretW isXret, view]
      exact back0.word
    have back : BifBack P.arch P.prog P.runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1) (R.T.ev j1) w₁
        argWord (tailResult (P.X g) (R.T.st k'.1)) a f xs'.length xs' v :=
      ⟨back0.len, back0.adm, back0.repr, back0.step, hw⟩
    have backX : BifBack (P.X g).arch (P.X g).prog (P.X g).runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1)
        (R.T.ev j1) w₁ argWord (tailResult (P.X g) (R.T.st k'.1)) a f xs'.length xs' v := by
      rw [eA, eP, e4]
      exact back
    by_cases hsync : (P.prog.atomName a, P.prog.atomName f, xs'.length) ∈ f0SyncOnly
    · have hsyncX : (P.X g).runtime.Sync (movePc (R.T.st k.1) cl.pos.val).proc.pid (P.X g).prog.f0Adm drainPrefix := by
        rw [e4, eP, hpid k.1 hin, MachEv.Prog.f0Adm_eq_link BL.atoms]
        exact BSync.sync
      obtain ⟨pending, hsyncStep, -, -, -, mboxSync, samePid, sameWorld⟩ :=
        sync_state_of_ahead hsyncX (by rw [e4, eP]; exact X.ahead)
      set σsync : State World :=
        { σ1 with process := { σ1.process with
            world := (movePc (R.T.st k.1) cl.pos.val).proc.world
            mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } }
      have hpid1 : σ1.process.pid = (movePc (R.T.st k.1) cl.pos.val).proc.pid := X.ahead.pid
      have atSync1' : isSyncCallSite (P.X g).code σ1 := by
        obtain ⟨blk', rws, hb', hbe, hcode⟩ := fRow.code
        rw [fRow.hb] at hb'; cases hb'
        obtain ⟨hlen, -, hback⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
        have hlt : rws.length - 1 < rws.length := by omega
        have hrw : rws[rws.length - 1]? = some (rws[rws.length - 1]'hlt) := List.getElem?_eq_getElem hlt
        rcases hback _ _ hrw with ⟨i, hi, _⟩ | ⟨heq, lowered⟩
        · exact absurd hi (by rw [List.getElem?_eq_none (by omega)]; simp)
        · rw [fRow.term] at lowered
          have hat := hcode _ _ hrw
          unfold isSyncCallSite; rw [X.md, fRow.pc, ← heq, hat]
          unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt at lowered
          simp only [Option.some.injEq] at lowered
          rw [← lowered]; trivial
      have safeS : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σsync :=
        safeSync pending (movePc (R.T.st k.1) cl.pos.val).proc.world atSync1' (hpid1 ▸ hsyncStep)
      obtain ⟨-, buX, -, -, modX, hmod, sameX⟩ :=
        own_ctx_base S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) md A.pos.1 X.ahead adm rfl back0.repr
      have fRowS : FunRow (P.X g) σsync _ _ _ _ _ _ :=
        ⟨fRow.code, fRow.hb, fRow.term, fRow.pc, fRow.func, fRow.args⟩
      obtain ⟨pr, gone, called, ts⟩ := funRow_both_sync fRowS md safeS notLegacy (by rw [eU]; exact hu) buX backX
        sameWorld modX sameX
      rw [e4] at called
      obtain ⟨_, hgone, -⟩ := id gone
      have atSync1 : isSyncCallSite (P.X g).code σ1 := by
        obtain ⟨blk', rws, hb', hbe, hcode⟩ := fRow.code
        rw [fRow.hb] at hb'; cases hb'
        obtain ⟨hlen, -, hback⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
        have hlt : rws.length - 1 < rws.length := by omega
        have hrw : rws[rws.length - 1]? = some (rws[rws.length - 1]'hlt) := List.getElem?_eq_getElem hlt
        rcases hback _ _ hrw with ⟨i, hi, _⟩ | ⟨heq, lowered⟩
        · exact absurd hi (by rw [List.getElem?_eq_none (by omega)]; simp)
        · rw [fRow.term] at lowered
          have hat := hcode _ _ hrw
          unfold isSyncCallSite; rw [X.md, fRow.pc, ← heq, hat]
          unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt at lowered
          simp only [Option.some.injEq] at lowered
          rw [← lowered]; trivial
      have hQ : AnsweredSync P abiReal (P.X g) drainPrefix (StackR P abiReal R row) ks (R.T.st k'.1) ev σ1 σsync :=
        ⟨atSync1, pending, (movePc (R.T.st k.1) cl.pos.val).proc.world, hpid1 ▸ hsyncStep,
          Or.inr ⟨atT, rfl, pr, _, ts, congrArg eraseInternalEvents hev,
            stack_past_sync (σsync := σsync) S x86 rfl hereS next (by rw [hfun]; nofun) (by rw [hfun]; rfl) sat PP own1
              stack pk.stack pk.handlers rfl id samePid sameWorld (by rw [← eP]; exact mboxSync) free (.of_eq rfl)
              (fun w₂ h => by
                rw [hfun] at h
                rcases X.answer AL h V.res.2 with ⟨_, _, _, _, _, hu', -, -, _, v', b'⟩ | ⟨-, -, _, _, Q⟩
                · cases hu.symm.trans hu'
                  have hst := called.world
                  rw [sameWorld, show σsync.currentModule = σ1.currentModule from rfl, ← hmod, b'.step] at hst
                  exact ⟨called.pid, called.mailbox, hst⟩
                · have at_ := Q.entry; rw [isXret, S.xret] at at_; cases at_),
            tailW_xret S.shared hg hgone exit (hr.trans isXret)⟩⟩
      exact .returned_sync land _ (runs_core_sync (Q := AnsweredSync P abiReal (P.X g) drainPrefix (StackR P abiReal R row) ks (R.T.st k'.1) ev) R0
        S hg hI H (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩) run stop (hpid1 ▸ hsyncStep) hQ
        (fun R' st2 res held hreg => .inl ⟨.inl (CallBack.of_sync (σsync := σsync) rfl rfl (callBack_tailBif fRow.hb fRow.pc held gone)), hreg⟩) tgt) ent
    · obtain ⟨-, buX, flX, ahX, modX, hmod, sameX⟩ :=
        own_ctx S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) md A.pos.1 X.ahead ⟨adm, hsync⟩ rfl back0.repr
      obtain ⟨pr, gone, called, ts⟩ := funRow_both fRow md X.safe notLegacy (by rw [eU]; exact hu) buX backX flX.1 flX.2 ahX modX sameX
      rw [e4] at called
      obtain ⟨_, hgone, -⟩ := id gone
      have hQ : Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev σ1 σ1 :=
        Or.inr ⟨atT, rfl, pr, _, ts, congrArg eraseInternalEvents hev, (after pr fun w₂ h => by
          rcases X.answer AL h V.res.2 with ⟨_, _, _, _, _, hu', -, -, _, v', b'⟩ | ⟨-, -, _, _, Q⟩
          · cases hu.symm.trans hu'
            exact effect_of_call pk called ⟨_, .returned v', b'.len, b'.adm, b'.repr, b'.step⟩ ⟨adm, hsync⟩ hmod b'.repr
          · have at_ := Q.entry
            rw [isXret, S.xret] at at_
            cases at_), tailW_xret S.shared hg hgone exit (hr.trans isXret)⟩
      exact .base (.returned land _ (runs_core (Q := Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev) R0
        S hg hI H (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩) run stop hQ (fun R' st2 res held hreg => .inl ⟨.inl (callBack_tailBif fRow.hb fRow.pc held gone), hreg⟩) tgt) ent)
  · obtain ⟨evs, her, hstep⟩ := funRow_entered fRow md notLegacy (a := (P.X h).m) (pc := (P.X h).base) (ys := ys)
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
        rcases X.answer AL h V.res.2 with ⟨_, _, _, _, _, -, -, isXret, -⟩ | ⟨-, hw₂, -⟩
        · have at_ := Q.entry
          rw [isXret, S.xret] at at_
          cases at_
        · exact effect_of_quiet (pk.trans ⟨c1, c2, c3, rfl, id, fun _ => id⟩) hw₂),
        tailW_entered S.shared hg hstep enter⟩
    exact .base (.returned land _ (runs_core (Q := Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev) R0
      S hg hI H (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩) run stop hQ (fun R' st2 res _ hreg =>
        .inl ⟨.inl (callBack_left fRow.hb fRow.pc X.safe (.inr ⟨_, _, _, _, hstep⟩)), hreg⟩) tgt) ent)

set_option maxHeartbeats 1000000 in
/-- **What a dynamic fun call did where it is no tail call** (`StepFacts.out` there). -/
theorem out_callFun (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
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
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) (pk : ProcKeep σs σ1) {n : U32}
    (hcop : cl.op = .CallRt .ApplyFun n)
    (safeSync : ∀ pending w',
      isSyncCallSite (P.X g).code σ1 →
      SyncStep (P.X g).runtime σ1.process.pid (P.X g).prog.f0Adm drainPrefix σ1.process.world pending w' →
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code)
        { σ1 with process := { σ1.process with
            world := w'
            mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } })
    (nT : ¬ TailRes (P.W g) cl) (enter : ∀ j, k'.1 = j + 4 → Resolved P R.T.st j →
      R.T.st j = movePc (R.T.st k.1) cl.pos.val → (R.T.st (j + 1)).m.regs P.arch.retReg ≠ P.prog.xret →
      (∀ i, k.1 ≤ i → i < k'.1 → R.T.st i = movePc (R.T.st k.1) cl.pos.val → AtResolver P (R.T.st i) →
        (R.T.st (i + 1)).m.regs P.arch.retReg ≠ 0) →
      RtOutCut P abiReal R drainPrefix (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
        (movePc (R.T.st k.1) cl.pos.val)) :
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
  have ho : BeamcProofs.RouteB.E2.ResOp cl.op := .inr (.inr ⟨n, hcop⟩)
  obtain ⟨coll, next⟩ : (P.tbl.row (.rt .ApplyFun)).collects = true ∧ (P.tbl.row (.rt .ApplyFun)).resumes = .next := by
    obtain ⟨thunkOf, unpack', exportOf', htbl⟩ := S.tbl
    rw [htbl]
    exact ⟨rfl, rfl⟩
  have opP : ∀ q, P.prog.opAt g q = (P.W g).mf.ops.val[q]? := by
    intro q
    simp [MachEv.Prog.opAt, F.table.code]
  have hopP : P.prog.opAt g cl.pos.val = some (.CallRt .ApplyFun n) := by
    rw [opP]
    exact cl.atOp.trans (congrArg some hcop)
  have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.rt .ApplyFun) := by
    simp [MachEv.AbiTable.calleeAt, hopP]
  obtain ⟨vf, vs, X⟩ := fun_at R0 S r hg G cs init here hop trav hI hp hx hl hk stack A he ra run stop pk hcop
  obtain ⟨⟨op, imm, args, roots, ws, hr⟩, b, j, sb, dst, fn, us, cRow⟩ := X.src.resolve_left fun h => nT h.1
  have hereS := X.here
  have md := X.md
  have hm := r.mem k.1 hin
  have al8 := hm.al8
  have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → (R.T.st k.1).proc.ctxAddrs y = false := fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)
  obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0, args0, H⟩ :=
    bar_here S hg hp hx hl hk hI A ra
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha, BS, -, -, -, -, -, -, -⟩ := fun_pair R0 S hg G H hcop al8 hnc
  have free : σ1.frame.caught = none := by
    have pos := pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk
    obtain ⟨rq, qq, h1, h2⟩ := BeamcProofs.CertCheck.CaughtPos.row_at cRow.code cRow.hb cRow.hk
    have at_ : (P.code.blocks σ1.currentModule)[σ1.frame.point.pc]? = some rq := by
      rw [← e5, md, cRow.pc]
      exact h1
    have erq : rq = .control (.callClosure (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry fn)
        (us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry))
        (.keep (slot (P.X g).entry dst))) := by
      simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] using h2.symm
    rw [erq] at at_
    refine pos.none_at_row at_ ?_ ?_ ?_ <;> intro h <;>
      first | (cases h; done) | (intro _ h; cases h; done) | (intro h; cases h; done)
  have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
    obtain ⟨_, _, _, _, _, -, -, hcr, -⟩ := BS.clob
    have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BS.noNone
      fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
    rw [x86] at fr
    exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H ha BS.kind BS.col fr
  by_cases raised : ∃ i, k.1 ≤ i ∧ i < k'.1 ∧ R.T.st i = movePc (R.T.st k.1) cl.pos.val ∧ AtResolver P (R.T.st i) ∧
      (R.T.st (i + 1)).m.regs P.arch.retReg = 0
  · obtain ⟨i, -, hik, hsi, atR, hz⟩ := raised
    rw [hsi] at atR
    have hcalS : P.tbl.calleeAt P.prog (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc =
        some (.rt .ApplyFun) := by
      rw [ft]
      exact hcal
    have sat := (BeamcProofs.Sim.F0.step_call' (by rw [hsi]; exact hcalS) (R.T.step i (hin'.le hik))).2
    rw [hsi] at sat
    have hfun := fun_sem_of S K
    obtain ⟨w₁, hh⟩ := fun_holds hfun sat
    have hn : RaiseLand.StackLand P.code σ1 := stack.2.2.2.2.1.keep pk.handlers pk.stack
    have src := callFunRow_step cRow X.md
    have eU : (P.X g).runtime.isApply = P.prog.isApply := by rw [e4]; exact AL.applies.symm
    have notLegacy : ∀ e caps, vf ≠ .fn (.legacy e) caps := fun e caps hv =>
      MachEv.FullRepr.not_legacy (hv ▸ X.func) e rfl
    have shown := funUnwrap_shown P.prog.isApply ⟨_, X.func⟩ (shown_of_args X.args)
    have zero := fun_zero hh X.func X.arity X.args BL.xret0 AL.nonzero AL.code0 hz
    obtain ⟨hs, -⟩ := A.bar
    have ok' := (F.table.inv ci hs).ok _ _ A.call
    have eqc := cl.eq
    rw [hr] at eqc
    obtain ⟨-, -, hrA⟩ := barrier_of_resOp ho eqc
    have hres : mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true :=
      resolver_call_at_congr (ok'.pb.2.trans (one_op_ext cl.eq).rest) hrA
    obtain ⟨l, n1, o1, o2, o3⟩ := MacroWindow.resolver_ops hres
    have up1 : dep g (cl.pos.val + 1) = true := by
      have u3 := cs.run.depth.callInd _ _ _ _ ((opP _).trans o3)
      have u2 := (cs.run.depth.next _ _ _ ((opP _).trans o2) (by unfold BeamcProofs.Top.DepthKeeping; simp)).symm.trans u3
      exact (cs.run.depth.next _ _ _ ((opP _).trans o1) (by unfold BeamcProofs.Top.DepthKeeping; simp)).symm.trans u2
    by_cases hsync : ∃ a f xs evs c, funUnwrap P.prog.isApply vf vs = .call a f xs evs c ∧
        (P.prog.atomName a, P.prog.atomName f, xs.length) ∈ f0SyncOnly
    · obtain ⟨a₀, f₀, xs₀, evs₀, c₀, hu0, hmem⟩ := hsync
      have adm0 : F0Builtin (P.prog.atomName a₀) (P.prog.atomName f₀) xs₀.length := by
        unfold f0SyncOnly at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
          (rw [h1, h2, h3]; unfold F0Builtin; decide)
      have hsyncX : (P.X g).runtime.Sync (movePc (R.T.st k.1) cl.pos.val).proc.pid (P.X g).prog.f0Adm drainPrefix := by
        rw [e4, eP, hpid k.1 hin, MachEv.Prog.f0Adm_eq_link BL.atoms]
        exact BSync.sync
      obtain ⟨pending, hsyncStep, -, -, -, mboxSync, samePid, sameWorld⟩ :=
        sync_state_of_ahead hsyncX (by rw [e4, eP]; exact X.ahead)
      set σsync : State World :=
        { σ1 with process := { σ1.process with
            world := (movePc (R.T.st k.1) cl.pos.val).proc.world
            mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } }
      have hpid1 : σ1.process.pid = (movePc (R.T.st k.1) cl.pos.val).proc.pid := X.ahead.pid
      have atSync1' : isSyncCallSite (P.X g).code σ1 := by
        obtain ⟨blk', rws, hb', hbe, hcode⟩ := cRow.code
        rw [cRow.hb] at hb'; cases hb'
        obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
        obtain ⟨rw', hrw, lowered⟩ := fwd _ _ cRow.hk
        have hat := hcode _ rw' hrw
        unfold isSyncCallSite; rw [md, cRow.pc, hat]
        unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt at lowered
        simp only [Option.bind_eq_bind, Option.some.injEq] at lowered
        rw [← lowered]; trivial
      have safeS : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σsync :=
        safeSync pending (movePc (R.T.st k.1) cl.pos.val).proc.world atSync1' (hpid1 ▸ hsyncStep)
      have hsyncP : SyncStep P.runtime σ1.process.pid P.prog.f0Adm drainPrefix σ1.process.world pending
          (movePc (R.T.st k.1) cl.pos.val).proc.world := by
        rw [e4, eP] at hsyncStep
        rw [hpid1]
        exact hsyncStep
      have cRowS : CallFunRow (P.X g) σsync _ _ _ _ _ _ _ _ :=
        ⟨cRow.code, cRow.hb, cRow.hk, cRow.nc, cRow.pc, cRow.func, cRow.args, cRow.ty⟩
      have srcS := callFunRow_step cRowS md
      have u0 := resolveUnwrapped_of_applyFun hh X.func X.arity X.args
      rw [hu0] at u0
      obtain ⟨-, -, u0⟩ := u0
      rw [ite_eq_left (Or.inl adm0)] at u0
      obtain ⟨outcome, -, hstep, ans⟩ := u0
      obtain ⟨e, rfl, htn⟩ : ∃ e, outcome = .raised e ∧ e.stacktrace = .nil := by
        cases outcome with
        | returned _ => exact absurd (ans.1.symm.trans hz) BL.xret0
        | raised e => exact ⟨e, rfl, ans.2.2.2⟩
      have sh := shown
      rw [hu0] at sh
      obtain ⟨argWord, sameW⟩ := words_of_shown sh
      obtain ⟨-, buX, -, -, modX, hmod, sameX⟩ :=
        own_ctx_base S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) X.md A.pos.1 X.ahead adm0 rfl sameW
      have hstX : (P.X g).runtime.bifStep σsync.process.world σsync.currentModule a₀ f₀ xs₀ =
          (.raised e, w₁, R.T.ev i) := by
        rw [sameWorld, show σsync.currentModule = σ1.currentModule from rfl, md, ← modX, e4, eP]
        exact hstep
      have hnS : RaiseLand.StackLand P.code σsync := stack.2.2.2.2.1.keep pk.handlers pk.stack
      obtain ⟨trs, pr, -, rz, hpr⟩ := fun_raised_from srcS hnS.1 notLegacy (by rw [eU]; exact hu0) buX
        (BeamcProofs.Sim.F0.argsRepr_no_ctx sameX) (e := e) (congrArg Prod.fst hstX)
      have called : Called (P.X g).runtime σsync { σsync with process := pr } a₀ f₀ xs₀ := by
        obtain ⟨-, cm, cp, -⟩ := charge_keeps σsync P.runtime 1
        rw [hpr, e4]
        exact ⟨rfl, cm, cp⟩
      rw [e4] at called
      rw [e4, e5] at rz
      have atSyncP : isSyncCallSite P.code σ1 := by
        obtain ⟨rq, qq, h1, h2⟩ := BeamcProofs.CertCheck.CaughtPos.row_at cRow.code cRow.hb cRow.hk
        unfold isSyncCallSite; rw [← e5, md, cRow.pc, h1]
        have erq : rq = .control (.callClosure (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry fn)
            (us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry))
            (.keep (slot (P.X g).entry dst))) := by
          simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] using h2.symm
        rw [erq]; trivial
      refine .resolver_sync atSyncP pending (movePc (R.T.st k.1) cl.pos.val).proc.world hsyncP
        (fun_raised_site_sync S hg BL K AL A.call hcop (s := movePc (R.T.st k.1) cl.pos.val) (hpid k.1 hin) ft rfl stack.1.2
          (callers k.1 cl.pos.val (.rt .ApplyFun) hin (by rw [fk]; exact hcal) (fun h => h)) atR X hu0 adm0 sameWorld rfl srcS hnS hcalS sat hz)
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
        exact up1
      have ownq : ∀ a, SiteOk P.arch abiReal P.prog a →
          Kept P.arch abiReal P.prog a (movePc (R.T.st k.1) cl.pos.val) →
          Kept P.arch abiReal P.prog a (R.T.st (q + 1)) := fun a sa ka => by
        have fc := S.ret.fc
        have sat' := satq
        rw [x86] at fc sa ka sat' ⊢
        exact KeptStep.kept_row cs.run cs.probe (tblFacts_of S) (limFacts_of S) fc hereS.frames hereS.probe
          hereq.probe hereS.heap.sep hereS.extra hcalS next (by rw [hfun]; rfl) sat' sa ka
      have stackq : StackR P abiReal R row ks { σsync with process := pr } (R.T.st (q + 1)) :=
        stack_past_sync (σsync := σsync) S x86 rfl hereS next (by rw [hfun]; nofun) (by rw [hfun]; rfl) satq
          ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩ ownq stack
          pk.stack pk.handlers rfl id samePid sameWorld (by rw [← eP]; exact mboxSync) free (.of_eq rfl)
          fun w₂ h => by
            rw [hfun] at h
            have u := resolveUnwrapped_of_applyFun h X.func X.arity X.args
            rw [hu0] at u
            obtain ⟨-, -, u⟩ := u
            rw [ite_eq_left (Or.inl adm0)] at u
            obtain ⟨o2, -, hs2, -⟩ := u
            have hst := called.world
            rw [sameWorld, show σsync.currentModule = σ1.currentModule from rfl, md, ← modX, eP, hs2] at hst
            exact ⟨called.pid, called.mailbox, hst⟩
      have entq := GcRun.entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcalS next satq homes
        (fun h => by rw [coll] at h; cases h) stack.2.1 entC
      have len : (R.T.st k.1).frames.length ≤ (R.T.st k'.1).frames.length := by
        rw [hkq]
        exact Nat.le_of_eq (congrArg List.length cbq.frames).symm
      have pendq := Pending.pend_hop S.ret.nr r.B hop len pend
      rw [hkq] at pendq
      exact unwStacked_here S x86 cs hereq (.inl upq) rz htn (by rw [← e4, ← e5]; exact safeS) stackq entq pendq
    refine .base (.resolver (fun_raised_site S hg BL K AL A.call hcop (s := movePc (R.T.st k.1) cl.pos.val) (hpid k.1 hin) ft rfl stack.1.2
      (callers k.1 cl.pos.val (.rt .ApplyFun) hin (by rw [fk]; exact hcal) (fun h => h)) atR X
      (fun a f xs evs c hu hmem => hsync ⟨a, f, xs, evs, c, hu, hmem⟩) src hn hcalS sat hz)
      fun q hq hkq => ?_)
    obtain ⟨trs, pr, e, tn, rz, eff⟩ : ∃ (trs : Trace) (pr : Process World) (e : Exception), e.stacktrace = .nil ∧
        RaisesFrom P.runtime P.code σ1 trs e { σ1 with process := pr } ∧
        ∀ {tr : Trace} {s1 : MachEv.State World} (w₂ : World),
          MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (.applyFun exportOf)
            (movePc (R.T.st k.1) cl.pos.val) tr w₂ s1 →
          EffectAhead P.runtime P.prog.f0Adm (R.T.st k.1).proc.pid σs
            { σ1 with process := pr } (movePc (R.T.st k.1) cl.pos.val).proc.world w₂ := by
      cases hu : funUnwrap P.prog.isApply vf vs with
      | call a f xs evs c =>
        by_cases adm : F0Builtin (P.prog.atomName a) (P.prog.atomName f) xs.length
        · have u0 := resolveUnwrapped_of_applyFun hh X.func X.arity X.args
          rw [hu] at u0
          obtain ⟨-, -, u0⟩ := u0
          rw [ite_eq_left (Or.inl adm)] at u0
          obtain ⟨outcome, -, hstep, ans⟩ := u0
          obtain ⟨e, rfl, htn⟩ : ∃ e, outcome = .raised e ∧ e.stacktrace = .nil := by
            cases outcome with
            | returned _ => exact absurd (ans.1.symm.trans hz) BL.xret0
            | raised e => exact ⟨e, rfl, ans.2.2.2⟩
          have sh := shown
          rw [hu] at sh
          obtain ⟨argWord, sameW⟩ := words_of_shown sh
          have admC : F0Commutes (P.prog.atomName a) (P.prog.atomName f) xs.length :=
            ⟨adm, fun hmem => hsync ⟨a, f, xs, evs, c, hu, hmem⟩⟩
          obtain ⟨-, buX, flX, ahX, modX, hmod, sameX⟩ :=
            own_ctx S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) X.md A.pos.1 X.ahead admC rfl sameW
          obtain ⟨-, msgs, apart, -⟩ := ahX
          have hstX : (P.X g).runtime.bifStep (movePc (R.T.st k.1) cl.pos.val).proc.world σ1.currentModule a f xs =
              (.raised e, w₁, R.T.ev i) := by
            rw [e4, ← hmod]
            exact hstep
          obtain ⟨trs, pr, -, rz, hpr⟩ := fun_raised_from src hn.1 notLegacy (by rw [eU]; exact hu) buX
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
            have u := resolveUnwrapped_of_applyFun h X.func X.arity X.args
            rw [hu] at u
            obtain ⟨-, -, u⟩ := u
            rw [ite_eq_left (Or.inl adm)] at u
            obtain ⟨o2, -, hs2, -⟩ := u
            exact effect_of_call pk called ⟨xs, o2, rfl, Or.inl adm, sameW, hs2⟩ admC hmod sameW⟩
        · obtain ⟨none, notFirst⟩ := zero.2.1 _ _ _ _ _ hu adm
          obtain ⟨trs, pr, -, keep, rz⟩ := fun_ends_from src hn.1 notLegacy (e := ⟨.error, .atom atomUndef, .nil⟩) fun s => by
            rw [eU, hu]
            exact run_undefined (by rw [e5]; exact AL.missing a f _ adm none notFirst) s (.keep _)
          rw [e4, e5] at rz
          exact ⟨trs, pr, ⟨.error, .atom atomUndef, .nil⟩, rfl, rz, fun w₂ h => effect_of_quiet (pk.trans keep) (by
            have u := resolveUnwrapped_of_applyFun h X.func X.arity X.args
            rw [hu] at u
            obtain ⟨byName, -, u⟩ := u
            rw [ite_eq_right fun h' => adm (h'.elim id byName), none] at u
            exact u.2.1)⟩
      | localFun fv m index n caps xs evs c =>
        have ne : n ≠ xs.length := by
          intro hn'
          have big := zero.2.2 _ _ _ _ _ _ _ _ hu hn'
          have sh := shown
          rw [hu] at sh
          obtain ⟨e, sh, -⟩ := sh
          rw [e] at sh
          obtain ⟨code, hlam⟩ := lambda_of_shown sh
          have few := (AL.lambda _ _ _ _ _ hlam).1
          have e256 : abiReal.xMax = 256 := by simp [abiReal]
          omega
        obtain ⟨trs, pr, -, keep, rz⟩ := fun_ends_from src hn.1 notLegacy
          (e := ⟨.error, .tuple [.atom atomBadarity, .tuple [fv, xs.foldr FullVal.cons .nil]], .nil⟩) fun s => by
            rw [eU, hu]
            exact run_badarity ne s (.keep _)
        rw [e4, e5] at rz
        exact ⟨trs, pr, _, rfl, rz, fun w₂ h => effect_of_quiet (pk.trans keep) (by
          have u := resolveUnwrapped_of_applyFun h X.func X.arity X.args
          rw [hu] at u
          have u : MachEv.resolveLocal P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val) _ w₂ _ fv m index n caps xs := u
          unfold MachEv.resolveLocal at u
          rw [ite_eq_right ne] at u
          exact u.2.1)⟩
      | raise e evs c =>
        obtain ⟨trs, pr, -, keep, rz⟩ := fun_ends_from src hn.1 notLegacy (e := e) fun s => by
          rw [eU, hu]
          rfl
        rw [e4, e5] at rz
        exact ⟨trs, pr, e, funUnwrap_raise_nil _ _ _ hu, rz, fun w₂ h => effect_of_quiet (pk.trans keep) (by
          have u := resolveUnwrapped_of_applyFun h X.func X.arity X.args
          rw [hu] at u
          exact u.2.1)⟩
    have hin1 : InLen R.T.len (q + 1) := hkq ▸ hin'
    have satq := (BeamcProofs.Sim.F0.step_call' (by rw [hq]; exact hcalS) (R.T.step q hin1)).2
    rw [hq] at satq
    have cbq := CallContract.rowSat_callBack satq next hereS.extra
    have hereq : RunHere P dep (R.T.st (q + 1)) := here _ hin1 cbq.running
    have fq : (R.T.st (q + 1)).func = g := cbq.func.trans fk
    have pq : (R.T.st (q + 1)).m.pc = cl.pos.val + 1 := cbq.pc
    have upq : dep (R.T.st (q + 1)).func (R.T.st (q + 1)).m.pc = true := by
      rw [fq, pq]
      exact up1
    have ownq : ∀ a, SiteOk P.arch abiReal P.prog a →
        Kept P.arch abiReal P.prog a (movePc (R.T.st k.1) cl.pos.val) →
        Kept P.arch abiReal P.prog a (R.T.st (q + 1)) := fun a sa ka => by
      have fc := S.ret.fc
      have sat' := satq
      rw [x86] at fc sa ka sat' ⊢
      exact KeptStep.kept_row cs.run cs.probe (tblFacts_of S) (limFacts_of S) fc hereS.frames hereS.probe
        hereq.probe hereS.heap.sep hereS.extra hcalS next (by rw [hfun]; rfl) sat' sa ka
    have stackq : StackR P abiReal R row ks { σ1 with process := pr } (R.T.st (q + 1)) :=
      stack_past S x86 BL (hpid k.1 hin) rfl hereS next (by rw [hfun]; nofun) (by rw [hfun]; rfl) satq
        ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩ ownq stack pk rfl id free (.of_eq rfl)
        fun w₂ h => eff w₂ (by rw [hfun] at h; exact h)
    have entq := GcRun.entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcalS next satq homes
      (fun h => by rw [coll] at h; cases h) stack.2.1 entC
    have len : (R.T.st k.1).frames.length ≤ (R.T.st k'.1).frames.length := by
      rw [hkq]
      exact Nat.le_of_eq (congrArg List.length cbq.frames).symm
    have pendq := Pending.pend_hop S.ret.nr r.B hop len pend
    rw [hkq] at pendq
    exact unwStacked_here S x86 cs hereq (.inl upq) rz tn (by rw [← e4, ← e5]; exact X.safe) stackq entq pendq
  have ret : ∀ i, k.1 ≤ i → i < k'.1 → R.T.st i = movePc (R.T.st k.1) cl.pos.val → AtResolver P (R.T.st i) →
      (R.T.st (i + 1)).m.regs P.arch.retReg ≠ 0 := fun i h1 h2 h3 h4 h5 => raised ⟨i, h1, h2, h3, h4, h5⟩
  by_cases entered : ∃ j, k'.1 = j + 4 ∧ Resolved P R.T.st j ∧ R.T.st j = movePc (R.T.st k.1) cl.pos.val ∧
      (R.T.st (j + 1)).m.regs P.arch.retReg ≠ P.prog.xret
  · obtain ⟨j, h1, h2, h3, h4⟩ := entered
    exact enter j h1 h2 h3 h4 ret
  obtain ⟨j1, V⟩ := went S r x86 hg here hlt hin' hB nB br stack.1.1 A ho ret fun j h1 h2 h3 =>
    Classical.byContradiction fun h4 => entered ⟨j, h1, h2, h3, h4⟩
  obtain ⟨-, k4, hw, hfE, hpcE, _, _, hind⟩ := V.shape.resolve_left fun h => nT h.1
  have isXret : (R.T.st (j1 + 1)).m.regs P.arch.retReg = P.prog.xret :=
    Classical.byContradiction fun h => entered ⟨j1, k4, V.res, V.here, h⟩
  have hi1 : InLen R.T.len (j1 + 1) := hin'.le (by omega)
  have hev : ev = R.T.ev j1 := by
    rcases id hop with ⟨h, -⟩ | ⟨-, -, -, -, -, -, h⟩
    · exact absurd he (Nat.ne_of_lt h)
    · rw [h]
      exact evs_at R.T V.lo (by omega) hin' (fun m a b => (V.pass m a b).call) fun m a b => (V.mid m a b).quiet
  have sat := (BeamcProofs.Sim.F0.step_call' (c := .rt .ApplyFun) (by rw [V.here, ft]; exact hcal)
    (R.T.step j1 hi1)).2
  rw [V.here] at sat
  have PP := V.past
  have hfun := fun_sem_of S K
  obtain ⟨w₁, hh⟩ := fun_holds hfun sat
  have ran : ∀ {w₂}, MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (.applyFun exportOf)
      (movePc (R.T.st k.1) cl.pos.val) (R.T.ev j1) w₂ (R.T.st (j1 + 1)) → ∃ a f xs evs c,
        funUnwrap P.runtime.isApply vf vs = .call a f xs evs c ∧
        F0Builtin (P.prog.atomName a) (P.prog.atomName f) xs.length ∧ ∃ argWord v,
          BifBack P.arch P.prog P.runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st (j1 + 1)) (R.T.ev j1) w₂
            argWord (ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0)) a f xs.length xs v := by
    intro w₂ h
    rcases X.answer AL h V.res.2 with ⟨a, f, xs, evs, c, hu, adm, -, argWord, v, back⟩ | ⟨-, -, _, _, Q⟩
    · exact ⟨a, f, xs, evs, c, hu, adm, argWord, v, back⟩
    · have at_ := Q.entry
      rw [isXret, S.xret] at at_
      cases at_
  obtain ⟨a, f, xs', evs, c', hu, adm, argWord, v, back0⟩ := ran hh
  have view : heapView P.arch P.prog (R.T.st k'.1) = heapView P.arch P.prog (R.T.st (j1 + 1)) := by
    rw [x86]
    exact PP.view
  have hv : FullRepr (heapView P.arch P.prog (R.T.st k'.1)) (ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0)) v := by
    rw [view]
    exact back0.word
  have nf : ¬ AtFail P (R.T.st k'.1) := by
    refine noFail_ind F.table hfE hpcE hind (h := heapView P.arch P.prog (R.T.st k'.1)) (v := v) ?_
    rw [e0, hw]
    exact hv
  have named : n ≠ opt_verify.seg.NONE := by
    rcases (cs.run.rowRoots g cl.pos.val _ hcal (.inl coll)).1 with ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨s', n', h, hn⟩
    · cases h.symm.trans hopP
    · cases h.symm.trans hopP
    · cases Option.some.inj (h.symm.trans hopP)
      exact fun e => hn (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
  have up : dep g cl.pos.val = true :=
    cs.run.callRt g _ _ _ hopP (cs.run.up _ _ (cs.run.depth.callInd _ _ _ _ ((opP _).trans hind)))
  have CL := cutLabels_of (S.facts g hg) F.entry
  obtain ⟨land, own1, ent, tgt⟩ := back_resolver R0 S r x86 hg G B hmf frame cs epo pwo here hop trav ep hI hp hx hl hk
    arm stack A he ra hereS hcal next coll (.inr ⟨_, hcop⟩) named up V nf ⟨v, hv⟩
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H => by
      obtain ⟨a, op0, immB, xs, ro, _, _, _, _, _, _, ha, BS, -, -, -, -, -, resTy, -⟩ :=
        fun_pair R0 S hg G H hcop al8 hnc
      have hne : op0 ≠ certcheck_mach.path_check.B_PRIM := by
        obtain ⟨first, -⟩ := bar_at H
        obtain ⟨op1, _, _, _, _, _, _, which, -, -, -, -, hk, -⟩ :=
          applyFun_step (F.table.inv _ H.hs) (F.table.noErr _ H.hs) H.call hcop ha first
        have hop_eq : op0 = op1 := (opt_verify.seg.StepKind.Barrier.inj (BS.kind.symm.trans hk)).1
        rw [hop_eq]
        rcases which with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · unfold mach_verify.segprod.B_TAIL_FUN certcheck_mach.path_check.B_PRIM; decide
        · unfold mach_verify.segprod.B_CALL_FUN certcheck_mach.path_check.B_PRIM; decide
      exact ⟨a, op0, immB, xs, ro, ha, BS, hne, resTy⟩)
    fun ci hs y y' a tpc sT spR ctxR => by
      refine ⟨tgtPc_resolver (τ := trajOf R) r.frames r.pc S.prod F.table S.shared hg
        (by rw [x86]; exact BeamcProofs.Sim.F0.archOk_x86) (by rw [x86]; decide) S.ret.rh
        (len := k'.1) ⟨S.thunk, S.xret, fun i h rs pk => r.xret i (hin'.le h) rs pk⟩ CL hlt (Nat.le_refl _) hin' hB nB
        br hs tpc sT (F.fwd ci hs) spR ctxR ho hr ret (fun i hi _ _ _ => by
          obtain rfl : i = j1 := by omega
          exact isXret), ?_⟩
      rw [seen_step F.table hs (F.fwd ci hs) sT ho hr]
      exact reads_asBack hw
  have back : BifBack P.arch P.prog P.runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1) (R.T.ev j1) w₁
      argWord (ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0)) a f xs'.length xs' v :=
    ⟨back0.len, back0.adm, back0.repr, back0.step, hv⟩
  have backX : BifBack (P.X g).arch (P.X g).prog (P.X g).runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1)
      (R.T.ev j1) w₁ argWord (ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0)) a f xs'.length xs' v := by
    rw [eA, eP, e4]
    exact back
  have notLegacy : ∀ e caps, vf ≠ .fn (.legacy e) caps := fun e _ hv =>
    MachEv.FullRepr.not_legacy (hv ▸ X.func) e rfl
  have free : σ1.frame.caught = none := by
    have pos := BeamcProofs.RouteB.Checker.StackRun.pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk
    obtain ⟨blk, rws, hb', hbe, hcode⟩ := cRow.code
    obtain rfl : sb = blk := Option.some.inj (cRow.hb.symm.trans hb')
    obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
    obtain ⟨rw', hrw, lowered⟩ := fwd j _ cRow.hk
    have er : rw' = .control (.callClosure (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry fn)
        (us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry))
        (.keep (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot (P.X g).entry dst))) := by
      simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] using lowered.symm
    have e : (P.code.blocks σ1.currentModule)[σ1.frame.point.pc]? = some rw' := by
      rw [← e5, X.md, cRow.pc]
      exact hcode j rw' hrw
    rw [er] at e
    exact pos.none_at_row e (by intro h; cases h) (by intro _ _ h; cases h) (by intro _ h; cases h)
  by_cases hsync : (P.prog.atomName a, P.prog.atomName f, xs'.length) ∈ f0SyncOnly
  · have hsyncX : (P.X g).runtime.Sync (movePc (R.T.st k.1) cl.pos.val).proc.pid (P.X g).prog.f0Adm drainPrefix := by
      rw [e4, eP, hpid k.1 hin, MachEv.Prog.f0Adm_eq_link BL.atoms]
      exact BSync.sync
    obtain ⟨pending, hsyncStep, -, -, -, mboxSync, samePid, sameWorld⟩ :=
      sync_state_of_ahead hsyncX (by rw [e4, eP]; exact X.ahead)
    set σsync : State World :=
      { σ1 with process := { σ1.process with
          world := (movePc (R.T.st k.1) cl.pos.val).proc.world
          mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } }
    have hpid1 : σ1.process.pid = (movePc (R.T.st k.1) cl.pos.val).proc.pid := X.ahead.pid
    have atSync1' : isSyncCallSite (P.X g).code σ1 := by
      obtain ⟨blk', rws, hb', hbe, hcode⟩ := cRow.code
      rw [cRow.hb] at hb'; cases hb'
      obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
      obtain ⟨rw', hrw, lowered⟩ := fwd _ _ cRow.hk
      have hat := hcode _ rw' hrw
      unfold isSyncCallSite; rw [X.md, cRow.pc, hat]
      unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt at lowered
      simp only [Option.bind_eq_bind, Option.some.injEq] at lowered
      rw [← lowered]; trivial
    have safeS : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σsync :=
      safeSync pending (movePc (R.T.st k.1) cl.pos.val).proc.world atSync1' (hpid1 ▸ hsyncStep)
    obtain ⟨-, buX, -, -, modX, hmod, sameX⟩ :=
      own_ctx_base S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) X.md A.pos.1 X.ahead adm rfl back0.repr
    have cRowS : CallFunRow (P.X g) σsync _ _ _ _ _ _ _ _ :=
      ⟨cRow.code, cRow.hb, cRow.hk, cRow.nc, cRow.pc, cRow.func, cRow.args, cRow.ty⟩
    obtain ⟨tr', σ', hs1, land1, called, lane, er1, st1, hd1, hc1⟩ :=
      callFunRow_both_sync cRowS X.md safeS notLegacy (by rw [e4]; exact hu) buX backX sameWorld modX sameX
    rw [e4] at called
    have atSync1 : isSyncCallSite (P.X g).code σ1 := by
      obtain ⟨blk', rws, hb', hbe, hcode⟩ := cRow.code
      rw [cRow.hb] at hb'; cases hb'
      obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
      obtain ⟨rw', hrw, lowered⟩ := fwd _ _ cRow.hk
      have hat := hcode _ rw' hrw
      unfold isSyncCallSite; rw [X.md, cRow.pc, hat]
      unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt at lowered
      simp only [Option.bind_eq_bind, Option.some.injEq] at lowered
      rw [← lowered]; trivial
    have hQ : AnsweredSync P abiReal (P.X g) drainPrefix (StackR P abiReal R row) ks (R.T.st k'.1) ev σ1 σ' := by
      refine ⟨atSync1, pending, (movePc (R.T.st k.1) cl.pos.val).proc.world, hpid1 ▸ hsyncStep,
        Or.inl ⟨not_atTail cRow.hb cRow.hk cRow.pc,
          ⟨tr', hs1, er1.trans (congrArg eraseInternalEvents hev.symm)⟩, ?_⟩⟩
      refine stack_past_sync (σsync := σsync) (σ' := σ') S x86 rfl hereS next (by rw [hfun]; nofun) (by rw [hfun]; rfl) sat PP own1
        stack pk.stack pk.handlers st1 (fun h => hd1.trans h) samePid sameWorld (by rw [← eP]; exact mboxSync) free (.of_eq hc1)
        fun w₂ h => by
          rw [hfun] at h
          obtain ⟨_, _, _, _, _, hu', -, _, v', b'⟩ := ran h
          cases hu.symm.trans hu'
          have hst := called.world
          rw [sameWorld, show σsync.currentModule = σ1.currentModule from rfl, ← hmod, b'.step] at hst
          exact ⟨called.pid, called.mailbox, hst⟩
    exact .returned_sync land _ (runs_core_sync (Q := AnsweredSync P abiReal (P.X g) drainPrefix (StackR P abiReal R row) ks (R.T.st k'.1) ev) R0
      S hg hI H (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩) run stop (hpid1 ▸ hsyncStep) hQ
      (fun R' st2 res held hreg => .inl ⟨.inl (CallBack.of_sync (σsync := σsync) rfl rfl (callBack_row cRow.hb cRow.pc cRow.hk rfl cRow.ty held land1
        lane)), hreg⟩) tgt) ent
  · obtain ⟨-, buX, flX, ahX, modX, hmod, sameX⟩ :=
      own_ctx S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) X.md A.pos.1 X.ahead ⟨adm, hsync⟩ rfl back0.repr
    obtain ⟨tr', σ', hs1, land1, called, lane, er1, st1, hd1, hc1⟩ :=
      callFunRow_both cRow X.md X.safe notLegacy (by rw [e4]; exact hu) buX backX flX.1 flX.2 ahX modX sameX
    rw [e4] at called
    have hQ : Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev σ1 σ' := by
      refine Or.inl ⟨not_atTail cRow.hb cRow.hk cRow.pc,
        ⟨tr', hs1, er1.trans (congrArg eraseInternalEvents hev.symm)⟩, ?_⟩
      refine stack_past S x86 BL (hpid k.1 hin) rfl hereS next (by rw [hfun]; nofun) (by rw [hfun]; rfl) sat PP own1
        stack pk st1 (fun h => hd1.trans h) free (.of_eq hc1) fun w₂ h => ?_
      rw [hfun] at h
      obtain ⟨_, _, _, _, _, hu', -, _, v', b'⟩ := ran h
      cases hu.symm.trans hu'
      exact effect_of_call pk called ⟨_, .returned v', b'.len, b'.adm, b'.repr, b'.step⟩ ⟨adm, hsync⟩ hmod b'.repr
    exact .base (.returned land _ (runs_core (Q := Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev) R0
      S hg hI H (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩) run stop hQ (fun R' st2 res held hreg => .inl ⟨.inl (callBack_row cRow.hb cRow.pc cRow.hk rfl cRow.ty held land1
        lane), hreg⟩) tgt) ent)

/-! ## The caller's resume and entry -/

set_option maxHeartbeats 1000000 in
/-- **`ResumeOk` at a dynamic fun call that entered a function**. -/
theorem resume_fun_function (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86)
    {g : Nat} (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) (epo : EpochOpens R) (pwo : RetsOpen R)
    {c k0 i : Nat} {k : Nat × Nat} {π : Nat → Nat} {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall)
    {ci : Usize} {y : WState} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {σ1 : State World} {tr1 : Trace}
    (A : RtAt P g pin (R.T.st k.1) ci y cl)
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch))
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) {n : U32} (hcop : cl.op = .CallRt .ApplyFun n)
    (named : n ≠ opt_verify.seg.NONE) {op : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (hr : cl.r = .Ok (.Step (.Barrier op imm args roots) ws)) {b j : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {dst fn : BeamcCore.Opt.ssa.ValId} {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {vf : FullVal}
    {vs : List FullVal} (cRow : CallFunRow (P.X g) σ1 b j sb dst fn us vf vs) {t3 : MachEv.State World}
    (pc3 : t3.m.pc = cl.pos.val + 3)
    (cb1 : CallContract.CallBack P.arch abiReal P.prog row (movePc (R.T.st k.1) cl.pos.val)
      (movePc t3 (cl.pos.val + 1)))
    (ent : (R.T.st k.1).entered = true) (top : t3.stackTop = (R.T.st k.1).stackTop)
    (rows : P.prog.stackRoots g (cl.pos.val + 1) = P.prog.stackRoots g (cl.pos.val + 4)) :
    ResumeOk P abiReal R row ⟨g, c, chOf p (i + 1), homeCsr P.arch P.prog t3, pin, k0, k, t3,
      applyCont σ1 (slot (P.X g).entry dst)⟩ := by
  have F := S.fn g hg
  have FF := S.facts g hg
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  have ho : BeamcProofs.RouteB.E2.ResOp cl.op := .inr (.inr ⟨n, hcop⟩)
  have nt : ¬ AtTail (P.X g) σ1 := not_atTail cRow.hb cRow.hk cRow.pc
  have hsrc := src_rtcall FF S.trace F.segs hp (Nat.lt_of_succ_lt hl) hk
  have same : ∀ m < i + 1, shiftCh (chOf p (i + 1)) (fun _ => 0) m = push π i (p.choice i) m := by
    intro m hm
    rw [shiftCh_chOf hm]
    unfold push
    split
    · next h => rw [h]
    · exact hx.2.2 m (by omega)
  have ln : LeftNone (P.X g) c (push π i (p.choice i)) (i + 1) := by
    obtain ⟨pi0, ar0, w0, t0, ch0, hr0, hn0⟩ := ra
    obtain ⟨σ2, tr2, run2, -, stop2, -, -, h⟩ :=
      call_stops R0 CutStepGlue.gcGrows F.call FF.paths FF.acc hp hx hl hsrc hI
        (BeamcProofs.RouteB.Checker.CallResume.noArithAt_of F.table hr0 hn0 A.call
          (fun s n' h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩))
    obtain ⟨rfl, -⟩ := sil_det run2 run stop2 stop
    exact h nt
  unfold ResumeOk
  simp only [chOf_length]
  refine ⟨by have := mem_resumes hg hp (by omega : i < p.shape.len) (.inr hk); rwa [hx.1] at this,
    leftNone_congr ln same, fun _ _ => trivial, ?_, fun xh hxh => by simp [applyCont] at hxh⟩
  intro kr hret trav rest ts vals σs' back safe tb rt repr
  have tT : ts = [.Term] := by
    obtain ⟨ds', -, hds, tys⟩ := rt
    have hds : [dst].map (slot (P.X g).entry) = ds'.map (slot (P.X g).entry) := hds
    obtain rfl := dests_uniq hds
    exact CallClause.tyIs_uniq tys (.cons cRow.ty .nil)
  subst tT
  obtain ⟨v, rfl, hv⟩ : ∃ v, vals = [v] ∧ LaneRepr (heapView P.arch P.prog (R.T.st kr)) .Term
      ((R.T.st kr).m.regs P.arch.retReg) v := by
    unfold RetRepr at repr
    cases repr with
    | cons h t =>
      cases t
      exact ⟨_, rfl, h⟩
  obtain ⟨regs, hw, hframe, -⟩ := back
  have hw : some (σ1.frame.regs.write (slot (P.X g).entry dst) v) = some regs := hw
  obtain rfl := Option.some.inj hw
  have land : BeamcProofs.CertCheck.CutWalk.SrcRet (P.X g).runtime (P.X g).code (P.X g).entry
      (.CallFun dst fn us none) σ1 σs' := by
    refine ⟨congrArg (fun f => f.point.modAtom) hframe, congrArg (fun f => f.point.pc) hframe, fun h => ?_,
      fun d hd => ?_, by rw [e4, e5]; exact safe, by intro _ _ _; nofun, by intro _ _ _; nofun⟩
    · simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] at h
    · obtain rfl : dst = d := by simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hd
      exact ⟨v, congrArg (fun f => f.regs) hframe⟩
  have h2 : k.1 + 1 < kr := hret.2.1
  have hin' : InLen R.T.len kr := fun m hm => by
    have := hret.2.2.2.2.2 (kr - 1) (by omega) m hm
    omega
  have hin : InLen R.T.len k.1 := hin'.le (by omega)
  have hm := r.mem k.1 hin
  have al8 := hm.al8
  have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → (R.T.st k.1).proc.ctxAddrs y = false := fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)
  have cbV : CallContract.CallBack P.arch abiReal P.prog row (movePc (R.T.st k.1) cl.pos.val)
      (movePc (R.T.st kr) (cl.pos.val + 1)) :=
    CallTrans.callBack_trans S.ret.row (t := movePc (R.T.st k.1) cl.pos.val) (b := t3) (c := R.T.st kr) ent top cb1
      tb.2.1 (by
        show P.prog.stackRoots (R.T.st k.1).func (cl.pos.val + 1) = P.prog.stackRoots (R.T.st k.1).func (t3.m.pc + 1)
        rw [fk, pc3]
        exact rows)
  have pc4 : (R.T.st kr).m.pc = cl.pos.val + 4 := by
    have h : (R.T.st kr).m.pc = t3.m.pc + 1 := tb.2.1.pc
    rw [h, pc3]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, H⟩ := bar_here S hg hp hx hl hk hI A ra
  have runs : CallRuns (P.X g) eC (homeCsr P.arch P.prog (R.T.st kr)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0)
      (P.W g) (push π i (p.choice i)) i σs (R.T.st k.1) (R.T.st kr) (fun _ σ' => σ' = σs') := by
    refine runs_core (ret := (R.T.st kr).m.regs P.arch.retReg) R0 S hg hI H (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩) run stop rfl (fun R' st2 res held hreg =>
      .inl ⟨.inl (callBack_row cRow.hb cRow.pc cRow.hk rfl cRow.ty held land
        ⟨v, by rw [hframe]; simp [RegFile.write], by rw [eA, eP]; exact hv⟩), hreg⟩) ?_
    intro pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args H
    obtain ⟨a, _, immB, xs, ro, _, _, _, _, _, _, ha, BS, -, -, -, -, -, resTy, -⟩ :=
      fun_pair R0 S hg G H hcop al8 hnc
    have hs := H.hs
    have I := F.table.inv ci hs
    have hy := BeamcProofs.RouteB.Checker.Walk.iter_running H.iter
    obtain ⟨_, _, _, -, -, -, -, -, -, tpc⟩ := id H.body
    obtain ⟨hka, -⟩ := id BS
    obtain ⟨a', ha', hn'⟩ := BeamcProofs.CertCheck.OpenTgt.event_next H.iter H.event (.inl ⟨_, _, _, _, rfl⟩)
    obtain rfl : a = a' := Option.some.inj (ha.symm.trans ha')
    obtain ⟨a2, sT⟩ := stepTo_of H.iter H.event (.inl ⟨_, _, _, _, rfl⟩)
      (by rw [hn']; exact bar_lt H.run hs H.tgt hy ha hka I.cap) H.call
    have ri := (I.lp _ _ H.call).2.ri
    have fr : cl.sp.val ≠ 0 ∨ P.prog.saved P.arch g = [] := by
      obtain ⟨_, _, _, _, _, -, -, hcr, -⟩ := BS.clob
      exact BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BS.noNone
        fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
    have pc : TgtPc (P.X g) (P.W g) pin ci (R.T.st kr) (restart ar2 st2 cur2) := by
      refine tgtPc_resolver_of F.table hs tpc sT (F.fwd ci hs) (by rw [ri, eA]; exact F.ri.1)
        (by rw [ri, eA]; exact F.ri.2) ho hr fun d _ => ?_
      have h := BeamcProofs.CertCheck.OpenTgt.back_call (X := P.X g) (abi := abiReal) (row := row) (σ := R.T.st k.1)
        (σ' := movePc (R.T.st kr) (cl.pos.val + 1)) (q := cl.pos.val) (d := cl.sp) (by rw [eA, eP]; exact cbV)
        (by rw [eA, eP, fk]; exact fr)
      exact ⟨h.func, pc4, h.sp, h.ctx, h.entered, h.fresh⟩
    have seenV : Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st kr) (restart ar2 st2 cur2)).m =
        Reads.ofState (movePc (R.T.st kr) (cl.pos.val + 1)).m := by
      rw [seen_step F.table hs (F.fwd ci hs) sT ho hr]
      rfl
    have notMap : ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64) := by
      intro ⟨hopB, _⟩
      obtain ⟨first, -⟩ := bar_at H
      obtain ⟨op1, _, _, _, _, _, _, which, -, -, -, -, hk, -⟩ :=
        applyFun_step (F.table.inv _ H.hs) (F.table.noErr _ H.hs) H.call hcop ha first
      obtain ⟨est, -⟩ := barrier_at H.iter
      have ha' : ((P.X g).segs.val[ci.val]'H.hs).steps.val[step.val]? = some a := by
        rw [show step.val = y.2.2.1.step.val from congrArg (·.val) est]
        exact ha
      have eop := BeamcProofs.CertCheck.CutEndLabel.barrierEv_op H.iter ha' hk
      rw [← eop] at hopB
      rcases which with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd hopB (by unfold mach_verify.segprod.B_TAIL_FUN certcheck_mach.path_check.B_PRIM; decide)
      · exact absurd hopB (by unfold mach_verify.segprod.B_CALL_FUN certcheck_mach.path_check.B_PRIM; decide)
    refine ⟨barTgt_core R0 CutStepGlue.gcGrows S r x86 hg G B hmf frame epo pwo H (.inr ⟨_, hcop⟩) named ha BS
      (by omega : k.1 ≤ kr) hin' trav.1 pc (σv := movePc (R.T.st kr) (cl.pos.val + 1)) cbV
      (cbV.rootsMove S.ret.row.collects) seenV
      (MachEv.heapView_congr rfl rfl rfl) rfl (.inl ⟨v, hv⟩) resTy notMap, fun bar hbar => ?_⟩
    rw [seenV]
    exact held_core R0 S hg H ha BS (R' := Reads.ofState (movePc (R.T.st kr) (cl.pos.val + 1)).m) rfl hbar notMap
  obtain ⟨σ2, tr2, σ', -, -, -, rfl, -, -, inv⟩ :=
    inv_call R0 CutStepGlue.gcGrows CutStepGlue.gcGrows.2 F.call FF.link FF.lits FF.paths FF.acc hp hx hl hsrc hI runs
      (r.opens (g := g) trav.1 _ _)
  exact inv_congr inv same

set_option maxHeartbeats 2000000 in
/-- **The `CallInd` enters the function the resolver found** (`out_callFun`'s premise `enter`). -/
theorem enter_fun_function (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86)
    {g : Nat} (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) (epo : EpochOpens R)
    (pwo : RetsOpen R) {names : List String} {pid : EntityId}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (BL : BifLink P names pid) (BSync : BifSync P names pid drainPrefix)
    (hpid : ∀ m, InLen R.T.len m → (R.T.st m).proc.pid = pid) {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (Ks : Keys P unpack exportOf) (AL : ApplyLink P exportOf)
    {f0 : Nat} (init : MachEv.Init P.arch abiReal P.prog f0 (R.T.st 0))
    (here : ∀ m, InLen R.T.len m → (R.T.st m).outcome = .running → RunHere P dep (R.T.st m))
    {c k0 i : Nat} {k k' : Nat × Nat} {ev : List (semM P abiReal).Ev} (hop : R.T.hop R.B R.E k ev k')
    (trav : R.Trav g c k0 i k) {π : Nat → Nat} (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k)
    {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall)
    (arm : OnArm (P.X g) eC pin c π i p (R.T.st k.1)) {ks : List (Kont World)}
    (stack : StackR P abiReal R row ks σs (R.T.st k.1)) {ci : Usize} {y : WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {σ1 : State World} {tr1 : Trace}
    (A : RtAt P g pin (R.T.st k.1) ci y cl) (he : k.2 = R.E k.1)
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch))
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) (pk : ProcKeep σs σ1) {n : U32}
    (hcop : cl.op = .CallRt .ApplyFun n)
    (sil : eraseInternalEvents tr1 = []) (csrs : EntryCsr P abiReal eC ks (R.T.st k.1)) (pend : Pend P R ks k.1)
    (regions : ∀ f, f < P.nfun → (R.T.st k'.1).func = f → (R.T.st k'.1).m.pc = 0 →
      (R.T.st k'.1).outcome = .running →
        EntryRegions (P.X f) (R.T.st k'.1) ((R.T.st k'.1).m.regs P.arch.spReg)
          (R.T.st k'.1).proc.ctxAddr)
    (noLocalInd : ∀ pc r n, P.prog.opAt g pc = some (.CallInd r n) → ¬ LocalCheck P g pc)
    (nT : ¬ TailRes (P.W g) cl) {j : Nat} (kj : k'.1 = j + 4) (res : Resolved P R.T.st j)
    (hj : R.T.st j = movePc (R.T.st k.1) cl.pos.val) (ne : (R.T.st (j + 1)).m.regs P.arch.retReg ≠ P.prog.xret)
    (ret : ∀ i, k.1 ≤ i → i < k'.1 → R.T.st i = movePc (R.T.st k.1) cl.pos.val → AtResolver P (R.T.st i) →
      (R.T.st (i + 1)).m.regs P.arch.retReg ≠ 0) :
    RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
      (movePc (R.T.st k.1) cl.pos.val) := by
  have F := S.fn g hg
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  have ft : (movePc (R.T.st k.1) cl.pos.val).func = g := fk
  obtain ⟨hlt, hin', hB, nB⟩ := macro_at r hop he
  have hin : InLen R.T.len k.1 := hin'.le (Nat.le_of_lt hlt)
  have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  have ho : BeamcProofs.RouteB.E2.ResOp cl.op := .inr (.inr ⟨n, hcop⟩)
  obtain ⟨hs, -⟩ := id A.bar
  obtain ⟨coll, next⟩ : (P.tbl.row (.rt .ApplyFun)).collects = true ∧ (P.tbl.row (.rt .ApplyFun)).resumes = .next := by
    obtain ⟨thunkOf, unpack', exportOf', htbl⟩ := S.tbl
    rw [htbl]
    exact ⟨rfl, rfl⟩
  have opP : ∀ q, P.prog.opAt g q = (P.W g).mf.ops.val[q]? := by
    intro q
    simp [MachEv.Prog.opAt, F.table.code]
  have hopP : P.prog.opAt g cl.pos.val = some (.CallRt .ApplyFun n) := by
    rw [opP]
    exact cl.atOp.trans (congrArg some hcop)
  have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.rt .ApplyFun) := by
    simp [MachEv.AbiTable.calleeAt, hopP]
  obtain ⟨vf, vs, X⟩ := fun_at R0 S r hg G cs init here hop trav hI hp hx hl hk stack A he ra run stop pk hcop
  obtain ⟨⟨op, imm, args, roots, ws, hr⟩, b, jj, sb, dst, fn, us, cRow⟩ := X.src.resolve_left fun h => nT h.1
  have hereS := X.here
  have hm := r.mem k.1 hin
  have al8 := hm.al8
  have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → (R.T.st k.1).proc.ctxAddrs y = false := fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)
  have ok' := (F.table.inv ci hs).ok _ _ A.call
  have e := cl.eq
  rw [hr] at e
  obtain ⟨-, -, hrA⟩ := barrier_of_resOp ho e
  have hres : mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true :=
    resolver_call_at_congr (ok'.pb.2.trans (one_op_ext cl.eq).rest) hrA
  obtain ⟨l, n1, o1, o2, o3⟩ := resolver_ops hres
  obtain ⟨d, ab⟩ := A.absorb F.table
  have CL := cutLabels_of (S.facts g hg) F.entry
  obtain ⟨j', K, hkj⟩ := span_resolver (τ := trajOf R) r.frames r.pc S.prod F.table S.shared hg S.thunk CL hlt hin' hB
    nB br fk ab ho hres ret
  obtain rfl : j = j' := by omega
  have K : AtCheck P g R.T.st k.1 j k'.1 cl.sp cl.pos.val := K
  have hi1 : InLen R.T.len (j + 1) := hin'.le (by omega)
  have hi3 : InLen R.T.len (j + 3) := hin'.le (by omega)
  have hi4 : InLen R.T.len (j + 4) := hin'.le (by omega)
  have lo := K.lo
  have f3 := K.func3
  have p3 := K.pc3
  have hop3 : P.prog.opAt (R.T.st (j + 3)).func (R.T.st (j + 3)).m.pc = some (.CallInd (P.W g).p0.ri.cret n1) := by
    rw [f3, p3, opP]
    exact o3
  have mid : ∀ q, j < q → q < j + 4 → Mid P (R.T.st q) := by
    intro q h1 h2
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with h2 | rfl
    · exact K.mid q h1 h2
    · exact ⟨_, hop3, .inr (.inl ⟨_, _, rfl⟩)⟩
  obtain ⟨mc, e3, mr, mm, -⟩ := check_run S hg fk hi3 K o1 o2
  have sat := (BeamcProofs.Sim.F0.step_call' (c := .rt .ApplyFun) (by rw [hj, ft]; exact hcal) (R.T.step j hi1)).2
  rw [hj] at sat
  have PP : Past P.prog (R.T.st (j + 1)) (R.T.st (j + 3)) := by
    rw [e3]
    exact past_check mr mm
  have cb0 := CallContract.rowSat_callBack sat next hereS.extra
  have run3 : (R.T.st (j + 3)).outcome = .running := PP.outcome.trans cb0.running
  have here3 : RunHere P dep (R.T.st (j + 3)) := here (j + 3) hi3 run3
  have fr3 : (R.T.st (j + 3)).frames = (R.T.st k.1).frames := PP.frames.trans cb0.frames
  have view13 : heapView P.arch P.prog (R.T.st (j + 3)) = heapView P.arch P.prog (R.T.st (j + 1)) := by
    rw [x86]
    exact PP.view
  have xw13 : ∀ q, xWord abiReal (R.T.st (j + 3)) q = xWord abiReal (R.T.st (j + 1)) q :=
    xWord_congr (by rw [e3]; exact mm) PP.proc
  have hfun := fun_sem_of S Ks
  obtain ⟨w₁, hh⟩ := fun_holds hfun sat
  have ans := X.answer AL hh res.2
  rcases ans with ⟨_, _, _, _, _, -, -, h, -⟩ | ⟨htr, -, h, ys, Q⟩
  · exact absurd h ne
  have hh1 := Q.lt
  have at_ := Q.entry
  have En := S.enter h hh1
  obtain ⟨x1, x2, -, x4, x5, x6⟩ := S.shared h hh1
  have up3 : dep (R.T.st (j + 3)).func (R.T.st (j + 3)).m.pc = true := by
    rw [f3, p3]
    exact cs.run.depth.callInd _ _ _ _ ((opP _).trans o3)
  have top3 : ((R.T.st (j + 3)).m.regs 4).toNat ≤ (R.T.st (j + 3)).stackTop.toNat := by
    have h1 := here3.frames.chain.top
    have h2 : ((R.T.st (j + 3)).m.regs 4).toNat ≤ RunFrames.entrySlot P.prog dep (R.T.st (j + 3)) := by
      unfold RunFrames.entrySlot
      exact Nat.le_add_right _ _
    omega
  have edge : MachEvStep P.arch abiReal P.prog P.tbl P.runtime (R.T.st (j + 3)) (R.T.ev (j + 3)) (R.T.st (j + 4)) :=
    R.T.step (j + 3) hi4
  rw [x86] at edge
  have hn22 : P.prog.nparams h ≤ 22 := by
    have h1 := En.fit
    rw [x86] at h1
    have h2 : Arch.x86.cArgs.length = 6 := rfl
    rw [En.params]
    omega
  obtain ⟨-, E⟩ := callInd_enters hop3 (by rw [S.prod.cret, show (R.T.st (j + 3)).m.regs = _ from K.regs3]; exact at_)
    S.xret here3.heap.sep here3.frames.ctxOut here3.extra top3 hn22 S.xabi.x16 edge
  have run4 : (R.T.st (j + 4)).outcome = .running := E.outcome.trans run3
  have here4 : RunHere P dep (R.T.st (j + 4)) := here (j + 4) hi4 run4
  have fc86 : Callee.FrameCert Arch.x86 P.prog := by
    rw [← x86]
    exact S.ret.fc
  have chain3 := RunSites.chainUp_of_run cs.run here3.frames up3
  have kept34 : Kept P.arch abiReal P.prog (R.T.st (j + 3)) (R.T.st (j + 4)) := by
    rw [x86]
    exact E.kept fc86 chain3 here4.probe
  have slots34 : SameRoots P.arch P.prog (R.T.st (j + 3)) (R.T.st (j + 3)) (R.T.st (j + 4)) := by
    rw [x86]
    exact E.slots fc86 chain3
  have view34 : heapView P.arch P.prog (R.T.st (j + 4)) = heapView P.arch P.prog (R.T.st (j + 3)) := by
    rw [x86]
    exact E.view
  have le34 : (heapView P.arch P.prog (R.T.st (j + 3))).Le (heapView P.arch P.prog (R.T.st (j + 4))) := by
    rw [view34]
    exact BeamcProofs.CertCheck.CutWalk.viewLe_refl _
  have reg34 : ∀ q ∈ P.arch.csrs, (R.T.st (j + 4)).m.regs q = (R.T.st (j + 3)).m.regs q := by
    intro q hq
    rw [x86] at hq
    exact E.regs q (.inl hq)
  have site3 : SiteOk P.arch abiReal P.prog (R.T.st (j + 3)) := by
    have h1 := here3.probe.window cs.probe
    have h2 := RunFrames.entrySlot_up (prog := P.prog) up3
    rw [x86]
    exact ⟨chain3, RunSites.frameUp_of_run here3.frames up3, here3.heap.sep, by omega⟩
  have upS : dep (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc = true := by
    rw [ft]
    exact cs.run.callRt g _ _ _ hopP (cs.run.up _ _ (cs.run.depth.callInd _ _ _ _ ((opP _).trans o3)))
  have siteS : SiteOk P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val) := by
    have h1 := hereS.probe.window cs.probe
    have h2 := RunFrames.entrySlot_up (prog := P.prog) upS
    rw [x86]
    exact ⟨RunSites.chainUp_of_run cs.run hereS.frames upS, RunSites.frameUp_of_run hereS.frames upS, hereS.heap.sep,
      by omega⟩
  have lims1 := BarTgtRun.stack_between (R := R) (Nat.le_succ j) hi1
  rw [hj] at lims1
  have lims3 := BarTgtRun.stack_between (R := R) (show j ≤ j + 3 by omega) hi3
  rw [hj] at lims3
  have cb1 : CallContract.CallBack P.arch abiReal P.prog row (movePc (R.T.st k.1) cl.pos.val)
      (movePc (R.T.st (j + 3)) (cl.pos.val + 1)) := by
    have siteS := siteS
    have cb0 := cb0
    rw [x86] at siteS cb0 ⊢
    have h := back_past S.ret.row fc86 siteS coll ((tblFacts_of S).noSlots _ _) cb0 lims1.1 PP
      ((R.T.st (j + 3)).m.regs 0)
    rwa [CallTrans.asBack_self] at h
  have own : ∀ a, SiteOk P.arch abiReal P.prog a → Kept P.arch abiReal P.prog a (movePc (R.T.st k.1) cl.pos.val) →
      Kept P.arch abiReal P.prog a (movePc (R.T.st (j + 3)) (cl.pos.val + 1)) ∧
      EntryBack P.arch abiReal P.prog a (movePc (R.T.st k.1) cl.pos.val)
        (movePc (R.T.st (j + 3)) (cl.pos.val + 1)) := by
    have siteS := siteS
    have cb1 := cb1
    have sat' := sat
    rw [x86] at siteS cb1 sat' ⊢
    have le : (lim (R.T.st (j + 3))).toNat ≤ (lim (movePc (R.T.st k.1) cl.pos.val)).toNat := by
      rw [PP.lim]
      exact KeptStep.lim_row (limFacts_of S) sat'
    have sl : CallContract.StackLim abiReal (movePc (R.T.st k.1) cl.pos.val) (R.T.st (j + 3)) :=
      KeptStep.stackLim_of lims3.2 here3.probe le
    exact fun a sa ka => CalleeRun.kept_call_site S.ret.row.collects S.ret.row.noSlots saveLayout_x86 fc86 sa ka
      (RunSites.atCall_of_run hereS.frames upS ka.frames ka.lims.1) siteS cb1 sl lims3
  have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, H⟩ := bar_here S hg hp hx hl hk hI A ra
    obtain ⟨a, _, immB, xs, ro, _, _, _, _, _, _, ha, BS, -⟩ := fun_pair R0 S hg G H hcop al8 hnc
    obtain ⟨_, _, _, _, _, -, -, hcr, -⟩ := BS.clob
    have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BS.noNone
      fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
    rw [x86] at fr
    exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H ha BS.kind BS.col fr
  have free : σ1.frame.caught = none := by
    have pos := BeamcProofs.RouteB.Checker.StackRun.pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk
    obtain ⟨blk, rws, hb', hbe, hcode⟩ := cRow.code
    obtain rfl : sb = blk := Option.some.inj (cRow.hb.symm.trans hb')
    obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
    obtain ⟨rw', hrw, lowered⟩ := fwd jj _ cRow.hk
    have er : rw' = .control (.callClosure (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry fn)
        (us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry))
        (.keep (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot (P.X g).entry dst))) := by
      simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] using lowered.symm
    have e : (P.code.blocks σ1.currentModule)[σ1.frame.point.pc]? = some rw' := by
      rw [← e5, X.md, cRow.pc]
      exact hcode jj rw' hrw
    rw [er] at e
    exact pos.none_at_row e (by intro h; cases h) (by intro _ _ h; cases h) (by intro _ h; cases h)
  have stack3 : StackR P abiReal R row ks σ1 (R.T.st (j + 3)) := by
    refine stack_past S x86 BL (hpid k.1 hin) rfl hereS next (by rw [hfun]; nofun) (by rw [hfun]; rfl) sat PP
      (fun a sa ka => ?_) stack pk rfl id free (.of_eq rfl) fun w₂ h' => ?_
    · have h' := (own a sa ka).1
      rw [← CallTrans.asBack_self] at h'
      rw [x86] at h' ⊢
      exact kept_asBack h'
    · rw [hfun] at h'
      rcases X.answer AL h' res.2 with ⟨_, _, _, _, _, -, -, isXret, -⟩ | ⟨-, hw₂, -⟩
      · exact absurd isXret ne
      · exact effect_of_quiet pk hw₂
  have csr3 : EntryCsr P abiReal (homeCsr P.arch P.prog (R.T.st (j + 3))) ks (R.T.st (j + 3)) := by
    have h' := entry_past x86 (t0 := R.T.st k.1) (t := movePc (R.T.st k.1) cl.pos.val) (s' := R.T.st (j + 3))
      (q' := cl.pos.val + 1) (w := (R.T.st (j + 3)).m.regs 0) rfl
      (fun a sa ka => by rw [CallTrans.asBack_self]; exact (own a sa ka).2) homes stack.2.1 csrs
    rw [CallTrans.asBack_self] at h'
    exact h'
  have named : n ≠ opt_verify.seg.NONE := by
    rcases (cs.run.rowRoots g cl.pos.val _ hcal (.inl coll)).1 with ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨s', n', h, hn⟩
    · cases h.symm.trans hopP
    · cases h.symm.trans hopP
    · cases Option.some.inj (h.symm.trans hopP)
      exact fun e => hn (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
  have resume := resume_fun_function R0 S r x86 hg G B hmf frame epo pwo hI hp hx hl hk A ra run stop hcop named hr
    cRow p3 cb1 (hereS.frames.entered upS) lims3.1 (AL.rowsFun g hg ci _ cl A.call n hcop nT)
  have hk2 : k'.2 = 0 := by
    rcases id hop with ⟨h, -⟩ | ⟨-, h, -⟩
    · exact absurd he (Nat.ne_of_lt h)
    · exact h
  have hev : (ev : Trace) = [] := by
    refine Eq.trans ?_ htr
    rcases id hop with ⟨h, -⟩ | ⟨-, -, -, -, -, -, h⟩
    · exact absurd he (Nat.ne_of_lt h)
    · rw [h]
      exact evs_at R.T lo (by omega) hin' (fun q a b => (K.pass q a b).call)
        fun q a b => (mid q a (by omega)).quiet
  obtain ⟨_, hopj, resj⟩ := K.op
  obtain ⟨l1, l2, -⟩ := land_of (j := j + 4) br lo (by omega) K.out K.pass K.res.1 hopj resj mid
    (fun _ _ h' => by cases hop3.symm.trans h') (fun h' => by omega) (by
      rintro ⟨-, q, _, _, -, h', -⟩
      rw [E.pc] at h'
      omega)
  have back4 : ¬ StubBack P R.T.st (j + 4) := by
    rintro ⟨i0, sk, hi0, hat, -, nob⟩
    rcases Nat.lt_or_ge i0 k.1 with h' | h'
    · exact br.stub ⟨i0, sk, h', hat, fun q a b => nob q a (by omega)⟩
    rcases Nat.lt_trichotomy i0 j with h'' | rfl | h''
    · exact onGoto_noStub (K.pass i0 h' h'').goto sk hat
    · obtain ⟨_, _, h1, -⟩ := hat
      rw [hopj] at h1
      cases h1
      exact resj.ne_jcc _ _ rfl
    · exact (mid i0 h'' hi0).noStub sk hat
  have fr4 : (R.T.st (j + 4)).frames.length = (R.T.st k.1).frames.length + 1 := by
    rw [E.frames, List.length_cons, fr3]
  have deep : ∀ q, q < j + 4 → j + 4 ≤ q + 4 → (R.T.st q).frames.length < (R.T.st (j + 4)).frames.length := by
    intro q h1 h2
    have h' := frames_mono S.ret.nr r.B hop (a := q) (b := j + 3) (by omega) (by omega) (by omega)
    rw [fr3] at h'
    omega
  have hcut : R.Cut (j + 4, 0) := by
    rw [r.Cut]
    refine ⟨⟨⟨?_, P.entry h, ?_⟩, l1⟩, ?_⟩
    · show (R.T.st (j + 4)).func < _
      rw [E.func]
      exact hh1
    · show _ ∧ (R.T.st (j + 4)).m.pc = _
      rw [E.func, E.pc]
      exact ⟨En.cut.lt, En.cut.pc0.symm⟩
    · show 0 = arr P R.T.st (j + 4)
      exact (arr_enter (i := j + 3) back4 (pastWindow_enter deep) (deep (j + 3) (by omega) (by omega))).symm
  have notLegacy : ∀ e caps, vf ≠ .fn (.legacy e) caps := fun e _ hv =>
    MachEv.FullRepr.not_legacy (hv ▸ X.func) e rfl
  obtain ⟨evs, er2, hstep⟩ := callFunRow_entered cRow X.md notLegacy (a := (P.X h).m) (pc := (P.X h).base) (ys := ys)
    fun s mode => by
      rw [e4, e5]
      exact Q.source s mode
  have safe := X.safe
  rw [e4, e5] at hstep safe run
  have hlow := BeamcProofs.Top.resumeStep_next hstep
  have safe' := BeamcProofs.SsaSym.Ext.safeFrom_next safe hlow
  have pend4 : Pend P R (⟨g, c, chOf p (i + 1), homeCsr P.arch P.prog (R.T.st (j + 3)), pin, k0, k, R.T.st (j + 3),
      applyCont σ1 (slot (P.X g).entry dst)⟩ :: ks) k'.1 := by
    refine pend_call S.ret.nr r.B hop he (i := j + 3) kj (by rw [fr3]) (by rw [kj, fr4]; omega) rfl hg ?_
      (by rw [fr3]) pend
    show R.Trav g c k0 ((chOf p (i + 1)).length - 1) k
    rw [chOf_length]
    exact trav
  have regions4 := regions h hh1
  have M := r.mem (j + 4) hi4
  obtain rfl : k' = (j + 4, 0) := Prod.ext kj hk2
  obtain ⟨⟨-, noexit⟩, sk3, ahead3, rc3, nh3, hd3⟩ := stack3
  refine .entered ⟨h, _, List.append tr1 evs, hh1, ?_, RetArm.srcPlus_snoc run hlow, ?_⟩
  · show eraseInternalEvents (List.append tr1 evs) = eraseInternalEvents (ev : Trace)
    rw [hev]
    exact (eraseInternalEvents_append tr1 evs).trans (by rw [sil, er2]; rfl)
  show WContract P R (StackR P abiReal R row) (wc (.cut h (P.entry h))) _ (j + 4, 0)
  simp only [WContract, dec_wc]
  refine ⟨hh1, ⟨hcut, by rw [r.U]; exact l2⟩, fun q => (R.T.st (j + 4)).m.regs q,
    ⟨(R.T.st (j + 4)).m.regs (P.X h).arch.spReg, (R.T.st (j + 4)).proc.ctxAddr,
      heapView (P.X h).arch (P.X h).prog (R.T.st (j + 4))⟩, ⟨g, c, chOf p (i + 1),
      homeCsr P.arch P.prog (R.T.st (j + 3)), pin, k0, k, R.T.st (j + 3), applyCont σ1 (slot (P.X g).entry dst)⟩ :: ks,
    ⟨?_, ?_, ?_⟩, ⟨⟨⟨run4, by rw [E.proc]; exact noexit⟩, ?_, ?_, ?_, ?_⟩, ?_, pend4⟩, safe'⟩
  · obtain ⟨m₁, xp⟩ := E.post
    have hrs := F.args ci _ cl A.call
    refine XEnter.xentered_contract (rs := cl.pB.ri.args.val)
      (xeA := ctxWord abiReal (R.T.st (j + 3)) .xExtra)
      (xW := fun q => xWord abiReal (R.T.st (j + 3)) q) (n := P.prog.nparams h) (m := m₁) En.cut En.abi En.typed x4
      (by rw [x1]; exact hrs) S.call.hoff S.xabi.x16 (by rw [x1, x86, E.proc]; exact xp) En.params.symm
      Q.params.symm
      (by
        have h1 := congrArg List.length hrs
        rw [List.length_map] at h1
        have h2 := En.fit
        have h3 := Q.params
        omega)
      (xreg_apart S.call.hoff S.xabi.x16) (hv := heapView P.arch P.prog (R.T.st (j + 3)))
      (by rw [x1, x2]; exact view34) (fun q h1 h3 => ?_) (E.func.trans x6.symm) E.pc (by rw [x4, x5]; exact safe')
      (by rw [x1]; exact regions4 E.func E.pc run4)
    rw [Q.terms _ (List.getElem_mem h1)]
    show FullRepr (heapView P.arch P.prog (R.T.st (j + 3))) (xWord abiReal (R.T.st (j + 3)) q) ys[q]
    rw [view13, xw13 q]
    have h' := (List.forall₂_iff_get.mp Q.words).2 q (by simpa using h3) h3
    simpa using h'
  · exact cutFrame_entry (List.getElem?_eq_getElem En.cut.lt) (En.cut.pc _)
      (by rw [x1, x86]; exact here4.frames.ctx) rfl E.entered
  · rw [x1, x2]
    exact cutHeap_of M.sep M.osep M.omem
  · exact CalleeRun.stackK_push sk3 rfl rfl resume kept34 site3 (fun q _ kp => by
      rw [x86] at kp ⊢
      exact RunSites.atCall_of_run here3.frames up3 kp.frames kp.lims.1)
      ⟨fun h => by simp [applyCont] at h, fun hl => by
        rw [f3] at hl
        exact absurd hl (noLocalInd _ _ _ (by rwa [f3] at hop3))⟩
  · exact ahead3.keep rfl rfl rfl (by rw [E.proc]) (by rw [E.proc]) (by rw [E.proc]) le34
  · show RetChain P _ (R.T.st (j + 4)).func
    rw [E.func]
    refine ⟨⟨[dst], Nat.le_refl _, rfl, ?_⟩, rc3⟩
    rw [S.rets h hh1]
    exact .cons cRow.ty .nil
  · refine ⟨⟨rfl, fun q hq => ?_⟩, BeamcProofs.CertCheck.CaughtPos.Held.of_none rfl (fun q hq => ?_)⟩
    · have hq : q ∈ applyCont σ1 (slot (P.X g).entry dst) :: σ1.stack := hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨nh3.1, by simp [applyCont]⟩
      · exact nh3.2 q hq
    · have hq : q ∈ applyCont σ1 (slot (P.X g).entry dst) :: σ1.stack := hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact free
      · exact hd3.clear q hq
  · exact EntryCsrOf.entryCsr_enter reg34 S.ret.fc slots34 le34 csr3

/-- **What a dynamic fun call did** (`StepFacts.out` at `ApplyFun`), whatever the resolver answered: in a tail call
`out_tailFun`, else `out_callFun`, a function entered at its `CallInd`. -/
theorem out_applyFun (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
    (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) (epo : EpochOpens R)
    (pwo : RetsOpen R) {names : List String} {pid : EntityId}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (BL : BifLink P names pid) (BSync : BifSync P names pid drainPrefix)
    (hpid : ∀ m, InLen R.T.len m → (R.T.st m).proc.pid = pid) {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (Ks : Keys P unpack exportOf) (AL : ApplyLink P exportOf)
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
    (stack : StackR P abiReal R row ks σs (R.T.st k.1)) {ci : Usize} {y : WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {σ1 : State World} {tr1 : Trace}
    (A : RtAt P g pin (R.T.st k.1) ci y cl) (he : k.2 = R.E k.1)
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch))
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) (pk : ProcKeep σs σ1) {n : U32}
    (hcop : cl.op = .CallRt .ApplyFun n)
    (sil : eraseInternalEvents tr1 = []) (csrs : EntryCsr P abiReal eC ks (R.T.st k.1)) (pend : Pend P R ks k.1)
    (regions : ∀ f, f < P.nfun → (R.T.st k'.1).func = f → (R.T.st k'.1).m.pc = 0 →
      (R.T.st k'.1).outcome = .running →
        EntryRegions (P.X f) (R.T.st k'.1) ((R.T.st k'.1).m.regs P.arch.spReg)
          (R.T.st k'.1).proc.ctxAddr)
    (noLocalInd : ∀ pc r n, P.prog.opAt g pc = some (.CallInd r n) → ¬ LocalCheck P g pc)
    (safeSync : ∀ pending w',
      isSyncCallSite (P.X g).code σ1 →
      SyncStep (P.X g).runtime σ1.process.pid (P.X g).prog.f0Adm drainPrefix σ1.process.world pending w' →
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code)
        { σ1 with process := { σ1.process with
            world := w'
            mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } }) :
    RtOutCut P abiReal R drainPrefix (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
      (movePc (R.T.st k.1) cl.pos.val) := by
  by_cases hT : TailRes (P.W g) cl
  · exact out_tailFun R0 S r x86 hg G B hmf frame cs epo pwo BL BSync hpid Ks AL init here callers hop trav ep hI hp hx hl
      hk arm stack csrs pend A he ra run stop pk hcop safeSync hT
  · exact out_callFun R0 S r x86 hg G B hmf frame cs epo pwo BL BSync hpid Ks AL init here callers hop trav ep hI hp hx hl
      hk arm stack csrs pend A he ra run stop pk hcop safeSync hT fun j kj res hj ne ret =>
        .base (enter_fun_function R0 S r x86 hg G B hmf frame cs epo pwo BL BSync hpid Ks AL init here hop trav ep hI hp hx hl hk
          arm stack A he ra run stop pk hcop sil csrs pend regions noLocalInd hT kj res hj ne ret)

end Call

end BeamcProofs.RouteB.Checker.RtOutApplyFun
