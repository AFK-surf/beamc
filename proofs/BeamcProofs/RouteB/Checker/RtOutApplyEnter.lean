import BeamcProofs.CertCheck.SrcBarRow
import BeamcProofs.RouteB.Checker.ApplyEnterEdge
import BeamcProofs.RouteB.Checker.CallCaught
import BeamcProofs.RouteB.Checker.CallTrans
import BeamcProofs.RouteB.Checker.RtOutCallApply
import BeamcProofs.RouteB.Checker.RtOutCallApplyCaught

/-!
# A dynamic apply that is no tail call enters a function (`StepFacts.out` at `ApplyMfa`; CALL-APPLY-RUN; x86-64)

The resolver answered the x-entry of an export, or of a local fun `erlang:apply/2` was given, and the `CallInd` enters it (`ApplyEnterEdge.callInd_enters`), as the source's
step does at its `CallApply` (`ApplyMfaReturn.callApplyRow_entered`). Both sides are at the function's entry cut, the
caller pending (`RtOut.entered`): its `Kont` is pushed at the `CallInd`, where the resolver, which may have collected,
left the machine.

* `resume_function`: `ResumeOk` of that `Kont`: when the function has returned the caller is back as from one call at the
  resolver (`CallTrans.callBack_trans`), and its `Inv` goes on at the call's one barrier;
* `enter_function`: the case;
* `out_applyMfa`: `RtcallClause.RtOut` at every `ApplyMfa`, a tail call or not; the consumer is
  `StepsOwed.steps_owed`.
-/

namespace BeamcProofs.RouteB.Checker.RtOutApplyEnter

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BifReturn (BifBack)
open BeamcProofs.CertCheck.BifVals (ApplyRow CallApplyRow bar_pair)
open BeamcProofs.CertCheck.CallMove
open BeamcProofs.CertCheck.CallRet (dests_uniq)
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutFrame (cutFrame_entry cutHeap_of)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.GcTgtWalk (step_tree_roots)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.SrcBif (Called charge_keeps)
open BeamcProofs.CertCheck.TailVals (entered)
open BeamcProofs.CertCheck.WorldAhead (Ahead argsRepr_functional effect_of_call effect_of_quiet)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc slot)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.ApplyEnterEdge (Entered callInd_enters)
open BeamcProofs.RouteB.Checker.ApplyMfaPreRun
open BeamcProofs.RouteB.Checker.ApplyMfaRaise
open BeamcProofs.RouteB.Checker.ApplyMfaReturn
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
open BeamcProofs.RouteB.Checker.ResolverKey (Keys)
open BeamcProofs.RouteB.Checker.ResolverTgt
open BeamcProofs.RouteB.Checker.RetArm (low_done)
open BeamcProofs.RouteB.Checker.RtOutApplyMfa
open BeamcProofs.RouteB.Checker.RtOutResolver
open BeamcProofs.RouteB.Checker.RtOutRun
open BeamcProofs.RouteB.Checker.RtcallArm (Answered src_rtcall)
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
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.F0.CertBridge (MfIn)
open BeamcProofs.Sim.MachEv (Arch ArgsRepr ctxWord heapView xWord xWord_lt)
open BeamcProofs.Ssa (deref_val)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (AtBarrier ProcKeep Quiet ResVia)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine

variable {World : Type} {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

/-! ## The caller's resume -/

set_option maxHeartbeats 1000000 in
/-- **`ResumeOk` at a dynamic apply that entered a function**, the machine in `t3` at its `CallInd`: `cb1` says it is
there, its pc aside, as back from a call at the resolver, `rows` that both calls have the same roots. -/
theorem resume_function (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86)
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
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) {n : U32} (hcop : cl.op = .CallRt .ApplyMfa n)
    (named : n ≠ opt_verify.seg.NONE) {op : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (hr : cl.r = .Ok (.Step (.Barrier op imm args roots) ws)) {b j : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {dst : BeamcCore.Opt.ssa.ValId}
    (hb : (P.X g).f.blocks.val[b]? = some sb)
    (pc : σ1.frame.point.pc = blockPc (P.X g).f (P.X g).base b + j)
    (ty : (P.X g).f.val_types.val[dst.val]? = some .Term)
    (nt : ¬ AtTail (P.X g) σ1)
    {ins : BeamcCore.Opt.ssa.SsaInstr}
    (hkRow : sb.instrs.val[j]? = some ins)
    (honeRow : BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins = [dst])
    (hneRow : ∀ d a x, ins ≠ .Prim d .GetException a x)
    {t3 : MachEv.State World}
    (pc3 : t3.m.pc = cl.pos.val + 3)
    (cb1 : CallContract.CallBack P.arch abiReal P.prog row (movePc (R.T.st k.1) cl.pos.val)
      (movePc t3 (cl.pos.val + 1)))
    (ent : (R.T.st k.1).entered = true) (top : t3.stackTop = (R.T.st k.1).stackTop)
    (rows : P.prog.stackRoots g (cl.pos.val + 1) = P.prog.stackRoots g (cl.pos.val + 4))
    (hnmRow : ∀ d a x, ins ≠ .Prim d .MapGetElements a x := by intro _ _ _ h; cases h) :
    ResumeOk P abiReal R row ⟨g, c, chOf p (i + 1), homeCsr P.arch P.prog t3, pin, k0, k, t3,
      applyCont σ1 (slot (P.X g).entry dst)⟩ := by
  have F := S.fn g hg
  have FF := S.facts g hg
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  have ho : BeamcProofs.RouteB.E2.ResOp cl.op := .inr (.inl ⟨n, hcop⟩)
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
  -- one term came back
  have tT : ts = [.Term] := by
    obtain ⟨ds', -, hds, tys⟩ := rt
    have hds : [dst].map (slot (P.X g).entry) = ds'.map (slot (P.X g).entry) := hds
    obtain rfl := dests_uniq hds
    exact CallClause.tyIs_uniq tys (.cons ty .nil)
  subst tT
  obtain ⟨v, rfl, hv⟩ : ∃ v, vals = [v] ∧ LaneRepr (heapView P.arch P.prog (R.T.st kr)) .Term
      ((R.T.st kr).m.regs P.arch.retReg) v := by
    unfold RetRepr at repr
    cases repr with
    | cons h t =>
      cases t
      exact ⟨_, rfl, h⟩
  -- the source is past its row
  obtain ⟨regs, hw, hframe, -⟩ := back
  have hw : some (σ1.frame.regs.write (slot (P.X g).entry dst) v) = some regs := hw
  obtain rfl := Option.some.inj hw
  have land : BeamcProofs.CertCheck.CutWalk.SrcRet (P.X g).runtime (P.X g).code (P.X g).entry
      ins σ1 σs' := by
    refine ⟨congrArg (fun f => f.point.modAtom) hframe, congrArg (fun f => f.point.pc) hframe, fun h => ?_,
      fun d hd => ?_, by rw [e4, e5]; exact safe, hneRow, hnmRow⟩
    · rw [honeRow] at h; cases h
    · rw [honeRow] at hd
      obtain rfl : dst = d := by simpa using hd
      exact ⟨v, congrArg (fun f => f.regs) hframe⟩
  -- the machine is back as from one call at the resolver
  have h2 : k.1 + 1 < kr := hret.2.1
  have hin' : InLen R.T.len kr := fun m hm => by
    have := hret.2.2.2.2.2 (kr - 1) (by omega) m hm
    omega
  have hin : InLen R.T.len k.1 := hin'.le (by omega)
  have hm := r.mem k.1 hin
  have al8 := hm.al8
  have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      (R.T.st k.1).proc.ctxAddrs a = false := fun a h1 h2 => hm.sep.2.2.2.2.2 a h1 (h2.trans hm.sep.1)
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
      .inl ⟨.inl (callBack_row hb pc hkRow honeRow ty held land
        ⟨v, by rw [hframe]; simp [RegFile.write], by rw [eA, eP]; exact hv⟩
        (fun d a t => hnmRow d a (some t))), hreg⟩) ?_
    intro pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args H
    obtain ⟨a, _, immB, xs, ro, _, _, _, _, _, _, _, ha, BS, -, -, -, -, -, resTy, -⟩ :=
      apply_pair R0 S hg G H hcop al8 hnc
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
        applyMfa_step (F.table.inv _ H.hs) (F.table.noErr _ H.hs) H.call hcop ha first
      obtain ⟨est, -⟩ := barrier_at H.iter
      have ha' : ((P.X g).segs.val[ci.val]'H.hs).steps.val[step.val]? = some a := by
        rw [show step.val = y.2.2.1.step.val from congrArg (·.val) est]
        exact ha
      have eop := BeamcProofs.CertCheck.CutEndLabel.barrierEv_op H.iter ha' hk
      rw [← eop] at hopB
      rcases which with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd hopB (by unfold mach_verify.segprod.B_TAIL_APPLY certcheck_mach.path_check.B_PRIM; decide)
      · exact absurd hopB (by unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_PRIM; decide)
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

/-- **`ResumeOk` at a caught dynamic apply (`CallApply ... (some eg)`) that entered a function**, carrying
`callHandler = some xt.handler`. Combines the four normal conjuncts with `CallCaught.resume_ok_with_exc`. -/
private theorem resume_function_caught (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R)
    (x86 : P.arch = Arch.x86) {g : Nat} (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g)
    (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf) (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val)
    (epo : EpochOpens R) (pwo : RetsOpen R) {c k0 i : Nat} {k : Nat × Nat} {π : Nat → Nat}
    {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall)
    {ci : Usize} {y : WState} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {σ1 : State World} {tr1 : Trace}
    (A : RtAt P g pin (R.T.st k.1) ci y cl)
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch))
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) {n : U32} (hcop : cl.op = .CallRt .ApplyMfa n)
    (named : n ≠ opt_verify.seg.NONE) {op : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (hr : cl.r = .Ok (.Step (.Barrier op imm args roots) ws)) {b j : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {dst : BeamcCore.Opt.ssa.ValId} {xt : FullSsa.ExceptionTarget}
    (hb : (P.X g).f.blocks.val[b]? = some sb)
    (pc : σ1.frame.point.pc = blockPc (P.X g).f (P.X g).base b + j)
    (ty : (P.X g).f.val_types.val[dst.val]? = some .Term)
    (nt : ¬ AtTail (P.X g) σ1)
    {ins : BeamcCore.Opt.ssa.SsaInstr}
    (hkRow : sb.instrs.val[j]? = some ins)
    (honeRow : BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins = [dst])
    (hneRow : ∀ d a x, ins ≠ .Prim d .GetException a x)
    {t3 : MachEv.State World}
    (pc3 : t3.m.pc = cl.pos.val + 3)
    (cb1 : CallContract.CallBack P.arch abiReal P.prog row (movePc (R.T.st k.1) cl.pos.val)
      (movePc t3 (cl.pos.val + 1)))
    (ent : (R.T.st k.1).entered = true) (top : t3.stackTop = (R.T.st k.1).stackTop)
    (rows : P.prog.stackRoots g (cl.pos.val + 1) = P.prog.stackRoots g (cl.pos.val + 4))
    (hnmRow : ∀ d a x, ins ≠ .Prim d .MapGetElements a x := by intro _ _ _ h; cases h)
    (runsExc : ∀ xh, ({ applyCont σ1 (slot (P.X g).entry dst) with callHandler := some xt.handler }).callHandler = some xh →
      ∀ kr, R.Returns k kr → R.Trav g c k0 (i + 1) (kr, 0) →
      ∀ rest e pr,
        BeamcProofs.Top.SafeFrom (FullSsa.step P.runtime P.code) ⟨BeamcProofs.RouteB.Checker.RaiseFrom.landed
          { applyCont σ1 (slot (P.X g).entry dst) with callHandler := some xt.handler } xh e, rest, pr⟩ →
        TgtBack P abiReal row
          ⟨g, c, chOf p (i + 1), homeCsr P.arch P.prog t3, pin, k0, k, t3,
            { applyCont σ1 (slot (P.X g).entry dst) with callHandler := some xt.handler }⟩
          (R.T.st kr) →
        (R.T.st kr).m.pc = t3.m.pc + 1 →
        (R.T.st kr).m.regs P.arch.retReg = MachEv.theNonValue →
        MachEv.ExcOf P.arch abiReal P.prog (R.T.st kr) e →
        e.stacktrace = .nil →
        CallRuns (P.X g) eC (homeCsr P.arch P.prog (R.T.st kr)) pin c
          (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) (push π i (p.choice i))
          i σs (R.T.st k.1) (R.T.st kr)
          (fun _ σ' => σ' = ⟨BeamcProofs.RouteB.Checker.RaiseFrom.landed
            { applyCont σ1 (slot (P.X g).entry dst) with callHandler := some xt.handler } xh e, rest, pr⟩)) :
    ResumeOk P abiReal R row ⟨g, c, chOf p (i + 1), homeCsr P.arch P.prog t3, pin, k0, k, t3,
      { applyCont σ1 (slot (P.X g).entry dst) with callHandler := some xt.handler }⟩ := by
  have F := S.fn g hg
  have FF := S.facts g hg
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  have ho : BeamcProofs.RouteB.E2.ResOp cl.op := .inr (.inl ⟨n, hcop⟩)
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
    leftNone_congr ln same, fun _ _ => trivial, ?_, ?_⟩
  swap
  · intro xh hxh kr hret trav rest e pr safe tb hpcK hretReg hexc htn
    have htrav' : R.Trav g c k0 (i + 1) (kr, 0) := by rwa [← chOf_length p (i + 1)]
    have hr := runsExc xh hxh kr hret htrav' rest e pr safe tb hpcK hretReg hexc htn
    obtain ⟨_, _, _, -, -, -, rfl, -, -, hinv⟩ :=
      BeamcProofs.CertCheck.CallMove.inv_call R0 CutStepGlue.gcGrows CutStepGlue.gcGrows.2 F.call FF.link FF.lits FF.paths FF.acc hp hx hl hsrc hI hr
        (r.opens (g := g) htrav'.1 _ _)
    dsimp only
    rw [chOf_length]
    exact inv_congr hinv fun m hm => same m (by simpa [chOf_length] using hm)
  intro kr hret trav rest ts vals σs' back safe tb rt repr
  have tT : ts = [.Term] := by
    obtain ⟨ds', -, hds, tys⟩ := rt
    have hds : [dst].map (slot (P.X g).entry) = ds'.map (slot (P.X g).entry) := hds
    obtain rfl := dests_uniq hds
    exact CallClause.tyIs_uniq tys (.cons ty .nil)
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
      ins σ1 σs' := by
    refine ⟨congrArg (fun f => f.point.modAtom) hframe, congrArg (fun f => f.point.pc) hframe, fun h => ?_,
      fun d hd => ?_, by rw [e4, e5]; exact safe, hneRow, hnmRow⟩
    · rw [honeRow] at h; cases h
    · rw [honeRow] at hd
      obtain rfl : dst = d := by simpa using hd
      exact ⟨v, congrArg (fun f => f.regs) hframe⟩
  have h2 : k.1 + 1 < kr := hret.2.1
  have hin' : InLen R.T.len kr := fun m hm => by
    have := hret.2.2.2.2.2 (kr - 1) (by omega) m hm
    omega
  have hin : InLen R.T.len k.1 := hin'.le (by omega)
  have hm := r.mem k.1 hin
  have al8 := hm.al8
  have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      (R.T.st k.1).proc.ctxAddrs a = false := fun a h1 h2 => hm.sep.2.2.2.2.2 a h1 (h2.trans hm.sep.1)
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
      .inl ⟨.inl (callBack_row hb pc hkRow honeRow ty held land
        ⟨v, by rw [hframe]; simp [RegFile.write], by rw [eA, eP]; exact hv⟩
        (fun d a t => hnmRow d a (some t))), hreg⟩) ?_
    intro pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args H
    obtain ⟨a, _, immB, xs, ro, _, _, _, _, _, _, _, ha, BS, -, -, -, -, -, resTy, -⟩ :=
      apply_pair R0 S hg G H hcop al8 hnc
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
        applyMfa_step (F.table.inv _ H.hs) (F.table.noErr _ H.hs) H.call hcop ha first
      obtain ⟨est, -⟩ := barrier_at H.iter
      have ha' : ((P.X g).segs.val[ci.val]'H.hs).steps.val[step.val]? = some a := by
        rw [show step.val = y.2.2.1.step.val from congrArg (·.val) est]
        exact ha
      have eop := BeamcProofs.CertCheck.CutEndLabel.barrierEv_op H.iter ha' hk
      rw [← eop] at hopB
      rcases which with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd hopB (by unfold mach_verify.segprod.B_TAIL_APPLY certcheck_mach.path_check.B_PRIM; decide)
      · exact absurd hopB (by unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_PRIM; decide)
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

/-! ## The call -/

set_option maxHeartbeats 2000000 in
/-- **The `CallInd` enters the function the resolver found** (`RtOutCallApply.out_callApply`'s premise `enter`). -/
theorem enter_function (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
    (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) (epo : EpochOpens R)
    (pwo : RetsOpen R) {names : List String} {pid : EntityId} (BL : BifLink P names pid)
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
    (hcop : cl.op = .CallRt .ApplyMfa n)
    (sil : eraseInternalEvents tr1 = []) (csrs : EntryCsr P abiReal eC ks (R.T.st k.1)) (pend : Pend P R ks k.1)
    (regions : ∀ f, f < P.nfun → (R.T.st k'.1).func = f → (R.T.st k'.1).m.pc = 0 →
      (R.T.st k'.1).outcome = .running →
        EntryRegions (P.X f) (R.T.st k'.1) ((R.T.st k'.1).m.regs P.arch.spReg)
          (R.T.st k'.1).proc.ctxAddr)
    (nT : ¬ TailRes (P.W g) cl)
    (nhH : ¬ mach_verify.segprod.resolver_handler_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true)
    (hnlc : ¬ MacroBounds.LocalCheckOrLabel P g (cl.pos.val + 3))
    {j : Nat} (kj : k'.1 = j + 4) (res : Resolved P R.T.st j)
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
  have ho : BeamcProofs.RouteB.E2.ResOp cl.op := .inr (.inl ⟨n, hcop⟩)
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
  -- both sides at the call
  obtain ⟨vm, vf, vs, X⟩ := apply_at R0 S r hg G cs init here hop trav hI hp hx hl hk stack A he ra run stop pk hcop
  obtain ⟨op, imm, args, roots, ws, hr, b, jj, sb, dst, hbRow, pcRow, tyRow, ntRow, freeRow,
      insRow, hkRow, honeRow, hneRow, hnmRow, enteredRow⟩ :
      ∃ op imm args roots ws,
        cl.r = .Ok (.Step (.Barrier op imm args roots) ws) ∧
        ∃ b jj sb dst,
          (P.X g).f.blocks.val[b]? = some sb ∧
          σ1.frame.point.pc = blockPc (P.X g).f (P.X g).base b + jj ∧
          (P.X g).f.val_types.val[dst.val]? = some .Term ∧
          ¬ AtTail (P.X g) σ1 ∧
          σ1.frame.caught = none ∧
          ∃ insRow,
            sb.instrs.val[jj]? = some insRow ∧
            BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations insRow = [dst] ∧
            (∀ d a x, insRow ≠ .Prim d .GetException a x) ∧
            (∀ d a x, insRow ≠ .Prim d .MapGetElements a x) ∧
            (∀ {m₀ f₀ a pc : Nat} {ys : List FullVal}, vm = .atom m₀ → vf = .atom f₀ →
              (∀ (s : State World) (mode : CallMode),
                BeamcProofs.RouteB.Checker.ApplyUnwrapRow.run (P.X g).runtime (P.X g).code.exports (P.X g).code.funs s mode
                  (unwrapApply (P.X g).runtime m₀ f₀ vs) = enterCall s ⟨a, pc⟩ ys mode) →
              ∃ evs, eraseInternalEvents evs = [] ∧
                FullSsa.step (P.X g).runtime (P.X g).code σ1 =
                  .next evs (entered (P.X g).runtime { σ1 with stack := applyCont σ1 (slot (P.X g).entry dst) :: σ1.stack }
                    a pc ys)) := by
    have pos := BeamcProofs.RouteB.Checker.StackRun.pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk
    rcases X.src.resolve_left (fun h => nT h.1) with
      ⟨⟨op, imm, args, roots, ws, hr, _himm⟩, b, jj, sb, dst, m, fn, us, cRow⟩ |
      ⟨⟨op, imm, args, roots, ws, hr, _himm⟩, b, jj, sb, dst, m, fn, bargs, hvm, hvf, bRow⟩ |
      ⟨⟨op, imm, args, roots, ws, hr, himm_ne⟩, -, -, -, -, -, -, -, -, _⟩
    · refine ⟨op, imm, args, roots, ws, hr, b, jj, sb, dst, cRow.hb, cRow.pc, cRow.ty,
        not_atTail cRow.hb cRow.hk cRow.pc, ?_, _, cRow.hk, rfl, by nofun, by nofun, ?_⟩
      · obtain ⟨blk, rws, hb', hbe, hcode⟩ := cRow.code
        obtain rfl : sb = blk := Option.some.inj (cRow.hb.symm.trans hb')
        obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
        obtain ⟨rw', hrw, lowered⟩ := fwd jj _ cRow.hk
        have er : rw' = .control (.callApply (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry m)
            (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry fn)
            (us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry))
            (.keep (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot (P.X g).entry dst))) := by
          simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] using lowered.symm
        have e : (P.code.blocks σ1.currentModule)[σ1.frame.point.pc]? = some rw' := by
          rw [← e5, X.md, cRow.pc]; exact hcode jj rw' hrw
        rw [er] at e
        exact pos.none_at_row e (by intro h; cases h) (by intro _ _ h; cases h) (by intro _ h; cases h)
      · intro m₀ f₀ a pc ys hvm hvf enters
        subst hvm hvf
        exact callApplyRow_entered cRow X.md enters
    · refine ⟨op, imm, args, roots, ws, hr, b, jj, sb, dst, bRow.hb, bRow.pc, bRow.ty,
        not_atTail bRow.hb bRow.hk bRow.pc, ?_, _, bRow.hk, rfl, by nofun, by nofun, ?_⟩
      · obtain ⟨blk, rws, hb', hbe, hcode⟩ := bRow.code
        obtain rfl : sb = blk := Option.some.inj (bRow.hb.symm.trans hb')
        obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
        obtain ⟨rw', hrw, lowered⟩ := fwd jj _ bRow.hk
        have er : rw' = .control (.callImport m.val fn.val
            (bargs.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry))
            (.keep (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot (P.X g).entry dst))) := by
          simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] using lowered.symm
        have e : (P.code.blocks σ1.currentModule)[σ1.frame.point.pc]? = some rw' := by
          rw [← e5, X.md, bRow.pc]; exact hcode jj rw' hrw
        rw [er] at e
        exact pos.none_at_row e (by intro h; cases h) (by intro _ _ h; cases h) (by intro _ h; cases h)
      · intro m₀ f₀ a pc ys hvm' hvf' enters
        have hm0 : m.val = m₀ := by cases hvm.symm.trans hvm'; rfl
        have hf0 : fn.val = f₀ := by cases hvf.symm.trans hvf'; rfl
        subst hm0 hf0
        have step := callBifApplyRow_step bRow X.md
        refine ⟨(σ1.charge (P.X g).runtime 1).1 ++ (unwrapApply (P.X g).runtime m.val fn.val vs).events, ?_, ?_⟩
        · rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append,
            BeamcProofs.CertCheck.TailVals.charge_erase σ1 1,
            BeamcProofs.RouteB.Checker.ApplyUnwrapRow.erase_unwrap (unwrapApply_events (P.X g).runtime m.val fn.val vs)]
          rfl
        · rw [step]; unfold callExt; dsimp only
          rw [BeamcProofs.RouteB.Checker.ApplyUnwrapRow.invokeExport_unwrapped, enters]
          simp [TracedStep.prepend, enterCall, entered, State.charge, applyCont]
    · exfalso
      have ok' := (F.table.inv ci hs).ok _ _ A.call
      have eqc := cl.eq
      rw [hr] at eqc
      exact nhH (resolver_handler_call_at_congr (ok'.pb.2.trans (one_op_ext cl.eq).rest)
        (RtOutCallApply.one_op_applyMfa_imm_ne_nil_handler (by rw [← hcop]; exact eqc) himm_ne))
  have hereS := X.here
  have hm := r.mem k.1 hin
  have al8 := hm.al8
  have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      (R.T.st k.1).proc.ctxAddrs a = false := fun a h1 h2 => hm.sep.2.2.2.2.2 a h1 (h2.trans hm.sep.1)
  -- the resolver's check and the `CallInd`
  have ok' := (F.table.inv ci hs).ok _ _ A.call
  have e := cl.eq
  rw [hr] at e
  obtain ⟨-, -, hrA⟩ := barrier_of_resOp ho e
  have hres : mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true := by
    rcases hrA with h | h
    · exact resolver_call_at_congr (ok'.pb.2.trans (one_op_ext cl.eq).rest) h
    · exact absurd (resolver_handler_call_at_congr (ok'.pb.2.trans (one_op_ext cl.eq).rest) h) nhH
  obtain ⟨l, n1, o1, o2, o3⟩ := resolver_ops hres
  obtain ⟨d, ab⟩ := A.absorb F.table
  have CL := cutLabels_of (S.facts g hg) F.entry
  obtain ⟨j', K, hkj⟩ := span_resolver (τ := trajOf R) r.frames r.pc S.prod F.table S.shared hg S.thunk CL hlt hin' hB
    nB br fk ab ho (.inl hres) ret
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
  -- the resolver's row, and what is left of it at the `CallInd`
  have sat := (BeamcProofs.Sim.F0.step_call' (c := .rt .ApplyMfa) (by rw [hj, ft]; exact hcal) (R.T.step j hi1)).2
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
  -- the function
  obtain ⟨w₁, hh⟩ := terms_holds Ks sat
  obtain ⟨m₀, f₀, rfl, rfl, ans⟩ := X.answer AL hh res.2
  rcases ans with ⟨_, _, _, _, _, -, -, h, -⟩ | ⟨htr, -, h, ys, Q⟩
  · exact absurd h ne
  have hh1 := Q.lt
  have at_ := Q.entry
  have En := S.enter h hh1
  obtain ⟨x1, x2, -, x4, x5, x6⟩ := S.shared h hh1
  -- the edge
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
  -- the machine at the `CallInd` as back from a call at the resolver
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
    obtain ⟨a, _, immB, xs, ro, _, _, _, _, _, _, _, ha, BS, -⟩ := apply_pair R0 S hg G H hcop al8 hnc
    obtain ⟨_, _, _, _, _, -, -, hcr, -⟩ := BS.clob
    have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BS.noNone
      fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
    rw [x86] at fr
    exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H ha BS.kind BS.col fr
  have free : σ1.frame.caught = none := freeRow
  have stack3 : StackR P abiReal R row ks σ1 (R.T.st (j + 3)) := by
    refine stack_past S x86 BL (hpid k.1 hin) rfl hereS next (by rw [Ks.terms]; nofun) (by rw [Ks.terms]; rfl) sat PP
      (fun a sa ka => ?_) stack pk rfl id free (.of_eq rfl) fun w₂ h' => ?_
    · have h' := (own a sa ka).1
      rw [← CallTrans.asBack_self] at h'
      rw [x86] at h' ⊢
      exact kept_asBack h'
    · rw [Ks.terms] at h'
      obtain ⟨_, _, -, -, h'⟩ := X.answer AL h' res.2
      rcases h' with ⟨_, _, _, _, _, -, -, isXret, -⟩ | ⟨-, hw₂, -⟩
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
  have resume := resume_function R0 S r x86 hg G B hmf frame epo pwo hI hp hx hl hk A ra run stop hcop named hr
    hbRow pcRow tyRow ntRow hkRow honeRow hneRow p3
    cb1 (hereS.frames.entered upS) lims3.1 (AL.rows g hg ci _ cl A.call n hcop nT) hnmRow
  -- the run lands at the function's entry cut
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
  -- the source's step
  obtain ⟨evs, er2, hstep⟩ := enteredRow rfl rfl fun s mode => by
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
      ⟨fun h => by simp [applyCont] at h, fun _ => by rw [f3, p3]; exact hnlc⟩
  · exact ahead3.keep rfl rfl rfl (by rw [E.proc]) (by rw [E.proc]) (by rw [E.proc]) le34
  · show RetChain P _ (R.T.st (j + 4)).func
    rw [E.func]
    refine ⟨⟨[dst], Nat.le_refl _, rfl, ?_⟩, rc3⟩
    rw [S.rets h hh1]
    exact .cons tyRow .nil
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

/-- A `resolver_handler_call_at` call site's `CallInd` (at `pos + 3`) satisfies `MacroBounds.LocalCheckOrLabel`
(its return address `pos + 4` is `Label l_chk`, followed by `CmpRI cret, THE_NON_VALUE; Jcc Eq, h1` jumping to the
non-propagating handler `h1`). -/
private theorem localCheck_of_resolver_handler_call_at {g : Nat} {pos : Usize}
    (h : mach_verify.segprod.resolver_handler_call_at (P.W g).p0 (P.W g).mf pos = ok true) :
    MacroBounds.LocalCheckOrLabel P g (pos.val + 3) := by
  obtain ⟨-, -, l_chk, h1, -, -, -, -, ⟨sp, hci⟩, hlbl, ⟨imm, hcmp, himm⟩, hjcc, hpb, -⟩ :=
    BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec_tramp h
  refine .inr ⟨(P.W g).p0.ri.cret, sp, l_chk, h1, imm, hci, hlbl, hcmp, himm, hjcc, fun e => ?_⟩
  rw [hpb] at e; cases Result.ok_injective e

set_option maxHeartbeats 400000 in
/-- **The `CallInd` enters the function the resolver found at a caught `CallApply`** (`callHandler = some xt.handler`). -/
private theorem apply_resNamed (R0 : Reads) (S : ProgStat P abiReal row sigs) (hg : g < P.nfun)
    (G : MoveStat P g)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
      args cl) {n : U32} (hop : cl.op = .CallRt .ApplyMfa n) (nT : ¬ TailRes (P.W g) cl)
    (hft : σt.func = g)
    (hH : mach_verify.segprod.resolver_handler_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true)
    (al8 : (σt.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs P.arch.heapReg).toNat →
      σt.proc.ctxAddrs a = false) :
    BeamcProofs.CertCheck.CutWalk.ResNamed ar psT ps' step := by
  have F := S.fn g hg
  have hs := H.hs
  have I := F.table.inv ci hs
  obtain ⟨eA, -, -⟩ := S.shared g hg
  obtain ⟨-, a, ha⟩ := barrier_at H.iter
  obtain ⟨first, seenA, rc, rs, -⟩ := bar_at H
  obtain ⟨op0, a3, k, imm0, xs, ro, ar1, which, h3, hk3, hx, gr, hk, -, q0, r0, rets, arc, ard, hq0, hr0, hrets,
    hcc, hcr, gA⟩ := applyMfa_step I (F.table.noErr ci hs) H.call hop ha first
  have hop0_eq : op0 = mach_verify.segprod.B_CALL_APPLY := by
    rcases which with ⟨_, ht⟩ | ⟨rfl, _⟩
    · exact absurd ht nT
    · rfl
  obtain ⟨hopE, himmE, hres, nn⟩ := iter_args H.iter ha hk
  have pre := (F.grow i pi ci ar0 w0 y psT lits H.path.2.1 H.tgt).trans
    (BeamcProofs.RouteB.Checker.WalkStateAt.iter_grow H.iter (BeamcProofs.RouteB.Checker.WalkStateAt.good_of_event H.event)).1
  have hctx : pin.ctx = σt.proc.ctxAddr := by
    obtain ⟨_, _, _, -, -, ⟨h, -⟩, -⟩ := id H.body; exact h
  obtain ⟨σ1, tr1, run, -, -, md, stop, safe, arms⟩ :=
    bar_pair R0 CutStepGlue.gcGrows H.path.2.1 H.tgt H.hpc hs H.iter H.event
      (by rw [hopE, hop0_eq]; unfold BeamcProofs.CertCheck.BarrierRow.IsArith mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB; decide)
      (by rw [hopE, hop0_eq]; unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_MUL; decide)
      H.body seenA H.facts H.noNew F.call.lk F.call.lf F.call.stat F.call.small F.edge.wf F.edge.heap
      (by rw [eA]; exact al8) (by rw [eA]; exact hnc) hres nn
      (argWord := applyWord P.arch abiReal σt)
      (fun coh e1 e2 => apply_words S.call.xr S.call.hoff hx (F.args ci _ cl H.call) hres nn H.facts.1
        (gr.1.trans pre) (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr F.room) H.facts.2.2.2.1 coh (e1.trans hctx)
        ⟨rc.trans e1.symm, by rw [rs, e2]⟩)
  rcases arms with ⟨_, _, _, ins, key, r, hbop, -, -, -, -, hnamed, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨_, h_nil, -⟩
  · have hopK : key.1 = certcheck_mach.path_check.B_CALL_APPLY := by
      have : op = certcheck_mach.path_check.B_CALL_APPLY := by
        rw [hopE, hop0_eq]; unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_CALL_APPLY; rfl
      exact hbop.symm.trans this
    obtain ⟨_, _, _, _, _, rfl, -, -⟩ := BeamcProofs.CertCheck.BifVals.key_callApply r.hkey hopK
    exact hnamed (by intro _ _ _ h; cases h) (F.fwd ci hs) _ H.path.2.2.1 H.facts2.2.2.1
  · exfalso; rw [hopE, hop0_eq] at e; unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_CALL_BIF at e; cases e
  · exfalso; rw [hopE, hop0_eq] at e; unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_TAIL_APPLY at e; cases e
  · exfalso; rw [hopE, hop0_eq] at e; unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_TAIL_FUN at e; cases e
  · exfalso
    have himm0_nil : imm0.val = [] := himmE.symm.trans h_nil
    have hcl_r : ∃ ws, cl.r = .Ok (.Step (.Barrier mach_verify.segprod.B_CALL_APPLY imm0 xs ro) ws) := by
      rcases which with ⟨_, ht⟩ | ⟨rfl, ws, hr⟩
      · exact absurd ht nT
      · exact ⟨ws, hr⟩
    have ok' := I.ok _ _ H.call
    obtain ⟨ws, hr⟩ := hcl_r
    have eqc := cl.eq; rw [hr] at eqc
    have hrC : mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true :=
      resolver_call_at_congr (ok'.pb.2.trans (one_op_ext eqc).rest)
        (RtOutCallApply.one_op_applyMfa_imm_nil_resolver (by rw [← hop]; exact eqc) himm0_nil)
    have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.rt .ApplyMfa) := by
      have hopP : P.prog.opAt g cl.pos.val = some (.CallRt .ApplyMfa n) := by
        simp [MachEv.Prog.opAt, F.table.code, cl.atOp, hop]
      simp [MachEv.AbiTable.calleeAt, hopP]
    have hfg_m : (movePc σt cl.pos.val).func = g := hft
    exact RtOutCallApply.not_atHandlerResolver_of_resolver_call_at
      (by rw [← ok'.pb.2.labelPos]; exact ok'.pb.1) F.table.below F.table.uniq hfg_m
      rfl hrC ⟨⟨.rt .ApplyMfa, by rw [hfg_m]; exact hcal, by simp [ResolverCallee]⟩,
        cl.pos, rfl, by rw [hfg_m]; exact hH⟩

private theorem enter_function_caught (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
    (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) (epo : EpochOpens R)
    (pwo : RetsOpen R) {names : List String} {pid : EntityId} (BL : BifLink P names pid)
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
    (hcop : cl.op = .CallRt .ApplyMfa n)
    (sil : eraseInternalEvents tr1 = []) (csrs : EntryCsr P abiReal eC ks (R.T.st k.1)) (pend : Pend P R ks k.1)
    (regions : ∀ f, f < P.nfun → (R.T.st k'.1).func = f → (R.T.st k'.1).m.pc = 0 →
      (R.T.st k'.1).outcome = .running →
        EntryRegions (P.X f) (R.T.st k'.1) ((R.T.st k'.1).m.regs P.arch.spReg)
          (R.T.st k'.1).proc.ctxAddr)
    (nT : ¬ TailRes (P.W g) cl)
    (hH : mach_verify.segprod.resolver_handler_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true)
    {j : Nat} (kj : k'.1 = j + 4) (res : Resolved P R.T.st j)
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
  have ho : BeamcProofs.RouteB.E2.ResOp cl.op := .inr (.inl ⟨n, hcop⟩)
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
  -- both sides at the call
  obtain ⟨vm, vf, vs, X⟩ := apply_at R0 S r hg G cs init here hop trav hI hp hx hl hk stack A he ra run stop pk hcop
  have hcalS : P.tbl.calleeAt P.prog (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc =
      some (.rt .ApplyMfa) := by rw [ft]; exact hcal
  obtain ⟨op, imm, args, roots, ws, b, jj, sb, dst, m, fn, us, eg, hr, _, cRow⟩ :
      ∃ op imm args roots ws b jj sb dst m fn us eg,
        cl.r = .Ok (.Step (.Barrier op imm args roots) ws) ∧
        imm.val ≠ [] ∧
        RtOutApplyMfa.CallApplyCaughtRow (P.X g) σ1 b jj sb dst m fn us eg vm vf vs := by
    have no_nil : ∀ op imm args roots ws,
        cl.r = .Ok (.Step (.Barrier op imm args roots) ws) → imm.val = [] → False := by
      intro op imm args roots ws hr' himm'
      have ok' := (F.table.inv ci hs).ok _ _ A.call
      have eqc := cl.eq
      rw [hr'] at eqc
      have hrC : mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true :=
        resolver_call_at_congr (ok'.pb.2.trans (one_op_ext cl.eq).rest)
          (RtOutCallApply.one_op_applyMfa_imm_nil_resolver (by rw [← hcop]; exact eqc) himm')
      exact RtOutCallApply.not_atHandlerResolver_of_resolver_call_at
        (by rw [← ok'.pb.2.labelPos]; exact ok'.pb.1) F.table.below F.table.uniq ft rfl hrC
        ⟨⟨.rt .ApplyMfa, hcalS, by simp [ResolverCallee]⟩, cl.pos, rfl, by rw [ft]; exact hH⟩
    rcases X.src.resolve_left (fun h => nT h.1) with
      ⟨⟨op, imm, args, roots, ws, hr', himm'⟩, -⟩ |
      ⟨⟨op, imm, args, roots, ws, hr', himm'⟩, -⟩ |
      ⟨⟨op, imm, args, roots, ws, hr', himm_ne⟩, b, jj, sb, dst, m, fn, us, eg, cRow⟩
    · exact absurd himm' (fun h => no_nil op imm args roots ws hr' h)
    · exact absurd himm' (fun h => no_nil op imm args roots ws hr' h)
    · exact ⟨op, imm, args, roots, ws, b, jj, sb, dst, m, fn, us, eg, hr', himm_ne, cRow⟩
  obtain ⟨xt, het⟩ := cRow.hnd
  have hbRow := cRow.hb
  have pcRow := cRow.pc
  have tyRow := cRow.ty
  have ntRow := not_atTail cRow.hb cRow.hk cRow.pc
  have freeRow : σ1.frame.caught = none := by
    have pos := BeamcProofs.RouteB.Checker.StackRun.pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk
    obtain ⟨blk, rws, hb', hbe, hcode⟩ := cRow.code
    obtain rfl : sb = blk := Option.some.inj (cRow.hb.symm.trans hb')
    obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
    obtain ⟨rw', hrw, lowered⟩ := fwd jj _ cRow.hk
    have er : rw' = .ext (.caughtCall (.callApply
        (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry m)
        (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry fn)
        (us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry))
        (.keep (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot (P.X g).entry dst))) xt) := by
      unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt at lowered
      rw [show BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge (.CallApply dst m fn us (some eg)) =
        some (.CallApply dst m fn us none, eg) from rfl] at lowered
      dsimp only at lowered
      rw [het] at lowered
      simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] using lowered.symm
    have e : (P.code.blocks σ1.currentModule)[σ1.frame.point.pc]? = some rw' := by
      rw [← e5, X.md, cRow.pc]; exact hcode jj rw' hrw
    rw [er] at e
    exact pos.none_at_row e (by intro h; cases h) (by intro _ _ h; cases h) (by intro _ h; cases h)
  let insRow := BeamcCore.Opt.ssa.SsaInstr.CallApply dst m fn us (some eg)
  have hkRow : sb.instrs.val[jj]? = some insRow := cRow.hk
  have honeRow : BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations insRow = [dst] := rfl
  have hneRow : ∀ d a x, insRow ≠ .Prim d .GetException a x := by nofun
  have hnmRow : ∀ d a x, insRow ≠ .Prim d .MapGetElements a x := by nofun
  have clean1 : σ1.frame.handlers = [] := (stack.2.2.2.2.1.keep pk.handlers pk.stack).1
  have enteredRow : ∀ {m₀ f₀ a pc : Nat} {ys : List FullVal}, vm = .atom m₀ → vf = .atom f₀ →
      (∀ (s : State World) (mode : CallMode),
        BeamcProofs.RouteB.Checker.ApplyUnwrapRow.run (P.X g).runtime (P.X g).code.exports (P.X g).code.funs s mode
          (unwrapApply (P.X g).runtime m₀ f₀ vs) = enterCall s ⟨a, pc⟩ ys mode) →
      ∃ evs, eraseInternalEvents evs = [] ∧
        FullSsa.step (P.X g).runtime (P.X g).code σ1 =
          .next evs (entered (P.X g).runtime
            { σ1 with stack := { { applyCont σ1 (slot (P.X g).entry dst) with callHandler := some xt.handler } with callHandler := some xt.handler } :: σ1.stack }
            a pc ys) := by
    intro m₀ f₀ a pc ys hvm hvf enters
    subst hvm hvf
    exact RtOutCallApplyCaught.callApplyCaughtRow_entered cRow X.md het clean1 enters
  have hereS := X.here
  have hm := r.mem k.1 hin
  have al8 := hm.al8
  have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      (R.T.st k.1).proc.ctxAddrs a = false := fun a h1 h2 => hm.sep.2.2.2.2.2 a h1 (h2.trans hm.sep.1)
  -- the resolver's check and the `CallInd`
  have ok' := (F.table.inv ci hs).ok _ _ A.call
  have e := cl.eq
  rw [hr] at e
  obtain ⟨-, -, hrA⟩ := barrier_of_resOp ho e
  obtain ⟨l, n1, o1, o2, o3⟩ := resolver_handler_ops hH
  obtain ⟨d, ab⟩ := A.absorb F.table
  have CL := cutLabels_of (S.facts g hg) F.entry
  obtain ⟨j', K, hkj⟩ := span_resolver (τ := trajOf R) r.frames r.pc S.prod F.table S.shared hg S.thunk CL hlt hin' hB
    nB br fk ab ho (.inr hH) ret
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
  -- the resolver's row, and what is left of it at the `CallInd`
  have sat := (BeamcProofs.Sim.F0.step_call' (c := .rt .ApplyMfa) (by rw [hj, ft]; exact hcal) (R.T.step j hi1)).2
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
  -- the function
  obtain ⟨w₁, hh⟩ := terms_holds Ks sat
  obtain ⟨m₀, f₀, rfl, rfl, ans⟩ := X.answer AL hh res.2
  rcases ans with ⟨_, _, _, _, _, -, -, h, -⟩ | ⟨htr, -, h, ys, Q⟩
  · exact absurd h ne
  have hh1 := Q.lt
  have at_ := Q.entry
  have En := S.enter h hh1
  obtain ⟨x1, x2, -, x4, x5, x6⟩ := S.shared h hh1
  -- the edge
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
  -- the machine at the `CallInd` as back from a call at the resolver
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
    obtain ⟨a, _, immB, xs, ro, _, _, _, _, _, _, _, ha, BS, -⟩ := apply_pair R0 S hg G H hcop al8 hnc
    obtain ⟨_, _, _, _, _, -, -, hcr, -⟩ := BS.clob
    have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BS.noNone
      fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
    rw [x86] at fr
    exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H ha BS.kind BS.col fr
  have free : σ1.frame.caught = none := freeRow
  have stack3 : StackR P abiReal R row ks σ1 (R.T.st (j + 3)) := by
    refine stack_past S x86 BL (hpid k.1 hin) rfl hereS next (by rw [Ks.terms]; nofun) (by rw [Ks.terms]; rfl) sat PP
      (fun a sa ka => ?_) stack pk rfl id free (.of_eq rfl) fun w₂ h' => ?_
    · have h' := (own a sa ka).1
      rw [← CallTrans.asBack_self] at h'
      rw [x86] at h' ⊢
      exact kept_asBack h'
    · rw [Ks.terms] at h'
      obtain ⟨_, _, -, -, h'⟩ := X.answer AL h' res.2
      rcases h' with ⟨_, _, _, _, _, -, -, isXret, -⟩ | ⟨-, hw₂, -⟩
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
  have hlc3 : MacroBounds.LocalCheckOrLabel P (R.T.st (j + 3)).func (R.T.st (j + 3)).m.pc := by
    rw [f3, p3]
    exact localCheck_of_resolver_handler_call_at hH
  have resume := resume_function_caught R0 S r x86 hg G B hmf frame epo pwo hI hp hx hl hk A ra run stop hcop named hr
    (xt := xt) hbRow pcRow tyRow ntRow hkRow honeRow hneRow p3
    cb1 (hereS.frames.entered upS) lims3.1 (AL.rows g hg ci _ cl A.call n hcop nT) hnmRow
    (fun xh hxh kr hret trav1 rest e pr safe tb hpcK hretReg hexc htn => by
      have hxh_eq : xh = xt.handler := by simp at hxh; exact hxh.symm
      subst hxh_eq
      have h2 : k.1 + 1 < kr := hret.2.1
      have hinKr : InLen R.T.len kr := fun m hm => by
        have := hret.2.2.2.2.2 (kr - 1) (by omega) m hm
        omega
      have cbV : CallContract.CallBack P.arch abiReal P.prog row (movePc (R.T.st k.1) cl.pos.val)
          (movePc (R.T.st kr) (cl.pos.val + 1)) :=
        CallTrans.callBack_trans S.ret.row (t := movePc (R.T.st k.1) cl.pos.val) (b := R.T.st (j + 3))
          (c := R.T.st kr) (hereS.frames.entered upS) lims3.1 cb1 tb.2.1 (by
            show P.prog.stackRoots (R.T.st k.1).func (cl.pos.val + 1) =
              P.prog.stackRoots (R.T.st k.1).func ((R.T.st (j + 3)).m.pc + 1)
            rw [fk, p3]
            exact AL.rows g hg ci _ cl A.call n hcop nT)
      have pc4 : (R.T.st kr).m.pc = cl.pos.val + 4 := by
        rw [hpcK, p3]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, H⟩ := bar_here S hg hp hx hl hk hI A ra
      let σe : State World := ⟨BeamcProofs.RouteB.Checker.RaiseFrom.landed
        { applyCont σ1 (slot (P.X g).entry dst) with callHandler := some xt.handler } xt.handler e, rest, pr⟩
      have rs : BeamcProofs.CertCheck.CutWalk.RaisedStep (P.X g) σ1 σe :=
        .inr ⟨b, jj, sb, dst, m, fn, us, eg, xt, hbRow, cRow.hk, pcRow, het, X.md,
          by
            show xt.handler.target = blockPc (P.X g).f (P.X g).base eg.val
            obtain ⟨_, _, heq⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget_in_func het
            exact heq,
          rfl, by rw [e4, e5]; exact safe⟩
      refine runs_core (ret := (R.T.st kr).m.regs P.arch.retReg) R0 S hg hI H
        (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩) run stop rfl
        (fun R' st2 res held hreg =>
          .inl ⟨.inr (BeamcProofs.CertCheck.BifReturn.callRaised_callBif rs hretReg held), hreg⟩) ?_
      intro pi ci0 ar0 w0 t y0 psT ps' lits ar ar2 st st2 cur cur2 step op0 imm0 args0 H0
      obtain ⟨a0, _, immB, xs0, ro0, _, _, _, _, _, _, _, ha0, BS0, -, -, -, -, -, resTy, -⟩ :=
        apply_pair R0 S hg G H0 hcop al8 hnc
      have hs0 := H0.hs
      have I0 := F.table.inv ci0 hs0
      have hy0 := BeamcProofs.RouteB.Checker.Walk.iter_running H0.iter
      obtain ⟨_, _, _, -, -, -, -, -, -, tpc0⟩ := id H0.body
      obtain ⟨hka0, -⟩ := id BS0
      obtain ⟨a', ha', hn'⟩ := BeamcProofs.CertCheck.OpenTgt.event_next H0.iter H0.event (.inl ⟨_, _, _, _, rfl⟩)
      obtain rfl : a0 = a' := Option.some.inj (ha0.symm.trans ha')
      obtain ⟨a2, sT0⟩ := stepTo_of H0.iter H0.event (.inl ⟨_, _, _, _, rfl⟩)
        (by rw [hn']; exact bar_lt H0.run hs0 H0.tgt hy0 ha0 hka0 I0.cap) H0.call
      have ri0 := (I0.lp _ _ H0.call).2.ri
      have fr0 : cl.sp.val ≠ 0 ∨ P.prog.saved P.arch g = [] := by
        obtain ⟨_, _, _, _, _, -, -, hcr0, -⟩ := BS0.clob
        exact BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr0 BS0.noNone
          fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
      have pcT : TgtPc (P.X g) (P.W g) pin ci0 (R.T.st kr) (restart ar2 st2 cur2) := by
        refine tgtPc_resolver_of F.table hs0 tpc0 sT0 (F.fwd ci0 hs0) (by rw [ri0, eA]; exact F.ri.1)
          (by rw [ri0, eA]; exact F.ri.2) ho hr fun d _ => ?_
        have h := BeamcProofs.CertCheck.OpenTgt.back_call (X := P.X g) (abi := abiReal) (row := row) (σ := R.T.st k.1)
          (σ' := movePc (R.T.st kr) (cl.pos.val + 1)) (q := cl.pos.val) (d := cl.sp) (by rw [eA, eP]; exact cbV)
          (by rw [eA, eP, fk]; exact fr0)
        exact ⟨h.func, pc4, h.sp, h.ctx, h.entered, h.fresh⟩
      have seenV : Reads.ofState (seen (P.X g) (P.W g) ci0 (R.T.st kr) (restart ar2 st2 cur2)).m =
          Reads.ofState (movePc (R.T.st kr) (cl.pos.val + 1)).m := by
        rw [seen_step F.table hs0 (F.fwd ci0 hs0) sT0 ho hr]
        rfl
      have notMap : ¬ (op0 = certcheck_mach.path_check.B_PRIM ∧ imm0.val[0]? = some 11#u64) := by
        intro ⟨hopB, _⟩
        obtain ⟨first, -⟩ := bar_at H0
        obtain ⟨op1, _, _, _, _, _, _, which, -, -, -, -, hk0, -⟩ :=
          applyMfa_step (F.table.inv _ H0.hs) (F.table.noErr _ H0.hs) H0.call hcop ha0 first
        obtain ⟨est, -⟩ := barrier_at H0.iter
        have ha'0 : ((P.X g).segs.val[ci0.val]'H0.hs).steps.val[step.val]? = some a0 := by
          rw [show step.val = y0.2.2.1.step.val from congrArg (·.val) est]
          exact ha0
        have eop := BeamcProofs.CertCheck.CutEndLabel.barrierEv_op H0.iter ha'0 hk0
        rw [← eop] at hopB
        rcases which with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact absurd hopB (by unfold mach_verify.segprod.B_TAIL_APPLY certcheck_mach.path_check.B_PRIM; decide)
        · exact absurd hopB (by unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_PRIM; decide)
      have nmd := apply_resNamed R0 S hg G H0 hcop nT fk hH al8 hnc
      refine ⟨barTgt_core R0 CutStepGlue.gcGrows S r x86 hg G B hmf frame epo pwo H0 (.inr ⟨_, hcop⟩) named ha0 BS0
        (by omega : k.1 ≤ kr) hinKr trav1.1 pcT (σv := movePc (R.T.st kr) (cl.pos.val + 1)) cbV
        (cbV.rootsMove S.ret.row.collects) seenV
        (MachEv.heapView_congr rfl rfl rfl) rfl (.inr ⟨hretReg, nmd, notMap⟩) resTy notMap, fun bar hbar => ?_⟩
      rw [seenV]
      exact held_core R0 S hg H0 ha0 BS0 (R' := Reads.ofState (movePc (R.T.st kr) (cl.pos.val + 1)).m) rfl hbar notMap)
  -- the run lands at the function's entry cut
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
  -- the source's step
  obtain ⟨evs, er2, hstep⟩ := enteredRow rfl rfl fun s mode => by
      rw [e4, e5]
      exact Q.source s mode
  have safe := X.safe
  rw [e4, e5] at hstep safe run
  have hlow := BeamcProofs.Top.resumeStep_next hstep
  have safe' := BeamcProofs.SsaSym.Ext.safeFrom_next safe hlow
  have pend4 : Pend P R (⟨g, c, chOf p (i + 1), homeCsr P.arch P.prog (R.T.st (j + 3)), pin, k0, k, R.T.st (j + 3),
      { applyCont σ1 (slot (P.X g).entry dst) with callHandler := some xt.handler }⟩ :: ks) k'.1 := by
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
      homeCsr P.arch P.prog (R.T.st (j + 3)), pin, k0, k, R.T.st (j + 3), { applyCont σ1 (slot (P.X g).entry dst) with callHandler := some xt.handler }⟩ :: ks,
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
      ⟨fun _ => hlc3, fun h => by simp at h⟩
  · exact ahead3.keep rfl rfl rfl (by rw [E.proc]) (by rw [E.proc]) (by rw [E.proc]) le34
  · show RetChain P _ (R.T.st (j + 4)).func
    rw [E.func]
    refine ⟨⟨[dst], Nat.le_refl _, rfl, ?_⟩, rc3⟩
    rw [S.rets h hh1]
    exact .cons tyRow .nil
  · refine ⟨⟨rfl, fun q hq => ?_⟩, BeamcProofs.CertCheck.CaughtPos.Held.of_none rfl (fun q hq => ?_)⟩
    · have hq : q ∈ { applyCont σ1 (slot (P.X g).entry dst) with callHandler := some xt.handler } :: σ1.stack := hq
      rcases List.mem_cons.mp hq with rfl | hq
      · refine ⟨nh3.1, ?_⟩
        intro x hx
        cases hx
        dsimp only
        obtain ⟨_, _, _, -, hcode, -⟩ := S.shared g hg
        have hmd1 : (applyCont σ1 (slot (P.X g).entry dst)).frame.point.modAtom = (P.X g).m := X.md
        rw [hmd1]
        exact hcode ▸ BeamcProofs.CertCheck.CaughtPos.landPos_of_target F.edge.rows het
      · exact nh3.2 q hq
    · have hq : q ∈ { applyCont σ1 (slot (P.X g).entry dst) with callHandler := some xt.handler } :: σ1.stack := hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact free
      · exact hd3.clear q hq
  · exact EntryCsrOf.entryCsr_enter reg34 S.ret.fc slots34 le34 csr3

/-- When `resolver_handler_call_at` holds at a non-tail `CallRt ApplyMfa`, `ApplySrc` must be the
`CallApplyCaughtRow` arm (`CallApplyRow` and `CallBifApplyRow` both carry `imm = []`, which forces
`resolver_call_at` and contradicts `resolver_handler_call_at`). -/
private theorem extract_caught_row {g : Nat} (hg : g < P.nfun)
    (F : FnStat P abiReal sigs g) {ci : Usize} {y : WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {σ1 : State World} {vm vf : FullVal} {vs : List FullVal}
    {s : MachEv.State World} {n : U32}
    (ft : s.func = g) (hpc : s.m.pc = cl.pos.val)
    (hs : ci.val < (P.X g).segs.val.length)
    (hcall : (P.W g).C ci y.2.2.1.step = some cl)
    (hcalS : P.tbl.calleeAt P.prog s.func s.m.pc = some (.rt .ApplyMfa))
    (hcop : cl.op = .CallRt .ApplyMfa n)
    (nT : ¬ TailRes (P.W g) cl)
    (hH : mach_verify.segprod.resolver_handler_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true)
    (src : RtOutApplyMfa.ApplySrc P g cl σ1 vm vf vs) :
    ∃ op imm args roots ws b j sb dst m fn us eg,
      cl.r = .Ok (.Step (.Barrier op imm args roots) ws) ∧
      imm.val ≠ [] ∧
      RtOutApplyMfa.CallApplyCaughtRow (P.X g) σ1 b j sb dst m fn us eg vm vf vs := by
  have no_nil : ∀ op imm args roots ws,
      cl.r = .Ok (.Step (.Barrier op imm args roots) ws) → imm.val = [] → False := by
    intro op imm args roots ws hr himm
    have ok' := (F.table.inv ci hs).ok _ _ hcall
    have eqc := cl.eq
    rw [hr] at eqc
    have hrC : mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true :=
      resolver_call_at_congr (ok'.pb.2.trans (one_op_ext cl.eq).rest)
        (RtOutCallApply.one_op_applyMfa_imm_nil_resolver (by rw [← hcop]; exact eqc) himm)
    exact RtOutCallApply.not_atHandlerResolver_of_resolver_call_at
      (by rw [← ok'.pb.2.labelPos]; exact ok'.pb.1) F.table.below F.table.uniq ft hpc hrC
      ⟨⟨.rt .ApplyMfa, hcalS, by simp [ResolverCallee]⟩, cl.pos, hpc, by rw [ft]; exact hH⟩
  rcases src.resolve_left (fun h => nT h.1) with
    ⟨⟨op, imm, args, roots, ws, hr, himm⟩, -⟩ |
    ⟨⟨op, imm, args, roots, ws, hr, himm⟩, -⟩ |
    ⟨⟨op, imm, args, roots, ws, hr, himm_ne⟩, b, j, sb, dst, m, fn, us, eg, cRow⟩
  · exact absurd himm (fun h => no_nil op imm args roots ws hr h)
  · exact absurd himm (fun h => no_nil op imm args roots ws hr h)
  · exact ⟨op, imm, args, roots, ws, b, j, sb, dst, m, fn, us, eg, hr, himm_ne, cRow⟩

set_option maxHeartbeats 400000 in
/-- **What a caught dynamic apply's call did (`resolver_handler_call_at` holds)**:
- if the resolver raised (`retReg = 0`), the handler check (`CmpRI cret, 0; Jcc Eq, h1`) jumps to `h1`
  and the source catches at `xt.handler` (`callApplyCaughtRow_{badarg,raised,ends_from}`);
- if the resolver returned a function entry, `enter_function_caught` pushes `callHandler := some xt.handler`;
- if the resolver ran a builtin that returned `v`, `callApplyCaughtRow_lands` lands at the next row. -/
private theorem out_callApply_caught (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
    (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) (epo : EpochOpens R)
    (pwo : RetsOpen R) {names : List String} {pid : EntityId} (BL : BifLink P names pid)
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
    (stack : StackR P abiReal R row ks σs (R.T.st k.1)) (csrs : EntryCsr P abiReal eC ks (R.T.st k.1))
    (pend : Pend P R ks k.1) {ci : Usize} {y : WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {σ1 : State World} {tr1 : Trace}
    (A : RtAt P g pin (R.T.st k.1) ci y cl) (he : k.2 = R.E k.1)
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch))
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) (pk : ProcKeep σs σ1) {n : U32}
    (hcop : cl.op = .CallRt .ApplyMfa n)
    (sil : eraseInternalEvents tr1 = [])
    (regions : ∀ f, f < P.nfun → (R.T.st k'.1).func = f → (R.T.st k'.1).m.pc = 0 →
      (R.T.st k'.1).outcome = .running →
        EntryRegions (P.X f) (R.T.st k'.1) ((R.T.st k'.1).m.regs P.arch.spReg)
          (R.T.st k'.1).proc.ctxAddr)
    (nT : ¬ TailRes (P.W g) cl)
    (hH : mach_verify.segprod.resolver_handler_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true) :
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
  have ho : BeamcProofs.RouteB.E2.ResOp cl.op := .inr (.inl ⟨n, hcop⟩)
  obtain ⟨hs, -⟩ := id A.bar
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
  have hcalS : P.tbl.calleeAt P.prog (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc =
      some (.rt .ApplyMfa) := by rw [ft]; exact hcal
  -- both sides at the call
  obtain ⟨vm, vf, vs, X⟩ := apply_at R0 S r hg G cs init here hop trav hI hp hx hl hk stack A he ra run stop pk hcop
  obtain ⟨op, imm, args, roots, ws, b, jj, sb, dst, m, fn, us, eg, hr, _, cRow⟩ :
      ∃ op imm args roots ws b jj sb dst m fn us eg,
        cl.r = .Ok (.Step (.Barrier op imm args roots) ws) ∧
        imm.val ≠ [] ∧
        RtOutApplyMfa.CallApplyCaughtRow (P.X g) σ1 b jj sb dst m fn us eg vm vf vs := by
    have no_nil : ∀ op imm args roots ws,
        cl.r = .Ok (.Step (.Barrier op imm args roots) ws) → imm.val = [] → False := by
      intro op imm args roots ws hr' himm'
      have ok' := (F.table.inv ci hs).ok _ _ A.call
      have eqc := cl.eq
      rw [hr'] at eqc
      have hrC : mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true :=
        resolver_call_at_congr (ok'.pb.2.trans (one_op_ext cl.eq).rest)
          (RtOutCallApply.one_op_applyMfa_imm_nil_resolver (by rw [← hcop]; exact eqc) himm')
      exact RtOutCallApply.not_atHandlerResolver_of_resolver_call_at
        (by rw [← ok'.pb.2.labelPos]; exact ok'.pb.1) F.table.below F.table.uniq ft rfl hrC
        ⟨⟨.rt .ApplyMfa, hcalS, by simp [ResolverCallee]⟩, cl.pos, rfl, by rw [ft]; exact hH⟩
    rcases X.src.resolve_left (fun h => nT h.1) with
      ⟨⟨op, imm, args, roots, ws, hr', himm'⟩, -⟩ |
      ⟨⟨op, imm, args, roots, ws, hr', himm'⟩, -⟩ |
      ⟨⟨op, imm, args, roots, ws, hr', himm_ne⟩, b, jj, sb, dst, m, fn, us, eg, cRow⟩
    · exact absurd himm' (fun h => no_nil op imm args roots ws hr' h)
    · exact absurd himm' (fun h => no_nil op imm args roots ws hr' h)
    · exact ⟨op, imm, args, roots, ws, b, jj, sb, dst, m, fn, us, eg, hr', himm_ne, cRow⟩
  obtain ⟨xt, het⟩ := cRow.hnd
  have free : σ1.frame.caught = none := by
    have pos := BeamcProofs.RouteB.Checker.StackRun.pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk
    obtain ⟨blk, rws, hb', hbe, hcode⟩ := cRow.code
    obtain rfl : sb = blk := Option.some.inj (cRow.hb.symm.trans hb')
    obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
    obtain ⟨rw', hrw, lowered⟩ := fwd jj _ cRow.hk
    have er : rw' = .ext (.caughtCall (.callApply
        (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry m)
        (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry fn)
        (us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry))
        (.keep (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot (P.X g).entry dst))) xt) := by
      unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt at lowered
      rw [show BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge (.CallApply dst m fn us (some eg)) =
        some (.CallApply dst m fn us none, eg) from rfl] at lowered
      dsimp only at lowered
      rw [het] at lowered
      simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] using lowered.symm
    have e : (P.code.blocks σ1.currentModule)[σ1.frame.point.pc]? = some rw' := by
      rw [← e5, X.md, cRow.pc]; exact hcode jj rw' hrw
    rw [er] at e
    exact pos.none_at_row e (by intro h; cases h) (by intro _ _ h; cases h) (by intro _ h; cases h)
  have clean : σ1.frame.handlers = [] := (stack.2.2.2.2.1.keep pk.handlers pk.stack).frame
  have hereS := X.here
  have hm := r.mem k.1 hin
  have al8 := hm.al8
  have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      (R.T.st k.1).proc.ctxAddrs a = false := fun a h1 h2 => hm.sep.2.2.2.2.2 a h1 (h2.trans hm.sep.1)
  obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0, args0, H⟩ :=
    bar_here S hg hp hx hl hk hI A ra
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ha, BS, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    apply_pair R0 S hg G H hcop al8 hnc
  have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
    obtain ⟨_, _, _, _, _, -, -, hcr, -⟩ := BS.clob
    have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BS.noNone
      fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
    rw [x86] at fr
    exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H ha BS.kind BS.col fr
  have h_nt : ¬ AtTail (P.X g) σ1 := not_atTail cRow.hb cRow.hk cRow.pc
  by_cases raised : ∃ j, k.1 ≤ j ∧ j < k'.1 ∧ R.T.st j = movePc (R.T.st k.1) cl.pos.val ∧
      AtResolver P (R.T.st j) ∧ (R.T.st (j + 1)).m.regs P.arch.retReg = 0
  · -- the call raised: `CmpRI cret, 0; Jcc Eq, h1` jumps to the local handler `xt.handler.target`
    obtain ⟨j, hkj, hik, hsi, atR, hz⟩ := raised
    have hst_i : R.T.st j = movePc (R.T.st k.1) cl.pos.val := hsi
    have sat0 := (BeamcProofs.Sim.F0.step_call' (by rw [hst_i]; exact hcalS) (R.T.step j (hin'.le hik))).2
    have sat_k := sat0
    rw [hst_i] at sat_k
    have sat := sat_k
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hh, -⟩ := sat
    rw [Ks.terms] at hh
    have atHR : AtHandlerResolver P (R.T.st j) :=
      ⟨⟨.rt .ApplyMfa, by rw [hst_i]; exact hcalS, by simp [ResolverCallee]⟩, cl.pos, by rw [hst_i]; rfl,
        by rw [hst_i, ft]; exact hH⟩
    have hzero_j : (R.T.st (j + 1)).m.regs P.arch.retReg = 0 := hz
    have hhd := EmptyMoved.hnd_of (τ := trajOf R) S.prod j (hin'.le hik) atHR hzero_j
    -- source side: caught raise landing at `xt.handler.target`
    have eU : ∀ m' f', unwrapApply (P.X g).runtime m' f' vs = unwrapApplyBy P.prog.isApply m' f' vs := fun m' f' => by
      rw [e4]; exact AL.unwraps m' f' vs
    have shown := fun (m₀ f₀ : Nat) => unwrapped_shown P.prog.isApply m₀ f₀ (shown_of_args X.args)
    have zero := fun (m₀ f₀ : Nat) (ea : vm = .atom m₀) (ef : vf = .atom f₀) =>
      terms_zero hh (ea ▸ X.mod) (ef ▸ X.func) X.arity X.small X.args BL.xret0 AL.nonzero AL.code0 hz
    obtain ⟨trs, σ', hs1, hpc', hcaught', hhd', hst', hmd', hregs', her', hexc_j1, heff⟩ :
        ∃ trs σ', FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next trs σ' ∧
          σ'.frame.point.pc = xt.handler.target ∧
          (∃ e, σ'.frame.caught = some (xt.handler, e)) ∧
          σ'.frame.handlers = [] ∧ σ'.stack = σ1.stack ∧
          σ'.currentModule = σ1.currentModule ∧ σ'.frame.regs = σ1.frame.regs ∧
          eraseInternalEvents trs = eraseInternalEvents (R.T.ev j) ∧
          (∀ e, σ'.frame.caught = some (xt.handler, e) →
            MachEv.ExcOf P.arch abiReal P.prog (R.T.st (j + 1)) e ∧ e.stacktrace = .nil) ∧
          (∀ {tr : Trace} {s1 : MachEv.State World} (w₂ : World),
            MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (.applyMfa .terms exportOf)
              (movePc (R.T.st k.1) cl.pos.val) tr w₂ s1 →
            BeamcProofs.CertCheck.WorldAhead.EffectAhead P.runtime P.prog.f0Adm (R.T.st k.1).proc.pid σs σ'
              (movePc (R.T.st k.1) cl.pos.val).proc.world w₂) := by
      by_cases atoms : ∃ a f, vm = .atom a ∧ vf = .atom f
      · obtain ⟨m₀, f₀, rfl, rfl⟩ := atoms
        cases hu : unwrapApplyBy P.prog.isApply m₀ f₀ vs with
        | call a f xs evs c0 =>
          by_cases adm : F0Builtin (P.prog.atomName a) (P.prog.atomName f) xs.length
          · have u0 := resolveUnwrapped_of_terms hh X.mod X.func X.arity X.small X.args
            rw [hu] at u0
            obtain ⟨-, -, u0⟩ := u0
            rw [ite_eq_left (Or.inl adm)] at u0
            obtain ⟨outcome, -, hstep, ans⟩ := u0
            obtain ⟨e, rfl, hexc_e, htn⟩ :
                ∃ e, outcome = .raised e ∧ MachEv.ExcOf P.arch abiReal P.prog (R.T.st (j + 1)) e ∧ e.stacktrace = .nil := by
              cases outcome with
              | returned _ => exact absurd (ans.1.symm.trans hz) BL.xret0
              | raised e => exact ⟨e, rfl, ans.2, ans.2.2.2⟩
            have sh := shown m₀ f₀; rw [hu] at sh
            obtain ⟨argWord, sameW⟩ := words_of_shown sh
            obtain ⟨-, buX, flX, ahX, modX, hmod, sameX⟩ :=
              own_ctx S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) X.md A.pos.1 X.ahead adm rfl sameW
            obtain ⟨-, msgs, apart, -⟩ := ahX
            have hstX : (P.X g).runtime.bifStep (movePc (R.T.st k.1) cl.pos.val).proc.world σ1.currentModule a f xs =
                (.raised e, w₁, R.T.ev j) := by
              rw [e4, ← hmod]; exact hstep
            have o := flX.1.builtin σ1.currentModule a f _ flX.2 apart
            have o1 : (BifOutcome.raised e, w₁, R.T.ev j).1 = ((P.X g).runtime.bifStep σ1.process.world σ1.currentModule a f xs).1 := by
              rw [← hstX]; exact o
            have hretX : ((P.X g).runtime.bifStep σ1.process.world σ1.currentModule a f xs).1 = .raised e := o1.symm
            obtain ⟨tr', σ', hs', pc', ca', hd', st', md', rg', hpr', er'⟩ :=
              RtOutCallApplyCaught.callApplyCaughtRow_raised cRow X.md het clean
                ((eU _ _).trans hu) buX (BeamcProofs.Sim.F0.argsRepr_no_ctx sameX) hretX
            have hev_eq := (P.X g).runtime.bifStep_trace_of_outcome o
            rw [hstX] at hev_eq
            have called : Called (P.X g).runtime σ1 σ' a f xs := by
              obtain ⟨-, cm, cp, -⟩ := charge_keeps σ1 (P.X g).runtime 1
              exact ⟨by rw [hpr'], by rw [hpr']; exact cm, by rw [hpr']; exact cp⟩
            rw [e4] at called
            exact ⟨tr', σ', hs', pc', ⟨e, ca'⟩, hd', st', md', rg', er'.trans (congrArg eraseInternalEvents hev_eq.symm),
              fun e' he' => by rw [ca'] at he'; cases Option.some.inj he'; exact ⟨hexc_e, htn⟩,
              fun w₂ h => by
                have u2 := resolveUnwrapped_of_terms h X.mod X.func X.arity X.small X.args
                rw [hu] at u2
                obtain ⟨-, -, u2⟩ := u2
                rw [ite_eq_left (Or.inl adm)] at u2
                obtain ⟨o2, -, hs2, -⟩ := u2
                exact effect_of_call pk called ⟨xs, o2, rfl, Or.inl adm, sameW, hs2⟩ adm hmod sameW⟩
          · obtain ⟨none, notFirst⟩ := (zero m₀ f₀ rfl rfl).2.1 _ _ _ _ _ hu adm
            obtain ⟨tr', σ', hs', pc', ca', hd', st', md', rg', hpr', er'⟩ :=
              RtOutCallApplyCaught.callApplyCaughtRow_ends_from cRow X.md het clean (e := ⟨.error, .atom atomUndef, .nil⟩) fun s => by
                rw [eU, hu]; exact run_undefined (by rw [e5]; exact AL.missing a f _ adm none notFirst) s (.keep _)
            have u0 := resolveUnwrapped_of_terms hh X.mod X.func X.arity X.small X.args
            rw [hu] at u0
            obtain ⟨byName, -, u0⟩ := u0
            rw [ite_eq_right fun h' => adm (h'.elim id byName), none] at u0
            have hev_nil : eraseInternalEvents (R.T.ev j) = [] := congrArg eraseInternalEvents u0.1
            obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ1 (P.X g).runtime 1
            have kp1 : σ'.process.world = σ1.process.world := by rw [hpr']; exact c1
            have kp2 : σ'.process.mailbox = σ1.process.mailbox := by rw [hpr']; exact c2
            have kp3 : σ'.process.pid = σ1.process.pid := by rw [hpr']; exact c3
            exact ⟨tr', σ', hs', pc', ⟨_, ca'⟩, hd', st', md', rg', er'.trans hev_nil.symm,
              fun e' he' => by rw [ca'] at he'; cases Option.some.inj he'; exact ⟨u0.2.2.2.1, rfl⟩,
              fun w₂ h => ⟨kp3.trans pk.pid, kp2.trans pk.mailbox,
                .inl ⟨by
                  have u2 := resolveUnwrapped_of_terms h X.mod X.func X.arity X.small X.args
                  rw [hu] at u2
                  obtain ⟨byName', -, u2⟩ := u2
                  rw [ite_eq_right fun h' => adm (h'.elim id byName'), none] at u2
                  exact u2.2.1, kp1.trans pk.world⟩⟩⟩
        | localFun fv m' index n' caps xs evs c0 =>
          have ne : n' ≠ xs.length := by
            intro hn'
            have big := (zero m₀ f₀ rfl rfl).2.2 _ _ _ _ _ _ _ _ hu hn'
            have sh := shown m₀ f₀; rw [hu] at sh
            obtain ⟨e, sh, -⟩ := sh; rw [e] at sh
            obtain ⟨code, hlam⟩ := lambda_of_shown sh
            have few := (AL.lambda _ _ _ _ _ hlam).1
            have e256 : abiReal.xMax = 256 := by simp [abiReal]
            omega
          obtain ⟨tr', σ', hs', pc', ca', hd', st', md', rg', hpr', er'⟩ :=
            RtOutCallApplyCaught.callApplyCaughtRow_ends_from cRow X.md het clean
              (e := ⟨.error, .tuple [.atom atomBadarity, .tuple [fv, xs.foldr FullVal.cons .nil]], .nil⟩) fun s => by
                rw [eU, hu]; exact run_badarity ne s (.keep _)
          have u0 := resolveUnwrapped_of_terms hh X.mod X.func X.arity X.small X.args
          rw [hu] at u0
          have u0 : MachEv.resolveLocal P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val) _ w₁ _ fv m' index n' caps xs := u0
          unfold MachEv.resolveLocal at u0
          rw [ite_eq_right ne] at u0
          have hev_nil : eraseInternalEvents (R.T.ev j) = [] := congrArg eraseInternalEvents u0.1
          obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ1 (P.X g).runtime 1
          have kp1 : σ'.process.world = σ1.process.world := by rw [hpr']; exact c1
          have kp2 : σ'.process.mailbox = σ1.process.mailbox := by rw [hpr']; exact c2
          have kp3 : σ'.process.pid = σ1.process.pid := by rw [hpr']; exact c3
          exact ⟨tr', σ', hs', pc', ⟨_, ca'⟩, hd', st', md', rg', er'.trans hev_nil.symm,
            fun e' he' => by rw [ca'] at he'; cases Option.some.inj he'; exact ⟨u0.2.2.2, rfl⟩,
            fun w₂ h => ⟨kp3.trans pk.pid, kp2.trans pk.mailbox,
              .inl ⟨by
                have u2 := resolveUnwrapped_of_terms h X.mod X.func X.arity X.small X.args
                rw [hu] at u2
                have u2 : MachEv.resolveLocal P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val) _ w₂ _ fv m' index n' caps xs := u2
                unfold MachEv.resolveLocal at u2
                rw [ite_eq_right ne] at u2
                exact u2.2.1, kp1.trans pk.world⟩⟩⟩
        | raise e evs c0 =>
          obtain ⟨tr', σ', hs', pc', ca', hd', st', md', rg', hpr', er'⟩ :=
            RtOutCallApplyCaught.callApplyCaughtRow_ends_from cRow X.md het clean (e := e) fun s => by
              rw [eU, hu]; rfl
          have u0 := resolveUnwrapped_of_terms hh X.mod X.func X.arity X.small X.args
          rw [hu] at u0
          have hev_nil : eraseInternalEvents (R.T.ev j) = [] := congrArg eraseInternalEvents u0.1
          obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ1 (P.X g).runtime 1
          have kp1 : σ'.process.world = σ1.process.world := by rw [hpr']; exact c1
          have kp2 : σ'.process.mailbox = σ1.process.mailbox := by rw [hpr']; exact c2
          have kp3 : σ'.process.pid = σ1.process.pid := by rw [hpr']; exact c3
          exact ⟨tr', σ', hs', pc', ⟨_, ca'⟩, hd', st', md', rg', er'.trans hev_nil.symm,
            fun e' he' => by rw [ca'] at he'; cases Option.some.inj he'; exact ⟨u0.2.2.2, unwrapApplyBy_raise_nil _ _ _ _ hu⟩,
            fun w₂ h => ⟨kp3.trans pk.pid, kp2.trans pk.mailbox,
              .inl ⟨by
                have u2 := resolveUnwrapped_of_terms h X.mod X.func X.arity X.small X.args
                rw [hu] at u2
                exact u2.2.1, kp1.trans pk.world⟩⟩⟩
      · have no : ∀ a f, ¬ (vm = .atom a ∧ vf = .atom f) := fun a f h => atoms ⟨a, f, h⟩
        obtain ⟨tr', σ', hs', pc', ca', hd', st', md', rg', hpr', er'⟩ :=
          RtOutCallApplyCaught.callApplyCaughtRow_badarg cRow X.md het clean no
        have hh_b := hh
        simp only [MachEv.RowSem.holds] at hh_b
        obtain ⟨vm', vf', rm', rf', hh_b⟩ := hh_b
        obtain rfl : vm = vm' := FullRepr.functional X.mod rm'
        obtain rfl : vf = vf' := FullRepr.functional X.func rf'
        split at hh_b
        · exact absurd ⟨rfl, rfl⟩ (no _ _)
        · have hev_nil : eraseInternalEvents (R.T.ev j) = [] := congrArg eraseInternalEvents hh_b.1
          obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ1 (P.X g).runtime 1
          have kp1 : σ'.process.world = σ1.process.world := by rw [hpr']; exact c1
          have kp2 : σ'.process.mailbox = σ1.process.mailbox := by rw [hpr']; exact c2
          have kp3 : σ'.process.pid = σ1.process.pid := by rw [hpr']; exact c3
          exact ⟨tr', σ', hs', pc', ⟨_, ca'⟩, hd', st', md', rg', er'.trans hev_nil.symm,
            fun e' he' => by rw [ca'] at he'; cases Option.some.inj he'; exact ⟨hh_b.2.2.2, rfl⟩,
            fun w₂ h => ⟨kp3.trans pk.pid, kp2.trans pk.mailbox,
              .inl ⟨by
                simp only [MachEv.RowSem.holds] at h
                obtain ⟨vm2, vf2, rm2, rf2, h⟩ := h
                obtain rfl : vm = vm2 := FullRepr.functional X.mod rm2
                obtain rfl : vf = vf2 := FullRepr.functional X.func rf2
                split at h
                · exact absurd ⟨rfl, rfl⟩ (no _ _)
                · exact h.2.1, kp1.trans pk.world⟩⟩⟩
    have safe' := BeamcProofs.SsaSym.Ext.safeFrom_next X.safe (BeamcProofs.Top.resumeStep_next hs1)
    have rs : BeamcProofs.CertCheck.CutWalk.RaisedStep (P.X g) σ1 σ' := by
      refine .inr ⟨b, jj, sb, dst, m, fn, us, eg, xt, cRow.hb, cRow.hk, cRow.pc, het, hmd'.trans X.md, ?_, hregs', safe'⟩
      rw [hpc']
      show xt.handler.target = blockPc (P.X g).f (P.X g).base eg.val
      obtain ⟨_, _, heq⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget_in_func het
      exact heq
    have hst_i : R.T.st j = movePc (R.T.st k.1) cl.pos.val := hsi
    have hfg_j : (R.T.st j).func = g := by show (R.T.st j).func = g; rw [hst_i]; exact ft
    have hkj6 : k'.1 = j + 6 := by
      by_cases hgt : j + 6 < k'.1
      · exfalso
        exact nB (j + 6) (by omega) hgt (MacroBounds.b_of_handlerChk atHR hzero_j)
      · by_cases hlt6 : k'.1 < j + 6
        · exfalso
          have hinh : InHandler P R.T.st k'.1 := ⟨j, by omega, hlt6, atHR, hzero_j⟩
          obtain ⟨l_rerr, l_chk, h1l, d_nv, imm_nv, imm_chk, -, -, -, hops_q⟩ :=
            WholeStep.handler_ops_at S.prod (τ := trajOf R) hin' (by omega : j < k'.1) (by omega : k'.1 < j + 9) atHR hzero_j
          have hfg_k' : (R.T.st k'.1).func = g :=
            (hops_q k'.1 (by omega) (Nat.le_refl _)).1.trans hfg_j
          have hnp_k' : ¬ InProp P R.T.st k'.1 := by
            rintro (⟨i0, hi0, hstart, hrun⟩ | ⟨i0, hi0, hle, hres0, hnh0, -⟩)
            · rcases hstart with (⟨l0, hjo0, -, hnhj0, -⟩ | ⟨l0, p0, sp0, hjp0, hpc0, hcall0⟩) |
                ⟨c0, hcal0, hnr0, -, -, -⟩
              · by_cases heq : i0 = j
                · subst i0
                  have hop_j : opOf P (R.T.st j) = some (.CallRt .ApplyMfa n) := by
                    rw [hst_i]; show P.prog.opAt (movePc (R.T.st k.1) cl.pos.val).func cl.pos.val = _; rw [ft]; exact hopP
                  rw [hop_j] at hjo0; cases hjo0
                · by_cases hltj : j < i0
                  · have hops_i0 := (hops_q i0 hltj (by omega)).2
                    rcases hops_i0 with ⟨rfl, ho, -⟩ | ⟨rfl, ho, -⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho, -⟩ |
                      ⟨rfl, ho, -⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho, -⟩ | ⟨rfl, ho, -⟩
                    · dsimp only [trajOf] at ho; rw [ho] at hjo0; cases hjo0
                    · exfalso
                      have ⟨_, hres1_j⟩ := BeamcProofs.Sim.F0.step_call' (c := .rt .ApplyMfa) (by rw [hst_i]; exact hcalS)
                        (R.T.step j (hin'.le (by omega)))
                      obtain ⟨hres1_j', -, -⟩ := hres1_j
                      rw [S.prod.next _ (by simp [ResolverCallee])] at hres1_j'
                      have hpc1_j : (R.T.st (j + 1)).m.pc = cl.pos.val + 1 := by
                        simpa [hst_i, MState.goto] using hres1_j'.1
                      have hfn1_j : (R.T.st (j + 1)).func = g := by
                        simpa [hst_i, ft] using hres1_j'.2.1
                      have ho1_j : P.prog.opAt (R.T.st (j + 1)).func (R.T.st (j + 1)).m.pc =
                          some (.CmpRI (P.W g).p0.ri.cret 0#i32) := by
                        have h1' := (hops_q (j + 1) (by omega) (by omega)).2
                        rcases h1' with ⟨_, h1', _⟩ | ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ |
                          ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
                        · dsimp only [trajOf] at h1'; rwa [hfg_j] at h1'
                        all_goals omega
                      obtain ⟨-, e2_j⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1_j (R.T.step (j + 1) (hin'.le (by omega)))
                      have hpc2 : (R.T.st (j + 2)).m.pc = cl.pos.val + 2 := by
                        rw [e2_j]; simp [MState.adv, MState.setFlags, hpc1_j]
                      have hf2 : (R.T.st (j + 2)).func = g :=
                        (hops_q (j + 2) (by omega) (by omega)).1.trans hfg_j
                      exact hnhj0 ⟨cl.pos, .rt .ApplyMfa, .inl hpc2, by rw [hf2]; exact hcal,
                        by simp [ResolverCallee], by rw [hf2]; exact hH⟩
                    · dsimp only [trajOf] at ho; rw [ho] at hjo0; cases hjo0
                    · dsimp only [trajOf] at ho; rw [ho] at hjo0; cases hjo0
                    · dsimp only [trajOf] at ho; rw [ho] at hjo0; cases hjo0
                    · dsimp only [trajOf] at ho; rw [ho] at hjo0; cases hjo0
                    · dsimp only [trajOf] at ho; rw [ho] at hjo0; cases hjo0
                    · omega
                  · obtain ⟨ops_j, hops_j, -, hrun_j⟩ := hrun j (by omega) (by omega)
                    have hop_j' : ops_j[(R.T.st j).m.pc]? = some (.CallRt .ApplyMfa n) := by
                      have : P.prog.opAt (R.T.st j).func (R.T.st j).m.pc = some (.CallRt .ApplyMfa n) := by
                        rw [hst_i, ft]; exact hopP
                      simpa [MachEv.Prog.opAt, hops_j] using this
                    exact (RtcallClause.propOp_notCall hrun_j hop_j').1 _ _ rfl
              · by_cases heq : i0 = j
                · subst i0
                  have hop_j : opOf P (R.T.st j) = some (.CallRt .ApplyMfa n) := by
                    rw [hst_i]; show P.prog.opAt (movePc (R.T.st k.1) cl.pos.val).func cl.pos.val = _; rw [ft]; exact hopP
                  rw [hop_j] at hjp0; cases hjp0
                · by_cases hltj : j < i0
                  · have hops_i0 := (hops_q i0 hltj (by omega)).2
                    rcases hops_i0 with ⟨rfl, ho, -⟩ | ⟨rfl, ho, -⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho, -⟩ |
                      ⟨rfl, ho, -⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho, -⟩ | ⟨rfl, ho, -⟩
                    all_goals (dsimp only [trajOf] at ho; try (rw [ho] at hjp0; cases hjp0))
                    · exfalso
                      -- `j + 5` is `Jmp l_chk` right after `MovRI d_nv imm_nv`, never after `CallRt .Raise`
                      obtain ⟨⟨c_, hcal_, hcr_⟩, q_, hq_, hshape_⟩ := atHR
                      have hq_eq : q_ = cl.pos := UScalar.eq_of_val_eq (by rw [← hq_, hst_i]; rfl)
                      have hmf_g := hfg_j
                      have ⟨hlp_, hbelow_, huniq_, _⟩ := S.prod.tramp g _ F.table.code
                      obtain ⟨_, l_rerr_, _, _, lp_rerr_, d_nv_, imm_nv_, _, hj1_, hlp_rerr_, hlp_ne_, _, hmov_, _, hjmp_, _, _, _, _⟩ :=
                        MacroWindow.resolver_tramp_spec (by rwa [hfg_j] at hshape_) hlp_ hbelow_
                      have hp5 : (R.T.st (j + 5)).m.pc = lp_rerr_.val + 2 := by
                        have h4_ := (hops_q (j + 4) (by omega) (by omega)).2
                        have h3_ := (hops_q (j + 3) (by omega) (by omega)).2
                        have h3o : opOf P (R.T.st (j + 3)) = some (.Label l_rerr) := by
                          rcases h3_ with ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨_, h3o⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
                          all_goals (first | exact h3o | omega)
                        have h4o : opOf P (R.T.st (j + 4)) = some (.MovRI d_nv imm_nv) := by
                          rcases h4_ with ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨_, h4o, _⟩ | ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
                          · omega
                          · omega
                          · omega
                          · exact h4o
                          · omega
                          · omega
                          · omega
                          · omega
                        have hstep4 := R.T.step (j + 4) (hin'.le (by omega))
                        have hf4 : (R.T.st (j + 4)).func = g := (hops_q (j + 4) (by omega) (by omega)).1.trans hfg_j
                        have hmov4 : P.prog.opAt (R.T.st (j + 4)).func (R.T.st (j + 4)).m.pc = some (.MovRI d_nv imm_nv) := h4o
                        have e5 := MacroWindow.local_step_movRI (by rw [hf4]; exact F.table.code) hmov4 hstep4
                        have hstep3 := R.T.step (j + 3) (hin'.le (by omega))
                        have hf3 : (R.T.st (j + 3)).func = g := (hops_q (j + 3) (by omega) (by omega)).1.trans hfg_j
                        have e4 := MacroWindow.local_step_label (by rw [hf3]; exact F.table.code) h3o hstep3
                        have hp3 : (R.T.st (j + 3)).m.pc = lp_rerr_.val := by
                          have h3l : (P.W g).mf.ops.val[(R.T.st (j + 3)).m.pc]? = some (.Label l_rerr) := by
                            simpa [opOf, MachEv.Prog.opAt, hf3, F.table.code] using h3o
                          have hlp_eq : l_rerr = l_rerr_ := by
                            have h2_ := (hops_q (j + 2) (by omega) (by omega)).2
                            have h2o : opOf P (R.T.st (j + 2)) = some (.Jcc .Eq l_rerr) := by
                              rcases h2_ with ⟨he, _, _⟩ | ⟨_, h2o, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
                              · omega
                              · exact h2o
                              · omega
                              · omega
                              · omega
                              · omega
                              · omega
                              · omega
                            have hf2 : (R.T.st (j + 2)).func = g := (hops_q (j + 2) (by omega) (by omega)).1.trans hfg_j
                            have h2l : (P.W g).mf.ops.val[(R.T.st (j + 2)).m.pc]? = some (.Jcc .Eq l_rerr) := by
                              simpa [opOf, MachEv.Prog.opAt, hf2, F.table.code] using h2o
                            have ⟨_, hres1_j⟩ := BeamcProofs.Sim.F0.step_call' (c := .rt .ApplyMfa) (by rw [hst_i]; exact hcalS)
                              (R.T.step j (hin'.le (by omega)))
                            obtain ⟨hres1_j', -, -⟩ := hres1_j
                            rw [S.prod.next _ (by simp [ResolverCallee])] at hres1_j'
                            have hpc1_j : (R.T.st (j + 1)).m.pc = cl.pos.val + 1 := by
                              simpa [hst_i, MState.goto] using hres1_j'.1
                            have ho1_j : P.prog.opAt (R.T.st (j + 1)).func (R.T.st (j + 1)).m.pc =
                                some (.CmpRI (P.W g).p0.ri.cret 0#i32) := by
                              have h1' := (hops_q (j + 1) (by omega) (by omega)).2
                              rcases h1' with ⟨_, h1', _⟩ | ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ |
                                ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
                              · dsimp only [trajOf] at h1'; rwa [hfg_j] at h1'
                              all_goals omega
                            obtain ⟨-, e2_j⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1_j (R.T.step (j + 1) (hin'.le (by omega)))
                            have hpc2 : (R.T.st (j + 2)).m.pc = cl.pos.val + 2 := by
                              rw [e2_j]; simp [MState.adv, MState.setFlags, hpc1_j]
                            rw [hpc2] at h2l
                            have hj1_eq : (P.W g).mf.ops.val[cl.pos.val + 2]? = some (.Jcc .Eq l_rerr_) := by
                              rw [show cl.pos.val = q_.val from by rw [← hq_, hst_i]; rfl]
                              exact hj1_
                            cases Option.some.inj (h2l.symm.trans hj1_eq)
                            rfl
                          obtain ⟨l', hl', heq⟩ := hlp_.2 l_rerr_.val lp_rerr_ hlp_rerr_ hlp_ne_
                          rcases heq with heq | hlast
                          · exact huniq_ l_rerr_ _ lp_rerr_.val (by rwa [hlp_eq] at h3l) (by rwa [UScalar.eq_of_val_eq heq] at hl')
                          · have := hbelow_ (R.T.st (j + 3)).m.pc l_rerr_ (by rwa [hlp_eq] at h3l)
                            have := hlp_.1
                            omega
                        rw [e5, e4]; simp only [MState.adv, MState.set, hp3]
                      have : p0 = lp_rerr_.val + 1 := by omega
                      rw [this, show (R.T.st (j + 5)).func = g from (hops_q (j + 5) (by omega) (by omega)).1.trans hfg_j, opP] at hcall0
                      rw [hmov_] at hcall0; cases hcall0
                  · obtain ⟨ops_j, hops_j, -, hrun_j⟩ := hrun j (by omega) (by omega)
                    have hop_j' : ops_j[(R.T.st j).m.pc]? = some (.CallRt .ApplyMfa n) := by
                      have : P.prog.opAt (R.T.st j).func (R.T.st j).m.pc = some (.CallRt .ApplyMfa n) := by
                        rw [hst_i, ft]; exact hopP
                      simpa [MachEv.Prog.opAt, hops_j] using this
                    exact (RtcallClause.propOp_notCall hrun_j hop_j').1 _ _ rfl
              · by_cases heq : i0 = j
                · subst i0
                  have hcal_j : P.tbl.calleeAt P.prog (R.T.st j).func (R.T.st j).m.pc = some (.rt .ApplyMfa) := by
                    rw [hst_i]; exact hcalS
                  cases Option.some.inj (hcal_j.symm.trans hcal0)
                  exact hnr0 (by simp [ResolverCallee])
                · by_cases hltj : j < i0
                  · have hcal_none := (MacroWindow.handler_state (τ := trajOf R) S.prod (hin'.le (by omega))
                      hltj (by omega : i0 < j + 9) atHR hzero_j).2.1
                    dsimp only [trajOf] at hcal_none
                    rw [hcal_none] at hcal0; cases hcal0
                  · obtain ⟨ops_j, hops_j, -, hrun_j⟩ := hrun j (by omega) (by omega)
                    have hop_j' : ops_j[(R.T.st j).m.pc]? = some (.CallRt .ApplyMfa n) := by
                      have : P.prog.opAt (R.T.st j).func (R.T.st j).m.pc = some (.CallRt .ApplyMfa n) := by
                        rw [hst_i, ft]; exact hopP
                      simpa [MachEv.Prog.opAt, hops_j] using this
                    exact (RtcallClause.propOp_notCall hrun_j hop_j').1 _ _ rfl
            · by_cases heq : i0 = j
              · subst i0; exact hnh0 atHR
              · by_cases hltj : j < i0
                · have hcal_none := (MacroWindow.handler_state (τ := trajOf R) S.prod (hin'.le (by omega))
                    hltj (by omega : i0 < j + 9) atHR hzero_j).2.1
                  dsimp only [trajOf] at hcal_none
                  obtain ⟨⟨c0, hcal0, -⟩, -⟩ := hres0
                  rw [hcal_none] at hcal0; cases hcal0
                · have hj_eq : j = i0 + 1 := by omega
                  obtain ⟨⟨c0, hcal0, hcr0⟩, q0, hq0, hshape0⟩ := hres0
                  have ⟨_, hr0⟩ := BeamcProofs.Sim.F0.step_call' hcal0 (R.T.step i0 (hin'.le (by omega)))
                  obtain ⟨hres_i0, -, -⟩ := hr0
                  rw [S.prod.next _ hcr0] at hres_i0
                  obtain ⟨hpc_j, hfn_j, -⟩ := hres_i0
                  have hcal_j : P.tbl.calleeAt P.prog (R.T.st i0).func (q0.val + 1) = some (.rt .ApplyMfa) := by
                    have h := hcalS
                    rw [← hst_i, hj_eq, hfn_j, hpc_j, hq0] at h
                    exact h
                  have ops_i0 : ∃ ops, P.prog.funcs[(R.T.st i0).func]? = some ops := by
                    cases hf' : P.prog.funcs[(R.T.st i0).func]? with
                    | some ops => exact ⟨ops, rfl⟩
                    | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal0
                  obtain ⟨ops0, hops0⟩ := ops_i0
                  have hmf0 := S.prod.ops _ _ hops0
                  rcases hshape0 with (hrC | hrH) | htail
                  · obtain ⟨_, _, hc1, -, -⟩ := MacroWindow.resolver_ops hrC
                    simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hops0, hmf0, hc1] at hcal_j
                  · exact hnh0 ⟨⟨c0, hcal0, hcr0⟩, q0, hq0, hrH⟩
                  · obtain ⟨_, _, hc1, -, -⟩ := MacroWindow.tail_ops htail
                    simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hops0, hmf0, hc1] at hcal_j
          exact PlainLand.noHandler_boundary S r hin' hB hnp_k' hg hfg_k' hinh
        · omega
    have hchk_raw := MacroWindow.handler_chk (τ := trajOf R) S.prod (by dsimp only [trajOf]; rw [← hkj6]; exact hin') atHR hzero_j
    obtain ⟨hpc6, hfn6, hfr6, hent6, hsp6, hlo6, hout6, hproc6, henv6, hmem6, hret6, hregs6⟩ := hchk_raw
    dsimp only [trajOf] at hpc6 hfn6 hfr6 hent6 hsp6 hlo6 hout6 hproc6 henv6 hmem6 hret6 hregs6
    have hstep_j := R.T.step j (hin'.le (by omega))
    obtain ⟨-, hres1⟩ := BeamcProofs.Sim.F0.step_call' (by rw [hst_i]; exact hcalS) hstep_j
    obtain ⟨hres1', -, hcb_j⟩ := hres1
    have cb_j1 := CallContract.rowSat_callBack sat_k next hereS.extra
    have hfn_j1 : (R.T.st (j + 1)).func = g := by
      rw [S.prod.next _ (by simp [ResolverCallee])] at hres1'
      exact hres1'.2.1.trans hfg_j
    have hfr_j1 : (R.T.st (j + 1)).frames.length = (R.T.st k.1).frames.length :=
      congrArg List.length cb_j1.frames
    have hland : Landed R g k k' := by
      have hstub_k' : ¬ InStub P R.T.st k'.1 := by
        rw [hkj6]
        rintro ⟨i_s, sb, hi_s, hat_s, hno_s⟩
        by_cases hlt_s : i_s < j
        · obtain ⟨op_j, ho_j, hl_j⟩ := r.stub j (hin'.le (by omega))
            ⟨i_s, sb, hlt_s, hat_s, fun m a b => hno_s m a (by omega)⟩
          have hop_j : opOf P (R.T.st j) = some (.CallRt .ApplyMfa n) := by
            rw [hst_i]; show P.prog.opAt (movePc (R.T.st k.1) cl.pos.val).func cl.pos.val = _; rw [ft]; exact hopP
          cases Option.some.inj (hop_j.symm.trans ho_j)
          rcases hl_j.2.2.2.2.2 .ApplyMfa n rfl with h | h <;> cases h
        · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hlt_s) with rfl | hgt_j
          · obtain ⟨_, l_s, hjo, -⟩ := hat_s
            have hop_j : opOf P (R.T.st j) = some (.CallRt .ApplyMfa n) := by
              rw [hst_i]; show P.prog.opAt (movePc (R.T.st k.1) cl.pos.val).func cl.pos.val = _; rw [ft]; exact hopP
            rw [hop_j] at hjo; cases hjo
          · obtain ⟨l_rerr, l_chk, h1l, d_nv, imm_nv, imm_chk, hrns, -, -, hops_q⟩ :=
              WholeStep.handler_ops_at S.prod (τ := trajOf R) (hin'.le (by omega)) hgt_j (by omega : i_s < j + 9) atHR hzero_j
            obtain ⟨hfi, hoi⟩ := hops_q i_s hgt_j (Nat.le_refl _)
            dsimp only [trajOf] at hfi hoi
            obtain ⟨c_s, l_s, hjo, hst_s⟩ := hat_s
            rcases hoi with ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ |
                ⟨_, ho, _⟩ | ⟨_, ho, _⟩
            · rw [ho] at hjo; cases hjo
            · rw [ho] at hjo
              have hl_eq := (beamc_core.mach.MachOp.Jcc.inj (Option.some.inj hjo)).2
              subst hl_eq
              change mach_verify.segprod.stub_at (P.W (R.T.st j).func).p0 (P.W (R.T.st j).func).mf l_rerr = ok none at hrns
              rw [hfi] at hst_s
              rw [hrns] at hst_s; cases Result.ok_injective hst_s
            · rw [ho] at hjo; cases hjo
            · rw [ho] at hjo; cases hjo
            · rw [ho] at hjo; cases hjo
            · rw [ho] at hjo; cases hjo
            · rw [ho] at hjo; cases hjo
            · omega
      have hprop_k' : ¬ Raising P R.T.st k'.1 := by
        rw [hkj6]
        obtain ⟨l_rerr, l_chk, h1l, d_nv, imm_nv, imm_chk, -, -, -, hops_q⟩ :=
          WholeStep.handler_ops_at S.prod (τ := trajOf R) (by rw [← hkj6]; exact hin') (by omega : j < j + 6) (by omega : j + 6 < j + 9) atHR hzero_j
        have ho6 : opOf P (R.T.st (j + 6)) = some (.Label l_chk) := by
          have := (hops_q (j + 6) (by omega) (Nat.le_refl _)).2
          rcases this with ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨_, ho⟩ |
              ⟨he, _, _⟩ | ⟨he, _, _⟩
          · omega
          · omega
          · omega
          · omega
          · omega
          · exact ho
          · omega
          · omega
        have ho5 : opOf P (R.T.st (j + 5)) = some (.Jmp l_chk) := by
          have := (hops_q (j + 5) (by omega) (by omega)).2
          rcases this with ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ | ⟨_, ho, _⟩ | ⟨he, _⟩ |
              ⟨he, _, _⟩ | ⟨he, _, _⟩
          · omega
          · omega
          · omega
          · omega
          · exact ho
          · omega
          · omega
          · omega
        rintro (hp' | (hf6 | ⟨m, hm, hfm | hrm⟩))
        · rcases hp' with ⟨i0, hi0, hstart, hrun⟩ | ⟨i0, hi0, hle, hres0, hnh0, -⟩
          · rcases hstart with (⟨l0, hjo0, -, hnhj0, -⟩ | ⟨l0, p0, sp0, hjp0, hpc0, hcall0⟩) |
              ⟨c0, hcal0, hnr0, -, -, -⟩
            · by_cases heq : i0 = j
              · subst i0
                have hop_j : opOf P (R.T.st j) = some (.CallRt .ApplyMfa n) := by
                  rw [hst_i]; show P.prog.opAt (movePc (R.T.st k.1) cl.pos.val).func cl.pos.val = _; rw [ft]; exact hopP
                rw [hop_j] at hjo0; cases hjo0
              · by_cases hj_lt : j < i0
                · have := (hops_q i0 hj_lt (by omega)).2
                  rcases this with ⟨rfl, ho, _⟩ | ⟨rfl, ho, _⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho, _⟩ | ⟨rfl, ho, _⟩ | ⟨rfl, ho⟩ |
                      ⟨rfl, ho, _⟩ | ⟨rfl, ho, _⟩
                  · dsimp only [trajOf] at ho; rw [ho] at hjo0; cases hjo0
                  · exfalso
                    have ⟨_, hres1_j⟩ := BeamcProofs.Sim.F0.step_call' (c := .rt .ApplyMfa) (by rw [hst_i]; exact hcalS)
                      (R.T.step j (hin'.le (by omega)))
                    obtain ⟨hres1_j', -, -⟩ := hres1_j
                    rw [S.prod.next _ (by simp [ResolverCallee])] at hres1_j'
                    have hpc1_j : (R.T.st (j + 1)).m.pc = cl.pos.val + 1 := by
                      simpa [hst_i, MState.goto] using hres1_j'.1
                    have ho1_j : P.prog.opAt (R.T.st (j + 1)).func (R.T.st (j + 1)).m.pc =
                        some (.CmpRI (P.W g).p0.ri.cret 0#i32) := by
                      have h1' := (hops_q (j + 1) (by omega) (by omega)).2
                      rcases h1' with ⟨_, h1', _⟩ | ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ |
                        ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
                      · dsimp only [trajOf] at h1'; rwa [hfg_j] at h1'
                      all_goals omega
                    obtain ⟨-, e2_j⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1_j (R.T.step (j + 1) (hin'.le (by omega)))
                    have hpc2 : (R.T.st (j + 2)).m.pc = cl.pos.val + 2 := by
                      rw [e2_j]; simp [MState.adv, MState.setFlags, hpc1_j]
                    have hf2 : (R.T.st (j + 2)).func = g :=
                      (hops_q (j + 2) (by omega) (by omega)).1.trans hfg_j
                    exact hnhj0 ⟨cl.pos, .rt .ApplyMfa, .inl hpc2, by rw [hf2]; exact hcal,
                      by simp [ResolverCallee], by rw [hf2]; exact hH⟩
                  · dsimp only [trajOf] at ho; rw [ho] at hjo0; cases hjo0
                  · dsimp only [trajOf] at ho; rw [ho] at hjo0; cases hjo0
                  · dsimp only [trajOf] at ho; rw [ho] at hjo0; cases hjo0
                  · dsimp only [trajOf] at ho; rw [ho] at hjo0; cases hjo0
                  · dsimp only [trajOf] at ho; rw [ho] at hjo0; cases hjo0
                  · omega
                · obtain ⟨ops_j, hops_j, -, hrun_j⟩ := hrun j (by omega) (by omega)
                  have hop_j' : ops_j[(R.T.st j).m.pc]? = some (.CallRt .ApplyMfa n) := by
                    have : P.prog.opAt (R.T.st j).func (R.T.st j).m.pc = some (.CallRt .ApplyMfa n) := by
                      rw [hst_i, ft]; exact hopP
                    simpa [MachEv.Prog.opAt, hops_j] using this
                  exact (RtcallClause.propOp_notCall hrun_j hop_j').1 _ _ rfl
            · by_cases heq : i0 = j
              · subst i0
                have hop_j : opOf P (R.T.st j) = some (.CallRt .ApplyMfa n) := by
                  rw [hst_i]; show P.prog.opAt (movePc (R.T.st k.1) cl.pos.val).func cl.pos.val = _; rw [ft]; exact hopP
                rw [hop_j] at hjp0; cases hjp0
              · by_cases hj_lt : j < i0
                · have := (hops_q i0 hj_lt (by omega)).2
                  rcases this with ⟨rfl, ho, _⟩ | ⟨rfl, ho, _⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho, _⟩ | ⟨rfl, ho, _⟩ | ⟨rfl, ho⟩ |
                      ⟨rfl, ho, _⟩ | ⟨rfl, ho, _⟩
                  · dsimp only [trajOf] at ho; rw [ho] at hjp0; cases hjp0
                  · dsimp only [trajOf] at ho; rw [ho] at hjp0; cases hjp0
                  · dsimp only [trajOf] at ho; rw [ho] at hjp0; cases hjp0
                  · dsimp only [trajOf] at ho; rw [ho] at hjp0; cases hjp0
                  · exfalso
                    obtain ⟨⟨c_, hcal_, hcr_⟩, q_, hq_, hshape_⟩ := atHR
                    have ⟨hlp_, hbelow_, huniq_, _⟩ := S.prod.tramp g _ F.table.code
                    obtain ⟨_, l_rerr_, _, _, lp_rerr_, d_nv_, imm_nv_, _, hj1_, hlp_rerr_, hlp_ne_, _, hmov_, _, _, _, _, _, _⟩ :=
                      MacroWindow.resolver_tramp_spec (by rwa [hfg_j] at hshape_) hlp_ hbelow_
                    have hp5 : (R.T.st (j + 5)).m.pc = lp_rerr_.val + 2 := by
                      have h4_ := (hops_q (j + 4) (by omega) (by omega)).2
                      have h3_ := (hops_q (j + 3) (by omega) (by omega)).2
                      have h3o : opOf P (R.T.st (j + 3)) = some (.Label l_rerr) := by
                        rcases h3_ with ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨_, h3o⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
                        all_goals (first | exact h3o | omega)
                      have h4o : opOf P (R.T.st (j + 4)) = some (.MovRI d_nv imm_nv) := by
                        rcases h4_ with ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨_, h4o, _⟩ | ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
                        all_goals (first | exact h4o | omega)
                      have hf4 : (R.T.st (j + 4)).func = g := (hops_q (j + 4) (by omega) (by omega)).1.trans hfg_j
                      have e5 := MacroWindow.local_step_movRI (by rw [hf4]; exact F.table.code) h4o (R.T.step (j + 4) (hin'.le (by omega)))
                      have hf3 : (R.T.st (j + 3)).func = g := (hops_q (j + 3) (by omega) (by omega)).1.trans hfg_j
                      have e4 := MacroWindow.local_step_label (by rw [hf3]; exact F.table.code) h3o (R.T.step (j + 3) (hin'.le (by omega)))
                      have hp3 : (R.T.st (j + 3)).m.pc = lp_rerr_.val := by
                        have h3l : (P.W g).mf.ops.val[(R.T.st (j + 3)).m.pc]? = some (.Label l_rerr) := by
                          simpa [opOf, MachEv.Prog.opAt, hf3, F.table.code] using h3o
                        have hlp_eq : l_rerr = l_rerr_ := by
                          have h2_ := (hops_q (j + 2) (by omega) (by omega)).2
                          have h2o : opOf P (R.T.st (j + 2)) = some (.Jcc .Eq l_rerr) := by
                            rcases h2_ with ⟨he, _, _⟩ | ⟨_, h2o, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
                            all_goals (first | exact h2o | omega)
                          have hf2 : (R.T.st (j + 2)).func = g := (hops_q (j + 2) (by omega) (by omega)).1.trans hfg_j
                          have h2l : (P.W g).mf.ops.val[(R.T.st (j + 2)).m.pc]? = some (.Jcc .Eq l_rerr) := by
                            simpa [opOf, MachEv.Prog.opAt, hf2, F.table.code] using h2o
                          have ⟨_, hres1_j⟩ := BeamcProofs.Sim.F0.step_call' (c := .rt .ApplyMfa) (by rw [hst_i]; exact hcalS)
                            (R.T.step j (hin'.le (by omega)))
                          obtain ⟨hres1_j', -, -⟩ := hres1_j
                          rw [S.prod.next _ (by simp [ResolverCallee])] at hres1_j'
                          have hpc1_j : (R.T.st (j + 1)).m.pc = cl.pos.val + 1 := by
                            simpa [hst_i, MState.goto] using hres1_j'.1
                          have ho1_j : P.prog.opAt (R.T.st (j + 1)).func (R.T.st (j + 1)).m.pc =
                              some (.CmpRI (P.W g).p0.ri.cret 0#i32) := by
                            have h1' := (hops_q (j + 1) (by omega) (by omega)).2
                            rcases h1' with ⟨_, h1', _⟩ | ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ |
                              ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
                            · dsimp only [trajOf] at h1'; rwa [hfg_j] at h1'
                            all_goals omega
                          obtain ⟨-, e2_j⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1_j (R.T.step (j + 1) (hin'.le (by omega)))
                          have hpc2 : (R.T.st (j + 2)).m.pc = cl.pos.val + 2 := by
                            rw [e2_j]; simp [MState.adv, MState.setFlags, hpc1_j]
                          rw [hpc2] at h2l
                          have hj1_eq : (P.W g).mf.ops.val[cl.pos.val + 2]? = some (.Jcc .Eq l_rerr_) := by
                            rw [show cl.pos.val = q_.val from by rw [← hq_, hst_i]; rfl]
                            exact hj1_
                          cases Option.some.inj (h2l.symm.trans hj1_eq)
                          rfl
                        obtain ⟨l', hl', heq⟩ := hlp_.2 l_rerr_.val lp_rerr_ hlp_rerr_ hlp_ne_
                        rcases heq with heq | hlast
                        · exact huniq_ l_rerr_ _ lp_rerr_.val (by rwa [hlp_eq] at h3l) (by rwa [UScalar.eq_of_val_eq heq] at hl')
                        · have := hbelow_ (R.T.st (j + 3)).m.pc l_rerr_ (by rwa [hlp_eq] at h3l)
                          have := hlp_.1; omega
                      rw [e5, e4]; simp only [MState.adv, MState.set, hp3]
                    have : p0 = lp_rerr_.val + 1 := by omega
                    rw [this, show (R.T.st (j + 5)).func = g from (hops_q (j + 5) (by omega) (by omega)).1.trans hfg_j, opP] at hcall0
                    rw [hmov_] at hcall0; cases hcall0
                  · dsimp only [trajOf] at ho; rw [ho] at hjp0; cases hjp0
                  · dsimp only [trajOf] at ho; rw [ho] at hjp0; cases hjp0
                  · omega
                · obtain ⟨ops_j, hops_j, -, hrun_j⟩ := hrun j (by omega) (by omega)
                  have hop_j' : ops_j[(R.T.st j).m.pc]? = some (.CallRt .ApplyMfa n) := by
                    have : P.prog.opAt (R.T.st j).func (R.T.st j).m.pc = some (.CallRt .ApplyMfa n) := by
                      rw [hst_i, ft]; exact hopP
                    simpa [MachEv.Prog.opAt, hops_j] using this
                  exact (RtcallClause.propOp_notCall hrun_j hop_j').1 _ _ rfl
            · by_cases heq : i0 = j
              · subst i0
                have hcal_j : P.tbl.calleeAt P.prog (R.T.st j).func (R.T.st j).m.pc = some (.rt .ApplyMfa) := by
                  rw [hst_i]; exact hcalS
                cases Option.some.inj (hcal_j.symm.trans hcal0)
                exact hnr0 (by simp [ResolverCallee])
              · by_cases hltj : j < i0
                · have hcal_none := (MacroWindow.handler_state (τ := trajOf R) S.prod (hin'.le (by omega))
                    hltj (by omega : i0 < j + 9) atHR hzero_j).2.1
                  dsimp only [trajOf] at hcal_none
                  rw [hcal_none] at hcal0; cases hcal0
                · obtain ⟨ops_j, hops_j, -, hrun_j⟩ := hrun j (by omega) (by omega)
                  have hop_j' : ops_j[(R.T.st j).m.pc]? = some (.CallRt .ApplyMfa n) := by
                    have : P.prog.opAt (R.T.st j).func (R.T.st j).m.pc = some (.CallRt .ApplyMfa n) := by
                      rw [hst_i, ft]; exact hopP
                    simpa [MachEv.Prog.opAt, hops_j] using this
                  exact (RtcallClause.propOp_notCall hrun_j hop_j').1 _ _ rfl
          · by_cases heq : i0 = j
            · subst i0; exact hnh0 atHR
            · by_cases hltj : j < i0
              · have hcal_none := (MacroWindow.handler_state (τ := trajOf R) S.prod (hin'.le (by omega))
                  hltj (by omega : i0 < j + 9) atHR hzero_j).2.1
                dsimp only [trajOf] at hcal_none
                obtain ⟨⟨c0, hcal0, -⟩, -⟩ := hres0
                rw [hcal_none] at hcal0; cases hcal0
              · omega
        · obtain ⟨_, h6⟩ := hf6; simp [MachEv.AbiTable.calleeAt, show P.prog.opAt (R.T.st (j + 6)).func (R.T.st (j + 6)).m.pc = some (.Label l_chk) from ho6] at h6
        · obtain rfl : m = j + 5 := by omega
          obtain ⟨_, h5⟩ := hfm; simp [MachEv.AbiTable.calleeAt, show P.prog.opAt (R.T.st (j + 5)).func (R.T.st (j + 5)).m.pc = some (.Jmp l_chk) from ho5] at h5
        · obtain rfl : m = j + 5 := by omega
          obtain ⟨_, h5⟩ := hrm; simp [MachEv.AbiTable.calleeAt, show P.prog.opAt (R.T.st (j + 5)).func (R.T.st (j + 5)).m.pc = some (.Jmp l_chk) from ho5] at h5
      refine ⟨hstub_k', ?_, ?_, hprop_k', ?_, ?_⟩
      · rw [hkj6]; exact hfn6.trans hfn_j1
      · rw [hkj6]; exact (congrArg List.length hfr6).trans hfr_j1
      · rw [hkj6]
        exact fun ⟨i0, hi0, hlt0, hres0, _⟩ => by
          by_cases hle0 : i0 ≤ j
          · omega
          · have hs0 := (MacroWindow.handler_state (τ := trajOf R) S.prod (hin'.le (by omega))
              (by omega : j < i0) (by omega : i0 < j + 9) atHR hzero_j).2.1
            dsimp only [trajOf] at hs0
            obtain ⟨⟨⟨c0, hcal0, -⟩, -⟩, -⟩ := hres0
            rw [hs0] at hcal0; cases hcal0
      · rw [hkj6]
        exact fun ⟨i0, hi0, hlt0, hHR0, _⟩ => by
          by_cases hle0 : i0 ≤ j
          · omega
          · have hs0 := (MacroWindow.handler_state (τ := trajOf R) S.prod (hin'.le (by omega))
              (by omega : j < i0) (by omega : i0 < j + 9) atHR hzero_j).2.1
            dsimp only [trajOf] at hs0
            obtain ⟨⟨c0, hcal0, -⟩, -⟩ := hHR0
            rw [hs0] at hcal0; cases hcal0
    have hret_nv : (R.T.st k'.1).m.regs P.arch.retReg = MachEv.theNonValue := by
      rw [hkj6]
      exact hret6
    have hpc_k' : (R.T.st k'.1).m.pc = cl.pos.val + 4 := by
      rw [hkj6, hpc6, hst_i]; rfl
    have hsilent_kj : ∀ m, k.1 ≤ m → m < j → P.tbl.calleeAt P.prog (R.T.st m).func (R.T.st m).m.pc = none := by
      obtain ⟨d0, ab0⟩ := A.absorb F.table
      have CL := cutLabels_of (S.facts g hg) F.entry
      have hstop : ¬ ∀ m, k.1 ≤ m → m < k'.1 → BranchHopOf.Passed P R.T.st m :=
        fun h => BranchHopOf.notB_of_passed br hlt h hB
      have hout := br.out fk F.table.code ab0 (by rw [hcop]; nofun)
      obtain ⟨i0, hki0, hi0k', -, hsi0, -, hpass0⟩ :=
        BranchHopOf.reach_call (τ := trajOf R) r.frames r.pc S.thunk F.table CL (Nat.le_of_lt hlt) hin'
          hstop br fk ab0 (by rw [hcop]; nofun) hout
      have heq_ij : i0 = j := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
        · have atHR0 : AtHandlerResolver P (R.T.st i0) := by
            dsimp only [trajOf] at hsi0; rw [hsi0, ← hst_i]; exact atHR
          have atR0 : AtResolver P (R.T.st i0) := by
            dsimp only [trajOf] at hsi0; rw [hsi0, ← hst_i]; exact atR
          by_cases hz0 : (R.T.st (i0 + 1)).m.regs P.arch.retReg = 0
          · exact nB (i0 + 6) (by omega) (by rw [hkj6]; omega) (MacroBounds.b_of_handlerChk atHR0 hz0)
          · exact nB (i0 + 4) (by omega) (by rw [hkj6]; omega)
              (.inr (.inr (.inl ⟨i0, ⟨atR0, hz0⟩, .inl rfl⟩)))
        · have hnone := (MacroWindow.handler_state (τ := trajOf R) S.prod (hin'.le (by omega))
            hgt' (by omega : i0 < j + 9) atHR hzero_j).2.1
          dsimp only [trajOf] at hnone hsi0
          rw [hsi0] at hnone
          rw [hcalS] at hnone; cases hnone
      subst heq_ij
      intro m h1 h2
      exact (hpass0 m h1 h2).call
    have hev_eq : ev = R.T.ev j := by
      rcases id hop with ⟨h, -⟩ | ⟨-, -, -, -, -, -, h⟩
      · exact absurd he (Nat.ne_of_lt h)
      · rw [h]
        exact evs_at R.T hkj (by rw [hkj6]; omega) hin' hsilent_kj
          (fun m h1 h2 => (MacroWindow.handler_state (τ := trajOf R) S.prod (hin'.le (by omega))
            h1 (by omega : m < j + 9) atHR hzero_j).2.1)
    refine .returned hland (homeCsr P.arch P.prog (movePc (R.T.st k'.1) (cl.pos.val + 1)))
      (runs_core (ret := (R.T.st k'.1).m.regs P.arch.retReg) R0 S hg hI H
        (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩) run stop
        (Or.inl ⟨h_nt, ⟨trs, hs1, her'.trans (congrArg eraseInternalEvents hev_eq.symm)⟩, ?_⟩)
        (fun R' st2 res held hreg =>
          .inl ⟨.inr (BeamcProofs.CertCheck.BifReturn.callRaised_callBif rs hret_nv held), hreg⟩) ?_)
      (fun _ => by
        have h_j1 : EntryCsr P abiReal (homeCsr P.arch P.prog (R.T.st (j + 1))) ks (R.T.st (j + 1)) :=
          GcRun.entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcalS next sat_k homes
            (fun h => by rw [coll] at h; cases h) stack.2.1 csrs
        have h_hc : ∀ r ∈ P.arch.csrs,
            homeCsr P.arch P.prog (movePc (R.T.st k'.1) (cl.pos.val + 1)) r =
            homeCsr P.arch P.prog (R.T.st (j + 1)) r := by
          intro r hr
          unfold Callee.homeCsr
          rw [hkj6]
          have hfl_eq : MachEv.frameLoc P.arch P.prog (movePc (R.T.st (j + 6)) (cl.pos.val + 1)) 0 0 (.reg r) =
              MachEv.frameLoc P.arch P.prog (R.T.st (j + 1)) 0 0 (.reg r) := by
            simp only [MachEv.frameLoc, MachEv.youngerFrames, movePc, MState.goto, hfr6, hfn6, hent6,
              show (R.T.st (j + 6)).m.regs P.arch.spReg = (R.T.st (j + 1)).m.regs P.arch.spReg from
                hregs6 _ (by rw [x86]; decide)]
          rw [hfl_eq]
          cases hfl : MachEv.frameLoc P.arch P.prog (R.T.st (j + 1)) 0 0 (.reg r) with
          | reg r0 =>
            simp only [MachEv.State.read, movePc, MState.goto]
            simp only [MachEv.frameLoc] at hfl
            have hne : r0 ≠ P.arch.retReg := by
              split at hfl
              · cases hfl
              · cases hfl; intro he; rw [he, x86] at hr; simp [MachEv.Arch.x86] at hr
            exact hregs6 r0 hne
          | slot b =>
            simp only [MachEv.State.read, movePc, MState.goto, hmem6]
        rw [hkj6]
        cases ks with
        | nil => trivial
        | cons K0 ks0 =>
          obtain ⟨h1, h2⟩ := h_j1
          have hview : MachEv.heapView P.arch P.prog (R.T.st (j + 6)) =
              MachEv.heapView P.arch P.prog (R.T.st (j + 1)) :=
            MachEv.heapView_congr hmem6 hproc6 (hregs6 _ (by rw [x86]; decide))
          refine ⟨⟨fun r hr => by
            have := h_hc r hr
            rw [hkj6] at this
            rw [this]; exact h1.keep r hr, ?_, ?_⟩, h2⟩
          · intro i0 r0 v0 hi0 hr0 hrow0 hloc0 hv0
            rw [hview]
            have := h_hc r0 hr0
            rw [hkj6] at this
            rw [this]
            exact h1.root i0 r0 v0 hi0 hr0 hrow0 hloc0 hv0
          · refine h1.move.congr fun i0 x0 hi0 hrow0 => ?_
            cases hloc : Callee.lvlLoc P.arch P.prog K0.call 0 i0 x0 with
            | reg r =>
              simp only [entryWord]
              obtain rfl := Callee.lvlLoc_reg hloc
              have := h_hc r (Callee.regRoot_csr S.ret.fc hrow0)
              rw [hkj6] at this
              exact this
            | slot a => simp only [entryWord, hmem6])
    · obtain ⟨⟨run_s, npend_s⟩, sk_s, ahead_s, rc_s, nh_s, hd_s⟩ := stack
      obtain ⟨e_c, hc_eq⟩ := hcaught'
      have ahead_j1 : Ahead P.runtime P.arch P.prog σs (movePc (R.T.st k.1) cl.pos.val) := AheadStay.ahead_move rfl ahead_s
      have np_j1 : (movePc (R.T.st k.1) cl.pos.val).proc.pendingExit = none := npend_s
      have fr_k' : (R.T.st k'.1).frames = (R.T.st k.1).frames := by
        rw [hkj6, hfr6]; exact cb_j1.frames
      have fn_k' : (R.T.st k'.1).func = (R.T.st k.1).func := hland.func.trans fk.symm
      have hrun_k' : (R.T.st k'.1).outcome = .running := by
        rw [hkj6, hout6]; exact cb_j1.running
      have hproc_k' : (R.T.st k'.1).proc = (R.T.st (j + 1)).proc := by rw [hkj6, hproc6]
      have hview_k' : MachEv.heapView P.arch P.prog (R.T.st k'.1) = MachEv.heapView P.arch P.prog (R.T.st (j + 1)) := by
        rw [hkj6]; exact MachEv.heapView_congr hmem6 hproc6 (hregs6 _ (by rw [x86]; decide))
      have hgains : BeamcProofs.CertCheck.CaughtPos.Gains P.code (some e_c) σ1 σ' := fun h' e' he' => by
        rw [hc_eq] at he'
        cases Option.some.inj he'
        refine .inr ⟨rfl, ?_⟩
        have hlp_t := BeamcProofs.CertCheck.CaughtPos.landPos_of_target F.edge.rows het
        have hcode_eq : (P.X g).code = P.code := (S.shared g hg).2.2.2.2.1
        rw [← hcode_eq]
        have hmod : σ'.frame.point.modAtom = (P.X g).m := by
          rw [show σ'.frame.point.modAtom = σ'.currentModule from by
            have := hmd'; rfl]
          exact hmd'.trans X.md
        have hpt_eq : σ'.frame.point = ⟨(P.X g).m, xt.pc⟩ := by
          cases hpt : σ'.frame.point with
          | mk m_p pc_p =>
            rw [hpt] at hmod hpc'
            exact congrArg₂ _ hmod hpc'
        rw [hpt_eq]
        exact hlp_t
      have hexc_k' : MachEv.ExcOf P.arch abiReal P.prog (R.T.st k'.1) e_c ∧ e_c.stacktrace = .nil := by
        obtain ⟨hex1, htn⟩ := hexc_j1 e_c hc_eq
        exact ⟨by rw [hkj6]; exact (CutUnwind.excOf_congr hmem6 (hregs6 _ (by rw [x86]; decide)) hproc6).mpr hex1, htn⟩
      refine ⟨⟨hrun_k', ?_⟩, ?_, ?_, ?_, ?_,
        BeamcProofs.CertCheck.CaughtPos.Held.gains free (hd_s.clear.of_eq (hst'.trans pk.stack)) hgains
          (fun e' he' => by cases Option.some.inj he'; exact hexc_k')⟩
      · rw [hproc_k']; exact S.keep _ _ _ _ sat_k (by rw [Ks.terms]; nofun) np_j1
      · have hfr_k' : (R.T.st k'.1).frames = (movePc (R.T.st k.1) cl.pos.val).frames := fr_k'
        have hregs_cb : ∀ r, r ≠ P.arch.retReg → (R.T.st (j + 6)).m.regs r = (R.T.st (j + 1)).m.regs r := hregs6
        have hsp6' : (R.T.st (j + 6)).m.regs P.arch.spReg = (R.T.st (j + 1)).m.regs P.arch.spReg :=
          hregs_cb _ (by rw [x86]; decide)
        have hctx6' : (R.T.st (j + 6)).m.regs P.arch.ctxReg = (R.T.st (j + 1)).m.regs P.arch.ctxReg :=
          hregs_cb _ (by rw [x86]; decide)
        have hview6 : MachEv.heapView P.arch P.prog (R.T.st (j + 6)) = MachEv.heapView P.arch P.prog (R.T.st (j + 1)) :=
          MachEv.heapView_congr hmem6 hproc6 (hregs_cb _ (by rw [x86]; decide))
        have hview6_m : MachEv.heapView P.arch P.prog (movePc (R.T.st (j + 6)) (cl.pos.val + 1)) =
            MachEv.heapView P.arch P.prog (R.T.st (j + 1)) := hview6
        have hread6 : ∀ l ∈ MachEv.machRoots P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val)
            ((movePc (R.T.st k.1) cl.pos.val).m.pc + 1)
            ((P.tbl.row (.rt .ApplyMfa)).liveX (movePc (R.T.st k.1) cl.pos.val).m)
            (P.tbl.row (.rt .ApplyMfa)).ctxWrites,
            (movePc (R.T.st (j + 6)) (cl.pos.val + 1)).read l = (R.T.st (j + 1)).read l := by
          intro l hl
          cases l with
          | slot b => simp only [MachEv.State.read, movePc, MState.goto, hmem6]
          | reg r' =>
            simp only [MachEv.State.read, movePc, MState.goto]
            have hl0 : MachEv.Loc.reg r' ∈ MachEv.machRoots P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val)
                ((movePc (R.T.st k.1) cl.pos.val).m.pc + 1) 0 (fun _ => true) := by
              unfold MachEv.machRoots at hl ⊢
              simp only [List.mem_append, List.mem_map, List.mem_filter, Bool.not_true, and_false,
                exists_false, or_false] at hl ⊢
              rcases hl with ((h1 | h2) | ⟨a, _, ha⟩) | ⟨a, _, ha⟩
              · exact Or.inl (Or.inl (Or.inl h1))
              · exact Or.inl (Or.inl (Or.inr h2))
              · exact nomatch ha
              · exact nomatch ha
            have hcsr : r' ∈ P.arch.csrs := ResolverBack.roots_reg S.ret.fc hl0
            exact hregs_cb r' (fun he => by rw [he, x86] at hcsr; simp [MachEv.Arch.x86] at hcsr)
        have cbV6 : CallContract.CallBack P.arch abiReal P.prog
            (P.tbl.row (.rt .ApplyMfa)) (movePc (R.T.st k.1) cl.pos.val) (movePc (R.T.st k'.1) (cl.pos.val + 1)) := by
          refine ⟨rfl, hland.func.trans fk.symm, by rw [hkj6, hfr6]; exact cb_j1.frames,
            by rw [hkj6, hout6]; exact cb_j1.running,
            by rw [hkj6]; show (R.T.st (j + 6)).m.regs _ = _; rw [hsp6']; exact cb_j1.sp,
            by rw [hkj6]; show (R.T.st (j + 6)).m.regs _ = _; rw [hctx6']; exact cb_j1.ctx,
            by rw [hkj6, hproc6]; exact cb_j1.ctxAddr,
            fun he' => by rw [hkj6, hent6]; exact cb_j1.entered he',
            fun f hcr hcw => by
              have h := cb_j1.ctxw f hcr hcw
              rw [hkj6]; simpa only [ctxWord, hproc6, hmem6, movePc, MState.goto] using h,
            fun a hst' ha8 => by
              have h := cb_j1.stack a hst' ha8
              rw [hkj6]; simpa only [hmem6, movePc, MState.goto] using h,
            ?_, ?_⟩
          · have h := cb_j1.heap
            simp only [coll, ite_true] at h ⊢
            refine ⟨?_, ?_⟩
            · rw [hkj6]
              refine ⟨fun l hl v hv => ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hread6 l hl, hview6_m]; exact h.1.1 l hl v hv
              · rw [hview6_m]; simpa only [movePc, MState.goto, hproc6] using h.1.2.1
              · rw [hview6_m]; simpa only [movePc, MState.goto, hproc6] using h.1.2.2.1
              · rw [hview6_m]; simpa only [movePc, MState.goto, hproc6] using h.1.2.2.2.1
              · rw [hview6_m]; simpa only [movePc, MState.goto, hproc6] using h.1.2.2.2.2.1
              · intro k' hk' v hv
                rw [hview6_m]
                simpa only [MachEv.xExtraWord, ctxWord, hctx6', movePc, MState.goto, hmem6, hproc6] using
                  h.1.2.2.2.2.2 k' hk' v hv
            · intro r' hr' hnr'
              rw [hkj6]; show (R.T.st (j + 6)).m.regs r' = _
              rw [hregs_cb r' (fun he => by rw [he, x86] at hr'; simp [MachEv.Arch.x86] at hr')]
              exact h.2 r' hr' hnr'
          · intro _
            obtain ⟨g', hg_imm, hg_mv⟩ := cb_j1.move coll
            exact ⟨g', hg_imm, fun l hl hrep => by rw [hkj6, hread6 l hl]; exact hg_mv l hl hrep⟩
        have lims_k' := BarTgtRun.stack_between (R := R) (show j ≤ k'.1 by omega) hin'
        rw [hst_i] at lims_k'
        have le_k' : (lim (R.T.st k'.1)).toNat ≤ (lim (movePc (R.T.st k.1) cl.pos.val)).toNat := by
          have hlim_eq : lim (R.T.st k'.1) = lim (R.T.st (j + 1)) := by
            unfold lim ctxWord
            rw [hkj6, hproc6, hmem6]
          rw [hlim_eq]
          have sat_k' := sat_k
          rw [x86] at sat_k'
          exact KeptStep.lim_row (limFacts_of S) sat_k'
        have here_k' := here k'.1 hin' hrun_k'
        have sl_k' : CallContract.StackLim abiReal (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1) :=
          KeptStep.stackLim_of lims_k'.2 here_k'.probe le_k'
        have upS : dep (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc = true := by
          rw [ft]
          obtain ⟨hcmp_, l_rerr_, l_chk_, h1_, hlr_, hlc_, hh1_, hj1_, ⟨sp_, hci_⟩, -⟩ :=
            BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec_tramp hH
          have h3 : dep g (cl.pos.val + 3) = true := cs.run.depth.callInd g _ _ _ ((opP _).trans hci_)
          have h2 : dep g (cl.pos.val + 3) = dep g (cl.pos.val + 2) :=
            cs.run.depth.next g _ _ ((opP _).trans hj1_) (by simp [Top.DepthKeeping])
          have h1 : dep g (cl.pos.val + 2) = dep g (cl.pos.val + 1) :=
            cs.run.depth.next g _ _ ((opP _).trans hcmp_) (by simp [Top.DepthKeeping])
          exact cs.run.callRt g _ _ _ hopP (cs.run.up _ _ (h1.symm.trans (h2.symm.trans h3)))
        have siteS : SiteOk P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val) := by
          have h1 := hereS.probe.window cs.probe
          have h2 := RunFrames.entrySlot_up (prog := P.prog) upS
          rw [x86]
          exact ⟨RunSites.chainUp_of_run cs.run hereS.frames upS, RunSites.frameUp_of_run hereS.frames upS,
            hereS.heap.sep, by omega⟩
        have hke_fn : ∀ a, SiteOk P.arch abiReal P.prog a →
            Kept P.arch abiReal P.prog a (R.T.st k.1) →
            Kept P.arch abiReal P.prog a (R.T.st k'.1) := fun a sa ka => by
          have fc86 := S.ret.fc
          have siteS' := siteS
          have cbV6' := cbV6
          have sl' := sl_k'
          have lims' := lims_k'
          have ka' : Kept P.arch abiReal P.prog a (movePc (R.T.st k.1) cl.pos.val) :=
            AheadStay.kept_move ka
          rw [x86] at fc86 siteS' cbV6' sa ka' ⊢
          have hk := (CalleeRun.kept_call_site coll ((tblFacts_of S).noSlots _) saveLayout_x86 fc86 sa ka'
            (RunSites.atCall_of_run hereS.frames upS ka'.frames ka'.lims.1) siteS' cbV6' sl' lims').1
          exact ⟨hk.frames, hk.ctx, hk.ctxAddr, hk.stack, hk.roots, hk.procs, hk.slim, hk.lims⟩
        exact CalleeRun.stackK_keep sk_s (hst'.trans pk.stack) fr_k' hke_fn
      · have a1 : Ahead P.runtime P.arch P.prog σ' (R.T.st (j + 1)) := by
          obtain ⟨thunkOf, unpack', exportOf', htbl⟩ := S.tbl
          exact Ahead.row (signals := P.tbl.signals) (fun h => by rw [htbl] at h; exact h) ahead_j1 sat_k
            (by rw [Ks.terms]; rfl) (fun _ => hereS.extra) np_j1 fun w₂ h =>
              heff w₂ (by rw [Ks.terms] at h; exact h)
        exact a1.keep rfl rfl rfl (by rw [hproc_k']) (by rw [hproc_k']) (by rw [hproc_k'])
          (by rw [hview_k']; exact BeamcProofs.CertCheck.CutWalk.viewLe_refl _)
      · rw [fn_k']; exact rc_s
      · exact (nh_s.keep pk.handlers pk.stack).keep (fun _ => hhd') hst'
    · intro pi0' ci0' ar0' w0' t0' y0' psT' ps'' lits' ar' ar2' st' st2' cur' cur2' step' op0' imm0' args0' H0
      obtain ⟨a0, _, immB, xs0, ro0, _, _, _, _, _, _, _, ha0, BS0, -, -, -, -, -, resTy, -⟩ :=
        apply_pair R0 S hg G H0 hcop al8 hnc
      have hs0 := H0.hs
      have I0 := F.table.inv ci0' hs0
      have hy0 := BeamcProofs.RouteB.Checker.Walk.iter_running H0.iter
      obtain ⟨_, _, _, -, -, -, -, -, -, tpc0⟩ := id H0.body
      obtain ⟨hka0, -⟩ := id BS0
      obtain ⟨a', ha', hn'⟩ := BeamcProofs.CertCheck.OpenTgt.event_next H0.iter H0.event (.inl ⟨_, _, _, _, rfl⟩)
      obtain rfl : a0 = a' := Option.some.inj (ha0.symm.trans ha')
      obtain ⟨a2, sT0⟩ := stepTo_of H0.iter H0.event (.inl ⟨_, _, _, _, rfl⟩)
        (by rw [hn']; exact bar_lt H0.run hs0 H0.tgt hy0 ha0 hka0 I0.cap) H0.call
      have cbV := CallContract.rowSat_callBack sat_k next hereS.extra
      have hregs_cb : ∀ r, r ≠ P.arch.retReg → (R.T.st (j + 6)).m.regs r = (R.T.st (j + 1)).m.regs r := hregs6
      have hsp6' : (R.T.st (j + 6)).m.regs P.arch.spReg = (R.T.st (j + 1)).m.regs P.arch.spReg :=
        hregs_cb _ (by rw [x86]; decide)
      have hctx6' : (R.T.st (j + 6)).m.regs P.arch.ctxReg = (R.T.st (j + 1)).m.regs P.arch.ctxReg :=
        hregs_cb _ (by rw [x86]; decide)
      have hview6 : MachEv.heapView P.arch P.prog (R.T.st (j + 6)) = MachEv.heapView P.arch P.prog (R.T.st (j + 1)) :=
        MachEv.heapView_congr hmem6 hproc6 (hregs_cb _ (by rw [x86]; decide))
      have hview6_m : MachEv.heapView P.arch P.prog (movePc (R.T.st (j + 6)) (cl.pos.val + 1)) =
          MachEv.heapView P.arch P.prog (R.T.st (j + 1)) := hview6
      have hread6 : ∀ l ∈ MachEv.machRoots P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val)
          ((movePc (R.T.st k.1) cl.pos.val).m.pc + 1)
          ((P.tbl.row (.rt .ApplyMfa)).liveX (movePc (R.T.st k.1) cl.pos.val).m)
          (P.tbl.row (.rt .ApplyMfa)).ctxWrites,
          (movePc (R.T.st (j + 6)) (cl.pos.val + 1)).read l = (R.T.st (j + 1)).read l := by
        intro l hl
        cases l with
        | slot b => simp only [MachEv.State.read, movePc, MState.goto, hmem6]
        | reg r' =>
          simp only [MachEv.State.read, movePc, MState.goto]
          have hl0 : MachEv.Loc.reg r' ∈ MachEv.machRoots P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val)
              ((movePc (R.T.st k.1) cl.pos.val).m.pc + 1) 0 (fun _ => true) := by
            unfold MachEv.machRoots at hl ⊢
            simp only [List.mem_append, List.mem_map, List.mem_filter, Bool.not_true, and_false,
              exists_false, or_false] at hl ⊢
            rcases hl with ((h1 | h2) | ⟨a, _, ha⟩) | ⟨a, _, ha⟩
            · exact Or.inl (Or.inl (Or.inl h1))
            · exact Or.inl (Or.inl (Or.inr h2))
            · exact nomatch ha
            · exact nomatch ha
          have hcsr : r' ∈ P.arch.csrs := ResolverBack.roots_reg S.ret.fc hl0
          exact hregs_cb r' (fun he => by rw [he, x86] at hcsr; simp [MachEv.Arch.x86] at hcsr)
      have cbV6 : CallContract.CallBack P.arch abiReal P.prog
          (P.tbl.row (.rt .ApplyMfa)) (movePc (R.T.st k.1) cl.pos.val) (movePc (R.T.st k'.1) (cl.pos.val + 1)) := by
        refine ⟨rfl, hland.func.trans fk.symm, by rw [hkj6, hfr6]; exact cbV.frames,
          by rw [hkj6, hout6]; exact cbV.running,
          by rw [hkj6]; show (R.T.st (j + 6)).m.regs _ = _; rw [hsp6']; exact cbV.sp,
          by rw [hkj6]; show (R.T.st (j + 6)).m.regs _ = _; rw [hctx6']; exact cbV.ctx,
          by rw [hkj6, hproc6]; exact cbV.ctxAddr,
          fun he' => by rw [hkj6, hent6]; exact cbV.entered he',
          fun f hcr hcw => by
            have h := cbV.ctxw f hcr hcw
            rw [hkj6]; simpa only [ctxWord, hproc6, hmem6, movePc, MState.goto] using h,
          fun a hst' ha8 => by
            have h := cbV.stack a hst' ha8
            rw [hkj6]; simpa only [hmem6, movePc, MState.goto] using h,
          ?_,
          ?_⟩
        · have h := cbV.heap
          simp only [coll, ite_true] at h ⊢
          refine ⟨?_, ?_⟩
          · rw [hkj6]
            refine ⟨fun l hl v hv => ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hread6 l hl, hview6_m]; exact h.1.1 l hl v hv
            · rw [hview6_m]; simpa only [movePc, MState.goto, hproc6] using h.1.2.1
            · rw [hview6_m]; simpa only [movePc, MState.goto, hproc6] using h.1.2.2.1
            · rw [hview6_m]; simpa only [movePc, MState.goto, hproc6] using h.1.2.2.2.1
            · rw [hview6_m]; simpa only [movePc, MState.goto, hproc6] using h.1.2.2.2.2.1
            · intro k' hk' v hv
              rw [hview6_m]
              simpa only [MachEv.xExtraWord, ctxWord, hctx6', movePc, MState.goto, hmem6, hproc6] using h.1.2.2.2.2.2 k' hk' v hv
          · intro r' hr' hnr'
            rw [hkj6]; show (R.T.st (j + 6)).m.regs r' = _
            rw [hregs_cb r' (fun he => by rw [he, x86] at hr'; simp [MachEv.Arch.x86] at hr')]
            exact h.2 r' hr' hnr'
        · intro _
          obtain ⟨g', hg_imm, hg_mv⟩ := cbV.move coll
          exact ⟨g', hg_imm, fun l hl hrep => by rw [hkj6, hread6 l hl]; exact hg_mv l hl hrep⟩
      have fr0 : cl.sp.val ≠ 0 ∨ P.prog.saved P.arch g = [] := by
        obtain ⟨_, _, _, _, _, -, -, hcr0, -⟩ := BS0.clob
        exact BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr0 BS0.noNone
          fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
      have pcT : TgtPc (P.X g) (P.W g) pin ci0' (R.T.st k'.1) (restart ar2' st2' cur2') := by
        refine tgtPc_resolver_of F.table hs0 tpc0 sT0 (F.fwd ci0' hs0)
          (by rw [(I0.lp _ _ H0.call).2.ri, eA]; exact F.ri.1)
          (by rw [(I0.lp _ _ H0.call).2.ri, eA]; exact F.ri.2) ho hr fun _ _ => ?_
        have h := BeamcProofs.CertCheck.OpenTgt.back_call (X := P.X g) (abi := abiReal) (row := P.tbl.row (.rt .ApplyMfa)) (σ := R.T.st k.1)
          (σ' := movePc (R.T.st k'.1) (cl.pos.val + 1)) (q := cl.pos.val) (d := cl.sp) (by rw [eA, eP]; exact cbV6)
          (by rw [eA, eP, fk]; exact fr0)
        exact ⟨h.func, hpc_k', h.sp, h.ctx, h.entered, h.fresh⟩
      have seenV : Reads.ofState (seen (P.X g) (P.W g) ci0' (R.T.st k'.1) (restart ar2' st2' cur2')).m =
          Reads.ofState (R.T.st k'.1).m := by
        rw [seen_step F.table hs0 (F.fwd ci0' hs0) sT0 ho hr]
      have notMap : ¬ (op0' = certcheck_mach.path_check.B_PRIM ∧ imm0'.val[0]? = some 11#u64) := by
        intro ⟨hopB, _⟩
        obtain ⟨first, -⟩ := bar_at H0
        obtain ⟨op1, _, _, _, _, _, _, which, -, -, -, -, hk0, -⟩ :=
          applyMfa_step (F.table.inv _ H0.hs) (F.table.noErr _ H0.hs) H0.call hcop ha0 first
        obtain ⟨est, -⟩ := barrier_at H0.iter
        have ha'0 : ((P.X g).segs.val[ci0'.val]'H0.hs).steps.val[step'.val]? = some a0 := by
          rw [show step'.val = y0'.2.2.1.step.val from congrArg (·.val) est]
          exact ha0
        have eop := BeamcProofs.CertCheck.CutEndLabel.barrierEv_op H0.iter ha'0 hk0
        rw [← eop] at hopB
        rcases which with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact absurd hopB (by unfold mach_verify.segprod.B_TAIL_APPLY certcheck_mach.path_check.B_PRIM; decide)
        · exact absurd hopB (by unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_PRIM; decide)
      have named : n ≠ opt_verify.seg.NONE := by
        rcases (cs.run.rowRoots g cl.pos.val _ hcal (.inl coll)).1 with ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨s', n', h, hn⟩
        · cases h.symm.trans hopP
        · cases h.symm.trans hopP
        · cases Option.some.inj (h.symm.trans hopP)
          exact fun e => hn (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
      have nmd0 := apply_resNamed R0 S hg G H0 hcop nT fk hH al8 hnc
      have hncut : ¬ R.Cut k' := by
        rw [r.Cut]
        rintro ⟨⟨⟨_, e6, hlt6, hpc6'⟩, -⟩, -⟩
        obtain ⟨_, l_chk', -, hlbl_chk', -, -, hno_cut'⟩ :=
          BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_not_cut_stub hH
        have hpc_eq : cutPc (P.X g) e6 = cl.pos.val + 4 := by
          rw [hland.func] at hpc6'
          rw [← hpc6', hpc_k']
        have his : IsCut (P.W g).p0 l_chk' :=
          ((cutLabels_of (S.facts g hg) (S.fn g hg).entry) e6 (by rwa [hland.func] at hlt6)).2 l_chk' (by
            rw [hpc_eq]; exact hlbl_chk')
        simp [IsCut, hno_cut'] at his
      have hk'0 : k' = (k'.1, 0) := by
        rcases id hop with ⟨h, -⟩ | ⟨-, h, -⟩
        · exact absurd he (Nat.ne_of_lt h)
        · exact Prod.ext rfl h
      have trav1 : R.ATrav k0 (i + 1) (k'.1, 0) := by
        rw [← hk'0]
        exact WRun.ATrav.hop trav.1 hop hncut hland.frames
      refine ⟨by
        have hbt := barTgt_core R0 CutStepGlue.gcGrows S r x86 hg G B hmf frame epo pwo H0 (.inr ⟨_, hcop⟩) named ha0 BS0
          (by omega : k.1 ≤ k'.1) hin' trav1 pcT (σv := movePc (R.T.st k'.1) (cl.pos.val + 1)) cbV6
          (cbV6.rootsMove coll) seenV
          (MachEv.heapView_congr rfl rfl rfl) rfl (.inr ⟨hret_nv, nmd0, notMap⟩) resTy notMap
        exact hbt, fun bar hbar => ?_⟩
      rw [seenV]
      exact held_core R0 S hg H0 ha0 BS0 (R' := Reads.ofState (R.T.st k'.1).m) rfl hbar notMap
  have ret : ∀ j, k.1 ≤ j → j < k'.1 → R.T.st j = movePc (R.T.st k.1) cl.pos.val → AtResolver P (R.T.st j) →
      (R.T.st (j + 1)).m.regs P.arch.retReg ≠ 0 := fun j h1 h2 h3 h4 h5 => raised ⟨j, h1, h2, h3, h4, h5⟩
  by_cases entered : ∃ j, k'.1 = j + 4 ∧ Resolved P R.T.st j ∧ R.T.st j = movePc (R.T.st k.1) cl.pos.val ∧
      (R.T.st (j + 1)).m.regs P.arch.retReg ≠ P.prog.xret
  · obtain ⟨j, h1, h2, h3, h4⟩ := entered
    exact enter_function_caught R0 S r x86 hg G B hmf frame cs epo pwo BL hpid Ks AL init here hop trav ep
      hI hp hx hl hk arm stack A he ra run stop pk hcop sil csrs pend regions nT hH h1 h2 h3 h4 ret
  -- the resolver ran a builtin and returned normally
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
  have sat := (BeamcProofs.Sim.F0.step_call' (c := .rt .ApplyMfa) (by rw [V.here, ft]; exact hcal)
    (R.T.step j1 hi1)).2
  rw [V.here] at sat
  have PP := V.past
  obtain ⟨w₁, hh⟩ := terms_holds Ks sat
  have ran : ∀ {w₂}, MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (.applyMfa .terms exportOf)
      (movePc (R.T.st k.1) cl.pos.val) (R.T.ev j1) w₂ (R.T.st (j1 + 1)) → ∃ m₀ f₀ a f xs evs c, vm = .atom m₀ ∧
        vf = .atom f₀ ∧ unwrapApply P.runtime m₀ f₀ vs = .call a f xs evs c ∧
        F0Builtin (P.prog.atomName a) (P.prog.atomName f) xs.length ∧ ∃ argWord v,
          BifBack P.arch P.prog P.runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st (j1 + 1)) (R.T.ev j1) w₂
            argWord (ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0)) a f xs.length xs v := by
    intro w₂ h
    obtain ⟨m₀, f₀, ea, ef, ans⟩ := X.answer AL h V.res.2
    rcases ans with ⟨a, f, xs, evs, c, hu, adm, -, argWord, v, back⟩ | ⟨-, -, _, _, Q⟩
    · exact ⟨m₀, f₀, a, f, xs, evs, c, ea, ef, hu, adm, argWord, v, back⟩
    · have at_ := Q.entry
      rw [isXret, S.xret] at at_
      cases at_
  obtain ⟨m₀, f₀, a, f, xs', evs, c', rfl, rfl, hu, adm, argWord, v, back0⟩ := ran hh
  have view : heapView P.arch P.prog (R.T.st k'.1) = heapView P.arch P.prog (R.T.st (j1 + 1)) := by
    rw [x86]; exact PP.view
  have hv : FullRepr (heapView P.arch P.prog (R.T.st k'.1)) (ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0)) v := by
    rw [view]; exact back0.word
  have nf : ¬ AtFail P (R.T.st k'.1) := by
    refine noFail_ind F.table hfE hpcE hind (h := heapView P.arch P.prog (R.T.st k'.1)) (v := v) ?_
    rw [e0, hw]; exact hv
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
      refine ⟨tgtPc_resolver (τ := trajOf R) r.frames r.pc S.prod F.table S.shared hg
        (by rw [x86]; exact BeamcProofs.Sim.F0.archOk_x86) (by rw [x86]; decide) S.ret.rh
        (len := k'.1) ⟨S.thunk, S.xret, fun i h rs pk => r.xret i (hin'.le h) rs pk⟩ CL hlt (Nat.le_refl _) hin' hB nB
        br hs tpc sT (F.fwd ci hs) spR ctxR ho hr ret (fun i hi _ _ _ => by
          obtain rfl : i = j1 := by omega
          exact isXret), ?_⟩
      rw [seen_step F.table hs (F.fwd ci hs) sT ho hr]
      exact reads_asBack hw
  obtain ⟨-, buX, flX, ahX, modX, hmod, sameX⟩ :=
    own_ctx S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) X.md A.pos.1 X.ahead adm rfl back0.repr
  have back : BifBack P.arch P.prog P.runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1) (R.T.ev j1) w₁
      argWord (ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0)) a f xs'.length xs' v :=
    ⟨back0.len, back0.adm, back0.repr, back0.step, hv⟩
  have backX : BifBack (P.X g).arch (P.X g).prog (P.X g).runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1)
      (R.T.ev j1) w₁ argWord (ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0)) a f xs'.length xs' v := by
    rw [eA, eP, e4]; exact back
  obtain ⟨-, _, apart, -⟩ := ahX
  obtain ⟨-, ansX⟩ := backX.answer flX.1 flX.2 apart (modX.trans X.md.symm) sameX
  have huX := hu; rw [← e4] at huX
  have hretX : ((P.X g).runtime.bifStep σ1.process.world σ1.currentModule a f xs').1 = .returned v := by
    rcases hb : (P.X g).runtime.bifStep σ1.process.world σ1.currentModule a f xs' with ⟨o, w, tb⟩
    rw [hb] at ansX; simp only at ansX
    cases o with
    | returned v' => cases ansX; rfl
    | raised _ => simp at ansX
  obtain ⟨tr', σ', hs1, lane, er1, st1, hd1, hc1⟩ :=
    RtOutCallApplyCaught.callApplyCaughtRow_lands cRow X.md het clean huX buX
      (BeamcProofs.Sim.F0.argsRepr_no_ctx sameX) hretX
  have tans : R.T.ev j1 = ((P.X g).runtime.bifStep σ1.process.world σ1.currentModule a f xs').2.2 := by
    have o0 := flX.1.builtin ((P.X g).prog.modAtom (movePc (R.T.st k.1) ↑cl.pos).func) a f xs'
      (by rw [backX.len]; exact flX.2) apart
    have t0 := (P.X g).runtime.bifStep_trace_of_outcome o0
    rw [backX.step, modX.trans X.md.symm] at t0
    exact t0
  have land_ret : SrcRet (P.X g).runtime (P.X g).code (P.X g).entry (.CallApply dst m fn us (some eg)) σ1 σ' := by
    have hstep_eq := RtOutCallApplyCaught.callApplyCaughtRow_step cRow X.md het clean
    rw [apply_atoms, BeamcProofs.RouteB.Checker.ApplyUnwrapRow.invokeExport_unwrapped, huX] at hstep_eq
    have hstep_eq' := hs1.symm.trans hstep_eq
    rcases hb : (P.X g).runtime.bifStep σ1.process.world σ1.currentModule a f xs' with ⟨o, w, tb⟩
    rw [hb] at hretX; simp only at hretX; subst hretX
    simp only [BeamcProofs.RouteB.Checker.ApplyUnwrapRow.run, invokeResolved, buX, Runtime.callBif,
      Runtime.bifCall_of_no_ctx (BeamcProofs.Sim.F0.argsRepr_no_ctx sameX),
      State.charge, Spec.charge, State.currentModule, FullSsa.finishCaughtCall, TracedStep.prepend] at hstep_eq'
    simp only [State.currentModule] at hb
    rw [hb] at hstep_eq'
    have hσ' : σ' = { ({ σ1 with process := { (σ1.charge (P.X g).runtime 1).2.process with world := w } } : State World).advance.withRegs
        (σ1.frame.regs.write (slot (P.X g).entry dst) v) with
      frame := { (({ σ1 with process := { (σ1.charge (P.X g).runtime 1).2.process with world := w } } : State World).advance.withRegs
        (σ1.frame.regs.write (slot (P.X g).entry dst) v)).frame with handlers := [] },
      stack := σ1.stack } := (TracedStep.next.inj hstep_eq').2
    refine {
      md := by rw [hσ']; rfl
      pc := by rw [hσ']; rfl
      none' := fun h => by cases h
      val := fun d hd => by
        obtain rfl : dst = d := by simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hd
        exact ⟨v, by rw [hσ']; rfl⟩
      safe := BeamcProofs.SsaSym.Ext.safeFrom_next X.safe (BeamcProofs.Top.resumeStep_next hs1)
      one := by nofun
      noMap := by nofun
    }
  have called : Called (P.X g).runtime σ1 σ' a f xs' := by
    obtain ⟨-, c2, c3, -⟩ := charge_keeps σ1 (P.X g).runtime 1
    have hstep_eq := RtOutCallApplyCaught.callApplyCaughtRow_step cRow X.md het clean
    rw [apply_atoms, BeamcProofs.RouteB.Checker.ApplyUnwrapRow.invokeExport_unwrapped, huX] at hstep_eq
    have hstep_eq' := hs1.symm.trans hstep_eq
    rcases hb : (P.X g).runtime.bifStep σ1.process.world σ1.currentModule a f xs' with ⟨o, w, tb⟩
    rw [hb] at hretX; simp only at hretX; subst hretX
    simp only [BeamcProofs.RouteB.Checker.ApplyUnwrapRow.run, invokeResolved, buX, Runtime.callBif,
      Runtime.bifCall_of_no_ctx (BeamcProofs.Sim.F0.argsRepr_no_ctx sameX),
      State.charge, Spec.charge, State.currentModule, FullSsa.finishCaughtCall, TracedStep.prepend] at hstep_eq'
    simp only [State.currentModule] at hb
    rw [hb] at hstep_eq'
    have hσ' : σ' = { ({ σ1 with process := { (σ1.charge (P.X g).runtime 1).2.process with world := w } } : State World).advance.withRegs
        (σ1.frame.regs.write (slot (P.X g).entry dst) v) with
      frame := { (({ σ1 with process := { (σ1.charge (P.X g).runtime 1).2.process with world := w } } : State World).advance.withRegs
        (σ1.frame.regs.write (slot (P.X g).entry dst) v)).frame with handlers := [] },
      stack := σ1.stack } := (TracedStep.next.inj hstep_eq').2
    rw [hσ']
    exact ⟨(congrArg (fun p => p.2.1) hb).symm, c2, c3⟩
  rw [e4] at called
  have hQ : Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev σ1 σ' := by
    refine Or.inl ⟨h_nt, ⟨tr', hs1, er1.trans (congrArg eraseInternalEvents (tans.symm.trans hev.symm))⟩, ?_⟩
    refine stack_past S x86 BL (hpid k.1 hin) rfl hereS next (by rw [Ks.terms]; nofun) (by rw [Ks.terms]; rfl) sat PP own1
      stack pk st1 (fun _ => hd1) free (.of_eq hc1) fun w₂ h => ?_
    rw [Ks.terms] at h
    obtain ⟨_, _, _, _, _, _, _, ea, ef, hu', -, _, v', b'⟩ := ran h
    cases ea; cases ef; cases hu.symm.trans hu'
    exact effect_of_call pk called ⟨_, .returned v', b'.len, b'.adm, b'.repr, b'.step⟩ adm hmod b'.repr
  exact .returned land _ (runs_core (Q := Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev) R0
    S hg hI H (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩) run stop hQ
    (fun R' st2 res held hreg => .inl ⟨.inl (callBack_row cRow.hb cRow.pc cRow.hk rfl cRow.ty held land_ret
      ⟨v, lane, by rw [eA, eP]; exact hv⟩ (fun d a t => land_ret.noMap d a (some t))), hreg⟩) tgt) ent

/-- **What a dynamic apply's call did** (`StepFacts.out` at `ApplyMfa`), whatever the resolver answered: in a tail call
`RtOutApplyMfa.out_tailApply`, else `out_callApply_caught` (when `resolver_handler_call_at` holds) or
`RtOutCallApply.out_callApply` (when it does not). -/
theorem out_applyMfa (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
    (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) (epo : EpochOpens R)
    (pwo : RetsOpen R) {names : List String} {pid : EntityId} (BL : BifLink P names pid)
    (hpid : ∀ m, InLen R.T.len m → (R.T.st m).proc.pid = pid) {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (Ks : Keys P unpack exportOf) (AL : ApplyLink P exportOf)
    {f0 : Nat} (init : MachEv.Init P.arch abiReal P.prog f0 (R.T.st 0))
    (here : ∀ m, InLen R.T.len m → (R.T.st m).outcome = .running → RunHere P dep (R.T.st m))
    (callers : ∀ m pc cal, InLen R.T.len m → P.tbl.calleeAt P.prog (R.T.st m).func pc = some cal →
      ¬ CallChecks.Quiet cal → ∀ fr ∈ (R.T.st m).frames, CutUnwind.LocalCheckOrLabel P fr.func (fr.retOp - 1) ∨
        ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp)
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
    (hcop : cl.op = .CallRt .ApplyMfa n)
    (sil : eraseInternalEvents tr1 = []) (csrs : EntryCsr P abiReal eC ks (R.T.st k.1)) (pend : Pend P R ks k.1)
    (regions : ∀ f, f < P.nfun → (R.T.st k'.1).func = f → (R.T.st k'.1).m.pc = 0 →
      (R.T.st k'.1).outcome = .running →
        EntryRegions (P.X f) (R.T.st k'.1) ((R.T.st k'.1).m.regs P.arch.spReg)
          (R.T.st k'.1).proc.ctxAddr)
    (hnlc : ¬ mach_verify.segprod.resolver_handler_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true →
      ¬ MacroBounds.LocalCheckOrLabel P g (cl.pos.val + 3)) :
    RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
      (movePc (R.T.st k.1) cl.pos.val) := by
  by_cases hT : TailRes (P.W g) cl
  · exact out_tailApply R0 S r x86 hg G B hmf frame cs epo pwo BL hpid Ks AL init here callers hop trav ep hI hp hx hl
      hk arm stack csrs pend A he ra run stop pk hcop hT
  · by_cases hH : mach_verify.segprod.resolver_handler_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true
    · exact out_callApply_caught R0 S r x86 hg G B hmf frame cs epo pwo BL hpid Ks AL init here hop trav ep hI hp hx hl
        hk arm stack csrs pend A he ra run stop pk hcop sil regions hT hH
    · exact RtOutCallApply.out_callApply R0 S r x86 hg G B hmf frame cs epo pwo BL hpid Ks AL init here callers hop trav
        ep hI hp hx hl hk arm stack csrs pend A he ra run stop pk hcop hT hH fun j kj res hj ne ret =>
          enter_function R0 S r x86 hg G B hmf frame cs epo pwo BL hpid Ks AL init here hop trav ep hI hp hx hl hk arm stack
            A he ra run stop pk hcop sil csrs pend regions hT hH (hnlc hH) kj res hj ne ret

/-- **`arg_row_from` answers `none` only when `(m, f, n)` is no `F0ArgBuiltin`.** -/
private theorem arg_row_from_none_not {sm sf : String} {dm df : Str} {n : U32}
    (hdm : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm = ok dm)
    (hdf : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sf = ok df)
    (h : mach_verify.linear.table.arg_row_from dm df (UScalar.cast .Usize n) 0#usize = ok none) :
    ¬ F0ArgBuiltin sm sf n.val := by
  have step : ∀ {i : Usize} {b : Bool},
      mach_verify.linear.table.arg_row_from_loop dm df (UScalar.cast .Usize n) i = ok none →
      i.val < 8 →
      mach_verify.linear.table.arg_admitted_at i dm df (UScalar.cast .Usize n) = ok b →
      b = false ∧ ∃ i1, i + 1#usize = ok i1 ∧
        mach_verify.linear.table.arg_row_from_loop dm df (UScalar.cast .Usize n) i1 = ok none := by
    intro i b hl hlt ha
    unfold mach_verify.linear.table.arg_row_from_loop at hl
    rw [loop.eq_1] at hl
    unfold mach_verify.linear.table.arg_row_from_loop.body at hl
    have hng : ¬ (i ≥ mach_verify.linear.table.ARG_ADMITTED_COUNT) := by
      unfold mach_verify.linear.table.ARG_ADMITTED_COUNT; simp only [ge_iff_le, not_le]; exact hlt
    rw [ite_eq_right hng, ha] at hl
    cases b with
    | true => simp at hl
    | false =>
      simp only [bind_ok, ite_false] at hl
      obtain ⟨cf, hcf, hl'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl
      obtain ⟨i1, hi1, hcf_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcf
      have e : cf = cont i1 := (Result.ok_injective hcf_eq).symm
      subst e
      exact ⟨rfl, i1, hi1, hl'⟩
  have hcheck : ∀ {i : Usize} {aa : BeamcCore.MachVerify.mach_verify.linear.table.ArgAdmitted}
      {em ef : String} {ear : Usize},
      Array.index_usize mach_verify.linear.table.ARG_ADMITTED i = ok aa →
      aa.arity = ear →
      aa.module.val = beamc_core.utf8Bytes em →
      aa.function.val = beamc_core.utf8Bytes ef →
      (sm = em ∧ sf = ef ∧ n.val = ear.val →
        mach_verify.linear.table.arg_admitted_at i dm df (UScalar.cast .Usize n) = ok true) ∧
      (n.val ≠ ear.val →
        mach_verify.linear.table.arg_admitted_at i dm df (UScalar.cast .Usize n) = ok false) := by
    intro i aa em ef ear hidx ha hm hf
    have hcast : (UScalar.cast .Usize n : Usize).val = n.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    constructor
    · rintro ⟨rfl, rfl, hnv⟩
      unfold mach_verify.linear.table.arg_admitted_at
      rw [hidx, bind_ok]
      have hae : aa.arity = UScalar.cast .Usize n := UScalar.eq_of_val_eq (by rw [ha, hcast, hnv])
      rw [ite_eq_left hae]
      have hcmp_eq : ∀ {a b : Slice U8}, a.val = b.val → beam.keys.cmp_bytes a b = ok 0#i32 := by
        intro a b hab
        have hlen : a.len = b.len := UScalar.eq_of_val_eq (by
          simp only [Slice.len_val]; exact congrArg List.length hab)
        unfold beam.keys.cmp_bytes
        simp only [lift, bind_ok, hlen]
        have hloop : ∀ (k : Nat) (i : Usize), b.len.val - i.val = k → i.val ≤ b.len.val →
            beam.keys.cmp_bytes_loop a b b.len i 0#i32 = ok 0#i32 := by
          intro k
          induction k with
          | zero =>
            intro i hk hle
            unfold beam.keys.cmp_bytes_loop
            rw [loop.eq_1]
            dsimp only
            unfold beam.keys.cmp_bytes_loop.body
            rw [ite_eq_right (by simp only [not_lt, UScalar.le_equiv]; omega)]
            simp
          | succ k ih =>
            intro i hk hle
            unfold beam.keys.cmp_bytes_loop
            rw [loop.eq_1]
            dsimp only
            unfold beam.keys.cmp_bytes_loop.body
            have hi : i < b.len := by simp only [UScalar.lt_equiv]; omega
            rw [ite_eq_left hi, ite_eq_left rfl]
            have hlt_b : i.val < b.val.length := by simpa [Slice.len_val] using hi
            have hlt_a : i.val < a.val.length := by rw [hab]; exact hlt_b
            have hget_a : Slice.index_usize a i = ok a.val[i.val] := by
              simp [Slice.index_usize, hlt_a]
            have hget_b : Slice.index_usize b i = ok b.val[i.val] := by
              simp [Slice.index_usize, hlt_b]
            have hval_eq : a.val[i.val] = b.val[i.val] := by
              have := congrArg (fun l => l[i.val]?) hab
              simpa [List.getElem?_eq_getElem hlt_a, List.getElem?_eq_getElem hlt_b] using this
            rw [hget_a, bind_ok, hget_b, bind_ok, hval_eq,
              ite_eq_right (by simp), ite_eq_right (by simp), bind_ok]
            have hi1_ok : ∃ i1, i + 1#usize = ok i1 ∧ i1.val = i.val + 1 := by
              have heq := UScalar.add_equiv i 1#usize
              have hbound : i.val + (1#usize : Usize).val < 2 ^ UScalarTy.Usize.numBits := by
                have := b.len.hBounds; scalar_tac
              cases hadd : i + 1#usize with
              | ret i1 =>
                have : i1.val = i.val + 1 := by
                  simp [hadd] at heq; exact heq.2.1
                exact ⟨i1, rfl, this⟩
              | vis e k =>
                exfalso
                simp [hadd] at heq
                exact absurd hbound (by scalar_tac)
              | div =>
                exfalso
                simp [hadd] at heq
            obtain ⟨i1, hi1, hi1v⟩ := hi1_ok
            rw [hi1, bind_ok]
            have hsub : b.len.val - i1.val = k := by omega
            have hle' : i1.val ≤ b.len.val := by omega
            have h := ih i1 hsub hle'
            unfold beam.keys.cmp_bytes_loop at h
            have hfn : (fun x : Usize × I32 =>
                match x with | (i1, res1) => beam.keys.cmp_bytes_loop.body a b b.len i1 res1) =
              (fun x : Usize × I32 => beam.keys.cmp_bytes_loop.body a b b.len x.1 x.2) := by
              funext ⟨_, _⟩; rfl
            rw [hfn] at h
            simp only [bind_ok]
            exact h
        split
        · next hlt => exact absurd hlt (by simp)
        · simp only [bind_ok, hloop _ 0#usize rfl (Nat.zero_le _)]; simp
      have as_b : ∀ {β : Type} (s : Str) (g : Slice U8 → Result β),
          (do let x ← BeamcCore.CertCheck.core.str.Str.as_bytes s; g x) = g s := by
        intro β s g
        unfold BeamcCore.CertCheck.core.str.Str.as_bytes
        exact bind_tc_ok (α := Slice U8) s g
      have hr0 := hcmp_eq (hm.trans (BeamcProofs.Sim.F0.CertBridge.deref_val hdm).symm)
      have hr1 := hcmp_eq (hf.trans (BeamcProofs.Sim.F0.CertBridge.deref_val hdf).symm)
      simp only [as_b, bind_ok]
      rw [hr0, bind_ok, if_pos rfl, hr1, bind_ok]
      rfl
    · intro hne
      unfold mach_verify.linear.table.arg_admitted_at
      rw [hidx, bind_ok]
      have hae : aa.arity ≠ UScalar.cast .Usize n := fun e => hne (by rw [← hcast, ← e, ha])
      rw [ite_eq_right hae]
  have h0_spec := hcheck (i := 0#usize) (em := "erlang") (ef := "finish_loading") (ear := 1#usize)
    (by simp only [Array.index_usize, Array.getElem?_Usize_eq, mach_verify.linear.table.ARG_ADMITTED, Array.make_val]; rfl) rfl
    (by decide +kernel) (by decide +kernel)
  have h1_spec := hcheck (i := 1#usize) (em := "erlang") (ef := "process_flag") (ear := 2#usize)
    (by simp only [Array.index_usize, Array.getElem?_Usize_eq, mach_verify.linear.table.ARG_ADMITTED, Array.make_val]; rfl) rfl
    (by decide +kernel) (by decide +kernel)
  intro harg
  rw [BeamcProofs.Spec.f0ArgBuiltin_iff] at harg
  obtain ⟨pats, hmem⟩ := harg
  simp only [BeamcProofs.Spec.f0ArgBuiltins, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, hn, -⟩ | ⟨rfl, rfl, hn, -⟩ | ⟨rfl, rfl, hn, -⟩ | ⟨rfl, rfl, hn, -⟩ |
    ⟨rfl, rfl, hn, -⟩ | ⟨rfl, rfl, hn, -⟩ | ⟨rfl, rfl, hn, -⟩ | ⟨rfl, rfl, hn, -⟩
  · exact absurd (step h (by decide) (h0_spec.1 ⟨rfl, rfl, hn⟩)).1 (by decide)
  all_goals
    obtain ⟨-, i1, hi1, hl1⟩ := step h (by decide) (h0_spec.2 (by rw [hn]; decide))
    have ei1 : i1 = 1#usize := by
      have := UScalar.add_equiv 0#usize 1#usize; rw [hi1] at this
      exact UScalar.eq_of_val_eq (by simpa using this.2.1)
    rw [ei1] at hl1
    exact absurd (step hl1 (by decide) (h1_spec.1 ⟨rfl, rfl, hn⟩)).1 (by decide)

set_option maxHeartbeats 2000000 in
/-- **If a non-tail packed MFA resolver emitted `B_CALL_APPLY`, `admitted_builtin` answered `false`.** -/
private theorem one_op_packed_export_not_admitted {p p' : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos start : Usize} {sp sp' : I64}
    {on_path on' : alloc.vec.Vec U32} {first prev first' prev' : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {func k0 op : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (hf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok func)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc func k0) pos sp start on_path first prev sub =
      ok (.Ok (.Step (.Barrier op imm args roots) ws), p', ar', sp', on', first', prev', sub'))
    (hexp : op = mach_verify.segprod.B_CALL_APPLY)
    {m f n : U32} (hres : p'.resolved = some (m, f, n)) :
    mach_verify.segprod.admitted_builtin atoms m f n = ok false := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨t1, ht1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have v1 := BeamcProofs.RouteB.E2.u32_max_sub
    (by unfold mach_verify.segprod.THUNK_CALL_BIF_DIRECT at ht1; exact ht1)
  have v0 := BeamcProofs.RouteB.E2.u32_max_sub
    (by unfold mach_verify.segprod.THUNK_APPLY_MFA_PACKED at hf; exact hf)
  split at h
  · rename_i e
    exfalso; have hv : func.val = t1.val := congrArg UScalar.val e
    change func.val + 3 = 4294967295 at v0
    change t1.val + 4 = 4294967295 at v1
    omega
  rw [hf] at h
  try dsimp only at h
  obtain ⟨i1', hi1', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have ei1' : func = i1' := Result.ok_injective hi1'
  rw [ite_eq_left ei1'] at h
  obtain ⟨a1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ok_, hok, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases ok_ with
  | none =>
    have e := Result.ok_injective h
    simp at e
  | some k =>
  try dsimp only at h
  obtain ⟨i3, hi3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨m0, hm0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i4, hi4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i5, hi5, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨f0, hf0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i6, hi6, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i7, hi7, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨n0, hn0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨bt, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · -- `TailMfa`: its only `Ok` is `Done`, never a `Step`.
    exfalso
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    swap
    · have e := Result.ok_injective h; simp at e
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    swap
    · have e := Result.ok_injective h; simp at e
    obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨cf, hcf, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    rcases BeamcProofs.RouteB.E2.branch_cases hcf with ⟨_, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    swap
    · try dsimp only at h
      obtain ⟨_, hr1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨c', rfl⟩ := BeamcProofs.RouteB.E2.residual_err hr1
      have e := Result.ok_injective h; simp at e
    try dsimp only at h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨cf1, hcf1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    rcases BeamcProofs.RouteB.E2.branch_cases hcf1 with ⟨_, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    swap
    · try dsimp only at h
      obtain ⟨_, hr1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨c', rfl⟩ := BeamcProofs.RouteB.E2.residual_err hr1
      have e := Result.ok_injective h; simp at e
    try dsimp only at h
    obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨mo, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases mo <;> try dsimp only at h
    case FrameExit frame =>
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨_, hcf2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      rcases BeamcProofs.RouteB.E2.branch_cases hcf2 with ⟨_, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
      · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨_, hcf4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        rcases BeamcProofs.RouteB.E2.branch_cases hcf4 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          have e := Result.ok_injective h; simp at e
        · obtain ⟨_, hr1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨c', rfl⟩ := BeamcProofs.RouteB.E2.residual_err hr1
          have e := Result.ok_injective h; simp at e
      · obtain ⟨_, hr1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨c', rfl⟩ := BeamcProofs.RouteB.E2.residual_err hr1
        have e := Result.ok_injective h; simp at e
    all_goals
      obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _⟩, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _⟩, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨_, hcf3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      rcases BeamcProofs.RouteB.E2.branch_cases hcf3 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · try dsimp only at h
        obtain ⟨⟨_, _⟩, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        try dsimp only at h
        have e := Result.ok_injective h; simp at e
      · try dsimp only at h
        obtain ⟨_, hr1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨c', rfl⟩ := BeamcProofs.RouteB.E2.residual_err hr1
        have e := Result.ok_injective h; simp at e
  obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  swap
  · have e := Result.ok_injective h; simp at e
  obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨⟨r, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨cf, hcf, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    rcases BeamcProofs.RouteB.E2.branch_cases hcf with ⟨val, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq,
        opt_verify.seg.StepKind.Barrier.injEq] at e
      obtain ⟨eop, -, -⟩ := e.1.1
      rw [← eop] at hexp
      unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_CALL_BIF at hexp
      cases hexp
    · obtain ⟨r1, hr1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨c', rfl⟩ := BeamcProofs.RouteB.E2.residual_err hr1
      have e := Result.ok_injective h; simp at e
  · rename_i hb2f
    obtain ⟨⟨r_e, p_e, _⟩, hpe, he⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective he
    simp only [Prod.mk.injEq] at e
    obtain ⟨er, ep, -, -, -⟩ := e
    rw [er] at hpe
    obtain ⟨ep_eq, -⟩ := BeamcProofs.RouteB.E2.packed_export_call_step hpe
    rw [← ep, ep_eq] at hres
    simp only [Option.some.injEq, Prod.mk.injEq] at hres
    obtain ⟨rfl, rfl, rfl⟩ := hres
    simpa [hb2f] using hb2

private theorem packed_export_call_clob {p p' : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {pos : Usize} {s : I64} {atoms : Slice String} {m f n op : U32}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.packed_export_call p mf ar pos s atoms m f n =
      ok (.Ok (.Step (.Barrier op imm args roots) ws), p', ar')) :
    ∃ r0 rets ar1 ar2, p.ri.rets.val[0]? = some r0 ∧ rets.val = [UScalar.cast .U32 r0] ∧
      mach_verify.segprod.call_clobbers p ar1 rets = ok (ws, ar2) ∧
      mach_verify.segprod.call_roots p mf ar2 pos s = ok (roots, ar') := by
  unfold mach_verify.segprod.packed_export_call at h
  obtain ⟨im, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hm : im ≥ atoms.len
  · rw [ite_eq_left hm] at h; have e := Result.ok_injective h; simp at e
  rw [ite_eq_right hm] at h
  obtain ⟨ifun, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hf : ifun ≥ atoms.len
  · rw [ite_eq_left hf] at h; have e := Result.ok_injective h; simp at e
  rw [ite_eq_right hf] at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨b_app, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases happ : b_app = true
  · rw [ite_eq_left happ] at h; have e := Result.ok_injective h; simp at e
  rw [ite_eq_right happ] at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨o_arg, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases harg : core.option.Option.is_some o_arg = true
  · rw [ite_eq_left harg] at h; have e := Result.ok_injective h; simp at e
  rw [ite_eq_right harg] at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hb : b = true
  swap
  · rw [ite_eq_right hb] at h; have e := Result.ok_injective h; simp at e
  rw [ite_eq_left hb] at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  rcases BeamcProofs.RouteB.E2.branch_cases hcf with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  swap
  · obtain ⟨r1, hr1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := BeamcProofs.RouteB.E2.residual_err hr1
    have e := Result.ok_injective h; simp at e
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i11, hi11, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨r0, hr0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨s1, hs1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ws1, ar4⟩, hws, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨roots1, ar5⟩, hcr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq,
    opt_verify.seg.StepKind.Barrier.injEq, and_assoc] at e
  obtain ⟨-, -, -, ero, ews, -, ear⟩ := e
  subst ero ews ear
  have er := BeamcProofs.RouteB.E2.lift_eq hr0
  have es := BeamcProofs.RouteB.E2.lift_eq hs1
  exact ⟨i11, s1, ar1, ar4, BeamcProofs.RouteB.E2.vidx_some hi11,
    by rw [← es, ← er]; rfl, hws, hcr⟩

private theorem encode_atom_val {m : U32} {mv : U64}
    (hm_ea : abi.encode_atom m = ok mv) : mv.val = m.val * 64 + 11 := by
  unfold abi.encode_atom abi.TAG_ATOM abi.IMMED2_SHIFT at hm_ea
  simp only [lift, bind_ok] at hm_ea
  obtain ⟨t1, ht1, hm_ea⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm_ea
  have hmv : t1 ||| 11#u64 = mv := Result.ok_injective hm_ea
  have ht1v : t1.val = m.val * 64 := by
    have hbv := congrArg UScalar.val (Result.ok_injective ht1)
    have hc : (UScalar.cast .U64 m : U64).val = m.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    have hm_lt : m.val * 64 < 2 ^ 64 := by have := m.hBounds; scalar_tac
    rw [← hbv]
    have hsh : (UScalar.cast .U64 m : U64).bv.shiftLeft 6 = (UScalar.cast .U64 m : U64).bv <<< 6 := rfl
    change ((UScalar.cast .U64 m : U64).bv.shiftLeft 6).toNat = m.val * 64
    rw [hsh, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    change ((UScalar.cast .U64 m : U64).val * 2 ^ 6) % 2 ^ 64 = m.val * 64
    rw [hc]
    exact Nat.mod_eq_of_lt hm_lt
  rw [← hmv, UScalar.val_or, ht1v]
  have hdisj : (11 : Nat) < 2 ^ 6 := by decide
  rw [show (11#u64 : U64).val = 11 from rfl,
    show m.val * 64 = 2 ^ 6 * m.val by omega]
  exact (Nat.two_pow_add_eq_or_of_lt hdisj m.val).symm

private theorem refinesVal_atom_word {mem : BeamcProofs.Spec.Mem} {w : UInt64} {id : Nat}
    (h : BeamcProofs.Spec.RefinesVal mem w (.atom id)) : w = BeamcProofs.Spec.encodeAtom id := by
  cases h; rfl

set_option maxHeartbeats 2000000 in
/-- **What a non-tail packed MFA resolver's export (`B_CALL_APPLY`) call did** (`StepFacts.out` there): the producer
refused `erlang:apply/2,3` and unadmitted BIF-first targets, so the source is at the paired `CallBif` row (`callExt`)
and the resolver either answers `0` (`undef`, raising the same on both sides) or an export's x-entry (`CallInd`
entering it on both sides). -/
theorem out_packedExport (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86)
    {g : Nat} (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) (epo : EpochOpens R)
    (pwo : RetsOpen R) {names : List String} {pid : EntityId} (BL : BifLink P names pid)
    (hpid : ∀ m, InLen R.T.len m → (R.T.st m).proc.pid = pid) {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (Ks : Keys P unpack exportOf) (AL : ApplyLink P exportOf)
    {f0 : Nat} (init : MachEv.Init P.arch abiReal P.prog f0 (R.T.st 0))
    (here : ∀ m, InLen R.T.len m → (R.T.st m).outcome = .running → RunHere P dep (R.T.st m))
    (callers : ∀ m pc cal, InLen R.T.len m → P.tbl.calleeAt P.prog (R.T.st m).func pc = some cal →
      ¬ CallChecks.Quiet cal → ∀ fr ∈ (R.T.st m).frames, CutUnwind.LocalCheckOrLabel P fr.func (fr.retOp - 1) ∨
        ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp)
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
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) (pk : ProcKeep σs σ1) {f n : U32} (hcop : cl.op = .CallFunc f n)
    (hf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f)
    {op : U32} {imm : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : cl.r = .Ok (.Step (.Barrier op imm xs roots) ws))
    (hexp : op = mach_verify.segprod.B_CALL_APPLY)
    (sil : eraseInternalEvents tr1 = []) (csrs : EntryCsr P abiReal eC ks (R.T.st k.1)) (pend : Pend P R ks k.1)
    (regions : ∀ h, h < P.nfun → (R.T.st k'.1).func = h → (R.T.st k'.1).m.pc = 0 →
      (R.T.st k'.1).outcome = .running →
        EntryRegions (P.X h) (R.T.st k'.1) ((R.T.st k'.1).m.regs P.arch.spReg)
          (R.T.st k'.1).proc.ctxAddr)
    (hnlc : ¬ MacroBounds.LocalCheckOrLabel P g (cl.pos.val + 3)) :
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
  have ho : BeamcProofs.RouteB.E2.ResOp cl.op := .inl ⟨f, n, hf, hcop⟩
  obtain ⟨hs, -⟩ := id A.bar
  have next := S.prod.next _ (.inl rfl)
  have coll : (P.tbl.row (.thunk .applyMfaPacked)).collects = true := by
    obtain ⟨thunkOf, unpack', exportOf', htbl⟩ := S.tbl
    rw [htbl]
    rfl
  have opP : ∀ q, P.prog.opAt g q = (P.W g).mf.ops.val[q]? := by
    intro q
    simp [MachEv.Prog.opAt, F.table.code]
  have hopP : P.prog.opAt g cl.pos.val = some (.CallFunc f n) := by
    rw [opP]
    exact cl.atOp.trans (congrArg some hcop)
  have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.thunk .applyMfaPacked) := by
    simp [MachEv.AbiTable.calleeAt, hopP, hth]
  -- reach the call
  obtain ⟨d, ab⟩ := A.absorb F.table
  obtain ⟨j0, hkj0, hj0k, hsj0, -⟩ := OpenTgtOf.to_call (τ := trajOf R) r.frames r.pc S.thunk F.table
    (cutLabels_of (S.facts g hg) F.entry) hlt hin' hB br fk ab (fun _ h => by rw [hcop] at h; cases h)
    (fun _ h => by rw [hcop] at h; cases h)
  have hsj0 : R.T.st j0 = movePc (R.T.st k.1) cl.pos.val := hsj0
  have hinj0 : InLen R.T.len j0 := hin'.le (Nat.le_of_lt hj0k)
  have hereS : RunHere P dep (movePc (R.T.st k.1) cl.pos.val) := by
    have h' := here j0 hinj0 (by rw [hsj0]; exact stack.1.1)
    rwa [hsj0] at h'
  -- producer facts for the packed export barrier
  have eqc := cl.eq
  rw [hr, hcop] at eqc
  obtain ⟨a1, kkey, m, fn, nr, h1, h2, -, h3, hpA_eq, -, -, hres, -, himm, hm_lt, hf_lt, hclob⟩ :=
    BeamcProofs.RouteB.E2.one_op_applyMfaPacked_export_barrier hf eqc hexp
  have hm := r.mem k.1 hin
  have al8 := hm.al8
  have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      (R.T.st k.1).proc.ctxAddrs a = false := fun a h1 h2 => hm.sep.2.2.2.2.2 a h1 (h2.trans hm.sep.1)
  have key1 : P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1 = kkey.bv := by
    have h' := GuardPreRun.arg1_run (σ := R.T.st) (ev := R.T.ev) (n := j0) (g := g)
      (fun q hq => R.T.step q (hinj0.le (by omega)))
      init (by rw [hsj0]; exact stack.1.1) (by rw [hsj0]; exact fk) (S.facts g hg).code (c := cl)
      (congrArg (fun s => s.m.pc) hsj0) hcop (F.args _ _ cl A.call) (fun cal h' => cs.run.noPoll _ _ _ h') h1 h2
    rwa [hsj0] at h'
  have key : unpack (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1) = some (m.val, fn.val, nr.val) := by
    rw [key1, Ks.unpack, BeamcProofs.RouteB.E2.AdmittedF0.mfaDecode_vals h3]
  -- pair the barrier with the source `CallBif` row
  obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0, args0, H⟩ :=
    bar_here S hg hp hx hl hk hI A ra
  obtain ⟨aStep, haStep⟩ := (BeamcProofs.RouteB.Checker.BarTgtRun.barrier_at H.iter).2
  have ok' := (F.table.inv ci hs).ok _ _ A.call
  have hres' : mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true :=
    resolver_call_at_congr (ok'.pb.2.trans (one_op_ext cl.eq).rest) hres
  obtain ⟨l, n1, o1, o2, o3⟩ := resolver_ops hres'
  obtain ⟨a, b, jj, sb, dst, mB, fnB, bargs, vs, haStep', BS, run', stop', md, safe, srcRow, tyRow, resTy', reprB, hlenP, hmodB, hfnB, small, notBif, notArg⟩ :
      ∃ (a : SymStep) (b jj : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (dst : BeamcCore.Opt.ssa.ValId)
        (mB fnB : U32) (bargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (vs : List FullVal),
        ((P.X g).segs.val[ci0.val]'H.hs).steps.val[y0.2.2.1.step.val]? = some a ∧
        BarStep P g ci0 y0.2.2.1.step.val cl a mach_verify.segprod.B_CALL_APPLY imm xs roots ∧
        ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 ∧
        AtBarrier (P.X g).f (P.X g).base σ1 ∧ σ1.currentModule = (P.X g).m ∧
        BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 ∧
        (BeamcProofs.CertCheck.BifVals.CallBifApplyRow (P.X g) σ1 b jj sb dst mB fnB bargs vs ∨
          ∃ (mV fV : BeamcCore.Opt.ssa.ValId),
            BeamcProofs.CertCheck.BifVals.CallApplyRow (P.X g) σ1 b jj sb dst mV fV bargs
              (.atom mB.val) (.atom fnB.val) vs) ∧
        (P.X g).f.val_types.val[dst.val]? = some .Term ∧
        (∀ bar, ps0.bars.val[psT0.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
          arA.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term) ∧
        ArgsRepr (heapView P.arch P.prog (movePc (R.T.st k.1) cl.pos.val))
          ((List.range bargs.val.length).map fun q => xWord abiReal (movePc (R.T.st k.1) cl.pos.val) q) vs ∧
        bargs.val.length = nr.val ∧
        mB = m ∧ fnB = fn ∧ nr.val < abiReal.xMax ∧
        ¬ F0Builtin (P.prog.atomName m.val) (P.prog.atomName fn.val) nr.val ∧
        ¬ F0ArgBuiltin (P.prog.atomName m.val) (P.prog.atomName fn.val) nr.val := by
    obtain ⟨first, seenA, -⟩ := bar_at H
    obtain ⟨a1', k', m', fn', a', -, -, -, -, hpA', -, -, -, hbr⟩ :=
      BeamcProofs.RouteB.E2.one_op_applyMfaPacked_barrier_or_export hf eqc
    have hmfa_eq : m = m' ∧ fn = fn' ∧ nr = a' := by
      have h1 : some (m, fn, nr) = some (m', fn', a') := by
        have := hpA_eq.symm.trans hpA'
        have := congrArg mach_verify.segprod.Prod.resolved this
        exact this
      simpa [Option.some.injEq, Prod.mk.injEq] using h1
    obtain ⟨rfl, rfl, rfl⟩ := hmfa_eq
    rcases hbr with ⟨hb, -⟩ | ⟨-, -, -, -, hpe, -⟩
    · rw [hexp] at hb
      unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_CALL_BIF at hb
      cases hb
    obtain ⟨hstep_k, gF', hws_eq⟩ := GuardPreRun.kind_of_step
      (F.table.inv ci0 H.hs) H.call haStep hr (by rw [hpA'])
    obtain ⟨hopE, hii, hresE, nn⟩ := GuardPreRun.iter_args H.iter haStep (hexp ▸ hstep_k)
    have hctx : pin.ctx = (R.T.st k.1).proc.ctxAddr := by
      obtain ⟨_, _, _, -, -, ⟨h', -⟩, -⟩ := id H.body
      exact h'
    obtain ⟨_, _, _, _, _, hinfo, -, mv, fv, me, fe, arE1, arE2, arE3, xsw, hm_ea, hf_ea,
        hmi, hfi, hxw, hfull, hgr⟩ :=
      GuardPreRun.packed_export_call_info hpe
    have preG := (F.grow i pi0 ci0 ar00 w00 y0 psT0 lits0 H.path.2.1 H.tgt).trans
      (BeamcProofs.RouteB.Checker.WalkStateAt.iter_grow H.iter (BeamcProofs.RouteB.Checker.WalkStateAt.good_of_event H.event)).1
    have hres_pair := BeamcProofs.CertCheck.BifVals.bar_pair R0 CutStepGlue.gcGrows H.path.2.1 H.tgt H.hpc H.hs H.iter
      H.event (by rw [hopE]; unfold BeamcProofs.CertCheck.BarrierRow.IsArith mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB; decide)
      (by rw [hopE]; unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_MUL; decide)
      H.body seenA H.facts H.noNew F.call.lk F.call.lf F.call.stat F.call.small F.edge.wf F.edge.heap
      (by rw [eA]; exact al8) (by rw [eA]; exact hnc) hresE nn
      (argWord := fun q => if q = 0 then mv.bv else if q = 1 then fv.bv else xWord abiReal (R.T.st k.1) (q - 2))
      (fun coh e1 _ => GuardPreRun.packed_export_words S.call.xr S.call.hoff hmi hfi hxw hfull hresE nn H.facts.1
        (hgr.1.trans (gF'.1.trans preG))
        (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (hgr.trans gF') F.room) H.facts.2.2.2.1 coh (e1.trans hctx))
    obtain ⟨σ1', tr1', run', -, -, md, stop', safe, hbar⟩ := hres_pair
    obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
    rw [eσ] at md safe hbar stop'
    have noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ roots.val := by
      have h' := BeamcProofs.CertCheck.SegprodGcInline.roots_ok_noNone
        (BeamcProofs.CertCheck.GcTgtWalk.step_tree_roots
          (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps (G.chk ci0 H.hs) _ aStep haStep).2
          (hexp ▸ hstep_k))
      rwa [deref_val] at h'
    have BS' : BarStep P g ci0 y0.2.2.1.step.val cl aStep mach_verify.segprod.B_CALL_APPLY imm xs roots := by
      obtain ⟨r1, hr1, er1', -⟩ := F.rets ci0 _ cl H.call
      obtain ⟨r0, rets_cl, arc_cl, ard_cl, hr0_cl, hrets_cl, hcc_cl, hcr_cl⟩ := packed_export_call_clob hpe
      have hri_eq : cl.pA.ri = cl.pB.ri := by rw [hpA']
      rw [hri_eq] at hr0_cl
      obtain rfl : r0 = r1 := Option.some.inj (hr0_cl.symm.trans hr1)
      refine ⟨hexp ▸ hstep_k, by
        unfold certcheck_mach.barrier_collects certcheck_mach.barrier_rt_row
          mach_verify.segprod.B_CALL_APPLY
          mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB mach_verify.segprod.B_MUL
          mach_verify.segprod.B_BIFCMP
        simp,
        ⟨cl.pA, rets_cl, arc_cl, ard_cl, cl.arA, hri_eq, by rwa [← hws_eq], hcr_cl, gF'⟩, noNone, UScalar.cast .U32 r0,
        (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)).trans er1', ?_⟩
      have h := BeamcProofs.CertCheck.BarRetReg.callClobbers_onlyRets hcc_cl
      rw [hrets_cl, hws_eq] at h
      exact h
    have hsmall : nr.val < abiReal.xMax := by
      have h16 := (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hxw).2.1
      have e256 : abiReal.xMax = 256 := by simp [abiReal]
      omega
    obtain ⟨sm, sf, dm, df, hsm, hsf, hdm, hdf, -, harg_none⟩ := hinfo
    have hsm_at : (P.W g).atoms.val[m.val]? = some sm := by
      obtain ⟨lt, rfl⟩ := BeamcProofs.Lift.AtomTable.slice_index_ok hsm
      have hcm : (UScalar.cast .Usize m : Usize).val = m.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      simpa [hcm] using List.getElem?_eq_getElem lt
    have hsf_at : (P.W g).atoms.val[fn.val]? = some sf := by
      obtain ⟨lt, rfl⟩ := BeamcProofs.Lift.AtomTable.slice_index_ok hsf
      have hcf : (UScalar.cast .Usize fn : Usize).val = fn.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      simpa [hcf] using List.getElem?_eq_getElem lt
    have hnotArg : ¬ F0ArgBuiltin (P.prog.atomName m.val) (P.prog.atomName fn.val) nr.val := by
      rw [Ks.atoms g hg m.val sm hsm_at, Ks.atoms g hg fn.val sf hsf_at]
      exact arg_row_from_none_not hdm hdf harg_none
    have hnotBif : ¬ F0Builtin (P.prog.atomName m.val) (P.prog.atomName fn.val) nr.val := by
      have hna := one_op_packed_export_not_admitted hf eqc hexp (m := m) (f := fn) (n := nr) (by rw [hpA'])
      unfold mach_verify.segprod.admitted_builtin at hna
      obtain ⟨i_m, hi_m, hna⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hna
      have hcm : i_m.val = m.val := by
        have := Result.ok_injective hi_m
        rw [← this]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      have hmlt : m.val < (P.W g).atoms.val.length := (List.getElem?_eq_some_iff.mp hsm_at).1
      rw [ite_eq_right (by simp [Slice.len_val]; omega)] at hna
      obtain ⟨i_f, hi_f, hna⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hna
      have hcf : i_f.val = fn.val := by
        have := Result.ok_injective hi_f
        rw [← this]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      have hflt : fn.val < (P.W g).atoms.val.length := (List.getElem?_eq_some_iff.mp hsf_at).1
      rw [ite_eq_right (by simp [Slice.len_val]; omega)] at hna
      obtain ⟨i_m', hi_m', hna⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hna
      obtain ⟨sm', hsm', hna⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hna
      obtain ⟨dm', hdm', hna⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hna
      obtain ⟨i_f', hi_f', hna⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hna
      obtain ⟨sf', hsf', hna⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hna
      obtain ⟨df', hdf', hna⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hna
      obtain ⟨i8, hi8, hna⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hna
      have hsm_eq : sm = sm' := Result.ok_injective (by
        have e := Result.ok_injective hi_m'
        rw [← e] at hsm'
        exact hsm.symm.trans hsm')
      have hsf_eq : sf = sf' := Result.ok_injective (by
        have e := Result.ok_injective hi_f'
        rw [← e] at hsf'
        exact hsf.symm.trans hsf')
      have hdm_v : dm'.val = beamc_core.utf8Bytes sm := by
        rw [hsm_eq]; exact BeamcProofs.Sim.F0.CertBridge.deref_val hdm'
      have hdf_v : df'.val = beamc_core.utf8Bytes sf := by
        rw [hsf_eq]; exact BeamcProofs.Sim.F0.CertBridge.deref_val hdf'
      have hi8_v : i8.val = nr.val := by
        rw [← Result.ok_injective hi8]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      rw [Ks.atoms g hg m.val sm hsm_at, Ks.atoms g hg fn.val sf hsf_at]
      intro hfb
      obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hfb
      have hidx_lt : idx < BeamcProofs.Spec.f0Builtins.length := (List.getElem?_eq_some_iff.mp hidx).1
      have hcmp_eq' : ∀ {a b : Slice U8}, a.val = b.val → beam.keys.cmp_bytes a b = ok 0#i32 := by
        intro a b hab
        have e : @beam.keys.cmp_bytes = @BeamcCore.Lift.ssa.atoms.cmp_bytes := rfl
        have hlen : a.len = b.len := UScalar.eq_of_val_eq (by simp [Slice.len_val, hab])
        have hloop : ∀ (k : Nat) (j : Usize), b.len.val - j.val = k → j.val ≤ b.len.val →
            beam.keys.cmp_bytes_loop a b b.len j 0#i32 = ok 0#i32 := by
          intro k; induction k with
          | zero =>
            intro j hk hle
            unfold beam.keys.cmp_bytes_loop; rw [loop.eq_1]; dsimp only
            unfold beam.keys.cmp_bytes_loop.body
            rw [ite_eq_right (by simp only [not_lt, UScalar.le_equiv]; omega)]; simp
          | succ k ih =>
            intro j hk hle
            unfold beam.keys.cmp_bytes_loop; rw [loop.eq_1]; dsimp only
            unfold beam.keys.cmp_bytes_loop.body
            have hj : j < b.len := by simp only [UScalar.lt_equiv]; omega
            rw [ite_eq_left hj, ite_eq_left rfl]
            have hlt_b : j.val < b.val.length := by simpa [Slice.len_val] using hj
            have hlt_a : j.val < a.val.length := by rw [hab]; exact hlt_b
            rw [show Slice.index_usize a j = ok a.val[j.val] by simp [Slice.index_usize, hlt_a], bind_ok,
              show Slice.index_usize b j = ok b.val[j.val] by simp [Slice.index_usize, hlt_b], bind_ok]
            have hv : a.val[j.val] = b.val[j.val] := by
              simpa [List.getElem?_eq_getElem hlt_a, List.getElem?_eq_getElem hlt_b] using
                congrArg (fun l => l[j.val]?) hab
            rw [hv, ite_eq_right (by simp), ite_eq_right (by simp), bind_ok]
            have heq := UScalar.add_equiv j 1#usize
            have hb : j.val + (1#usize : Usize).val < 2 ^ UScalarTy.Usize.numBits := by
              have := b.len.hBounds; scalar_tac
            cases hadd : j + 1#usize with
            | ret j1 =>
              have hj1 : j1.val = j.val + 1 := by simp [hadd] at heq; exact heq.2.1
              rw [bind_ok]
              have h := ih j1 (by omega) (by omega)
              unfold beam.keys.cmp_bytes_loop at h
              have hfn : (fun x : Usize × I32 =>
                  match x with | (i1, res1) => beam.keys.cmp_bytes_loop.body a b b.len i1 res1) =
                (fun x : Usize × I32 => beam.keys.cmp_bytes_loop.body a b b.len x.1 x.2) := by
                funext ⟨_, _⟩; rfl
              rw [hfn] at h
              simp only [bind_ok]
              exact h
            | vis _ _ => exfalso; simp [hadd] at heq; exact absurd hb (by scalar_tac)
            | div => exfalso; simp [hadd] at heq
        unfold beam.keys.cmp_bytes; simp only [lift, bind_ok, hlen]
        split
        · next hlt => exact absurd hlt (by simp)
        · simp only [bind_ok, hloop _ 0#usize rfl (Nat.zero_le _)]; simp
      have hstep_f0 : ∀ (k : Nat) (j : Usize),
          j.val ≤ idx → idx - j.val = k →
          mach_verify.linear.table.f0_builtin_loop dm' df' i8 j = ok false → False := by
        intro k; induction k with
        | zero =>
          intro j hle hk hl
          have hji : j.val = idx := by omega
          unfold mach_verify.linear.table.f0_builtin_loop at hl
          rw [loop.eq_1] at hl; unfold mach_verify.linear.table.f0_builtin_loop.body at hl
          have hcnt : j.val < mach_verify.linear.table.ADMITTED_COUNT.val := by
            have : mach_verify.linear.table.ADMITTED_COUNT.val = BeamcProofs.Spec.f0Builtins.length := by
              decide +kernel
            omega
          rw [ite_eq_right (by simp only [ge_iff_le, not_le]; exact hcnt)] at hl
          obtain ⟨e, he, t, ht, rm, rf, ra⟩ := BeamcProofs.RouteB.E2.AdmittedF0.admitted_index
            (i := j) (by omega)
          rw [hji] at ht
          obtain rfl : t = (sm, sf, nr.val) := Option.some.inj (ht.symm.trans hidx)
          have hat : mach_verify.linear.table.admitted_at j dm' df' i8 = ok true := by
            unfold mach_verify.linear.table.admitted_at mach_verify.linear.table.admitted_row
            rw [he, bind_ok]
            have hae : e.arity = i8 := UScalar.eq_of_val_eq (by rw [ra, hi8_v])
            have as_b' : ∀ {β : Type} (s : Str) (g : Slice U8 → Result β),
                (do let x ← BeamcCore.CertCheck.core.str.Str.as_bytes s; g x) = g s := by
              intro β s g
              unfold BeamcCore.CertCheck.core.str.Str.as_bytes
              exact bind_tc_ok (α := Slice U8) s g
            rw [ite_eq_left hae]
            simp only [as_b', bind_ok]
            rw [hcmp_eq' (rm.trans hdm_v.symm), bind_ok, if_pos rfl,
              hcmp_eq' (rf.trans hdf_v.symm), bind_ok]
            rfl
          rw [hat, bind_ok, ite_eq_left rfl] at hl; simp at hl
        | succ k ih =>
          intro j hle hk hl
          unfold mach_verify.linear.table.f0_builtin_loop at hl
          rw [loop.eq_1] at hl; unfold mach_verify.linear.table.f0_builtin_loop.body at hl
          have hcnt : j.val < mach_verify.linear.table.ADMITTED_COUNT.val := by
            have : mach_verify.linear.table.ADMITTED_COUNT.val = BeamcProofs.Spec.f0Builtins.length := by
              decide +kernel
            omega
          rw [ite_eq_right (by simp only [ge_iff_le, not_le]; exact hcnt)] at hl
          obtain ⟨cf, hcf, hl⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl
          cases cf with
          | done r =>
            have hr_false : r = false := Result.ok_injective hl
            subst hr_false
            obtain ⟨b0, -, hcf⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcf
            cases b0 with
            | true =>
              have hr := Result.ok_injective hcf
              cases hr
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hcf
              obtain ⟨_, -, hcf⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcf
              cases Result.ok_injective hcf
          | cont j1 =>
            obtain ⟨b0, -, hcf⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcf
            cases b0 with
            | true => cases Result.ok_injective hcf
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hcf
              obtain ⟨j1', hj1', hcf⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcf
              have ej : j1' = j1 := by cases Result.ok_injective hcf; rfl
              subst ej
              have hj1v : j1'.val = j.val + 1 := by
                have heq := UScalar.add_equiv j 1#usize
                simp [hj1'] at heq; exact heq.2.1
              exact ih j1' (by omega) (by omega) hl
      exact hstep_f0 idx 0#usize (Nat.zero_le _) (Nat.sub_zero _) hna
    rcases hbar with ⟨b', k', sb', ins', key', pr', hop0, hbimm, hlen0, -, resTy0, -, fin0, -⟩ | ⟨hop0, -⟩ | ⟨hop0, -⟩ | ⟨hop0, -⟩ |
      ⟨hop0, himm0, b, jj, sb, dst, mB, fnB, bargs, vs, hlen, bRow, tyB, reprB, hmR, hfR⟩
    · rw [hopE] at hop0
      have hkey := pr'.hkey
      unfold certcheck_mach.path_check.barrier_key at hkey
      cases ins' <;> simp only [mach_verify.segprod.B_CALL_APPLY] at hkey ⊢ <;>
        (try exact absurd (Result.ok_injective hkey) (by simp))
      · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        have e := Option.some.inj (Result.ok_injective hkey)
        rw [← e] at hop0
        dsimp only at hop0
        unfold certcheck_mach.path_check.B_ADD mach_verify.segprod.B_CALL_APPLY at hop0
        cases hop0
      · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        have e := Option.some.inj (Result.ok_injective hkey)
        rw [← e] at hop0
        dsimp only at hop0
        unfold certcheck_mach.path_check.B_SUB mach_verify.segprod.B_CALL_APPLY at hop0
        cases hop0
      · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        have e := Option.some.inj (Result.ok_injective hkey)
        rw [← e] at hop0
        dsimp only at hop0
        unfold certcheck_mach.path_check.B_MUL mach_verify.segprod.B_CALL_APPLY at hop0
        cases hop0
      · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        have e := Option.some.inj (Result.ok_injective hkey)
        rw [← e] at hop0
        dsimp only at hop0
        unfold certcheck_mach.path_check.B_CALL_DIRECT mach_verify.segprod.B_CALL_APPLY at hop0
        cases hop0
      · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        have e := Option.some.inj (Result.ok_injective hkey)
        rw [← e] at hop0
        dsimp only at hop0
        unfold certcheck_mach.path_check.B_CALL_BIF mach_verify.segprod.B_CALL_APPLY at hop0
        cases hop0
      · have hkey_eq : key'.1 = certcheck_mach.path_check.B_CALL_APPLY := by
          have : mach_verify.segprod.B_CALL_APPLY = key'.1 := hop0
          rw [← this]
          unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_CALL_APPLY
          rfl
        obtain ⟨dst, mV, fV, us, vm, vf, vs, cRow, heq_ins, -, hkus_sub, hty_k, hrd_k⟩ :=
          pr'.callApply hkey_eq (by
            rintro d' m' fn' us' eg' h_eq
            injection h_eq with _ _ _ _ hexc
            subst hexc
            have hk' := pr'.hkey
            unfold certcheck_mach.path_check.barrier_key at hk'
            obtain ⟨_, -, hk'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk'
            obtain ⟨_, -, hk'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk'
            obtain ⟨_, -, hk'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk'
            obtain ⟨ei, hei, hk'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk'
            unfold certcheck_mach.path_check.exit_block at hei
            have hei_eq : ei = eg' := (Result.ok_injective hei).symm
            subst ei
            obtain ⟨blk, rws, hb', hbe, hcode⟩ := pr'.code
            obtain rfl : sb' = blk := Option.some.inj (pr'.hb.symm.trans hb')
            obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
            obtain ⟨rw', hrw, lowered⟩ := fwd k' _ pr'.hk
            unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt at lowered
            rw [show BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge (.CallApply _ _ _ _ (some eg')) =
              some (.CallApply _ _ _ _ none, eg') from rfl] at lowered
            dsimp only at lowered
            cases het : BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget (P.X g).f (P.X g).base eg' with
            | none =>
              rw [het] at lowered
              simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.bifFailure] at lowered
            | some hnd =>
              obtain ⟨blkE, hblkE, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget_in_func het
              have hltE : eg'.val < (P.X g).f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblkE).1
              have hsmE : (P.X g).f.blocks.val.length < 2 ^ 32 := F.call.small
              have hnvE : ssa_sym.sym.NONE.val = 4294967295 := BeamcProofs.CertCheck.Coh.none_val
              have hneE : (eg' != ssa_sym.sym.NONE) = true :=
                bne_iff_ne.mpr (fun he => by have := congrArg UScalar.val he; omega)
              rw [if_pos hneE] at hk'
              obtain ⟨im', him', hk'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk'
              have eK := Option.some.inj (Result.ok_injective hk')
              have hp := BeamcProofs.Ssa.push_ok _ _ _ him'
              have hnil : key'.2.1.val = [] := hbimm.symm.trans (hii.trans himm)
              rw [← eK, hp] at hnil; simp at hnil) F.edge.wf md (BeamcProofs.SsaSym.Ext.safeFrom_now safe)
        have resTyC : ∀ bar, ps0.bars.val[psT0.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
            arA.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term :=
          resTy0 (by rw [heq_ins]; intro _ _ _ h; cases h) (fun d hd => by
            rw [heq_ins] at hd
            obtain rfl : d = dst := by simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hd
            exact cRow.ty) (F.fwd ci0 H.hs) _ H.path.2.2.1 H.facts2.2.2.1
        have hrepr_all := fin0 (vm :: vf :: vs) (by intros; simp) hkus_sub hty_k hrd_k
        have hmv_w : mv.bv = BitVec.ofNat 64 (BeamcProofs.Spec.encodeAtom m.val).toNat := by
          apply BitVec.eq_of_toNat_eq
          have h1 := encode_atom_val hm_ea
          have hm_lt64 : m.val * 64 + 11 < 2 ^ 64 := by have := m.hBounds; scalar_tac
          change mv.val = ((m.val * 64 + 11) % 2 ^ 64) % 2 ^ 64
          rw [Nat.mod_eq_of_lt hm_lt64, Nat.mod_eq_of_lt hm_lt64, h1]
        have hfv_w : fv.bv = BitVec.ofNat 64 (BeamcProofs.Spec.encodeAtom fn.val).toNat := by
          apply BitVec.eq_of_toNat_eq
          have h1 := encode_atom_val hf_ea
          have hf_lt64 : fn.val * 64 + 11 < 2 ^ 64 := by have := fn.hBounds; scalar_tac
          change fv.val = ((fn.val * 64 + 11) % 2 ^ 64) % 2 ^ 64
          rw [Nat.mod_eq_of_lt hf_lt64, Nat.mod_eq_of_lt hf_lt64, h1]
        have h0_lt : 0 < args0.val.length := by
          have := List.Forall₂.length_eq hrepr_all; simp at this; omega
        have h1_lt : 1 < args0.val.length := by
          have := List.Forall₂.length_eq hrepr_all; simp at this; omega
        have hvm_eq : vm = .atom m.val := by
          have hget := (List.forall₂_iff_get.mp hrepr_all).2 0 (by simp [h0_lt]) (by simp)
          have hget' : FullRepr (heapView P.arch P.prog (R.T.st k.1)) mv.bv vm := by
            rw [eA, eP] at hget; simpa using hget
          rw [hmv_w] at hget'
          exact BeamcProofs.Sim.FullRepr.functional hget' (BeamcProofs.Sim.fullRepr_atom m.hBounds)
        have hvf_eq : vf = .atom fn.val := by
          have hget := (List.forall₂_iff_get.mp hrepr_all).2 1 (by simp [h1_lt]) (by simp)
          have hget' : FullRepr (heapView P.arch P.prog (R.T.st k.1)) fv.bv vf := by
            rw [eA, eP] at hget; simpa using hget
          rw [hfv_w] at hget'
          exact BeamcProofs.Sim.FullRepr.functional hget' (BeamcProofs.Sim.fullRepr_atom fn.hBounds)
        subst hvm_eq hvf_eq
        have hlen_all : args0.val.length = 2 + vs.length := by
          have := List.Forall₂.length_eq hrepr_all; simp at this; omega
        have hlen_b : us.val.length = nr.val := by
          have h1 := (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hxw).1
          have h2 := (BeamcProofs.CertCheck.SameArgs.resolveAll_good R0 hresE).1
          rw [deref_val, hfull] at h2
          simp only [List.length_append, List.length_cons, List.length_nil] at h2
          have h3 := (BeamcProofs.CertCheck.SameArgs.reads_at cRow.args).1
          omega
        have reprB' : ArgsRepr (heapView P.arch P.prog (movePc (R.T.st k.1) cl.pos.val))
            ((List.range us.val.length).map fun q => xWord abiReal (movePc (R.T.st k.1) cl.pos.val) q) vs := by
          have hlen_vs : us.val.length = vs.length := by
            have := (BeamcProofs.CertCheck.SameArgs.reads_at cRow.args).1
            simpa using this.symm
          refine List.forall₂_iff_get.mpr ⟨by simp [hlen_vs], fun q h1q h2q => ?_⟩
          have hq : 2 + q < args0.val.length := by simp at h1q; omega
          have hget := (List.forall₂_iff_get.mp hrepr_all).2 (2 + q) (by simp [hq]) (by simp; omega)
          have h0q : 2 + q ≠ 0 := by omega
          have h1q' : 2 + q ≠ 1 := by omega
          rw [eA, eP] at hget
          have hget' : FullRepr (heapView P.arch P.prog (R.T.st k.1)) (xWord abiReal (R.T.st k.1) q) vs[q] := by
            simpa [h0q, h1q', Nat.add_sub_cancel_left] using hget
          have hx_eq : xWord abiReal (movePc (R.T.st k.1) cl.pos.val) q = xWord abiReal (R.T.st k.1) q :=
            xWord_congr rfl rfl q
          have hv_eq : heapView P.arch P.prog (movePc (R.T.st k.1) cl.pos.val) = heapView P.arch P.prog (R.T.st k.1) :=
            MachEv.heapView_congr rfl rfl rfl
          simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
          rw [hv_eq, hx_eq]
          exact hget'
        exact ⟨aStep, b', k', sb', dst, m, fn, us, vs, haStep, by unfold mach_verify.segprod.B_CALL_APPLY at BS'; exact BS', run, stop, md, safe,
          .inr ⟨mV, fV, cRow⟩, cRow.ty, resTyC, reprB', hlen_b, rfl, rfl, hsmall, hnotBif, hnotArg⟩
      · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        have e := Option.some.inj (Result.ok_injective hkey)
        rw [← e] at hop0
        dsimp only at hop0
        unfold certcheck_mach.path_check.B_SEND mach_verify.segprod.B_CALL_APPLY at hop0
        cases hop0
      · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        have e := Option.some.inj (Result.ok_injective hkey)
        rw [← e] at hop0
        dsimp only at hop0
        unfold certcheck_mach.path_check.B_MAKE_FUN mach_verify.segprod.B_CALL_APPLY at hop0
        cases hop0
      · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        have e := Option.some.inj (Result.ok_injective hkey)
        rw [← e] at hop0
        dsimp only at hop0
        unfold certcheck_mach.path_check.B_CALL_FUN mach_verify.segprod.B_CALL_APPLY at hop0
        cases hop0
      · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        split at hkey
        · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          split at hkey
          · cases Result.ok_injective hkey
          · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
            have e := Option.some.inj (Result.ok_injective hkey)
            rw [← e] at hop0
            dsimp only at hop0
            unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_CALL_APPLY at hop0
            cases hop0
        · cases Result.ok_injective hkey
    · rw [hopE] at hop0; unfold certcheck_mach.path_check.B_CALL_BIF mach_verify.segprod.B_CALL_APPLY at hop0; cases hop0
    · rw [hopE] at hop0; unfold certcheck_mach.path_check.B_TAIL_APPLY mach_verify.segprod.B_CALL_APPLY at hop0; cases hop0
    · rw [hopE] at hop0; unfold certcheck_mach.path_check.B_TAIL_FUN mach_verify.segprod.B_CALL_APPLY at hop0; cases hop0
    · have hm_eq : mB = m := by
        have hmw : mv.val = m.val * 64 + 11 := by
          unfold abi.encode_atom abi.TAG_ATOM abi.IMMED2_SHIFT at hm_ea
          simp only [lift, bind_ok] at hm_ea
          obtain ⟨t1, ht1, hm_ea⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm_ea
          have hmv : t1 ||| 11#u64 = mv := Result.ok_injective hm_ea
          have ht1v : t1.val = m.val * 64 := by
            have hbv := congrArg UScalar.val (Result.ok_injective ht1)
            have hc : (UScalar.cast .U64 m : U64).val = m.val :=
              UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
            have hm_lt : m.val * 64 < 2 ^ 64 := by have := m.hBounds; scalar_tac
            rw [← hbv]
            have hsh : (UScalar.cast .U64 m : U64).bv.shiftLeft 6 = (UScalar.cast .U64 m : U64).bv <<< 6 := rfl
            change ((UScalar.cast .U64 m : U64).bv.shiftLeft 6).toNat = m.val * 64
            rw [hsh, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
            change ((UScalar.cast .U64 m : U64).val * 2 ^ 6) % 2 ^ 64 = m.val * 64
            rw [hc]
            exact Nat.mod_eq_of_lt hm_lt
          rw [← hmv, UScalar.val_or, ht1v]
          have hdisj : (11 : Nat) < 2 ^ 6 := by decide
          rw [show (11#u64 : U64).val = 11 from rfl,
            show m.val * 64 = 2 ^ 6 * m.val by omega]
          exact (Nat.two_pow_add_eq_or_of_lt hdisj m.val).symm
        have hm_eq_nat : mB.val = m.val := by
          have h1 : (if 0 = 0 then mv.bv else if 0 = 1 then fv.bv else xWord abiReal (R.T.st k.1) (0 - 2)) = mv.bv := rfl
          rw [h1] at hmR
          have hmv_w : mv.bv = BitVec.ofNat 64 (BeamcProofs.Spec.encodeAtom m.val).toNat := by
            apply BitVec.eq_of_toNat_eq
            have hm_lt64 : m.val * 64 + 11 < 2 ^ 64 := by have := m.hBounds; scalar_tac
            change mv.val = ((m.val * 64 + 11) % 2 ^ 64) % 2 ^ 64
            rw [Nat.mod_eq_of_lt hm_lt64, Nat.mod_eq_of_lt hm_lt64, hmw]
          rw [hmv_w] at hmR
          exact BeamcProofs.Spec.FullVal.atom.inj
            (BeamcProofs.Sim.FullRepr.functional hmR (BeamcProofs.Sim.fullRepr_atom m.hBounds))
        exact UScalar.eq_of_val_eq hm_eq_nat
      have hf_eq : fnB = fn := by
        have hfw : fv.val = fn.val * 64 + 11 := by
          unfold abi.encode_atom abi.TAG_ATOM abi.IMMED2_SHIFT at hf_ea
          simp only [lift, bind_ok] at hf_ea
          obtain ⟨t1, ht1, hf_ea⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hf_ea
          have hfv : t1 ||| 11#u64 = fv := Result.ok_injective hf_ea
          have ht1v : t1.val = fn.val * 64 := by
            have hbv := congrArg UScalar.val (Result.ok_injective ht1)
            have hc : (UScalar.cast .U64 fn : U64).val = fn.val :=
              UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
            have hf_lt : fn.val * 64 < 2 ^ 64 := by have := fn.hBounds; scalar_tac
            rw [← hbv]
            have hsh : (UScalar.cast .U64 fn : U64).bv.shiftLeft 6 = (UScalar.cast .U64 fn : U64).bv <<< 6 := rfl
            change ((UScalar.cast .U64 fn : U64).bv.shiftLeft 6).toNat = fn.val * 64
            rw [hsh, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
            change ((UScalar.cast .U64 fn : U64).val * 2 ^ 6) % 2 ^ 64 = fn.val * 64
            rw [hc]
            exact Nat.mod_eq_of_lt hf_lt
          rw [← hfv, UScalar.val_or, ht1v]
          have hdisj : (11 : Nat) < 2 ^ 6 := by decide
          rw [show (11#u64 : U64).val = 11 from rfl,
            show fn.val * 64 = 2 ^ 6 * fn.val by omega]
          exact (Nat.two_pow_add_eq_or_of_lt hdisj fn.val).symm
        have hf_eq_nat : fnB.val = fn.val := by
          have h1 : (if 1 = 0 then mv.bv else if 1 = 1 then fv.bv else xWord abiReal (R.T.st k.1) (1 - 2)) = fv.bv := rfl
          rw [h1] at hfR
          have hfv_w : fv.bv = BitVec.ofNat 64 (BeamcProofs.Spec.encodeAtom fn.val).toNat := by
            apply BitVec.eq_of_toNat_eq
            have hf_lt64 : fn.val * 64 + 11 < 2 ^ 64 := by have := fn.hBounds; scalar_tac
            change fv.val = ((fn.val * 64 + 11) % 2 ^ 64) % 2 ^ 64
            rw [Nat.mod_eq_of_lt hf_lt64, Nat.mod_eq_of_lt hf_lt64, hfw]
          rw [hfv_w] at hfR
          exact BeamcProofs.Spec.FullVal.atom.inj
            (BeamcProofs.Sim.FullRepr.functional hfR (BeamcProofs.Sim.fullRepr_atom fn.hBounds))
        exact UScalar.eq_of_val_eq hf_eq_nat
      have reprB' : ArgsRepr (heapView P.arch P.prog (movePc (R.T.st k.1) cl.pos.val))
          ((List.range bargs.val.length).map fun q => xWord abiReal (movePc (R.T.st k.1) cl.pos.val) q) vs := by
        rw [eA, eP] at reprB
        have hmap : ((List.range bargs.val.length).map fun q =>
            if q + 2 = 0 then mv.bv else if q + 2 = 1 then fv.bv else xWord abiReal (R.T.st k.1) (q + 2 - 2)) =
          ((List.range bargs.val.length).map fun q => xWord abiReal (movePc (R.T.st k.1) cl.pos.val) q) := by
          apply List.map_congr_left
          intro q _
          have h0 : q + 2 ≠ 0 := by omega
          have h1 : q + 2 ≠ 1 := by omega
          simp [h0, h1, movePc]
          exact xWord_congr rfl rfl q
        simp only [hmap, Nat.add_comm] at reprB
        exact reprB
      have hlen_b : bargs.val.length = nr.val := by
        have h1 := (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hxw).1
        have h2 := (BeamcProofs.CertCheck.SameArgs.resolveAll_good R0 hresE).1
        rw [deref_val, hfull] at h2
        simp only [List.length_append, List.length_cons, List.length_nil] at h2
        omega
      exact ⟨aStep, b, jj, sb, dst, mB, fnB, bargs, vs, haStep, BS', run, stop, md, safe, .inl bRow,
        bRow.ty, tyB (F.fwd ci0 H.hs) _ H.path.2.2.1 H.facts2.2.2.1, reprB', hlen_b, hm_eq, hf_eq, hsmall, hnotBif, hnotArg⟩
  have free : σ1.frame.caught = none := by
    have pos := BeamcProofs.RouteB.Checker.StackRun.pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk
    rcases srcRow with bRow | ⟨mV, fV, cRow⟩
    · obtain ⟨rq, qq, h1', h2'⟩ := BeamcProofs.CertCheck.CaughtPos.row_at bRow.code bRow.hb bRow.hk
      have at_ : (P.code.blocks σ1.currentModule)[σ1.frame.point.pc]? = some rq := by
        rw [← e5, md, bRow.pc]; exact h1'
      have erq : rq = .control (.callImport mB.val fnB.val
          (bargs.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry))
          (.keep (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot (P.X g).entry dst))) := by
        simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] using h2'.symm
      rw [erq] at at_
      refine pos.none_at_row at_ ?_ ?_ ?_ <;> intro h' <;>
        first | (cases h'; done) | (intro _ h'; cases h'; done) | (intro h'; cases h'; done)
    · obtain ⟨rq, qq, h1', h2'⟩ := BeamcProofs.CertCheck.CaughtPos.row_at cRow.code cRow.hb cRow.hk
      have at_ : (P.code.blocks σ1.currentModule)[σ1.frame.point.pc]? = some rq := by
        rw [← e5, md, cRow.pc]; exact h1'
      have erq : rq = .control (.callApply
          (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry mV)
          (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry fV)
          (bargs.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry))
          (.keep (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot (P.X g).entry dst))) := by
        simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] using h2'.symm
      rw [erq] at at_
      refine pos.none_at_row at_ ?_ ?_ ?_ <;> intro h' <;>
        first | (cases h'; done) | (intro _ h'; cases h'; done) | (intro h'; cases h'; done)
  have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
    obtain ⟨_, _, _, _, _, -, -, hcr, -⟩ := BS.clob
    have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BS.noNone
      fun h' => S.ret.fc.noSave0 g (by rw [frame, h']; rfl)
    rw [x86] at fr
    exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H haStep' BS.kind BS.col fr
  have up1 : dep g (cl.pos.val + 1) = true := by
    have u3 := cs.run.depth.callInd _ _ _ _ ((opP _).trans o3)
    have u2 := (cs.run.depth.next _ _ _ ((opP _).trans o2) (by unfold BeamcProofs.Top.DepthKeeping; simp)).symm.trans u3
    exact (cs.run.depth.next _ _ _ ((opP _).trans o1) (by unfold BeamcProofs.Top.DepthKeeping; simp)).symm.trans u2
  have stepSrc : ∃ ev0, eraseInternalEvents ev0 = [] ∧
      FullSsa.step (P.X g).runtime (P.X g).code σ1 =
        TracedStep.prepend ((σ1.charge (P.X g).runtime 1).1 ++ ev0)
          (invokeExport (P.X g).runtime (P.X g).code.exports (P.X g).code.funs
            { σ1 with process := (σ1.charge (P.X g).runtime 1).2.process } mB.val fnB.val vs
            (.keep (slot (P.X g).entry dst))) := by
    rcases srcRow with bRow | ⟨mV, fV, cRow⟩
    · refine ⟨[], rfl, ?_⟩
      simpa [callExt, List.append_nil, State.charge] using callBifApplyRow_step bRow md
    · refine ⟨[.evApply mB.val fnB.val vs], rfl, ?_⟩
      rw [callApplyRow_step cRow md, BeamcProofs.RouteB.Checker.ApplyUnwrapRow.apply_atoms]
      cases hinv : invokeExport (P.X g).runtime (P.X g).code.exports (P.X g).code.funs
          (σ1.charge (P.X g).runtime 1).2 mB.val fnB.val vs (.keep (slot (P.X g).entry dst)) <;>
        simp [State.charge] at hinv ⊢ <;>
        simp [TracedStep.prepend, hinv, List.append_assoc]
  by_cases raised : ∃ q, k.1 ≤ q ∧ q < k'.1 ∧ R.T.st q = movePc (R.T.st k.1) cl.pos.val ∧ AtResolver P (R.T.st q) ∧
      (R.T.st (q + 1)).m.regs P.arch.retReg = 0
  · obtain ⟨q, -, hkq, hsq, atR, hz⟩ := raised
    rw [hsq] at atR
    have hcalS : P.tbl.calleeAt P.prog (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc =
        some (.thunk .applyMfaPacked) := by
      rw [ft]; exact hcal
    have satq := (BeamcProofs.Sim.F0.step_call' (by rw [hsq]; exact hcalS) (R.T.step q (hin'.le hkq))).2
    rw [hsq] at satq
    obtain ⟨w₁, -, hna_outer, hh⟩ := resolver_holds satq Ks.sem key small
    have hn : RaiseLand.StackLand P.code σ1 := stack.2.2.2.2.1.keep pk.handlers pk.stack
    have hnone : exportOf m.val fn.val nr.val = none := by
      rw [ite_eq_right (fun h' => h'.elim notBif notArg)] at hh
      cases he : exportOf m.val fn.val nr.val with
      | none => rfl
      | some w =>
        rw [he] at hh
        exact absurd (hh.2.2.1.symm.trans hz) (AL.nonzero _ _ _ _ he)
    have notFirst : ¬ P.prog.bifFirst m.val fn.val nr.val := by
      rw [ite_eq_right (fun h' => h'.elim notBif notArg), hnone] at hh
      exact hh.2.2.2.2
    have hundef : P.code.exports mB.val fnB.val vs.length = .undefined := by
      have hlen_eq : vs.length = nr.val := (List.Forall₂.length_eq reprB).symm.trans (by simpa using hlenP)
      rw [hmodB, hfnB, hlen_eq]
      exact AL.missing _ _ _ notBif hnone notFirst
    have hsite : ResolverSite P abiReal (movePc (R.T.st k.1) cl.pos.val) σ1 := by
      refine ⟨atR, (by
        rintro ⟨-, q', hq', hrh⟩
        have hfn : (movePc (R.T.st k.1) cl.pos.val).func = g := ft
        rw [hfn] at hrh
        have hqp : q' = cl.pos := UScalar.eq_of_val_eq hq'.symm
        rw [hqp] at hrh
        obtain ⟨-, l1, -, -, -, hjcc, -, -, -⟩ := BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec hrh
        rw [o2] at hjcc
        cases hjcc
        have hpb := BeamcProofs.RouteB.Checker.ResolverTgt.resolver_prop hres' o2
        have ok' := (F.table.inv ci A.bar.1).ok _ _ A.call
        have hlp0 := ok'.pb.1
        rw [ok'.pb.2.labelPos] at hlp0
        exact BeamcProofs.RouteB.Checker.RtOutResolver.not_prop_of_resolver_handler_call hrh
          o2 hlp0 F.table.below F.table.uniq hpb), ?_, RetSiteOf.not_stepAt_resolver (by rw [ft]; exact F.table) S.uniq atR, fun cal h' => ?_⟩
      · obtain ⟨ops, pcs, h1', h2', h3', h4', h5', h6'⟩ := AL.codePacked g hg _ _ cl A.call f n hcop hf op imm xs roots ws hr hexp
        exact ⟨ops, pcs, ⟨h1', by rw [ft]; exact h2', by rw [ft]; exact h3',
          by rw [show (movePc (R.T.st k.1) cl.pos.val).m.pc = cl.pos.val from rfl]; exact h4',
          stack.1.2, callers k.1 cl.pos.val (.thunk .applyMfaPacked) hin (by rw [fk]; exact hcal) (by nofun)⟩,
          h5', by rw [show (movePc (R.T.st k.1) cl.pos.val).m.pc = cl.pos.val from rfl]; exact h6'⟩
      obtain rfl : cal = .thunk .applyMfaPacked := Option.some.inj (h'.symm.trans hcalS)
      refine ⟨by rw [Ks.sem]; nofun, fun tr σt' sat' => ?_⟩
      obtain ⟨w₁', -, hna_pre, hh'⟩ := resolver_holds sat' Ks.sem key small
      rw [ite_eq_right (fun h'' => h''.elim notBif notArg), hnone] at hh'
      obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ1 (P.X g).runtime 1
      obtain ⟨ev0, hev0, hstepS⟩ := stepSrc
      have rz : RaiseFrom.RaisesFrom P.runtime P.code σ1 ((σ1.charge P.runtime 1).1 ++ ev0) ⟨.error, .atom atomUndef, .nil⟩
          { σ1 with process := (σ1.charge P.runtime 1).2.process } := by
        have hna_src : (P.X g).runtime.isApply mB.val fnB.val vs.length = false := by
          have hlen_eq : vs.length = nr.val := (List.Forall₂.length_eq reprB).symm.trans (by simpa using hlenP)
          rw [hmodB, hfnB, hlen_eq, e4, ← AL.applies]
          rw [Bool.eq_false_iff]; intro ht; exact hna_pre (MachEv.Prog.isApply_iff.mp ht)
        refine BeamcProofs.RouteB.Checker.RaiseFrom.low_of_unwind ?_ hn.frame
        rw [← e4, ← e5, hstepS]
        unfold invokeExport invokeResolved
        simp [hna_src, e5, hundef, State.raise, State.charge, TracedStep.prepend]
      refine ⟨hh'.2.2.1, ⟨.error, .atom atomUndef, .nil⟩, _, _, ?_, rz, hh'.2.2.2.1⟩
      rw [hh'.1, eraseInternalEvents_append, BeamcProofs.CertCheck.TailVals.charge_erase σ1 1, hev0]
      rfl
    refine .resolver (hsite) fun q' hq' hkq' => ?_
    have hin1 : InLen R.T.len (q' + 1) := hkq' ▸ hin'
    have satq' := (BeamcProofs.Sim.F0.step_call' (by rw [hq']; exact hcalS) (R.T.step q' hin1)).2
    rw [hq'] at satq'
    have cbq := CallContract.rowSat_callBack satq' next hereS.extra
    have hereq : RunHere P dep (R.T.st (q' + 1)) := here _ hin1 cbq.running
    have fq : (R.T.st (q' + 1)).func = g := cbq.func.trans fk
    have pq : (R.T.st (q' + 1)).m.pc = cl.pos.val + 1 := cbq.pc
    have upq : dep (R.T.st (q' + 1)).func (R.T.st (q' + 1)).m.pc = true := by rw [fq, pq]; exact up1
    have ownq : ∀ a', SiteOk P.arch abiReal P.prog a' →
        Kept P.arch abiReal P.prog a' (movePc (R.T.st k.1) cl.pos.val) →
        Kept P.arch abiReal P.prog a' (R.T.st (q' + 1)) := fun a' sa ka => by
      have fc := S.ret.fc
      have sat' := satq'
      rw [x86] at fc sa ka sat' ⊢
      exact KeptStep.kept_row cs.run cs.probe (tblFacts_of S) (limFacts_of S) fc hereS.frames hereS.probe
        hereq.probe hereS.heap.sep hereS.extra hcalS next (by rw [Ks.sem]; rfl) sat' sa ka
    obtain ⟨c1, c2, c3, -⟩ := charge_keeps σ1 P.runtime 1
    obtain ⟨ev0, hev0, hstepS⟩ := stepSrc
    have rz : RaiseFrom.RaisesFrom P.runtime P.code σ1 ((σ1.charge P.runtime 1).1 ++ ev0) ⟨.error, .atom atomUndef, .nil⟩
        { σ1 with process := (σ1.charge P.runtime 1).2.process } := by
      have hna_src : (P.X g).runtime.isApply mB.val fnB.val vs.length = false := by
        have hlen_eq : vs.length = nr.val := (List.Forall₂.length_eq reprB).symm.trans (by simpa using hlenP)
        rw [hmodB, hfnB, hlen_eq, e4, ← AL.applies]
        rw [Bool.eq_false_iff]; intro ht; exact hna_outer (MachEv.Prog.isApply_iff.mp ht)
      refine BeamcProofs.RouteB.Checker.RaiseFrom.low_of_unwind ?_ hn.frame
      rw [← e4, ← e5, hstepS]
      unfold invokeExport invokeResolved
      simp [hna_src, e5, hundef, State.raise, State.charge, TracedStep.prepend]
    have stackq : StackR P abiReal R row ks { σ1 with process := (σ1.charge P.runtime 1).2.process } (R.T.st (q' + 1)) :=
      stack_past S x86 BL (hpid k.1 hin) rfl hereS next (by rw [Ks.sem]; nofun) (by rw [Ks.sem]; rfl) satq'
        ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩ ownq stack pk rfl id free (.of_eq rfl)
        fun w₂ h' => effect_of_quiet (pk.trans ⟨c1, c2, c3, rfl, id, fun _ => id⟩) (by
          rw [Ks.sem] at h'
          obtain ⟨m', f', a', key', hh'⟩ := h'
          rw [key] at key'; cases key'
          rw [ite_eq_left small] at hh'
          obtain ⟨-, -, hh'⟩ := hh'
          rw [ite_eq_right (fun h'' => h''.elim notBif notArg), hnone] at hh'
          exact hh'.2.1)
    have entq := GcRun.entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcalS next satq' homes
      (fun h' => by rw [coll] at h'; cases h') stack.2.1 csrs
    have len : (R.T.st k.1).frames.length ≤ (R.T.st k'.1).frames.length := by
      rw [hkq']; exact Nat.le_of_eq (congrArg List.length cbq.frames).symm
    have pendq := Pending.pend_hop S.ret.nr r.B hop len pend
    rw [hkq'] at pendq
    exact unwStacked_here S x86 cs hereq (.inl upq) rz rfl (by rw [← e4, ← e5]; exact safe) stackq entq pendq
  -- the resolver returned an export's x-entry
  have ret : ∀ q, k.1 ≤ q → q < k'.1 → R.T.st q = movePc (R.T.st k.1) cl.pos.val → AtResolver P (R.T.st q) →
      (R.T.st (q + 1)).m.regs P.arch.retReg ≠ 0 := fun q h1 h2 h3 h4 h5 => raised ⟨q, h1, h2, h3, h4, h5⟩
  obtain ⟨j, K, hkj⟩ := span_resolver (τ := trajOf R) r.frames r.pc S.prod F.table S.shared hg S.thunk
    (cutLabels_of (S.facts g hg) F.entry) hlt hin' hB nB br fk ab ho (.inl hres') ret
  have hi1 : InLen R.T.len (j + 1) := hin'.le (by omega)
  have hi3 : InLen R.T.len (j + 3) := hin'.le (by omega)
  have hi4 : InLen R.T.len (j + 4) := hin'.le (by omega)
  have lo := K.lo
  have hj : R.T.st j = movePc (R.T.st k.1) cl.pos.val := K.here
  have f3 : (R.T.st (j + 3)).func = g := K.func3
  have p3 : (R.T.st (j + 3)).m.pc = cl.pos.val + 3 := K.pc3
  have hop3 : P.prog.opAt (R.T.st (j + 3)).func (R.T.st (j + 3)).m.pc = some (.CallInd (P.W g).p0.ri.cret n1) := by
    rw [f3, p3, opP]; exact o3
  have mid : ∀ q, j < q → q < j + 4 → Mid P (R.T.st q) := by
    intro q h1' h2'
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2') with h2' | rfl
    · exact K.mid q h1' h2'
    · exact ⟨_, hop3, .inr (.inl ⟨_, _, rfl⟩)⟩
  obtain ⟨mc, e3, mr, mm, -⟩ := check_run S hg fk hi3 K o1 o2
  have sat := (BeamcProofs.Sim.F0.step_call' (c := .thunk .applyMfaPacked) (by rw [hj, ft]; exact hcal)
    (R.T.step j hi1)).2
  rw [hj] at sat
  have PP : Past P.prog (R.T.st (j + 1)) (R.T.st (j + 3)) := by rw [e3]; exact past_check mr mm
  have cb0 := CallContract.rowSat_callBack sat next hereS.extra
  have run3 : (R.T.st (j + 3)).outcome = .running := PP.outcome.trans cb0.running
  have here3 : RunHere P dep (R.T.st (j + 3)) := here (j + 3) hi3 run3
  have fr3 : (R.T.st (j + 3)).frames = (R.T.st k.1).frames := PP.frames.trans cb0.frames
  have view13 : heapView P.arch P.prog (R.T.st (j + 3)) = heapView P.arch P.prog (R.T.st (j + 1)) := by
    rw [x86]; exact PP.view
  have xw13 : ∀ q, xWord abiReal (R.T.st (j + 3)) q = xWord abiReal (R.T.st (j + 1)) q :=
    xWord_congr (by rw [e3]; exact mm) PP.proc
  obtain ⟨w₁, hh⟩ := resolver_holds sat Ks.sem key small
  obtain ⟨wExp, hew, hr1, htr, hkeepX, notBif'⟩ : ∃ wExp, exportOf m.val fn.val nr.val = some wExp ∧
      (R.T.st (j + 1)).m.regs P.arch.retReg = wExp ∧ R.T.ev j = [] ∧
      (∀ i < nr.val, ∀ v, FullRepr (heapView P.arch P.prog (movePc (R.T.st k.1) cl.pos.val))
          (xWord abiReal (movePc (R.T.st k.1) cl.pos.val) i) v →
        FullRepr (heapView P.arch P.prog (R.T.st (j + 1))) (xWord abiReal (R.T.st (j + 1)) i) v) ∧
      ¬ F0Builtin (P.prog.atomName m.val) (P.prog.atomName fn.val) nr.val := by
    unfold MachEv.resolveMfa at hh
    have hh2 := hh.2.2
    rw [ite_eq_right (fun h' => h'.elim notBif notArg)] at hh2
    cases he' : exportOf m.val fn.val nr.val with
    | none =>
      rw [he'] at hh2
      exact absurd hh2.2.2.1 (ret j lo (by omega) hj K.res.1)
    | some w =>
      rw [he'] at hh2
      exact ⟨w, rfl, hh2.2.2.1, hh2.1, hh2.2.2.2, notBif⟩
  obtain ⟨h, hh1, at_, hmE, hexpC, hlenE, htermsP⟩ := AL.function m.val fn.val nr.val wExp notBif hew
  have En := S.enter h hh1
  obtain ⟨x1, x2, -, x4, x5, x6⟩ := S.shared h hh1
  have up3 : dep (R.T.st (j + 3)).func (R.T.st (j + 3)).m.pc = true := by
    rw [f3, p3]; exact cs.run.depth.callInd _ _ _ _ ((opP _).trans o3)
  have top3 : ((R.T.st (j + 3)).m.regs 4).toNat ≤ (R.T.st (j + 3)).stackTop.toNat := by
    have h1' := here3.frames.chain.top
    have h2' : ((R.T.st (j + 3)).m.regs 4).toNat ≤ RunFrames.entrySlot P.prog dep (R.T.st (j + 3)) := by
      unfold RunFrames.entrySlot; exact Nat.le_add_right _ _
    omega
  have edge : MachEvStep P.arch abiReal P.prog P.tbl P.runtime (R.T.st (j + 3)) (R.T.ev (j + 3)) (R.T.st (j + 4)) :=
    R.T.step (j + 3) hi4
  rw [x86] at edge
  have hn22 : P.prog.nparams h ≤ 22 := by
    have h1' := En.fit
    rw [x86] at h1'
    have h2' : Arch.x86.cArgs.length = 6 := rfl
    rw [En.params]
    omega
  obtain ⟨-, E⟩ := callInd_enters hop3 (by rw [S.prod.cret, show (R.T.st (j + 3)).m.regs = _ from K.regs3]; exact hr1 ▸ at_)
    S.xret here3.heap.sep here3.frames.ctxOut here3.extra top3 hn22 S.xabi.x16 edge
  have run4 : (R.T.st (j + 4)).outcome = .running := E.outcome.trans run3
  have here4 : RunHere P dep (R.T.st (j + 4)) := here (j + 4) hi4 run4
  have fc86 : Callee.FrameCert Arch.x86 P.prog := by rw [← x86]; exact S.ret.fc
  have chain3 := RunSites.chainUp_of_run cs.run here3.frames up3
  have kept34 : Kept P.arch abiReal P.prog (R.T.st (j + 3)) (R.T.st (j + 4)) := by
    rw [x86]; exact E.kept fc86 chain3 here4.probe
  have slots34 : SameRoots P.arch P.prog (R.T.st (j + 3)) (R.T.st (j + 3)) (R.T.st (j + 4)) := by
    rw [x86]; exact E.slots fc86 chain3
  have view34 : heapView P.arch P.prog (R.T.st (j + 4)) = heapView P.arch P.prog (R.T.st (j + 3)) := by
    rw [x86]; exact E.view
  have le34 : (heapView P.arch P.prog (R.T.st (j + 3))).Le (heapView P.arch P.prog (R.T.st (j + 4))) := by
    rw [view34]; exact BeamcProofs.CertCheck.CutWalk.viewLe_refl _
  have reg34 : ∀ q ∈ P.arch.csrs, (R.T.st (j + 4)).m.regs q = (R.T.st (j + 3)).m.regs q := by
    intro q hq; rw [x86] at hq; exact E.regs q (.inl hq)
  have site3 : SiteOk P.arch abiReal P.prog (R.T.st (j + 3)) := by
    have h1' := here3.probe.window cs.probe
    have h2' := RunFrames.entrySlot_up (prog := P.prog) up3
    rw [x86]
    exact ⟨chain3, RunSites.frameUp_of_run here3.frames up3, here3.heap.sep, by omega⟩
  have upS : dep (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc = true := by
    rw [ft]; exact (cs.run.depth.next g _ _ hopP (by unfold BeamcProofs.Top.DepthKeeping; simp)).symm.trans up1
  have siteS : SiteOk P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val) := by
    have h1' := hereS.probe.window cs.probe
    have h2' := RunFrames.entrySlot_up (prog := P.prog) upS
    rw [x86]
    exact ⟨RunSites.chainUp_of_run cs.run hereS.frames upS, RunSites.frameUp_of_run hereS.frames upS, hereS.heap.sep,
      by omega⟩
  have lims1 := BarTgtRun.stack_between (R := R) (Nat.le_succ j) hi1
  rw [hj] at lims1
  have lims3 := BarTgtRun.stack_between (R := R) (show j ≤ j + 3 by omega) hi3
  rw [hj] at lims3
  have cb1 : CallContract.CallBack P.arch abiReal P.prog row (movePc (R.T.st k.1) cl.pos.val)
      (movePc (R.T.st (j + 3)) (cl.pos.val + 1)) := by
    have siteS := siteS; have cb0 := cb0
    rw [x86] at siteS cb0 ⊢
    have h' := back_past S.ret.row fc86 siteS coll ((tblFacts_of S).noSlots _ _) cb0 lims1.1 PP
      ((R.T.st (j + 3)).m.regs 0)
    rwa [CallTrans.asBack_self] at h'
  have own : ∀ a', SiteOk P.arch abiReal P.prog a' → Kept P.arch abiReal P.prog a' (movePc (R.T.st k.1) cl.pos.val) →
      Kept P.arch abiReal P.prog a' (movePc (R.T.st (j + 3)) (cl.pos.val + 1)) ∧
      EntryBack P.arch abiReal P.prog a' (movePc (R.T.st k.1) cl.pos.val)
        (movePc (R.T.st (j + 3)) (cl.pos.val + 1)) := by
    have siteS := siteS; have cb1 := cb1; have sat' := sat
    rw [x86] at siteS cb1 sat' ⊢
    have le : (lim (R.T.st (j + 3))).toNat ≤ (lim (movePc (R.T.st k.1) cl.pos.val)).toNat := by
      rw [PP.lim]; exact KeptStep.lim_row (limFacts_of S) sat'
    have sl : CallContract.StackLim abiReal (movePc (R.T.st k.1) cl.pos.val) (R.T.st (j + 3)) :=
      KeptStep.stackLim_of lims3.2 here3.probe le
    exact fun a' sa ka => CalleeRun.kept_call_site S.ret.row.collects S.ret.row.noSlots saveLayout_x86 fc86 sa ka
      (RunSites.atCall_of_run hereS.frames upS ka.frames ka.lims.1) siteS cb1 sl lims3
  have stack3 : StackR P abiReal R row ks σ1 (R.T.st (j + 3)) := by
    refine stack_past S x86 BL (hpid k.1 hin) rfl hereS next (by rw [Ks.sem]; nofun) (by rw [Ks.sem]; rfl) sat PP
      (fun a' sa ka => ?_) stack pk rfl id free (.of_eq rfl) fun w₂ h' => ?_
    · have h' := (own a' sa ka).1
      rw [← CallTrans.asBack_self] at h'
      rw [x86] at h' ⊢
      exact kept_asBack h'
    · rw [Ks.sem] at h'
      obtain ⟨m', f', a', key', hh'⟩ := h'
      rw [key] at key'; cases key'
      rw [ite_eq_left small] at hh'
      obtain ⟨-, -, hh'⟩ := hh'
      rw [ite_eq_right (fun h'' => h''.elim notBif notArg), hew] at hh'
      exact effect_of_quiet pk hh'.2.1
  have csr3 : EntryCsr P abiReal (homeCsr P.arch P.prog (R.T.st (j + 3))) ks (R.T.st (j + 3)) := by
    have h' := entry_past x86 (t0 := R.T.st k.1) (t := movePc (R.T.st k.1) cl.pos.val) (s' := R.T.st (j + 3))
      (q' := cl.pos.val + 1) (w := (R.T.st (j + 3)).m.regs 0) rfl
      (fun a' sa ka => by rw [CallTrans.asBack_self]; exact (own a' sa ka).2) homes stack.2.1 csrs
    rw [CallTrans.asBack_self] at h'
    exact h'
  have named : n ≠ opt_verify.seg.NONE := by
    rcases (cs.run.rowRoots g cl.pos.val _ hcal (.inl coll)).1 with ⟨f', n', h', hn⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    · cases Option.some.inj (h'.symm.trans hopP)
      exact fun e' => hn (by rw [e']; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
    · cases h'.symm.trans hopP
    · cases h'.symm.trans hopP
  have hk2 : k'.2 = 0 := by
    rcases id hop with ⟨h', -⟩ | ⟨-, h', -⟩
    · exact absurd he (Nat.ne_of_lt h')
    · exact h'
  have hev : (ev : Trace) = [] := by
    refine Eq.trans ?_ htr
    rcases id hop with ⟨h', -⟩ | ⟨-, -, -, -, -, -, h'⟩
    · exact absurd he (Nat.ne_of_lt h')
    · rw [h']
      exact evs_at R.T lo (by omega) hin' (fun q a' b' => (K.pass q a' b').call)
        fun q a' b' => (mid q a' (by omega)).quiet
  obtain ⟨_, hopj, resj⟩ := K.op
  obtain ⟨l1, l2, -⟩ := land_of (j := j + 4) br lo (by omega) K.out K.pass K.res.1 hopj resj mid
    (fun _ _ h' => by cases hop3.symm.trans h') (fun h' => by omega) (by
      rintro ⟨-, q, _, _, -, h', -⟩
      rw [E.pc] at h'
      omega)
  have back4 : ¬ StubBack P R.T.st (j + 4) := by
    rintro ⟨i0, sk, hi0, hat, -, nob⟩
    rcases Nat.lt_or_ge i0 k.1 with h' | h'
    · exact br.stub ⟨i0, sk, h', hat, fun q a' b' => nob q a' (by omega)⟩
    rcases Nat.lt_trichotomy i0 j with h'' | rfl | h''
    · exact onGoto_noStub (K.pass i0 h' h'').goto sk hat
    · obtain ⟨c0, l0, h1', -⟩ := hat
      have h1'' : opOf P ((trajOf R).st i0) = some (.Jcc c0 l0) := by simpa [trajOf] using h1'
      rw [hopj] at h1''
      cases h1''
      exact resj.ne_jcc c0 l0 rfl
    · exact (mid i0 h'' hi0).noStub sk hat
  have fr4 : (R.T.st (j + 4)).frames.length = (R.T.st k.1).frames.length + 1 := by
    rw [E.frames, List.length_cons, fr3]
  have deep : ∀ q, q < j + 4 → j + 4 ≤ q + 4 → (R.T.st q).frames.length < (R.T.st (j + 4)).frames.length := by
    intro q h1' h2'
    have h' := frames_mono S.ret.nr r.B hop (a := q) (b := j + 3) (by omega) (by omega) (by omega)
    rw [fr3] at h'
    omega
  have hcut : R.Cut (j + 4, 0) := by
    rw [r.Cut]
    refine ⟨⟨⟨?_, P.entry h, ?_⟩, l1⟩, ?_⟩
    · show (R.T.st (j + 4)).func < _; rw [E.func]; exact hh1
    · show _ ∧ (R.T.st (j + 4)).m.pc = _
      rw [E.func, E.pc]; exact ⟨En.cut.lt, En.cut.pc0.symm⟩
    · show 0 = arr P R.T.st (j + 4)
      exact (arr_enter (i := j + 3) back4 (pastWindow_enter deep) (deep (j + 3) (by omega) (by omega))).symm
  -- the source's step
  obtain ⟨evs, er2, hstep⟩ : ∃ evs, eraseInternalEvents evs = [] ∧
      FullSsa.step (P.X g).runtime (P.X g).code σ1 =
        .next evs (entered (P.X g).runtime { σ1 with stack := applyCont σ1 (slot (P.X g).entry dst) :: σ1.stack }
          (P.X h).m (P.X h).base vs) := by
    obtain ⟨ev0, hev0, hstepS⟩ := stepSrc
    refine ⟨(σ1.charge (P.X g).runtime 1).1 ++ ev0, by
      rw [eraseInternalEvents_append, BeamcProofs.CertCheck.TailVals.charge_erase σ1 1, hev0]; rfl, ?_⟩
    rw [hstepS]
    have hna_src : (P.X g).runtime.isApply mB.val fnB.val vs.length = false := by
      have hlen_eq : vs.length = nr.val := (List.Forall₂.length_eq reprB).symm.trans (by simpa using hlenP)
      rw [hmodB, hfnB, hlen_eq, e4, ← AL.applies]
      have : ¬ (P.prog.atomName m.val = "erlang" ∧ P.prog.atomName fn.val = "apply" ∧ (nr.val = 2 ∨ nr.val = 3)) := hh.2.1
      rw [Bool.eq_false_iff]; intro ht; exact this (MachEv.Prog.isApply_iff.mp ht)
    unfold invokeExport invokeResolved
    have hexpX : (P.X g).code.exports mB.val fnB.val vs.length = .function (P.X h).base := by
      have hlen_eq : vs.length = nr.val := (List.Forall₂.length_eq reprB).symm.trans (by simpa using hlenP)
      rw [hmodB, hfnB, hlen_eq, e5]; exact hexpC
    rw [hna_src, hexpX]
    simp [hmodB, hmE, enterCall, entered, State.charge, applyCont, TracedStep.prepend]
  have safe := safe
  have runX := run
  rw [e4, e5] at hstep safe run
  have hlow := BeamcProofs.Top.resumeStep_next hstep
  have safe' := BeamcProofs.SsaSym.Ext.safeFrom_next safe hlow
  have pend4 : Pend P R (⟨g, c, chOf p (i + 1), homeCsr P.arch P.prog (R.T.st (j + 3)), pin, k0, k, R.T.st (j + 3),
      applyCont σ1 (slot (P.X g).entry dst)⟩ :: ks) k'.1 := by
    refine pend_call S.ret.nr r.B hop he (i := j + 3) (by omega) (by rw [fr3]) (by rw [show k'.1 = j + 4 by omega, fr4]; omega) rfl hg ?_
      (by rw [fr3]) pend
    show R.Trav g c k0 ((chOf p (i + 1)).length - 1) k
    rw [chOf_length]
    exact trav
  have regions4 := regions h hh1
  have M := r.mem (j + 4) hi4
  have kj : k'.1 = j + 4 := by omega
  obtain rfl : k' = (j + 4, 0) := Prod.ext kj hk2
  obtain ⟨⟨-, noexit⟩, sk3, ahead3, rc3, nh3, hd3⟩ := stack3
  have resume : ResumeOk P abiReal R row ⟨g, c, chOf p (i + 1), homeCsr P.arch P.prog (R.T.st (j + 3)), pin, k0, k,
      R.T.st (j + 3), applyCont σ1 (slot (P.X g).entry dst)⟩ := by
    have FF := S.facts g hg
    have hsrc := src_rtcall FF S.trace F.segs hp (Nat.lt_of_succ_lt hl) hk
    have same : ∀ q < i + 1, shiftCh (chOf p (i + 1)) (fun _ => 0) q = push π i (p.choice i) q := by
      intro q hq
      rw [shiftCh_chOf hq]
      unfold push
      split
      · next h' => rw [h']
      · exact hx.2.2 q (by omega)
    have ln : LeftNone (P.X g) c (push π i (p.choice i)) (i + 1) := by
      obtain ⟨pi1, ar1, w1, t1, ch1, hr1', hn1⟩ := ra
      obtain ⟨σ2, tr2, run2, -, stop2, -, -, h'⟩ :=
        call_stops R0 CutStepGlue.gcGrows F.call FF.paths FF.acc hp hx hl hsrc hI
          (BeamcProofs.RouteB.Checker.CallResume.noArithAt_of F.table hr1' hn1 A.call
            (fun s n' h' => by rw [hcop] at h'; cases h'))
      obtain ⟨rfl, -⟩ := sil_det run2 runX stop2 stop
      exact h' (by rcases srcRow with bRow | ⟨_, _, cRow⟩ <;> [exact not_atTail bRow.hb bRow.hk bRow.pc; exact not_atTail cRow.hb cRow.hk cRow.pc])
    unfold ResumeOk
    simp only [chOf_length]
    refine ⟨by have := mem_resumes hg hp (by omega : i < p.shape.len) (.inr hk); rwa [hx.1] at this,
      leftNone_congr ln same, fun _ _ => trivial, ?_, fun xh hxh => by simp [applyCont] at hxh⟩
    intro kr hret trav rest ts vals σs' back safe tb rt repr
    have tT : ts = [.Term] := by
      obtain ⟨ds', -, hds, tys⟩ := rt
      have hds : [dst].map (slot (P.X g).entry) = ds'.map (slot (P.X g).entry) := hds
      obtain rfl := dests_uniq hds
      exact CallClause.tyIs_uniq tys (.cons tyRow .nil)
    subst tT
    obtain ⟨v, rfl, hv⟩ : ∃ v, vals = [v] ∧ LaneRepr (heapView P.arch P.prog (R.T.st kr)) .Term
        ((R.T.st kr).m.regs P.arch.retReg) v := by
      unfold RetRepr at repr
      cases repr with
      | cons h' t =>
        cases t
        exact ⟨_, rfl, h'⟩
    obtain ⟨regs, hw, hframe, -⟩ := back
    have hw : some (σ1.frame.regs.write (slot (P.X g).entry dst) v) = some regs := hw
    obtain rfl := Option.some.inj hw
    have h2 : k.1 + 1 < kr := hret.2.1
    have hinKr : InLen R.T.len kr := fun q hq => by
      have := hret.2.2.2.2.2 (kr - 1) (by omega) q hq
      omega
    have cbV : CallContract.CallBack P.arch abiReal P.prog row (movePc (R.T.st k.1) cl.pos.val)
        (movePc (R.T.st kr) (cl.pos.val + 1)) :=
      CallTrans.callBack_trans S.ret.row (t := movePc (R.T.st k.1) cl.pos.val) (b := R.T.st (j + 3)) (c := R.T.st kr)
        (hereS.frames.entered upS) lims3.1 cb1 tb.2.1 (by
          show P.prog.stackRoots (R.T.st k.1).func (cl.pos.val + 1) = P.prog.stackRoots (R.T.st k.1).func ((R.T.st (j + 3)).m.pc + 1)
          rw [fk, p3]
          exact AL.rowsPacked g hg _ _ cl A.call f n hcop hf op imm xs roots ws hr hexp)
    have pc4 : (R.T.st kr).m.pc = cl.pos.val + 4 := by
      have h' : (R.T.st kr).m.pc = (R.T.st (j + 3)).m.pc + 1 := tb.2.1.pc
      rw [h', p3]
    have runs : CallRuns (P.X g) eC (homeCsr P.arch P.prog (R.T.st kr)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0)
        (P.W g) (push π i (p.choice i)) i σs (R.T.st k.1) (R.T.st kr) (fun _ σ' => σ' = σs') := by
      refine runs_core (ret := (R.T.st kr).m.regs P.arch.retReg) R0 S hg hI H
        (fun s n' h' => by rw [hcop] at h'; cases h') runX stop rfl (fun R' st2 res held hreg =>
          .inl ⟨.inl (by
            rcases srcRow with bRow | ⟨mV, fV, cRow⟩
            · have landB : BeamcProofs.CertCheck.CutWalk.SrcRet (P.X g).runtime (P.X g).code (P.X g).entry
                  (.CallBif dst mB fnB bargs none) σ1 σs' := {
                md := congrArg (fun fr => fr.point.modAtom) hframe
                pc := congrArg (fun fr => fr.point.pc) hframe
                none' := fun h' => by simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] at h'
                val := fun d hd => by
                  obtain rfl : dst = d := by simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hd
                  exact ⟨v, congrArg (fun fr => fr.regs) hframe⟩
                safe := by rw [e4, e5]; exact safe
                one := by simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations]
                noMap := by intro _ _ _ h; cases h
              }
              exact callBack_row bRow.hb bRow.pc bRow.hk rfl bRow.ty held landB
                ⟨v, by rw [hframe]; simp [RegFile.write], by rw [eA, eP]; exact hv⟩
            · have landC : BeamcProofs.CertCheck.CutWalk.SrcRet (P.X g).runtime (P.X g).code (P.X g).entry
                  (.CallApply dst mV fV bargs none) σ1 σs' := {
                md := congrArg (fun fr => fr.point.modAtom) hframe
                pc := congrArg (fun fr => fr.point.pc) hframe
                none' := fun h' => by simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] at h'
                val := fun d hd => by
                  obtain rfl : dst = d := by simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hd
                  exact ⟨v, congrArg (fun fr => fr.regs) hframe⟩
                safe := by rw [e4, e5]; exact safe
                one := by simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations]
                noMap := by intro _ _ _ h; cases h
              }
              exact callBack_row cRow.hb cRow.pc cRow.hk rfl cRow.ty held landC
                ⟨v, by rw [hframe]; simp [RegFile.write], by rw [eA, eP]; exact hv⟩), hreg⟩) ?_
      intro pi' ci' ar0' w0' t' y' psT' ps'' lits' ar' ar2' st' st2' cur' cur2' step' op' imm' args' H'
      obtain ⟨aStep2, haStep2⟩ := (BeamcProofs.RouteB.Checker.BarTgtRun.barrier_at H'.iter).2
      have hres2 : mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true := hres'
      have eqc2 := cl.eq
      rw [hr, hcop] at eqc2
      obtain ⟨a1'2, k'2, m'2, fn'2, a'2, -, -, -, -, hpA2, -, -, -, hbr2⟩ :=
        BeamcProofs.RouteB.E2.one_op_applyMfaPacked_barrier_or_export hf eqc2
      have hpe2 : ∃ p2, mach_verify.segprod.packed_export_call p2 (P.W g).mf cl.arB cl.pos cl.sp (P.W g).atoms m'2 fn'2 a'2 =
          ok (.Ok (.Step (.Barrier op imm xs roots) ws), p2, cl.arA) ∧ p2 = cl.pA := by
        rcases hbr2 with ⟨hb2, -⟩ | ⟨-, -, -, -, hpe2, -⟩
        · rw [hexp] at hb2
          unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_CALL_BIF at hb2
          cases hb2
        · exact ⟨cl.pA, hpe2, rfl⟩
      obtain ⟨p2, hpe2, hpA2_eq⟩ := hpe2
      obtain ⟨hstep_k2, gF2, hws_eq2⟩ := GuardPreRun.kind_of_step
        (F.table.inv ci' H'.hs) H'.call haStep2 hr (by rw [hpA2])
      have noNone2 : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ roots.val := by
        have h' := BeamcProofs.CertCheck.SegprodGcInline.roots_ok_noNone
          (BeamcProofs.CertCheck.GcTgtWalk.step_tree_roots
            (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps (G.chk ci' H'.hs) _ aStep2 haStep2).2
            (hexp ▸ hstep_k2))
        rwa [deref_val] at h'
      have BS2 : BarStep P g ci' y'.2.2.1.step.val cl aStep2 mach_verify.segprod.B_CALL_APPLY imm xs roots := by
        obtain ⟨r1, hr1, er1', -⟩ := F.rets ci' _ cl H'.call
        obtain ⟨r0, rets_cl, arc_cl, ard_cl, hr0_cl, hrets_cl, hcc_cl, hcr_cl⟩ := packed_export_call_clob hpe2
        have hri_eq : cl.pA.ri = cl.pB.ri := by rw [hpA2]
        rw [hpA2_eq, hri_eq] at hr0_cl
        obtain rfl : r0 = r1 := Option.some.inj (hr0_cl.symm.trans hr1)
        refine ⟨hexp ▸ hstep_k2, by
          unfold certcheck_mach.barrier_collects certcheck_mach.barrier_rt_row
            mach_verify.segprod.B_CALL_APPLY
            mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB mach_verify.segprod.B_MUL
            mach_verify.segprod.B_BIFCMP
          simp,
          ⟨p2, rets_cl, arc_cl, ard_cl, cl.arA, by rw [hpA2_eq, hri_eq], by rwa [← hws_eq2], hcr_cl, gF2⟩, noNone2, UScalar.cast .U32 r0,
          (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)).trans er1', ?_⟩
        have h := BeamcProofs.CertCheck.BarRetReg.callClobbers_onlyRets hcc_cl
        rw [hrets_cl, hws_eq2] at h
        exact h
      have hs' := H'.hs
      have I := F.table.inv ci' hs'
      have hy := BeamcProofs.RouteB.Checker.Walk.iter_running H'.iter
      obtain ⟨_, _, _, -, -, -, -, -, -, tpc⟩ := id H'.body
      obtain ⟨hka, -⟩ := id BS2
      obtain ⟨a', ha', hn'⟩ := BeamcProofs.CertCheck.OpenTgt.event_next H'.iter H'.event (.inl ⟨_, _, _, _, rfl⟩)
      obtain rfl : aStep2 = a' := Option.some.inj (haStep2.symm.trans ha')
      obtain ⟨a2, sT⟩ := stepTo_of H'.iter H'.event (.inl ⟨_, _, _, _, rfl⟩)
        (by rw [hn']; exact bar_lt H'.run hs' H'.tgt hy haStep2 hka I.cap) H'.call
      have ri := (I.lp _ _ H'.call).2.ri
      have fr : cl.sp.val ≠ 0 ∨ P.prog.saved P.arch g = [] := by
        obtain ⟨_, _, _, _, _, -, -, hcr, -⟩ := BS2.clob
        exact BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BS2.noNone
          fun h' => S.ret.fc.noSave0 g (by rw [frame, h']; rfl)
      have pcT : TgtPc (P.X g) (P.W g) pin ci' (R.T.st kr) (restart ar2' st2' cur2') := by
        refine tgtPc_resolver_of F.table hs' tpc sT (F.fwd ci' hs') (by rw [ri, eA]; exact F.ri.1)
          (by rw [ri, eA]; exact F.ri.2) ho hr fun d _ => ?_
        have h' := BeamcProofs.CertCheck.OpenTgt.back_call (X := P.X g) (abi := abiReal) (row := row) (σ := R.T.st k.1)
          (σ' := movePc (R.T.st kr) (cl.pos.val + 1)) (q := cl.pos.val) (d := cl.sp) (by rw [eA, eP]; exact cbV)
          (by rw [eA, eP, fk]; exact fr)
        exact ⟨h'.func, pc4, h'.sp, h'.ctx, h'.entered, h'.fresh⟩
      have seenV : Reads.ofState (seen (P.X g) (P.W g) ci' (R.T.st kr) (restart ar2' st2' cur2')).m =
          Reads.ofState (movePc (R.T.st kr) (cl.pos.val + 1)).m := by
        rw [seen_step F.table hs' (F.fwd ci' hs') sT ho hr]
        rfl
      have resTy2 : ∀ bar, ps''.bars.val[psT'.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
          ar'.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term := by
        obtain ⟨first2, seenA2, -⟩ := bar_at H'
        obtain ⟨hopE2, -, hresE2, nn2⟩ := GuardPreRun.iter_args H'.iter haStep2 (hexp ▸ hstep_k2)
        have hctx2 : pin.ctx = (R.T.st k.1).proc.ctxAddr := by
          obtain ⟨_, _, _, -, -, ⟨h', -⟩, -⟩ := id H'.body; exact h'
        obtain ⟨_, _, _, _, _, -, -, mv2, fv2, me2, fe2, arE12, arE22, arE32, xsw2, hm_ea2, hf_ea2,
            hmi2, hfi2, hxw2, hfull2, hgr2⟩ :=
          GuardPreRun.packed_export_call_info (by rwa [hpA2_eq] at hpe2)
        have preG2 := (F.grow i pi' ci' ar0' w0' y' psT' lits' H'.path.2.1 H'.tgt).trans
          (BeamcProofs.RouteB.Checker.WalkStateAt.iter_grow H'.iter (BeamcProofs.RouteB.Checker.WalkStateAt.good_of_event H'.event)).1
        obtain ⟨σ12, tr12, run2, -, -, md2, stop2, safe2, hbar2⟩ :=
          BeamcProofs.CertCheck.BifVals.bar_pair R0 CutStepGlue.gcGrows H'.path.2.1 H'.tgt H'.hpc H'.hs H'.iter
            H'.event (by rw [hopE2]; unfold BeamcProofs.CertCheck.BarrierRow.IsArith mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB; decide)
            (by rw [hopE2]; unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_MUL; decide)
            H'.body seenA2 H'.facts H'.noNew F.call.lk F.call.lf F.call.stat F.call.small F.edge.wf F.edge.heap
            (by rw [eA]; exact al8) (by rw [eA]; exact hnc) hresE2 nn2
            (argWord := fun q => if q = 0 then mv2.bv else if q = 1 then fv2.bv else xWord abiReal (R.T.st k.1) (q - 2))
            (fun coh e1 _ => GuardPreRun.packed_export_words S.call.xr S.call.hoff hmi2 hfi2 hxw2 hfull2 hresE2 nn2 H'.facts.1
              (hgr2.1.trans (gF2.1.trans preG2))
              (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (hgr2.trans gF2) F.room) H'.facts.2.2.2.1 coh (e1.trans hctx2))
        rcases hbar2 with ⟨b2, k2, sb2, ins2, key2, pr2, hop02, hbimm2, -, -, rt2, -⟩ |
          ⟨hop02, -⟩ | ⟨hop02, -⟩ | ⟨hop02, -⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, rt2, -⟩
        · have hk_eq : key2.1 = certcheck_mach.path_check.B_CALL_APPLY := by
            have : mach_verify.segprod.B_CALL_APPLY = key2.1 := hopE2 ▸ hop02
            rw [← this]; unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_CALL_APPLY; rfl
          have hnf2 : ∀ d m fn us eg, ins2 ≠ .CallApply d m fn us (some eg) := by
            rintro d m fn us eg rfl
            have hk' := pr2.hkey
            unfold certcheck_mach.path_check.barrier_key at hk'
            obtain ⟨_, -, hk'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk'
            obtain ⟨_, -, hk'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk'
            obtain ⟨_, -, hk'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk'
            obtain ⟨ei, hei, hk'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk'
            unfold certcheck_mach.path_check.exit_block at hei
            have hei_eq : ei = eg := (Result.ok_injective hei).symm
            subst ei
            obtain ⟨blk, rws, hb', hbe, hcode⟩ := pr2.code
            obtain rfl : sb2 = blk := Option.some.inj (pr2.hb.symm.trans hb')
            obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
            obtain ⟨rw', hrw, lowered⟩ := fwd k2 _ pr2.hk
            unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt at lowered
            rw [show BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge (.CallApply d m fn us (some eg)) =
              some (.CallApply d m fn us none, eg) from rfl] at lowered
            dsimp only at lowered
            cases het : BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget (P.X g).f (P.X g).base eg with
            | none =>
              rw [het] at lowered
              simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.bifFailure] at lowered
            | some hnd =>
              obtain ⟨blkE, hblkE, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget_in_func het
              have hltE : eg.val < (P.X g).f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblkE).1
              have hsmE : (P.X g).f.blocks.val.length < 2 ^ 32 := F.call.small
              have hnvE : ssa_sym.sym.NONE.val = 4294967295 := BeamcProofs.CertCheck.Coh.none_val
              have hneE : (eg != ssa_sym.sym.NONE) = true :=
                bne_iff_ne.mpr (fun he => by have := congrArg UScalar.val he; omega)
              rw [if_pos hneE] at hk'
              obtain ⟨im', him', hk'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk'
              have eK := Option.some.inj (Result.ok_injective hk')
              have hp := BeamcProofs.Ssa.push_ok _ _ _ him'
              have himm2_eq : imm'.val = [] := (GuardPreRun.iter_args H'.iter haStep2 (hexp ▸ hstep_k2)).2.1.trans himm
              have hnil : key2.2.1.val = [] := hbimm2.symm.trans himm2_eq
              rw [← eK, hp] at hnil; simp at hnil
          obtain ⟨d2, _, _, _, _, _, _, cRow2, heq2, -⟩ := pr2.callApply hk_eq hnf2 F.edge.wf md2 (BeamcProofs.SsaSym.Ext.safeFrom_now safe2)
          exact rt2 (by rw [heq2]; intro _ _ _ h; cases h) (fun d hd => by
            rw [heq2] at hd
            obtain rfl : d = d2 := by simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hd
            exact cRow2.ty) (F.fwd ci' H'.hs) _ H'.path.2.2.1 H'.facts2.2.2.1
        · rw [hopE2] at hop02; unfold certcheck_mach.path_check.B_CALL_BIF mach_verify.segprod.B_CALL_APPLY at hop02; cases hop02
        · rw [hopE2] at hop02; unfold certcheck_mach.path_check.B_TAIL_APPLY mach_verify.segprod.B_CALL_APPLY at hop02; cases hop02
        · rw [hopE2] at hop02; unfold certcheck_mach.path_check.B_TAIL_FUN mach_verify.segprod.B_CALL_APPLY at hop02; cases hop02
        · exact rt2 (F.fwd ci' H'.hs) _ H'.path.2.2.1 H'.facts2.2.2.1
      have hnotMap2 : ¬ (op' = certcheck_mach.path_check.B_PRIM ∧ imm'.val[0]? = some 11#u64) := by
        obtain ⟨hopE2, -⟩ := GuardPreRun.iter_args H'.iter haStep2 (hexp ▸ hstep_k2)
        intro h; rw [hopE2] at h; unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_PRIM at h; cases h.1
      refine ⟨barTgt_core R0 CutStepGlue.gcGrows S r x86 hg G B hmf frame epo pwo H' (.inl ⟨f, hcop⟩) named haStep2 BS2
        (by omega : k.1 ≤ kr) hinKr trav.1 pcT (σv := movePc (R.T.st kr) (cl.pos.val + 1)) cbV
        (cbV.rootsMove S.ret.row.collects) seenV
        (MachEv.heapView_congr rfl rfl rfl) rfl (.inl ⟨v, hv⟩) resTy2 hnotMap2,
        fun bar hbar => ?_⟩
      rw [seenV]
      exact held_core R0 S hg H' haStep2 BS2 (R' := Reads.ofState (movePc (R.T.st kr) (cl.pos.val + 1)).m) rfl hbar hnotMap2
    obtain ⟨σ2, tr2, σ', -, -, -, rfl, -, -, inv⟩ :=
      inv_call R0 CutStepGlue.gcGrows CutStepGlue.gcGrows.2 F.call FF.link FF.lits FF.paths FF.acc hp hx hl hsrc hI runs
        (r.opens (g := g) trav.1 _ _)
    exact inv_congr inv same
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
      (by rw [← (List.Forall₂.length_eq reprB), List.length_map, List.length_range, hlenP, ← hlenE])
      (by
        have h1' := congrArg List.length hrs
        rw [List.length_map] at h1'
        have h2' := En.fit
        have h3' := hlenE
        have h4' : vs.length = P.prog.nparams h := by
          rw [← (List.Forall₂.length_eq reprB), List.length_map, List.length_range, hlenP, ← hlenE, En.params]
        have hc : P.arch.cArgs.length = 6 := by rw [x86]; rfl
        omega)
      (xreg_apart S.call.hoff S.xabi.x16) (hv := heapView P.arch P.prog (R.T.st (j + 3)))
      (by rw [x1, x2]; exact view34) (fun q h1' h3' => ?_) (E.func.trans x6.symm) E.pc (by rw [x4, x5]; exact safe')
      (by rw [x1]; exact regions4 E.func E.pc run4)
    rw [htermsP _ (List.getElem_mem h1')]
    show FullRepr (heapView P.arch P.prog (R.T.st (j + 3))) (xWord abiReal (R.T.st (j + 3)) q) vs[q]
    rw [view13, xw13 q]
    have hq_b : q < bargs.val.length := by
      have := List.Forall₂.length_eq reprB
      simp only [List.length_map, List.length_range] at this
      omega
    have h' := (List.forall₂_iff_get.mp reprB).2 q (by simpa using hq_b) h3'
    exact hkeepX q (by omega) _ (by simpa using h')
  · exact cutFrame_entry (List.getElem?_eq_getElem En.cut.lt) (En.cut.pc _)
      (by rw [x1, x86]; exact here4.frames.ctx) rfl E.entered
  · rw [x1, x2]
    exact cutHeap_of M.sep M.osep M.omem
  · exact CalleeRun.stackK_push sk3 rfl rfl resume kept34 site3 (fun q _ kp => by
      rw [x86] at kp ⊢
      exact RunSites.atCall_of_run here3.frames up3 kp.frames kp.lims.1)
      ⟨fun h' => by simp [applyCont] at h', fun _ => by rw [f3, p3]; exact hnlc⟩
  · exact ahead3.keep rfl rfl rfl (by rw [E.proc]) (by rw [E.proc]) (by rw [E.proc]) le34
  · show RetChain P _ (R.T.st (j + 4)).func
    rw [E.func]
    refine ⟨⟨[dst], Nat.le_refl _, rfl, ?_⟩, rc3⟩
    rw [S.rets h hh1]
    exact .cons tyRow .nil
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

end BeamcProofs.RouteB.Checker.RtOutApplyEnter
