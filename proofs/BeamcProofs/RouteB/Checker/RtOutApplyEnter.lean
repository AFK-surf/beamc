import BeamcProofs.CertCheck.SrcBarRow
import BeamcProofs.RouteB.Checker.ApplyEnterEdge
import BeamcProofs.RouteB.Checker.CallTrans
import BeamcProofs.RouteB.Checker.RtOutCallApply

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
    {dst m fn : BeamcCore.Opt.ssa.ValId} {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {vm vf : FullVal}
    {vs : List FullVal} (cRow : CallApplyRow (P.X g) σ1 b j sb dst m fn us vm vf vs) {t3 : MachEv.State World}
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
  have ho : BeamcProofs.RouteB.E2.ResOp cl.op := .inr (.inl ⟨n, hcop⟩)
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
  -- one term came back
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
  -- the source is past its row
  obtain ⟨regs, hw, hframe, -⟩ := back
  have hw : some (σ1.frame.regs.write (slot (P.X g).entry dst) v) = some regs := hw
  obtain rfl := Option.some.inj hw
  have land : BeamcProofs.CertCheck.CutWalk.SrcRet (P.X g).runtime (P.X g).code (P.X g).entry
      (.CallApply dst m fn us none) σ1 σs' := by
    refine ⟨congrArg (fun f => f.point.modAtom) hframe, congrArg (fun f => f.point.pc) hframe, fun h => ?_,
      fun d hd => ?_, by rw [e4, e5]; exact safe, by intro _ _ _; nofun, by intro _ _ _; nofun⟩
    · simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] at h
    · obtain rfl : dst = d := by simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hd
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
      .inl ⟨.inl (callBack_row cRow.hb cRow.pc cRow.hk rfl cRow.ty held land
        ⟨v, by rw [hframe]; simp [RegFile.write], by rw [eA, eP]; exact hv⟩), hreg⟩) ?_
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
  obtain ⟨⟨op, imm, args, roots, ws, hr⟩, b, jj, sb, dst, m, fn, us, cRow⟩ := X.src.resolve_left fun h => nT h.1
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
  have free : σ1.frame.caught = none := by
    have pos := BeamcProofs.RouteB.Checker.StackRun.pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk
    obtain ⟨blk, rws, hb', hbe, hcode⟩ := cRow.code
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
  have resume := resume_function R0 S r x86 hg G B hmf frame epo pwo hI hp hx hl hk A ra run stop hcop named hr cRow p3
    cb1 (hereS.frames.entered upS) lims3.1 (AL.rows g hg ci _ cl A.call n hcop nT)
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
  obtain ⟨evs, er2, hstep⟩ := callApplyRow_entered cRow X.md (a := (P.X h).m) (pc := (P.X h).base) (ys := ys)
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

/-- **What a dynamic apply's call did** (`StepFacts.out` at `ApplyMfa`), whatever the resolver answered: in a tail call
`RtOutApplyMfa.out_tailApply`, else `RtOutCallApply.out_callApply`, a function entered at its `CallInd`. -/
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
    (hcop : cl.op = .CallRt .ApplyMfa n)
    (sil : eraseInternalEvents tr1 = []) (csrs : EntryCsr P abiReal eC ks (R.T.st k.1)) (pend : Pend P R ks k.1)
    (regions : ∀ f, f < P.nfun → (R.T.st k'.1).func = f → (R.T.st k'.1).m.pc = 0 →
      (R.T.st k'.1).outcome = .running →
        EntryRegions (P.X f) (R.T.st k'.1) ((R.T.st k'.1).m.regs P.arch.spReg)
          (R.T.st k'.1).proc.ctxAddr)
    (noLocalInd : ∀ pc r n, P.prog.opAt g pc = some (.CallInd r n) → ¬ LocalCheck P g pc) :
    RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
      (movePc (R.T.st k.1) cl.pos.val) := by
  by_cases hT : TailRes (P.W g) cl
  · exact out_tailApply R0 S r x86 hg G B hmf frame cs epo pwo BL hpid Ks AL init here callers hop trav ep hI hp hx hl
      hk arm stack csrs pend A he ra run stop pk hcop hT
  · exact RtOutCallApply.out_callApply R0 S r x86 hg G B hmf frame cs epo pwo BL hpid Ks AL init here callers hop trav
      ep hI hp hx hl hk arm stack csrs pend A he ra run stop pk hcop hT fun j kj res hj ne ret =>
        enter_function R0 S r x86 hg G B hmf frame cs epo pwo BL hpid Ks AL init here hop trav ep hI hp hx hl hk arm stack
          A he ra run stop pk hcop sil csrs pend regions noLocalInd hT kj res hj ne ret

end BeamcProofs.RouteB.Checker.RtOutApplyEnter
