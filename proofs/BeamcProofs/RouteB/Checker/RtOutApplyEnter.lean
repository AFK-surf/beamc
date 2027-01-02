import BeamcProofs.CertCheck.SrcBarRow
import BeamcProofs.RouteB.Checker.ApplyEnterEdge
import BeamcProofs.RouteB.Checker.CallTrans
import BeamcProofs.RouteB.Checker.ResumeExc
import BeamcProofs.RouteB.Checker.RtOutCallApply
import BeamcProofs.RouteB.Checker.RtOutResolver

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
    (hnmRow : ∀ d a x, ins ≠ .Prim d .MapGetElements a x := by intro _ _ _ h; cases h)
    (stOk : BeamcProofs.RouteB.Checker.BarTgtRun.BarStackOk P g cl.pos.val (R.T.st k.1)) :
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
          (fun s n' h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩)
          (BeamcProofs.RouteB.Checker.CallResume.notFunArity_of_ne_prim hcop nofun))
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
    refine runs_core (ret := (R.T.st kr).m.regs P.arch.retReg) R0 S hg hI H (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩) (BeamcProofs.RouteB.Checker.CallResume.notFunArity_of_ne_prim hcop nofun) run stop rfl (fun R' st2 res held hreg =>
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
      (MachEv.heapView_congr rfl rfl rfl) rfl (.inl ⟨v, hv⟩) resTy notMap stOk, fun bar hbar => ?_⟩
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
    (noLocalInd : ∀ r n, P.prog.opAt g (cl.pos.val + 3) = some (.CallInd r n) → ¬ LocalCheck P g (cl.pos.val + 3))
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
      ⟨⟨op, imm, args, roots, ws, hr⟩, b, jj, sb, dst, m, fn, us, cRow⟩ |
      ⟨⟨op, imm, args, roots, ws, hr⟩, b, jj, sb, dst, m, fn, bargs, hvm, hvf, bRow⟩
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
  have hereS := X.here
  have hm := r.mem k.1 hin
  have al8 := hm.al8
  have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → (R.T.st k.1).proc.ctxAddrs y = false := fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)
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
    have h := back_past S.ret.row fc86 siteS coll ((tblFacts_of S x86).noSlots _ _ (by nofun) (by nofun)) cb0 lims1.1 PP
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
    (BeamcProofs.RouteB.Checker.BarTgtRun.barStackOk_rt S cs hereS fk hopP)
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
  obtain ⟨l1, l2, -⟩ := land_of (j := j + 4) br lo (by omega) K.out K.pass K.res.1 K.res.2 hopj resj mid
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
      have hnt6 : ∀ i0, TrampRaised P R.T.st i0 → j + 4 ≠ i0 + 6 := fun i0 ht0 heq => by
        obtain ⟨-, opm, hom, h5⟩ := MacroWindow.tramp_at (τ := trajOf R) S.prod (hin'.le (by omega)) ht0 (j := j) (by omega) (by omega)
        change opOf P (R.T.st j) = some opm at hom
        rw [hopj] at hom
        cases hom
        rcases resj with ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
          (rcases h5 with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h', -⟩ | ⟨_, h'⟩ <;> cases h.symm.trans h')
      exact (arr_enter (i := j + 3) back4 (pastWindow_enter_res deep hnt6) (deep (j + 3) (by omega) (by omega))).symm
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
      ⟨fun h => by simp [applyCont] at h, fun hl => by
        rw [f3] at hl
        exact absurd (p3 ▸ hl) (noLocalInd _ _ (by rw [← p3]; rwa [f3] at hop3))⟩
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
    (noLocalInd : ∀ r n, P.prog.opAt g (cl.pos.val + 3) = some (.CallInd r n) → ¬ LocalCheck P g (cl.pos.val + 3)) :
    RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
      (movePc (R.T.st k.1) cl.pos.val) := by
  by_cases hT : TailRes (P.W g) cl
  · exact out_tailApply R0 S r x86 hg G B hmf frame cs epo pwo BL hpid Ks AL init here callers hop trav ep hI hp hx hl
      hk arm stack csrs pend A he ra run stop pk hcop hT
  · exact RtOutCallApply.out_callApply R0 S r x86 hg G B hmf frame cs epo pwo BL hpid Ks AL init here callers hop trav
      ep hI hp hx hl hk arm stack csrs pend A he ra run stop pk hcop hT fun j kj res hj ne ret =>
        enter_function R0 S r x86 hg G B hmf frame cs epo pwo BL hpid Ks AL init here hop trav ep hI hp hx hl hk arm stack
          A he ra run stop pk hcop sil csrs pend regions noLocalInd hT kj res hj ne ret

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
  by_cases e : func = t1
  · rw [if_pos e] at h
    exfalso; have hv : func.val = t1.val := congrArg UScalar.val e
    change func.val + 3 = 4294967295 at v0
    change t1.val + 4 = 4294967295 at v1
    omega
  rw [if_neg e] at h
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
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    swap
    · have e := Result.ok_injective h; simp at e
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    swap
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    swap
    · have e := Result.ok_injective h; simp at e
    all_goals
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
      all_goals
        first
        | (obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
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
             have e := Result.ok_injective h; simp at e)
        | (obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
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
             have e := Result.ok_injective h; simp at e)
  obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  swap
  · have e := Result.ok_injective h; simp at e
  obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨r, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨cf, hcf, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    rcases BeamcProofs.RouteB.E2.branch_cases hcf with ⟨val, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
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
  obtain ⟨b3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e : roots1 = roots ∧ ws1 = ws ∧ ar5 = ar' := by
    cases b3
    · rw [if_neg Bool.false_ne_true] at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq,
        opt_verify.seg.StepKind.Barrier.injEq, and_assoc] at e
      obtain ⟨-, -, -, ero, ews, -, ear⟩ := e
      exact ⟨ero, ews, ear⟩
    · rw [if_pos rfl] at h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq,
        opt_verify.seg.StepKind.Barrier.injEq, and_assoc] at e
      obtain ⟨-, -, -, ero, ews, -, ear⟩ := e
      exact ⟨ero, ews, ear⟩
  obtain ⟨ero, ews, ear⟩ := e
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
/-- The source's step at a `CallBif dst m fn args (some xt)` row in a clean frame when
`exceptionTarget X.f X.base xt = some xh` is `finishCaughtCall` wrapping `.callImport`. -/
private theorem callBifApplyTrampRow_step {X : CutCtx World} {σ : State World} {b k : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {dst : BeamcCore.Opt.ssa.ValId} {m fn : U32}
    {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {xt : BeamcCore.Opt.ssa.BlockId} {vs : List FullVal}
    {xh : FullSsa.ExceptionTarget}
    (row : BeamcProofs.CertCheck.BifVals.CallBifApplyTrampRow X σ b k sb dst m fn us xt vs)
    (md : σ.currentModule = X.m)
    (het : BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget X.f X.base xt = some xh)
    (clean : σ.frame.handlers = []) :
    FullSsa.step X.runtime X.code σ =
      finishCaughtCall σ xh.handler (execTerm X.runtime X.code
        { σ with frame := { σ.frame with handlers := [xh.handler] }, stack := [] }
        (.callImport m.val fn.val (us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry))
          (.keep (slot X.entry dst)))) := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := row.code
  obtain rfl : sb = blk := Option.some.inj (row.hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ row.hk
  have hrow : rw' = .ext (.caughtCall
      (.callImport m.val fn.val (us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry))
        (.keep (slot X.entry dst))) xh) := by
    have hsucc : BeamcProofs.Opt.Extracted.CoreToFullSsa.instr X.f X.base X.entry
        (.CallBif dst m fn us none) X.link =
        some (.control (.callImport m.val fn.val
          (us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry)) (.keep (slot X.entry dst)))) := by
      simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instr]
    have hcc := BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt_caughtCall (names := X.names) (resume := none)
      (i := .CallBif dst m fn us (some xt)) (ordinary := .CallBif dst m fn us none)
      (e := xt)
      (call := .callImport m.val fn.val
        (us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry)) (.keep (slot X.entry dst)))
      (handler := xh) rfl hsucc het
    exact Option.some.inj (lowered.symm.trans hcc)
  subst hrow
  rw [BeamcProofs.SsaSym.Ext.step_at (by rw [md, row.pc]; exact hcode k _ hrw)]
  exact BeamcProofs.Opt.Extracted.CoreToFullSsa.exec_caughtCall X.runtime X.code σ _ xh rfl clean

/-- When `exportOf m fn nr = none` and a caught `CallBif` runs inside `finishCaughtCall`,
`FullSsa.step` catches `undef` at `xh.handler` leaving `σ1.stack` unchanged and `frame.handlers = []`. -/
private theorem callBif_undef_caught {X : CutCtx World} {σ1 : State World} {b k : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {dst : BeamcCore.Opt.ssa.ValId} {m fn : U32}
    {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {xt : BeamcCore.Opt.ssa.BlockId} {vs : List FullVal}
    {xh : FullSsa.ExceptionTarget}
    (row : BeamcProofs.CertCheck.BifVals.CallBifApplyTrampRow X σ1 b k sb dst m fn us xt vs)
    (md : σ1.currentModule = X.m)
    (het : BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget X.f X.base xt = some xh)
    (clean : σ1.frame.handlers = [])
    (hna : X.runtime.isApply m.val fn.val vs.length = false)
    (hundef : X.code.exports m.val fn.val vs.length = .undefined) :
    let e : Exception := ⟨.error, .atom atomUndef, .nil⟩
    let σ' : State World := ⟨BeamcProofs.RouteB.Checker.RaiseFrom.landed σ1.advance xh.handler e,
      σ1.stack, (σ1.charge X.runtime 1).2.process⟩
    FullSsa.step X.runtime X.code σ1 = .next (σ1.charge X.runtime 1).1 σ' := by
  dsimp only
  rw [callBifApplyTrampRow_step row md het clean]
  simp [execTerm, row.args, invokeExport, invokeResolved, hna, hundef, State.raise, State.charge,
    finishCaughtCall, BeamcProofs.RouteB.Checker.RaiseFrom.landed, TracedStep.prepend]

private theorem out_packedExport_plain (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86)
    {g : Nat} (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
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
    (noLocalInd : ∀ r n, P.prog.opAt g (cl.pos.val + 3) = some (.CallInd r n) → ¬ LocalCheck P g (cl.pos.val + 3))
    (noTramp : imm.val = []) :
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
      ∀ y, a ≤ y → y < a + 8 → (R.T.st k.1).proc.ctxAddrs y = false :=
    fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)
  have key1 : P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1 = kkey.bv := by
    have h' := GuardPreRun.arg1_run (σ := R.T.st) (ev := R.T.ev) (n := j0) (g := g)
      (fun q hq => R.T.step q (hinj0.le (by omega)))
      init (by rw [hsj0]; exact stack.1.1) (by rw [hsj0]; exact fk) (S.facts g hg).code (c := cl)
      (congrArg (fun s => s.m.pc) hsj0) hcop (F.args _ _ cl A.call)
      (cs.run.noPoll_at_of (op := cl.op)
        (by rw [hsj0, fk]; simp [MachEv.Prog.opAt, (S.facts g hg).code, movePc, MState.goto, cl.atOp])
        (by rw [hcop]; simp)) h1 h2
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
      (by rw [hopE]; unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_CALL_DIRECT; decide)
      (by rw [hopE]; unfold BeamcProofs.CertCheck.CutWalk.IsFunArity mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_PRIM; intro ⟨h, _⟩; exact absurd h (by decide))
      (by intro h; rw [hopE] at h; unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_TAIL_APPLY at h; cases h)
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
        .inl (by unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_PRIM; decide),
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
    rcases hbar with ⟨b', k', sb', ins', key', pr', hop0, -, hlen0, -, resTy0, -, fin0, -⟩ | ⟨hop0, -⟩ | ⟨hop0, -⟩ | ⟨hop0, -⟩ |
      ⟨hop0, (⟨himm0, b, jj, sb, dst, mB, fnB, bargs, vs, hlen, bRow, tyB, reprB, hmR, hfR⟩ | ⟨himm1, -⟩)⟩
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
          pr'.callApply hkey_eq F.edge.wf md (BeamcProofs.SsaSym.Ext.safeFrom_now safe)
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
    · exact absurd ((hii.trans noTramp).symm.trans himm1) (by simp)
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
      refine ⟨atR, ?_, ?_, RetSiteOf.not_stepAt_resolver (by rw [ft]; exact F.table) S.uniq atR, fun cal h' => ?_⟩
      · rintro ⟨q', hq', ht'⟩
        have heq : q' = cl.pos := UScalar.eq_of_val_eq hq'.symm
        subst heq
        rw [ft] at ht'
        obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, ⟨tramp, htr, himm_t⟩, -⟩ :=
          BeamcProofs.RouteB.E2.one_op_applyMfaPacked_export_barrier hf eqc hexp
        have htr_f : tramp = false := by
          cases tramp with
          | false => rfl
          | true => simp [noTramp] at himm_t
        subst htr_f
        have hnt := (BeamcProofs.RouteB.Checker.AbsorbedOf.resolver_tramp_at_congr
          ((F.table.inv ci hs).ok _ _ A.call).pb.2).symm.trans
          ((BeamcProofs.RouteB.Checker.AbsorbedOf.resolver_tramp_at_congr
            (one_op_ext cl.eq).rest).symm.trans htr)
        exact Bool.false_ne_true (Result.ok_injective (hnt.symm.trans ht'))
      · obtain ⟨ops, pcs, h1', h2', h3', h4', h5', h6'⟩ := AL.codePacked g hg _ _ cl A.call f n hcop hf op imm xs roots ws hr hexp noTramp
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
      exact KeptStep.kept_row cs.run cs.probe (tblFacts_of S x86) (limFacts_of S) fc hereS.frames hereS.probe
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
    (cutLabels_of (S.facts g hg) F.entry) hlt hin' hB nB br fk ab ho hres' ret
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
    have h' := back_past S.ret.row fc86 siteS coll ((tblFacts_of S x86).noSlots _ _ (by nofun) (by nofun)) cb0 lims1.1 PP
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
  obtain ⟨l1, l2, -⟩ := land_of (j := j + 4) br lo (by omega) K.out K.pass K.res.1 K.res.2 hopj resj mid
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
      have hnt6 : ∀ i0, TrampRaised P R.T.st i0 → j + 4 ≠ i0 + 6 := fun i0 ht0 heq => by
        obtain ⟨-, opm, hom, h5⟩ := MacroWindow.tramp_at (τ := trajOf R) S.prod (hin'.le (by omega)) ht0 (j := j) (by omega) (by omega)
        change opOf P ((trajOf R).st j) = some opm at hom
        rw [hopj] at hom
        cases hom
        rcases resj with ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
          (rcases h5 with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h', -⟩ | ⟨_, h'⟩ <;> cases h.symm.trans h')
      exact (arr_enter (i := j + 3) back4 (pastWindow_enter_res deep hnt6) (deep (j + 3) (by omega) (by omega))).symm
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
            (fun s n' h' => by rw [hcop] at h'; cases h')
            (fun _ _ _ h' _ _ => by rw [hcop] at h'; cases h'))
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
        (fun s n' h' => by rw [hcop] at h'; cases h')
        (fun _ _ _ h' _ _ => by rw [hcop] at h'; cases h') runX stop rfl (fun R' st2 res held hreg =>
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
          .inl (by unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_PRIM; decide),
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
            (by rw [hopE2]; unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_CALL_DIRECT; decide)
            (by rw [hopE2]; unfold BeamcProofs.CertCheck.CutWalk.IsFunArity mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_PRIM; intro ⟨h, _⟩; exact absurd h (by decide))
            (by intro h; rw [hopE2] at h; unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_TAIL_APPLY at h; cases h)
            H'.body seenA2 H'.facts H'.noNew F.call.lk F.call.lf F.call.stat F.call.small F.edge.wf F.edge.heap
            (by rw [eA]; exact al8) (by rw [eA]; exact hnc) hresE2 nn2
            (argWord := fun q => if q = 0 then mv2.bv else if q = 1 then fv2.bv else xWord abiReal (R.T.st k.1) (q - 2))
            (fun coh e1 _ => GuardPreRun.packed_export_words S.call.xr S.call.hoff hmi2 hfi2 hxw2 hfull2 hresE2 nn2 H'.facts.1
              (hgr2.1.trans (gF2.1.trans preG2))
              (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (hgr2.trans gF2) F.room) H'.facts.2.2.2.1 coh (e1.trans hctx2))
        rcases hbar2 with ⟨b2, k2, sb2, ins2, key2, pr2, hop02, -, -, -, rt2, -⟩ |
          ⟨hop02, -⟩ | ⟨hop02, -⟩ | ⟨hop02, -⟩ | ⟨-, (⟨-, -, -, -, -, -, -, -, -, -, -, rt2, -⟩ | ⟨himm1, -⟩)⟩
        · have hk_eq : key2.1 = certcheck_mach.path_check.B_CALL_APPLY := by
            have : mach_verify.segprod.B_CALL_APPLY = key2.1 := hopE2 ▸ hop02
            rw [← this]; unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_CALL_APPLY; rfl
          obtain ⟨d2, _, _, _, _, _, _, cRow2, heq2, -⟩ := pr2.callApply hk_eq F.edge.wf md2 (BeamcProofs.SsaSym.Ext.safeFrom_now safe2)
          exact rt2 (by rw [heq2]; intro _ _ _ h; cases h) (fun d hd => by
            rw [heq2] at hd
            obtain rfl : d = d2 := by simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hd
            exact cRow2.ty) (F.fwd ci' H'.hs) _ H'.path.2.2.1 H'.facts2.2.2.1
        · rw [hopE2] at hop02; unfold certcheck_mach.path_check.B_CALL_BIF mach_verify.segprod.B_CALL_APPLY at hop02; cases hop02
        · rw [hopE2] at hop02; unfold certcheck_mach.path_check.B_TAIL_APPLY mach_verify.segprod.B_CALL_APPLY at hop02; cases hop02
        · rw [hopE2] at hop02; unfold certcheck_mach.path_check.B_TAIL_FUN mach_verify.segprod.B_CALL_APPLY at hop02; cases hop02
        · exact rt2 (F.fwd ci' H'.hs) _ H'.path.2.2.1 H'.facts2.2.2.1
        · obtain ⟨_, hii2, -⟩ := GuardPreRun.iter_args H'.iter haStep2 (hexp ▸ hstep_k2)
          exact absurd ((hii2.trans noTramp).symm.trans himm1) (by simp)
      have hnotMap2 : ¬ (op' = certcheck_mach.path_check.B_PRIM ∧ imm'.val[0]? = some 11#u64) := by
        obtain ⟨hopE2, -⟩ := GuardPreRun.iter_args H'.iter haStep2 (hexp ▸ hstep_k2)
        intro h; rw [hopE2] at h; unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_PRIM at h; cases h.1
      refine ⟨barTgt_core R0 CutStepGlue.gcGrows S r x86 hg G B hmf frame epo pwo H' (.inl ⟨f, hcop⟩) named haStep2 BS2
        (by omega : k.1 ≤ kr) hinKr trav.1 pcT (σv := movePc (R.T.st kr) (cl.pos.val + 1)) cbV
        (cbV.rootsMove S.ret.row.collects) seenV
        (MachEv.heapView_congr rfl rfl rfl) rfl (.inl ⟨v, hv⟩) resTy2 hnotMap2
        (BeamcProofs.RouteB.Checker.BarTgtRun.barStackOk_of_here S cs hereS fk (fun _ =>
          Eq.mp (congrArg₂ (fun a b => dep a b = true) fk rfl) upS)),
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
      ⟨fun h => by simp [applyCont] at h, fun hl => by
        rw [f3] at hl
        exact absurd (p3 ▸ hl) (noLocalInd _ _ (by rw [← p3]; rwa [f3] at hop3))⟩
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

set_option maxHeartbeats 1000000 in
private theorem out_packedExport_tramp (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R)
    (x86 : P.arch = Arch.x86) {g : Nat} (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g)
    (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf) (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val)
    {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool}
    (cs : CodeStatic P.prog P.tbl dep fl) (epo : EpochOpens R) (pwo : RetsOpen R)
    {names : List String} {pid : EntityId} (BL : BifLink P names pid)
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
    (hasLocalInd : ∀ r n, P.prog.opAt g (cl.pos.val + 3) = some (.CallInd r n) → LocalCheck P g (cl.pos.val + 3))
    (hTramp : imm.val = [1#u64])
    (htr_p0 : mach_verify.segprod.resolver_tramp_at (P.W g).p0 (P.W g).mf cl.pos = ok true) :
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
    rw [htbl]; rfl
  have opP : ∀ q, P.prog.opAt g q = (P.W g).mf.ops.val[q]? := fun q => by
    simp [MachEv.Prog.opAt, F.table.code]
  have hopP : P.prog.opAt g cl.pos.val = some (.CallFunc f n) := by
    rw [opP]; exact cl.atOp.trans (congrArg some hcop)
  have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.thunk .applyMfaPacked) := by
    simp [MachEv.AbiTable.calleeAt, hopP, hth]
  obtain ⟨d, ab⟩ := A.absorb F.table
  obtain ⟨j0, hkj0, hj0k, hsj0, -⟩ := OpenTgtOf.to_call (τ := trajOf R) r.frames r.pc S.thunk F.table
    (cutLabels_of (S.facts g hg) F.entry) hlt hin' hB br fk ab (fun _ h => by rw [hcop] at h; cases h)
    (fun _ h => by rw [hcop] at h; cases h)
  have hsj0 : R.T.st j0 = movePc (R.T.st k.1) cl.pos.val := hsj0
  have hinj0 : InLen R.T.len j0 := hin'.le (Nat.le_of_lt hj0k)
  have hereS : RunHere P dep (movePc (R.T.st k.1) cl.pos.val) := by
    have h' := here j0 hinj0 (by rw [hsj0]; exact stack.1.1)
    rwa [hsj0] at h'
  have eqc := cl.eq
  rw [hr, hcop] at eqc
  obtain ⟨a1, kkey, m, fn, nr, h1, h2, -, h3, hpA_eq, -, -, hres, -, -, hm_lt, hf_lt, hclob⟩ :=
    BeamcProofs.RouteB.E2.one_op_applyMfaPacked_export_barrier hf eqc hexp
  have hm := r.mem k.1 hin
  have al8 := hm.al8
  have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → (R.T.st k.1).proc.ctxAddrs y = false :=
    fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)
  have key1 : P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1 = kkey.bv := by
    have h' := GuardPreRun.arg1_run (σ := R.T.st) (ev := R.T.ev) (n := j0) (g := g)
      (fun q hq => R.T.step q (hinj0.le (by omega)))
      init (by rw [hsj0]; exact stack.1.1) (by rw [hsj0]; exact fk) (S.facts g hg).code (c := cl)
      (congrArg (fun s => s.m.pc) hsj0) hcop (F.args _ _ cl A.call)
      (cs.run.noPoll_at_of (op := cl.op)
        (by rw [hsj0, fk]; simp [MachEv.Prog.opAt, (S.facts g hg).code, movePc, MState.goto, cl.atOp])
        (by rw [hcop]; simp)) h1 h2
    rwa [hsj0] at h'
  have key : unpack (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1) = some (m.val, fn.val, nr.val) := by
    rw [key1, Ks.unpack, BeamcProofs.RouteB.E2.AdmittedF0.mfaDecode_vals h3]
  obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0, args0, H⟩ :=
    bar_here S hg hp hx hl hk hI A ra
  obtain ⟨aStep, haStep⟩ := (BeamcProofs.RouteB.Checker.BarTgtRun.barrier_at H.iter).2
  have ok' := (F.table.inv ci hs).ok _ _ A.call
  have hres' : mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true :=
    resolver_call_at_congr (ok'.pb.2.trans (one_op_ext cl.eq).rest) hres
  obtain ⟨l, n1, o1, o2, o3⟩ := resolver_ops hres'
  have hnot_builtin : ¬ F0Builtin (P.prog.atomName m.val) (P.prog.atomName fn.val) nr.val ∧
      ¬ F0ArgBuiltin (P.prog.atomName m.val) (P.prog.atomName fn.val) nr.val := by
    have hna := one_op_packed_export_not_admitted hf eqc hexp (m := m) (f := fn) (n := nr) (by rw [hpA_eq])
    obtain ⟨_, _, _, _, _, hinfo, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
      GuardPreRun.packed_export_call_info (by
        obtain ⟨a1', k', m', fn', a', -, -, -, -, hpA', -, -, -, hbr⟩ :=
          BeamcProofs.RouteB.E2.one_op_applyMfaPacked_barrier_or_export hf eqc
        rcases hbr with ⟨hb, -⟩ | ⟨-, -, -, -, hpe, -⟩
        · rw [hexp] at hb
          unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_CALL_BIF at hb
          cases hb
        · have hmfa_eq : m = m' ∧ fn = fn' ∧ nr = a' := by
            have h1' : some (m, fn, nr) = some (m', fn', a') := by
              exact congrArg mach_verify.segprod.Prod.resolved (hpA_eq.symm.trans hpA')
            simpa [Option.some.injEq, Prod.mk.injEq] using h1'
          obtain ⟨rfl, rfl, rfl⟩ := hmfa_eq
          exact hpe)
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
    refine ⟨?_, hnotArg⟩
    unfold mach_verify.segprod.admitted_builtin at hna
    obtain ⟨i_m, hi_m, hna⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hna
    have hcm : i_m.val = m.val := by
      rw [← Result.ok_injective hi_m]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    have hmlt : m.val < (P.W g).atoms.val.length := (List.getElem?_eq_some_iff.mp hsm_at).1
    rw [ite_eq_right (by simp [Slice.len_val]; omega)] at hna
    obtain ⟨i_f, hi_f, hna⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hna
    have hcf : i_f.val = fn.val := by
      rw [← Result.ok_injective hi_f]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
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
      have e := Result.ok_injective hi_m'; rw [← e] at hsm'; exact hsm.symm.trans hsm')
    have hsf_eq : sf = sf' := Result.ok_injective (by
      have e := Result.ok_injective hi_f'; rw [← e] at hsf'; exact hsf.symm.trans hsf')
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
        obtain ⟨e, he, t, ht, rm, rf, ra⟩ := BeamcProofs.RouteB.E2.AdmittedF0.admitted_index (i := j) (by omega)
        rw [hji] at ht
        obtain rfl : t = (sm, sf, nr.val) := Option.some.inj (ht.symm.trans hidx)
        have hat : mach_verify.linear.table.admitted_at j dm' df' i8 = ok true := by
          unfold mach_verify.linear.table.admitted_at mach_verify.linear.table.admitted_row
          rw [he, bind_ok]
          have hae : e.arity = i8 := UScalar.eq_of_val_eq (by rw [ra, hi8_v])
          have as_b' : ∀ {β : Type} (s : Str) (g : Slice U8 → Result β),
              (do let x ← BeamcCore.CertCheck.core.str.Str.as_bytes s; g x) = g s := by
            intro β s g; unfold BeamcCore.CertCheck.core.str.Str.as_bytes
            exact bind_tc_ok (α := Slice U8) s g
          rw [ite_eq_left hae]; simp only [as_b', bind_ok]
          rw [hcmp_eq' (rm.trans hdm_v.symm), bind_ok, if_pos rfl,
            hcmp_eq' (rf.trans hdf_v.symm), bind_ok]; rfl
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
          | true => cases Result.ok_injective hcf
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
  -- Pair the `imm = [1#u64]` barrier with `CallBifApplyTrampRow`
  obtain ⟨a, b, jj, sb, dst, mB, fnB, bargs, xt, vs, haStep', BS, run', stop', md, safe, bRow, tyRow, reprB, hlenP, hmodB, hfnB, small, notBif, notArg⟩ :
      ∃ (a : SymStep) (b jj : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (dst : BeamcCore.Opt.ssa.ValId)
        (mB fnB : U32) (bargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (xt : BeamcCore.Opt.ssa.BlockId)
        (vs : List FullVal),
        ((P.X g).segs.val[ci0.val]'H.hs).steps.val[y0.2.2.1.step.val]? = some a ∧
        BarStep P g ci0 y0.2.2.1.step.val cl a mach_verify.segprod.B_CALL_APPLY imm xs roots ∧
        ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 ∧
        AtBarrier (P.X g).f (P.X g).base σ1 ∧ σ1.currentModule = (P.X g).m ∧
        BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 ∧
        BeamcProofs.CertCheck.BifVals.CallBifApplyTrampRow (P.X g) σ1 b jj sb dst mB fnB bargs xt vs ∧
        (P.X g).f.val_types.val[dst.val]? = some .Term ∧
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
      have h1' : some (m, fn, nr) = some (m', fn', a') :=
        congrArg mach_verify.segprod.Prod.resolved (hpA_eq.symm.trans hpA')
      simpa [Option.some.injEq, Prod.mk.injEq] using h1'
    obtain ⟨rfl, rfl, rfl⟩ := hmfa_eq
    rcases hbr with ⟨hb, -⟩ | ⟨-, -, -, -, hpe, -⟩
    · rw [hexp] at hb
      unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_CALL_BIF at hb
      cases hb
    obtain ⟨hstep_k, gF', hws_eq⟩ := GuardPreRun.kind_of_step
      (F.table.inv ci0 H.hs) H.call haStep hr (by rw [hpA'])
    obtain ⟨hopE, hii, hresE, nn⟩ := GuardPreRun.iter_args H.iter haStep (hexp ▸ hstep_k)
    have hctx : pin.ctx = (R.T.st k.1).proc.ctxAddr := by
      obtain ⟨_, _, _, -, -, ⟨h', -⟩, -⟩ := id H.body; exact h'
    obtain ⟨_, _, _, _, _, -, -, mv, fv, me, fe, arE1, arE2, arE3, xsw, hm_ea, hf_ea,
        hmi, hfi, hxw, hfull, hgr⟩ :=
      GuardPreRun.packed_export_call_info hpe
    have preG := (F.grow i pi0 ci0 ar00 w00 y0 psT0 lits0 H.path.2.1 H.tgt).trans
      (BeamcProofs.RouteB.Checker.WalkStateAt.iter_grow H.iter (BeamcProofs.RouteB.Checker.WalkStateAt.good_of_event H.event)).1
    have hres_pair := BeamcProofs.CertCheck.BifVals.bar_pair R0 CutStepGlue.gcGrows H.path.2.1 H.tgt H.hpc H.hs H.iter
      H.event (by rw [hopE]; unfold BeamcProofs.CertCheck.BarrierRow.IsArith mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB; decide)
      (by rw [hopE]; unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_MUL; decide)
      (by rw [hopE]; unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_CALL_DIRECT; decide)
      (by rw [hopE]; unfold BeamcProofs.CertCheck.CutWalk.IsFunArity mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_PRIM; intro ⟨h, _⟩; exact absurd h (by decide))
      (by intro h; rw [hopE] at h; unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_TAIL_APPLY at h; cases h)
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
        .inl (by unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_PRIM; decide),
        ⟨cl.pA, rets_cl, arc_cl, ard_cl, cl.arA, hri_eq, by rwa [← hws_eq], hcr_cl, gF'⟩, noNone, UScalar.cast .U32 r0,
        (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)).trans er1', ?_⟩
      have h := BeamcProofs.CertCheck.BarRetReg.callClobbers_onlyRets hcc_cl
      rw [hrets_cl, hws_eq] at h
      exact h
    have hsmall : nr.val < abiReal.xMax := by
      have h16 := (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hxw).2.1
      have e256 : abiReal.xMax = 256 := by simp [abiReal]
      omega
    rcases hbar with ⟨b', k', sb', ins', key', pr', hop0, -, -, -, -, -, -, -⟩ | ⟨hop0, -⟩ | ⟨hop0, -⟩ | ⟨hop0, -⟩ |
      ⟨hop0, (⟨himm0, -⟩ | ⟨himm1, b, jj, sb, dst, mB, fnB, bargs, xt, vs, hlen, bRow, reprB, hmR, hfR⟩)⟩
    · rw [hopE] at hop0
      have hkey := pr'.hkey
      unfold certcheck_mach.path_check.barrier_key at hkey
      cases ins' <;> simp only [mach_verify.segprod.B_CALL_APPLY] at hkey ⊢ <;>
        (try exact absurd (Result.ok_injective hkey) (by simp))
      · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        have e := Option.some.inj (Result.ok_injective hkey); rw [← e] at hop0
        dsimp only at hop0; unfold certcheck_mach.path_check.B_ADD mach_verify.segprod.B_CALL_APPLY at hop0; cases hop0
      · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        have e := Option.some.inj (Result.ok_injective hkey); rw [← e] at hop0
        dsimp only at hop0; unfold certcheck_mach.path_check.B_SUB mach_verify.segprod.B_CALL_APPLY at hop0; cases hop0
      · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        have e := Option.some.inj (Result.ok_injective hkey); rw [← e] at hop0
        dsimp only at hop0; unfold certcheck_mach.path_check.B_MUL mach_verify.segprod.B_CALL_APPLY at hop0; cases hop0
      · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        have e := Option.some.inj (Result.ok_injective hkey); rw [← e] at hop0
        dsimp only at hop0; unfold certcheck_mach.path_check.B_SEND mach_verify.segprod.B_CALL_APPLY at hop0; cases hop0
      · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        have e := Option.some.inj (Result.ok_injective hkey); rw [← e] at hop0
        dsimp only at hop0; unfold certcheck_mach.path_check.B_MAKE_FUN mach_verify.segprod.B_CALL_APPLY at hop0; cases hop0
      · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        have e := Option.some.inj (Result.ok_injective hkey); rw [← e] at hop0
        dsimp only at hop0; unfold certcheck_mach.path_check.B_CALL_FUN mach_verify.segprod.B_CALL_APPLY at hop0; cases hop0
      · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        split at hkey
        · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          split at hkey
          · cases Result.ok_injective hkey
          · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
            have e := Option.some.inj (Result.ok_injective hkey); rw [← e] at hop0
            dsimp only at hop0; unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_CALL_APPLY at hop0; cases hop0
        · cases Result.ok_injective hkey
    · rw [hopE] at hop0; unfold certcheck_mach.path_check.B_CALL_BIF mach_verify.segprod.B_CALL_APPLY at hop0; cases hop0
    · rw [hopE] at hop0; unfold certcheck_mach.path_check.B_TAIL_APPLY mach_verify.segprod.B_CALL_APPLY at hop0; cases hop0
    · rw [hopE] at hop0; unfold certcheck_mach.path_check.B_TAIL_FUN mach_verify.segprod.B_CALL_APPLY at hop0; cases hop0
    · exact absurd ((hii.trans hTramp).symm.trans himm0) (by simp)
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
            rw [hc]; exact Nat.mod_eq_of_lt hm_lt
          rw [← hmv, UScalar.val_or, ht1v]
          have hdisj : (11 : Nat) < 2 ^ 6 := by decide
          rw [show (11#u64 : U64).val = 11 from rfl, show m.val * 64 = 2 ^ 6 * m.val by omega]
          exact (Nat.two_pow_add_eq_or_of_lt hdisj m.val).symm
        have hm_eq_nat : mB.val = m.val := by
          have h1' : (if 0 = 0 then mv.bv else if 0 = 1 then fv.bv else xWord abiReal (R.T.st k.1) (0 - 2)) = mv.bv := rfl
          rw [h1'] at hmR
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
            rw [hc]; exact Nat.mod_eq_of_lt hf_lt
          rw [← hfv, UScalar.val_or, ht1v]
          have hdisj : (11 : Nat) < 2 ^ 6 := by decide
          rw [show (11#u64 : U64).val = 11 from rfl, show fn.val * 64 = 2 ^ 6 * fn.val by omega]
          exact (Nat.two_pow_add_eq_or_of_lt hdisj fn.val).symm
        have hf_eq_nat : fnB.val = fn.val := by
          have h1' : (if 1 = 0 then mv.bv else if 1 = 1 then fv.bv else xWord abiReal (R.T.st k.1) (1 - 2)) = fv.bv := rfl
          rw [h1'] at hfR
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
          have h1' : q + 2 ≠ 1 := by omega
          simp [h0, h1', movePc]; exact xWord_congr rfl rfl q
        simp only [hmap, Nat.add_comm] at reprB
        exact reprB
      have hlen_b : bargs.val.length = nr.val := by
        have h1' := (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hxw).1
        have h2' := (BeamcProofs.CertCheck.SameArgs.resolveAll_good R0 hresE).1
        rw [deref_val, hfull] at h2'
        simp only [List.length_append, List.length_cons, List.length_nil] at h2'
        omega
      exact ⟨aStep, b, jj, sb, dst, mB, fnB, bargs, xt, vs, haStep, BS', run, stop, md, safe, bRow,
        bRow.ty, reprB', hlen_b, hm_eq, hf_eq, hsmall, hnot_builtin.1, hnot_builtin.2⟩
  have free : σ1.frame.caught = none := by
    have pos := BeamcProofs.RouteB.Checker.StackRun.pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk
    obtain ⟨rq, qq, h1', h2'⟩ := BeamcProofs.CertCheck.CaughtPos.row_at bRow.code bRow.hb bRow.hk
    have at_ : (P.code.blocks σ1.currentModule)[σ1.frame.point.pc]? = some rq := by
      rw [← e5, md, bRow.pc]; exact h1'
    cases hxt : BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget (P.X g).f (P.X g).base xt with
    | some xh =>
      have erq : rq = .ext (.caughtCall
          (.callImport mB.val fnB.val
            (bargs.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry))
            (.keep (slot (P.X g).entry dst))) xh) := by
        have hsucc : BeamcProofs.Opt.Extracted.CoreToFullSsa.instr (P.X g).f (P.X g).base (P.X g).entry
            (.CallBif dst mB fnB bargs none) (P.X g).link =
            some (.control (.callImport mB.val fnB.val
              (bargs.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry))
              (.keep (slot (P.X g).entry dst)))) := by
          simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instr]
        have hcc := BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt_caughtCall (names := (P.X g).names)
          (resume := none) (i := .CallBif dst mB fnB bargs (some xt))
          (ordinary := .CallBif dst mB fnB bargs none) (e := xt)
          (call := .callImport mB.val fnB.val
            (bargs.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry))
            (.keep (slot (P.X g).entry dst)))
          (handler := xh) rfl hsucc hxt
        exact Option.some.inj (h2'.symm.trans hcc)
      rw [erq] at at_
      refine pos.none_at_row at_ ?_ ?_ ?_ <;> intro h' <;>
        first | (cases h'; done) | (intro _ h'; cases h'; done) | (intro h'; cases h'; done)
    | none =>
      have erq : ∃ failure, rq = .prim ⟨.callBif mB.val fnB.val,
          bargs.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry),
          [slot (P.X g).entry dst], failure⟩ := by
        simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge, hxt,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.bifFailure] at h2'
        cases hc : BeamcProofs.Opt.Extracted.CoreToFullSsa.continuation (P.X g).f (P.X g).base (some xt) with
        | none => rw [hc] at h2'; cases h2'
        | some fl => rw [hc] at h2'; exact ⟨fl, (Option.some.inj h2').symm⟩
      obtain ⟨failure, erq⟩ := erq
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
  obtain ⟨xh, het⟩ := bRow.het
  have clean : σ1.frame.handlers = [] := (stack.2.2.2.2.1.keep pk.handlers pk.stack).frame
  by_cases raised : ∃ q, k.1 ≤ q ∧ q < k'.1 ∧ R.T.st q = movePc (R.T.st k.1) cl.pos.val ∧ AtResolver P (R.T.st q) ∧
      (R.T.st (q + 1)).m.regs P.arch.retReg = 0
  · obtain ⟨ir, hki, hik, hsi, atR, hz⟩ := raised
    have hcalS : P.tbl.calleeAt P.prog (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc =
        some (.thunk .applyMfaPacked) := by
      rw [ft]; exact hcal
    have satq := (BeamcProofs.Sim.F0.step_call' (by rw [hsi]; exact hcalS) (R.T.step ir (hin'.le hik))).2
    rw [hsi] at satq
    have cb_i := CallContract.rowSat_callBack satq next hereS.extra
    obtain ⟨w₁, -, hna_outer, hh⟩ := resolver_holds satq Ks.sem key hsmall
    have hnone : exportOf m.val fn.val nr.val = none := by
      rw [ite_eq_right (fun h' => h'.elim hnot_builtin.1 hnot_builtin.2)] at hh
      cases he' : exportOf m.val fn.val nr.val with
      | none => rfl
      | some w =>
        rw [he'] at hh
        exact absurd (hh.2.2.1.symm.trans hz) (AL.nonzero _ _ _ _ he')
    have notFirst : ¬ P.prog.bifFirst m.val fn.val nr.val := by
      rw [ite_eq_right (fun h' => h'.elim hnot_builtin.1 hnot_builtin.2), hnone] at hh
      exact hh.2.2.2.2
    have hundef : (P.X g).code.exports mB.val fnB.val vs.length = .undefined := by
      have hlen_eq : vs.length = nr.val := (List.Forall₂.length_eq reprB).symm.trans (by simpa using hlenP)
      rw [hmodB, hfnB, hlen_eq, e5]
      exact AL.missing _ _ _ hnot_builtin.1 hnone notFirst
    have hna_src' : (P.X g).runtime.isApply mB.val fnB.val vs.length = false := by
      have hlen_eq : vs.length = nr.val := (List.Forall₂.length_eq reprB).symm.trans (by simpa using hlenP)
      rw [hmodB, hfnB, hlen_eq, e4, ← AL.applies]
      rw [Bool.eq_false_iff]; intro ht; exact hna_outer (MachEv.Prog.isApply_iff.mp ht)
    obtain ⟨r0, hr0, r0_val, hki6, hk2, fE, pE, nv, frE, hm_k, hh_k, hsp_k, hctx_k, land, PP, htrR⟩ :=
      RtOutResolver.tramp_raised_land S r x86 here hg hop he hcop fk htr_p0 hki hik hsi atR hz cb_i
    have hstep_c := callBif_undef_caught bRow md het clean hna_src' hundef
    have hev : ev = R.T.ev ir := by
      rcases id hop with ⟨h, -⟩ | ⟨-, -, -, -, -, -, h⟩
      · exact absurd he (Nat.ne_of_lt h)
      · rw [h]
        obtain ⟨i0, hki0, hik0, hsi0, -, pass0⟩ :=
          OpenTgtOf.to_call (τ := trajOf R) r.frames r.pc S.thunk F.table
            (cutLabels_of (S.facts g hg) F.entry) hlt hin' hB br fk ab
            (fun _ h => by rw [hcop] at h; cases h) (fun _ h => by rw [hcop] at h; cases h)
        have hi_eq : ir = i0 := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
          · have hc := (pass0 ir hki hlt').call
            change P.tbl.calleeAt P.prog (R.T.st ir).func (R.T.st ir).m.pc = none at hc
            rw [hsi, hcalS] at hc; cases hc
          · have htr0 : HasResolverTramp P (R.T.st i0) := ⟨cl.pos,
              by change (R.T.st i0).m.pc = _; rw [show R.T.st i0 = (trajOf R).st i0 from rfl, hsi0]; rfl,
              by have : (R.T.st i0).func = g := by change ((trajOf R).st i0).func = g; rw [hsi0]; exact ft
                 rw [this]; exact htr_p0⟩
            have atR0 : AtResolver P (R.T.st i0) := by
              have hsi0' : R.T.st i0 = movePc (R.T.st k.1) cl.pos.val := hsi0
              rw [hsi0']; rwa [hsi] at atR
            by_cases hz0 : (R.T.st (i0 + 1)).m.regs P.arch.retReg = 0
            · have htrR0 : TrampRaised P R.T.st i0 := ⟨atR0, htr0, hz0⟩
              have hlt6 : ir < i0 + 6 := by
                by_contra hge
                exact nB (i0 + 6) (by omega) (by omega) (.inr (.inr (.inl (.inr ⟨i0, htrR0, rfl⟩))))
              obtain ⟨-, opm, hom, h5⟩ := MacroWindow.tramp_at (τ := trajOf R) S.prod (hin'.le (by omega)) htrR0 hgt' hlt6
              rcases RunBounds.res_call atR hom with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                (rcases h5 with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h', -⟩ | ⟨_, h'⟩ <;> cases h')
            · have hr0' : Resolved P R.T.st i0 := ⟨atR0, hz0⟩
              have hlt4 : ir < i0 + 4 := by
                by_contra hge
                exact nB (i0 + 4) (by omega) (by omega) (.inr (.inr (.inl (.inl ⟨i0, hr0', .inl rfl⟩))))
              obtain ⟨-, -, -, opm, hom, h4⟩ := MacroWindow.resolver_at (τ := trajOf R) S.prod (hin'.le (by omega)) hr0' hgt' hlt4
              rcases RunBounds.res_call atR hom with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at h4
        rw [hi_eq]
        exact evs_at R.T hki0 hik0 hin' (fun m hkm hmi => (pass0 m hkm hmi).call)
          (fun m hmi hmk => by
            have hmi' : ir < m := by rw [hi_eq]; exact hmi
            obtain ⟨-, opm, hom, h5⟩ := MacroWindow.tramp_at (τ := trajOf R) S.prod (hin'.le (by omega)) htrR hmi' (by omega)
            rcases h5 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl, -⟩ | ⟨_, rfl⟩ <;>
              (change P.prog.opAt (R.T.st m).func (R.T.st m).m.pc = _ at hom
               simp [MachEv.AbiTable.calleeAt, hom]))
    have hin1 : InLen R.T.len (ir + 1) := hin'.le (by omega)
    have hereE : RunHere P dep (R.T.st k'.1) := here k'.1 hin' (PP.outcome.trans cb_i.running)
    have up : dep (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc = true := by
      rw [ft]; exact cs.run.depth.callFunc _ _ _ _ hopP
    have site : SiteOk P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val) := by
      have h1s := hereS.probe.window cs.probe
      have h2s := RunFrames.entrySlot_up (prog := P.prog) up
      rw [x86]
      exact ⟨RunSites.chainUp_of_run cs.run hereS.frames up, RunSites.frameUp_of_run hereS.frames up,
        hereS.heap.sep, by omega⟩
    have lims1 := BarTgtRun.stack_between (R := R) (Nat.le_succ ir) hin1
    rw [hsi] at lims1
    have limsE := BarTgtRun.stack_between (R := R) (show ir ≤ k'.1 by omega) hin'
    rw [hsi] at limsE
    have cbV : CallContract.CallBack P.arch abiReal P.prog row (movePc (R.T.st k.1) cl.pos.val)
        (asBack (R.T.st k'.1) MachEv.theNonValue (cl.pos.val + 1)) := by
      have fc := S.ret.fc
      rw [x86] at fc site cb_i ⊢
      exact back_past S.ret.row fc site coll ((tblFacts_of S x86).noSlots _ _ (by nofun) (by nofun))
        cb_i lims1.1 PP _
    have own_k : ∀ a, SiteOk P.arch abiReal P.prog a → Kept P.arch abiReal P.prog a (movePc (R.T.st k.1) cl.pos.val) →
        Kept P.arch abiReal P.prog a (asBack (R.T.st k'.1) MachEv.theNonValue (cl.pos.val + 1)) ∧
        EntryBack P.arch abiReal P.prog a (movePc (R.T.st k.1) cl.pos.val)
          (asBack (R.T.st k'.1) MachEv.theNonValue (cl.pos.val + 1)) := by
      have fc := S.ret.fc
      have sat' := satq
      rw [x86] at fc site cbV sat' ⊢
      have le : (lim (R.T.st k'.1)).toNat ≤ (lim (movePc (R.T.st k.1) cl.pos.val)).toNat := by
        rw [PP.lim]
        exact KeptStep.lim_row (limFacts_of S) sat'
      have sl : CallContract.StackLim abiReal (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1) :=
        KeptStep.stackLim_of limsE.2 hereE.probe le
      exact fun a sa ka => CalleeRun.kept_call_site S.ret.row.collects S.ret.row.noSlots saveLayout_x86 fc sa ka
        (RunSites.atCall_of_run hereS.frames up ka.frames ka.lims.1) site cbV sl limsE
    have own1 : ∀ a, SiteOk P.arch abiReal P.prog a → Kept P.arch abiReal P.prog a (movePc (R.T.st k.1) cl.pos.val) →
        Kept P.arch abiReal P.prog a (R.T.st k'.1) := fun a sa ka => by
      have h := (own_k a sa ka).1; rw [x86] at h ⊢; exact kept_asBack h
    have ent : EntryCsr P abiReal eC ks (R.T.st k.1) →
        EntryCsr P abiReal (homeCsr P.arch P.prog (asBack (R.T.st k'.1) MachEv.theNonValue (cl.pos.val + 1)))
          ks (R.T.st k'.1) := fun ent0 =>
      entry_past x86 (t0 := R.T.st k.1) rfl (fun a sa ka => (own_k a sa ka).2) homes stack.2.1 ent0
    have trav' : R.ATrav k0 (i + 1) (k'.1, 0) := by
      have h := atrav_next S r hg hop trav ep hI hp hx hl arm he ⟨land.stub, land.func, land.prop, land.window⟩ fk frE
      rwa [show k' = (k'.1, 0) from Prod.ext rfl hk2] at h
    let eU : Exception := ⟨.error, .atom atomUndef, .nil⟩
    let σ' : State World := ⟨BeamcProofs.RouteB.Checker.RaiseFrom.landed σ1.advance xh.handler eU,
      σ1.stack, (σ1.charge (P.X g).runtime 1).2.process⟩
    have hstep_eq : FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next (σ1.charge (P.X g).runtime 1).1 σ' := hstep_c
    have hundef_ev : R.T.ev ir = [] := by
      rw [ite_eq_right (fun h' => h'.elim hnot_builtin.1 hnot_builtin.2), hnone] at hh
      exact hh.1
    have hlow := BeamcProofs.Top.resumeStep_next hstep_eq
    have safe' := BeamcProofs.SsaSym.Ext.safeFrom_next safe hlow
    have hsil_tot : eraseInternalEvents (tr1 ++ (σ1.charge (P.X g).runtime 1).1) = eraseInternalEvents (ev : Trace) := by
      rw [hev, hundef_ev, eraseInternalEvents_append, sil, BeamcProofs.CertCheck.TailVals.charge_erase σ1 1]; rfl
    have heff : ∀ w₂, (R.T.st (ir + 1)).proc.world = w₂ → P.runtime.worldEffect σ1.proc.world w₂ := by
      intro w₂ hw₂
      rw [ite_eq_right (fun h' => h'.elim hnot_builtin.1 hnot_builtin.2), hnone] at hh
      exact effect_of_quiet pk (hw₂ ▸ hh.2.1)
    have hstack' : StackR P abiReal R row ks σ' (R.T.st k'.1) :=
      stack_past S x86 BL (hpid k.1 hin) rfl hereS next (by rw [Ks.sem]; nofun) (by rw [Ks.sem]; rfl) satq PP
        own1 stack pk rfl (fun _ => rfl) free (.of_eq rfl) heff
    have hr0' : (asBack (R.T.st k'.1) MachEv.theNonValue (cl.pos.val + 1)).m.regs P.arch.retReg =
        MachEv.theNonValue := by rw [e0, asBack_ret]
    have cbV' := cbV
    have vV : heapView P.arch P.prog (R.T.st k'.1) = heapView P.arch P.prog
        (asBack (R.T.st k'.1) MachEv.theNonValue (cl.pos.val + 1)) := by
      rw [x86]; exact asBack_view.symm
    have named : n ≠ opt_verify.seg.NONE := by
      rcases (cs.run.rowRoots g cl.pos.val _ hcal (.inl coll)).1 with ⟨f', n', h', hn⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
      · cases Option.some.inj (h'.symm.trans hopP)
        exact fun e' => hn (by rw [e']; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
      · cases h'.symm.trans hopP
      · cases h'.symm.trans hopP
    refine .returned land (homeCsr P.arch P.prog (asBack (R.T.st k'.1) MachEv.theNonValue (cl.pos.val + 1)))
      (runs_core (ret := MachEv.theNonValue) R0 S hg hI H
        (fun s n' h' => by rw [hcop] at h'; cases h')
        (fun _ _ _ h' _ _ => by rw [hcop] at h'; cases h') run stop rfl (fun R' st2 res held hreg =>
          .inl ⟨.inr (by
            have hstep_w : FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next (σ1.charge (P.X g).runtime 1).1 σ' := hstep_c
            exact ⟨σ', .inl ⟨not_atTail bRow.hb bRow.hk bRow.pc,
              ⟨_, hstep_w, by rw [hev, hundef_ev, BeamcProofs.CertCheck.TailVals.charge_erase σ1 1]; rfl⟩, hstack'⟩,
              ⟨bRow.hb, bRow.pc, bRow.hk, held⟩⟩), hreg⟩) ?_) ent
    intro pi' ci' ar0' w0' t' y' psT' ps'' lits' ar' ar2' st' st2' cur' cur2' step' op' imm' args' H'
    obtain ⟨aStep2, haStep2⟩ := (BeamcProofs.RouteB.Checker.BarTgtRun.barrier_at H'.iter).2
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
      obtain ⟨r0', rets_cl, arc_cl, ard_cl, hr0_cl, hrets_cl, hcc_cl, hcr_cl⟩ := packed_export_call_clob hpe2
      have hri_eq : cl.pA.ri = cl.pB.ri := by rw [hpA2]
      rw [hpA2_eq, hri_eq] at hr0_cl
      obtain rfl : r0' = r1 := Option.some.inj (hr0_cl.symm.trans hr1)
      refine ⟨hexp ▸ hstep_k2, by
        unfold certcheck_mach.barrier_collects certcheck_mach.barrier_rt_row
          mach_verify.segprod.B_CALL_APPLY
          mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB mach_verify.segprod.B_MUL
          mach_verify.segprod.B_BIFCMP
        simp,
        .inl (by unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_PRIM; decide),
        ⟨p2, rets_cl, arc_cl, ard_cl, cl.arA, by rw [hpA2_eq, hri_eq], by rwa [← hws_eq2], hcr_cl, gF2⟩, noNone2, UScalar.cast .U32 r0',
        (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)).trans er1', ?_⟩
      have h := BeamcProofs.CertCheck.BarRetReg.callClobbers_onlyRets hcc_cl
      rw [hrets_cl, hws_eq2] at h
      exact h
    have hs' := H'.hs
    have I' := F.table.inv ci' hs'
    have hy' := BeamcProofs.RouteB.Checker.Walk.iter_running H'.iter
    obtain ⟨_, _, _, -, -, -, -, -, -, tpc'⟩ := id H'.body
    obtain ⟨hka', -⟩ := id BS2
    obtain ⟨a', ha2', hn'⟩ := BeamcProofs.CertCheck.OpenTgt.event_next H'.iter H'.event (.inl ⟨_, _, _, _, rfl⟩)
    obtain rfl : aStep2 = a' := Option.some.inj (haStep2.symm.trans ha2')
    obtain ⟨a2, sT⟩ := stepTo_of H'.iter H'.event (.inl ⟨_, _, _, _, rfl⟩)
      (by rw [hn']; exact bar_lt H'.run hs' H'.tgt hy' haStep2 hka' I'.cap) H'.call
    have ri' := (I'.lp _ _ H'.call).2.ri
    have pc' : TgtPc (P.X g) (P.W g) pin ci' (R.T.st k'.1) (restart ar2' st2' cur2') :=
      ResolverTgt.tgtPc_resolver_of (T := F.table) hs' tpc' sT (F.fwd ci' hs')
        (by rw [ri', eA]; exact F.ri.1) (by rw [ri', eA]; exact F.ri.2) ho hr fun d ab =>
          ⟨fE.trans fk.symm, pE, by rw [eA]; exact hsp_k, by rw [eA]; exact hctx_k,
            fun h => PP.entered.symm ▸ cb_i.entered h,
            fun hd hf0 => by
              refine .inl ?_
              rw [PP.entered]
              have hsat' := satq
              unfold MachEv.RowSat at hsat'
              rw [next] at hsat'
              exact hsat'.1.2.2.2.1.trans hf0⟩
    have seenV : Reads.ofState (seen (P.X g) (P.W g) ci' (R.T.st k'.1) (restart ar2' st2' cur2')).m =
        Reads.ofState (asBack (R.T.st k'.1) MachEv.theNonValue (cl.pos.val + 1)).m := by
      rw [seen_step F.table hs' (F.fwd ci' hs') sT ho hr]
      exact reads_asBack (by rwa [← e0])
    have notMap : ¬ (op' = certcheck_mach.path_check.B_PRIM ∧ imm'.val[0]? = some 11#u64) := by
      obtain ⟨hopE2, -⟩ := GuardPreRun.iter_args H'.iter haStep2 (hexp ▸ hstep_k2)
      intro ⟨hopB, _⟩; rw [hopE2] at hopB
      unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_PRIM at hopB; cases hopB
    have hresTy2 : ∀ bar, ps''.bars.val[psT'.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
        ar'.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term := by
      intro bar hbar q hq u hu; exact bRow.ty
    refine ⟨barTgt_core (σv := asBack (R.T.st k'.1) MachEv.theNonValue (cl.pos.val + 1)) R0 CutStepGlue.gcGrows S r x86 hg G B hmf frame epo pwo H' (.inl ⟨f, hcop⟩) named haStep2 BS2
      (Nat.le_of_lt hlt) hin' trav' pc' cbV' (cbV'.rootsMove S.ret.row.collects) seenV vV rfl (.inr ⟨hr0', by intro; exact nv, notMap⟩)
      hresTy2 notMap
      (BeamcProofs.RouteB.Checker.BarTgtRun.barStackOk_of_here S cs hereS fk
        (fun _ => cs.run.depth.callFunc _ _ _ _ hopP)),
      fun bar hbar => by
        rw [seenV]
        exact held_core R0 S hg H' haStep2 BS2 (R' := Reads.ofState (asBack (R.T.st k'.1) MachEv.theNonValue (cl.pos.val + 1)).m)
          hr0' hbar notMap⟩
  · -- the resolver returned an export's x-entry (`raised = false`)
    have ret : ∀ q, k.1 ≤ q → q < k'.1 → R.T.st q = movePc (R.T.st k.1) cl.pos.val → AtResolver P (R.T.st q) →
        (R.T.st (q + 1)).m.regs P.arch.retReg ≠ 0 := fun q h1 h2 h3 h4 h5 => raised ⟨q, h1, h2, h3, h4, h5⟩
    obtain ⟨j, K, hkj⟩ := span_resolver (τ := trajOf R) r.frames r.pc S.prod F.table S.shared hg S.thunk
      (cutLabels_of (S.facts g hg) F.entry) hlt hin' hB nB br fk ab ho hres' ret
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
    obtain ⟨w₁, -, hna_outer, hh⟩ := resolver_holds sat Ks.sem key hsmall
    have hna_src' : (P.X g).runtime.isApply mB.val fnB.val vs.length = false := by
      have hlen_eq : vs.length = nr.val := (List.Forall₂.length_eq reprB).symm.trans (by simpa using hlenP)
      rw [hmodB, hfnB, hlen_eq, e4, ← AL.applies]
      rw [Bool.eq_false_iff]; intro ht; exact hna_outer (MachEv.Prog.isApply_iff.mp ht)
    obtain ⟨wExp, hew, hr1, htr, hkeepX⟩ : ∃ wExp, exportOf m.val fn.val nr.val = some wExp ∧
        (R.T.st (j + 1)).m.regs P.arch.retReg = wExp ∧ R.T.ev j = [] ∧
        (∀ i < nr.val, ∀ v, FullRepr (heapView P.arch P.prog (movePc (R.T.st k.1) cl.pos.val))
            (xWord abiReal (movePc (R.T.st k.1) cl.pos.val) i) v →
          FullRepr (heapView P.arch P.prog (R.T.st (j + 1))) (xWord abiReal (R.T.st (j + 1)) i) v) := by
      rw [ite_eq_right (fun h' => h'.elim hnot_builtin.1 hnot_builtin.2)] at hh
      cases he' : exportOf m.val fn.val nr.val with
      | none =>
        rw [he'] at hh
        exact absurd hh.2.2.1 (ret j lo (by omega) hj K.res.1)
      | some w =>
        rw [he'] at hh
        exact ⟨w, rfl, hh.2.2.1, hh.1, hh.2.2.2.2⟩
    obtain ⟨h, hh1, at_, hmE, hexpC, hlenE, htermsP⟩ := AL.function m.val fn.val nr.val wExp hnot_builtin.1 hew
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
      have h' := back_past S.ret.row fc86 siteS coll ((tblFacts_of S x86).noSlots _ _ (by nofun) (by nofun)) cb0 lims1.1 PP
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
        rw [ite_eq_left hsmall] at hh'
        obtain ⟨-, -, hh'⟩ := hh'
        rw [ite_eq_right (fun h'' => h''.elim hnot_builtin.1 hnot_builtin.2), hew] at hh'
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
    obtain ⟨l1, l2, -⟩ := land_of (j := j + 4) br lo (by omega) K.out K.pass K.res.1 K.res.2 hopj resj mid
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
        have hnt6 : ∀ i0, TrampRaised P R.T.st i0 → j + 4 ≠ i0 + 6 := fun i0 ht0 heq => by
          obtain ⟨-, opm, hom, h5⟩ := MacroWindow.tramp_at (τ := trajOf R) S.prod (hin'.le (by omega)) ht0 (j := j) (by omega) (by omega)
          change opOf P ((trajOf R).st j) = some opm at hom
          rw [hopj] at hom
          cases hom
          rcases resj with ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
            (rcases h5 with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h', -⟩ | ⟨_, h'⟩ <;> cases h.symm.trans h')
        exact (arr_enter (i := j + 3) back4 (pastWindow_enter_res deep hnt6) (deep (j + 3) (by omega) (by omega))).symm
    -- the source's step: caught `CallBif` enters `P.X h` with handler `some xh.handler`
    obtain ⟨evs, er2, hstep⟩ : ∃ evs, eraseInternalEvents evs = [] ∧
        FullSsa.step (P.X g).runtime (P.X g).code σ1 =
          .next evs (entered (P.X g).runtime { σ1 with stack := applyContH σ1 (slot (P.X g).entry dst) (some xh.handler) :: σ1.stack }
            (P.X h).m (P.X h).base vs) := by
      refine ⟨(σ1.charge (P.X g).runtime 1).1, BeamcProofs.CertCheck.TailVals.charge_erase σ1 1, ?_⟩
      rw [callBifApplyTrampRow_step bRow md het clean]
      have hexpX : (P.X g).code.exports mB.val fnB.val vs.length = .function (P.X h).base := by
        have hlen_eq : vs.length = nr.val := (List.Forall₂.length_eq reprB).symm.trans (by simpa using hlenP)
        rw [hmodB, hfnB, hlen_eq, e5]; exact hexpC
      simp [execTerm, bRow.args, invokeExport, invokeResolved, hna_src', hexpX, hmodB, hmE,
        enterCall, entered, State.charge, applyContH, finishCaughtCall, TracedStep.prepend]
    have safeX := safe
    have runX := run
    rw [e4, e5] at hstep safe run
    have hlow := BeamcProofs.Top.resumeStep_next hstep
    have safe' := BeamcProofs.SsaSym.Ext.safeFrom_next safe hlow
    have pend4 : Pend P R (⟨g, c, chOf p (i + 1), homeCsr P.arch P.prog (R.T.st (j + 3)), pin, k0, k, R.T.st (j + 3),
        applyContH σ1 (slot (P.X g).entry dst) (some xh.handler)⟩ :: ks) k'.1 := by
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
        R.T.st (j + 3), applyContH σ1 (slot (P.X g).entry dst) (some xh.handler)⟩ := by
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
              (fun s n' h' => by rw [hcop] at h'; cases h')
              (fun _ _ _ h' _ _ => by rw [hcop] at h'; cases h'))
        obtain ⟨rfl, -⟩ := sil_det run2 runX stop2 stop
        exact h' (not_atTail bRow.hb bRow.hk bRow.pc)
      unfold ResumeOk
      simp only [chOf_length]
      refine ⟨by have := mem_resumes hg hp (by omega : i < p.shape.len) (.inr hk); rwa [hx.1] at this,
        leftNone_congr ln same, fun _ _ => trivial, ?_, ?_⟩
      · intro kr hret trav rest ts vals σs' back safe tb rt repr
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
            (fun s n' h' => by rw [hcop] at h'; cases h')
            (fun _ _ _ h' _ _ => by rw [hcop] at h'; cases h') runX stop rfl (fun R' st2 res held hreg =>
              .inl ⟨.inl (by
                have landB : BeamcProofs.CertCheck.CutWalk.SrcRet (P.X g).runtime (P.X g).code (P.X g).entry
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
                  ⟨v, by rw [hframe]; simp [RegFile.write], by rw [eA, eP]; exact hv⟩), hreg⟩) ?_
          intro pi' ci' ar0' w0' t' y' psT' ps'' lits' ar' ar2' st' st2' cur' cur2' step' op' imm' args' H'
          obtain ⟨aStep2, haStep2⟩ := (BeamcProofs.RouteB.Checker.BarTgtRun.barrier_at H'.iter).2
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
              .inl (by unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_PRIM; decide),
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
            rw [seen_step F.table hs' (F.fwd ci' hs') sT ho hr]; rfl
          have resTy2 : ∀ bar, ps''.bars.val[psT'.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
              ar'.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term := by
            obtain ⟨first2, seenA2, -⟩ := bar_at H'
            obtain ⟨hopE2, hii2, hresE2, nn2⟩ := GuardPreRun.iter_args H'.iter haStep2 (hexp ▸ hstep_k2)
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
                (by rw [hopE2]; unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_CALL_DIRECT; decide)
                (by rw [hopE2]; unfold BeamcProofs.CertCheck.CutWalk.IsFunArity mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_PRIM; intro ⟨h, _⟩; exact absurd h (by decide))
                (by intro h; rw [hopE2] at h; unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_TAIL_APPLY at h; cases h)
                H'.body seenA2 H'.facts H'.noNew F.call.lk F.call.lf F.call.stat F.call.small F.edge.wf F.edge.heap
                (by rw [eA]; exact al8) (by rw [eA]; exact hnc) hresE2 nn2
                (argWord := fun q => if q = 0 then mv2.bv else if q = 1 then fv2.bv else xWord abiReal (R.T.st k.1) (q - 2))
                (fun coh e1 _ => GuardPreRun.packed_export_words S.call.xr S.call.hoff hmi2 hfi2 hxw2 hfull2 hresE2 nn2 H'.facts.1
                  (hgr2.1.trans (gF2.1.trans preG2))
                  (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (hgr2.trans gF2) F.room) H'.facts.2.2.2.1 coh (e1.trans hctx2))
            rcases hbar2 with ⟨b2, k2, sb2, ins2, key2, pr2, hop02, -, -, -, rt2, -⟩ |
              ⟨hop02, -⟩ | ⟨hop02, -⟩ | ⟨hop02, -⟩ | ⟨-, (⟨himm0, -⟩ | ⟨-, b2, jj2, sb2, dst2, mB2, fnB2, bargs2, xt2, vs2, -, bRow2, -⟩)⟩
            · have hk_eq : key2.1 = certcheck_mach.path_check.B_CALL_APPLY := by
                have : mach_verify.segprod.B_CALL_APPLY = key2.1 := hopE2 ▸ hop02
                rw [← this]; unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_CALL_APPLY; rfl
              obtain ⟨d2, _, _, _, _, _, _, cRow2, heq2, -⟩ := pr2.callApply hk_eq F.edge.wf md2 (BeamcProofs.SsaSym.Ext.safeFrom_now safe2)
              exact rt2 (by rw [heq2]; intro _ _ _ h; cases h) (fun d hd => by
                rw [heq2] at hd
                obtain rfl : d = d2 := by simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hd
                exact cRow2.ty) (F.fwd ci' H'.hs) _ H'.path.2.2.1 H'.facts2.2.2.1
            · rw [hopE2] at hop02; unfold certcheck_mach.path_check.B_CALL_BIF mach_verify.segprod.B_CALL_APPLY at hop02; cases hop02
            · rw [hopE2] at hop02; unfold certcheck_mach.path_check.B_TAIL_APPLY mach_verify.segprod.B_CALL_APPLY at hop02; cases hop02
            · rw [hopE2] at hop02; unfold certcheck_mach.path_check.B_TAIL_FUN mach_verify.segprod.B_CALL_APPLY at hop02; cases hop02
            · exact absurd ((hii2.trans hTramp).symm.trans himm0) (by simp)
            · intro bar hbar q hq u hu
              have hlt_u : u.val < (P.X g).f.val_types.val.length := by
                have := bRow2.ty; exact (List.getElem?_eq_some_iff.mp this).1
              exact bRow2.ty
          have hnotMap2 : ¬ (op' = certcheck_mach.path_check.B_PRIM ∧ imm'.val[0]? = some 11#u64) := by
            obtain ⟨hopE2, -⟩ := GuardPreRun.iter_args H'.iter haStep2 (hexp ▸ hstep_k2)
            intro h; rw [hopE2] at h; unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_PRIM at h; cases h.1
          refine ⟨barTgt_core R0 CutStepGlue.gcGrows S r x86 hg G B hmf frame epo pwo H' (.inl ⟨f, hcop⟩) named haStep2 BS2
            (by omega : k.1 ≤ kr) hinKr trav.1 pcT (σv := movePc (R.T.st kr) (cl.pos.val + 1)) cbV
            (cbV.rootsMove S.ret.row.collects) seenV
            (MachEv.heapView_congr rfl rfl rfl) rfl (.inl ⟨v, hv⟩) resTy2 hnotMap2
            (BeamcProofs.RouteB.Checker.BarTgtRun.barStackOk_of_here S cs hereS fk (fun _ =>
              Eq.mp (congrArg₂ (fun a b => dep a b = true) fk rfl) upS)),
            fun bar hbar => ?_⟩
          rw [seenV]
          exact held_core R0 S hg H' haStep2 BS2 (R' := Reads.ofState (movePc (R.T.st kr) (cl.pos.val + 1)).m) rfl hbar hnotMap2
        obtain ⟨σ2, tr2, σ', -, -, -, rfl, -, -, inv⟩ :=
          inv_call R0 CutStepGlue.gcGrows CutStepGlue.gcGrows.2 F.call FF.link FF.lits FF.paths FF.acc hp hx hl hsrc hI runs
            (r.opens (g := g) trav.1 _ _)
        exact inv_congr inv same
      · intro xh' hxh'
        have hxheq : xh' = xh.handler := Option.some.inj (by simpa [applyContH] using hxh'.symm)
        subst hxheq
        have FF := S.facts g hg
        have hsrc := src_rtcall FF S.trace F.segs hp (Nat.lt_of_succ_lt hl) hk
        have same : ∀ q < i + 1, shiftCh (chOf p (i + 1)) (fun _ => 0) q = push π i (p.choice i) q := by
          intro q hq
          rw [shiftCh_chOf hq]
          unfold push
          split
          · next h' => rw [h']
          · exact hx.2.2 q (by omega)
        exact BeamcProofs.RouteB.Checker.ResumeExc.resumeExcOk_of_inv_call (row := row) R0 CutStepGlue.gcGrows
          F S hp hx hl hsrc rfl rfl rfl (by rw [chOf_length]) same hI (r.opens (g := g) trav.1 _ _)
    refine .entered ⟨h, _, List.append tr1 evs, hh1, ?_, RetArm.srcPlus_snoc run hlow, ?_⟩
    · show eraseInternalEvents (List.append tr1 evs) = eraseInternalEvents (ev : Trace)
      rw [hev]
      exact (eraseInternalEvents_append tr1 evs).trans (by rw [sil, er2]; rfl)
    show WContract P R (StackR P abiReal R row) (wc (.cut h (P.entry h))) _ (j + 4, 0)
    simp only [WContract, dec_wc]
    refine ⟨hh1, ⟨hcut, by rw [r.U]; exact l2⟩, fun q => (R.T.st (j + 4)).m.regs q,
      ⟨(R.T.st (j + 4)).m.regs (P.X h).arch.spReg, (R.T.st (j + 4)).proc.ctxAddr,
        heapView (P.X h).arch (P.X h).prog (R.T.st (j + 4))⟩, ⟨g, c, chOf p (i + 1),
        homeCsr P.arch P.prog (R.T.st (j + 3)), pin, k0, k, R.T.st (j + 3),
        applyContH σ1 (slot (P.X g).entry dst) (some xh.handler)⟩ :: ks,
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
        ⟨fun h => by simp [applyContH] at h, fun hl => by
          rw [f3] at hl
          exact hasLocalInd _ _ (by rw [← p3]; rwa [f3] at hop3)⟩
    · exact ahead3.keep rfl rfl rfl (by rw [E.proc]) (by rw [E.proc]) (by rw [E.proc]) le34
    · show RetChain P _ (R.T.st (j + 4)).func
      rw [E.func]
      refine ⟨⟨[dst], Nat.le_refl _, rfl, ?_⟩, rc3⟩
      rw [S.rets h hh1]
      exact .cons tyRow .nil
    · refine ⟨⟨rfl, fun q hq => ?_⟩, BeamcProofs.CertCheck.CaughtPos.Held.of_none rfl (fun q hq => ?_)⟩
      · have hq : q ∈ applyContH σ1 (slot (P.X g).entry dst) (some xh.handler) :: σ1.stack := hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨nh3.1, by simp [applyContH]⟩
        · exact nh3.2 q hq
      · have hq : q ∈ applyContH σ1 (slot (P.X g).entry dst) (some xh.handler) :: σ1.stack := hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact free
        · exact hd3.clear q hq
    · exact EntryCsrOf.entryCsr_enter reg34 S.ret.fc slots34 le34 csr3

/-- `RtOut` for a non-tail `THUNK_APPLY_MFA_PACKED` export barrier, dispatching between the plain
(`imm = []`) and Option B cold trampoline (`imm = [1#u64]`) paths. -/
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
    (noLocalInd : imm.val = [] → ∀ r n, P.prog.opAt g (cl.pos.val + 3) = some (.CallInd r n) → ¬ LocalCheck P g (cl.pos.val + 3))
    (hasLocalInd : imm.val = [1#u64] → ∀ r n, P.prog.opAt g (cl.pos.val + 3) = some (.CallInd r n) → LocalCheck P g (cl.pos.val + 3)) :
    RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
      (movePc (R.T.st k.1) cl.pos.val) := by
  have eqc := cl.eq
  rw [hr, hcop] at eqc
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, ⟨tramp, htr, himm_t⟩, -⟩ :=
    BeamcProofs.RouteB.E2.one_op_applyMfaPacked_export_barrier hf eqc hexp
  have F := S.fn g hg
  have ok' := (F.table.inv ci A.bar.1).ok _ _ A.call
  have htr_p0 : mach_verify.segprod.resolver_tramp_at (P.W g).p0 (P.W g).mf cl.pos = ok tramp :=
    (BeamcProofs.RouteB.Checker.AbsorbedOf.resolver_tramp_at_congr ok'.pb.2).symm.trans
      ((BeamcProofs.RouteB.Checker.AbsorbedOf.resolver_tramp_at_congr (one_op_ext cl.eq).rest).symm.trans htr)
  cases tramp with
  | false =>
    have hno : imm.val = [] := by simpa using himm_t
    exact out_packedExport_plain R0 S r x86 hg G B hmf frame cs epo pwo BL hpid Ks AL init here callers hop trav ep
      hI hp hx hl hk arm stack A he ra run stop pk hcop hf hr hexp sil csrs pend regions (noLocalInd hno) hno
  | true =>
    have htrE : imm.val = [1#u64] := by simpa using himm_t
    exact out_packedExport_tramp R0 S r x86 hg G B hmf frame cs epo pwo BL hpid Ks AL init here callers hop trav ep
      hI hp hx hl hk arm stack A he ra run stop pk hcop hf hr hexp sil csrs pend regions (hasLocalInd htrE) htrE htr_p0

end BeamcProofs.RouteB.Checker.RtOutApplyEnter
