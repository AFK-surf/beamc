import BeamcProofs.RouteB.Checker.CutWholeSync
import BeamcProofs.RouteB.Checker.RtcallClause

/-!
# CUT `.rtcall` arm and clause (`Wall 1 A2`, Fable/Lead Option A)

`rtcall_arm_cut` and `rtcall_clause_cut` consume `RtOutCut` (from `RtOutRun`, `RtOutResolver`,
`RtOutApplyMfa`, `RtOutApplyFun`, `RtOutCallApply`, `RtOutApplyEnter`) and emit `semWCut.SrcPlus`
and `wholeCheckedCut.Contract` (carrying `SafeFromWCut`). The strict `rtcall_arm` and
`rtcall_clause` in `RtcallArm.lean` / `RtcallClause.lean` are left untouched.
-/

namespace BeamcProofs.RouteB.Checker.RtcallCut

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CallMove (ArithReads CallRuns CallStat CallTgt NoArithAt arith_free arith_raises call_stops inv_arith inv_call)
open BeamcProofs.CertCheck.CutChecked (EmptyPos RunAt inv_congr)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace (LP LabelsBelow)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.BranchHopOf (BranchRun CutLabels)
open BeamcProofs.RouteB.Checker.CallResume (NotArith noArithAt_of)
open BeamcProofs.RouteB.Checker.CutCompose (low)
open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.RouteB.Checker.CutUnwindEntry
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeSync
open BeamcProofs.RouteB.Checker.EmptyCall (SegsOk rtcall_next shiftCh_chOf)
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.LeftArm (TailStep left_arm oweL_of stackL_of)
open BeamcProofs.RouteB.Checker.LeftEnd (left_ret)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (ProducerOf)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.Pending (pend_hop)
open BeamcProofs.RouteB.Checker.RetArm (low_next srcSteps_of)
open BeamcProofs.RouteB.Checker.RtcallArm
open BeamcProofs.RouteB.Checker.RtcallClause
open BeamcProofs.RouteB.Checker.UnwindPos
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.SsaSym.Ext (AtBarrier ProcKeep Quiet ResVia)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Sim
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Top

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}
  {Stack : List (Kont World) → State World → MachEv.State World → Prop}

/-- A silent `ResVia` prefix followed by an explicit silent `SyncStep` gives a `semWCut.SrcPlus`
with the same (empty) erased trace. -/
private theorem srcPlus_WCut_of_resVia_sync
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {Q : State World → Prop} {σs σ1 : State World} {tr1 : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (run : ResVia Q P.runtime P.code σs tr1 σ1)
    (atSync : isSyncCallSite P.code σ1)
    (hs : SyncStep P.runtime σ1.process.pid P.prog.f0Adm drainPrefix σ1.process.world pending w') :
    (semWCut P mabi R drainPrefix).SrcPlus σs tr1
      { σ1 with process := { σ1.process with
          world := w'
          mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } } := by
  induction run with
  | refl s =>
    exact ⟨_, [], [], .inr ⟨atSync, rfl, pending, w', hs, rfl⟩, Sem.SrcSteps.refl _, rfl⟩
  | step _ h1 rest ih =>
    obtain ⟨_, a, b, ha, hb, heq⟩ := ih atSync hs
    exact ⟨_, _, _, .inl h1, Sem.SrcSteps.step (S := semWCut P mabi R drainPrefix) ha hb,
      by rw [heq]; rfl⟩

private theorem srcSteps_trans {S : Sem} :
    ∀ {s1 s2 s3 : S.Src} {tr1 tr2 : List S.Ev},
      S.SrcSteps s1 tr1 s2 → S.SrcSteps s2 tr2 s3 → S.SrcSteps s1 (tr1 ++ tr2) s3
  | _, _, _, _, _, .refl _, h2 => by simpa using h2
  | _, _, _, _, _, .step h1 hrest, h2 => by
    have ih := srcSteps_trans hrest h2
    exact (List.append_assoc _ _ _).symm ▸ Sem.SrcSteps.step h1 ih

private theorem srcPlus_trans {S : Sem} {s1 s2 s3 : S.Src} {tr1 tr2 : List S.Ev}
    (h1 : S.SrcPlus s1 tr1 s2) (h2 : S.SrcPlus s2 tr2 s3) : S.SrcPlus s1 (tr1 ++ tr2) s3 := by
  obtain ⟨sm, a, b, ha, hb, rfl⟩ := h1
  obtain ⟨sm2, c, d, hc, hd, rfl⟩ := h2
  exact ⟨sm, a, b ++ (c ++ d), ha, srcSteps_trans hb (Sem.SrcSteps.step hc hd), by simp [List.append_assoc]⟩

/-- **`StepWCut`'s `.rtcall` clause at a `f0SyncOnly` call that returned** (`CallRunsSync` +
`AnsweredSync`). Uses `inv_call` via `CallRunsSync.toCallRuns`, and lifts the explicit `SyncStep`
to `semWCut.SrcPlus` via `srcPlus_WCut_sync_snoc` (or `srcPlus_WCut_of_resVia_sync` for `AtTail`). -/
theorem rtcall_arm_cut (R0 : Reads) (gcG : GcGrows) (Sh : P.Shared)
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {g c k0 i : Nat} (hg : g < P.nfun) (F : FnFacts P g) (T : TableOf P g) (tr : P.TraceOk) (segs : SegsOk P g)
    (S : CallStat (P.X g)) (lk : (P.X g).LinkOk) (lf : (P.X g).LitFacts)
    {π : Nat → Nat} {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i)
    (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall) {k k' : Nat × Nat} {ev : List (semM P mabi).Ev}
    (trav : R.Trav g c k0 i k) (hop : R.T.hop R.B R.E k ev k')
    (nx : (¬ R.Cut k' ∧ (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length ∧ ¬ R.U k'.1) ∧
      EmptyPos (P.X g) (P.W g) R.Cut c (push π i (p.choice i)) (i + 1) k')
    (running : (R.T.st k.1).outcome = .running) {eC eC' : Nat → BitVec 64} {pin : EntryPin} {ks : List (Kont World)}
    {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    (runs : CallRunsSync (P.X g) eC eC' pin c drainPrefix (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g)
      (push π i (p.choice i)) i σs (R.T.st k.1) (R.T.st k'.1)
      (AnsweredSync P mabi (P.X g) drainPrefix Stack ks (R.T.st k'.1) ev))
    (opens : ∀ k', R.ATrav k0 (i + 1) k' →
      SlotOpens (P.X g) c (P.cm g k0) (push π i (p.choice i)) i (R.T.st k'.1))
    (ent : EntryCsr P mabi eC' ks (R.T.st k'.1)) (pend : Pend P R ks k'.1)
    (safe : SafeFromWCut P mabi R drainPrefix σs) :
    (∃ σs' evs, (semWCut P mabi R drainPrefix).erase evs = (semWCut P mabi R drainPrefix).erase ev ∧
      (semWCut P mabi R drainPrefix).SrcPlus σs evs σs' ∧
      (wholeCheckedCut P mabi R drainPrefix Stack).Contract (wc (.resume g c (chOf p (i + 1)))) σs' k') ∨
    ∃ b σs' evs, ((b = true ∧ (semWCut P mabi R drainPrefix).SrcPlus σs evs σs') ∨
        (b = false ∧ σs' = σs ∧ evs = [] ∧ wdepthT R k' ≤ wdepthT R k)) ∧
      eraseInternalEvents (ev : Trace) = eraseInternalEvents (List.append evs (oweL P σs')) ∧
      (wholeCheckedCut P mabi R drainPrefix Stack).Contract (wc (.left g c (chOf p (i + 1)) b)) σs' k' := by
  obtain ⟨σ1, tr1, σ', run, er, -, hQ, la, ln, hI'⟩ := inv_call R0 gcG gcG.2 S lk lf F.paths F.acc hp hx hl
    (src_rtcall F tr segs hp (by omega) hk) hI runs.toCallRuns (opens k' (.hop trav.1 hop nx.1.1 nx.1.2.1))
  obtain ⟨eA, eP, -, e1, e2, -⟩ := id (Sh g hg)
  have run' := run
  rw [e1, e2] at run'
  obtain ⟨atSync, pending, w', hsync, hAns⟩ := hQ
  have atSync' : isSyncCallSite P.code σ1 := by rwa [e2] at atSync
  have hsync' : SyncStep P.runtime σ1.process.pid P.prog.f0Adm drainPrefix σ1.process.world pending w' := by
    rw [e1, eP] at hsync
    exact hsync
  let σsync : State World :=
    { σ1 with process := { σ1.process with
        world := w'
        mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } }
  have hsafeSync : SafeFromWCut P mabi R drainPrefix σsync := (safe.of_resVia run').of_sync atSync' hsync'
  rcases hAns with ⟨nt, ⟨e, hs, he⟩, st⟩ | ⟨at_, rfl, pr, trc, step, he, st, tw⟩
  · have hplus : (semWCut P mabi R drainPrefix).SrcPlus σs (tr1 ++ e) σ' :=
      srcPlus_WCut_sync_snoc R (srcSteps_of run') atSync' hsync' (low_next Sh hg hs)
    have hsafe' : SafeFromWCut P mabi R drainPrefix σ' := hsafeSync.of_srcPlus
      ⟨σ', e, [], .inl (low_next Sh hg hs), Sem.SrcSteps.refl _, (List.append_nil e).symm⟩
    have hCbase : (wholeChecked P mabi R Stack).Contract (wc (.resume g c (chOf p (i + 1)))) σ' k' :=
      StepArm.resume_arm hg hp hx hk trav hop nx hI' ⟨st, ent, pend⟩ (ln nt)
        (StackRun.safeFrom_of_step hsafeSync.toSafeFrom
          (BeamcProofs.Top.resumeStep_next (by rw [← e1, ← e2]; exact hs)))
    refine .inl ⟨σ', tr1 ++ e, ?_, hplus, WContractCut.of_base hCbase hsafe'⟩
    exact (eraseInternalEvents_append tr1 e).trans (by rw [er, List.nil_append]; exact he)
  · have hplus : (semWCut P mabi R drainPrefix).SrcPlus σs tr1 σsync :=
      srcPlus_WCut_of_resVia_sync run' atSync' hsync'
    have hCbase : (wholeChecked P mabi R Stack).Contract (wc (.left g c (chOf p (i + 1)) true)) σsync k' := by
      obtain ⟨-, h2, h3⟩ := rtcall_next hg hp hx hk trav hop nx
      have hx' : Extends p c (push π i (p.choice i)) (i + 1) := by
        refine ⟨hx.1, hl, fun j hj => ?_⟩
        unfold push
        split
        · next h => rw [h]
        · exact hx.2.2 j (by omega)
      have hret := left_ret R0 gcG F T tr segs hp hx' (la at_)
      have same : ∀ j < i + 1, shiftCh (chOf p (i + 1)) (fun _ => 0) j = push π i (p.choice i) j := by
        intro j hj
        rw [shiftCh_chOf hj]
        exact hx'.2.2 j hj
      show WContract P R Stack (wc (.left g c (chOf p (i + 1)) true)) σsync k'
      simp only [WContract, dec_wc]
      refine ⟨mem_lefts.mpr ⟨g, hg, p, hp, i + 1, ?_, by omega, hret, true, by rw [hx.1]⟩,
        k0, eC', pin, ks, h2, h3, ?_, ⟨stackL_of Sh hg step st tw, ent, pend⟩, ?_⟩
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hk]⟩, rfl⟩)
      · rw [chOf_length]
        exact inv_congr hI' same
      · rw [chOf_length]
        exact leftAll_congr (la at_) same
    refine .inr ⟨true, σsync, tr1, .inl ⟨rfl, hplus⟩, ?_, WContractCut.of_base hCbase hsafeSync⟩
    refine he.trans ((oweL_of Sh hg step).symm.trans ?_)
    exact ((eraseInternalEvents_append tr1 (oweL P σsync)).trans (by rw [er, List.nil_append])).symm

/-- **`StepWCut`'s `.rtcall` clause**, consuming `RtOutCut`. -/
theorem rtcall_clause_cut (R0 : Reads) (gcG : GcGrows)
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (fn : ∀ g, g < P.nfun → FnFacts P g) (hP : P.unw = unwW P mabi)
    (hA : UnwArch P.arch P.prog) (hW : ProducerOf P) (hRB : R.B = B P R.T.st) (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st)
    (hE : R.E = E P R.T.st R.T.len) (h0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) → ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (Sh : P.Shared) (tr : P.TraceOk) (keep : RowKeepsNoExit P.arch mabi P.prog P.runtime P.tbl)
    (hz0 : mabi.excClassOf 0 = none)
    (lp : ∀ g ops, P.prog.funcs[g]? = some ops → LP (P.W g).mf (P.W g).p0.label_pos)
    (below : ∀ g ops, P.prog.funcs[g]? = some ops → LabelsBelow (P.W g).mf)
    {g : Nat} (hg : g < P.nfun) (T : TableOf P g) (segs : SegsOk P g)
    (CL : ∀ g, g < P.nfun → CutLabels P g) (CS : CallStat (P.X g)) (no : (P.W g).arF.overflow = false)
    {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') {k0 c i : Nat}
    (stubB : AtCut P (R.T.st k.1) → ¬ InStub P R.T.st k.1) (trav : R.Trav g c k0 i k) {π : Nat → Nat}
    (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k) {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    (pre : ∀ pi ci ar0 w0 y psT lits, Accepted (P.X g) pi ci ar0 w0 → TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
      (P.W g).arF.nodes.val <+: y.1.nodes.val)
    (br : k.2 = R.E k.1 → BranchRun P R.T.st k.1) (running : (R.T.st k.1).outcome = .running)
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hk : P.kind g p i = .rtcall) {ks : List (Kont World)}
    (ent : EntryCsr P mabi eC ks (R.T.st k.1)) (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart) (pend : Pend P R ks k.1)
    (safe : SafeFromWCut P mabi R drainPrefix σs)
    (nh : RaiseLand.StackLand P.code σs)
    (pos : BeamcProofs.CertCheck.CaughtPos.CaughtPos P.code σs)
    (hreg : (P.X g).abi.heap_reg ≠ BeamcCore.Opt.ssa_sym.sym.NONE →
      (P.X g).abi.heap_reg.val = (P.X g).arch.heapReg)
    (al8 : ((R.T.st k.1).m.regs (P.X g).arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs (P.X g).arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → (R.T.st k.1).proc.ctxAddrs y = false)
    (arithOut : ∀ ci y cl, RtAt P g pin (R.T.st k.1) ci y cl → ¬ NotArith cl → k.2 = R.E k.1 →
      (∃ pi ar0 w0 t ch, BeamcProofs.CertCheck.CutChecked.RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
        t[i]? = some (y.2.2.1.step.val, ch)) →
      ∃ o va vb, ArithReads (P.X g) pin c (P.W g) (push π i (p.choice i)) i (R.T.st k.1) o va vb ∧
        ArithOut P mabi R Stack g c k0 (push π i (p.choice i)) i eC pin ks σs k ev k'
          (movePc (R.T.st k.1) cl.pos.val) o va vb)
    (out : ∀ ci y cl σ1 tr1, RtAt P g pin (R.T.st k.1) ci y cl → NotArith cl → k.2 = R.E k.1 →
      (∃ pi ar0 w0 t ch, BeamcProofs.CertCheck.CutChecked.RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
        t[i]? = some (y.2.2.1.step.val, ch)) →
      ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 →
      eraseInternalEvents tr1 = [] → AtBarrier (P.X g).f (P.X g).base σ1 → ProcKeep σs σ1 →
      RtOutCut P mabi R drainPrefix Stack g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
        (movePc (R.T.st k.1) cl.pos.val))
    (opens : ∀ k', R.ATrav k0 (i + 1) k' →
      SlotOpens (P.X g) c (P.cm g k0) (push π i (p.choice i)) i (R.T.st k'.1)) :
    (∃ σs' evs, (semWCut P mabi R drainPrefix).erase evs = (semWCut P mabi R drainPrefix).erase ev ∧
      (semWCut P mabi R drainPrefix).SrcPlus σs evs σs' ∧
      (wholeCheckedCut P mabi R drainPrefix Stack).Contract (wc (.resume g c (chOf p (i + 1)))) σs' k') ∨
    (∃ b σs' evs,
      ((b = true ∧ (semWCut P mabi R drainPrefix).SrcPlus σs evs σs') ∨
        (b = false ∧ σs' = σs ∧ evs = [] ∧ wdepthT R k' ≤ wdepthT R k)) ∧
      eraseInternalEvents (ev : Trace) = eraseInternalEvents (List.append evs (preOf P σs')) ∧
      ∃ L, (wholeCheckedCut P mabi R drainPrefix Stack).Contract (wc (.unwind L)) σs' k') ∨
    (∃ b σs' evs, ((b = true ∧ (semWCut P mabi R drainPrefix).SrcPlus σs evs σs') ∨
        (b = false ∧ σs' = σs ∧ evs = [] ∧ wdepthT R k' ≤ wdepthT R k)) ∧
      eraseInternalEvents (ev : Trace) = eraseInternalEvents (List.append evs (oweL P σs')) ∧
      (wholeCheckedCut P mabi R drainPrefix Stack).Contract (wc (.left g c (chOf p (i + 1)) b)) σs' k') ∨
    ∃ h σs' evs, h < P.nfun ∧ (semWCut P mabi R drainPrefix).erase evs = (semWCut P mabi R drainPrefix).erase ev ∧
      (semWCut P mabi R drainPrefix).SrcPlus σs evs σs' ∧
      (wholeCheckedCut P mabi R drainPrefix Stack).Contract (wc (.cut h (P.entry h))) σs' k' := by
  have F := fn g hg
  have liftSafe : ∀ {b σs' evs},
      ((b = true ∧ (semW P mabi R).SrcPlus σs evs σs') ∨
        (b = false ∧ σs' = σs ∧ evs = [] ∧ wdepthT R k' ≤ wdepthT R k)) →
      SafeFromWCut P mabi R drainPrefix σs' := by
    intro b σs' evs h
    rcases h with ⟨-, hp'⟩ | ⟨-, rfl, -, -⟩
    · exact safe.of_srcPlus (srcPlus_WCut R hp')
    · exact safe
  have hl : i + 1 < p.shape.len := by
    have h1 := hx.2.1
    by_contra h
    exact (lastNoCall_of tr g p hp).2 (by rw [show p.shape.len - 1 = i by omega]; exact hk)
  have hsrc := src_rtcall F tr segs hp (by omega) hk
  obtain ⟨pi, ci, ar0, w0, t, y, cl, ip, ⟨ch, hn⟩, ra, A⟩ := rt_here F T tr segs hI hp hx hl hk
  obtain ⟨nl, nj, nc⟩ := A.plain
  have he : k.2 = R.E k.1 :=
    StepArm.macro_at fn hRB hC hE abs hg (CL g hg) stubB (fun ci h => CS.fwd ci.val h) trav hop hI ep
      ip hn A.call nl nj nc
  obtain ⟨-, -, -, e4, e5, e6⟩ := Sh g hg
  have hfg : (R.T.st k.1).func = g := A.pos.1.trans e6
  have next_of : ∀ land : Landed R g k k', (¬ R.Cut k' ∧ (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length ∧
      ¬ R.U k'.1) ∧ EmptyPos (P.X g) (P.W g) R.Cut c (push π i (p.choice i)) (i + 1) k' := fun land =>
    (EmptyWire.plain_next fn hRB hC hU hE h0 hz thunk abs hg T (CL g hg) no
      (fun ci h => CS.fwd ci.val h) stubB trav ep hI pre hop hp hx
      (fun _ => onArm_barrier F hp hx hsrc fun ci hs => (T.inv ci hs).cap) fun _ =>
      ⟨br he, land.stub, land.func, land.frames, land.prop, land.window, fun ci cl d y h ok _ fl => by
        obtain ⟨k, e⟩ := k
        obtain ⟨k', e'⟩ := k'
        rcases hop with ⟨h, -⟩ | ⟨-, -, hlt, -, nB, hlen, -⟩
        · exact absurd he (Nat.ne_of_lt h)
        have hlt : k < k' := hlt
        have hin : InLen R.T.len k' := fun n h => by
          have := hlen (k' - 1) (by show k' - 1 < k'; omega) n h
          omega
        rw [hRB] at nB
        exact TailCut.tail_notCut (τ := EmptyWire.trajOf R) F hlt hin nB hfg h fl fun _ =>
          tail_of (τ := EmptyWire.trajOf R) hW h0 hz (hin.le hlt) thunk T.code hfg ok h⟩).2 hl
  by_cases na : NotArith cl
  swap
  · -- arithmetic runtime call (no SyncStep)
    obtain ⟨o, va, vb, reads, O⟩ := arithOut ci y cl A na he ⟨pi, ar0, w0, t, ch, ra, hn⟩
    have nc := arith_free R0 gcG CS hreg al8 hnc F.paths F.acc hp hx hl hsrc hI reads (by rw [e5]; exact pos)
    rcases O with ⟨land, eC', v, ret, val, runs, silent, stack, ent'⟩ | ⟨e, err, site, above⟩
    · have nx := next_of land
      obtain ⟨σs', trs, plus, er, pk, ln, hI'⟩ := inv_arith R0 gcG gcG.2 CS hreg al8 hnc F.paths F.acc hp hx hl hsrc hI
        reads nh.frame nc val runs (opens k' (.hop trav.1 hop nx.1.1 nx.1.2.1))
      rw [e4, e5] at plus
      have hplus : (semW P mabi R).SrcPlus σs trs σs' := by
        obtain ⟨e1, s1, es, -, h1, r, rfl⟩ := plus
        exact ⟨s1, e1, es, h1, srcSteps_of r, rfl⟩
      have hC : (wholeChecked P mabi R Stack).Contract (wc (.resume g c (chOf p (i + 1)))) σs' k' :=
        StepArm.resume_arm hg hp hx hk trav hop nx hI'
          ⟨stack nc σs' pk, ent' ent, pend_hop nr hRB hop nx.1.2.1.ge pend⟩ ln
          (CutWhole.safeFrom_of_srcPlus safe.toSafeFrom hplus)
      exact .inl ⟨σs', trs, er.trans silent.symm, srcPlus_WCut R hplus,
        WContractCut.of_base hC (safe.of_srcPlus (srcPlus_WCut R hplus))⟩
    · obtain ⟨σ1, tr1, run, er, pk, last⟩ :=
        arith_raises R0 gcG CS hreg al8 hnc F.paths F.acc hp hx hl hsrc hI reads nh.frame err
      rw [e4, e5] at run last
      have site := site σ1 last
      have above := above σ1 last pk (nh.keep pk.handlers pk.stack) nc (StackRun.safeFrom_of_resVia safe.toSafeFrom run)
      obtain ⟨cal, hcal, nres, next, throws⟩ := site.row
      obtain ⟨ops, pcs, len, code, block, first, hj0, hc0⟩ := site.prop
      have hcal' : P.tbl.calleeAt P.prog g cl.pos.val = some cal := by
        have h : P.tbl.calleeAt P.prog (R.T.st k.1).func cl.pos.val = some cal := hcal
        rwa [hfg] at h
      obtain ⟨b, σs', evs, hmv, heq, L, hC⟩ :=
        RaiseArm.raiseTo_of run er (UnwindArm.arith_arm (Stack := Stack) hP hA hRB hE CL h0 hz thunk Sh
          T hg hop he (br he) A.pos A.call hcal' nres rfl len code block first site.quiet site.callers keep next site.at_
          hj0 hc0 site.remote hz0 throws above)
      exact .inr (.inl ⟨b, σs', evs, hmv.imp (fun h => ⟨h.1, srcPlus_WCut R h.2⟩) id, heq, L,
        WContractCut.of_base hC (liftSafe hmv)⟩)
  obtain ⟨σ1, tr1, run, er, stop, pk, -⟩ :=
    call_stops R0 gcG CS F.paths F.acc hp hx hl hsrc hI (noArithAt_of T ra hn A.call na)
  have O := out ci y cl σ1 tr1 A na he ⟨pi, ar0, w0, t, ch, ra, hn⟩ run er stop pk
  rw [e4, e5] at run
  rcases O with oBase | ⟨land, eC', runs, ent'⟩ | ⟨atSync, pending, w', hsync, site, above⟩ | ⟨atSync, pending, w', hsync, site, above⟩
  · -- base `RtOut` arm (no `SyncStep`): lift `semW` → `semWCut` and `WContract` → `WContractCut`
    rcases oBase with ⟨land, eC', runs, ent'⟩ | ⟨site, above⟩ | ⟨site, above⟩ | ⟨site, above⟩ | ⟨site, above⟩ |
      ⟨h, σs', evs, hh, her, hplus, hC⟩
    · have nx := next_of land
      rcases rtcall_arm R0 gcG Sh hg F T tr segs CS CS.lk CS.lf hp hx hl hk trav hop nx running hI runs opens
          (ent' ent) (pend_hop nr hRB hop nx.1.2.1.ge pend) safe.toSafeFrom with
        ⟨σs', evs, her, hplus, hC⟩ | ⟨b, σs', evs, hmv, heq, hC⟩
      · exact .inl ⟨σs', evs, her, srcPlus_WCut R hplus,
          WContractCut.of_base hC (safe.of_srcPlus (srcPlus_WCut R hplus))⟩
      · exact .inr (.inr (.inl ⟨b, σs', evs, hmv.imp (fun h => ⟨h.1, srcPlus_WCut R h.2⟩) id, heq,
          WContractCut.of_base hC (liftSafe hmv)⟩))
    · obtain ⟨cal, hcal, nres, next, hsem⟩ := site.row
      obtain ⟨ops, pcs, pa, hj0, hc0⟩ := site.prop
      have hcal' : P.tbl.calleeAt P.prog g cl.pos.val = some cal := by
        have h : P.tbl.calleeAt P.prog (R.T.st k.1).func cl.pos.val = some cal := hcal
        rwa [hfg] at h
      obtain ⟨b, σs', evs, hmv, heq, L, hC⟩ :=
        RaiseArm.raiseTo_of run er (UnwindArm.bif_arm (Stack := Stack) hP hA hRB hE CL h0 hz thunk Sh T
          hg hop he (br he) A.pos A.call hcal' nres rfl pa.len pa.code pa.block pa.first pa.quiet pa.callers keep next
          hj0 hc0 site.remote hsem hz0 site.raised above)
      exact .inr (.inl ⟨b, σs', evs, hmv.imp (fun h => ⟨h.1, srcPlus_WCut R h.2⟩) id, heq, L,
        WContractCut.of_base hC (liftSafe hmv)⟩)
    · obtain ⟨ops, pcs, pa, hload, r, imm, hcmp, himm⟩ := site.prop
      obtain ⟨d, a⟩ := A.absorb T
      obtain ⟨b, σs', evs, hmv, heq, L, hC⟩ :=
        RaiseArm.raiseTo_of run er (UnwindArm.resolver_arm (Stack := Stack) hP hA hRB hE hW CL h0 hz thunk
          T hg hop he (br he) hfg a rfl site.at_ pa.len pa.code pa.block pa.first pa.quiet pa.callers keep lp below hcmp
          himm hload site.fold hz0 site.raised above)
      exact .inr (.inl ⟨b, σs', evs, hmv.imp (fun h => ⟨h.1, srcPlus_WCut R h.2⟩) id, heq, L,
        WContractCut.of_base hC (liftSafe hmv)⟩)
    · obtain ⟨sf, hopP⟩ := site.op
      obtain ⟨ops, pcs, pa, hload, r, imm, hcmp, himm⟩ := site.prop
      have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.rt .Prim) := by
        have h : P.prog.opAt (R.T.st k.1).func cl.pos.val = some (.CallRt .Prim sf) := hopP
        rw [hfg] at h
        simp [MachEv.AbiTable.calleeAt, h]
      obtain ⟨b, σs', evs, hmv, heq, L, hC⟩ :=
        RaiseArm.raiseTo_of run er (UnwindArm.prim_arm (Stack := Stack) hP hA hRB hE hW CL h0 hz thunk Sh
          T hg hop he (br he) A.pos A.call hcal (by rintro (h | h | h) <;> cases h) rfl pa.len pa.code pa.block pa.first
          pa.quiet pa.callers keep site.next lp below hopP site.stub site.site hcmp himm hload hz0 site.raised above)
      exact .inr (.inl ⟨b, σs', evs, hmv.imp (fun h => ⟨h.1, srcPlus_WCut R h.2⟩) id, heq, L,
        WContractCut.of_base hC (liftSafe hmv)⟩)
    · obtain ⟨cal, hcal, nres, next, throws⟩ := site.row
      obtain ⟨ops, pcs, len, code, block, first, hj0, hc0⟩ := site.prop
      have hcal' : P.tbl.calleeAt P.prog g cl.pos.val = some cal := by
        have h : P.tbl.calleeAt P.prog (R.T.st k.1).func cl.pos.val = some cal := hcal
        rwa [hfg] at h
      obtain ⟨b, σs', evs, hmv, heq, L, hC⟩ :=
        RaiseArm.raiseTo_of run er (UnwindArm.arith_arm (Stack := Stack) hP hA hRB hE CL h0 hz thunk Sh
          T hg hop he (br he) A.pos A.call hcal' nres rfl len code block first site.quiet site.callers keep next site.at_
          hj0 hc0 site.remote hz0 throws above)
      exact .inr (.inl ⟨b, σs', evs, hmv.imp (fun h => ⟨h.1, srcPlus_WCut R h.2⟩) id, heq, L,
        WContractCut.of_base hC (liftSafe hmv)⟩)
    · exact .inr (.inr (.inr ⟨h, σs', evs, hh, her, srcPlus_WCut R hplus,
        WContractCut.of_base hC (safe.of_srcPlus (srcPlus_WCut R hplus))⟩))
  · -- `returned_sync`
    have nx := next_of land
    rcases rtcall_arm_cut R0 gcG Sh hg F T tr segs CS CS.lk CS.lf hp hx hl hk trav hop nx running hI runs opens
        (ent' ent) (pend_hop nr hRB hop nx.1.2.1.ge pend) safe with h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
  · -- `bif_sync`
    have hplusSync : (semWCut P mabi R drainPrefix).SrcPlus σs tr1
        { σ1 with process := { σ1.process with
            world := w'
            mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } } :=
      srcPlus_WCut_of_resVia_sync run atSync hsync
    have hsafeSync : SafeFromWCut P mabi R drainPrefix _ := (safe.of_resVia run).of_sync atSync hsync
    obtain ⟨cal, hcal, nres, next, hsem⟩ := site.row
    obtain ⟨ops, pcs, pa, hj0, hc0⟩ := site.prop
    have hcal' : P.tbl.calleeAt P.prog g cl.pos.val = some cal := by
      have h : P.tbl.calleeAt P.prog (R.T.st k.1).func cl.pos.val = some cal := hcal
      rwa [hfg] at h
    obtain ⟨b, σs', evs, hmv, heq, L, hC⟩ :=
      RaiseArm.raiseTo_of (Q := fun _ => True) (ResVia.refl _) rfl (UnwindArm.bif_arm (Stack := Stack) hP hA hRB hE CL h0 hz thunk Sh T
        hg hop he (br he) A.pos A.call hcal' nres rfl pa.len pa.code pa.block pa.first pa.quiet pa.callers keep next
        hj0 hc0 site.remote hsem hz0 site.raised above)
    have hmvCut : (semWCut P mabi R drainPrefix).SrcPlus σs (tr1 ++ evs) σs' := by
      rcases hmv with ⟨-, hp'⟩ | ⟨-, rfl, rfl, -⟩
      · exact srcPlus_trans hplusSync (srcPlus_WCut R hp')
      · exact by simpa using hplusSync
    exact .inr (.inl ⟨true, σs', tr1 ++ evs, .inl ⟨rfl, hmvCut⟩,
      by change eraseInternalEvents (ev : Trace) = eraseInternalEvents ((tr1 ++ evs) ++ preOf P σs')
         rw [List.append_assoc, eraseInternalEvents_append, er, List.nil_append]; exact heq,
      L, WContractCut.of_base hC (by
        rcases hmv with ⟨-, hp'⟩ | ⟨-, rfl, -, -⟩
        · exact hsafeSync.of_srcPlus (srcPlus_WCut R hp')
        · exact hsafeSync)⟩)
  · -- `resolver_sync`
    have hplusSync : (semWCut P mabi R drainPrefix).SrcPlus σs tr1
        { σ1 with process := { σ1.process with
            world := w'
            mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } } :=
      srcPlus_WCut_of_resVia_sync run atSync hsync
    have hsafeSync : SafeFromWCut P mabi R drainPrefix _ := (safe.of_resVia run).of_sync atSync hsync
    obtain ⟨ops, pcs, pa, hload, r, imm, hcmp, himm⟩ := site.prop
    obtain ⟨d, a⟩ := A.absorb T
    obtain ⟨b, σs', evs, hmv, heq, L, hC⟩ :=
      RaiseArm.raiseTo_of (Q := fun _ => True) (ResVia.refl _) rfl (UnwindArm.resolver_arm (Stack := Stack) hP hA hRB hE hW CL h0 hz thunk
        T hg hop he (br he) hfg a rfl site.at_ pa.len pa.code pa.block pa.first pa.quiet pa.callers keep lp below hcmp
        himm hload site.fold hz0 site.raised above)
    have hmvCut : (semWCut P mabi R drainPrefix).SrcPlus σs (tr1 ++ evs) σs' := by
      rcases hmv with ⟨-, hp'⟩ | ⟨-, rfl, rfl, -⟩
      · exact srcPlus_trans hplusSync (srcPlus_WCut R hp')
      · exact by simpa using hplusSync
    exact .inr (.inl ⟨true, σs', tr1 ++ evs, .inl ⟨rfl, hmvCut⟩,
      by change eraseInternalEvents (ev : Trace) = eraseInternalEvents ((tr1 ++ evs) ++ preOf P σs')
         rw [List.append_assoc, eraseInternalEvents_append, er, List.nil_append]; exact heq,
      L, WContractCut.of_base hC (by
        rcases hmv with ⟨-, hp'⟩ | ⟨-, rfl, -, -⟩
        · exact hsafeSync.of_srcPlus (srcPlus_WCut R hp')
        · exact hsafeSync)⟩)

end BeamcProofs.RouteB.Checker.RtcallCut
