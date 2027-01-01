import BeamcProofs.CertCheck.BarTgtWalk
import BeamcProofs.CertCheck.BarVal
import BeamcProofs.CertCheck.PathWords
import BeamcProofs.RouteB.Checker.ViewMem

/-!
# The names of moved values where an epoch opens (`MovedCross`, MOVED-OK; G7)

An event that opens an epoch closes the one behind it at the walk's own valuation there (`movedInv_close`), and the
names it gives are right: a named word was in a root register at the collection's base, the machine moves that
register's word to one that represents the same value, and the register holds the new name after the event (`names_new`).

* `movedCross_gc`: a collection step, from the collection's site (`GcTgtWalk.gcTgt_walk`'s `mach`);
* `movedCross_bifcmp`: a term comparison opens an epoch and names nothing;
* `movedCross_bar`: a barrier that collects, from the machine's half of the call (`BarMach`). The named registers keep
  their new names: `check_segment` refuses a barrier that writes one of its roots (ROOTS-UNWRITTEN, `loop2_kept`);
* `movedCross_ncbar`: a barrier that does not collect (`B_ADD`, `B_SUB`) opens an epoch and names nothing.

Of the machine they ask that the heap register is word aligned (`al8`) and that the memory where the epoch opens is the
machine's (`memOpen`, `off`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.ApplyGcSpec (ClosedAt NameOf GcOut)
open BeamcProofs.CertCheck.Coh (Step step_trans wArena_prefix)
open BeamcProofs.CertCheck.MovedRec
open BeamcProofs.CertCheck.MovedWords (HeapTop RecOf trim trim_le le_trim epochAt_of)
open BeamcProofs.CertCheck.RegFile (Sorted)
open BeamcProofs.CertCheck.Walk (Facts CohAtP AliveIn)
open BeamcProofs.CertCheck.WalkRecord
open BeamcProofs.CertCheck.ZonesIn (ZonesIn)
open BeamcProofs.RouteB.Checker.MachInv (wArena FlagState RegHolds)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WalkStateAt (iter_grow good_of_event)
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.Sim (FullRepr HeapView)
open BeamcProofs.SsaSym (Env EnvTyped valLane)
open BeamcProofs.SsaSym.Ext (Held Log)
open BeamcProofs.SsaSym.W
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-! ## The epoch closes -/

/-- Prefix invariance of `evalSp` on a `SpTerm` node. -/
theorem evalSp_eq_prefix {A B : WArena} (pre : A <+: B) {sp : BitVec 64} :
    ∀ x, BeamcProofs.CertCheck.HomesSp.SpTerm A x → evalSp sp B x = evalSp sp A x := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro ht
    obtain ⟨w, hw, hs⟩ := ht x .refl
    have hwB := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hw
    cases w <;> simp [BeamcProofs.CertCheck.HomesSp.SpAddrNode] at hs
    · simp only [evalSp, hw, hwB]
    · simp only [evalSp, hw, hwB]
    · rename_i a b
      rw [evalSp, hwB, evalSp, hw]; dsimp only
      split
      · rename_i hab
        rw [ih a.val hab.1 (fun y hy => ht y (.head ⟨_, hw, rfl, a, by simp [BeamcProofs.CertCheck.EvalStable.kidsW], rfl⟩ hy)),
            ih b.val hab.2 (fun y hy => ht y (.head ⟨_, hw, rfl, b, by simp [BeamcProofs.CertCheck.EvalStable.kidsW], rfl⟩ hy))]
      · rfl
    · rename_i a b
      rw [evalSp, hwB, evalSp, hw]; dsimp only
      split
      · rename_i hab
        rw [ih a.val hab.1 (fun y hy => ht y (.head ⟨_, hw, rfl, a, by simp [BeamcProofs.CertCheck.EvalStable.kidsW], rfl⟩ hy)),
            ih b.val hab.2 (fun y hy => ht y (.head ⟨_, hw, rfl, b, by simp [BeamcProofs.CertCheck.EvalStable.kidsW], rfl⟩ hy))]
      · rfl

set_option maxHeartbeats 1000000 in
/-- **The names after an event that opens an epoch**, from the walk's coherence at the last state `(arB, stB)` of the
one behind it: that epoch closes at the coherence's own valuation, carried to the src walk's arena. `rec`: what the src
walk's record says of the epoch is the state's; `new`: a named word was in a register of `stB`, and what it represented
the word pinned to the name does. -/
private theorem lt_of_coh_mem {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (wf : Arena.WF (wArena ar))
    (lb : BeamcProofs.CertCheck.SubstState.Below (ar, st))
    (bm : BeamcProofs.CertCheck.SegStep.BelowM (ar, st))
    (rb : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (hc : BeamcProofs.CertCheck.Coh.Coh Zn R ar st E ρ φ)
    {a v : Nat} (ha : a < ar.nodes.val.length)
    (hmem : ∀ {Zn0} E0 ρ0 φ0, BeamcProofs.CertCheck.Coh.Coh Zn0 R ar st E0 ρ0 φ0 →
      R.mem.read64 (ρ0 a) = ρ0 v) : v < ar.nodes.val.length := by
  by_contra hge
  have hne : ∀ x, x < ar.nodes.val.length → x ≠ v := fun x hx h => by omega
  let ρ' : Nat → BitVec 64 := fun x => if x = v then ρ x ^^^ 1#64 else ρ x
  have hρ : ∀ x, x < ar.nodes.val.length → ρ' x = ρ x := fun x hx => ite_eq_right (hne x hx)
  have hlt_of : ∀ {i w}, (wArena ar)[i]? = some w → i < ar.nodes.val.length := fun hw => by
    have := (List.getElem?_eq_some_iff.mp hw).1; simpa [wArena] using this
  have pv' : BeamcProofs.RouteB.Checker.MachInv.PathVal (wArena ar) E ρ' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hl hv
      have hi : i < ar.nodes.val.length := by
        cases h : (wArena ar)[i]? with
        | none => simp [h] at hv
        | some w => exact hlt_of h
      rw [hρ i hi]; exact hc.pv.value i hl hv
    · intro i c hi; rw [hρ i (hlt_of hi)]; exact hc.pv.imm i c hi
    · intro i k hi; rw [hρ i (hlt_of hi)]; exact hc.pv.fresh i k hi
    · intro i hi; rw [hρ i (hlt_of hi)]; exact hc.pv.spEntry i hi
    · intro i hi; rw [hρ i (hlt_of hi)]; exact hc.pv.ctx i hi
    · intro i k hi; rw [hρ i (hlt_of hi)]; exact hc.pv.csr i k hi
    · intro i c k hi; rw [hρ i (hlt_of hi)]; exact hc.pv.callRet i c k hi
    · intro i c hi; rw [hρ i (hlt_of hi)]; exact hc.pv.callExc i c hi
    · intro i n hi; rw [hρ i (hlt_of hi)]; exact hc.pv.literal i n hi
    · intro i n hi; rw [hρ i (hlt_of hi)]; exact hc.pv.xentry i n hi
    · intro i hi; rw [hρ i (hlt_of hi)]; exact hc.pv.xret i hi
    · intro i n hi; rw [hρ i (hlt_of hi)]; exact hc.pv.primDesc i n hi
    · intro i x y hi; have hlt := hlt_of hi; have hw := wf i _ hi
      rw [hρ i hlt, hρ _ (lt_trans hw.1 hlt), hρ _ (lt_trans hw.2 hlt)]; exact hc.pv.add i x y hi
    · intro i x y hi; have hlt := hlt_of hi; have hw := wf i _ hi
      rw [hρ i hlt, hρ _ (lt_trans hw.1 hlt), hρ _ (lt_trans hw.2 hlt)]; exact hc.pv.sub i x y hi
    · intro i x y hi; have hlt := hlt_of hi; have hw := wf i _ hi
      rw [hρ i hlt, hρ _ (lt_trans hw.1 hlt), hρ _ (lt_trans hw.2 hlt)]; exact hc.pv.band i x y hi
    · intro i x y hi; have hlt := hlt_of hi; have hw := wf i _ hi
      rw [hρ i hlt, hρ _ (lt_trans hw.1 hlt), hρ _ (lt_trans hw.2 hlt)]; exact hc.pv.bor i x y hi
    · intro i x y hi; have hlt := hlt_of hi; have hw := wf i _ hi
      rw [hρ i hlt, hρ _ (lt_trans hw.1 hlt), hρ _ (lt_trans hw.2 hlt)]; exact hc.pv.bxor i x y hi
    · intro i x y hi; have hlt := hlt_of hi; have hw := wf i _ hi
      rw [hρ i hlt, hρ _ (lt_trans hw.1 hlt), hρ _ (lt_trans hw.2 hlt)]; exact hc.pv.mul i x y hi
    · intro i s x k op hi hs; have hlt := hlt_of hi; have hw := wf i _ hi
      rw [hρ i hlt, hρ _ (lt_trans hw hlt)]; exact hc.pv.shift i s x k op hi hs
    · intro i x e m hi hm; have hlt := hlt_of hi; have hw := wf i _ hi
      rw [hρ i hlt, hρ _ (lt_trans hw hlt)]; exact hc.pv.load i x e m hi hm
    · intro i c x y cond r hi hcc hcmp; have hlt := hlt_of hi; have hw := wf i _ hi
      rw [hρ _ (lt_trans hw.1 hlt), hρ _ (lt_trans hw.2 hlt)] at hcmp
      rw [hρ i hlt]; exact hc.pv.setCC i c x y cond r hi hcc hcmp
    · intro i k x y w hi hop; have hlt := hlt_of hi; have hw := wf i _ hi
      rw [hρ _ (lt_trans hw.1 hlt), hρ _ (lt_trans hw.2 hlt)] at hop
      rw [hρ i hlt]; exact hc.pv.opaqueOp i k x y w hi hop
    · intro i k x ei c m hi hk1 hk2 hei hm; have hlt := hlt_of hi; have hw := wf i _ hi
      rw [hρ i hlt, hρ _ (lt_trans hw.1 hlt)]; exact hc.pv.loadNarrow i k x ei c m hi hk1 hk2 hei hm
  have fv' : BeamcProofs.RouteB.Checker.MachInv.FlagsVal (wArena ar) ρ' φ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro fl p q hi; have hlt := hlt_of hi; have hw := wf fl _ hi
      rw [hρ _ (lt_trans hw.1 hlt), hρ _ (lt_trans hw.2 hlt)]; exact hc.fv.sub fl p q hi
    · intro fl p q hi; have hlt := hlt_of hi; have hw := wf fl _ hi
      rw [hρ _ (lt_trans hw.1 hlt), hρ _ (lt_trans hw.2 hlt)]; exact hc.fv.add fl p q hi
    · intro fl p q hi; have hlt := hlt_of hi; have hw := wf fl _ hi
      rw [hρ _ (lt_trans hw.1 hlt), hρ _ (lt_trans hw.2 hlt)]; exact hc.fv.mul fl p q hi
    · intro i k ci fl c cond hi hk hci hcle hco
      rw [hρ i (hlt_of hi)]; exact hc.fv.cond i k ci fl c cond hi hk hci hcle hco
  have hm' : BeamcProofs.RouteB.Checker.MachInv.HoldsM ρ' φ E st R := by
    refine ⟨?_, hc.hm.flags, ?_, ⟨hc.hm.facts.1, ?_⟩, hc.hm.view⟩
    · intro r x hr; rw [hρ x (lb.2.1 r x hr)]; exact hc.hm.regs r x hr
    · obtain ⟨M, hM, hR⟩ := hc.hm.mem
      refine ⟨M, hM, hR.trans ?_⟩
      have hfold : ∀ (ws : List (U32 × U8 × U32)) (m0 : BeamcProofs.Sim.Memory),
          (∀ e ∈ ws, e.1.val < ar.nodes.val.length ∧ e.2.2.val < ar.nodes.val.length) →
          BeamcProofs.RouteB.Checker.MachInv.applyWrites ρ m0 ws =
          BeamcProofs.RouteB.Checker.MachInv.applyWrites ρ' m0 ws := by
        intro ws m0 hws
        induction ws generalizing m0 with
        | nil => rfl
        | cons w ws ih =>
          have hw := hws w (by simp)
          show BeamcProofs.RouteB.Checker.MachInv.applyWrites ρ (m0.write64 (ρ w.1.val) (ρ w.2.2.val)) ws =
            BeamcProofs.RouteB.Checker.MachInv.applyWrites ρ' (m0.write64 (ρ' w.1.val) (ρ' w.2.2.val)) ws
          rw [hρ w.1.val hw.1, hρ w.2.2.val hw.2]
          exact ih _ fun e he => hws e (List.mem_cons_of_mem _ he)
      exact hfold st.mem.val M bm
    · intro M hM j hj hlt
      have hb := bm st.mem.val[j] (List.getElem_mem hj)
      rw [hρ _ hb.1, hρ _ hb.2]; exact hc.hm.facts.2 M hM j hj hlt
  have reg' : BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ' st := by
    refine ⟨hc.region.stack, hc.region.ctx, ?_, ?_, ?_⟩
    · intro b k w hw hH
      obtain ⟨hb, hr, hrest⟩ := hH
      rw [hρ b.val (by rw [hb]; exact rb.1 hr)]; exact hc.region.alloc b k w hw ⟨hb, hr, hrest⟩
    · intro b k w hw ht
      have htb : b ∈ st.terms.val := by
        simpa [BeamcProofs.Ssa.deref_val] using BeamcProofs.CertCheck.Region.contains_mem ht.1
      rw [hρ b.val (rb.2.1 b htb)]; exact hc.region.term b k w hw ht
    · intro b k w hw hcur
      have hcb : b ∈ st.ctx_slots.val := by
        unfold certcheck_mach.cursor_region_of at hcur
        split at hcur
        · obtain ⟨b1, hb1, hcur⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcur
          split at hcur
          · rename_i ht
            have hb1t : certcheck_mach.contains (alloc.vec.Vec.deref st.ctx_slots) b = ok true := by
              simpa [ht] using hb1
            simpa [BeamcProofs.Ssa.deref_val] using BeamcProofs.CertCheck.Region.contains_mem hb1t
          · exact absurd (Result.ok_injective hcur) (by simp [certcheck_mach.RG_NONE, certcheck_mach.RG_CURSOR])
        · exact absurd (Result.ok_injective hcur) (by simp [certcheck_mach.RG_NONE, certcheck_mach.RG_CURSOR])
      rw [hρ b.val (rb.2.2 b hcb)]; exact hc.region.cursor b k w hw hcur
  have memSpCtx' : BeamcProofs.CertCheck.Coh.MemSpCtx Zn ar ρ' st.mem.val := by
    intro e b off0 hx hbo
    rw [hρ e.1.val (bm e hx).1]
    exact hc.memSpCtx e b off0 hx hbo
  have hc' : BeamcProofs.CertCheck.Coh.Coh Zn R ar st E ρ' φ :=
    ⟨pv', fv', hm', hc.noOvf, hc.small, hc.mem8, reg', memSpCtx'⟩
  have h1 := hmem E ρ φ hc
  have h2 := hmem E ρ' φ hc'
  rw [hρ a ha] at h2
  have heq : ρ v = ρ v ^^^ 1#64 := by
    simpa [ρ'] using h1.symm.trans h2
  have := congrArg (fun x => x.getLsbD 0) heq
  simp at this

theorem movedInv_close {X : CutCtx World} (lk : X.LinkOk) (lf : X.LitFacts) {entryCsr : Nat → BitVec 64}
    {pin : EntryPin}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings} {RT : Reads}
    {hv hv' : HeapView} {Zn : BeamcProofs.CertCheck.Region.Zones}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {npin npin' : Nat → Option (BitVec 64)}
    {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {y y' : WState}
    {psT : certcheck_mach.path_check.P} {arB : BeamcCore.Opt.ssa_sym.sym.Arena} {stB : certcheck_mach.MState} {yl : Nat}
    (al : AliveIn y.1 psT y.2.1.epoch)
    (coh : CohAtP (CutEnvV X entryCsr pin ma Zn npin y psT) Zn RT hv cm ma vn npin psT.lits (arB, stB))
    (faB : Facts arB) (preB : y.1.nodes.val <+: arB.nodes.val) (hep : stB.epoch = y.2.1.epoch)
    (preN : arB.nodes.val <+: y'.1.nodes.val)
    (mvi : MovedInv X pi ci ar0 w0 vn y.1 y.2.1.moved.val y.2.1.epoch npin hv ma) (top : HeapTop RT hv Zn yl arB stB)
    (nxt : y'.2.1.epoch.val = y.2.1.epoch.val + 1)
    (rec : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 → y'.1.nodes.val <+: arS0.nodes.val ∧
      (∀ m ∈ y.2.1.moved.val, m.1.val ≤ y.2.1.epoch.val) ∧ ∀ q, Held q = Held psS0 → RecOf psT stB q)
    {nw : List (Std.U32 × Std.U32 × Std.U32)} (em : y'.2.1.moved.val = y.2.1.moved.val ++ nw)
    (new : ∀ m', ma y'.2.1.epoch.val = some m' → ∀ m ∈ nw, m.1.val = y'.2.1.epoch.val ∧
      ((∃ r b, RegHolds stB r m.2.1.val ∧ npin' m.2.2.val = some b ∧
          ∀ x, FullRepr hv (RT.reg r) x → FullRepr (trim hv' m') b x) ∨
       (∃ (a : U32) (b : BitVec 64), BeamcProofs.CertCheck.HomesSp.SpTerm (wArena arB) a.val ∧
          (∀ {Zn0} E0 ρ0 φ0, BeamcProofs.CertCheck.Coh.Coh Zn0 RT arB stB E0 ρ0 φ0 →
            RT.mem.read64 (ρ0 a.val) = ρ0 m.2.1.val) ∧
          a.val < arB.nodes.val.length ∧
          npin' m.2.2.val = some b ∧
          ∀ x, FullRepr hv (RT.mem.read64 (evalSp pin.sp (wArena arB) a.val)) x →
            FullRepr (trim hv' m') b x)))
    (carry : ∀ m m', ma y.2.1.epoch.val = some m → ma y'.2.1.epoch.val = some m' →
      ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 → ∀ q, Held q = Held psS0 →
        (y'.2.1.epoch ∈ q.gc_epochs.val ∧ ¬ BeamcProofs.CertCheck.MovedWords.isNcBar q y'.2.1.epoch.val) ∨
          ((∀ x w, npin x = some w → npin' x = some w) ∧ hv.Le hv' ∧ (trim hv m).Le (trim hv' m') ∧
            ∀ qy alv, certcheck_mach.path_check.epoch_view q y.2.1.epoch
                (Array.to_slice (Std.Array.empty (U32 × U32))) = ok qy →
              certcheck_mach.path_check.alive_at qy y.2.1.epoch = ok alv →
              (∀ z ∈ alv.val, ∃ b, npin' z.val = some b ∧ npin z.val = some b) ∧
              (qy.room > 0#i64 → qy.heap0 ≠ ssa_sym.sym.NONE → ∃ b, npin' qy.heap0.val = some b ∧ npin qy.heap0.val = some b))) :
    MovedInv X pi ci ar0 w0 vn y'.1 y'.2.1.moved.val y'.2.1.epoch npin' hv' ma := by
  intro m' hm' arS0 psS0 wS0 hs a q Es fF pre0 hq envT hlit hnames link
  obtain ⟨preS, up, rc⟩ := rec _ _ _ hs
  have rc := rc q hq
  have pre : arB.nodes.val <+: a.nodes.val := (preN.trans preS).trans pre0
  obtain ⟨side, aliveLt⟩ := cutEnv_side lk lf (entryCsr := entryCsr) (pin := pin) (ma := ma)
    (Vw := ViewFacts X.f Zn npin y.1 y.2.1) hep al preB hlit hnames
  obtain ⟨srt, bm, rb, lb, E, ρ, φ, hc, -, -, lt, ll, vw, -, -, ema, evn, pn, hP⟩ := coh
  obtain ⟨hE, es, hlv⟩ := side E hP
  obtain ⟨kids, -⟩ := finPre_of_facts faB _ (List.prefix_refl _)
  obtain ⟨kids', wf'⟩ := finPre_of_facts fF.1 _ (List.prefix_refl _)
  obtain ⟨E', ρ', pv', hep', vs, es', al', one, old, view', memAt', csr', spE, ctxE, -, litK⟩ :=
    coh_extend_val (q := psT) (ep := stB.epoch) (lits := psT.lits) pre kids kids' wf' fF.2.2.1 envT hc.pv hE
      (fun j t v hj hv => link j t v (Nat.lt_of_lt_of_le hj preN.length_le) (by rw [evn] at hv; exact hv))
      (fun w v hr => BeamcProofs.CertCheck.BootShape.termLane w v
        (BeamcProofs.CertCheck.FinishBarrierWalk.laneRepr_mono vw hr)) lt
      (fun p hp => ll p hp arB ⟨List.prefix_refl _, id⟩ faB.2.2.1 faB.2.2.2.1 faB.1) lb es.toEnvSide
      (fun alv ha u hu => ⟨aliveLt alv ha u hu, hlv alv ha u hu⟩) hc.fv
  obtain ⟨M, hM, -⟩ := hc.hm.mem
  obtain ⟨Ew, hEw, vw', -, emW, litW⟩ := epochAt_of hc srt bm rb fF pre pv' hep' vs
    ⟨es', by rw [view', memAt', hep', ← hE]; exact es.span⟩ al'
    (fun p hp => ⟨(one p hp).1, (one p hp).2.2.2⟩) old spE ctxE (by rw [view']; exact vw) memAt' hM hnames.2.1 top rc
  have hM0 : ma y.2.1.epoch.val = some M := by rw [← ema, ← hep]; exact hM
  rw [hep] at hEw
  rw [em]
  refine (mvi M hM0 arS0 psS0 wS0 hs a q Es fF pre0 hq envT hlit hnames fun j t v hj hv =>
    link j t v (Nat.lt_of_lt_of_le hj (preB.trans preN).length_le) hv).close nxt hEw
      (by rw [emW, memAt', ema])
      (by rw [litW]; funext n; exact litK.1 n (X.syms.literal n) (by have h := hP.1.2.2.2.2.1; exact congrFun h n))
      rfl
      (by rw [vw']; exact BeamcProofs.Sim.HeapView.Le.refl _)
      (fun x w h => by obtain ⟨h1, h2⟩ := pn x w h; rw [old x h1]; exact h2) up (fun m hm => ?_)
      (match carry M m' hM0 hm' arS0 psS0 wS0 hs q hq with
        | .inl h => .inl h
        | .inr ⟨mpin, hvLe, vle, curPin⟩ => .inr ⟨mpin, hvLe, vle, by rw [vw']; exact vle,
            fun qy alv hqy hay =>
              let ⟨h1, h2⟩ := curPin qy alv hqy hay
              ⟨fun z hz => by
                obtain ⟨b, hb', hb⟩ := h1 z hz
                obtain ⟨hl, he⟩ := pn _ _ hb
                rw [old _ hl, he, ← hb'],
               fun hpos hne => by
                obtain ⟨b, hb', hb⟩ := h2 hpos hne
                obtain ⟨hl, he⟩ := pn _ _ hb
                rw [old _ hl, he, ← hb']⟩⟩)
  obtain ⟨e1, h⟩ := new m' hm' m hm
  rcases h with ⟨r, b, hr, hb, f⟩ | ⟨a, b, hsp, hmem, halt, hb, f⟩
  · refine ⟨e1, b, hb, fun x hx => f x ?_⟩
    rw [hc.hm.regs _ _ hr, ← old _ (srt.2.1 _ _ hr)]
    exact hx
  · refine ⟨e1, b, hb, fun x hx => f x ?_⟩
    have hmB := hmem E ρ φ hc
    have hmlt := lt_of_coh_mem faB.1 srt bm rb hc halt hmem
    rw [← evalSp_eq faB.1 hc.pv hP.1.1.2.1 a.val hsp] at hmB
    rw [old _ hmlt] at hx
    rwa [hmB]

/-- **What the src walk's record says of the epoch an event closes** is what its last state `stB` does. `z`: the walk's
state after the event, whose record adds at most the snapshot of `stB`. -/
theorem rec_next (R : Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {ps' : certcheck_mach.path_check.P}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (hnb : ∀ a b c, ev ≠ .Branch a b c) (hnoend : ∀ a b, ev ≠ .End a b)
    {stB : certcheck_mach.MState} (srt : Sorted stB.regs.val) (hep : stB.epoch = y.2.1.epoch)
    (hsloB : stB.stack_lo = y.2.1.stack_lo) (hshiB : stB.stack_hi = y.2.1.stack_hi)
    (nxt : st2.epoch.val = y.2.1.epoch.val + 1)
    (hp : ∀ p ∈ st2.past.val, p ∈ y.2.1.past.val ∨ ClosedAt stB p)
    (hlog : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 → ∀ q, Log q = Log psS0 →
      (∀ ls, certcheck_mach.path_check.lits_at q stB.epoch = ok ls → ls.v.val = psT.lits.v.val) ∧
      ∀ alv, certcheck_mach.path_check.alive_at q stB.epoch = ok alv →
        certcheck_mach.path_check.alive_at psT stB.epoch = ok alv) :
    ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 → ar2.nodes.val <+: arS0.nodes.val ∧
      (∀ m ∈ y.2.1.moved.val, m.1.val ≤ y.2.1.epoch.val) ∧ ∀ q, Held q = Held psS0 → RecOf psT stB q := by
  intro arS0 psS0 wS0 hs
  have hpx : pi.val < X.cert.paths.val.length := by obtain ⟨_, hpx, _⟩ := ht; exact hpx
  have hz : ∀ {qT qE arE stE curE stp e psE},
      Relation.ReflTransGen (MStep X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
        { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }) (y, psT, qT)
        ((arE, stE, curE, .End stp e, false), psE, qE) →
      ∃ qZ, Relation.ReflTransGen (MStep X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
        { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }) (y, psT, qT)
        ((ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), ps', qZ) ∧
        Relation.ReflTransGen (MStep X.segs.val[ci.val]
          (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
          { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] })
          ((ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), ps', qZ)
          ((arE, stE, curE, .End stp e, false), psE, qE) := by
    intro qT qE arE stE curE stp e psE hrun
    rcases Relation.ReflTransGen.cases_head hrun with h | ⟨_, h1, hrest⟩
    · exfalso; have := congrArg (fun x => x.1.2.2.2.2) h; rw [hy] at this; cases this
    · cases h1 with
      | iter hi' =>
        have e1 := Result.ok_injective (hi'.symm.trans hi)
        simp only [ControlFlow.cont.injEq] at e1
        obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e1
        rcases Relation.ReflTransGen.cases_head hrest with h' | ⟨_, h2, hrest2⟩
        · exfalso; have := congrArg (fun x => x.1.2.2.2.1) h'; exact hnoend _ _ this
        · cases h2 with
          | iter hi2 => exfalso; unfold BeamcProofs.RouteB.Checker.Walk.Iter certcheck_mach.next_event_loop.body at hi2; simp at hi2
          | event hte' hsmf' =>
            have e2 := Result.ok_injective (hte'.symm.trans hte)
            simp only [Prod.mk.injEq, true_and] at e2
            obtain ⟨rfl, rfl, rfl, rfl⟩ := e2
            obtain ⟨rfl, -⟩ := hsmf'.nonbranch hnb
            exact ⟨_, (Relation.ReflTransGen.single (.iter hi')).tail (.event hte' hsmf'), hrest2⟩
      | event _ _ => exfalso; simp at *
  obtain ⟨upy, -, ⟨stE, ⟨le, -, np, ep, fp⟩, -, pE, eE⟩, preS, -⟩ :=
    srcStart_rec (z := ((ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), ps'))
      R gcG ht hy hs hpc hpx hsg hz (.inl rfl)
  refine ⟨preS, upy.1, fun q hq => ?_⟩
  obtain ⟨h1, h2⟩ := hlog _ _ _ hs q (congrArg Prod.fst hq)
  have hqe : q.epoch = psS0.epoch := congrArg (fun x => x.2.1) hq
  have hqp : q.past = psS0.past := congrArg (fun x => x.2.2.2.2.2.2.2.1) hq
  have hqW : q.stack_lo = X.abi.stack_lo ∧ q.stack_hi = X.abi.stack_hi := by
    have hps := srcStart_stack hs
    exact ⟨(congrArg (fun x => x.2.2.2.2.2.2.2.2.2.1) hq).trans hps.1,
      (congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2) hq).trans hps.2⟩
  have hstBW : stB.stack_lo = X.abi.stack_lo ∧ stB.stack_hi = X.abi.stack_hi := by
    have hwy := BeamcProofs.CertCheck.HomesStart.window_tgtAt R ht (.inl hy)
    exact ⟨hsloB.trans hwy.1, hshiB.trans hwy.2⟩
  refine ⟨h1, h2, fun e => ?_, fun _ p hm e => ?_,
    BeamcProofs.CertCheck.CutWalk.gcs_sub R ht hy hs (congrArg Prod.fst hq),
    hqW.1.trans hstBW.1.symm, hqW.2.trans hstBW.2.symm⟩
  · rw [hqe, eE, hep] at e
    rw [← e] at le
    simp only at le
    omega
  · rw [hqp, pE, ep] at hm
    have hc : ClosedAt stB p := by
      rcases List.mem_append.mp hm with hm | hm
      · rcases hp p hm with h | h
        · have := upy.2 p h
          rw [e, hep] at this
          omega
        · exact h
      · have := fp p hm
        rw [e, hep] at this
        simp only at this
        omega
    obtain ⟨-, c2, c3, c4⟩ := hc
    refine ⟨c2, ?_⟩
    rcases c4 with ⟨h0, -⟩ | ⟨h0, hr, hn, -⟩
    · exact .inl h0
    · refine .inr ⟨h0, hr, hn, c3.imp id fun h h' hh => ?_⟩
      exact BeamcProofs.CertCheck.YoungBelowHeap0.regHolds_unique srt hh h

/-! ## The heap register -/

/-- What the machine owes at the heap register stays owed over a move inside the epoch. -/
theorem heapTop_step {RT : Reads} {hv : HeapView} {Zn : BeamcProofs.CertCheck.Region.Zones} {yl : Nat}
    {a b : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState} (h : HeapTop RT hv Zn yl a.1 a.2) (s : Step a b)
    (srt : Sorted b.2.regs.val) : HeapTop RT hv Zn yl b.1 b.2 := by
  obtain ⟨e0, er, eh⟩ := BeamcProofs.CertCheck.YoungBelowHeap0.sameAlloc_of_step s
  refine ⟨BeamcProofs.CertCheck.YoungBelowHeap0.heapRegFrom_step s srt h.from_, fun n0 rp => ?_, fun hn => ?_,
    fun hn => ?_⟩
  · rw [e0] at n0
    rw [er] at rp
    exact h.above n0 rp
  · rw [eh] at hn ⊢
    exact h.al8 hn
  · rw [eh] at hn ⊢
    exact h.stab hn

/-- `heapTop_at`, in the registers the walk reads the machine as having. -/
theorem heapTop_seen {X : CutCtx World} {W : SegCalls} {ci : Std.Usize} {σt : BeamcProofs.Sim.MachEv.State World}
    {y : WState} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {Zn : BeamcProofs.CertCheck.Region.Zones}
    (k : BeamcProofs.CertCheck.InArenaWalk.Kept X.abi.heap_reg ar st) (zin : ZonesIn X.mabi σt Zn)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (hret : X.arch.heapReg ≠ X.arch.retReg) (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false) :
    HeapTop (Reads.ofState (seen X W ci σt y).m) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) Zn
      σt.proc.youngLo.toNat ar st := by
  obtain ⟨h1, h2, h3, h4⟩ := heapTop_at k zin hreg al8 hnc
  have e : st.heap_reg ≠ ssa_sym.sym.NONE →
      (Reads.ofState (seen X W ci σt y).m).reg st.heap_reg.val = (Reads.ofState σt.m).reg st.heap_reg.val := by
    intro hn
    have en : st.heap_reg.val = X.arch.heapReg := by
      have ek := k.2.2
      rw [ek] at hn ⊢
      exact hreg hn
    rw [en]
    exact seen_reg hret
  refine ⟨h1, h2, fun hn => by rw [e hn]; exact h3 hn, fun hn a ha hb => ?_⟩
  rw [e hn] at hb
  rw [h4 hn a ha hb]
  show BeamcProofs.Sim.Memory.words σt.m.mem a = BeamcProofs.Sim.Memory.words (seen X W ci σt y).m.mem a
  rw [seen_mem]

/-! ## The new names -/

/-- **A new name is right at its pin**: the register that held the named word holds the name after the event, so the pin
is that register's word; and the epoch opens in the machine's memory, which its view reads. -/
theorem names_new {X : CutCtx World} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : BeamcProofs.SsaSym.W.Openings} {RT RT' : Reads} {hv : HeapView}
    {σt' : BeamcProofs.Sim.MachEv.State World} {Zn' : BeamcProofs.CertCheck.Region.Zones}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {npin' : Nat → Option (BitVec 64)}
    {lits : certcheck_word.Lits} {ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {stB st2 : certcheck_mach.MState}
    {pin : EntryPin} {entryCsr' : Nat → BitVec 64} {y' : WState} {ps' : certcheck_mach.path_check.P}
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt') (memOpen : ma st2.epoch.val = some σt'.m.mem)
    (coh' : CohAtP (CutEnvV X entryCsr' pin ma Zn' npin' y' ps') Zn' RT'
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') cm ma vn npin' lits (ar2, st2))
    (held : ∀ r x, RegHolds st2 r x → ∃ b, npin' x = some b)
    (heldM : ∀ e ∈ st2.mem.val, st2.mem_facts.val = st2.mem.val.length →
      e.2.1 = 8#u8 → BeamcProofs.CertCheck.HomesSp.SpTerm (wArena ar2) e.1.val →
      ∃ b, npin' e.2.2.val = some b)
    (hfac : st2.mem_facts.val = st2.mem.val.length)
    (wf2 : BeamcProofs.SsaSym.W.Arena.WF (wArena ar2))
    {nw : List (Std.U32 × Std.U32 × Std.U32)} {arB : BeamcCore.Opt.ssa_sym.sym.Arena}
    (move : ∀ m ∈ nw, m.1.val = st2.epoch.val ∧
      ((∃ r, RegHolds stB r m.2.1.val ∧ RegHolds st2 r m.2.2.val ∧
          ∀ x, FullRepr hv (RT.reg r) x → FullRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (RT'.reg r) x) ∨
       (∃ (a : U32), (a, 8#u8, m.2.2) ∈ st2.mem.val ∧
          BeamcProofs.CertCheck.HomesSp.SpTerm (wArena arB) a.val ∧
          BeamcProofs.CertCheck.HomesSp.SpTerm (wArena ar2) a.val ∧
          (∀ {Zn0} E0 ρ0 φ0, BeamcProofs.CertCheck.Coh.Coh Zn0 RT arB stB E0 ρ0 φ0 →
            RT.mem.read64 (ρ0 a.val) = ρ0 m.2.1.val) ∧
          a.val < arB.nodes.val.length ∧
          ∀ x, FullRepr hv (RT.mem.read64 (evalSp pin.sp (wArena arB) a.val)) x →
            FullRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
              (RT'.mem.read64 (evalSp pin.sp (wArena ar2) a.val)) x))) :
    ∀ m', ma st2.epoch.val = some m' → ∀ m ∈ nw, m.1.val = st2.epoch.val ∧
      ((∃ r b, RegHolds stB r m.2.1.val ∧ npin' m.2.2.val = some b ∧ ∀ x, FullRepr hv (RT.reg r) x →
          FullRepr (trim (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') m') b x) ∨
       (∃ (a : U32) (b : BitVec 64), BeamcProofs.CertCheck.HomesSp.SpTerm (wArena arB) a.val ∧
          (∀ {Zn0} E0 ρ0 φ0, BeamcProofs.CertCheck.Coh.Coh Zn0 RT arB stB E0 ρ0 φ0 →
            RT.mem.read64 (ρ0 a.val) = ρ0 m.2.1.val) ∧
          a.val < arB.nodes.val.length ∧
          npin' m.2.2.val = some b ∧
          ∀ x, FullRepr hv (RT.mem.read64 (evalSp pin.sp (wArena arB) a.val)) x →
            FullRepr (trim (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') m') b x)) := by
  intro m' hm' m hm
  obtain rfl : σt'.m.mem = m' := Option.some.inj (memOpen.symm.trans hm')
  obtain ⟨e1, h⟩ := move m hm
  rcases h with ⟨r, h1, h2, f⟩ | ⟨a, hmem, hspB, hsp, hmemB, halt, f⟩
  · obtain ⟨b, hb⟩ := held _ _ h2
    refine ⟨e1, .inl ⟨r, b, h1, hb, fun x hx => ?_⟩⟩
    obtain ⟨-, -, -, -, E, ρ, φ, hc, -, -, -, -, -, -, -, -, -, pn, -⟩ := coh'
    have eb : RT'.reg r = b := (hc.hm.regs _ _ h2).trans (pn _ _ hb).2
    rw [← eb]
    exact FullRepr.mono (le_trim (BeamcProofs.Sim.HeapView.Le.refl _) (heapView_in_mem off)) (f x hx)
  · obtain ⟨b, hb⟩ := heldM (a, 8#u8, m.2.2) hmem hfac rfl hsp
    refine ⟨e1, .inr ⟨a, b, hspB, hmemB, halt, hb, fun x hx => ?_⟩⟩
    obtain ⟨-, -, -, -, E, ρ, φ, hc, -, -, -, -, -, -, -, -, -, pn, hP⟩ := coh'
    have eb : RT'.mem.read64 (evalSp pin.sp (wArena ar2) a.val) = b := by
      obtain ⟨M, hM, hmemR⟩ := hc.hm.mem
      have hfacts := hc.hm.facts.2 M hM
      have hMeq : RT'.mem = M := by
        rw [hmemR]
        refine applyWrites_self ρ st2.mem.val M ?_
        intro y hy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        exact hfacts j hj (by rw [hfac]; exact hj)
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem
      have hr := hfacts j hj (by rw [hfac]; exact hj)
      rw [hj_eq] at hr
      rw [hMeq, evalSp_eq wf2 hc.pv hP.1.1.2.1 a.val hsp]
      exact hr.trans (pn _ _ hb).2
    rw [← eb]
    exact FullRepr.mono (le_trim (BeamcProofs.Sim.HeapView.Le.refl _) (heapView_in_mem off)) (f x hx)

/-! ## At a collection step -/

/-- What a collection step's result has of the collected state: the heap register read after it only adds to it. -/
theorem gcOut_end {R : Reads} {lits : certcheck_word.Lits} {ar ar1 ar2 arF : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st1 st2 stF : certcheck_mach.MState} {roots kept saved : Slice opt_verify.seg.Loc} {room : Std.U32} {en : Bool}
    (out : GcOut R lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF) :
    (ar1.nodes.val <+: arF.nodes.val ∧ (ar1.overflow = true → arF.overflow = true)) ∧
      stF.epoch.val = st1.epoch.val + 1 ∧ stF.mem_facts.val = stF.mem.val.length ∧
      ∃ (v : List (Std.U32 × Std.U32)) (carry : List (Std.U32 × Std.U8 × Std.U32)),
        (∀ (j : Nat) (hj : j < st1.regs.val.length) (hj' : j < v.length),
          v[j].1 = st1.regs.val[j].1 ∧ RegHolds stF v[j].1.val v[j].2.val) ∧
        (∀ e ∈ carry, e ∈ stF.mem.val) ∧
        ApplyGcSpec.Recorded st1 v roots stF.moved stF.past (fun m => ApplyGcSpec.SlotNameOf R ar1 st1 roots carry m arF) := by
  obtain ⟨sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, -, -, e2, ⟨-, recd⟩, -, -, -, -, fg, hlen, hreg, -, -, -, -, -, hepv,
    fin⟩ := out
  have h2 : ∀ (j : Nat) (hj' : j < v.val.length), RegHolds st2 v.val[j].1.val v.val[j].2.val := fun j hj' => by
    rw [e2]
    exact ⟨v.val[j], List.getElem_mem hj', rfl, rfl⟩
  have hmem2 : ∀ e ∈ carry.val, e ∈ st2.mem.val := fun e he => by rw [e2]; exact he
  have m2 : st2.moved = Mv ∧ st2.past = Pa ∧ st2.epoch = ep ∧ st2.mem_facts.val = st2.mem.val.length := by
    rw [e2]; refine ⟨rfl, rfl, rfl, ?_⟩
    simp [ApplyGcSpec.gcState, alloc.vec.Vec.len]
  rcases fin with ⟨rfl, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
  · refine ⟨⟨fg.1, fg.2.1⟩, by rw [m2.2.2.1]; exact hepv, m2.2.2.2, v.val, carry.val,
      fun j hj hj' => ⟨(hreg j hj hj').1, h2 j hj'⟩, hmem2, ?_⟩
    rw [m2.1, m2.2.1]
    exact recd
  · have s4 := (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1
    have k4 := (BeamcProofs.CertCheck.TagsWalk.step_facts s4).2
    have e4 : st4.epoch = st2.epoch := s4.2.2.2.2.1
    refine ⟨⟨fg.1.trans s4.1.1, fun h => s4.1.2 (fg.2.1 h)⟩, ?_, ?_, v.val, carry.val, fun j hj hj' =>
      ⟨(hreg j hj hj').1, s4.2.1 _ _ (h2 j hj')⟩, fun e he => by
        show e ∈ st4.mem.val; rw [s4.2.2.2.1]; exact hmem2 e he, ?_⟩
    · show st4.epoch.val = _
      rw [e4, m2.2.2.1]
      exact hepv
    · show st4.mem_facts.val = st4.mem.val.length
      have hmf4 : st4.mem_facts = st2.mem_facts := by
        unfold certcheck_mach.reg_get at hg
        obtain ⟨i, -, hg⟩ := (bind_eq_ok _ _ _).mp hg
        dsimp only at hg
        split at hg
        · obtain ⟨⟨i2, i3⟩, -, hg⟩ := (bind_eq_ok _ _ _).mp hg
          change (if i2 = st1.heap_reg then ok (i3, ar2, st2) else _) = _ at hg
          split at hg
          · cases Result.ok_injective hg; rfl
          · obtain ⟨_, _, -, hg⟩ := BeamcProofs.CertCheck.Rebuild.bind2 hg
            obtain ⟨_, _, hg⟩ := (bind_eq_ok _ _ _).mp hg
            cases Result.ok_injective hg; rfl
        · obtain ⟨_, _, -, hg⟩ := BeamcProofs.CertCheck.Rebuild.bind2 hg
          obtain ⟨_, _, hg⟩ := (bind_eq_ok _ _ _).mp hg
          cases Result.ok_injective hg; rfl
      rw [hmf4, s4.2.2.2.1]
      exact m2.2.2.2
    · show ApplyGcSpec.Recorded st1 v.val roots st4.moved st4.past _
      rw [show st4.moved = Mv from k4.1.trans m2.1, show st4.past = Pa from k4.2.trans m2.2.1]
      exact ⟨recd.1, let ⟨nw, h1, h2⟩ := recd.2; ⟨nw, h1, fun m hm =>
        (h2 m hm).imp id fun hs =>
          ⟨hs.1, hs.2.1, hs.2.2.1,
            fun ho => hs.2.2.2.1 (by cases h' : ar2.overflow; rfl; exact absurd (s4.1.2 h') (by rw [ho]; decide)),
            hs.2.2.2.2⟩⟩⟩

private theorem step_rest {s : opt_verify.seg.Segment} {choices : Slice U32} {cfg : SmfCtx}
    {y : WState} {psT : certcheck_mach.path_check.P} {qT : SmfState}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {ps' : certcheck_mach.path_check.P}
    {arE stE curE stpE eE psE qE}
    (hy : y.2.2.2.2 = true)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (hnb : ∀ a b c, ev ≠ .Branch a b c) (hnoend : ∀ a b, ev ≠ .End a b)
    (hrun : Relation.ReflTransGen (MStep s choices cfg) (y, psT, qT)
      ((arE, stE, curE, .End stpE eE, false), psE, qE)) :
    ∃ qZ, Relation.ReflTransGen (MStep s choices cfg)
      ((ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), ps', qZ)
      ((arE, stE, curE, .End stpE eE, false), psE, qE) := by
  rcases Relation.ReflTransGen.cases_head hrun with h | ⟨_, h1, hrest⟩
  · exfalso; have := congrArg (fun x => x.1.2.2.2.2) h; rw [hy] at this; cases this
  · cases h1 with
    | iter hi' =>
      have e1 := Result.ok_injective (hi'.symm.trans hi)
      simp only [ControlFlow.cont.injEq] at e1
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e1
      rcases Relation.ReflTransGen.cases_head hrest with h' | ⟨_, h2, hrest2⟩
      · exfalso; have := congrArg (fun x => x.1.2.2.2.1) h'; exact hnoend _ _ this
      · cases h2 with
        | iter hi2 => exfalso; unfold BeamcProofs.RouteB.Checker.Walk.Iter certcheck_mach.next_event_loop.body at hi2; simp at hi2
        | event hte' hsmf' =>
          have e2 := Result.ok_injective (hte'.symm.trans hte)
          simp only [Prod.mk.injEq, true_and] at e2
          obtain ⟨rfl, rfl, rfl, rfl⟩ := e2
          obtain ⟨rfl, -⟩ := hsmf'.nonbranch hnb
          exact ⟨_, hrest2⟩
    | event _ _ => exfalso; simp at *

private theorem run_bars_ge (R : Reads) {s : opt_verify.seg.Segment} {choices : Slice U32} {cfg : SmfCtx}
    {z1 z2 : RState} (hrt : Relation.ReflTransGen (MStep s choices cfg) z1 z2)
    (b0) (hb0 : b0 ∈ z2.2.1.bars.val) :
    b0 ∈ z1.2.1.bars.val ∨ z1.1.2.1.epoch.val ≤ b0.epoch.val := by
  induction hrt with
  | refl => exact .inl hb0
  | @tail mid z hprev hstep ih =>
    cases hstep with
    | iter _ => exact ih hb0
    | event hte0 _ =>
      have hle := (BeamcProofs.CertCheck.MovedRec.run_later R hprev
        (BeamcProofs.CertCheck.MovedRec.good_event hte0)).1.1
      cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec R hte0 with
      | same _ _ _ hp1 => rw [hp1] at hb0; exact ih hb0
      | lit _ _ _ _ _ _ _ _ _ hbs _ => rw [hbs] at hb0; exact ih hb0
      | gc _ _ _ _ _ _ _ _ hbs _ _ => rw [hbs] at hb0; exact ih hb0
      | barrier _ _ _ _ _ _ _ _ hbs _ _ _ =>
        rw [hbs] at hb0
        rcases List.mem_append.mp hb0 with h1 | h2
        · exact ih h1
        · simp only [List.mem_singleton] at h2; subst h2
          exact .inr hle

private theorem curPin_of_rec {psT q : certcheck_mach.path_check.P} {stB sy : certcheck_mach.MState}
    {npin npin' : Nat → Option (BitVec 64)}
    (hrc : RecOf psT stB q) (hcp : CurPinned psT sy npin)
    (mpin : ∀ x w, npin x = some w → npin' x = some w)
    (hep : stB.epoch = sy.epoch) (hsa : stB.heap0 = sy.heap0) (hsr : stB.room = sy.room) :
    ∀ qy alv, certcheck_mach.path_check.epoch_view q sy.epoch
        (Array.to_slice (Std.Array.empty (U32 × U32))) = ok qy →
      certcheck_mach.path_check.alive_at qy sy.epoch = ok alv →
      (∀ z ∈ alv.val, ∃ b, npin' z.val = some b ∧ npin z.val = some b) ∧
      (qy.room > 0#i64 → qy.heap0 ≠ ssa_sym.sym.NONE → ∃ b, npin' qy.heap0.val = some b ∧ npin qy.heap0.val = some b) := by
  intro qy alv hqy hay
  rw [← hep] at hqy hay
  obtain ⟨_, alv0, -, ha0, -, hqa, -, -, -, -, hcase⟩ := BeamcProofs.CertCheck.MovedWords.epoch_view_spec hqy
  have hal_eq : alv0 = alv :=
    (BeamcProofs.CertCheck.AliveStep.alive_at_push (l := []) (by rw [hqa]; simp) hay).symm
  subst hal_eq
  have ha' := hrc.alive alv0 ha0
  have h1 : ∀ z ∈ alv0.val, ∃ b, npin' z.val = some b ∧ npin z.val = some b := fun z hz => by
    obtain ⟨b, hb⟩ := hcp.1 alv0 (by rwa [← hep]) z hz
    exact ⟨b, mpin _ _ hb, hb⟩
  rcases hcase with ⟨he, -, -, h3, h4⟩ | ⟨he, hh | ⟨p, hp, pe, -, -, h3, h4⟩⟩
  · refine ⟨h1, fun hpos hne => ?_⟩
    rw [h3] at hne ⊢; rw [h4] at hpos
    rcases (hrc.now he).2 with hh | ⟨hh, hr, -, -⟩
    · exact absurd hh hne
    · rw [hh, hsa] at hne ⊢; rw [hr, hsr] at hpos
      obtain ⟨b, hb⟩ := hcp.2 hpos hne; exact ⟨b, mpin _ _ hb, hb⟩
  · exact ⟨h1, fun _ hne => absurd hh hne⟩
  · refine ⟨h1, fun hpos hne => ?_⟩
    rw [h3] at hne ⊢; rw [h4] at hpos
    rcases (hrc.past he p hp pe).2 with hh | ⟨hh, hr, -, -⟩
    · exact absurd hh hne
    · rw [hh, hsa] at hne ⊢; rw [hr, hsr] at hpos
      obtain ⟨b, hb⟩ := hcp.2 hpos hne; exact ⟨b, mpin _ _ hb, hb⟩

set_option maxHeartbeats 3000000 in
/-- **`MovedCross` at a collection step of an accepted path, from the collection's site** (`mach`, as
`GcTgtWalk.gcTgt_walk` asks it). -/
theorem movedCross_gc (gcG : GcGrows) {X : CutCtx World} {entryCsr entryCsr' : Nat → BitVec 64} {pin : EntryPin}
    {c : Nat} {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
    {tr : List (Nat × Nat)} (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat}
    (hlt : i + 1 < tr.length) {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) (al : AliveIn y.1 psT y.2.1.epoch)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {k}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Gc k, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2)
    {stp : opt_verify.seg.SymStep} {sp rm : U32} {ro ke : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some stp) (hk : stp.kind = .Gc sp ro ke rm)
    {arC : BeamcCore.Opt.ssa_sym.sym.Arena} (pre : arC.nodes.val <+: y.1.nodes.val)
    (chk : opt_verify.seg.check_segment arC X.segs.val[ci.val] = ok true)
    (lk : X.LinkOk) (lf : X.LitFacts)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (hret : X.arch.heapReg ≠ X.arch.retReg) (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt') (memOpen : ma pi ar0 w0 st2.epoch.val = some σt'.m.mem)
    {csr1 : Nat → BitVec 64}
    (mach : ∀ Zn vn npin,
      ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT vn npin →
      BeamcProofs.CertCheck.Walk.CohAtP (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT) Zn
        (Reads.ofState (seen X W ci σt y).m) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt)
        (cm pi ar0 w0) (ma pi ar0 w0) vn npin psT.lits (y.1, y.2.1) →
      ZonesIn X.mabi σt Zn → ∃ Zn' mv, ZonesIn X.mabi σt' Zn' ∧
      ∀ saved ar1 st1 ar3 st3, GcOut (Reads.ofState (seen X W ci σt y).m) ps'.lits y.1 y.2.1 (alloc.vec.Vec.deref ro)
          (alloc.vec.Vec.deref ke) rm (sp != ssa_sym.sym.NONE) saved ar1 st1 ar3 st3 ar st →
        BeamcProofs.CertCheck.HeapZoneOf.TermLane ar3 (alloc.vec.Vec.deref ro) st3.regs.val st3.mem.val vn →
        (∀ i w, (wArena ar1)[i]? = some w →
          BeamcProofs.CertCheck.Collect.unbVal (BeamcProofs.CertCheck.ApplyGc.ubS st1) w = true →
          ∀ v, vn i ≠ some (.Term, v)) →
        (∃ csrW, BeamcProofs.CertCheck.GcMachProd.GcSite Zn Zn' (Reads.ofState (seen X W ci σt y).m)
          (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
          (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (pin := npin) vn
          (alloc.vec.Vec.deref ro) saved ar1 st1 st3 csrW (sp != ssa_sym.sym.NONE)
          (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT)
          (CutEnvV X csr1 pin (ma pi ar0 w0) Zn'
            (gcPinH ps' npin st2
              (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) mv)
            (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')) ∧
        ((st1.heap_reg != ssa_sym.sym.NONE) = true → rm > 0#u32 →
          ∀ i6 st4, certcheck_mach.reg_get ar3 st3 st1.heap_reg = ok (i6, ar, st4) →
            BeamcProofs.CertCheck.WalkGcStep.HeapPrem Zn'
              (Reads.ofState
                (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
              ar st4 st)) :
    MovedCross X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps' := by
  intro Zn vn npin vn2 Zn2 npin2 vo coh hzi mvi coh' held heldM hcp hcarry
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have fa : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2))
    (tgt_event_grow (barGrows gcG) hte) fa2
  have fy : Facts y.1 := BeamcProofs.CertCheck.Walk.facts_back' (a := (y.1, y.2.1)) (b := (ar, st))
    (iter_grow hi (good_of_event hte)) fa
  have nnv := (BeamcProofs.CertCheck.NoNewValue.event_noNew (Reads.ofState (seen X W ci σt y).m) hA ct hlt ht hpc hsg hi
    hte).1
  have happ : certcheck_mach.apply_gc y.1 y.2.1 (alloc.vec.Vec.deref ro) (alloc.vec.Vec.deref ke) rm
      (sp != ssa_sym.sym.NONE) = ok (true, ar, st) := by
    obtain ⟨ay, sy, cy, ey, run⟩ := y
    simp only at hr
    subst hr
    exact BeamcProofs.CertCheck.WalkGcStep.iter_applyGc _ _ stp hi hstp (fun _ _ e => by cases e) hk
  obtain ⟨e1, e2, -⟩ := gc_event_same (Reads.ofState (seen X W ci σt y).m) hte
  obtain ⟨saved, ar1, st1, ar3, st3, outs⟩ :=
    BeamcProofs.CertCheck.ApplyGcSpec.apply_gc_spec_all (Reads.ofState (seen X W ci σt y).m) happ
  have out := outs ps'.lits
  obtain ⟨tl, ub⟩ := BeamcProofs.CertCheck.GcTgtWalk.gcOut_lanes (Reads.ofState (seen X W ci σt y).m) gcG hA ct hlt
    ht hpc hsg hi hte fa vo coh out
  obtain ⟨Zn', mv, -, m⟩ := mach Zn vn npin vo coh hzi
  refine (m _ _ _ _ _ out tl ub).1.elim fun csrW site => ?_
  obtain ⟨g1F, hepF, hfacF, v, carry, regs, hcmem, ⟨cl, hcl, epa⟩, nw, emv, names⟩ := gcOut_end out
  have fa1 : Facts ar1 := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar1, st1)) (b := (ar, st)) g1F fa
  have ch : BeamcProofs.CertCheck.Walk.Chain (Reads.ofState (seen X W ci σt y).m) psT.lits (y.1, y.2.1) (ar1, st1) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, ch, -⟩ := outs psT.lits
    exact ch
  have c1 := ch.2.2 fa1 (nnv.left (wArena_prefix g1F.1))
    (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) coh
  have hep1 : st1.epoch = y.2.1.epoch := ch.1.2.2.2.2.1
  have rec1 := (BeamcProofs.CertCheck.TagsWalk.step_facts ch.1).2
  have nxt : st2.epoch.val = y.2.1.epoch.val + 1 := by rw [e2, hepF, hep1]
  have _ := hte
  have move : ∀ r : U32, certcheck_mach.loc_in (alloc.vec.Vec.deref ro) (.Reg r) = ok true →
      ∀ x, FullRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt)
          ((Reads.ofState (seen X W ci σt y).m).reg r.val) x →
        FullRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
          ((Reads.ofState (seen X W ci σt'
            (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m).reg r.val) x := by
    obtain ⟨-, -, -, -, E, ρ, φ, hc, -, cov, -, -, vw, -, -, -, evn, hpin, hP⟩ := c1
    refine (site.move E ρ φ hc hP hpin evn cov vw).elim fun _ h1 => ?_
    obtain ⟨view', vle, -, -, -, mr, -⟩ := h1
    exact fun r hr x hx => vle ▸ ((mr r hr).2 x hx)
  have moveSlot : ∀ (ad a : U32), opt_verify.seg.Loc.Mem ad 8#u8 ∈ (alloc.vec.Vec.deref ro).val →
      BeamcProofs.CertCheck.Coh.Good (Reads.ofState (seen X W ci σt y).m) ar1 st1 ad a →
      BeamcProofs.CertCheck.HomesSp.SpTerm (wArena ar1) a.val →
      ∀ x, FullRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt)
          ((Reads.ofState (seen X W ci σt y).m).mem.read64 (evalSp pin.sp (wArena ar1) a.val)) x →
        FullRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
          ((Reads.ofState (seen X W ci σt'
            (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m).mem.read64
            (evalSp pin.sp (wArena ar2) a.val)) x := by
    obtain ⟨-, -, -, -, E, ρ, φ, hc, -, cov, -, -, vw, -, -, -, evn, hpin, hP⟩ := c1
    refine (site.move E ρ φ hc hP hpin evn cov vw).elim fun _ h1 => ?_
    obtain ⟨view', vle, -, -, -, -, ms, -, -⟩ := h1
    intro ad a hm hgood hsp x hx
    have hev : evalSp pin.sp (wArena ar1) a.val =
        BeamcProofs.CertCheck.EvalStable.evalC (wArena ar1) E ρ (Reads.ofState (seen X W ci σt y).m) ad.val := by
      have stTree := BeamcProofs.CertCheck.GcTgtWalk.gcRoots_tree fa1.1 (pre.trans ch.1.1.1) chk hstp hk ad 8#u8 hm
      have hg := hgood.2 stTree.2.1 E ρ φ hc
      unfold BeamcProofs.CertCheck.Coh.GoodV at hg
      rw [stTree.2.2] at hg
      rw [evalSp_eq fa1.1 hc.pv hP.1.1.2.1 a.val hsp]
      exact hg
    have hsp2 : evalSp pin.sp (wArena ar2) a.val = evalSp pin.sp (wArena ar1) a.val := by
      have p12 : wArena ar1 <+: wArena ar2 := wArena_prefix (by rw [e1]; exact g1F.1)
      exact evalSp_eq_prefix p12 a.val hsp
    rw [hsp2, hev]
    exact vle ▸ ((ms ad 8#u8 hm).2 x (by rwa [← hev]))
  refine movedInv_close (y' := (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)) lk lf al c1 fa1
    ch.1.1.1 hep1 (by show ar1.nodes.val <+: ar2.nodes.val; rw [e1]; exact g1F.1) mvi
    (heapTop_step (a := (y.1, y.2.1)) (b := (ar1, st1)) (heapTop_seen
      (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt (Reads.ofState σt.m) gcG ht (.inl hr) fy) hzi hreg hret al8 hnc) ch.1
      c1.1.1)
    nxt
    (rec_next (Reads.ofState σt.m) gcG ht hr hpc hsg hi hte (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) c1.1.1 hep1
      ch.1.2.2.2.2.2.1 ch.1.2.2.2.2.2.2.1 nxt (fun p hp => ?_)
      fun arS0 psS0 wS0 hs q hq => ?_)
    (nw := nw) (by show st2.moved.val = _; rw [e2, emv, rec1.1])
    (names_new off memOpen coh' held heldM (by rw [e2]; exact hfacF) fa2.1 fun m hm => ?_) ?_
  · have hp : p ∈ st2.past.val := hp
    rw [e2, epa, rec1.2] at hp
    exact (List.mem_append.mp hp).imp id fun h => by rw [List.mem_singleton.mp h]; exact hcl
  · obtain ⟨h1, -, h3⟩ := (gc_epochs (Reads.ofState σt.m) ht hr hs hpc hsg hi hte).2.2 q hq
    rw [hep1]
    exact ⟨h1, h3⟩
  · rcases names m hm with ⟨n1, -, j, hj, hj', w1, k1, root⟩ | hslot
    · obtain ⟨er, hold⟩ := regs j hj hj'
      refine ⟨by rw [n1, e2, hepF], .inl ⟨st1.regs.val[j].1.val, ⟨st1.regs.val[j], List.getElem_mem hj, rfl, by rw [w1]⟩, ?_, move _ root⟩⟩
      rw [e2, ← er, ← k1]
      exact hold
    · obtain ⟨n1, -, -, -, u, hu, hu1, hu2⟩ := hslot
      obtain ⟨-, ⟨-, hsp⟩, hmemB, ⟨ad, had, hgood⟩, -⟩ := hu
      have halt : u.1.val < ar1.nodes.val.length := by
        obtain ⟨w', hw', -⟩ := hsp u.1.val .refl
        have := (List.getElem?_eq_some_iff.mp hw').1
        simpa [wArena] using this
      have p12 : wArena ar1 <+: wArena ar2 := wArena_prefix (by rw [e1]; exact g1F.1)
      refine ⟨by rw [n1, e2, hepF], .inr ⟨u.1, ?_, hsp, BeamcProofs.CertCheck.HomesSp.SpTerm.up p12 hsp,
        fun E0 ρ0 φ0 hc0 => by rw [← hu1]; exact hmemB E0 ρ0 φ0 hc0, halt, moveSlot ad u.1 had hgood hsp⟩⟩
      rw [e2]; exact hcmem _ hu2
  · intro m m' hm hm' arS0 psS0 wS0 hs q hq
    by_cases hgc : st2.epoch ∈ ps'.gc_epochs.val
    · obtain ⟨_, _, _, arE, stE, curE, stp, e, psE, qT, qE, run, hlog, -, -, -⟩ := tgt_rest (Reads.ofState σt.m) ht hr hs
      obtain ⟨qZ, hrest⟩ := step_rest hr hi hte (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) run
      have hl' := (congrArg Prod.fst hq).trans hlog
      simp only [Prod.mk.injEq] at hl'
      refine .inl ⟨hl'.2.2.2.2.2.1 ▸ run_gcs hrest _ hgc, ?_⟩
      rintro ⟨_, b, hb, hbe, -⟩
      rw [hl'.1] at hb
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hasp, _, hwr⟩ := ht
      have hblt := BeamcProofs.CertCheck.CutWalk.walkRun_bars_lt (Reads.ofState σt.m)
        (fun _ h0 => by rw [BeamcProofs.CertCheck.CutWalk.apply_src_projs_bars hasp] at h0; simp [startP] at h0) hwr (.inl hr)
      have hbars_eq : ps'.bars = psT.bars := by
        cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec (Reads.ofState σt.m) hte with
        | same _ _ _ hp1 => rw [hp1]
        | lit _ _ _ _ _ _ _ _ _ hbars _ => exact hbars
        | gc _ _ _ _ _ _ _ _ hbars _ _ => exact hbars
      rcases run_bars_ge (Reads.ofState σt.m) hrest b hb with hb1 | hb2
      · rw [hbars_eq] at hb1
        have := hblt b hb1
        dsimp only at hbe; omega
      · dsimp only at hbe hb2; omega
    · exact .inr (let ⟨mpin, hvLe, vle⟩ := hcarry (.inl hgc) m m' hm hm'
        let hrc := (rec_next (Reads.ofState σt.m) gcG ht hr hpc hsg hi hte (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) c1.1.1 hep1
          ch.1.2.2.2.2.2.1 ch.1.2.2.2.2.2.2.1 nxt
          (fun p hp => by
            have hp' : p ∈ st2.past.val := hp
            rw [e2, epa, rec1.2] at hp'
            exact (List.mem_append.mp hp').imp id fun h => by rw [List.mem_singleton.mp h]; exact hcl)
          (fun arS0 psS0 wS0 hs q hq => by
            obtain ⟨h1, -, h3⟩ := (gc_epochs (Reads.ofState σt.m) ht hr hs hpc hsg hi hte).2.2 q hq
            rw [hep1]; exact ⟨h1, h3⟩) _ _ _ hs).2.2 q hq
        ⟨mpin, hvLe, vle, curPin_of_rec hrc hcp mpin hep1
          (by rw [(BeamcProofs.CertCheck.YoungBelowHeap0.sameAlloc_of_step ch.1).1])
          (by rw [(BeamcProofs.CertCheck.YoungBelowHeap0.sameAlloc_of_step ch.1).2.1])⟩)

set_option maxHeartbeats 1000000 in
/-- **`MovedCross` at a term comparison** (`B_BIFCMP`): the epoch closes, and nothing is named. -/
theorem movedCross_bifcmp (gcG : GcGrows) {X : CutCtx World} {entryCsr entryCsr' : Nat → BitVec 64} {pin : EntryPin}
    {c : Nat} {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
    {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) (al : AliveIn y.1 psT y.2.1.epoch)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {k}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Gc k, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2)
    {stp : opt_verify.seg.SymStep} {op : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some stp) (hk : stp.kind = .Barrier op imm args ro)
    (lk : X.LinkOk) (lf : X.LitFacts)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (hret : X.arch.heapReg ≠ X.arch.retReg) (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false) :
    MovedCross X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps' := by
  intro Zn vn npin vn2 Zn2 npin2 vo coh hzi mvi coh' held heldM hcp hcarry
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have gy := iter_grow hi (good_of_event hte)
  have fa : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2))
    (tgt_event_grow (barGrows gcG) hte) fa2
  have fy : Facts y.1 := BeamcProofs.CertCheck.Walk.facts_back' (a := (y.1, y.2.1)) (b := (ar, st)) gy fa
  obtain ⟨e1, e2, -⟩ := gc_event_same (Reads.ofState σt.m) hte
  have same : BeamcProofs.CertCheck.TagsWalk.RecEq y.2.1 st := by
    obtain ⟨ay, sy, cy, ey, run⟩ := y
    simp only at hr
    subst hr
    rcases BeamcProofs.CertCheck.TagsWalk.iter_facts (Reads.ofState σt.m) _ _ stp hi hstp (fun _ _ e => by cases e) with
      ⟨-, k | ⟨_, _, _, _, ⟨_, _, _, _, hg⟩, -⟩⟩ | ⟨k, -⟩
    · exact k.1
    · rw [hk] at hg
      cases hg
    · exact k
  have nxt : st2.epoch.val = y.2.1.epoch.val + 1 := tgt_gc_epoch (Reads.ofState σt.m) hr hi hte
  have _ := hte
  refine movedInv_close (y' := (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)) lk lf al coh fy
    (List.prefix_refl _) rfl (by show y.1.nodes.val <+: ar2.nodes.val; rw [e1]; exact gy.1) mvi
    (heapTop_seen (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt (Reads.ofState σt.m) gcG ht (.inl hr) fy) hzi hreg
      hret al8 hnc)
    nxt
    (rec_next (Reads.ofState σt.m) gcG ht hr hpc hsg hi hte (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) coh.1.1 rfl rfl rfl nxt (fun p hp => .inl ?_)
      fun arS0 psS0 wS0 hs q hq => ?_)
    (nw := []) (by show st2.moved.val = _; rw [e2, same.1, List.append_nil]) (fun _ _ _ hm => by cases hm) ?_
  · have hp : p ∈ st2.past.val := hp
    rw [e2, same.2] at hp
    exact hp
  · obtain ⟨h1, -, h3⟩ := (gc_epochs (Reads.ofState σt.m) ht hr hs hpc hsg hi hte).2.2 q hq
    exact ⟨h1, h3⟩
  · intro m m' hm hm' arS0 psS0 wS0 hs q hq
    by_cases hgc : st2.epoch ∈ ps'.gc_epochs.val
    · obtain ⟨_, _, _, arE, stE, curE, stp, e, psE, qT, qE, run, hlog, -, -, -⟩ := tgt_rest (Reads.ofState σt.m) ht hr hs
      obtain ⟨qZ, hrest⟩ := step_rest hr hi hte (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) run
      have hl' := (congrArg Prod.fst hq).trans hlog
      simp only [Prod.mk.injEq] at hl'
      refine .inl ⟨hl'.2.2.2.2.2.1 ▸ run_gcs hrest _ hgc, ?_⟩
      rintro ⟨_, b, hb, hbe, -⟩
      rw [hl'.1] at hb
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hasp, _, hwr⟩ := ht
      have hblt := BeamcProofs.CertCheck.CutWalk.walkRun_bars_lt (Reads.ofState σt.m)
        (fun _ h0 => by rw [BeamcProofs.CertCheck.CutWalk.apply_src_projs_bars hasp] at h0; simp [startP] at h0) hwr (.inl hr)
      have hbars_eq : ps'.bars = psT.bars := by
        cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec (Reads.ofState σt.m) hte with
        | same _ _ _ hp1 => rw [hp1]
        | lit _ _ _ _ _ _ _ _ _ hbars _ => exact hbars
        | gc _ _ _ _ _ _ _ _ hbars _ _ => exact hbars
      rcases run_bars_ge (Reads.ofState σt.m) hrest b hb with hb1 | hb2
      · rw [hbars_eq] at hb1
        have := hblt b hb1
        dsimp only at hbe; omega
      · dsimp only at hbe hb2; omega
    · exact .inr (let ⟨mpin, hvLe, vle⟩ := hcarry (.inl hgc) m m' hm hm'
        let hrc := (rec_next (Reads.ofState σt.m) gcG ht hr hpc hsg hi hte (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) coh.1.1 rfl rfl rfl nxt
          (fun p hp => .inl (by have hp' : p ∈ st2.past.val := hp; rw [e2, same.2] at hp'; exact hp'))
          (fun arS0 psS0 wS0 hs q hq => by
            obtain ⟨h1, -, h3⟩ := (gc_epochs (Reads.ofState σt.m) ht hr hs hpc hsg hi hte).2.2 q hq
            exact ⟨h1, h3⟩) _ _ _ hs).2.2 q hq
        ⟨mpin, hvLe, vle, curPin_of_rec hrc hcp mpin rfl rfl rfl⟩)

/-! ## At a barrier -/

/-- **A register the write loop does not write keeps its node** (`finish_barrier`). -/
theorem loop2_kept {ws : alloc.vec.Vec opt_verify.seg.Write} {ar0 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st0 st3 : certcheck_mach.MState} (hs : Sorted st0.regs.val)
    (h : certcheck_mach.finish_barrier_loop2 ar0 st0 ws true 0#usize = ok (ar2, st3)) {r x : Nat}
    (hold : RegHolds st0 r x) (nw : ∀ w ∈ ws.val, ∀ q, w.loc = .Reg q → r ≠ q.val) : RegHolds st3 r x := by
  unfold certcheck_mach.finish_barrier_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState × Usize) =>
      certcheck_mach.finish_barrier_loop2.body ws true x.1 x.2.1 x.2.2)
    (fun y => Sorted y.2.1.regs.val ∧ RegHolds y.2.1 r x) (fun y => RegHolds y.2 r x) ?_ ?_ _ _ ⟨hs, hold⟩ h
  · rintro ⟨a, s, j⟩ ⟨a', s', j'⟩ ⟨srt, I⟩ step
    try dsimp only at srt I ⊢
    unfold certcheck_mach.finish_barrier_loop2.body at step
    try dsimp only at step
    (try dsimp only at step) <;> split at step
    · (try dsimp only at step) <;> split at step
      · obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨hwl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hw
        obtain ⟨⟨ar3, v⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨st4, hst, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j4, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        cases hloc : ws.val[j.val].loc with
        | Reg q =>
          rw [hloc] at hst
          try dsimp only at hst
          obtain ⟨srt2, -, iff2⟩ := BeamcProofs.CertCheck.RegFile.reg_set_spec srt hst
          exact ⟨srt2, (iff2 _ _).mpr (.inr ⟨nw _ (List.getElem_mem hwl) q hloc, I⟩)⟩
        | Mem a wd =>
          rw [hloc] at hst
          try dsimp only at hst
          cases Result.ok_injective hst
          exact ⟨srt, I⟩
        | Flags =>
          rw [hloc] at hst
          try dsimp only at hst
          cases Result.ok_injective hst
          exact ⟨srt, I⟩
      · have e := Result.ok_injective step
        simp at e
    · have e := Result.ok_injective step
      simp at e
  · rintro ⟨a, s, j⟩ ⟨a', s'⟩ ⟨srt, I⟩ step
    try dsimp only at srt I ⊢
    unfold certcheck_mach.finish_barrier_loop2.body at step
    try dsimp only at step
    (try dsimp only at step) <;> split at step
    · (try dsimp only at step) <;> split at step
      · obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ar3, v⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨st4, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j4, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp at e
      · have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact I
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact I

set_option maxHeartbeats 1000000 in
/-- **What a collecting barrier's run has of the collection's base** `(arB, stB)`: the next epoch, the collection's
record, and a register it neither writes nor drops holds its collected node. -/
theorem barrier_end {R : Reads} {lits : certcheck_word.Lits} {s : opt_verify.seg.Segment}
    {ar1 ar2 arA arB : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 stA stB stN st3 : certcheck_mach.MState} {step : U32}
    {results terms : Slice U32} {stp : opt_verify.seg.SymStep} {ws : alloc.vec.Vec opt_verify.seg.Write}
    {c : alloc.vec.Vec (U32 × U8 × U32)} {v : alloc.vec.Vec U32} {roots sv : Slice opt_verify.seg.Loc}
    (run : BeamcProofs.CertCheck.FinishBarrierRun.FinishRun s ar1 st step results terms ar2 st2 stp ws c arA stA stN v
      st3)
    (out : BeamcProofs.CertCheck.ApplyGcSpec.BoundaryOut R lits ar1 st roots sv true c true arB stB arA stA) :
    st2.epoch.val = stB.epoch.val + 1 ∧ st2.mem_facts.val = st2.mem.val.length ∧
      ∃ v : List (U32 × U32), (∀ (j : Nat) (hj : j < stB.regs.val.length) (hj' : j < v.length),
          v[j].1 = stB.regs.val[j].1 ∧
            ((∀ w ∈ stp.writes.val, ∀ q, w.loc = .Reg q → v[j].1.val ≠ q.val) →
              RegHolds st2 v[j].1.val v[j].2.val)) ∧
        (∀ e ∈ c.val, e ∈ st2.mem.val) ∧
        ApplyGcSpec.Recorded stB v roots st2.moved st2.past
          (fun m => true = true ∧ ApplyGcSpec.SlotNameOf R arB stB roots c.val m ar2) := by
  obtain ⟨-, -, hst2, -, wi, ⟨v1, -, rfl⟩, hlen, hws, hl2, srtA, -, mr⟩ := run
  obtain ⟨Tnk, -, -, hne2⟩ := hst2
  obtain ⟨ie, ve, hie, -, rfl⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hne2
  obtain ⟨gA2, est3, -⟩ := wi
  obtain ⟨vv, T, G, Z, Mv, Pa, C, rfl, ⟨-, recd⟩, -, -, -, -, -, -, hreg, -⟩ := out
  have he := congrArg certcheck_mach.MState.epoch est3
  have hm := congrArg certcheck_mach.MState.moved est3
  have hp := congrArg certcheck_mach.MState.past est3
  have hie' : ie.val = stB.epoch.val + 1 := by
    have := UScalar.add_equiv stB.epoch 1#u32
    rw [hie] at this
    simp at this
    omega
  have hmf : st3.mem_facts.val = st3.mem.val.length := by
    have h1 := congrArg certcheck_mach.MState.mem_facts est3
    have h2 := congrArg certcheck_mach.MState.mem est3
    rw [h1, h2]; simp [alloc.vec.Vec.len]
  refine ⟨(congrArg (fun x : U32 => x.val) he).trans hie', hmf, vv.val,
    fun j hj hj' => ⟨(hreg j hj hj').1, fun nw => ?_⟩,
    fun e he => by rw [mr.mem]; exact List.mem_append_left _ he, ?_⟩
  · have h0 := loop2_kept (r := vv.val[j].1.val) (x := vv.val[j].2.val) (by exact srtA) hl2
      ⟨vv.val[j], List.getElem_mem hj', rfl, rfl⟩ fun w hw q hq => by
        obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hw
        have hn' : n < stp.writes.val.length := by rw [← hlen]; exact hn
        exact nw _ (List.getElem_mem hn') q ((hws n hn hn').1.symm.trans hq)
    exact h0
  · show ApplyGcSpec.Recorded stB vv.val roots st3.moved st3.past _
    rw [show st3.moved = Mv from hm, show st3.past = Pa from hp]
    exact ⟨recd.1, let ⟨nw, h1, h2⟩ := recd.2; ⟨nw, h1, fun m hm =>
      (h2 m hm).imp id fun ⟨hok, hs⟩ =>
        ⟨hok, hs.1, hs.2.1, hs.2.2.1,
          fun ho => hs.2.2.2.1 (by cases h' : arA.overflow; rfl; exact absurd (gA2.2.1 h') (by rw [ho]; decide)),
          hs.2.2.2.2⟩⟩⟩

set_option maxHeartbeats 3000000 in
/-- **`MovedCross` at a call of an accepted path, from the machine's half** (`BarMach`). -/
theorem movedCross_bar (gcG : GcGrows) {X : CutCtx World} {eC eC' csr1 : Nat → BitVec 64} {pin : EntryPin}
    {c : Nat} {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
    {tr : List (Nat × Nat)} (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat}
    (hlt : i + 1 < tr.length) {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) (al : AliveIn y.1 psT y.2.1.epoch)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2) {stp : opt_verify.seg.SymStep} {op' : U32}
    {imm' : alloc.vec.Vec U64} {args' : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : X.segs.val[ci.val].steps.val[step.val]? = some stp) (hk : stp.kind = .Barrier op' imm' args' ro)
    (hcol' : certcheck_mach.barrier_collects op' = ok true)
    {arC : BeamcCore.Opt.ssa_sym.sym.Arena} (preC : arC.nodes.val <+: y.1.nodes.val)
    (chk : opt_verify.seg.check_segment arC X.segs.val[ci.val] = ok true)
    (lk : X.LinkOk) (lf : X.LitFacts)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (hret : X.arch.heapReg ≠ X.arch.retReg) (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt') (memOpen : ma pi ar0 w0 st2.epoch.val = some σt'.m.mem)
    (mach : ∀ Zn npin, ZonesIn X.mabi σt Zn → ∃ Zn', BeamcProofs.CertCheck.BarTgtWalk.BarMach X σt σt'
      (Reads.ofState (seen X W ci σt y).m)
      (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) csr1
      (CutEnvV X eC pin (ma pi ar0 w0) Zn npin y psT) (alloc.vec.Vec.deref ro) stp ar st st2 Zn Zn') :
    MovedCross X eC eC' pin c cm ma pw W σs σt σt' pi ci ar0 w0 y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps' := by
  intro Zn vn npin vn2 Zn2 npin2 vo coh hzi mvi coh' held heldM hcp hcarry
  obtain ⟨Zm, M⟩ := mach Zn npin hzi
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have g2 := tgt_event_grow (barGrows gcG) hte
  have fa : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) g2 fa2
  have fy : Facts y.1 := BeamcProofs.CertCheck.Walk.facts_back' (a := (y.1, y.2.1)) (b := (ar, st))
    (iter_grow hi (good_of_event hte)) fa
  obtain ⟨nny, nn2⟩ := BeamcProofs.CertCheck.NoNewValue.event_noNew (Reads.ofState (seen X W ci σt y).m) hA ct hlt ht
    hpc hsg hi hte
  have ss := BeamcProofs.CertCheck.CallMove.stop_sstep (Reads.ofState (seen X W ci σt y).m) hi
  have cs := stop_coh (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) hi fa nny coh
  -- the event's parts, and the collection's base
  obtain ⟨vals, ar1, res, terms, bp⟩ := BeamcProofs.CertCheck.EventBarrier.barParts_of hte
  have pB2 : ar2.nodes.val <+: ar2.nodes.val := List.prefix_refl _
  have oB2 : ∀ _ : ar2.overflow = true, ar2.overflow = true := id
  obtain ⟨_, _, nres, _, -, -, -, -, -, hl, -⟩ := bp.2.2.2.2
  have g01 := tgt_event_loop1_grow (st := st) hl
  obtain ⟨st1_fb, hfin_fb, cs_fb, hcs_fb⟩ := bp.2.2.2.1
  obtain ⟨stp', ws, cc, arA, stA, stN, v0, st3, frun⟩ := BeamcProofs.CertCheck.FinishBarrierRun.finish_barrier_spec1
    hfin_fb (fun _ _ _ _ _ _ hg => BeamcProofs.CertCheck.BarrierSorted.barrierGc_sorted
      (Reads.ofState (seen X W ci σt y).m) hg cs.1.1)
  obtain rfl : stp = stp' := Option.some.inj (hstp.symm.trans frun.1)
  obtain ⟨op1, imm1, args1, ro1, sv, hk1, -, hgb⟩ := BeamcProofs.CertCheck.FinishBarrierCollect.barrierGc_c frun.2.1
    (fun op1 imm1 args1 roots1 k1 => by rw [hk] at k1; cases k1; exact hcol')
  obtain rfl : ro = ro1 := by
    rw [hk] at hk1
    simp only [opt_verify.seg.StepKind.Barrier.injEq] at hk1
    exact hk1.2.2.2
  obtain ⟨arB, stB, out⟩ := BeamcProofs.CertCheck.FinishBarrierCollect.gcBoundary_some (lits := psT.lits)
    (Reads.ofState (seen X W ci σt y).m) hgb
  obtain ⟨stepB, gBA, gA2, -⟩ := BeamcProofs.CertCheck.BarTgtWalk.barrier_base frun out ⟨_, _, _, _, hk, hcol'⟩
  obtain ⟨hepE, hfacE, v, regs, hcmem, ⟨cl, hcl, epa⟩, nw, emv, names⟩ := barrier_end frun out
  have hepE : st2.epoch.val = stB.epoch.val + 1 := by rw [hcs_fb]; exact hepE
  have hfacE : st2.mem_facts.val = st2.mem.val.length := by rw [hcs_fb]; exact hfacE
  have gB2 : arB.nodes.val <+: ar2.nodes.val := gBA.1.trans gA2.1
  have oB2 : arB.overflow = true → ar2.overflow = true := fun h => gA2.2 (gBA.2 h)
  have faB : Facts arB := BeamcProofs.CertCheck.Walk.facts_back' (a := (arB, stB)) (b := (ar2, st2)) ⟨gB2, oB2⟩ fa2
  have fa1 : Facts ar1 := BeamcProofs.CertCheck.Walk.facts_back (a := (ar1, st)) (b := (arB, stB)) stepB faB
  have p12 : ar1.nodes.val <+: ar2.nodes.val := stepB.1.1.trans gB2
  have c1 := (BeamcProofs.CertCheck.ApplyGcMem.chain_grows (lits := psT.lits) (Reads.ofState (seen X W ci σt y).m)
    (st := st) ⟨g01.1, g01.2⟩).2.2 fa1 (nn2.left (wArena_prefix p12))
    (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) cs
  have ch : BeamcProofs.CertCheck.Walk.Chain (Reads.ofState (seen X W ci σt y).m) psT.lits (ar1, st) (arB, stB) := by
    obtain ⟨_, _, _, _, _, _, _, -, -, ch, -⟩ := out
    exact ch
  have cB := ch.2.2 faB ((nn2.right (wArena_prefix g01.1).length_le).left (wArena_prefix gB2))
    (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) c1
  have s0 : Step (y.1, y.2.1) (arB, stB) := step_trans _ _ _ ss.1
    (step_trans _ _ _ (BeamcProofs.CertCheck.Rebuild.step_of_grows ⟨g01.1, g01.2⟩) stepB)
  have hepB : stB.epoch = y.2.1.epoch := s0.2.2.2.2.1
  have hepS : stB.epoch = st.epoch := stepB.2.2.2.2.1
  have rec1 := (BeamcProofs.CertCheck.TagsWalk.step_facts s0).2
  have nxt : st2.epoch.val = y.2.1.epoch.val + 1 := by rw [hepE, hepB]
  have _ := hte
  have unw := (BeamcProofs.CertCheck.GcTgtWalk.step_tree_bar
    (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps chk _ stp hstp).2 hk).2
  obtain ⟨_, -, mr, ms⟩ := M.move
  have moveSlot : ∀ (ad a : U32), opt_verify.seg.Loc.Mem ad 8#u8 ∈ (alloc.vec.Vec.deref ro).val →
      BeamcProofs.CertCheck.Coh.Good (Reads.ofState (seen X W ci σt y).m) arB stB ad a →
      BeamcProofs.CertCheck.HomesSp.SpTerm (wArena arB) a.val →
      ∀ x, FullRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt)
          ((Reads.ofState (seen X W ci σt y).m).mem.read64 (evalSp pin.sp (wArena arB) a.val)) x →
        FullRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
          ((Reads.ofState (seen X W ci σt'
            (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m).mem.read64
            (evalSp pin.sp (wArena ar2) a.val)) x := by
    obtain ⟨-, -, -, -, E, ρ, φ, hc, -, -, -, -, -, -, -, -, -, -, hP⟩ := cB
    intro ad a hm hgood hsp x hx
    have preCB : arC.nodes.val <+: arB.nodes.val := preC.trans s0.1.1
    have stTree := BeamcProofs.CertCheck.GcTgtWalk.barRoots_tree faB.1 preCB chk hstp hk ad 8#u8 hm
    have hev : evalSp pin.sp (wArena arB) a.val =
        BeamcProofs.CertCheck.EvalStable.evalC (wArena arB) E ρ (Reads.ofState (seen X W ci σt y).m) ad.val := by
      have hg := hgood.2 stTree.2.1 E ρ φ hc
      unfold BeamcProofs.CertCheck.Coh.GoodV at hg
      rw [stTree.2.2] at hg
      rw [evalSp_eq faB.1 hc.pv hP.1.1.2.1 a.val hsp]
      exact hg
    have hsp2 : evalSp pin.sp (wArena ar2) a.val = evalSp pin.sp (wArena arB) a.val :=
      evalSp_eq_prefix (wArena_prefix gB2) a.val hsp
    rw [hsp2, hev]
    exact (ms arB stB E ρ φ (g01.1.trans stepB.1.1) faB hc hP ad 8#u8 hm).2 x (by rwa [← hev])
  refine movedInv_close (y' := (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)) lk lf al cB faB
    s0.1.1 hepB gB2 mvi
    (heapTop_step (a := (y.1, y.2.1)) (b := (arB, stB)) (heapTop_seen
      (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt (Reads.ofState σt.m) gcG ht (.inl hr) fy) hzi hreg hret al8 hnc) s0
      cB.1.1)
    nxt
    (rec_next (Reads.ofState σt.m) gcG ht hr hpc hsg hi hte (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) cB.1.1 hepB
      s0.2.2.2.2.2.1 s0.2.2.2.2.2.2.1 nxt (fun p hp => ?_)
      fun arS0 psS0 wS0 hs q hq => ?_)
    (nw := nw) (by show st2.moved.val = _; rw [hcs_fb, emv, rec1.1])
    (names_new off memOpen coh' held heldM hfacE fa2.1 fun m hm => ?_) ?_
  · have hp : p ∈ st2.past.val := hp
    rw [hcs_fb, epa, rec1.2] at hp
    exact (List.mem_append.mp hp).imp id fun h => by rw [List.mem_singleton.mp h]; exact hcl
  · obtain ⟨-, -, -, -, -, h⟩ := barrier_epochs (Reads.ofState σt.m) gcG ht hr hs hpc hsg hi hte
    obtain ⟨h1, -, h3⟩ := h q hq
    rw [hepS]
    exact ⟨h1, h3⟩
  · rcases names m hm with ⟨n1, -, j, hj, hj', w1, k1, root⟩ | hslot
    · obtain ⟨er, hold⟩ := regs j hj hj'
      refine ⟨by rw [n1, hepE], .inl ⟨stB.regs.val[j].1.val, ⟨stB.regs.val[j], List.getElem_mem hj, rfl, by rw [w1]⟩, ?_,
        (mr _ root).2⟩⟩
      rw [← er, ← k1]
      have h' := hold fun w hw q hq e => ?_
      · rw [hcs_fb]; exact h'
      · have h0 := unw w hw
        rw [hq, ← UScalar.eq_of_val_eq e, er, root] at h0
        cases Result.ok_injective h0
    · obtain ⟨n1, -, -, -, u, hu, hu1, hu2⟩ := hslot.2
      obtain ⟨-, ⟨-, hsp⟩, hmemB, ⟨ad, had, hgood⟩, -⟩ := hu
      have halt : u.1.val < arB.nodes.val.length := by
        obtain ⟨w', hw', -⟩ := hsp u.1.val .refl
        have := (List.getElem?_eq_some_iff.mp hw').1
        simpa [wArena] using this
      refine ⟨by rw [n1, hepE], .inr ⟨u.1, by rw [hcs_fb]; exact hcmem _ hu2, hsp, BeamcProofs.CertCheck.HomesSp.SpTerm.up (wArena_prefix gB2) hsp,
        fun E0 ρ0 φ0 hc0 => by rw [← hu1]; exact hmemB E0 ρ0 φ0 hc0, halt, moveSlot ad u.1 had hgood hsp⟩⟩
  · intro m m' hm hm' arS0 psS0 wS0 hs q hq
    by_cases hgc : st2.epoch ∈ ps'.gc_epochs.val
    · obtain ⟨_, _, _, arE, stE, curE, stp, e, psE, qT, qE, run, hlog, -, -, -⟩ := tgt_rest (Reads.ofState σt.m) ht hr hs
      obtain ⟨qZ, hrest⟩ := step_rest hr hi hte (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) run
      have hl' := (congrArg Prod.fst hq).trans hlog
      simp only [Prod.mk.injEq] at hl'
      refine .inl ⟨hl'.2.2.2.2.2.1 ▸ run_gcs hrest _ hgc, ?_⟩
      rintro ⟨_, b, hb, hbe, hbf⟩
      rw [hl'.1] at hb
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hasp, _, hwr⟩ := ht
      have hblt := BeamcProofs.CertCheck.CutWalk.walkRun_bars_lt (Reads.ofState σt.m)
        (fun _ h0 => by rw [BeamcProofs.CertCheck.CutWalk.apply_src_projs_bars hasp] at h0; simp [startP] at h0) hwr (.inl hr)
      have hbars_eq : ∃ bar, bar.epoch = st.epoch ∧ bar.op = op ∧ ps'.bars.val = psT.bars.val ++ [bar] := by
        cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec (Reads.ofState σt.m) hte with
        | same _ hnb _ _ => exact absurd rfl (hnb _ _ _ _)
        | lit _ _ _ _ hnb _ _ _ _ _ _ => exact absurd rfl (hnb _ _ _ _)
        | barrier _ _ _ _ _ _ _ _ hbars _ _ _ => exact ⟨_, rfl, rfl, hbars⟩
      rcases run_bars_ge (Reads.ofState σt.m) hrest b hb with hb1 | hb2
      · obtain ⟨bar, hbep, hbop, hbs'⟩ := hbars_eq
        rw [hbs'] at hb1
        rcases List.mem_append.mp hb1 with hb_old | hb_new
        · have := hblt b hb_old
          dsimp only at hbe; omega
        · simp only [List.mem_singleton] at hb_new; subst hb_new
          have hcol : certcheck_mach.barrier_collects op = ok true := by
            rw [← BeamcProofs.CertCheck.CutEndLabel.barrierEv_op hi hstp hk]
            exact hcol'
          rw [hbop, hcol] at hbf
          exact Bool.noConfusion (Result.ok_injective hbf)
      · dsimp only at hbe hb2; omega
    · exact .inr (let ⟨mpin, hvLe, vle⟩ := hcarry (.inl hgc) m m' hm hm'
        let hrc := (rec_next (Reads.ofState σt.m) gcG ht hr hpc hsg hi hte (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) cB.1.1 hepB
          s0.2.2.2.2.2.1 s0.2.2.2.2.2.2.1 nxt
          (fun p hp => by
            have hp' : p ∈ st2.past.val := hp
            rw [hcs_fb, epa, rec1.2] at hp'
            exact (List.mem_append.mp hp').imp id fun h => by rw [List.mem_singleton.mp h]; exact hcl)
          (fun arS0 psS0 wS0 hs q hq => by
            obtain ⟨-, -, -, -, -, h⟩ := barrier_epochs (Reads.ofState σt.m) gcG ht hr hs hpc hsg hi hte
            obtain ⟨h1, -, h3⟩ := h q hq; rw [hepS]; exact ⟨h1, h3⟩) _ _ _ hs).2.2 q hq
        ⟨mpin, hvLe, vle, curPin_of_rec hrc hcp mpin hepB
          (BeamcProofs.CertCheck.YoungBelowHeap0.sameAlloc_of_step s0).1
          (BeamcProofs.CertCheck.YoungBelowHeap0.sameAlloc_of_step s0).2.1⟩)

/-- **A barrier that does not collect names nothing**: the record of moved values is the state's before it. -/
theorem barrier_stay {s : opt_verify.seg.Segment} {ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {step : U32} {results terms : Slice U32} {stp : opt_verify.seg.SymStep}
    {op : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (out : BeamcProofs.CertCheck.FinishBarrier.FinishOut s ar1 st step results terms ar2 st2)
    (hstp : s.steps.val[step.val]? = some stp) (hk : stp.kind = .Barrier op imm args ro)
    (hnc : certcheck_mach.barrier_collects op = ok false) :
    st2.moved = st.moved ∧ st2.past = st.past := by
  obtain ⟨stp', ws, c, arA, stA, stN, v, st3, hs, hg, hst2, -, wi, ⟨v1, -, rfl⟩, -⟩ := out
  obtain rfl : stp = stp' := Option.some.inj (hstp.symm.trans hs)
  obtain ⟨-, -, estA⟩ := BeamcProofs.CertCheck.BarResPin.barrierGc_nc hg
    fun op1 imm1 args1 roots1 k1 => by rw [hk] at k1; cases k1; exact hnc
  refine hst2.elim fun Tnk hTnk => ?_
  obtain ⟨ie, ve, -, -, estN⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hTnk.2
  obtain ⟨-, est3, -⟩ := wi
  have hm : st3.moved = st.moved := by
    refine (congrArg certcheck_mach.MState.moved est3).trans
      ((congrArg certcheck_mach.MState.moved estN).trans ?_)
    dsimp only
    exact congrArg certcheck_mach.MState.moved estA
  have hp : st3.past = st.past := by
    refine (congrArg certcheck_mach.MState.past est3).trans
      ((congrArg certcheck_mach.MState.past estN).trans ?_)
    dsimp only
    exact congrArg certcheck_mach.MState.past estA
  exact ⟨hm, hp⟩

set_option maxHeartbeats 1000000 in
/-- **`MovedCross` at a barrier that does not collect** (`B_ADD`, `B_SUB`): the epoch closes, and nothing is named.
Of the machine it asks only `al8`; what the call built is no value of the closed epoch. -/
theorem movedCross_ncbar (gcG : GcGrows) {X : CutCtx World} {eC eC' : Nat → BitVec 64} {pin : EntryPin}
    {c : Nat} {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
    {tr : List (Nat × Nat)} (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat}
    (hlt : i + 1 < tr.length) {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) (al : AliveIn y.1 psT y.2.1.epoch)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2) {stp : opt_verify.seg.SymStep} {op' : U32}
    {imm' : alloc.vec.Vec U64} {args' : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : X.segs.val[ci.val].steps.val[step.val]? = some stp) (hk : stp.kind = .Barrier op' imm' args' ro)
    (hnc : certcheck_mach.barrier_collects op' = ok false)
    (lk : X.LinkOk) (lf : X.LitFacts)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (hret : X.arch.heapReg ≠ X.arch.retReg) (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnoctx : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false) :
    MovedCross X eC eC' pin c cm ma pw W σs σt σt' pi ci ar0 w0 y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps' := by
  intro Zn vn npin vn2 Zn2 npin2 vo coh hzi mvi coh' held _ hcp hcarry
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have g2 := tgt_event_grow (barGrows gcG) hte
  have gy := iter_grow hi (good_of_event hte)
  have fa : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) g2 fa2
  have fy : Facts y.1 := BeamcProofs.CertCheck.Walk.facts_back' (a := (y.1, y.2.1)) (b := (ar, st)) gy fa
  obtain ⟨nny, -⟩ := BeamcProofs.CertCheck.NoNewValue.event_noNew (Reads.ofState (seen X W ci σt y).m) hA ct hlt ht
    hpc hsg hi hte
  have ss := BeamcProofs.CertCheck.CallMove.stop_sstep (Reads.ofState (seen X W ci σt y).m) hi
  have cs := stop_coh (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) hi fa nny coh
  obtain ⟨vals, ar1, res, terms, bp⟩ := BeamcProofs.CertCheck.EventBarrier.barParts_of hte
  obtain ⟨st1_fb, hfin_fb, cs_fb, hcs_fb⟩ := bp.2.2.2.1
  have same := barrier_stay (BeamcProofs.CertCheck.FinishBarrier.finish_barrier_spec hfin_fb
    (fun _ _ _ _ _ _ hg => BeamcProofs.CertCheck.BarrierSorted.barrierGc_sorted
      (Reads.ofState (seen X W ci σt y).m) hg cs.1.1)) hstp hk hnc
  have rec1 := (BeamcProofs.CertCheck.TagsWalk.step_facts ss.1).2
  have hep : st.epoch = y.2.1.epoch := ss.1.2.2.2.2.1
  have nxt : st2.epoch.val = y.2.1.epoch.val + 1 := by
    rw [hcs_fb]
    exact (show st1_fb.epoch.val = st.epoch.val + 1 from
      BeamcProofs.CertCheck.WalkEpoch.finishBarrier_epoch (Reads.ofState σt.m) hfin_fb).trans (by rw [hep])
  refine movedInv_close (y' := (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)) lk lf al coh fy
    (List.prefix_refl _) rfl (gy.1.trans g2.1) mvi
    (heapTop_seen (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt (Reads.ofState σt.m) gcG ht (.inl hr) fy) hzi hreg
      hret al8 hnoctx)
    nxt
    (rec_next (Reads.ofState σt.m) gcG ht hr hpc hsg hi hte (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) coh.1.1 rfl rfl rfl nxt (fun p hp => .inl ?_)
      fun arS0 psS0 wS0 hs q hq => ?_)
    (nw := []) (by show st2.moved.val = _; rw [hcs_fb, same.1, rec1.1, List.append_nil]) (fun _ _ _ hm => by cases hm) ?_
  · have hp : p ∈ st2.past.val := hp
    rw [hcs_fb, same.2, rec1.2] at hp
    exact hp
  · obtain ⟨-, -, -, -, -, h⟩ := barrier_epochs (Reads.ofState σt.m) gcG ht hr hs hpc hsg hi hte
    obtain ⟨h1, -, h3⟩ := h q hq
    rw [hep] at h1 h3
    exact ⟨h1, h3⟩
  · intro m m' hm hm' arS0 psS0 wS0 hs q hq
    have hncBar : BeamcProofs.CertCheck.MovedWords.isNcBar ps' st2.epoch.val := by
      have hnc' : certcheck_mach.barrier_collects op = ok false := by
        have hop : op' = op := BeamcProofs.CertCheck.CutEndLabel.barrierEv_op hi hstp hk
        rw [← hop]
        exact hnc
      cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec (Reads.ofState σt.m) hte with
      | same _ hnb _ _ => exact absurd rfl (hnb _ _ _ _)
      | lit _ _ _ _ hnb _ _ _ _ _ _ => exact absurd rfl (hnb _ _ _ _)
      | barrier _ _ _ _ _ _ _ _ hbars _ _ _ =>
        refine ⟨by omega, _, by rw [hbars]; exact List.mem_append_right _ (List.mem_singleton_self _), ?_, hnc'⟩
        dsimp only; omega
    exact .inr (let ⟨mpin, hvLe, vle⟩ := hcarry (.inr hncBar) m m' hm hm'
      let hrc := (rec_next (Reads.ofState σt.m) gcG ht hr hpc hsg hi hte (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) coh.1.1 rfl rfl rfl nxt
        (fun p hp => .inl (by have hp' : p ∈ st2.past.val := hp; rw [hcs_fb, same.2, rec1.2] at hp'; exact hp'))
        (fun arS0 psS0 wS0 hs q hq => by
          obtain ⟨-, -, -, -, -, h⟩ := barrier_epochs (Reads.ofState σt.m) gcG ht hr hs hpc hsg hi hte
          obtain ⟨h1, -, h3⟩ := h q hq; rw [hep] at h1 h3; exact ⟨h1, h3⟩) arS0 psS0 wS0 hs).2.2 q hq
      ⟨mpin, hvLe, vle, curPin_of_rec hrc hcp mpin rfl rfl rfl⟩)

end BeamcProofs.CertCheck.CutWalk
