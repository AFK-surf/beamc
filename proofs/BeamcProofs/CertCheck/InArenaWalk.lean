import BeamcProofs.CertCheck.SubstBound
import BeamcProofs.CertCheck.BarrierInArena
import BeamcProofs.CertCheck.BifCmpWalk
import BeamcProofs.CertCheck.CovIter
import BeamcProofs.CertCheck.StartNodes
import BeamcProofs.CertCheck.ApplySrcProjs

/-!
# The target walk's state is in its arena, and its heap register above the allocation base (LV)

`heapReg_tgtAt`: at every state of an accepted path's target walk whose arena has `Facts`, every node the state names
is in the arena (`InArena`: STATE-IN-ARENA, EVENT-REST), the heap register lies at an offset `0 ≤ k ≤ room`, `8 ∣ k`,
from the epoch's allocation base (`HeapRegFrom`), and its name is the ABI's (END-WORDS). Induction on the walk: an
iteration substitutes, applies writes (`SubstBound.applyWrites_inArena`), collects (`applyGc_inArena`) or opens an
epoch; a barrier is `BarrierInArena.inArena_event`; every other event keeps the state; the preamble names leaves and
closed expressions (`StartNodes`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.InArenaWalk

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.SubstBound
open BeamcProofs.CertCheck.HomesSp (HomesInv homesInv_gc homesStable_of_inv)
open BeamcProofs.CertCheck.YoungBelowHeap0
open BeamcProofs.CertCheck.CovIter (sstep_resolveAll sstep_resolveEnd)
open BeamcProofs.CertCheck.FinishBarrier (new_epoch_eq)
open BeamcProofs.CertCheck.Walk (InArena Facts Grow facts_back' iter_grows_v applyWrites_grows)
open BeamcProofs.CertCheck.CutWalk

/-- An iteration that stops on a `Bad` is excluded. -/
local macro "no_bad " h:ident n:ident : tactic =>
  `(tactic| (have e := Result.ok_injective $h:ident
             simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
             exact absurd e.2.2.2.1.symm ($n:ident e.2.2.2.2.symm _)))

set_option maxHeartbeats 1000000 in
/-- **An accepted collection leaves the state in its arena.** -/
theorem applyGc_inArena (R : Reads) {ar arF : Arena} {st stF : MState} {roots kept : Slice opt_verify.seg.Loc}
    {room : U32} {en : Bool} (h : certcheck_mach.apply_gc ar st roots kept room en = ok (true, arF, stF))
    (ia : InArena (ar, st)) {arH : Arena} (hom : HomesInv arH (ar, st)) (no : arF.overflow = false)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    InArena (arF, stF) := by
  obtain ⟨saved, ar1, st1, ar2, st2, out⟩ :=
    BeamcProofs.CertCheck.ApplyGcSpec.apply_gc_spec (lits := ⟨alloc.vec.Vec.new _⟩) R h
  obtain ⟨h1, -⟩ := homesInv_gc out hom
  obtain ⟨sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, ⟨-, cov⟩, -, rfl, ⟨-, recd⟩, ch, hep1, -, hcar, g12, hlen, hreg, -, hT, -, hC, -, -,
    fin⟩ := out
  have hMv1 : ∀ m ∈ st1.moved.val, m.1.val ≤ st1.epoch.val := by
    intro m hm
    rw [ch.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hm
    rw [hep1]; exact hMv m hm
  have no2 : ar2.overflow = false := by
    rcases fin with ⟨rfl, -⟩ | ⟨-, -, i6, st4, hg, -, -⟩
    · exact no
    · cases ho : ar2.overflow
      · rfl
      · have := (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1.1.2 ho
        rw [no] at this; cases this
  have no1 : ar1.overflow = false := BeamcProofs.CertCheck.WalkGcStep.no_back g12.2.1 no2
  have b1 : Below (ar1, st1) :=
    (cov (fun _ => True) (fun _ => ia.1) (fun _ _ _ _ _ _ _ _ _ _ => trivial)).1 no1
  have ia1 : InArena (ar1, st1) := ⟨b1, BeamcProofs.CertCheck.Walk.belowM_mono ch.1 ia.2.1,
    BeamcProofs.CertCheck.Walk.regionBelow_mono ch.1 ia.2.2⟩
  have ia2_0 := BeamcProofs.CertCheck.WalkGcStep.inArena_gcState_held (ep := ep) (er := er) (G := G) (Z := Z) (Mv := Mv) (Pa := Pa) (C := C) ia1
    (homesStable_of_inv h1 no1) no2 hcar g12 hlen hreg (fun e he => by
      rcases hT e he with h0 | ⟨ep', w, tag, sz, hep', hm, -⟩
      · exact .inl h0
      · exact .inr (BeamcProofs.CertCheck.WalkGcStep.moved_held_of_upTo recd hMv1 hep' hm))
    (fun b hb => (hC b hb).1)
  have ia2 : InArena (ar2, BeamcProofs.CertCheck.ApplyGcSpec.gcState st1 v carry ep er T G Z Mv Pa C) :=
    ⟨ia2_0.1, ia2_0.2.1, ia2_0.2.2.1, ia2_0.2.2.2⟩
  rcases fin with ⟨rfl, rfl⟩ | ⟨-, -, i6, st4, hg, hold, rfl⟩
  · exact ia2
  · have ia4 := inArena_sstep (BeamcProofs.CertCheck.WalkGcStep.sstep_regGet hg) no ia2
    exact ⟨ia4.1, ia4.2.1, fun _ => ia4.1.2.1 _ _ hold, ia4.2.2.2⟩

set_option maxHeartbeats 3000000 in
/-- **One walk iteration keeps `InArena`.** -/
theorem iter_inArena (R : BeamcProofs.SsaSym.W.Reads) (s : opt_verify.seg.Segment)
    (choices : Slice U32) {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp) (ia : InArena (ar, st))
    {arH : Arena} (hom : HomesInv arH (ar, st)) (fa : Facts ar')
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) : InArena (ar', st') := by
  have no' : ar'.overflow = false := fa.2.2.1
  have noOf : ∀ {a : Arena}, (a.overflow = true → ar'.overflow = true) → a.overflow = false := by
    intro a hg
    cases ho : a.overflow
    · rfl
    · rw [hg ho] at no'; cases no'
  have viaStep : ∀ {a : Arena} {t : MState}, SStep (ar, st) (a, t) → a = ar' → t = st' →
      InArena (ar', st') := by
    intro a t hs ea et
    subst ea et
    exact inArena_sstep hs no' ia
  by_cases hgc : ∃ k ro ke rm, stp.kind = .Gc k ro ke rm
  · obtain ⟨k, ro, ke, rm, hk⟩ := hgc
    exact applyGc_inArena R
      (BeamcProofs.CertCheck.WalkGcStep.iter_applyGc s choices stp h hstp nobad hk) ia hom no' hMv
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · no_bad h nobad
  split at h
  · no_bad h nobad
  obtain ⟨stp', hidx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hstp
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est] at h
  have viaWrites : ∀ {ws : Slice SegWrite}, certcheck_mach.apply_writes ar st ws = ok (true, ar', st') →
      InArena (ar', st') := fun hw => applyWrites_inArena R ia no' fa.1 hw
  split at h
  case h_1 hk =>
    -- Float
    split at h
    · split at h
      · no_bad h nobad
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · no_bad h nobad
      obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨p, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if p = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · no_bad h nobad
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨e1, e2, -, -, -⟩ := e
        exact viaStep (substS R hs).1 e1 e2
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
        split at h
        · try simp only [h81, ↓reduceIte] at h
          have e := Result.ok_injective h
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -, -, -⟩ := e
          obtain rfl : b = true := by assumption
          have s1 := (substS R hs).1
          exact applyWrites_inArena R (inArena_sstep s1 (noOf fun ho => (applyWrites_grows R hw).2 ho) ia)
            no' fa.1 hw
        · no_bad h nobad
    · obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        obtain rfl : b = true := by assumption
        exact viaWrites hw
      · no_bad h nobad
  case h_2 hk =>
    -- Stutter
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      obtain rfl : b = true := by assumption
      exact viaWrites hw
    · no_bad h nobad
  case h_3 op imm args hk =>
    -- Barrier
    -- BIFCMP-ROW-TRUSTED (a): the boundary is read from the runtime row (`BarrierRow`)
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · -- `B_BIFCMP`: the writes, then `new_epoch`
      obtain ⟨⟨a, ar0, st0⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨hb, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · no_bad h nobad
      -- CMP-OPERANDS: both operands are terms
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      swap
      · no_bad h nobad
      obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · obtain ⟨carry, hcar, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨st2, hne, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨st4, hne4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        obtain rfl : b = true := by assumption
        obtain ⟨ie, ve, -, -, rfl⟩ := new_epoch_eq hne4
        have ia0 := inArena_sstep (sstep_resolveAll R hr) (noOf fun ho => (applyWrites_grows R hw).2 ho) ia
        have ia1 := applyWrites_inArena R ia0 no' fa.1 hw
        obtain ⟨Tnk, hTnk, hst2_eq⟩ := BeamcProofs.CertCheck.FinishBarrier.name_known_shape hne
        have hst2_trm : ∀ t ∈ Tnk.val, t.val < ar1.nodes.val.length := fun t ht => by
          rcases hTnk t ht with ht' | ⟨e, he, rfl⟩ | ⟨c, hc, rfl⟩
          · exact ia1.2.2.2.1 t ht'
          · exact ia1.1.2.1 _ _ ⟨e, he, rfl, rfl⟩
          · exact (ia1.2.1 c hc).2
        rw [hst2_eq]
        refine ⟨⟨ia1.1.1, ia1.1.2.1, .inl rfl⟩, fun e he => ?_, fun h0 => ?_, hst2_trm, ia1.2.2.2.2⟩
        · obtain ⟨k, hk, rfl, -⟩ := BeamcProofs.CertCheck.BifCmpWalk.frameCarry_spec hcar e he
          exact ia1.2.1 _ (List.getElem_mem hk)
        · exact absurd (show (0#i64 : I64) > 0#i64 from h0) (by decide)
      · no_bad h nobad
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · no_bad h nobad
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · no_bad h nobad
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2, -, -, -⟩ := e
    exact viaStep (sstep_resolveAll R hr) e1 e2
  case h_4 k ro ke rm hk =>
    exact (hgc ⟨k, ro, ke, rm, by first | exact hk | simpa using hk⟩).elim
  case h_5 cond th el hk =>
    -- Branch
    split at h
    · no_bad h nobad
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · no_bad h nobad
    obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨cc, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if cc = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · no_bad h nobad
    obtain ⟨⟨ar2, st2⟩, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have fin : ar' = ar2 ∧ st' = st2 := by
      by_cases h80 : i8 = 0#u32 <;> simp only [h80, ↓reduceIte] at h <;>
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact ⟨e.1.symm, e.2.1.symm⟩
    obtain ⟨rfl, rfl⟩ := fin
    obtain ⟨e21, t, z, tm, crb, rfl, g⟩ := BeamcProofs.CertCheck.Walk.branchFacts_shape hb
    subst e21
    have ia1 := inArena_sstep (substS R hs).1 no' ia
    exact ⟨ia1.1, ia1.2.1, ia1.2.2.1, g.below ia1.2.2.2.1, ia1.2.2.2.2⟩
  case h_6 hk =>
    -- Join
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      obtain rfl : b = true := by assumption
      exact viaWrites hw
    · no_bad h nobad
  case h_7 hk =>
    -- End
    obtain ⟨o, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · no_bad h nobad
    obtain ⟨⟨o1, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (match o1 with | none => _ | some r => _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · no_bad h nobad
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · no_bad h nobad
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2, -, -, -⟩ := e
    exact viaStep (sstep_resolveEnd R hr) e1 e2

/-- What the walk keeps: the state in its arena, the heap register from the allocation base, its name. -/
def Kept (hr : U32) (ar : Arena) (st : MState) : Prop :=
  InArena (ar, st) ∧ HeapRegFrom ar st ∧ st.heap_reg = hr

/-- **An accepted event keeps it** (a barrier opens an epoch without a room; every other event keeps the state). -/
theorem tgt_event_kept (R : Reads) {ar ar2 : Arena} {seg : opt_verify.seg.Segment} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {hr : U32}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev = ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (k : Kept hr ar st) {arH : Arena} (hom : HomesInv arH (ar, st)) (rv : BeamcProofs.CertCheck.ResVal.ResVal ps ar)
    (no : ar2.overflow = false) (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (hpwIn : ∀ q ∈ ps.src_proj_words.val, q.2.val < ar.nodes.val.length) :
    Kept hr ar2 st2 ∧ ∀ q ∈ ps1.src_proj_words.val, q.2.val < ar2.nodes.val.length := by
  cases ev with
  | Barrier step op imm args =>
    obtain ⟨_, _, _, _, arB, stB, psMid, psAsp, ⟨-, -, -, ⟨st1, hf, cs, rfl⟩, -⟩, -, hasp⟩ :=
      BeamcProofs.CertCheck.EventBarrier.barParts_of h
    obtain ⟨hpreB2, -, ⟨_, _, _, hst2A⟩, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
    obtain ⟨h1, h2⟩ := finishBarrier_heapRegFrom R hf
    obtain ⟨sia, hpw2⟩ := BeamcProofs.CertCheck.BarrierInArena.inArena_event_pw R h k.1 hom rv no hMv hpwIn
    refine ⟨⟨sia, ?_, ?_⟩, hpw2⟩
    · refine ⟨by rw [hst2A]; exact h1.1, by rw [hst2A]; exact h1.2.1, fun hne hpos hhr => ?_⟩
      have hne' : st1.heap0 ≠ ssa_sym.sym.NONE := by simpa [hst2A] using hne
      have hpos' : st1.room > 0#i64 := by simpa [hst2A] using hpos
      have hhr' : st1.heap_reg ≠ ssa_sym.sym.NONE := by simpa [hst2A] using hhr
      obtain ⟨⟨y, hy⟩, hall⟩ := h1.2.2 hne' hpos' hhr'
      refine ⟨⟨y, by simpa [RegHolds, hst2A] using hy⟩, fun x hx => ?_⟩
      have hx' : RegHolds st1 st1.heap_reg.val x.val := by
        simpa [RegHolds, hst2A] using hx
      rcases hall x hx' with heq | ⟨k0, hbo, hk0, hk1, hk2⟩
      · exact .inl (by rw [hst2A]; exact heq)
      · exact .inr ⟨k0, by rw [hst2A]; exact BeamcProofs.CertCheck.YoungBelowHeap0.base_off_prefix hpreB2 hbo, hk0, by rw [hst2A]; exact hk1, hk2⟩
    · rw [hst2A]; exact h2.trans k.2.2
  | Branch step cond taken =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    peel_bind h as l
    peel_bind h as v
    ok_inj h; obtain ⟨-, rfl, rfl, rfl, -⟩ := h; exact ⟨k, hpwIn⟩
  | Fails step fails failed =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    peel_bind h as l
    peel_bind h as v
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
      (ok_inj h; obtain ⟨-, rfl, rfl, rfl, -⟩ := h; exact ⟨k, hpwIn⟩)
  | Gc _ =>
    unfold certcheck_mach.path_check.tgt_event at h
    try simp only at h
    peel_bind h as ep
    peel_bind h as L
    peel_bind h as v1
    peel_bind h as l
    peel_bind h as b
    peel_bind h as v
    peel_bind h as prev
    peel_bind h as now
    peel_bind h as v3
    ok_inj h; obtain ⟨-, rfl, rfl, rfl, -⟩ := h; exact ⟨k, hpwIn⟩
  | End _ e =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h; ok_inj h; obtain ⟨-, rfl, rfl, rfl, -⟩ := h; exact ⟨k, hpwIn⟩
  | Bad x =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h; ok_inj h; obtain ⟨-, rfl, rfl, rfl, -⟩ := h; exact ⟨k, hpwIn⟩

/-- **Along the target walk.** -/
theorem kept_run (R : Reads) (gcG : GcGrows) {s : opt_verify.seg.Segment} {choices : Slice U32} {x0 : WState}
    {ps0 : certcheck_mach.path_check.P} {n : Nat} {y : WState} {ps : certcheck_mach.path_check.P} {hr : U32}
    (h : WalkRun s choices x0 ps0 n y ps)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID) (fa : Facts y.1)
    {arH : Arena} (hom : HomesInv arH (x0.1, x0.2.1)) (rv : BeamcProofs.CertCheck.ResVal.ResVal ps0 x0.1)
    (h0 : Kept hr x0.1 x0.2.1) (hup0 : BeamcProofs.CertCheck.MovedRec.UpTo x0.2.1)
    (hpw0 : ∀ q ∈ ps0.src_proj_words.val, q.2.val < x0.1.nodes.val.length) :
    Kept hr y.1 y.2.1 ∧ ∀ q ∈ ps.src_proj_words.val, q.2.val < y.1.nodes.val.length := by
  have hup_of : ∀ {m : Nat} {z : WState} {ps' : certcheck_mach.path_check.P},
      WalkRun s choices x0 ps0 m z ps' →
      (z.2.2.2.2 = true ∨ ∀ k, z.2.2.2.1 = .Bad k → k = opt_verify.VALID) →
      BeamcProofs.CertCheck.MovedRec.UpTo z.2.1 := fun hw hz =>
    (BeamcProofs.CertCheck.MovedRec.run_later R (BeamcProofs.CertCheck.WalkRecord.rtg_of_walkRun hw) hz).2 hup0
  induction h with
  | refl => exact ⟨h0, hpw0⟩
  | @iter n y z ps hw hi ih =>
    have hrun := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    have homY := BeamcProofs.CertCheck.HomesWalk.homesInv_run R gcG hw (.inl hrun) hom
    have hMvY := (hup_of hw (.inl hrun)).1
    rcases y with ⟨ar, st, cur, ev, run⟩
    rcases z with ⟨ar', st', cur', ev', run'⟩
    have hrt : run = true := hrun
    subst hrt
    unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
    rcases hs : s.steps.val[cur.step.val]? with _ | stp
    · obtain ⟨rfl, rfl⟩ := iter_nostep hi hs
      exact ih (.inl rfl) fa
    · have hv : run' = false → ∀ k, ev' = certcheck_mach.Ev.Bad k → k = opt_verify.VALID := by
        intro hf k hk
        rcases hy with hy | hy
        · simp only at hy; rw [hy] at hf; cases hf
        · exact hy k hk
      have g : Grow (ar, st) (ar', st') := iter_grows_v R s choices stp hi hs hv
        (fun roots kept room en arF stF hg => gcG.1 _ _ _ _ roots kept room en hg)
      have nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k := by
        intro hf k hk
        subst hk
        exact BeamcProofs.CertCheck.CutEndLabel.body_bad hi hf (hv hf k rfl)
      obtain ⟨⟨ia, hH, hn⟩, hpwY⟩ := ih (.inl rfl) (facts_back' g fa)
      have ia' := iter_inArena R s choices stp hi hs ia homY fa nobad hMvY
      obtain ⟨hH', hn'⟩ := iter_heapRegFrom R s choices stp hi hs ia.1 fa ia'.1.1 nobad hH
      exact ⟨⟨ia', hH', hn'.trans hn⟩, fun q hq => lt_of_lt_of_le (hpwY q hq) g.1.length_le⟩
  | @event n ar st cur ev ps ar2 st2 ps1 cur2 hw ht ih =>
    have hb : ∀ k, ev = .Bad k → k = opt_verify.VALID := by
      intro k hk
      subst hk
      unfold certcheck_mach.path_check.tgt_event at ht
      simp only at ht
      ok_inj ht
      first | exact ht.1.1 | exact ht.1
    have g := tgt_event_grow (barGrows gcG) ht
    obtain ⟨hk, hpw⟩ := ih (.inr hb) (facts_back' g fa)
    exact tgt_event_kept R ht hk
      (BeamcProofs.CertCheck.HomesWalk.homesInv_run R gcG hw (.inr hb) hom)
      (BeamcProofs.CertCheck.ResVal.resVal_run R gcG hw (.inr hb) rv) fa.2.2.1 (hup_of hw (.inr hb)).1 hpw

/-! ## The walk's start -/

open BeamcProofs.CertCheck.RegFile (Sorted reg_get_spec) in
/-- The preamble's state: sorted registers, no allocation base, no room, the ABI's heap register. -/
theorem startRun_fields {f : BeamcCore.Opt.ssa.SsaFunction} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi} {bifs : Slice (U32 × U32 × Usize)} {c : Nat}
    {ar0 : Arena} {work work1 : U64} {ar : Arena} {st : MState} {env : alloc.vec.Vec U32}
    {rd : alloc.vec.Vec Bool} {lits : certcheck_word.Lits}
    (h : StartRun f cert abi bifs c ar0 work work1 ar st env rd lits) :
    Sorted st.regs.val ∧ st.heap0 = ssa_sym.sym.NONE ∧ st.room = 0#i64 ∧ st.heap_reg = abi.heap_reg := by
  obtain ⟨hkc, hic, st0, st1, st2, ar1, ar2, ar3, vub, homes, v11, v14, l0, bf,
    hnew, -, -, ⟨alive0, arA, -, _, -, hloop⟩, hheap, -, hst, -⟩ := h
  unfold certcheck_mach.MState.new at hnew
  obtain rfl := Result.ok_injective hnew
  obtain ⟨-, frm, nm⟩ := BeamcProofs.CertCheck.StartNodes.path_loop0_named (by
    refine ⟨by simp [Sorted, alloc.vec.Vec.new], fun r x hx => ?_, fun t ht => ?_, fun e he => ?_⟩
    · obtain ⟨e, he, -⟩ := hx; simp [alloc.vec.Vec.new] at he
    · simp [alloc.vec.Vec.new] at ht
    · simp [alloc.vec.Vec.new] at he) hloop
  dsimp only at frm nm
  have heap : Sorted st2.regs.val ∧ ∃ rg, st2 = { st1 with
      mem_facts := alloc.vec.Vec.len st1.mem, regs := rg } := by
    split at hheap
    · obtain ⟨⟨x, a, s⟩, hg, hheap⟩ := (bind_eq_ok _ _ _).mp hheap
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hheap)
      obtain ⟨srt, hc⟩ := reg_get_spec (st := { st1 with mem_facts := alloc.vec.Vec.len st1.mem }) nm.1 hg
      rcases hc with ⟨rfl, rfl, -⟩ | ⟨-, -, frm2, -⟩
      · exact ⟨nm.1, _, rfl⟩
      · exact ⟨srt, _, frm2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hheap)
      exact ⟨nm.1, _, rfl⟩
  obtain ⟨srt, rg, e2⟩ := heap
  subst hst
  refine ⟨srt, ?_, ?_, ?_⟩
  · show st2.heap0 = _
    rw [e2]; dsimp only; rw [frm]
  · show st2.room = _
    rw [e2]; dsimp only; rw [frm]
  · show st2.heap_reg = _
    rw [e2]; dsimp only; rw [frm]

/-- **The preamble's state** has it, in every later arena without overflow. -/
theorem startRun_kept {f : BeamcCore.Opt.ssa.SsaFunction} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi} {bifs : Slice (U32 × U32 × Usize)} {c : Nat}
    {ar0 : Arena} {work work1 : U64} {ar : Arena} {st : MState} {env : alloc.vec.Vec U32}
    {rd : alloc.vec.Vec Bool} {lits : certcheck_word.Lits}
    (h : StartRun f cert abi bifs c ar0 work work1 ar st env rd lits) {T : Arena}
    (g : BeamcProofs.CertCheck.AddSound.Grows ar T) (no : T.overflow = false) : Kept abi.heap_reg T st := by
  obtain ⟨srt, h0, hr, hn⟩ := startRun_fields h
  have sh := BeamcProofs.CertCheck.StartNodes.startShape_of_startRun h g no
  have lt : ∀ x, BeamcProofs.CertCheck.LiveWalk.StateNodeF st x → x < T.nodes.val.length := by
    intro x hx
    have ex : ∃ w, (wArena T)[x]? = some w := by
      rcases sh.named x hx with ⟨w, hw, -⟩ | hs
      · exact ⟨w, hw⟩
      · obtain ⟨w, hw, -⟩ := hs x .refl
        exact ⟨w, hw⟩
    obtain ⟨w, hw⟩ := ex
    have := (List.getElem?_eq_some_iff.mp hw).1
    simpa only [wArena, List.length_map] using this
  refine ⟨⟨⟨srt, fun r x hx => ?_, .inl sh.flags⟩, fun e he => ⟨?_, ?_⟩, fun hr' => ?_,
    fun t ht => ?_, fun b hb => ?_⟩,
    heapRegFrom_empty h0 hr, hn⟩
  · obtain ⟨e, he, -, rfl⟩ := hx
    exact lt _ (.inl (.inl ⟨e, he, rfl⟩))
  · exact lt _ (.inl (.inr (.inl ⟨e, he, .inl rfl⟩)))
  · exact lt _ (.inl (.inr (.inl ⟨e, he, .inr rfl⟩)))
  · have h1 : st.room > 0#i64 := hr'
    rw [hr] at h1
    exact absurd h1 (by decide)
  · exact lt _ (.inl (.inr (.inr (.inr (.inr ⟨t, ht, rfl⟩)))))
  · rw [sh.ctx_slots] at hb; cases hb

/-! ## On an accepted path -/

variable {World : Type}

/-- **At every state of an accepted path's target walk** whose arena has `Facts`: the state is in its arena, the heap
register lies above the epoch's allocation base, its name is the ABI's, and `src_proj_words` are in bounds. -/
theorem kept_pwIn_tgtAt (R : Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Usize} {ar0 : Arena} {w0 : U64}
    {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID) (fa : Facts y.1) :
    Kept X.abi.heap_reg y.1 y.2.1 ∧ ∀ q ∈ psT.src_proj_words.val, q.2.val < y.1.nodes.val.length := by
  unfold TgtAt at ht
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, hsr, -, hpr, htr, hsm, hbf, hsp, hasp, hw⟩ := ht
  have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
  unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf
  obtain ⟨homes, ar1, hch, hh⟩ := BeamcProofs.CertCheck.HomesStart.startRun_homes hsr
  have g13 := BeamcProofs.CertCheck.StartGrows.startGrows X ci.val ar0 w0 w1 ar3 st env rd lits hsr homes ar1 hch
  have g34 := paired_results_grow hpr
  obtain ⟨p4s, o4s, ⟨_, _, _, hst2s⟩, ⟨ws0, hps0⟩⟩ := apply_src_projs_fields hasp
  have g4s : BeamcProofs.CertCheck.AddSound.Grows ar4 ar4s := ⟨p4s, o4s⟩
  have h4 : HomesInv ar1 (ar4s, st2s) :=
    ⟨by rw [hst2s, hmf]; exact (BeamcProofs.CertCheck.HomesSp.homesInv_start hch hh).1,
      BeamcProofs.CertCheck.AddReach.grows_trans' g13 (BeamcProofs.CertCheck.AddReach.grows_trans' g34 g4s)⟩
  have g := walkRun_grow R gcG (barGrows gcG) hw hy
  have nov4s : ar4s.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g fa.2.2.1
  have nov : ar4.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g4s nov4s
  have h0 : BeamcProofs.CertCheck.ResVal.ResVal ps0 ar4s := by
    intro e he v hv
    rw [hps0] at he
    rcases BeamcProofs.CertCheck.PendFreeStart.resVal_start
      (ps := startP env rd lits bf br tr al) rfl hpr nov e he v hv with ⟨k, hk⟩ | ⟨j, hj⟩
    · exact .inl ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? p4s hk⟩
    · exact .inr ⟨j, BeamcProofs.CertCheck.AddSound.prefix_getElem? p4s hj⟩
  obtain ⟨h1, h2, h3⟩ := startRun_kept hsr g34 nov
  have htts := BeamcProofs.CertCheck.ApplySrcProjs.apply_src_projs_tts hasp nov4s
    (by rw [hmf]; exact h1.2.2.2.1) (by intro q hq; simp [startP] at hq)
  exact kept_run R gcG hw hy fa h4 h0 (by
    have h1s : InArena (ar4s, st2s) := by
      rw [hst2s]
      exact ⟨⟨by rw [hmf]; exact h1.1.1, fun r x hx => by rw [hmf] at hx; exact lt_of_lt_of_le (h1.1.2.1 r x hx) p4s.length_le,
          by rw [hmf]; exact h1.1.2.2.imp id fun h' => lt_of_lt_of_le h' p4s.length_le⟩,
        fun e he => by rw [hmf] at he; exact ⟨lt_of_lt_of_le (h1.2.1 e he).1 p4s.length_le, lt_of_lt_of_le (h1.2.1 e he).2 p4s.length_le⟩,
        fun hr => by rw [hmf] at hr ⊢; exact lt_of_lt_of_le (h1.2.2.1 hr) p4s.length_le,
        fun t ht => htts.1 t (by rwa [hst2s]),
        fun b hb => by rw [hmf] at hb; exact lt_of_lt_of_le (h1.2.2.2.2 b hb) p4s.length_le⟩
    have h2s : HeapRegFrom ar4s st2s := by
      rw [hst2s]
      exact ⟨by rw [hmf]; exact h2.1, by rw [hmf]; exact h2.2.1, fun h0 hr hreg => by
        rw [hmf] at h0 hr hreg ⊢
        exact ⟨(h2.2.2 h0 hr hreg).1, fun x hx =>
          ((h2.2.2 h0 hr hreg).2 x hx).imp id fun ⟨kk, hb, h1', h2', h3'⟩ =>
            ⟨kk, BeamcProofs.CertCheck.YoungBelowHeap0.base_off_prefix p4s hb, h1', h2', h3'⟩⟩⟩
    refine ⟨h1s, h2s, by rw [hst2s, hmf]; exact h3⟩)
    (by
      obtain ⟨-, hm0, hp0⟩ := BeamcProofs.CertCheck.TagsWalk.startRun_facts hsr
      exact ⟨by rw [hst2s, hmf, hm0]; simp, by rw [hst2s, hmf, hp0]; simp⟩)
    htts.2.2.1

theorem heapReg_tgtAt (R : Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Usize} {ar0 : Arena} {w0 : U64}
    {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID) (fa : Facts y.1) :
    Kept X.abi.heap_reg y.1 y.2.1 :=
  (kept_pwIn_tgtAt R gcG ht hy fa).1

/-- **… and at the path's end** (the iteration that reads the segment's end; the consumer is `CutWalk.end_val`). -/
theorem heapReg_end (R : Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Usize} {ar0 : Arena} {w0 : U64}
    {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) {ar : Arena} {st : MState} {cur : certcheck_mach.Cursor} {stp : U32}
    {e : opt_verify.seg.SegEnd}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp e, false))
    (fa : Facts ar) : Kept X.abi.heap_reg ar st := by
  have hz : TgtAt X pi ci ar0 w0 (i + 1) (ar, st, cur, .End stp e, false) psT lits := by
    unfold TgtAt at ht ⊢
    obtain ⟨h1, h2, h3, w1, ar3, st0, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, a, b, c, d, m, f, g, h, hw⟩ := ht
    exact ⟨h1, h2, h3, w1, ar3, st0, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, a, b, c, d, m, f, g, h, .iter hw hi⟩
  exact heapReg_tgtAt R gcG hz (.inr fun _ h => by cases h) fa

end BeamcProofs.CertCheck.InArenaWalk
