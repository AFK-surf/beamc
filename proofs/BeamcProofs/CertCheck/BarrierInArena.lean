import BeamcProofs.CertCheck.PendBarrier
import BeamcProofs.CertCheck.WalkGcStep

/-!
# After a barrier the state is in its arena (SRC-MOVE's `InArena`; LV)

`inArena_event`: an accepted `Barrier` event leaves `InArena`, from `InArena` at the event and the paired results being
nodes (`ResVal`). The collection keeps old nodes or takes new ones (`bnd_boundary`, as `inArena_gcState` does at a `Gc`
step); the writes put results and new `Fresh` nodes (`loop2_lt`: `WritesInv` has no upper bound for these); the new epoch
has no room. `open_barrier'` is `PendBarrier.open_barrier` without the premise.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BarrierInArena

open BeamcCore.CertCheck
open BeamcCore.CertCheck.opt_verify.seg (Loc)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Collect (Stable)
open BeamcProofs.CertCheck.RegFile (Sorted reg_set_spec)
open BeamcProofs.CertCheck.LiveWalk
open BeamcProofs.CertCheck.AddSound (Grows)
open BeamcProofs.CertCheck.SubstState (Below)
open BeamcProofs.CertCheck.HomesSp (HomesInv)
open BeamcProofs.CertCheck.ApplyGcSpec (BoundaryOut)
open BeamcProofs.CertCheck.FinishBarrierRun (FinishRun)
open BeamcProofs.CertCheck.PendPin (Pend PendFree)
open BeamcProofs.CertCheck.ResVal (ResVal)
open BeamcProofs.CertCheck.Walk (InArena AliveIn)
open BeamcProofs.CertCheck.CutWalk

/-- Every node these tables name is below `n`. -/
structure Bnd (n : Nat) (regs : List (U32 × U32)) (mem : List (U32 × U8 × U32)) (terms : List U32) : Prop where
  reg : ∀ e ∈ regs, e.2.val < n
  mem : ∀ e ∈ mem, e.1.val < n ∧ e.2.2.val < n
  trm : ∀ t ∈ terms, t.val < n

variable {R : Reads} {lits : certcheck_word.Lits}

set_option maxHeartbeats 1000000 in
/-- **The tables after a collecting boundary** name nodes of its arena. -/
theorem bnd_boundary {ar ar1 ar2 : Arena} {st st1 st2 : MState} {roots saved : Slice Loc}
    {en : Bool} {carry : alloc.vec.Vec (U32 × U8 × U32)}
    (out : BoundaryOut R lits ar st roots saved en carry true ar1 st1 ar2 st2) (ia : InArena (ar, st))
    {arH : Arena} (hom : HomesInv arH (ar, st)) (no : ar2.overflow = false)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    Bnd ar2.nodes.val.length st2.regs.val carry.val st2.terms.val := by
  obtain ⟨v, T, G, Z, Mv, Pa, C, rfl, ⟨-, recd⟩, ch, hep1, -, hcar0, g12, hlen, hreg, hG, hT, -, -, cov, -⟩ := out
  have hMv1 : ∀ m ∈ st1.moved.val, m.1.val ≤ st1.epoch.val := by
    intro m hm
    rw [ch.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hm
    rw [hep1]; exact hMv m hm
  have hcar := hcar0 rfl
  have no1 : ar1.overflow = false := ovf_of_grows ⟨g12.1, g12.2.1⟩ no
  have b1 : Below (ar1, st1) :=
    (cov (fun _ => True) (fun _ => ia.1) (fun _ _ _ _ _ _ _ _ _ _ => trivial)).1 no1
  have rb := BeamcProofs.CertCheck.Walk.regionBelow_mono ch.1 ia.2.2
  have homes := BeamcProofs.CertCheck.HomesSp.homesStable_of_inv
    (BeamcProofs.CertCheck.HomesSp.homesInv_step ch.1 hom) no1
  have hl := g12.1.length_le
  have inA : ∀ {A : WArena} {ep x : Nat} {ub : Nat → Bool}, Stable A ep ub x → x < A.length := fun hs => by
    obtain ⟨w, hw, -, -, -, -⟩ := hs _ .refl
    exact (List.getElem?_eq_some_iff.mp hw).1
  have inW : ∀ {x : Nat} {w : WNode}, (wArena ar1)[x]? = some w → x < ar2.nodes.val.length := by
    intro x w hw
    have := (List.getElem?_eq_some_iff.mp hw).1
    simp only [wArena, List.length_map] at this
    omega
  have hmem_bnd : ∀ e ∈ carry.val, e.1.val < ar2.nodes.val.length ∧ e.2.2.val < ar2.nodes.val.length := by
    intro e he
    rcases hcar e he with ⟨ha, -, -, -, -, -, w, hw, -⟩ | ⟨-, -, ⟨r, hr, hne, hn⟩, -⟩ | ⟨-, -, -, -, hst, -, -, hvs⟩ | ⟨-, ha, -, -, hfr⟩
    · have a1 := inA ha.1
      simp only [wArena, List.length_map] at a1
      exact ⟨by omega, inW hw⟩
    · obtain ⟨r', hm⟩ := BeamcProofs.CertCheck.ApplyGc.csr_home_slot_mem hr hne
      have a1 := inA (homes r' e.1 hm)
      simp only [wArena, List.length_map] at a1
      exact ⟨by omega, inW (hn no1)⟩
    · have a1 := inA hst
      simp only [wArena, List.length_map] at a1
      have a2 : e.2.2.val < ar2.nodes.val.length := by
        rcases hvs no1 with ⟨hv, -⟩ | ⟨hsv, -⟩
        · cases hw : (wArena ar1)[e.2.2.val]? with
          | none => simp [hw] at hv
          | some w => exact inW hw
        · have := inA hsv; simp only [wArena, List.length_map] at this; omega
      exact ⟨by omega, a2⟩
    · have a1 := inA ha.1
      simp only [wArena, List.length_map] at a1
      exact ⟨by omega, (hfr no).2.1⟩
  refine ⟨fun e he => ?_, hmem_bnd, fun t ht => ?_⟩
  · obtain ⟨e0, he0, -, hok⟩ := BeamcProofs.CertCheck.WalkGcStep.regOK_of_mem hlen hreg he
    rcases hok with ⟨eq, -⟩ | hf
    · rw [eq]
      exact lt_of_lt_of_le (b1.2.1 _ _ ⟨e0, he0, rfl, rfl⟩) hl
    · obtain ⟨-, k, hk⟩ := hf no
      exact (List.getElem?_eq_some_iff.mp hk).1
  · rcases hT t ht with ⟨ht0, -⟩ | ⟨ep', w, tag, sz, hep', hm, -⟩
    · exact lt_of_lt_of_le (rb.2.1 t ht0) hl
    · obtain ⟨-, nw, hMvEq, hnw⟩ := recd
      have hmnw : (ep', w, t) ∈ nw := by
        rw [hMvEq] at hm
        rcases List.mem_append.mp hm with h0 | h1
        · have hle := hMv1 _ h0; dsimp only at hle; omega
        · exact h1
      rcases hnw _ hmnw with ⟨-, -, j, hj1, hj2, -, he2, -⟩ | ⟨-, hsq⟩
      · obtain ⟨e0, he0, -, hok⟩ := BeamcProofs.CertCheck.WalkGcStep.regOK_of_mem hlen hreg (List.getElem_mem hj2)
        have he2' : v.val[j].2 = t := he2
        rw [← he2']
        rcases hok with ⟨eq, -⟩ | hf
        · rw [eq]
          exact lt_of_lt_of_le (b1.2.1 _ _ ⟨e0, he0, rfl, rfl⟩) hl
        · obtain ⟨-, k, hk⟩ := hf no
          exact (List.getElem?_eq_some_iff.mp hk).1
      · obtain ⟨u, -, -, hcmem⟩ := hsq.2.2.2.2
        exact (hmem_bnd _ hcmem).2

/-- **The tables after `barrier_gc_step`** name nodes of its arena. -/
theorem bnd_barrier (R : Reads) {ar ar1 : Arena} {st st1 : MState} {kind : opt_verify.seg.StepKind}
    {ws : Slice SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)}
    (h : certcheck_mach.barrier_gc_step ar st kind ws = ok (some c, ar1, st1)) (ia : InArena (ar, st))
    {arH : Arena} (hom : HomesInv arH (ar, st)) (no : ar1.overflow = false)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    Bnd ar1.nodes.val.length st1.regs.val c.val st1.terms.val := by
  rcases BeamcProofs.CertCheck.BarResPin.barrierGc_cases R h with ⟨_, _, _, _, out⟩ | ⟨hc0, rfl, rfl⟩
  · exact bnd_boundary out ia hom no hMv
  · exact ⟨fun e he => ia.1.2.1 _ _ ⟨e, he, rfl, rfl⟩, fun e he => ia.2.1 _ (hc0 e he), ia.2.2.2.1⟩

/-- **The write loop puts nodes of its arena in the registers.** -/
abbrev loop2_lt := @BeamcProofs.CertCheck.PendBarrier.loop2_lt

/-- **`InArena` right after `finish_barrier`**, before `apply_src_projs`. -/
theorem inArena_barParts (R : Reads) {s : opt_verify.seg.Segment} {ar ar1 arB : Arena} {st stB : MState}
    {ps : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step : U32}
    {vals res terms : alloc.vec.Vec U32}
    (bp : BeamcProofs.CertCheck.EventBarrier.BarParts ar s st ps cur step vals ar1 res terms arB stB cur2)
    (ia : InArena (ar, st)) {arH : Arena} (hom : HomesInv arH (ar, st)) (rv : ResVal ps ar)
    (noB : arB.overflow = false) (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (hctx : ∀ b ∈ stB.ctx_slots.val, b.val < arB.nodes.val.length) :
    InArena (arB, stB) := by
  obtain ⟨hv, l1, trm, ⟨st1, hf, cs, rfl⟩, -⟩ := bp
  have g01 : Grows ar ar1 := ⟨l1.1, l1.2.1⟩
  have hl := g01.1.length_le
  have ia1 : InArena (ar1, st) := by
    obtain ⟨⟨srt, rb, fb⟩, bm, rr, tb⟩ := ia
    refine ⟨⟨srt, fun r x hx => lt_of_lt_of_le (rb r x hx) hl, ?_⟩,
      fun e he => ⟨lt_of_lt_of_le (bm e he).1 hl, lt_of_lt_of_le (bm e he).2 hl⟩,
      fun hr => lt_of_lt_of_le (rr hr) hl, fun t ht => lt_of_lt_of_le (tb.1 t ht) hl,
      fun b hb => lt_of_lt_of_le (tb.2 b hb) hl⟩
    rcases fb with h | h
    · exact .inl h
    · exact .inr (lt_of_lt_of_le h hl)
  have hom1 : HomesInv arH (ar1, st) := ⟨hom.1, grows_trans hom.2 g01⟩
  obtain ⟨stp, ws, c, arA, stA, st2', v, st3, run⟩ :=
    BeamcProofs.CertCheck.FinishBarrierRun.finish_barrier_spec1 hf
      fun _ _ _ _ _ _ h => BeamcProofs.CertCheck.BarrierSorted.barrierGc_sorted R h ia.1.1
  have g1A := BeamcProofs.CertCheck.PendBarrier.barrierGc_grows R run.2.1
  obtain ⟨-, hg, hst2, hvt, wi, ⟨v1, hv1, rfl⟩, wlen, wall, hl2, srtA, -, mr⟩ := run
  obtain ⟨Tnk, hTnk, -, hne2⟩ := hst2
  obtain ⟨ie, ve, hie, -, rfl⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hne2
  obtain ⟨fg, est3, srt3, -, -⟩ := wi
  have gA2 : Grows arA arB := ⟨fg.1, fg.2.1⟩
  have noA := ovf_of_grows gA2 noB
  have no1 := ovf_of_grows g1A noA
  have bA := bnd_barrier R hg ia1 hom1 noA hMv
  have hAl := gA2.1.length_le
  have hres : ∀ r ∈ (alloc.vec.Vec.deref res).val, r.val < arA.nodes.val.length := by
    intro x hx
    rw [BeamcProofs.Ssa.deref_val] at hx
    refine lt_of_lt_of_le ?_ g1A.1.length_le
    rcases l1.2.2.2 x hx with hin | hnew
    · rcases hv with h0 | ⟨e, hee, -, rfl⟩
      · rw [h0] at hin; cases hin
      · rcases rv e hee x hin with ⟨k, hk⟩ | ⟨j, hj⟩
        · exact lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hk).1 hl
        · exact lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).1 hl
    · exact (hnew no1).2
  have regs := loop2_lt hl2 srtA
    (fun r y ⟨e, he, _, hy⟩ => by rw [← hy]; exact bA.reg e he)
    (fun j hj hne => hres _ ((wall j hj (by omega)).2.2 hne)) noB
  have em : st3.mem.val = c.val ++ FinishBarrier.memWrites ws.val := mr.mem
  have ef : st3.flags = ssa_sym.sym.NONE := by rw [est3]
  have et : st3.terms = v := by rw [est3]
  have er : st3.room = 0#i64 := by rw [est3]
  refine ⟨⟨srt3, regs, .inl ef⟩, fun e he => ?_, fun hr => ?_, fun t ht => ?_, fun b hb => ?_⟩
  · have he' : e ∈ c.val ++ FinishBarrier.memWrites ws.val := by rw [← em]; exact he
    rcases List.mem_append.mp he' with he' | he'
    · exact ⟨lt_of_lt_of_le (bA.mem e he').1 hAl, lt_of_lt_of_le (bA.mem e he').2 hAl⟩
    · obtain ⟨-, ha, hv⟩ := mr.vals e he'
      exact ⟨lt_of_lt_of_le ((FinishBarrierRun.ctxXNode_of ha).mono g1A.1).lt hAl, lt_of_lt_of_le (hres _ hv) hAl⟩
  · have hr' : st3.room > 0#i64 := hr
    rw [er] at hr'
    exact absurd hr' (by decide)
  · have ht' : t ∈ v.val := by rw [← et]; exact ht
    rw [hvt] at ht'
    refine lt_of_lt_of_le ?_ hAl
    rcases List.mem_append.mp ht' with h | h
    · rcases hTnk t h with ht0 | ⟨e0, he0, rfl⟩ | ⟨c0, hc0, rfl⟩
      · exact bA.trm t ht0
      · exact bA.reg e0 he0
      · rcases BeamcProofs.CertCheck.BarResPin.barrierGc_cases R hg with ⟨_, _, _, _, out⟩ | ⟨-, rfl, rfl⟩
        · obtain ⟨_, _, _, _, _, _, _, rfl, -, ch, -, -, -, g12, -⟩ := out
          exact lt_of_lt_of_le (BeamcProofs.CertCheck.Walk.belowM_mono ch.1 ia1.2.1 c0 hc0).2 g12.1.length_le
        · exact (ia1.2.1 c0 hc0).2
    · exact hres t (trm t h)
  · exact hctx b hb

/-- **`InArena` after an accepted `Barrier` event** (and in-bounds `src_proj_words`). -/
theorem inArena_event_both (R : Reads) {s : opt_verify.seg.Segment} {ar ar2 : Arena} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (ia : InArena (ar, st)) {arH : Arena} (hom : HomesInv arH (ar, st)) (rv : ResVal ps ar)
    (noB : ar2.overflow = false) (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    InArena (ar2, st2) ∧ ∀ q ∈ ps1.src_proj_words.val, q.2.val < ar2.nodes.val.length := by
  obtain ⟨vals, ar1, arB, res, terms, st1, cs, psMid, psAsp, hv, l1, trm, hf, hpw0, hasp, hcm⟩ :=
    BeamcProofs.CertCheck.TgtBarrier.tgtEvent_barrier_ctx_mem h
  obtain ⟨hpreB2, hovB2, ⟨tsA, tgA, szA, hst2A⟩, hpwAsp⟩ :=
    BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
  have gB2 : Grows arB ar2 := ⟨hpreB2, hovB2⟩
  have noFB : arB.overflow = false := ovf_of_grows gB2 noB
  have g01 : Grows ar ar1 := ⟨l1.1, l1.2.1⟩
  have hl := g01.1.length_le
  have ia1 : InArena (ar1, st) := by
    obtain ⟨⟨srt, rb, fb⟩, bm, rr, tb⟩ := ia
    refine ⟨⟨srt, fun r x hx => lt_of_lt_of_le (rb r x hx) hl, ?_⟩,
      fun e he => ⟨lt_of_lt_of_le (bm e he).1 hl, lt_of_lt_of_le (bm e he).2 hl⟩,
      fun hr => lt_of_lt_of_le (rr hr) hl, fun t ht => lt_of_lt_of_le (tb.1 t ht) hl,
      fun b hb => lt_of_lt_of_le (tb.2 b hb) hl⟩
    rcases fb with h | h
    · exact .inl h
    · exact .inr (lt_of_lt_of_le h hl)
  have hom1 : HomesInv arH (ar1, st) := ⟨hom.1, grows_trans hom.2 g01⟩
  obtain ⟨stp, ws, c, arA, stA, st2', v, st3, run⟩ :=
    BeamcProofs.CertCheck.FinishBarrierRun.finish_barrier_spec1 hf
      fun _ _ _ _ _ _ h => BeamcProofs.CertCheck.BarrierSorted.barrierGc_sorted R h ia.1.1
  have g1A := BeamcProofs.CertCheck.PendBarrier.barrierGc_grows R run.2.1
  obtain ⟨-, hg, hst2, hvt, wi, ⟨v1, hv1, rfl⟩, wlen, wall, hl2, srtA, -, mr⟩ := run
  obtain ⟨Tnk, hTnk, -, hne2⟩ := hst2
  obtain ⟨ie, ve, hie, -, rfl⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hne2
  obtain ⟨fg, est3, srt3, -, -⟩ := wi
  have gA2 : Grows arA arB := ⟨fg.1, fg.2.1⟩
  have noA := ovf_of_grows gA2 noFB
  have no1 := ovf_of_grows g1A noA
  have bA := bnd_barrier R hg ia1 hom1 noA hMv
  have hAl := gA2.1.length_le
  have hres : ∀ r ∈ (alloc.vec.Vec.deref res).val, r.val < arA.nodes.val.length := by
    intro x hx
    rw [BeamcProofs.Ssa.deref_val] at hx
    refine lt_of_lt_of_le ?_ g1A.1.length_le
    rcases l1.2.2.2 x hx with hin | hnew
    · rcases hv with h0 | ⟨e, hee, -, rfl⟩
      · rw [h0] at hin; cases hin
      · rcases rv e hee x hin with ⟨k, hk⟩ | ⟨j, hj⟩
        · exact lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hk).1 hl
        · exact lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).1 hl
    · exact (hnew no1).2
  have regs := loop2_lt hl2 srtA
    (fun r y ⟨e, he, _, hy⟩ => by rw [← hy]; exact bA.reg e he)
    (fun j hj hne => hres _ ((wall j hj (by omega)).2.2 hne)) noFB
  have em : st3.mem.val = c.val ++ FinishBarrier.memWrites ws.val := mr.mem
  have ef : st3.flags = ssa_sym.sym.NONE := by rw [est3]
  have et : st3.terms = v := by rw [est3]
  have er : st3.room = 0#i64 := by rw [est3]
  have htInB : ∀ t ∈ st3.terms.val, t.val < arB.nodes.val.length := by
    intro t ht
    have ht' : t ∈ v.val := by rw [← et]; exact ht
    rw [hvt] at ht'
    refine lt_of_lt_of_le ?_ hAl
    rcases List.mem_append.mp ht' with h | h
    · rcases hTnk t h with ht0 | ⟨e0, he0, rfl⟩ | ⟨c0, hc0, rfl⟩
      · exact bA.trm t ht0
      · exact bA.reg e0 he0
      · rcases BeamcProofs.CertCheck.BarResPin.barrierGc_cases R hg with ⟨_, _, _, _, out⟩ | ⟨-, rfl, rfl⟩
        · obtain ⟨_, _, _, _, _, _, _, rfl, -, ch, -, -, -, g12, -⟩ := out
          exact lt_of_lt_of_le (BeamcProofs.CertCheck.Walk.belowM_mono ch.1 ia1.2.1 c0 hc0).2 g12.1.length_le
        · exact (ia1.2.1 c0 hc0).2
    · exact hres t (trm t (by rwa [BeamcProofs.Ssa.deref_val] at h))
  have hlenB2 := gB2.1.length_le
  have hts := BeamcProofs.CertCheck.ApplySrcProjs.apply_src_projs_tts hasp noB htInB
    (by intro q hq; rw [hpw0] at hq; cases hq)
  have htIn2 : ∀ t ∈ st2.terms.val, t.val < ar2.nodes.val.length := hts.1
  have hpwIn2 : ∀ q ∈ ps1.src_proj_words.val, q.2.val < ar2.nodes.val.length := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hrm⟩ :=
      BeamcProofs.CertCheck.EventBarrier.barParts_of_remap h
    rw [hrm]
    exact hts.2.2.1
  refine ⟨⟨⟨by rw [hst2A]; exact srt3, fun r x hx => by
      have hrg : st2.regs = st3.regs := by rw [hst2A]
      have hx' : RegHolds st3 r x := by
        simpa [RegHolds, hrg] using hx
      exact lt_of_lt_of_le (regs r x hx') hlenB2, .inl (by rw [hst2A]; exact ef)⟩,
    fun e he => by
      have he' : e ∈ c.val ++ FinishBarrier.memWrites ws.val := by
        rw [← em]; rw [hst2A] at he; exact he
      rcases List.mem_append.mp he' with he' | he'
      · exact ⟨lt_of_lt_of_le (bA.mem e he').1 (hAl.trans hlenB2),
          lt_of_lt_of_le (bA.mem e he').2 (hAl.trans hlenB2)⟩
      · obtain ⟨-, ha, hv⟩ := mr.vals e he'
        exact ⟨lt_of_lt_of_le ((FinishBarrierRun.ctxXNode_of ha).mono g1A.1).lt (hAl.trans hlenB2),
          lt_of_lt_of_le (hres _ hv) (hAl.trans hlenB2)⟩,
    fun hr => by
      have hr' : st3.room > 0#i64 := by rw [hst2A] at hr; exact hr
      rw [er] at hr'
      exact absurd hr' (by decide),
    htIn2,
    fun b hb => by
      rw [hst2A] at hb
      rcases hcm b hb with hb1 | hbt
      · dsimp only at hb1
        rw [est3] at hb1
        have hsub : b ∈ st.ctx_slots.val := by
          rcases BeamcProofs.CertCheck.BarResPin.barrierGc_cases R hg with ⟨_, _, _, _, out⟩ | ⟨-, -, rfl⟩
          · obtain ⟨_, _, _, _, _, _, C, hstA', -, ch, -, -, -, -, -, -, -, -, -, hC, -⟩ := out
            have h1 : stA.ctx_slots = C := by rw [hstA']
            rw [h1] at hb1
            have h2 : _ = st.ctx_slots := ch.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            rw [← h2]; exact (hC b hb1).1
          · exact hb1
        exact lt_of_lt_of_le (ia1.2.2.2.2 b hsub) ((g1A.1.trans gA2.1).length_le.trans hlenB2)
      · exact lt_of_lt_of_le (hres b (trm b hbt)) (hAl.trans hlenB2)⟩, hpwIn2⟩

/-- **`InArena` after an accepted `Barrier` event** (without `src_proj_words`). -/
theorem inArena_event_only (R : Reads) {s : opt_verify.seg.Segment} {ar ar2 : Arena} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (ia : InArena (ar, st)) {arH : Arena} (hom : HomesInv arH (ar, st)) (rv : ResVal ps ar)
    (noB : ar2.overflow = false) (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    InArena (ar2, st2) :=
  (inArena_event_both R h ia hom rv noB hMv).1

/-- **`InArena` after an accepted `Barrier` event**, also preserving in-bounds `src_proj_words`. -/
theorem inArena_event_pw (R : Reads) {s : opt_verify.seg.Segment} {ar ar2 : Arena} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (ia : InArena (ar, st)) {arH : Arena} (hom : HomesInv arH (ar, st)) (rv : ResVal ps ar)
    (no : ar2.overflow = false) (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (_hpwIn : ∀ q ∈ ps.src_proj_words.val, q.2.val < ar.nodes.val.length) :
    InArena (ar2, st2) ∧ ∀ q ∈ ps1.src_proj_words.val, q.2.val < ar2.nodes.val.length :=
  inArena_event_both R h ia hom rv no hMv

/-- **`InArena` after an accepted `Barrier` event.** -/
theorem inArena_event (R : Reads) {s : opt_verify.seg.Segment} {ar ar2 : Arena} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (ia : InArena (ar, st)) {arH : Arena} (hom : HomesInv arH (ar, st)) (rv : ResVal ps ar)
    (no : ar2.overflow = false) (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (hpwIn : ∀ q ∈ ps.src_proj_words.val, q.2.val < ar.nodes.val.length) : InArena (ar2, st2) :=
  (inArena_event_pw R h ia hom rv no hMv hpwIn).1

/-! ## On an accepted path -/

variable {World : Type}

/-- **At a barrier of an accepted path**: `InArena` after the event (`CallPrem.sia`), and `OpenPrem`'s `pf` and `al`. -/
theorem open_barrier' (R : Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Std.Usize} {ar0 : Arena}
    {w0 : Std.U64} {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {ar ar2 : Arena} {st st2 : MState} {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    {ps' : certcheck_mach.path_check.P} (hi : Iter s choices y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (no : ar2.overflow = false)
    (ia : InArena (y.1, y.2.1)) (pf : PendFree psT psT.lits (y.1, y.2.1))
    (al : AliveIn y.1 psT y.2.1.epoch)
    (hpwIn : ∀ q ∈ psT.src_proj_words.val, q.2.val < y.1.nodes.val.length) :
    InArena (ar2, st2) ∧ PendFree ps' ps'.lits (ar2, st2) ∧ AliveIn ar2 ps' st2.epoch := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have g := walkRun_grow R gcG (barGrows gcG) (((WalkRun.refl (ps0 := psT)).iter hi).event hte) (.inl rfl)
  obtain ⟨rv, -⟩ := BeamcProofs.CertCheck.PendBarrier.res_at gcG R ht hr (ovf_of_grows g no)
  have ss := BeamcProofs.CertCheck.CallMove.stop_sstep R hi
  have noA : ar.overflow = false := ovf_of_grows (tgt_event_grow (barGrows gcG) hte) no
  obtain ⟨arH, hom⟩ := BeamcProofs.CertCheck.StartGrows.homesInv_tgtAt' R gcG ht (.inl hr)
  have ia1 : InArena (ar, st) := ⟨BeamcProofs.CertCheck.CovIter.below_of_sstep ss ia.1 noA,
    BeamcProofs.CertCheck.Walk.belowM_mono ss.1 ia.2.1, BeamcProofs.CertCheck.Walk.regionBelow_mono ss.1 ia.2.2⟩
  have hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val := by
    intro m hm
    rw [ss.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hm
    rw [ss.1.2.2.2.2.1]
    exact (BeamcProofs.CertCheck.MovedRec.tgtAt_upTo R ht hr).1 m hm
  have sia := inArena_event R hte ia1 (BeamcProofs.CertCheck.HomesSp.homesInv_step ss.1 hom) (rv.mono ss.1.1.1) no hMv
    (fun q hq => lt_of_lt_of_le (hpwIn q hq) ss.1.1.1.length_le)
  exact ⟨sia, BeamcProofs.CertCheck.PendBarrier.open_barrier R gcG ht hi hte no sia ia.1 pf al⟩

end BeamcProofs.CertCheck.BarrierInArena
