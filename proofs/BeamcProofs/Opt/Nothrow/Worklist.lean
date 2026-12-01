/-
Exception-freedom, part 5: `compute_nothrow_from_summaries` worklist (phase 5) and its greatest fixpoint.
-/
import BeamcProofs.Opt.Nothrow.Seeds

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcCore.Opt.NothrowProofs
open BeamcCore.Opt

def wv (work : alloc.vec.Vec Std.U32) : List Nat := work.val.map (·.val)

/-- Worklist invariant shared by both loops of phase 5. -/
def W5 (ss : List mach.NothrowSummary) (nt : alloc.vec.Vec Bool) (work : alloc.vec.Vec Std.U32) : Prop :=
  nt.val.length = ss.length ∧
  (∀ x ∈ wv work, x < ss.length) ∧
  (∀ g < ss.length, nt.val.getD g false = false ↔ g ∈ wv work) ∧
  work.val.length + nt.val.count true = ss.length ∧
  (∀ S, Postfix ss S → ∀ x ∈ wv work, S.getD x false = false) ∧
  (∀ i < ss.length, raises ss ss.length i = true → nt.val.getD i false = false)

/-- Every caller of a processed worklist entry is marked as raising. -/
def Done5 (ss : List mach.NothrowSummary) (nt : alloc.vec.Vec Bool) (pre : List Nat) : Prop :=
  ∀ f ∈ pre, ∀ g < ss.length, f ∈ cl ss g → nt.val.getD g false = false

theorem Done5.mono (ss : List mach.NothrowSummary) (nt nt' : alloc.vec.Vec Bool) (pre : List Nat)
    (h : Done5 ss nt pre) (hm : ∀ g, nt.val.getD g false = false → nt'.val.getD g false = false) :
    Done5 ss nt' pre := fun f hf g hg hc => hm g (h f hf g hg hc)

theorem getD_eq_getElem_bool (l : List Bool) (i : Nat) (h : i < l.length) : l.getD i false = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem p5_inner (ss : List mach.NothrowSummary) (hsmall : ss.length < U32.max)
    (deg callers : alloc.vec.Vec Std.U32) (hd : deg.val.length = ss.length + 1)
    (hdeg : ∀ j ≤ ss.length, dv deg j = start ss ss.length j)
    (hcl : callers.val.length = start ss ss.length ss.length)
    (hsnd : ∀ c < ss.length, ∀ j < cnt ss ss.length c,
      dv callers (start ss ss.length c + j) < ss.length ∧ c ∈ cl ss (dv callers (start ss ss.length c + j)))
    (f : Usize) (hf : f.val < ss.length) :
    ∀ m (k : Usize) nt work, start ss ss.length f.val + cnt ss ss.length f.val - k.val = m →
      start ss ss.length f.val ≤ k.val → k.val ≤ start ss ss.length f.val + cnt ss ss.length f.val →
      W5 ss nt work → f.val ∈ wv work →
      (∀ j < k.val - start ss ss.length f.val, nt.val.getD (dv callers (start ss ss.length f.val + j)) false = false) →
      ∃ nt' work', mach.compute_nothrow_from_summaries_loop4_loop0 deg callers nt work f k = ok (nt', work') ∧
        W5 ss nt' work' ∧
        (∀ j < cnt ss ss.length f.val, nt'.val.getD (dv callers (start ss ss.length f.val + j)) false = false) ∧
        wv work <+: wv work' ∧ (∀ g, nt.val.getD g false = false → nt'.val.getD g false = false) := by
  have hstn := start_mono ss ss.length (show f.val + 1 ≤ ss.length by omega)
  rw [start_succ] at hstn
  have hum : U32.max ≤ Usize.max := by scalar_tac
  intro m
  induction m with
  | zero =>
    intro k nt work hm hk1 hk2 hW hfw hJ
    refine ⟨nt, work, ?_, hW, fun j hj => hJ j (by omega), List.prefix_refl _, fun _ h => h⟩
    unfold mach.compute_nothrow_from_summaries_loop4_loop0; rw [loop.eq_1]
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop4_loop0.body]
    obtain ⟨f1, hf1, hf1v⟩ := usucc f (by omega)
    rw [hf1, bind_ok, vidx _ _ (by omega), bind_ok]
    have e : (deg.val[f1.val]'(by omega)).val = start ss ss.length f.val + cnt ss ss.length f.val := by
      rw [← dv_eq, hdeg _ (by omega), hf1v, start_succ]
    have : ¬ k < UScalar.cast .Usize (deg.val[f1.val]'(by omega)) := by
      have := cast_val .Usize (deg.val[f1.val]'(by omega)) (by scalar_tac); scalar_tac
    simp only [lift, bind_ok]
    rw [iteF this]
    simp only [bind_ok]
  | succ m ih =>
    intro k nt work hm hk1 hk2 hW hfw hJ
    obtain ⟨W1, W2, W3, W4, W7, W8⟩ := hW
    unfold mach.compute_nothrow_from_summaries_loop4_loop0; rw [loop.eq_1]
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop4_loop0.body]
    obtain ⟨f1, hf1, hf1v⟩ := usucc f (by omega)
    rw [hf1, bind_ok, vidx _ _ (by omega), bind_ok]
    have e : (deg.val[f1.val]'(by omega)).val = start ss ss.length f.val + cnt ss ss.length f.val := by
      rw [← dv_eq, hdeg _ (by omega), hf1v, start_succ]
    have hkl : k < UScalar.cast .Usize (deg.val[f1.val]'(by omega)) := by
      have := cast_val .Usize (deg.val[f1.val]'(by omega)) (by scalar_tac); scalar_tac
    simp only [lift, bind_ok]
    rw [iteT hkl]
    obtain ⟨k1, hk1', hk1v⟩ := usucc k (by scalar_tac)
    have hkc : k.val < callers.val.length := by
      have := start_mono ss ss.length (show f.val + 1 ≤ ss.length by omega)
      rw [start_succ] at this; omega
    rw [vidx _ _ hkc, bind_ok]
    obtain ⟨hgn, hgc⟩ := hsnd f.val hf (k.val - start ss ss.length f.val) (by omega)
    have hk' : start ss ss.length f.val + (k.val - start ss ss.length f.val) = k.val := by omega
    rw [hk', dv_eq _ _ hkc] at hgn hgc
    set g := callers.val[k.val]'hkc with hgdef
    have hcg : (UScalar.cast .Usize g).val = g.val := by simp
    rw [vidx _ _ (by rw [hcg]; omega), bind_ok]
    have ih' := fun nt work => ih k1 nt work (by omega) (by omega) (by omega)
    unfold mach.compute_nothrow_from_summaries_loop4_loop0 at ih'
    dsimp only at ih'
    have hJ' : ∀ nt' : alloc.vec.Vec Bool, nt'.val.getD g.val false = false →
        (∀ g', nt.val.getD g' false = false → nt'.val.getD g' false = false) →
        ∀ j < k1.val - start ss ss.length f.val,
          nt'.val.getD (dv callers (start ss ss.length f.val + j)) false = false := by
      intro nt' hg' hmono j hj
      by_cases e2 : j = k.val - start ss ss.length f.val
      · subst e2; rw [hk', dv_eq _ _ hkc]; exact hg'
      · exact hmono _ (hJ j (by omega))
    by_cases hb : nt.val[(UScalar.cast .Usize g).val]'(by rw [hcg]; omega) = true
    · rw [iteT hb, vidx_mut _ _ (by rw [hcg]; omega), bind_ok]
      simp only [uncurry_apply_pair, lift, bind_ok]
      have hwl : work.val.length < Usize.max := by
        have := W4; have := count_le_length nt.val; omega
      obtain ⟨w2, hw2, hw2v⟩ := (spec_iff_ok _ _).1
        (alloc.vec.Vec.push_spec work (UScalar.cast .U32 (UScalar.cast .Usize g)) hwl)
      rw [hw2, bind_ok]
      simp only [bind_ok, hk1', uncurry_apply_pair]
      have hcg32 : (UScalar.cast .U32 (UScalar.cast .Usize g)).val = g.val := by
        rw [cast_val _ _ (by rw [hcg]; scalar_tac), hcg]
      have hwv : wv w2 = wv work ++ [g.val] := by simp [wv, hw2v, hcg32]
      have hbg : nt.val.getD g.val false = true := by
        rw [getD_eq_getElem_bool _ _ (by omega)]; simpa [hcg] using hb
      have hgw : g.val ∉ wv work := fun hm => by rw [(W3 _ hgn).2 hm] at hbg; simp at hbg
      have hset : ∀ q, (alloc.vec.Vec.set nt (UScalar.cast .Usize g) false).val.getD q false =
          if q = g.val then false else nt.val.getD q false := by
        intro q
        simp only [alloc.vec.Vec.set_val_eq, hcg]
        by_cases e2 : q = g.val
        · subst e2; rw [getD_set_self]; simp
        · rw [getD_set_ne _ _ _ e2]; simp [e2]
      have hmono : ∀ q, nt.val.getD q false = false →
          (alloc.vec.Vec.set nt (UScalar.cast .Usize g) false).val.getD q false = false := by
        intro q hq; rw [hset]; split
        · rfl
        · exact hq
      obtain ⟨nt', work', r1, r2, r3, r4, r5⟩ := ih' (alloc.vec.Vec.set nt (UScalar.cast .Usize g) false) w2 (by
        refine ⟨by simp [alloc.vec.Vec.set_val_eq, W1], ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx; rw [hwv] at hx; simp at hx; rcases hx with hx | hx
          · exact W2 x hx
          · omega
        · intro q hq
          rw [hset, hwv]
          by_cases e2 : q = g.val
          · subst e2; simp
          · rw [iteF e2, W3 q hq]; simp [e2]
        · have := count_set_true nt.val g.val hbg
          simp [alloc.vec.Vec.set_val_eq, hcg, hw2v]; omega
        · intro S hS x hx
          rw [hwv] at hx; simp at hx; rcases hx with hx | hx
          · exact W7 S hS x hx
          · subst hx
            exact postfix_caller ss S hS g.val f.val hgn hgc (W7 S hS _ hfw)
        · intro i hi hr; exact hmono _ (W8 i hi hr)) (by rw [hwv]; simp [hfw])
        (hJ' _ (by rw [hset]; simp) hmono)
      refine ⟨nt', work', r1, r2, r3, ?_, fun q hq => r5 q (hmono q hq)⟩
      exact List.IsPrefix.trans (by rw [hwv]; exact List.prefix_append _ _) r4
    · rw [iteF hb]
      simp only [bind_ok, hk1', uncurry_apply_pair]
      have hbg : nt.val.getD g.val false = false := by
        rw [getD_eq_getElem_bool _ _ (by omega)]; simpa [hcg] using hb
      obtain ⟨nt', work', r1, r2, r3, r4, r5⟩ := ih' nt work ⟨W1, W2, W3, W4, W7, W8⟩ hfw
        (hJ' nt hbg (fun _ h => h))
      exact ⟨nt', work', r1, r2, r3, r4, r5⟩

theorem p5_outer (ss : List mach.NothrowSummary) (hsmall : ss.length < U32.max)
    (deg callers : alloc.vec.Vec Std.U32) (hd : deg.val.length = ss.length + 1)
    (hdeg : ∀ j ≤ ss.length, dv deg j = start ss ss.length j)
    (hcl : callers.val.length = start ss ss.length ss.length)
    (hsnd : ∀ c < ss.length, ∀ j < cnt ss ss.length c,
      dv callers (start ss ss.length c + j) < ss.length ∧ c ∈ cl ss (dv callers (start ss ss.length c + j)))
    (hcmp : ∀ g c, c < ss.length → g < ss.length → c ∈ cl ss g →
      ∃ j < cnt ss ss.length c, dv callers (start ss ss.length c + j) = g) :
    ∀ m (pos : Usize) nt work, ss.length - pos.val = m → pos.val ≤ work.val.length →
      W5 ss nt work → Done5 ss nt ((wv work).take pos.val) →
      ∃ nt', mach.compute_nothrow_from_summaries_loop4 deg callers nt work pos = ok nt' ∧
        ∃ work', W5 ss nt' work' ∧ Done5 ss nt' (wv work') := by
  have hum : U32.max ≤ Usize.max := by scalar_tac
  intro m
  induction m with
  | zero =>
    intro pos nt work hm hat hW hD
    have hwl : work.val.length ≤ ss.length := by have := hW.2.2.2.1; omega
    have e : pos.val = work.val.length := by omega
    refine ⟨nt, ?_, work, hW, by rw [e, show (wv work).take work.val.length = wv work by simp [wv]] at hD; exact hD⟩
    unfold mach.compute_nothrow_from_summaries_loop4; rw [loop.eq_1]
    have : ¬ pos < alloc.vec.Vec.len work := by scalar_tac
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop4.body, iteF this]
    simp
  | succ m ih =>
    intro pos nt work hm hat hW hD
    by_cases hlt : pos.val < work.val.length
    · unfold mach.compute_nothrow_from_summaries_loop4; rw [loop.eq_1]
      have hc : pos < alloc.vec.Vec.len work := by scalar_tac
      dsimp only
      rw [mach.compute_nothrow_from_summaries_loop4.body, iteT hc, vidx _ _ hlt]
      simp only [bind_tc_eq, bind_ok, lift]
      set f := work.val[pos.val]'hlt with hfdef
      have hfw : f.val ∈ wv work := by simp [wv, hfdef]; exact ⟨_, List.getElem_mem hlt, rfl⟩
      have hfn : f.val < ss.length := hW.2.1 _ hfw
      have hcf : (UScalar.cast .Usize f).val = f.val := by simp
      rw [vidx _ _ (by rw [hcf]; omega), bind_ok]
      have ed : (deg.val[(UScalar.cast .Usize f).val]'(by rw [hcf]; omega)).val = start ss ss.length f.val := by
        rw [← dv_eq, hcf]; exact hdeg _ (by omega)
      have hk : (UScalar.cast .Usize (deg.val[(UScalar.cast .Usize f).val]'(by rw [hcf]; omega))).val
          = start ss ss.length f.val := by rw [cast_val _ _ (by scalar_tac), ed]
      obtain ⟨nt1, work1, r1, r2, r3, r4, r5⟩ := p5_inner ss hsmall deg callers hd hdeg hcl hsnd
        (UScalar.cast .Usize f) (by rw [hcf]; exact hfn) _ _ nt work rfl (by rw [hk, hcf]) (by rw [hk, hcf]; omega)
        hW (by rw [hcf]; exact hfw) (by intro j hj; rw [hk, hcf] at hj; omega)
      rw [r1, bind_ok]
      obtain ⟨pos1, hat1, hat1v⟩ := usucc pos (by scalar_tac)
      simp only [uncurry_apply_pair, hat1, bind_ok]
      have hwl1 : work1.val.length ≤ ss.length := by have := r2.2.2.2.1; omega
      have hpre : (wv work1).take (pos.val + 1) = (wv work).take pos.val ++ [f.val] := by
        obtain ⟨t, ht⟩ := r4
        rw [← ht, List.take_append_of_le_length (by simp [wv]; omega)]
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [wv]; omega)]
        simp [wv, hfdef]
      have ih' := ih pos1 nt1 work1 (by omega)
        (by have := r4.length_le; simp [wv] at this; omega) r2 (by
          rw [hat1v, hpre]
          intro f' hf' g hg hc
          rw [List.mem_append] at hf'
          rcases hf' with hf' | hf'
          · exact r5 g (hD f' hf' g hg hc)
          · simp at hf'; subst hf'
            obtain ⟨j, hj, hjv⟩ := hcmp g f.val hfn hg hc
            have := r3 j (by rw [hcf]; exact hj)
            rw [hcf, hjv] at this; exact this)
      unfold mach.compute_nothrow_from_summaries_loop4 at ih'
      dsimp only at ih'
      exact ih'
    · have hwl : work.val.length ≤ ss.length := by have := hW.2.2.2.1; omega
      have e : pos.val = work.val.length := by omega
      refine ⟨nt, ?_, work, hW, by rw [e, show (wv work).take work.val.length = wv work by simp [wv]] at hD; exact hD⟩
      unfold mach.compute_nothrow_from_summaries_loop4; rw [loop.eq_1]
      have : ¬ pos < alloc.vec.Vec.len work := by scalar_tac
      dsimp only
      rw [mach.compute_nothrow_from_summaries_loop4.body, iteF this]
      simp

/-- The worklist fixpoint is the greatest post-fixpoint. -/
theorem W5_isGfp (ss : List mach.NothrowSummary) (nt : alloc.vec.Vec Bool) (work : alloc.vec.Vec Std.U32)
    (hW : W5 ss nt work) (hD : Done5 ss nt (wv work)) : IsGfp ss nt.val := by
  obtain ⟨W1, W2, W3, W4, W7, W8⟩ := hW
  refine ⟨⟨W1, ?_⟩, ?_⟩
  · intro i hi hti
    have hr : raises ss ss.length i = false := by
      cases h : raises ss ss.length i
      · rfl
      · rw [W8 i hi h] at hti; simp at hti
    simp only [raises, Bool.or_eq_false_iff, Bool.not_eq_false', List.any_eq_false, decide_eq_true_eq,
      not_le] at hr
    simp only [fnOK, Bool.and_eq_true, List.all_eq_true]
    refine ⟨hr.1, fun c hc => ?_⟩
    have hcl : c.val ∈ cl ss i := (mem_cl ss i c.val).2 ⟨c, hc, rfl⟩
    have hcn : c.val < ss.length := hr.2 _ hcl
    simp only [cgood, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hcn, ?_⟩
    cases h : nt.val.getD c.val false
    · have hm := (W3 _ hcn).1 h
      rw [hD c.val hm i hi hcl] at hti; simp at hti
    · rfl
  · intro S hS i hSi
    have hi : i < ss.length := by
      by_contra hc
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hS.1]; omega : S.length ≤ i)] at hSi
    cases h : nt.val.getD i false
    · rw [W7 S hS i ((W3 i hi).1 h)] at hSi; simp at hSi
    · rfl

theorem dv_of_replicate (v : alloc.vec.Vec Std.U32) (m j : Nat) (h : v.val = List.replicate m 0#u32) :
    dv v j = 0 := by
  simp only [dv, h, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> simp

theorem resize_new_val {T} (n : Usize) (x : T) : (alloc.vec.Vec.new T).val.resize n.val x = List.replicate n.val x := by
  simp [List.resize]

/-- **`compute_nothrow_from_summaries` computes the greatest fixpoint** of the summaries it is
given (under the `u32` size bounds the Rust code relies on: fewer than `2^32 - 1` functions and
at most `2^32 - 1` callee entries in total). -/
theorem compute_nothrow_from_summaries_isGfp (sums : Slice mach.NothrowSummary)
    (hsmall : sums.val.length < U32.max) (hE : tot sums.val sums.val.length ≤ U32.max) :
    ∃ nt, mach.compute_nothrow_from_summaries sums = ok nt ∧ IsGfp sums.val nt.val := by
  have hum : U32.max ≤ Usize.max := by scalar_tac
  unfold mach.compute_nothrow_from_summaries
  dsimp only
  set n := Slice.len sums with hndef
  have hn : n.val = sums.val.length := by simp [hndef]
  obtain ⟨n1, hn1, hn1v⟩ := usucc n (by omega)
  rw [hn1, bind_ok]
  obtain ⟨deg, hdg, hdgv⟩ := resize_ok core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) n1 0#u32 rfl
  rw [hdg, bind_ok]
  rw [resize_new_val] at hdgv
  obtain ⟨deg1, a1, a2, a3, a4⟩ := p1_outer sums n hn (by rw [hn]; exact hE) _ 0#usize deg rfl (by simp)
    (by rw [hdgv, hn1v]; simp) (dv_of_replicate _ _ _ hdgv)
    (by intro c hc; rw [dv_of_replicate _ _ _ hdgv]; simp [pc, R])
  rw [a1, bind_ok]
  obtain ⟨deg2, b1, b2, b3⟩ := p2 sums.val n (by rw [hn]; exact hE) (by omega) _ 0#usize deg1 rfl (by simp) a2
    (by intro j hj; simp at hj; subst hj; rw [a3]; rfl)
    (by intro j hj1 hj2; obtain ⟨c, rfl⟩ : ∃ c, j = c + 1 := ⟨j - 1, by simp at hj1; omega⟩
        rw [a4 c (by omega)]; simp)
  rw [b1, bind_ok]
  obtain ⟨fill, hfl, hflv⟩ := resize_ok core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) n 0#u32 rfl
  rw [hfl, bind_ok, vidx _ _ (by omega), bind_ok]
  rw [resize_new_val] at hflv
  have hdn : (deg2.val[n.val]'(by omega)).val = start sums.val n.val n.val := by rw [← dv_eq]; exact b3 _ le_rfl
  obtain ⟨callers, hcl, hclv⟩ := resize_ok core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
    (UScalar.cast .Usize (deg2.val[n.val]'(by omega))) 0#u32 rfl
  simp only [lift, bind_ok]
  rw [hcl, bind_ok]
  rw [resize_new_val] at hclv
  have hcast : (UScalar.cast .Usize (deg2.val[n.val]'(by omega))).val = start sums.val n.val n.val := by
    rw [cast_val _ _ (by scalar_tac), hdn]
  obtain ⟨callers1, c1, fill', hP⟩ := p3_outer sums n hn (by rw [hn]; exact hE) (by omega) deg2 b2 b3 _ 0#usize
    fill callers rfl (by simp)
    (by
      refine ⟨by rw [hflv]; simp [hn], by rw [hclv, hcast]; simp, ?_, ?_, ?_⟩
      · intro c hc; rw [dv_of_replicate _ _ _ hflv]; simp [pc, R]
      · intro c hc j hj; rw [dv_of_replicate _ _ _ hflv] at hj; omega
      · intro g c hc hg; simp at hg)
  rw [c1, bind_ok]
  obtain ⟨P1, P2, P3', P4', P5⟩ := hP
  obtain ⟨nt, hnt, hntv⟩ := resize_ok core.clone.CloneBool (alloc.vec.Vec.new Bool) n true rfl
  rw [hnt, bind_ok]
  rw [resize_new_val] at hntv
  obtain ⟨nt1, work, d1, d2⟩ := p4_outer sums n hn (by omega) _ 0#usize nt (alloc.vec.Vec.new Std.U32) rfl (by simp)
    (by
      refine ⟨by rw [hntv]; simp, ?_, by simp⟩
      intro j hj; rw [hntv]; simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, hj])
  rw [d1, bind_ok]
  obtain ⟨Q1, Q2, Q3⟩ := d2
  rw [hn] at Q1 Q2 Q3 P1 P2 P3' P4' P5 b2 b3
  have hntl : nt1.val = (List.range sums.val.length).map (fun j => !raises sums.val sums.val.length j) := by
    apply List.ext_getElem (by simp [Q1])
    intro j h1 h2
    have := Q2 j (by omega)
    rw [getD_eq_getElem_bool _ _ h1] at this
    simp at h2; simp [this, h2]
  have hcnt : (wv work).length + nt1.val.count true = sums.val.length := by
    rw [show wv work = _ from Q3, hntl, List.count_eq_countP, List.countP_map]
    have := List.length_eq_countP_add_countP (raises sums.val sums.val.length) (l := List.range sums.val.length)
    simp only [List.length_range] at this
    rw [← List.countP_eq_length_filter]
    have e : List.countP ((fun x => x == true) ∘ fun j => !raises sums.val sums.val.length j) (List.range sums.val.length)
        = List.countP (fun a => ¬ raises sums.val sums.val.length a) (List.range sums.val.length) := by
      congr 1
    rw [e]; omega
  obtain ⟨nt', e1, work', e2, e3⟩ := p5_outer sums.val hsmall deg2 callers1 b2 b3 (by rw [P2])
    (fun c hc j hj => P4' c hc j (by rw [P3' c hc, pc_zero_eq]; exact hj))
    (fun g c hc hg hgc => by
      obtain ⟨j, hj, hjv⟩ := P5 g c hc (Or.inl ⟨hg, hgc⟩)
      exact ⟨j, by rw [P3' c hc, pc_zero_eq] at hj; exact hj, hjv⟩)
    _ 0#usize nt1 work rfl (by simp)
    (by
      refine ⟨Q1, fun x hx => ?_, fun g hg => ?_, ?_, fun S hS x hx => ?_, fun i hi hr => ?_⟩
      · rw [show wv work = _ from Q3] at hx; simp at hx; exact hx.1
      · rw [Q2 g hg, show wv work = _ from Q3]; simp [hg]
      · simpa [wv] using hcnt
      · rw [show wv work = _ from Q3] at hx; simp at hx
        exact postfix_raises sums.val S hS x hx.1 hx.2
      · rw [Q2 i hi]; simp [hi, hr])
    (by intro f hf; simp at hf)
  exact ⟨nt', e1, W5_isGfp sums.val nt' work' e2 e3⟩

end BeamcCore.Opt.NothrowProofs
