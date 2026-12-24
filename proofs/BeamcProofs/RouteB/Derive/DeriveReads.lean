import BeamcProofs.RouteB.Derive.DeriveRowLit
import BeamcProofs.CertCheck.Live
import BeamcProofs.CertCheck.MemReadSem

/-! # What the value rows read off the replay state (DECIDE-SOUND (b); B3)

The value rows (`row_type`, `row_type_inv`, `row_hdr`, `row_cmp`) test the word domains of a state
(`mask_is`, `mask_not`, `known`, `word_ne`, `has_rel`, `words_eq`, `words_ne`), look up a load of the
epoch (`load_at`, `pick`) and a resolved comparison (`find_term_cmp`). Each lemma here says what a
test that answered means for `ρ`. A node found by a search lies below a literal of `Γ`
(`LitReach`), which is what ties it to this run.
-/

namespace BeamcProofs.RouteB.Derive

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf)
open BeamcProofs.SsaSym.W (condOfCode ofExtracted isValueNode)
open BeamcProofs.CertCheck.EvalStable (kidsW)
open BeamcProofs.CertCheck.Live (Reaches Kid)

/-! ## Known bits -/

/-- **`mask_is`**: the word agrees with `v` under the mask. -/
theorem mask_is_ok {d : certcheck_derive.Dom} {m v : U64} {x : BitVec 64} (hx : (absD d).gam x)
    (h : certcheck_derive.mask_is d m v = ok true) : x &&& m.bv = v.bv &&& m.bv := by
  unfold certcheck_derive.mask_is at h
  peel_bind h as i with hi
  simp only [lift] at hi; ok_inj hi; subst hi
  peel_bind h as i1 with hi1
  simp only [lift] at hi1; ok_inj hi1; subst hi1
  rcases ite_ok h with ⟨h1, h⟩ | ⟨-, h⟩
  · peel_bind h as i2 with hi2
    simp only [lift] at hi2; ok_inj hi2; subst hi2
    peel_bind h as i3 with hi3
    simp only [lift] at hi3; ok_inj hi3; subst hi3
    have h2 : d.o &&& m = v &&& m := of_decide_eq_true (Result.ok_injective h)
    have b1 : ((d.z ||| d.o) &&& m).bv = m.bv := by rw [h1]
    have b2 : (d.o &&& m).bv = (v &&& m).bv := by rw [h2]
    exact D.mask_is_sound (d := absD d) hx b1 b2
  · exact absurd (Result.ok_injective h) Bool.false_ne_true

/-- **`mask_not`**: the word differs from `v` under the mask. -/
theorem mask_not_ok {d : certcheck_derive.Dom} {m v : U64} {x : BitVec 64} (hx : (absD d).gam x)
    (h : certcheck_derive.mask_not d m v = ok true) : x &&& m.bv ≠ v.bv &&& m.bv := by
  unfold certcheck_derive.mask_not at h
  peel_bind h as i with hi
  simp only [lift] at hi; ok_inj hi; subst hi
  peel_bind h as i1 with hi1
  simp only [lift] at hi1; ok_inj hi1; subst hi1
  peel_bind h as i2 with hi2
  simp only [lift] at hi2; ok_inj hi2; subst hi2
  refine D.mask_not_sound (d := absD d) hx ?_
  rcases ite_ok h with ⟨h1, -⟩ | ⟨-, h⟩
  · exact .inl (u64_ne_zero h1)
  · peel_bind h as i3 with hi3
    simp only [lift] at hi3; ok_inj hi3; subst hi3
    peel_bind h as i4 with hi4
    simp only [lift] at hi4; ok_inj hi4; subst hi4
    exact .inr (u64_ne_zero (Result.ok_injective h))

/-- **`known`**: a domain with every bit known holds one word. -/
theorem known_ok {d : certcheck_derive.Dom} {k : U64} {x : BitVec 64} (hx : (absD d).gam x)
    (h : certcheck_derive.known d = ok (some k)) : x = k.bv := by
  unfold certcheck_derive.known at h
  peel_bind h as i with hi
  simp only [lift] at hi; ok_inj hi; subst hi
  rcases ite_ok h with ⟨h1, h⟩ | ⟨-, h⟩
  · peel_bind h as i1 with hi1
    simp only [lift] at hi1; ok_inj hi1; subst hi1
    rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
    · have hk : d.o = k := Option.some.inj (Result.ok_injective h)
      have b1 : (d.z ||| d.o).bv = ~~~0#64 := by rw [h1]; exact u64_max_bv
      rw [← hk]
      exact D.known_sound (d := absD d) hx b1
    · cases Result.ok_injective h
  · cases Result.ok_injective h

/-- **`word_ne`**: the word is not `k`. -/
theorem word_ne_ok {ρ : Nat → BitVec 64} {st : certcheck_derive.St} {n : U32}
    {d : certcheck_derive.Dom} {k : U64} (hx : ExOk ρ st) (hd : (absD d).gam (ρ n.val))
    (h : certcheck_derive.word_ne st n d k = ok true) : ρ n.val ≠ k.bv := by
  have ks := hcastI_toInt k
  have ku := u64_val k
  unfold certcheck_derive.word_ne at h
  peel_bind h as b with hb
  rcases ite_ok h with ⟨h1, -⟩ | ⟨-, h⟩
  · subst h1
    intro e
    exact mask_not_ok hd hb (by rw [e])
  peel_bind h as i with hi
  simp only [lift] at hi; ok_inj hi; subst hi
  rcases ite_ok h with ⟨h1, -⟩ | ⟨-, h⟩
  · have h1' : (UScalar.hcast .I64 k).val < d.slo.val := by
      first | exact h1 | exact (IScalar.lt_equiv _ _).mp h1
    exact D.word_ne_sound (d := absD d) hd (.inr (.inr (.inl (by rw [← ks]; exact h1'))))
  peel_bind h as i1 with hi1
  simp only [lift] at hi1; ok_inj hi1; subst hi1
  rcases ite_ok h with ⟨h1, -⟩ | ⟨-, h⟩
  · have h1' : d.shi.val < (UScalar.hcast .I64 k).val := by
      first | exact h1 | exact (IScalar.lt_equiv _ _).mp h1
    exact D.word_ne_sound (d := absD d) hd (.inr (.inr (.inr (.inl (by rw [← ks]; exact h1')))))
  rcases ite_ok h with ⟨h1, -⟩ | ⟨-, h⟩
  · have h1' : k.val < d.ulo.val := (UScalar.lt_equiv _ _).mp h1
    exact D.word_ne_sound (d := absD d) hd
      (.inr (.inr (.inr (.inr (.inl (by rw [← ku]; exact h1'))))))
  rcases ite_ok h with ⟨h1, -⟩ | ⟨-, h⟩
  · have h1' : d.uhi.val < k.val := (UScalar.lt_equiv _ _).mp h1
    exact D.word_ne_sound (d := absD d) hd
      (.inr (.inr (.inr (.inr (.inr (by rw [← ku]; exact h1'))))))
  exact not_excluded hx h

/-! ## Relations -/

/-- `swap` undone: `y (swap c) x` ⇒ `x c y`. -/
theorem dswap_back {c sc : U8} (h : certcheck_derive.swap c = ok sc) (hc9 : c.val ≤ 9)
    {x y : BitVec 64} (ht : CmpTrue sc y x) : CmpTrue c x y := by
  intro cond r hcs hr
  have hm := dswap_spec h hc9
  simp only [swapPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp <;> obtain ⟨e1, e2⟩ := hp <;>
    (rw [e1] at hcs
     simp only [condOfCode, Option.some.injEq] at hcs
     subst hcs
     refine ht _ r (by rw [e2]; rfl) ?_
     rw [← hr]
     first | rfl | simp [BeamcProofs.Sim.cmpCond, eq_comm])

theorem has_rel_mem {st : certcheck_derive.St} {c sc : U8} {x y : U32}
    (h : certcheck_derive.has_rel_loop st c x y sc false 0#usize = ok true) :
    (c, x, y) ∈ st.rel.val ∨ (sc, y, x) ∈ st.rel.val := by
  unfold certcheck_derive.has_rel_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : Bool × Usize) => q.1 = true → (c, x, y) ∈ st.rel.val ∨ (sc, y, x) ∈ st.rel.val)
    (fun (r : Bool) => r = true → (c, x, y) ∈ st.rel.val ∨ (sc, y, x) ∈ st.rel.val)
    ?_ ?_ _ _ (by intro e; cases e) h rfl
  · rintro ⟨f, i⟩ ⟨f', i'⟩ inv hb
    unfold certcheck_derive.has_rel_loop.body at hb
    dsimp only at hb inv ⊢
    hsplit hb
    · hsplit hb
      · simp at hb
      peel_bind hb as ⟨rc, a, b⟩ with hx
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as f1 with hf
      peel_bind hb as i3
      ok_inj hb; obtain ⟨rfl, rfl⟩ := hb
      intro e; subst e
      obtain ⟨hlt, he⟩ := BeamcCore.Opt.InterfProofs.vidx_ok _ _ _ hx
      have hm : (rc, a, b) ∈ st.rel.val := by rw [he]; exact List.getElem_mem hlt
      have key : (rc = c ∧ a = x ∧ b = y) ∨ (rc = sc ∧ a = y ∧ b = x) := by
        repeat' split at hf
        all_goals first
          | exact absurd (Result.ok_injective hf) Bool.false_ne_true
          | exact .inr ⟨‹_›, ‹_›, of_decide_eq_true (Result.ok_injective hf)⟩
          | exact .inl ⟨‹_›, ‹_›, ‹_›⟩
      rcases key with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact .inl hm
      · exact .inr hm
    · simp at hb
  · rintro ⟨f, i⟩ r inv hb
    unfold certcheck_derive.has_rel_loop.body at hb
    dsimp only at hb inv ⊢
    hsplit hb
    · hsplit hb
      · ok_inj hb; subst hb; exact inv
      peel_bind hb as ⟨rc, a, b⟩
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as f1
      peel_bind hb as i3
      simp at hb
    · ok_inj hb; subst hb; exact inv

/-- **`has_rel`**: a recorded relation (or its mirror) holds of the words. -/
theorem has_rel_ok {ρ : Nat → BitVec 64} {st : certcheck_derive.St} {c : U8} {x y : U32}
    (hr : RelOk ρ st) (hc : c.val ≤ 9) (h : certcheck_derive.has_rel st c x y = ok true) :
    CmpTrue c (ρ x.val) (ρ y.val) := by
  unfold certcheck_derive.has_rel at h
  peel_bind h as sc with hsc
  rcases has_rel_mem h with hm | hm
  · exact fun cond r => hr _ hm cond r
  · exact dswap_back hsc hc fun cond r => hr _ hm cond r

/-- `dom_of` under `WordSem`. -/
theorem dom_of_ws {ρ : Nat → BitVec 64} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_derive.St} {n : U32} {d : certcheck_derive.Dom} (ws : WordSem ρ ar)
    (hd : DomsOk ρ st) (h : certcheck_derive.dom_of ar st n = ok d) : (absD d).gam (ρ n.val) :=
  dom_of_gam hd (fun k => ws.imm n k) h

/-- **`words_eq`**: the two words are equal. -/
theorem words_eq_ok {ρ : Nat → BitVec 64} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_derive.St} {x y : U32} (ws : WordSem ρ ar) (hI : LitInv ρ st)
    (h : certcheck_derive.words_eq ar st x y = ok true) : ρ x.val = ρ y.val := by
  obtain ⟨hd, hx, hr⟩ := hI
  unfold certcheck_derive.words_eq at h
  rcases ite_ok h with ⟨rfl, -⟩ | ⟨-, h⟩
  · rfl
  peel_bind h as b with hb
  rcases ite_ok h with ⟨h1, -⟩ | ⟨-, h⟩
  · subst h1
    have ht := has_rel_ok hr (by simp [certcheck_derive.C_EQ]) hb
    exact of_decide_eq_true (ht .Eq _ (by simp [certcheck_derive.C_EQ, condOfCode]) rfl)
  peel_bind h as d with hd1
  peel_bind h as o with ho
  peel_bind h as d1 with hd2
  peel_bind h as o1 with ho1
  rcases o with _ | a
  · exact absurd (Result.ok_injective h) Bool.false_ne_true
  rcases o1 with _ | b1
  · exact absurd (Result.ok_injective h) Bool.false_ne_true
  have e : a = b1 := of_decide_eq_true (Result.ok_injective h)
  rw [known_ok (dom_of_ws ws hd hd1) ho, known_ok (dom_of_ws ws hd hd2) ho1, e]

/-- **`words_ne`**: the two words differ. -/
theorem words_ne_ok {ρ : Nat → BitVec 64} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_derive.St} {x y : U32} (ws : WordSem ρ ar) (hI : LitInv ρ st)
    (h : certcheck_derive.words_ne ar st x y = ok true) : ρ x.val ≠ ρ y.val := by
  obtain ⟨hd, hx, hr⟩ := hI
  unfold certcheck_derive.words_ne at h
  peel_bind h as b with hb
  rcases ite_ok h with ⟨h1, -⟩ | ⟨-, h⟩
  · subst h1
    have ht := has_rel_ok hr (by simp [certcheck_derive.C_NE]) hb
    exact of_decide_eq_true (ht .Ne _ (by simp [certcheck_derive.C_NE, condOfCode]) rfl)
  peel_bind h as dx with hdx
  peel_bind h as dy with hdy
  peel_bind h as o with ho
  peel_bind h as o1 with ho1
  have gx := dom_of_ws ws hd hdx
  have gy := dom_of_ws ws hd hdy
  rcases o with _ | a <;> rcases o1 with _ | b1
  · -- a bit known one on one side and zero on the other
    peel_bind h as i with hi
    simp only [lift] at hi; ok_inj hi; subst hi
    intro e
    rw [e] at gx
    have kx := gx.1
    have ky := gy.1
    simp only [absD] at kx ky
    rcases ite_ok h with ⟨h1, -⟩ | ⟨-, h⟩
    · apply u64_ne_zero h1
      show dx.o.bv &&& dy.z.bv = 0#64
      have m := KB.disjoint (KB.meet ky kx)
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      have := bit m j
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at this ⊢
      bcases [dx.o.bv.getLsbD j, dy.z.bv.getLsbD j]
    · peel_bind h as i1 with hi1
      simp only [lift] at hi1; ok_inj hi1; subst hi1
      apply u64_ne_zero (Result.ok_injective h)
      show dx.z.bv &&& dy.o.bv = 0#64
      have m := KB.disjoint (KB.meet ky kx)
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      have := bit m j
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at this ⊢
      bcases [dx.z.bv.getLsbD j, dy.o.bv.getLsbD j]
  · rw [known_ok gy ho1]; exact word_ne_ok hx gx h
  · rw [known_ok gx ho]; exact (word_ne_ok hx gy h).symm
  · rw [known_ok gx ho, known_ok gy ho1]
    intro e
    have e' : a = b1 := (UScalar.eq_equiv_bv_eq _ _).mpr e
    subst e'
    have := Result.ok_injective h
    simp at this

/-! ## Searches below the literals of `Γ` -/

/-- `n` lies below a literal of `Γ`. -/
def LitReach (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (g : certcheck_derive.Gamma) (n : Nat) : Prop :=
  ∃ p ∈ g.lits.v.val, Reaches (wArena ar) p.1.val n

theorem LitReach.kid {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {g : certcheck_derive.Gamma} {n : Nat}
    {nd : BeamcCore.Opt.ssa_sym.sym.Node} {k : U32} (h : LitReach ar g n)
    (hn : ar.nodes.val[n]? = some nd) (hd : decodeLeaf nd = none)
    (hv : isValueNode (ofExtracted nd) = false) (hk : k ∈ kidsW (ofExtracted nd)) :
    LitReach ar g k.val := by
  obtain ⟨p, hp, hr⟩ := h
  refine ⟨p, hp, .tail hr ⟨ofExtracted nd, ?_, hv, k, hk, rfl⟩⟩
  simp [wArena, hn, ofExtractedLeaf, hd]

theorem LitReach.of_prefix {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {g : certcheck_derive.Gamma}
    {n : Nat} (h : LitReach ar g n) (p : ar.nodes.val <+: ar'.nodes.val) : LitReach ar' g n := by
  obtain ⟨l, hl, hr⟩ := h
  exact ⟨l, hl, BeamcProofs.CertCheck.Live.Reaches.of_prefix (p.map _) hr⟩

/-- `list_push` adds at most the id given. -/
theorem list_push_ok {P : U32 → Prop} {out out' : alloc.vec.Vec U32} {n : U32}
    (h : certcheck_derive.list_push out n = ok out') (h0 : ∀ m ∈ out.val, P m) (hn : P n) :
    ∀ m ∈ out'.val, P m := by
  unfold certcheck_derive.list_push at h
  rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
  · dsimp only at h
    peel_bind h as b
    rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
    · ok_inj h; subst h; exact h0
    · intro m hm
      rw [BeamcProofs.Ssa.push_ok _ _ _ h] at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact h0 m hm
      · simp only [List.mem_singleton] at hm; subst hm; exact hn
  · ok_inj h; subst h; exact h0

theorem list_push2_ok {P : U32 → Prop} {out out' : alloc.vec.Vec U32} {a b : U32}
    (h : (do let o1 ← certcheck_derive.list_push out a; certcheck_derive.list_push o1 b) = ok out')
    (h0 : ∀ m ∈ out.val, P m) (ha : P a) (hb : P b) : ∀ m ∈ out'.val, P m := by
  obtain ⟨o1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  exact list_push_ok h (list_push_ok h1 h0 ha) hb

/-- `push_word_kids` stays below the literals. -/
theorem push_word_kids_ok {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {g : certcheck_derive.Gamma} {n : U32}
    {out out' : alloc.vec.Vec U32} (h : certcheck_derive.push_word_kids ar n out = ok out')
    (h0 : ∀ m ∈ out.val, LitReach ar g m.val) (hn : LitReach ar g n.val) :
    ∀ m ∈ out'.val, LitReach ar g m.val := by
  unfold certcheck_derive.push_word_kids at h
  obtain ⟨nd, hnd, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases node_in_ok hnd with e | rfl
  · cases nd <;> first
      | (have h' := Result.ok_injective h; subst h'; exact h0)
      | exact list_push2_ok (P := fun m => LitReach ar g m.val) h h0
          (hn.kid e rfl rfl (by simp [ofExtracted, kidsW]))
          (hn.kid e rfl rfl (by simp [ofExtracted, kidsW]))
      | exact list_push_ok (P := fun m => LitReach ar g m.val) h h0
          (hn.kid e rfl rfl (by simp [ofExtracted, kidsW]))
  · have h' := Result.ok_injective h; subst h'; exact h0

/-- `lit_operands`: the operands of `Γ`'s compares. -/
theorem lit_operands_ok {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {g : certcheck_derive.Gamma}
    {out out' : alloc.vec.Vec U32} (h : certcheck_derive.lit_operands ar g out = ok out')
    (h0 : ∀ m ∈ out.val, LitReach ar g m.val) : ∀ m ∈ out'.val, LitReach ar g m.val := by
  unfold certcheck_derive.lit_operands certcheck_derive.lit_operands_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : alloc.vec.Vec U32 × Usize) => ∀ m ∈ q.1.val, LitReach ar g m.val)
    (fun (r : alloc.vec.Vec U32) => ∀ m ∈ r.val, LitReach ar g m.val) ?_ ?_ _ _ h0 h
  · rintro ⟨o, i⟩ ⟨o', i'⟩ inv hb
    unfold certcheck_derive.lit_operands_loop.body at hb
    dsimp only at hb inv ⊢
    hsplit hb
    · peel_bind hb as ⟨i2, b1⟩ with hx
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as nd with hnd
      peel_bind hb as out1 with ho
      peel_bind hb as i3
      ok_inj hb; obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨hlt, he⟩ := BeamcCore.Opt.InterfProofs.vidx_ok _ _ _ hx
      have hl : LitReach ar g i2.val :=
        ⟨(i2, b1), by rw [he]; exact List.getElem_mem hlt, .refl⟩
      rcases node_in_ok hnd with e | rfl
      · cases nd <;> first
          | (have h' := Result.ok_injective ho; subst h'; exact inv)
          | exact list_push2_ok (P := fun m => LitReach ar g m.val) ho inv
              (hl.kid e rfl rfl (by simp [ofExtracted, kidsW]))
              (hl.kid e rfl rfl (by simp [ofExtracted, kidsW]))
      · have h' := Result.ok_injective ho; subst h'; exact inv
    · simp at hb
  · rintro ⟨o, i⟩ r inv hb
    unfold certcheck_derive.lit_operands_loop.body at hb
    dsimp only at hb inv ⊢
    hsplit hb
    · peel_bind hb as ⟨i2, b1⟩
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as nd
      peel_bind hb as out1
      peel_bind hb as i3
      simp at hb
    · ok_inj hb; subst hb; exact inv

theorem new_reach {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {g : certcheck_derive.Gamma} :
    ∀ m ∈ (alloc.vec.Vec.new U32).val, LitReach ar g m.val := by
  intro m hm; simp at hm

set_option maxHeartbeats 1000000 in
/-- **`find_term_cmp`**: the node found lies below a literal of `Γ`. (`row_cmp` re-reads the node,
so its shape is not restated.) -/
theorem find_term_cmp_ok {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {g : certcheck_derive.Gamma}
    {wa wb r : U32} (h : certcheck_derive.find_term_cmp ar g wa wb = ok r)
    (hr : r ≠ ssa_sym.sym.NONE) : LitReach ar g r.val := by
  unfold certcheck_derive.find_term_cmp at h
  obtain ⟨todo, ht, h⟩ := (bind_eq_ok _ _ _).mp h
  unfold certcheck_derive.find_term_cmp_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : certcheck_derive.Gamma × alloc.vec.Vec U32 × U32 × Usize) =>
      (∀ m ∈ q.2.1.val, LitReach ar g m.val) ∧
        (q.2.2.1 ≠ ssa_sym.sym.NONE → LitReach ar g q.2.2.1.val))
    (fun (r : U32) => r ≠ ssa_sym.sym.NONE → LitReach ar g r.val) ?_ ?_ _ _
    ⟨lit_operands_ok ht new_reach, fun e => absurd rfl e⟩ h hr
  · rintro ⟨g0, todo, found, i⟩ ⟨g1, todo', found', i'⟩ ⟨inv, invf⟩ hb
    unfold certcheck_derive.find_term_cmp_loop.body at hb
    dsimp only at hb inv invf ⊢
    hsplit hb
    · hsplit hb
      · hsplit hb
        · peel_bind hb as n with hx
          peel_bind hb as n1
          peel_bind hb as o
          peel_bind hb as ⟨g2, hit⟩
          try simp only [uncurry_apply_pair] at hb
          peel_bind hb as ⟨t1, f1⟩ with hq
          try simp only [uncurry_apply_pair] at hb
          peel_bind hb as i2
          ok_inj hb; obtain ⟨-, rfl, rfl, -⟩ := hb
          obtain ⟨hlt, he⟩ := BeamcCore.Opt.InterfProofs.vidx_ok _ _ _ hx
          have hn : LitReach ar g n.val := inv n (by rw [he]; exact List.getElem_mem hlt)
          rcases ite_ok hq with ⟨-, hq⟩ | ⟨-, hq⟩
          · ok_inj hq; obtain ⟨rfl, rfl⟩ := hq; exact ⟨inv, fun _ => hn⟩
          · obtain ⟨t2, ht2, hq⟩ := (bind_eq_ok _ _ _).mp hq
            ok_inj hq; obtain ⟨rfl, rfl⟩ := hq
            exact ⟨push_word_kids_ok ht2 inv hn, invf⟩
        · simp at hb
      · simp at hb
    · simp at hb
  · rintro ⟨g0, todo, found, i⟩ r ⟨inv, invf⟩ hb
    unfold certcheck_derive.find_term_cmp_loop.body at hb
    dsimp only at hb inv invf ⊢
    hsplit hb
    · hsplit hb
      · hsplit hb
        · peel_bind hb as n
          peel_bind hb as n1
          peel_bind hb as o
          peel_bind hb as ⟨g2, hit⟩
          try simp only [uncurry_apply_pair] at hb
          peel_bind hb as ⟨t1, f1⟩
          try simp only [uncurry_apply_pair] at hb
          peel_bind hb as i2
          simp at hb
        · ok_inj hb; subst hb; exact invf
      · ok_inj hb; subst hb; exact invf
    · ok_inj hb; subst hb; exact invf

/-! ## Loads of the epoch -/

theorem i64_zero_bv : (0#i64 : I64).bv = 0#64 := by first | rfl | decide | simp

theorem wneg_bv {x r : I64} (h : core.num.I64.wrapping_neg x = ok r) : r.bv = -x.bv := by
  unfold core.num.I64.wrapping_neg at h
  rw [← Result.ok_injective h]

theorem hcastI_bv (k : U64) : (UScalar.hcast .I64 k).bv = k.bv := by
  rw [UScalar.hcast_bv_eq]; simp

set_option maxHeartbeats 2000000 in
/-- **`base_off`**: the address is the base plus the offset. -/
theorem base_off_ok {ρ : Nat → BitVec 64} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {a b : U32} {i : I64}
    (ws : WordSem ρ ar) (h : certcheck_derive.base_off ar a = ok (b, i)) :
    ρ a.val = ρ b.val + i.bv := by
  have self : (ok (a, 0#i64) : Result (U32 × I64)) = ok (b, i) → ρ a.val = ρ b.val + i.bv := by
    intro e
    have e := Result.ok_injective e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ((congrArg (fun t => ρ a.val + t) i64_zero_bv).trans (BitVec.add_zero _)).symm
  unfold certcheck_derive.base_off at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases node_in_ok hn with en | rfl
  swap
  · exact self h
  cases n
  case Add x k =>
    obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases node_in_ok hn1 with ek | rfl
    swap
    · exact self h
    cases n1
    case Imm c =>
      obtain ⟨j, hj, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [lift] at hj; ok_inj hj; subst hj
      ok_inj h; obtain ⟨rfl, rfl⟩ := h
      rw [ws.add _ _ _ en, ws.imm _ _ ek]
      exact congrArg (fun t => ρ x.val + t) (hcastI_bv c).symm
    all_goals exact self h
  case Sub x k =>
    obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases node_in_ok hn1 with ek | rfl
    swap
    · exact self h
    cases n1
    case Imm c =>
      obtain ⟨j, hj, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [lift] at hj; ok_inj hj; subst hj
      obtain ⟨j1, hj1, h⟩ := (bind_eq_ok _ _ _).mp h
      ok_inj h; obtain ⟨rfl, rfl⟩ := h
      rw [ws.sub _ _ _ en, ws.imm _ _ ek, wneg_bv hj1, BitVec.sub_eq_add_neg]
      exact congrArg (fun t => ρ x.val + -t) (hcastI_bv c).symm
    all_goals exact self h
  all_goals exact self h

/-- `x` is a load of the epoch at `w + off`. -/
def LoadAt (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (g : certcheck_derive.Gamma) (x w : U32) (off : I64) :
    Prop :=
  ∃ a, ar.nodes.val[x.val]? = some (.Load a g.epoch) ∧
    ∀ ρ, WordSem ρ ar → ρ a.val = ρ w.val + off.bv

theorem load_at_ok {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {g : certcheck_derive.Gamma} {x w : U32}
    {off : I64} (h : certcheck_derive.load_at ar g x w off = ok true) : LoadAt ar g x w off := by
  unfold certcheck_derive.load_at at h
  rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
  · exact absurd (Result.ok_injective h) Bool.false_ne_true
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases node_in_ok hn with en | rfl
  swap
  · exact absurd (Result.ok_injective h) Bool.false_ne_true
  cases n
  case Load a e =>
    rcases ite_ok h with ⟨ee, h2⟩ | ⟨-, h⟩
    · obtain ⟨p, hp, h3⟩ := (bind_eq_ok _ _ _).mp h2
      have e := BeamcProofs.CertCheck.MemReadSem.pair_eq_true h3
      subst e
      subst ee
      exact ⟨a, en, fun ρ ws => base_off_ok ws hp⟩
    · exact absurd (Result.ok_injective h) Bool.false_ne_true
  all_goals exact absurd (Result.ok_injective h) Bool.false_ne_true

/-- **`pick`**: a load it finds is one of the epoch at `w + off`. -/
theorem pick_ok {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {g : certcheck_derive.Gamma} {hint w r : U32}
    {off : I64} (h : certcheck_derive.pick ar g hint w off = ok r) (hr : r ≠ ssa_sym.sym.NONE) :
    LoadAt ar g r w off := by
  unfold certcheck_derive.pick at h
  rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
  · obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases ite_ok h with ⟨hb1, h2⟩ | ⟨-, h⟩
    · rw [hb1] at hb
      rw [← Result.ok_injective h2]; exact load_at_ok hb
    · exact absurd (Result.ok_injective h).symm hr
  obtain ⟨todo, -, h⟩ := (bind_eq_ok _ _ _).mp h
  unfold certcheck_derive.pick_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : alloc.vec.Vec U32 × U32 × Usize) => q.2.1 ≠ ssa_sym.sym.NONE → LoadAt ar g q.2.1 w off)
    (fun (r : U32) => r ≠ ssa_sym.sym.NONE → LoadAt ar g r w off) ?_ ?_ _ _
    (fun e => absurd rfl e) h hr
  · rintro ⟨todo, found, i⟩ ⟨todo', found', i'⟩ inv hb
    unfold certcheck_derive.pick_loop.body at hb
    dsimp only at hb inv ⊢
    hsplit hb
    · hsplit hb
      · hsplit hb
        · peel_bind hb as n
          peel_bind hb as b with hl
          peel_bind hb as ⟨t1, f1⟩ with hq
          try simp only [uncurry_apply_pair] at hb
          peel_bind hb as i2
          ok_inj hb; obtain ⟨-, rfl, -⟩ := hb
          rcases ite_ok hq with ⟨h1, hq2⟩ | ⟨-, hq⟩
          · rw [h1] at hl
            ok_inj hq2; obtain ⟨-, rfl⟩ := hq2; exact fun _ => load_at_ok hl
          · obtain ⟨t2, -, hq⟩ := (bind_eq_ok _ _ _).mp hq
            ok_inj hq; obtain ⟨-, rfl⟩ := hq
            exact inv
        · simp at hb
      · simp at hb
    · simp at hb
  · rintro ⟨todo, found, i⟩ r inv hb
    unfold certcheck_derive.pick_loop.body at hb
    dsimp only at hb inv ⊢
    hsplit hb
    · hsplit hb
      · hsplit hb
        · peel_bind hb as n
          peel_bind hb as b
          peel_bind hb as ⟨t1, f1⟩
          try simp only [uncurry_apply_pair] at hb
          peel_bind hb as i2
          simp at hb
        · ok_inj hb; subst hb; exact inv
      · ok_inj hb; subst hb; exact inv
    · ok_inj hb; subst hb; exact inv

/-! ## Expansion -/

/-- **`word`**: a word it answers is `wexpand`'s over `Γ`'s literals and alive leaves. -/
theorem word_ok {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {g : certcheck_derive.Gamma} {v w : U32}
    {work work' : U64} (h : certcheck_derive.word ar g v work = ok (w, ar', work'))
    (hw : w ≠ ssa_sym.sym.NONE) :
    ∃ work1, certcheck_word.wexpand ar g.lits (alloc.vec.Vec.deref g.alive) v g.epoch work
      = ok (w, ar', work1) := by
  have none_ne : ∀ {a : BeamcCore.Opt.ssa_sym.sym.Arena} {k : U64},
      (ok (ssa_sym.sym.NONE, a, k) : Result (U32 × BeamcCore.Opt.ssa_sym.sym.Arena × U64))
        = ok (w, ar', work') → False := by
    intro a k e
    have e := Result.ok_injective e
    simp only [Prod.mk.injEq] at e
    exact hw e.1.symm
  unfold certcheck_derive.word at h
  rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
  · exact (none_ne h).elim
  dsimp only at h
  obtain ⟨⟨w1, ar1, work1⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  try simp only [uncurry_apply_pair] at h
  rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
  · exact (none_ne h).elim
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
  · obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
    · exact (none_ne h).elim
    · ok_inj h; obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨work1, hx⟩
  · exact (none_ne h).elim

end BeamcProofs.RouteB.Derive
