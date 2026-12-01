/-
Exception-freedom, part 3: `compute_nothrow_from_summaries`, the reverse call graph (CSR phases 1-3).
-/
import BeamcProofs.Opt.Nothrow.Fixpoint

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcCore.Opt.NothrowProofs
open BeamcCore.Opt

/-! ## `compute_nothrow_from_summaries` -/

section FromSummaries
variable (ss : List mach.NothrowSummary)

/-- Callees of function `i` (as naturals). -/
def cl (i : Nat) : List Nat := (ss.getD i dflt).callees.val.map (·.val)

/-- Prefix sum `f 0 + … + f (i-1)`. -/
def R (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => R f i + f i

/-- Edges into `c` from rows `< i`, plus from the first `k` callees of row `i`. -/
def pc (i k c : Nat) : Nat := R (fun i' => (cl ss i').count c) i + ((cl ss i).take k).count c

/-- In-degree of `c` (edges from all `n` rows). -/
def cnt (n c : Nat) : Nat := R (fun i => (cl ss i).count c) n

/-- Start of `c`'s caller slice. -/
def start (n c : Nat) : Nat := R (cnt ss n) c

/-- Total number of callee entries. -/
def tot (n : Nat) : Nat := R (fun i => (cl ss i).length) n

end FromSummaries

theorem R_mono (f : Nat → Nat) {i j : Nat} (h : i ≤ j) : R f i ≤ R f j := by
  induction j with
  | zero => simp at h; subst h; rfl
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · have := ih (by omega); simp only [R]; omega
    · subst h; rfl

theorem R_le (f g : Nat → Nat) (h : ∀ i, f i ≤ g i) (n : Nat) : R f n ≤ R g n := by
  induction n with
  | zero => simp [R]
  | succ n ih => simp only [R]; have := h n; omega

theorem R_add_le (f : Nat → Nat) (i j : Nat) (h : i < j) : R f i + f i ≤ R f j := by
  have := R_mono f (show i + 1 ≤ j by omega); simpa [R] using this

theorem count_le_len (l : List Nat) (c : Nat) : l.count c ≤ l.length := List.count_le_length

theorem pc_le_tot (ss : List mach.NothrowSummary) (n i k c : Nat) (hi : i < n) :
    pc ss i k c ≤ tot ss n := by
  unfold pc tot
  have h1 : R (fun i' => (cl ss i').count c) i ≤ R (fun i => (cl ss i).length) i :=
    R_le _ _ (fun _ => count_le_len _ _) i
  have h2 : ((cl ss i).take k).count c ≤ (cl ss i).length :=
    le_trans (count_le_len _ _) (by simp)
  have h3 := R_add_le (fun i => (cl ss i).length) i n hi
  omega

theorem pc_succ (ss : List mach.NothrowSummary) (i k c : Nat) (hk : k < (cl ss i).length) :
    pc ss i (k + 1) c = pc ss i k c + (if (cl ss i)[k] = c then 1 else 0) := by
  unfold pc
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.count_append,
    List.count_singleton]
  by_cases h : (cl ss i)[k] = c
  · simp [h]; omega
  · simp [h]

theorem pc_full (ss : List mach.NothrowSummary) (i c : Nat) :
    pc ss i (cl ss i).length c = pc ss (i + 1) 0 c := by
  simp [pc, R]

theorem pc_zero_eq (ss : List mach.NothrowSummary) (n c : Nat) : pc ss n 0 c = cnt ss n c := by
  simp [pc, cnt]

/-- Value of a `u32` vector entry (0 out of range). -/
def dv (v : alloc.vec.Vec Std.U32) (j : Nat) : Nat := (v.val.getD j 0#u32).val

theorem dv_eq (v : alloc.vec.Vec Std.U32) (j : Nat) (h : j < v.val.length) : dv v j = (v.val[j]'h).val := by
  simp [dv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem dv_set (v : alloc.vec.Vec Std.U32) (j : Usize) (x : Std.U32) (j' : Nat) :
    dv (alloc.vec.Vec.set v j x) j' = if j' = j.val ∧ j.val < v.val.length then x.val else dv v j' := by
  simp only [dv, alloc.vec.Vec.set_val_eq, List.getD_eq_getElem?_getD]
  by_cases h : j' = j.val
  · subst h
    by_cases h2 : j.val < v.val.length
    · simp [List.getElem?_set_self h2, h2]
    · simp [h2, List.getElem?_eq_none (show v.val.length ≤ j.val by omega)]
  · simp [h, List.getElem?_set_ne (Ne.symm h)]

theorem cl_eq (ss : List mach.NothrowSummary) (i : Nat) (h : i < ss.length) :
    cl ss i = (ss[i]'h).callees.val.map (·.val) := by
  simp [cl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- Phase 1, inner loop: counting the in-range callees of one row into `deg[c+1]`. -/
theorem p1_inner (sums : Slice mach.NothrowSummary) (n : Usize) (hn : n.val = sums.val.length)
    (hE : tot sums.val n.val ≤ U32.max) (i : Nat) (hi : i < n.val) (cs : alloc.vec.Vec Std.U32)
    (hcs : cl sums.val i = cs.val.map (·.val)) :
    ∀ m (k : Usize) (deg : alloc.vec.Vec Std.U32), cs.val.length - k.val = m → k.val ≤ cs.val.length →
      deg.val.length = n.val + 1 → dv deg 0 = 0 → (∀ c < n.val, dv deg (c + 1) = pc sums.val i k.val c) →
      ∃ deg', mach.compute_nothrow_from_summaries_loop0_loop0 n deg cs k = ok deg' ∧
        deg'.val.length = n.val + 1 ∧ dv deg' 0 = 0 ∧
        ∀ c < n.val, dv deg' (c + 1) = pc sums.val (i + 1) 0 c := by
  have hlen : (cl sums.val i).length = cs.val.length := by rw [hcs]; simp
  intro m
  induction m with
  | zero =>
    intro k deg hm hk hd h0 hpc
    refine ⟨deg, ?_, hd, h0, fun c hc => by rw [hpc c hc, show k.val = (cl sums.val i).length by omega, pc_full]⟩
    unfold mach.compute_nothrow_from_summaries_loop0_loop0; rw [loop.eq_1]
    have : ¬ k < alloc.vec.Vec.len cs := by scalar_tac
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop0_loop0.body, iteF this]
    simp
  | succ m ih =>
    intro k deg hm hk hd h0 hpc
    unfold mach.compute_nothrow_from_summaries_loop0_loop0; rw [loop.eq_1]
    have hlt : k.val < cs.val.length := by omega
    obtain ⟨k1, hk1, hk1v⟩ := usucc k (by scalar_tac)
    have hc : k < alloc.vec.Vec.len cs := by scalar_tac
    have hx : (cl sums.val i)[k.val]'(by omega) = (cs.val[k.val]'hlt).val := by simp [hcs]
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop0_loop0.body, iteT hc, vidx _ _ hlt]
    simp only [bind_tc_eq, bind_ok, lift]
    have ih' := fun deg => ih k1 deg (by omega) (by omega)
    unfold mach.compute_nothrow_from_summaries_loop0_loop0 at ih'
    by_cases hcn : UScalar.cast .Usize (cs.val[k.val]'hlt) < n
    · have hcv : (cs.val[k.val]'hlt).val < n.val := by scalar_tac
      obtain ⟨c1, hc1, hc1v⟩ := usucc (UScalar.cast .Usize (cs.val[k.val]'hlt)) (by scalar_tac)
      have hc1v' : c1.val = (cs.val[k.val]'hlt).val + 1 := by simpa using hc1v
      rw [iteT hcn, hc1, bind_ok, vidx_mut _ _ (by omega), bind_ok]
      have hcur : (deg.val[c1.val]'(by omega)).val = pc sums.val i k.val (cs.val[k.val]'hlt).val := by
        rw [← dv_eq, hc1v']; exact hpc _ hcv
      have hbound := pc_le_tot sums.val n.val i (k.val + 1) (cs.val[k.val]'hlt).val hi
      rw [pc_succ _ _ _ _ (by omega), hx] at hbound
      simp only [↓reduceIte] at hbound
      obtain ⟨v1, hv1, hv1v⟩ := uadd (deg.val[c1.val]'(by omega)) 1#u32 (by simp; omega)
      simp only [uncurry_apply_pair, hv1, bind_ok, hk1]
      obtain ⟨deg', h1, h2, h3, h4⟩ := ih' (alloc.vec.Vec.set deg c1 v1) (by simp [alloc.vec.Vec.set_val_eq, hd])
        (by rw [dv_set, iteF (by omega)]; exact h0)
        (by
          intro c hc
          rw [dv_set, hk1v, pc_succ _ _ _ _ (by omega), hx]
          by_cases e : c = (cs.val[k.val]'hlt).val
          · subst e
            rw [iteT ⟨by omega, by omega⟩, hv1v, hcur, iteT rfl]; simp
          · rw [iteF (by omega), iteF (Ne.symm e)]; simp [hpc c hc])
      exact ⟨deg', h1, h2, h3, h4⟩
    · rw [iteF hcn]
      simp only [bind_ok, hk1]
      have hcv : ¬ (cs.val[k.val]'hlt).val < n.val := by scalar_tac
      obtain ⟨deg', h1, h2, h3, h4⟩ := ih' deg hd h0 (by
          intro c hc
          rw [hk1v, pc_succ _ _ _ _ (by omega), hx, hpc c hc]
          rw [iteF (by omega)]; rfl)
      exact ⟨deg', h1, h2, h3, h4⟩

/-- Phase 1, outer loop: `deg[c+1]` is the in-degree of `c`. -/
theorem p1_outer (sums : Slice mach.NothrowSummary) (n : Usize) (hn : n.val = sums.val.length)
    (hE : tot sums.val n.val ≤ U32.max) :
    ∀ m (i : Usize) (deg : alloc.vec.Vec Std.U32), n.val - i.val = m → i.val ≤ n.val →
      deg.val.length = n.val + 1 → dv deg 0 = 0 → (∀ c < n.val, dv deg (c + 1) = pc sums.val i.val 0 c) →
      ∃ deg', mach.compute_nothrow_from_summaries_loop0 sums n deg i = ok deg' ∧
        deg'.val.length = n.val + 1 ∧ dv deg' 0 = 0 ∧ ∀ c < n.val, dv deg' (c + 1) = cnt sums.val n.val c := by
  intro m
  induction m with
  | zero =>
    intro i deg hm hi hd h0 hpc
    refine ⟨deg, ?_, hd, h0, fun c hc => by rw [hpc c hc, show i.val = n.val by omega, pc_zero_eq]⟩
    unfold mach.compute_nothrow_from_summaries_loop0; rw [loop.eq_1]
    have : ¬ i < n := by scalar_tac
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop0.body, iteF this]
    simp
  | succ m ih =>
    intro i deg hm hi hd h0 hpc
    unfold mach.compute_nothrow_from_summaries_loop0; rw [loop.eq_1]
    have hlt : i.val < n.val := by omega
    obtain ⟨i1, hi1, hi1v⟩ := usucc i (by scalar_tac)
    have hc : i < n := by scalar_tac
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop0.body, iteT hc, sidx _ _ (by omega)]
    simp only [bind_tc_eq, bind_ok]
    obtain ⟨deg1, e1, e2, e3, e4⟩ := p1_inner sums n hn hE i.val hlt (sums.val[i.val]'(by omega)).callees
      (cl_eq _ _ _) _ 0#usize deg rfl (by simp) hd h0 (by
        intro c hc'; rw [hpc c hc']; simp [pc])
    rw [e1, bind_ok, hi1, bind_ok]
    have ih' := ih i1 deg1 (by omega) (by omega) e2 e3 (by rw [hi1v]; exact e4)
    unfold mach.compute_nothrow_from_summaries_loop0 at ih'
    simpa using ih'

theorem countP_lt_succ (l : List Nat) (c : Nat) :
    l.countP (· < c + 1) = l.countP (· < c) + l.count c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.count_cons, ih, beq_iff_eq, decide_eq_true_eq]
    by_cases h1 : a < c
    · simp [h1, show a < c + 1 by omega, show a ≠ c by omega]; omega
    · by_cases h2 : a = c
      · subst h2; simp; omega
      · simp [h1, h2, show ¬ a < c + 1 by omega]

theorem R_countP (l : List Nat) (c : Nat) : R (fun c' => l.count c') c = l.countP (· < c) := by
  induction c with
  | zero => simp [R]
  | succ c ih => simp only [R, ih, countP_lt_succ]

theorem R_swap (f : Nat → Nat → Nat) (n c : Nat) :
    R (fun c' => R (fun i => f i c') n) c = R (fun i => R (fun c' => f i c') c) n := by
  induction c with
  | zero => simp [R]; induction n with
    | zero => rfl
    | succ n ih => simp [R, ih]
  | succ c ih =>
    simp only [R, ih]
    clear ih
    induction n with
    | zero => simp [R]
    | succ n ih => simp only [R]; omega

theorem start_le_tot (ss : List mach.NothrowSummary) (n c : Nat) : start ss n c ≤ tot ss n := by
  unfold start cnt tot
  rw [R_swap (fun i c' => (cl ss i).count c')]
  apply R_le
  intro i
  rw [R_countP]
  exact List.countP_le_length

theorem start_succ (ss : List mach.NothrowSummary) (n c : Nat) : start ss n (c + 1) = start ss n c + cnt ss n c := rfl

/-- Phase 2: exclusive prefix sums, `deg[c] = start c`. -/
theorem p2 (ss : List mach.NothrowSummary) (n : Usize) (hE : tot ss n.val ≤ U32.max) (hsmall : n.val < Usize.max) :
    ∀ m (c : Usize) (deg : alloc.vec.Vec Std.U32), n.val - c.val = m → c.val ≤ n.val →
      deg.val.length = n.val + 1 → (∀ j ≤ c.val, dv deg j = start ss n.val j) →
      (∀ j, c.val < j → j ≤ n.val → dv deg j = cnt ss n.val (j - 1)) →
      ∃ deg', mach.compute_nothrow_from_summaries_loop1 n deg c = ok deg' ∧
        deg'.val.length = n.val + 1 ∧ ∀ j ≤ n.val, dv deg' j = start ss n.val j := by
  intro m
  induction m with
  | zero =>
    intro c deg hm hc hd hlo hhi
    refine ⟨deg, ?_, hd, fun j hj => hlo j (by omega)⟩
    unfold mach.compute_nothrow_from_summaries_loop1; rw [loop.eq_1]
    have : ¬ c < n := by scalar_tac
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop1.body, iteF this]
    simp
  | succ m ih =>
    intro c deg hm hc hd hlo hhi
    unfold mach.compute_nothrow_from_summaries_loop1; rw [loop.eq_1]
    have hlt : c.val < n.val := by omega
    obtain ⟨c1, hc1, hc1v⟩ := usucc c (by scalar_tac)
    have hcc : c < n := by scalar_tac
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop1.body, iteT hcc, vidx _ _ (by omega)]
    simp only [bind_tc_eq, bind_ok, hc1]
    rw [vidx_mut _ _ (by omega)]
    simp only [bind_ok, uncurry_apply_pair]
    have e1 : (deg.val[c.val]'(by omega)).val = start ss n.val c.val := by rw [← dv_eq]; exact hlo _ le_rfl
    have e2 : (deg.val[c1.val]'(by omega)).val = cnt ss n.val c.val := by
      rw [← dv_eq, hhi _ (by omega) (by omega)]; congr 1; omega
    have hb := start_le_tot ss n.val (c.val + 1)
    rw [start_succ] at hb
    obtain ⟨v, hv, hvv⟩ := uadd (deg.val[c1.val]'(by omega)) (deg.val[c.val]'(by omega)) (by simp; omega)
    rw [hv, bind_ok]
    have ih' := ih c1 (alloc.vec.Vec.set deg c1 v) (by omega) (by omega) (by simp [alloc.vec.Vec.set_val_eq, hd])
      (by
        intro j hj
        rw [dv_set]
        by_cases e : j = c1.val
        · rw [iteT ⟨e, by omega⟩, hvv, e1, e2, e, hc1v, start_succ]; omega
        · rw [iteF (fun h => e h.1)]; exact hlo j (by omega))
      (by
        intro j hj1 hj2
        rw [dv_set, iteF (fun h => by omega)]
        exact hhi j (by omega) hj2)
    unfold mach.compute_nothrow_from_summaries_loop1 at ih'
    simpa using ih'

theorem cast_val {src : UScalarTy} (tgt : UScalarTy) (x : UScalar src) (h : x.val ≤ UScalar.max tgt) :
    (UScalar.cast tgt x).val = x.val := by
  obtain ⟨y, hy, hv⟩ := (spec_iff_ok _ _).1 (UScalar.cast_inBounds_spec tgt x h)
  simp [lift] at hy; subst hy; exact hv

theorem start_mono (ss : List mach.NothrowSummary) (n : Nat) {a b : Nat} (h : a ≤ b) :
    start ss n a ≤ start ss n b := R_mono _ h

theorem pc_le_cnt (ss : List mach.NothrowSummary) (n i k c : Nat) (hi : i < n) :
    pc ss i k c ≤ cnt ss n c := by
  have h1 : ((cl ss i).take k).count c ≤ (cl ss i).count c := (List.take_sublist _ _).count_le _
  have h2 := R_mono (fun i' => (cl ss i').count c) (show i + 1 ≤ n by omega)
  simp only [pc, cnt, R] at h2 ⊢
  omega

/-- Caller slots of distinct `(c, j)` never collide. -/
theorem slot_ne (ss : List mach.NothrowSummary) (n c c' j j' : Nat)
    (hj : j < cnt ss n c) (hj' : j' < cnt ss n c') (hne : ¬ (c = c' ∧ j = j')) :
    start ss n c + j ≠ start ss n c' + j' := by
  rcases Nat.lt_trichotomy c c' with h | h | h
  · have := start_mono ss n (show c + 1 ≤ c' by omega)
    rw [start_succ] at this; omega
  · subst h; omega
  · have := start_mono ss n (show c' + 1 ≤ c by omega)
    rw [start_succ] at this; omega

/-- Invariant of phase 3 (filling the reverse call graph) after the edges of rows `< i` and the
first `k` callees of row `i`. -/
def P3 (ss : List mach.NothrowSummary) (n i k : Nat) (fill callers : alloc.vec.Vec Std.U32) : Prop :=
  fill.val.length = n ∧ callers.val.length = start ss n n ∧
  (∀ c < n, dv fill c = pc ss i k c) ∧
  (∀ c < n, ∀ j < dv fill c, dv callers (start ss n c + j) < n ∧ c ∈ cl ss (dv callers (start ss n c + j))) ∧
  (∀ g c, c < n → (g < i ∧ c ∈ cl ss g ∨ g = i ∧ c ∈ (cl ss i).take k) →
    ∃ j < dv fill c, dv callers (start ss n c + j) = g)

theorem p3_inner (sums : Slice mach.NothrowSummary) (n : Usize) (hn : n.val = sums.val.length)
    (hE : tot sums.val n.val ≤ U32.max) (hsmall : n.val < U32.max)
    (deg : alloc.vec.Vec Std.U32) (hd : deg.val.length = n.val + 1)
    (hdeg : ∀ j ≤ n.val, dv deg j = start sums.val n.val j)
    (i : Usize) (hi : i.val < n.val) (cs : alloc.vec.Vec Std.U32) (hcs : cl sums.val i.val = cs.val.map (·.val)) :
    ∀ m (k : Usize) fill callers, cs.val.length - k.val = m → k.val ≤ cs.val.length →
      P3 sums.val n.val i.val k.val fill callers →
      ∃ fill' callers', mach.compute_nothrow_from_summaries_loop2_loop0 n deg i fill callers cs k
          = ok (fill', callers') ∧ P3 sums.val n.val (i.val + 1) 0 fill' callers' := by
  have hlen : (cl sums.val i.val).length = cs.val.length := by rw [hcs]; simp
  intro m
  induction m with
  | zero =>
    intro k fill callers hm hk hP
    refine ⟨fill, callers, ?_, ?_⟩
    · unfold mach.compute_nothrow_from_summaries_loop2_loop0; rw [loop.eq_1]
      have : ¬ k < alloc.vec.Vec.len cs := by scalar_tac
      dsimp only
      rw [mach.compute_nothrow_from_summaries_loop2_loop0.body, iteF this]
      simp
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hP
      have hk' : k.val = (cl sums.val i.val).length := by omega
      refine ⟨h1, h2, fun c hc => by rw [h3 c hc, hk', pc_full], h4, ?_⟩
      intro g c hc hg
      apply h5 g c hc
      rcases hg with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
      · by_cases e : g = i.val
        · subst e; right; exact ⟨rfl, by rw [hk', List.take_length]; exact hg2⟩
        · left; exact ⟨by omega, hg2⟩
      · simp at hg2
  | succ m ih =>
    intro k fill callers hm hk hP
    obtain ⟨h1, h2, h3, h4, h5⟩ := hP
    unfold mach.compute_nothrow_from_summaries_loop2_loop0; rw [loop.eq_1]
    have hlt : k.val < cs.val.length := by omega
    obtain ⟨k1, hk1, hk1v⟩ := usucc k (by scalar_tac)
    have hc : k < alloc.vec.Vec.len cs := by scalar_tac
    have hx : (cl sums.val i.val)[k.val]'(by omega) = (cs.val[k.val]'hlt).val := by simp [hcs]
    have htake : (cl sums.val i.val).take (k.val + 1) = (cl sums.val i.val).take k.val ++ [(cs.val[k.val]'hlt).val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), hx]; rfl
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop2_loop0.body, iteT hc, vidx _ _ hlt]
    simp only [bind_tc_eq, bind_ok, lift]
    have ih' := fun fill callers => ih k1 fill callers (by omega) (by omega)
    unfold mach.compute_nothrow_from_summaries_loop2_loop0 at ih'
    dsimp only at ih'
    simp only [hk1v] at ih'
    set x := cs.val[k.val]'hlt with hxdef
    by_cases hcn : UScalar.cast .Usize x < n
    · have hcv : x.val < n.val := by scalar_tac
      have hcast : (UScalar.cast .Usize x).val = x.val := by simp
      rw [iteT hcn, vidx _ _ (by rw [hcast]; omega), vidx _ _ (by rw [hcast]; omega), bind_ok, bind_ok]
      have ed : (deg.val[(UScalar.cast .Usize x).val]'(by rw [hcast]; omega)).val = start sums.val n.val x.val := by
        rw [← dv_eq, hcast]; exact hdeg _ (by omega)
      have ef : (fill.val[(UScalar.cast .Usize x).val]'(by rw [hcast]; omega)).val = pc sums.val i.val k.val x.val := by
        rw [← dv_eq, hcast]; exact h3 _ hcv
      have hpc1 := pc_le_cnt sums.val n.val i.val (k.val + 1) x.val hi
      rw [pc_succ _ _ _ _ (by omega), hx] at hpc1
      simp only [↓reduceIte] at hpc1
      have hst := start_le_tot sums.val n.val (x.val + 1)
      rw [start_succ] at hst
      have hstn := start_mono sums.val n.val (show x.val + 1 ≤ n.val by omega)
      rw [start_succ] at hstn
      obtain ⟨s5, hs5, hs5v⟩ := uadd (deg.val[(UScalar.cast .Usize x).val]'(by rw [hcast]; omega))
        (fill.val[(UScalar.cast .Usize x).val]'(by rw [hcast]; omega)) (by rw [ed, ef]; simp; omega)
      rw [hs5, bind_ok]
      have hs6 : (UScalar.cast .Usize s5).val = start sums.val n.val x.val + pc sums.val i.val k.val x.val := by
        rw [cast_val _ _ (by scalar_tac), hs5v, ed, ef]
      rw [vidx_mut _ _ (by rw [hs6]; omega), bind_ok]
      simp only [uncurry_apply_pair]
      rw [vidx_mut _ _ (by rw [hcast]; omega), bind_ok]
      simp only [uncurry_apply_pair]
      have hi7 : (UScalar.cast .U32 i).val = i.val := cast_val _ _ (by simp; omega)
      obtain ⟨f9, hf9, hf9v⟩ := uadd (fill.val[(UScalar.cast .Usize x).val]'(by rw [hcast]; omega)) 1#u32 (by rw [ef]; simp; omega)
      rw [hf9, bind_ok]
      simp only [bind_ok, hk1]
      set s6 := UScalar.cast .Usize s5
      set cx := UScalar.cast .Usize x
      have hfill' : ∀ c < n.val, dv (alloc.vec.Vec.set fill cx f9) c = pc sums.val i.val (k.val + 1) c := by
        intro c hc'
        rw [dv_set, pc_succ _ _ _ _ (by omega), hx]
        by_cases e : c = x.val
        · subst e; rw [iteT ⟨hcast.symm, by rw [hcast]; omega⟩, hf9v, ef]; simp
        · rw [iteF (fun h => e (by rw [h.1, hcast])), iteF (Ne.symm e), h3 c hc']; simp
      have hcall : ∀ q, dv (alloc.vec.Vec.set callers s6 (UScalar.cast .U32 i)) q =
          if q = start sums.val n.val x.val + pc sums.val i.val k.val x.val then i.val else dv callers q := by
        intro q
        rw [dv_set, hs6]
        by_cases e : q = start sums.val n.val x.val + pc sums.val i.val k.val x.val
        · rw [iteT ⟨e, by omega⟩, iteT e, hi7]
        · rw [iteF (fun h => e h.1), iteF e]
      have hpc_lt : ∀ c < n.val, pc sums.val i.val k.val c ≤ cnt sums.val n.val c :=
        fun c _ => pc_le_cnt _ _ _ _ _ hi
      obtain ⟨fill', callers', e1, e2⟩ := ih' (alloc.vec.Vec.set fill cx f9) (alloc.vec.Vec.set callers s6 (UScalar.cast .U32 i)) (by
        refine ⟨by simp [alloc.vec.Vec.set_val_eq, h1], by simp [alloc.vec.Vec.set_val_eq, h2], hfill', ?_, ?_⟩
        · intro c hc' j hj
          rw [hfill' c hc'] at hj
          rw [pc_succ _ _ _ _ (by omega), hx] at hj
          by_cases e : c = x.val ∧ j = pc sums.val i.val k.val x.val
          · obtain ⟨rfl, rfl⟩ := e
            rw [hcall, iteT rfl]
            exact ⟨hi, by rw [hcs]; exact List.mem_map.2 ⟨_, List.getElem_mem hlt, rfl⟩⟩
          · have hj' : j < dv fill c := by
              rw [h3 c hc']
              by_cases e' : x.val = c
              · subst e'; simp at hj; omega
              · rw [iteF e'] at hj; simpa using hj
            have hne := slot_ne sums.val n.val c x.val j (pc sums.val i.val k.val x.val)
              (by have := hpc_lt c hc'; rw [h3 c hc'] at hj'; omega) (by omega) (by tauto)
            rw [hcall, iteF hne]
            exact h4 c hc' j hj'
        · intro g c hc' hg
          by_cases e : g = i.val ∧ c = x.val ∧ c ∉ (cl sums.val i.val).take k.val
          · obtain ⟨rfl, rfl, -⟩ := e
            refine ⟨pc sums.val i.val k.val x.val, ?_, by rw [hcall, iteT rfl]⟩
            rw [hfill' _ hc', pc_succ _ _ _ _ (by omega), hx]; simp
          · have hg' : g < i.val ∧ c ∈ cl sums.val g ∨ g = i.val ∧ c ∈ (cl sums.val i.val).take k.val := by
              rcases hg with hg | ⟨rfl, hg⟩
              · exact Or.inl hg
              · right; refine ⟨rfl, ?_⟩
                rw [htake, List.mem_append] at hg
                rcases hg with hg | hg
                · exact hg
                · simp at hg; subst hg; by_contra hh; exact e ⟨rfl, rfl, hh⟩
            obtain ⟨j, hj, hjv⟩ := h5 g c hc' hg'
            have hne := slot_ne sums.val n.val c x.val j (pc sums.val i.val k.val x.val)
              (by have := hpc_lt c hc'; rw [h3 c hc'] at hj; omega) (by omega)
              (by
                rintro ⟨rfl, rfl⟩
                rw [h3 _ hc'] at hj; omega)
            refine ⟨j, ?_, by rw [hcall, iteF hne, hjv]⟩
            rw [hfill' c hc', pc_succ _ _ _ _ (by omega)]; rw [h3 c hc'] at hj; split <;> omega)
      simp only [uncurry_apply_pair, bind_ok]
      exact ⟨fill', callers', e1, e2⟩
    · rw [iteF hcn]
      simp only [bind_ok, hk1]
      have hcv : ¬ x.val < n.val := by scalar_tac
      obtain ⟨fill', callers', e1, e2⟩ := ih' fill callers (by
        refine ⟨h1, h2, ?_, h4, ?_⟩
        · intro c hc'
          rw [h3 c hc', pc_succ _ _ _ _ (by omega), hx, iteF (by omega)]; simp
        · intro g c hc' hg
          apply h5 g c hc'
          rcases hg with hg | ⟨rfl, hg⟩
          · exact Or.inl hg
          · right; refine ⟨rfl, ?_⟩
            rw [htake, List.mem_append] at hg
            rcases hg with hg | hg
            · exact hg
            · simp at hg; omega)
      simp only [uncurry_apply_pair, bind_ok]
      exact ⟨fill', callers', e1, e2⟩

theorem p3_outer (sums : Slice mach.NothrowSummary) (n : Usize) (hn : n.val = sums.val.length)
    (hE : tot sums.val n.val ≤ U32.max) (hsmall : n.val < U32.max)
    (deg : alloc.vec.Vec Std.U32) (hd : deg.val.length = n.val + 1)
    (hdeg : ∀ j ≤ n.val, dv deg j = start sums.val n.val j) :
    ∀ m (i : Usize) fill callers, n.val - i.val = m → i.val ≤ n.val →
      P3 sums.val n.val i.val 0 fill callers →
      ∃ callers', mach.compute_nothrow_from_summaries_loop2 sums n deg i fill callers = ok callers' ∧
        ∃ fill', P3 sums.val n.val n.val 0 fill' callers' := by
  intro m
  induction m with
  | zero =>
    intro i fill callers hm hi hP
    have e : i.val = n.val := by omega
    rw [e] at hP
    refine ⟨callers, ?_, fill, hP⟩
    unfold mach.compute_nothrow_from_summaries_loop2; rw [loop.eq_1]
    have : ¬ i < n := by scalar_tac
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop2.body, iteF this]
    simp
  | succ m ih =>
    intro i fill callers hm hi hP
    unfold mach.compute_nothrow_from_summaries_loop2; rw [loop.eq_1]
    have hlt : i.val < n.val := by omega
    obtain ⟨i1, hi1, hi1v⟩ := usucc i (by scalar_tac)
    have hc : i < n := by scalar_tac
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop2.body, iteT hc, sidx _ _ (by omega)]
    simp only [bind_tc_eq, bind_ok]
    obtain ⟨f1, c1, e1, e2⟩ := p3_inner sums n hn hE hsmall deg hd hdeg i hlt _ (cl_eq _ _ _) _ 0#usize fill callers
      rfl (by simp) (by simpa using hP)
    rw [e1, bind_ok]
    simp only [uncurry_apply_pair, hi1, bind_ok]
    have ih' := ih i1 f1 c1 (by omega) (by omega) (by rw [hi1v]; exact e2)
    unfold mach.compute_nothrow_from_summaries_loop2 at ih'
    dsimp only at ih'
    exact ih'

end BeamcCore.Opt.NothrowProofs
