/-
The lifter's atom table (`crates/beamc-core/src/ssa/atoms.rs`, slice `Lift`) for every input:
- `sort_by_name` permutes its input (`merge_names` merges two runs into a permutation of them);
- `AtomCollector.finish` gives every appearance a name of `names`: each appearance's name is in
  the table it returns.
Stated over the extracted functions, for every run that returns `ok`.
-/
import BeamcCore.Lift.Funs

namespace BeamcProofs.Lift.AtomTable

open Aeneas Aeneas.Std Result BeamcCore.Lift

/-! ### Helpers -/

theorem bind_ok_iff {α β} (x : Result α) (g : α → Result β) (y : β) :
    Std.bind x g = ok y ↔ ∃ a, x = ok a ∧ g a = ok y := by
  cases x <;> simp

theorem add_one_val {i next : Usize} (h : i + 1#usize = ok next) : next.val = i.val + 1 := by
  have arithmetic := UScalar.add_equiv i 1#usize
  rw [h] at arithmetic
  simpa using arithmetic.2.1

theorem slice_index_ok {α} {s : Slice α} {i : Usize} {x : α} (h : Slice.index_usize s i = ok x) :
    ∃ hi : i.val < s.val.length, x = s.val[i.val] := by
  unfold Slice.index_usize at h
  rcases hx : s.val[i.val]? with _ | y
  · have : s[i]? = s.val[i.val]? := rfl
    rw [this, hx] at h; simp at h
  · have : s[i]? = s.val[i.val]? := rfl
    rw [this, hx] at h
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    exact ⟨hi, (Result.ok_injective h).symm⟩

theorem slice_update_ok {α} {s : Slice α} {i : Usize} {x : α} {t : Slice α}
    (h : Slice.update s i x = ok t) : i.val < s.val.length ∧ t.val = s.val.set i.val x := by
  unfold Slice.update at h
  split at h
  · simp at h
  · rename_i y hy
    refine ⟨(List.getElem?_eq_some_iff.mp hy).1, ?_⟩
    rw [← Result.ok_injective h]
    simp [Slice.from_val]

/-- The entries `[lo, k)` of `l`. -/
def seg {α} (l : List α) (lo k : Nat) : List α := (l.take k).drop lo

theorem seg_snoc {α} (l : List α) {lo k : Nat} (hlo : lo ≤ k) (hk : k < l.length) :
    seg l lo (k + 1) = seg l lo k ++ [l[k]] := by
  unfold seg
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.drop_append_of_le_length (by simp; omega)]

theorem seg_set {α} (l : List α) {lo k : Nat} (x : α) (hlo : lo ≤ k) (hk : k < l.length) :
    seg (l.set k x) lo (k + 1) = seg l lo k ++ [x] := by
  rw [seg_snoc _ hlo (by simpa using hk)]
  simp only [List.getElem_set_self]
  unfold seg
  rw [List.take_set_of_le (Nat.le_refl k)]

/-! ### `merge_names` -/

/-- One `merge_names` loop run (from `(dst, i, j, k)`) writes into `[lo, hi)` a permutation of the
two runs `[lo, mid)` and `[mid, hi)` of `src`, and leaves the rest of `dst` as it was. -/
theorem merge_loop_perm (src : Slice U32) (mid hi : Usize) (names : Slice String) (lo : Nat) :
    ∀ (fuel : Nat) (dst : Slice U32) (i j k : Usize) (out : Slice U32),
      hi.val - k.val = fuel →
      lo ≤ i.val → i.val ≤ mid.val → mid.val ≤ j.val → j.val ≤ hi.val →
      k.val + mid.val = i.val + j.val → lo ≤ k.val →
      List.Perm (seg dst.val lo k.val) (seg src.val lo i.val ++ seg src.val mid.val j.val) →
      ssa.atoms.merge_names_loop src dst mid hi names i j k = ok out →
      out.val.length = dst.val.length ∧
      (∀ p, p < lo ∨ hi.val ≤ p → out.val[p]? = dst.val[p]?) ∧
      List.Perm (seg out.val lo hi.val) (seg src.val lo mid.val ++ seg src.val mid.val hi.val) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro dst i j k out hfuel hlo hi_mid hmid_j hj_hi hsum hlo_k hperm h
  unfold ssa.atoms.merge_names_loop at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at hr
  unfold ssa.atoms.merge_names_loop.body at hr
  by_cases hk : k < hi
  · have hk' : k.val < hi.val := hk
    simp only [hk, ↓reduceIte] at hr
    obtain ⟨tl, htl, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have tl_left : tl = true → i.val < mid.val := by
      intro htrue
      by_contra hn
      have hn' : ¬ i < mid := hn
      simp only [hn', ↓reduceIte] at htl
      have := Result.ok_injective htl
      rw [← this] at htrue
      exact hn' (by simpa using htrue)
    have tl_right : tl = false → j.val < hi.val := by
      intro hfalse
      by_cases hm : i < mid
      · by_cases hjh : j < hi
        · exact hjh
        · simp only [hm, hjh, ↓reduceIte] at htl
          have := Result.ok_injective htl
          rw [← this] at hfalse
          simp [hm] at hfalse
      · have : i.val = mid.val := by have : ¬ i.val < mid.val := hm; omega
        omega
    obtain ⟨⟨d1, i1, j1⟩, hstep, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨k1, hk1, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have nk := add_one_val hk1
    have e := Result.ok_injective hr
    subst e
    dsimp only at h
    split at hstep
    · rename_i htrue
      have him := tl_left htrue
      obtain ⟨x, hx, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
      obtain ⟨s, hs, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
      obtain ⟨i3, hi3, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
      have ni := add_one_val hi3
      have e := Result.ok_injective hstep
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨hisrc, rfl⟩ := slice_index_ok hx
      obtain ⟨hkd, hsv⟩ := slice_update_ok hs
      obtain ⟨len, keep, perm⟩ := ih (hi.val - k1.val) (by omega) _ _ _ k1 out rfl
        (by omega) (by omega) hmid_j hj_hi (by omega) (by omega)
        (by
          rw [hsv, nk, seg_set _ _ (by omega) hkd, ni, seg_snoc _ (by omega) hisrc]
          rw [List.append_assoc]
          exact (hperm.append_right _).trans
            (by rw [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm))
        h
      refine ⟨by rw [len, hsv, List.length_set], fun p hp => ?_, perm⟩
      rw [keep p hp, hsv, List.getElem?_set_ne (by omega)]
    · rename_i hfalse
      have hjh := tl_right (by simpa using hfalse)
      obtain ⟨x, hx, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
      obtain ⟨s, hs, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
      obtain ⟨j3, hj3, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
      have nj := add_one_val hj3
      have e := Result.ok_injective hstep
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨hjsrc, rfl⟩ := slice_index_ok hx
      obtain ⟨hkd, hsv⟩ := slice_update_ok hs
      obtain ⟨len, keep, perm⟩ := ih (hi.val - k1.val) (by omega) _ _ _ k1 out rfl
        hlo hi_mid (by omega) (by omega) (by omega) (by omega)
        (by
          rw [hsv, nk, seg_set _ _ (by omega) hkd, nj, seg_snoc _ hmid_j hjsrc]
          rw [← List.append_assoc]
          exact hperm.append_right _)
        h
      refine ⟨by rw [len, hsv, List.length_set], fun p hp => ?_, perm⟩
      rw [keep p hp, hsv, List.getElem?_set_ne (by omega)]
  · have hk' : ¬ k.val < hi.val := hk
    simp only [hk, ↓reduceIte] at hr
    have e := Result.ok_injective hr
    subst e
    dsimp only at h
    have e := Result.ok_injective h
    subst e
    have hk_eq : k.val = hi.val := by omega
    have hi_eq : i.val = mid.val := by omega
    have hj_eq : j.val = hi.val := by omega
    refine ⟨rfl, fun _ _ => rfl, ?_⟩
    have p := hperm
    rwa [hk_eq, hi_eq, hj_eq] at p

theorem seg_self {α} (l : List α) (a : Nat) : seg l a a = [] := by
  simp [seg]

theorem seg_append {α} (l : List α) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ l.length) :
    seg l a b ++ seg l b c = seg l a c := by
  unfold seg
  have hb : (l.take c).take b = l.take b := by
    rw [List.take_take]; congr 1; omega
  have split := List.take_append_drop b (l.take c)
  rw [hb] at split
  conv_rhs => rw [← split]
  rw [List.drop_append_of_le_length (by simp; omega)]

theorem add_val {x y z : Usize} (h : x + y = ok z) : z.val = x.val + y.val := by
  have a := UScalar.add_equiv x y
  rw [h] at a
  simpa using a.2.1

theorem mul_val {x y z : Usize} (h : x * y = ok z) : z.val = x.val * y.val := by
  have a := UScalar.mul_equiv x y
  first
    | (rw [h] at a; simpa using a.2.1)
    | (change UScalar.mul x y = ok z at h; rw [h] at a; simpa using a.2.1)

theorem take_split {α} (l : List α) {lo hi : Nat} (h : lo ≤ hi) :
    l.take hi = l.take lo ++ seg l lo hi := by
  unfold seg
  conv_lhs => rw [← List.take_append_drop lo (l.take hi)]
  simp [List.take_take, Nat.min_eq_left h]

/-! ### `sort_by_name` -/

/-- One pass of `sort_by_name` (blocks of `2 * width` from `lo` on) leaves in `buf` a
permutation of `idx`. -/
theorem block_loop_perm (idx : Slice U32) (names : Slice String) (n width : Usize)
    (hidx : idx.val.length = n.val) (hw : 1 ≤ width.val) :
    ∀ (fuel : Nat) (buf : alloc.vec.Vec U32) (lo : Usize) (out : alloc.vec.Vec U32),
      n.val - lo.val = fuel → buf.val.length = n.val →
      List.Perm (buf.val.take lo.val) (idx.val.take lo.val) →
      ssa.atoms.sort_by_name_loop0_loop0 idx names n buf width lo = ok out →
      out.val.length = n.val ∧ List.Perm out.val idx.val := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro buf lo out hfuel hbuf hperm h
  unfold ssa.atoms.sort_by_name_loop0_loop0 at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at hr
  unfold ssa.atoms.sort_by_name_loop0_loop0.body at hr
  by_cases hlo : lo < n
  · have hlo' : lo.val < n.val := hlo
    simp only [hlo, ↓reduceIte] at hr
    obtain ⟨i, hi, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have iv := add_val hi
    obtain ⟨mid, hmid, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have midv : mid.val = min (lo.val + width.val) n.val := by
      split at hmid
      · rename_i c; have c' : i.val < n.val := c
        rw [← Result.ok_injective hmid]; omega
      · rename_i c; have c' : ¬ i.val < n.val := c
        rw [← Result.ok_injective hmid]; omega
    obtain ⟨i1, hi1, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have i1v := mul_val hi1
    obtain ⟨i2, hi2, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have i2v := add_val hi2
    obtain ⟨hi, hhi, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have hiv : hi.val = min (lo.val + 2 * width.val) n.val := by
      split at hhi
      · rename_i c; have c' : i2.val < n.val := c
        have := add_val hhi
        simp at i1v; omega
      · rename_i c; have c' : ¬ i2.val < n.val := c
        rw [← Result.ok_injective hhi]; simp at i1v; omega
    obtain ⟨⟨sl, back⟩, hsb, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have hp : (sl, back) = alloc.vec.Vec.deref_mut buf := (Result.ok_injective hsb).symm
    have hsl : sl = (alloc.vec.Vec.deref_mut buf).1 := by rw [← hp]
    have hback : back = (alloc.vec.Vec.deref_mut buf).2 := by rw [← hp]
    have slv : sl.val = buf.val := by rw [hsl]; rfl
    try dsimp only at hr
    obtain ⟨s1, hs1, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨lo1, hlo1, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have lo1v := add_val hlo1
    have e := Result.ok_injective hr
    subst e
    dsimp only at h
    simp at i1v
    obtain ⟨len, keep, perm⟩ := merge_loop_perm idx mid hi names lo.val (hi.val - lo.val) sl lo mid
      lo s1 rfl (Nat.le_refl _) (by omega) (Nat.le_refl _) (by omega) rfl (Nat.le_refl _)
      (by simp [seg_self]) hs1
    have b1v : (back s1).val = s1.val := by rw [hback]; rfl
    refine ih (n.val - lo1.val) (by omega) (back s1) lo1 out rfl (by rw [b1v, len, slv, hbuf]) ?_ h
    have hi_le : hi.val ≤ n.val := by omega
    rw [seg_append _ (by omega) (by omega) (by omega)] at perm
    have keepTake : s1.val.take lo.val = buf.val.take lo.val := by
      apply List.ext_getElem?
      intro p
      simp only [List.getElem?_take]
      split
      · rw [keep p (.inl ‹_›), slv]
      · rfl
    have s1len : s1.val.length = n.val := by rw [len, slv, hbuf]
    have lo1hi : List.take lo1.val s1.val = s1.val.take hi.val := by
      by_cases c : lo1.val ≤ n.val
      · congr 1; omega
      · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    have lo1hi' : List.take lo1.val idx.val = idx.val.take hi.val := by
      by_cases c : lo1.val ≤ n.val
      · congr 1; omega
      · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    rw [b1v, lo1hi, lo1hi', take_split s1.val (show lo.val ≤ hi.val by omega),
      take_split idx.val (show lo.val ≤ hi.val by omega), keepTake]
    exact hperm.append perm
  · have hlo' : ¬ lo.val < n.val := hlo
    simp only [hlo, ↓reduceIte] at hr
    have e := Result.ok_injective hr
    subst e
    dsimp only at h
    have e := Result.ok_injective h
    subst e
    refine ⟨hbuf, ?_⟩
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hperm
    exact hperm

/-- The copy loop of `sort_by_name` writes `buf` back into `idx`. -/
theorem copy_loop_eq (n : Usize) (buf : alloc.vec.Vec U32) (hbuf : buf.val.length = n.val) :
    ∀ (fuel : Nat) (idx : Slice U32) (k : Usize) (out : Slice U32),
      n.val - k.val = fuel → idx.val.length = n.val →
      (∀ p < k.val, idx.val[p]? = buf.val[p]?) →
      ssa.atoms.sort_by_name_loop0_loop1 idx n buf k = ok out →
      out.val = buf.val := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro idx k out hfuel hidx same h
  unfold ssa.atoms.sort_by_name_loop0_loop1 at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at hr
  unfold ssa.atoms.sort_by_name_loop0_loop1.body at hr
  by_cases hk : k < n
  · have hk' : k.val < n.val := hk
    simp only [hk, ↓reduceIte] at hr
    obtain ⟨x, hx, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨s, hs, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨k1, hk1, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have nk := add_one_val hk1
    have e := Result.ok_injective hr
    subst e
    dsimp only at h
    have hxv : buf.val[k.val]? = some x := by
      simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
        alloc.vec.Vec.getElem?_Nat_eq] at hx
      rcases hb : buf.val[k.val]? with _ | y
      · rw [hb] at hx; simp at hx
      · rw [hb] at hx; exact congrArg some (Result.ok_injective hx)
    obtain ⟨hkd, hsv⟩ := slice_update_ok hs
    refine ih (n.val - k1.val) (by omega) s k1 out rfl (by rw [hsv, List.length_set, hidx]) ?_ h
    intro p hp
    rw [hsv]
    by_cases e : p = k.val
    · subst e
      rw [List.getElem?_set_self hkd, hxv]
    · rw [List.getElem?_set_ne (Ne.symm e), same p (by omega)]
  · have hk' : ¬ k.val < n.val := hk
    simp only [hk, ↓reduceIte] at hr
    have e := Result.ok_injective hr
    subst e
    dsimp only at h
    have e := Result.ok_injective h
    subst e
    apply List.ext_getElem?
    intro p
    by_cases c : p < n.val
    · exact same p (by omega)
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- The passes of `sort_by_name` from `width` on permute `idx`. -/
theorem pass_loop_perm (names : Slice String) (n : Usize) :
    ∀ (fuel : Nat) (idx : Slice U32) (buf : alloc.vec.Vec U32) (width : Usize) (out : Slice U32),
      n.val - width.val = fuel → 1 ≤ width.val →
      idx.val.length = n.val → buf.val.length = n.val →
      ssa.atoms.sort_by_name_loop0 idx names n buf width = ok out →
      List.Perm out.val idx.val := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro idx buf width out hfuel hw hidx hbuf h
  unfold ssa.atoms.sort_by_name_loop0 at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at hr
  unfold ssa.atoms.sort_by_name_loop0.body at hr
  by_cases hwn : width < n
  · have hwn' : width.val < n.val := hwn
    simp only [hwn, ↓reduceIte] at hr
    obtain ⟨buf1, hb1, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨idx1, hi1, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨w1, hw1, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have w1v := mul_val hw1
    simp at w1v
    have e := Result.ok_injective hr
    subst e
    dsimp only at h
    obtain ⟨len1, perm1⟩ := block_loop_perm idx names n width hidx hw (n.val - 0) buf 0#usize buf1
      (by simp) hbuf (by simp) hb1
    have copied := copy_loop_eq n buf1 len1 n.val idx 0#usize idx1 (by simp) hidx
      (fun p hp => by simp at hp) hi1
    have := ih (n.val - w1.val) (by omega) idx1 buf1 w1 out rfl (by omega)
      (by rw [copied, len1]) len1 h
    rw [copied] at this
    exact this.trans perm1
  · simp only [hwn, ↓reduceIte] at hr
    have e := Result.ok_injective hr
    subst e
    dsimp only at h
    have e := Result.ok_injective h
    subst e
    exact List.Perm.refl _

/-- **`sort_by_name` permutes its input.** -/
theorem sort_by_name_perm {idx : Slice U32} {names : Slice String} {out : Slice U32}
    (h : ssa.atoms.sort_by_name idx names = ok out) : List.Perm out.val idx.val := by
  unfold ssa.atoms.sort_by_name at h
  obtain ⟨buf, hbuf, h⟩ := (bind_ok_iff _ _ _).mp h
  have hb : buf.val = (alloc.vec.Vec.new U32).val.resize (Slice.len idx).val 0#u32 := by
    have s := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (Slice.len idx) 0#u32 rfl
    rw [hbuf] at s
    exact (WP.spec_ok buf).mp s
  have blen : buf.val.length = (Slice.len idx).val := by
    rw [hb]; simp [List.resize]
  exact pass_loop_perm names (Slice.len idx) _ idx buf 1#usize out rfl (by simp)
    (by simp [Slice.len_val]) blen h

/-! ### Names compared by `cmp_bytes` -/

private theorem cmp_loop_stopped (a b : Slice U8) (n i : Usize) (res : I32) (out : I32)
    (nz : res ≠ 0#i32) (h : ssa.atoms.cmp_bytes_loop a b n i res = ok out) : out = res := by
  unfold ssa.atoms.cmp_bytes_loop at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at hr
  unfold ssa.atoms.cmp_bytes_loop.body at hr
  split at hr
  · try rw [ite_eq_right nz] at hr
    try simp only [nz, ↓reduceIte] at hr
    have e := Result.ok_injective hr
    subst e
    exact (Result.ok_injective h).symm
  · have e := Result.ok_injective hr
    subst e
    exact (Result.ok_injective h).symm

/-- `cmp_bytes_loop` from `i` with no difference found yet returns 0 only if `a` and `b` agree
on `[i, n)`. -/
theorem cmp_loop_zero (a b : Slice U8) (n : Usize) :
    ∀ (fuel : Nat) (i : Usize), n.val - i.val = fuel →
      ssa.atoms.cmp_bytes_loop a b n i 0#i32 = ok 0#i32 →
      ∀ j, i.val ≤ j → j < n.val → a.val[j]? = b.val[j]? := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro i hfuel h j hij hjn
  unfold ssa.atoms.cmp_bytes_loop at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at hr
  unfold ssa.atoms.cmp_bytes_loop.body at hr
  have hin : i < n := by show i.val < n.val; omega
  simp only [hin, ↓reduceIte] at hr
  obtain ⟨x, hx, hr⟩ := (bind_ok_iff _ _ _).mp hr
  obtain ⟨y, hy, hr⟩ := (bind_ok_iff _ _ _).mp hr
  obtain ⟨hxa, rfl⟩ := slice_index_ok hx
  obtain ⟨hyb, rfl⟩ := slice_index_ok hy
  obtain ⟨res1, hres1, hr⟩ := (bind_ok_iff _ _ _).mp hr
  obtain ⟨i3, hi3, hr⟩ := (bind_ok_iff _ _ _).mp hr
  have ni := add_one_val hi3
  have e := Result.ok_injective hr
  subst e
  try dsimp only at h
  have same : a.val[i.val] = b.val[i.val] := by
    split at hres1
    · have := Result.ok_injective hres1
      subst this
      have := cmp_loop_stopped a b n i3 _ 0#i32 (by decide) h
      exact absurd this (by decide)
    · split at hres1
      · have := Result.ok_injective hres1
        subst this
        have := cmp_loop_stopped a b n i3 _ 0#i32 (by decide) h
        exact absurd this (by decide)
      · rename_i lt gt
        apply UScalar.eq_of_val_eq
        have lt' : ¬ (a.val[i.val]).val < (b.val[i.val]).val := lt
        have gt' : ¬ (a.val[i.val]).val > (b.val[i.val]).val := gt
        omega
  rcases Nat.eq_or_lt_of_le hij with e | later
  · subst e
    rw [List.getElem?_eq_getElem hxa, List.getElem?_eq_getElem hyb, same]
  · have hres : res1 = 0#i32 := by
      split at hres1
      · have := Result.ok_injective hres1
        subst this
        have := cmp_loop_stopped a b n i3 _ 0#i32 (by decide) h
        exact absurd this (by decide)
      · split at hres1
        · have := Result.ok_injective hres1
          subst this
          have := cmp_loop_stopped a b n i3 _ 0#i32 (by decide) h
          exact absurd this (by decide)
        · exact (Result.ok_injective hres1).symm
    subst hres
    exact ih (n.val - i3.val) (by omega) i3 rfl h j (by omega) hjn

/-- **`cmp_bytes` returns 0 only on equal byte strings.** -/
theorem cmp_bytes_zero {a b : Slice U8} (h : ssa.atoms.cmp_bytes a b = ok 0#i32) :
    a.val = b.val := by
  unfold ssa.atoms.cmp_bytes at h
  obtain ⟨n, hn, h⟩ := (bind_ok_iff _ _ _).mp h
  have nv : n.val = min a.val.length b.val.length := by
    split at hn
    · rename_i c
      have c' : a.val.length < b.val.length := by simpa [Slice.len_val] using c
      rw [← Result.ok_injective hn, Slice.len_val]; simp [Slice.length]; omega
    · rename_i c
      have c' : ¬ a.val.length < b.val.length := by simpa [Slice.len_val] using c
      rw [← Result.ok_injective hn, Slice.len_val]; simp [Slice.length]; omega
  obtain ⟨res, hres, h⟩ := (bind_ok_iff _ _ _).mp h
  split at h
  · rename_i c
    have := Result.ok_injective h
    subst this
    simp at c
  · rename_i c
    have r0 : res = 0#i32 := by
      first
        | exact IScalar.eq_of_val_eq (by simpa using c)
        | simpa using c
    subst r0
    have agree := cmp_loop_zero a b n _ 0#usize rfl hres
    have lens : a.val.length = b.val.length := by
      try dsimp only at h
      split at h
      · simp at h
      · split at h
        · simp at h
        · rename_i c1 c2
          have c1' : ¬ a.val.length < b.val.length := by simpa [Slice.len_val] using c1
          have c2' : ¬ a.val.length > b.val.length := by simpa [Slice.len_val] using c2
          omega
    apply List.ext_getElem?
    intro j
    by_cases hj : j < a.val.length
    · exact agree j (by simp) (by omega)
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem toList_loop (bs : ByteArray) :
    ∀ (fuel i : Nat) (r : List UInt8), bs.size - i = fuel → i ≤ bs.size →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  intro fuel
  induction fuel with
  | zero =>
    intro i r hf hi
    rw [ByteArray.toList.loop]
    have : ¬ i < bs.size := by omega
    simp only [this, ↓reduceIte]
    have : bs.data.toList.drop i = [] := by
      apply List.drop_eq_nil_of_le
      have e : bs.data.toList.length = bs.size := Array.length_toList
      omega
    simp [this]
  | succ fuel ih =>
    intro i r hf hi
    rw [ByteArray.toList.loop]
    have lt : i < bs.size := by omega
    simp only [lt, ↓reduceIte]
    rw [ih (i + 1) _ (by omega) (by omega)]
    have hd : bs.data.toList.drop i = bs.get! i :: bs.data.toList.drop (i + 1) := by
      have lt' : i < bs.data.toList.length := by rw [Array.length_toList]; exact lt
      rw [List.drop_eq_getElem_cons lt']
      congr 1
      obtain ⟨data⟩ := bs
      show data.toList[i] = data[i]!
      rw [getElem!_pos data i (by simpa [ByteArray.size] using lt)]
      simp
    rw [hd]
    simp

theorem bytes_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  unfold ByteArray.toList
  rw [toList_loop bs _ 0 [] rfl (Nat.zero_le _)]
  simp

theorem utf8Bytes_inj {s t : String} (h : beamc_core.utf8Bytes s = beamc_core.utf8Bytes t) :
    s = t := by
  unfold beamc_core.utf8Bytes at h
  have inj : Function.Injective (fun b : UInt8 => (⟨BitVec.ofNat 8 b.toNat⟩ : U8)) := by
    intro x y e
    have := congrArg (fun u : U8 => u.val) e
    simp only at this
    apply UInt8.toNat_inj.mp
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    simpa [UScalar.val, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this
  have hl := (List.map_inj_right inj).mp h
  rw [bytes_toList, bytes_toList] at hl
  apply String.toByteArray_inj.mp
  simp only [String.toUTF8_eq_toByteArray] at hl
  cases hs : s.toByteArray
  cases ht : t.toByteArray
  rw [hs, ht] at hl
  simp only at hl
  congr 1
  exact Array.ext' hl

theorem as_bytes_val {s : String} {b : Slice U8} (h : alloc.string.String.as_bytes s = ok b) :
    b.val = beamc_core.utf8Bytes s := by
  unfold alloc.string.String.as_bytes at h
  obtain ⟨view, hv, h⟩ := (bind_ok_iff _ _ _).mp h
  unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref at hv
  split at hv
  · have e := Result.ok_injective hv
    subst e
    unfold core.str.Str.as_bytes at h
    rw [← Result.ok_injective h]
    simp [Slice.from_val]
  · simp at hv

/-! ### `AtomCollector.finish` -/

theorem vec_index_ok {α} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    ∃ hi : i.val < v.val.length, x = v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  have e : v[i.val]? = v.val[i.val]? := rfl
  rw [e] at h
  rcases hx : v.val[i.val]? with _ | y
  · rw [hx] at h; simp at h
  · rw [hx] at h
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    exact ⟨hi, (Result.ok_injective h).symm⟩

theorem vec_index_mut_ok {α} {v : alloc.vec.Vec α} {i : Usize} {p : α × (α → alloc.vec.Vec α)}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok p) :
    i.val < v.val.length ∧ ∀ y, (p.2 y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x, hx, h⟩ := (bind_ok_iff _ _ _).mp h
  have hx' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
    rw [alloc.vec.Vec.index_slice_index]; exact hx
  obtain ⟨hi, _⟩ := vec_index_ok hx'
  refine ⟨hi, fun y => ?_⟩
  rw [← Result.ok_injective h]
  simp

theorem vec_push_ok {α} {v : alloc.vec.Vec α} {x : α} {w : alloc.vec.Vec α}
    (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  try dsimp only at h
  split at h
  · rw [← Result.ok_injective h]; simp
  · simp at h

theorem cast_u32_usize (a : U32) : (UScalar.cast .Usize a).val = a.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

theorem cast_usize_u32 (i : Usize) (h : i.val < 2 ^ 32) : (UScalar.cast .U32 i).val = i.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simpa using h)

/-- `finish_loop0` lists `0 .. n`. -/
theorem finish_loop0_range (n : Usize) (hn : n.val < 2 ^ 32) :
    ∀ (fuel : Nat) (order : alloc.vec.Vec U32) (i : Usize) (out : alloc.vec.Vec U32),
      n.val - i.val = fuel → i.val ≤ n.val → order.val.map (·.val) = List.range i.val →
      ssa.atoms.AtomCollector.finish_loop0 n order i = ok out →
      out.val.map (·.val) = List.range n.val := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro order i out hfuel hi hord h
  unfold ssa.atoms.AtomCollector.finish_loop0 at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at hr
  unfold ssa.atoms.AtomCollector.finish_loop0.body at hr
  by_cases hin : i < n
  · have hin' : i.val < n.val := hin
    simp only [hin, ↓reduceIte] at hr
    obtain ⟨i1, hi1, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨o1, ho1, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨i2, hi2, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have ni := add_one_val hi2
    have e := Result.ok_injective hr
    subst e
    try dsimp only at h
    have i1v : i1.val = i.val := by
      have e : i1 = UScalar.cast .U32 i := (Result.ok_injective hi1).symm
      rw [e]; exact cast_usize_u32 i (by omega)
    refine ih (n.val - i2.val) (by omega) o1 i2 out rfl (by omega) ?_ h
    rw [vec_push_ok ho1, List.map_append, hord, ni, List.range_succ]
    simp [i1v]
  · have hin' : ¬ i.val < n.val := hin
    simp only [hin, ↓reduceIte] at hr
    have e := Result.ok_injective hr
    subst e
    try dsimp only at h
    have e := Result.ok_injective h
    subst e
    rw [hord]; congr 1; omega

/-- The representative of `a` in `rep`. -/
def repOf (rep : alloc.vec.Vec U32) (a : Nat) : Option Nat := (rep.val[a]?).map (·.val)

/-- What `finish_loop1` keeps for the processed appearances `S`: each one's representative is a
processed appearance of the same name that is its own representative. -/
def RepInv (v : alloc.vec.Vec String) (rep : alloc.vec.Vec U32) (S : List Nat) : Prop :=
  ∀ a ∈ S, ∃ b ∈ S, repOf rep a = some b ∧ repOf rep b = some b ∧ v.val[b]? = v.val[a]?

theorem repOf_set (rep : alloc.vec.Vec U32) {a x : Nat} (y : U32) (ne : x ≠ a) :
    ((rep.val.set a y).map (·.val))[x]? = repOf rep x := by
  simp [repOf, List.getElem?_set_ne (Ne.symm ne)]

theorem finish_loop1_inv (v : alloc.vec.Vec String) (n : Usize) (order : alloc.vec.Vec U32)
    (hnd : (order.val.map (·.val)).Nodup) (hlen : order.val.length = n.val) :
    ∀ (fuel : Nat) (rep : alloc.vec.Vec U32) (k : Usize) (out : alloc.vec.Vec U32),
      n.val - k.val = fuel → k.val ≤ n.val →
      RepInv v rep ((order.val.take k.val).map (·.val)) →
      ssa.atoms.AtomCollector.finish_loop1 v n order rep k = ok out →
      RepInv v out (order.val.map (·.val)) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro rep k out hfuel hk inv h
  unfold ssa.atoms.AtomCollector.finish_loop1 at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at hr
  unfold ssa.atoms.AtomCollector.finish_loop1.body at hr
  by_cases hin : k < n
  · have hin' : k.val < n.val := hin
    simp only [hin, ↓reduceIte] at hr
    obtain ⟨a, ha, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨hka, rfl⟩ := vec_index_ok ha
    obtain ⟨rep1, hrep1, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨k1, hk1, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have nk := add_one_val hk1
    have e := Result.ok_injective hr
    subst e
    try dsimp only at h
    -- the processed list grows by `order[k]`
    have S1 : (order.val.take k1.val).map (·.val) =
        (order.val.take k.val).map (·.val) ++ [(order.val[k.val]).val] := by
      rw [nk, List.take_add_one, List.getElem?_eq_getElem hka]
      simp only [List.map_append, Option.toList_some, List.map_cons, List.map_nil]
    have fresh : (order.val[k.val]).val ∉ (order.val.take k.val).map (·.val) := by
      intro mem
      rw [List.mem_map] at mem
      obtain ⟨c, cm, ce⟩ := mem
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem cm
      have hj' : j < k.val := by simp at hj; omega
      have := (List.Nodup.getElem_inj_iff hnd (i := j) (j := k.val)
        (hi := by simp; omega) (hj := by simp; omega)).mp (by simpa using ce)
      omega
    -- the new representative of `a = order[k]`
    have step : ∃ y : U32, rep1.val = rep.val.set (order.val[k.val]).val y ∧
        (order.val[k.val]).val < rep.val.length ∧
        (y = order.val[k.val] ∨ ∃ c ∈ (order.val.take k.val).map (·.val),
          repOf rep c = some y.val ∧ v.val[c]? = v.val[(order.val[k.val]).val]?) := by
      split at hrep1
      · rename_i kpos
        have kpos' : 0 < k.val := kpos
        obtain ⟨i, hi, hrep1⟩ := (bind_ok_iff _ _ _).mp hrep1
        have iv : i.val = k.val - 1 := by
          have a := UScalar.sub_equiv k 1#usize
          rw [hi] at a
          simp at a; omega
        obtain ⟨i1, hi1, hrep1⟩ := (bind_ok_iff _ _ _).mp hrep1
        obtain ⟨hii, rfl⟩ := vec_index_ok hi1
        obtain ⟨i2, hi2, hrep1⟩ := (bind_ok_iff _ _ _).mp hrep1
        have i2v : i2.val = (order.val[i.val]).val := by
          rw [← Result.ok_injective hi2]; exact cast_u32_usize _
        obtain ⟨sa, hsa, hrep1⟩ := (bind_ok_iff _ _ _).mp hrep1
        obtain ⟨hsai, rfl⟩ := vec_index_ok hsa
        obtain ⟨s1, hs1, hrep1⟩ := (bind_ok_iff _ _ _).mp hrep1
        obtain ⟨i3, hi3, hrep1⟩ := (bind_ok_iff _ _ _).mp hrep1
        have i3v : i3.val = (order.val[k.val]).val := by
          rw [← Result.ok_injective hi3]; exact cast_u32_usize _
        obtain ⟨sb, hsb, hrep1⟩ := (bind_ok_iff _ _ _).mp hrep1
        obtain ⟨hsbi, rfl⟩ := vec_index_ok hsb
        obtain ⟨s3, hs3, hrep1⟩ := (bind_ok_iff _ _ _).mp hrep1
        obtain ⟨i4, hi4, hrep1⟩ := (bind_ok_iff _ _ _).mp hrep1
        split at hrep1
        · rename_i zero
          subst zero
          have same : v.val[i2.val] = v.val[i3.val] := by
            have := cmp_bytes_zero hi4
            rw [as_bytes_val hs1, as_bytes_val hs3] at this
            exact utf8Bytes_inj this
          obtain ⟨i5, hi5, hrep1⟩ := (bind_ok_iff _ _ _).mp hrep1
          obtain ⟨_, rfl⟩ := vec_index_ok hi5
          obtain ⟨i6, hi6, hrep1⟩ := (bind_ok_iff _ _ _).mp hrep1
          have i6v : i6.val = (order.val[i.val]).val := by
            rw [← Result.ok_injective hi6]; exact cast_u32_usize _
          obtain ⟨i7, hi7, hrep1⟩ := (bind_ok_iff _ _ _).mp hrep1
          obtain ⟨hi7i, rfl⟩ := vec_index_ok hi7
          obtain ⟨i8, hi8, hrep1⟩ := (bind_ok_iff _ _ _).mp hrep1
          have i8v : i8.val = (order.val[k.val]).val := by
            rw [← Result.ok_injective hi8]; exact cast_u32_usize _
          obtain ⟨⟨_, back⟩, hback, hrep1⟩ := (bind_ok_iff _ _ _).mp hrep1
          obtain ⟨hb, hset⟩ := vec_index_mut_ok hback
          have e := Result.ok_injective hrep1
          subst e
          refine ⟨_, by rw [hset, i8v], by rw [← i8v]; exact hb, .inr ⟨(order.val[i.val]).val, ?_, ?_, ?_⟩⟩
          · rw [List.mem_map]
            exact ⟨order.val[i.val], List.mem_iff_getElem.mpr ⟨i.val, by simp; omega,
              by simp [List.getElem_take]⟩, rfl⟩
          · simp [repOf, ← i6v, List.getElem?_eq_getElem hi7i]
          · rw [← i2v, ← i3v, List.getElem?_eq_getElem hsai, List.getElem?_eq_getElem hsbi, same]
        · obtain ⟨i5, hi5, hrep1⟩ := (bind_ok_iff _ _ _).mp hrep1
          have i5v : i5.val = (order.val[k.val]).val := by
            rw [← Result.ok_injective hi5]; exact cast_u32_usize _
          obtain ⟨⟨_, back⟩, hback, hrep1⟩ := (bind_ok_iff _ _ _).mp hrep1
          obtain ⟨hb, hset⟩ := vec_index_mut_ok hback
          have e := Result.ok_injective hrep1
          subst e
          exact ⟨_, by rw [hset, i5v], by rw [← i5v]; exact hb, .inl rfl⟩
      · obtain ⟨i, hi, hrep1⟩ := (bind_ok_iff _ _ _).mp hrep1
        have iv : i.val = (order.val[k.val]).val := by
          rw [← Result.ok_injective hi]; exact cast_u32_usize _
        obtain ⟨⟨_, back⟩, hback, hrep1⟩ := (bind_ok_iff _ _ _).mp hrep1
        obtain ⟨hb, hset⟩ := vec_index_mut_ok hback
        have e := Result.ok_injective hrep1
        subst e
        exact ⟨_, by rw [hset, iv], by rw [← iv]; exact hb, .inl rfl⟩
    obtain ⟨y, hy, hlt, how⟩ := step
    refine ih (n.val - k1.val) (by omega) rep1 k1 out rfl (by omega) ?_ h
    rw [S1]
    intro x xm
    have r1 : ∀ z, z ≠ (order.val[k.val]).val → repOf rep1 z = repOf rep z := by
      intro z ne
      unfold repOf
      rw [hy, List.getElem?_set_ne (Ne.symm ne)]
    rcases List.mem_append.mp xm with old | new
    · obtain ⟨b, bm, rb, rbb, vb⟩ := inv x old
      have xne : x ≠ (order.val[k.val]).val := fun e => fresh (e ▸ old)
      have bne : b ≠ (order.val[k.val]).val := fun e => fresh (e ▸ bm)
      exact ⟨b, List.mem_append_left _ bm, by rw [r1 x xne]; exact rb,
        by rw [r1 b bne]; exact rbb, vb⟩
    · rw [List.mem_singleton] at new
      subst new
      have self : repOf rep1 (order.val[k.val]).val = some y.val := by
        unfold repOf
        rw [hy, List.getElem?_set_self hlt]; rfl
      rcases how with rfl | ⟨c, cm, rc, vc⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), self, self, rfl⟩
      · obtain ⟨b, bm, rb, rbb, vb⟩ := inv c cm
        have yb : y.val = b := by rw [rc] at rb; exact Option.some.inj rb
        have bne : b ≠ (order.val[k.val]).val := fun e => fresh (e ▸ bm)
        exact ⟨b, List.mem_append_left _ bm, by rw [self, yb], by rw [r1 b bne]; exact rbb,
          vb.trans vc⟩
  · have hin' : ¬ k.val < n.val := hin
    simp only [hin, ↓reduceIte] at hr
    have e := Result.ok_injective hr
    subst e
    try dsimp only at h
    have e := Result.ok_injective h
    subst e
    have : order.val.take k.val = order.val := List.take_of_length_le (by omega)
    rw [this] at inv
    exact inv

/-- `finish_loop2` puts into `names` every appearance that is its own representative. -/
theorem finish_loop2_names (v : alloc.vec.Vec String) (n : Usize) (rep : alloc.vec.Vec U32) :
    ∀ (fuel : Nat) (i : Usize) (ids : alloc.vec.Vec U32) (names : alloc.vec.Vec String)
      (ids' : alloc.vec.Vec U32) (names' : alloc.vec.Vec String),
      n.val - i.val = fuel →
      ssa.atoms.AtomCollector.finish_loop2 v n i rep ids names = ok (ids', names') →
      (∀ x ∈ names.val, x ∈ names'.val) ∧
      ∀ j, i.val ≤ j → j < n.val → repOf rep j = some j →
        ∀ s, v.val[j]? = some s → s ∈ names'.val := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro i ids names ids' names' hfuel h
  unfold ssa.atoms.AtomCollector.finish_loop2 at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at hr
  unfold ssa.atoms.AtomCollector.finish_loop2.body at hr
  by_cases hin : i < n
  · have hin' : i.val < n.val := hin
    simp only [hin, ↓reduceIte] at hr
    obtain ⟨i1, hi1, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨hii, rfl⟩ := vec_index_ok hi1
    obtain ⟨i2, hi2, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have i2v : i2.val = (rep.val[i.val]).val := by
      rw [← Result.ok_injective hi2]; exact cast_u32_usize _
    obtain ⟨⟨ids1, names1⟩, hstep, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨i3, hi3, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have ni := add_one_val hi3
    have e := Result.ok_injective hr
    subst e
    try dsimp only at h
    obtain ⟨keep, later⟩ := ih (n.val - i3.val) (by omega) i3 ids1 names1 ids' names' rfl h
    -- what this step adds
    have grow : (∀ x ∈ names.val, x ∈ names1.val) ∧
        (repOf rep i.val = some i.val → ∀ s, v.val[i.val]? = some s → s ∈ names1.val) := by
      split at hstep
      · rename_i same
        obtain ⟨⟨_, back⟩, hback, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
        obtain ⟨i4, _, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
        obtain ⟨s, hs, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
        obtain ⟨hsi, rfl⟩ := vec_index_ok hs
        obtain ⟨s1, hs1, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
        obtain ⟨n2, hn2, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
        have e := Result.ok_injective hstep
        simp only [Prod.mk.injEq] at e
        obtain ⟨_, rfl⟩ := e
        have s1v : s1 = v.val[i.val] := (Result.ok_injective hs1).symm
        rw [vec_push_ok hn2]
        refine ⟨fun x xm => List.mem_append_left _ xm, fun _ s hs => ?_⟩
        rw [List.getElem?_eq_getElem hsi] at hs
        rw [← Option.some.inj hs, ← s1v]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      · rename_i differ
        obtain ⟨i4, _, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
        obtain ⟨i5, _, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
        obtain ⟨⟨_, back⟩, hback, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
        have e := Result.ok_injective hstep
        simp only [Prod.mk.injEq] at e
        obtain ⟨_, rfl⟩ := e
        refine ⟨fun x xm => xm, fun self => ?_⟩
        exfalso
        apply differ
        apply UScalar.eq_of_val_eq
        rw [i2v]
        simp [repOf, List.getElem?_eq_getElem hii] at self
        exact self
    refine ⟨fun x xm => keep x (grow.1 x xm), fun j hj hjn self s hs => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with e | lt
    · subst e
      exact keep s (grow.2 self s hs)
    · exact later j (by omega) hjn self s hs
  · simp only [hin, ↓reduceIte] at hr
    have e := Result.ok_injective hr
    subst e
    try dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨_, rfl⟩ := e
    refine ⟨fun x xm => xm, fun j hj hjn => ?_⟩
    have : ¬ i.val < n.val := hin
    omega

/-- **Every appearance's name is in the table `AtomCollector.finish` returns** (for fewer than
`2^32` appearances: appearance numbers are `u32`). -/
theorem finish_names {col : ssa.atoms.AtomCollector} {tbl : ssa.atoms.AtomTable}
    (small : col.appearances.val.length < 2 ^ 32)
    (h : ssa.atoms.AtomCollector.finish col = ok tbl) :
    ∀ s ∈ col.appearances.val, s ∈ tbl.names.val := by
  unfold ssa.atoms.AtomCollector.finish at h
  obtain ⟨order1, ho1, h⟩ := (bind_ok_iff _ _ _).mp h
  have nlen : (alloc.vec.Vec.len col.appearances).val = col.appearances.val.length := by
    rw [alloc.vec.Vec.len_val]
  have range1 := finish_loop0_range _ (by omega) _ _ 0#usize order1 rfl (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ho1
  obtain ⟨⟨sl, back⟩, hsb, h⟩ := (bind_ok_iff _ _ _).mp h
  have hp : (sl, back) = alloc.vec.Vec.deref_mut order1 := (Result.ok_injective hsb).symm
  have slv : sl.val = order1.val := by
    have : sl = (alloc.vec.Vec.deref_mut order1).1 := by rw [← hp]
    rw [this]; rfl
  have hback : back = (alloc.vec.Vec.deref_mut order1).2 := by rw [← hp]
  try dsimp only at h
  obtain ⟨s2, hs2, h⟩ := (bind_ok_iff _ _ _).mp h
  have perm := sort_by_name_perm hs2
  obtain ⟨rep, hrep, h⟩ := (bind_ok_iff _ _ _).mp h
  have replen : rep.val.length = col.appearances.val.length := by
    have s := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (alloc.vec.Vec.len col.appearances) 0#u32 rfl
    rw [hrep] at s
    rw [(WP.spec_ok rep).mp s, ← nlen]; simp [List.resize]
  obtain ⟨rep1, hrep1, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨ids, hids, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨⟨ids1, names⟩, hnames, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at h
  obtain ⟨sorted1, _, h⟩ := (bind_ok_iff _ _ _).mp h
  have e := Result.ok_injective h
  subst e
  have o2v : (back s2).val = s2.val := by rw [hback]; rfl
  have mapPerm : ((back s2).val.map (·.val)).Perm (List.range col.appearances.val.length) := by
    rw [o2v, ← nlen, ← range1, ← slv]
    exact perm.map _
  have o2len : (back s2).val.length = (alloc.vec.Vec.len col.appearances).val := by
    have := mapPerm.length_eq
    simp at this
    rw [this, nlen]
  have inv := finish_loop1_inv col.appearances _ (back s2) (mapPerm.nodup_iff.mpr List.nodup_range)
    o2len _ rep 0#usize rep1 rfl (by simp) (by simp [RepInv]) hrep1
  obtain ⟨_, named⟩ := finish_loop2_names col.appearances _ rep1 _ 0#usize ids
    (alloc.vec.Vec.new String) ids1 names rfl hnames
  intro s sm
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem sm
  have am : a ∈ (back s2).val.map (·.val) := mapPerm.mem_iff.mpr (List.mem_range.mpr ha)
  obtain ⟨b, bm, _, rbb, vb⟩ := inv a am
  have bn : b < col.appearances.val.length := List.mem_range.mp (mapPerm.mem_iff.mp bm)
  exact named b (by simp) (by rw [nlen]; exact bn) rbb _
    (by rw [vb, List.getElem?_eq_getElem ha])

end BeamcProofs.Lift.AtomTable
