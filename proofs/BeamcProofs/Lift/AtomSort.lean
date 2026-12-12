/-
The lifter's atom table is positional and duplicate-free (`crates/beamc-core/src/ssa/atoms.rs`,
slice `Lift`), for every run that returns `ok`:
- `cmp_bytes` is the lexicographic comparison of the two byte strings;
- `sort_by_name` sorts `0 .. n` by name, ties by index (a stable sort): `sort_by_name_sorted`;
- `AtomCollector.finish` returns duplicate-free `names` and gives every appearance the id of its
  name in them: `finish_ids`.
`Lift/AtomTable.lean` proves the permutation and membership facts these build on.
-/
import BeamcProofs.Lift.AtomTable

namespace BeamcProofs.Lift.AtomSort

open Aeneas Aeneas.Std Result BeamcCore.Lift
open BeamcProofs.Lift.AtomTable

/-! ### Lexicographic order on byte strings -/

/-- Lean core's lexicographic order on lists (named, so no other `LT (List Nat)` instance is picked). -/
abbrev BLt (a b : List Nat) : Prop := @LT.lt (List Nat) List.instLT a b

/-- Lean core's lexicographic `≤` on lists. -/
abbrev BLe (a b : List Nat) : Prop := @LE.le (List Nat) List.instLE a b

theorem lt_append_cons (p : List Nat) (z : Nat) (r : List Nat) : BLt p (p ++ z :: r) := by
  induction p with
  | nil => exact List.nil_lt_cons _ _
  | cons a p ih => exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl, ih⟩)

theorem append_cons_lt (p : List Nat) {x y : Nat} (l1 l2 : List Nat) (h : x < y) :
    BLt (p ++ x :: l1) (p ++ y :: l2) := by
  induction p with
  | nil => exact List.cons_lt_cons_iff.mpr (.inl h)
  | cons a p ih => exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl, ih⟩)

/-- Two lists that agree below `j` and differ upwards at `j` are ordered by their entries at `j`. -/
theorem lt_of_first_diff {a b : List Nat} {j : Nat} (ha : j < a.length) (hb : j < b.length)
    (agree : ∀ q < j, a[q]? = b[q]?) (lt : a[j] < b[j]) : BLt a b := by
  have ta : a.take j = b.take j := by
    apply List.ext_getElem?
    intro q
    simp only [List.getElem?_take]
    split
    · exact agree q ‹_›
    · rfl
  rw [← List.take_append_drop j a, ← List.take_append_drop j b, ta,
    List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb]
  exact append_cons_lt _ _ _ lt

/-- A proper prefix comes first. -/
theorem lt_of_prefix {a b : List Nat} (len : a.length < b.length)
    (agree : ∀ q < a.length, a[q]? = b[q]?) : BLt a b := by
  have ta : a = b.take a.length := by
    apply List.ext_getElem?
    intro q
    simp only [List.getElem?_take]
    split
    · exact agree q ‹_›
    · rw [List.getElem?_eq_none (by omega)]
  have hb : b = b.take a.length ++ b[a.length] :: b.drop (a.length + 1) := by
    rw [← List.drop_eq_getElem_cons len, List.take_append_drop]
  have key := lt_append_cons (b.take a.length) b[a.length] (b.drop (a.length + 1))
  rw [← hb, ← ta] at key
  exact key

theorem list_lt_or_eq_of_le {a b : List Nat} (h : BLe a b) : BLt a b ∨ a = b := by
  by_cases e : a = b
  · exact .inr e
  · by_cases l : BLt a b
    · exact .inl l
    · exact absurd (Std.Trichotomous.trichotomous (r := fun x y : List Nat => @LT.lt (List Nat) List.instLT x y) a b l h) e

/-- The bytes of a slice as numbers. -/
def bytesOf (a : Slice U8) : List Nat := a.val.map (·.val)

theorem bytesOf_getElem? (a : Slice U8) (q : Nat) : (bytesOf a)[q]? = (a.val[q]?).map (·.val) := by
  simp [bytesOf]

theorem bytesOf_lt_of_diff {a b : Slice U8} {j : Nat} (ha : j < a.val.length)
    (hb : j < b.val.length) (agree : ∀ q < j, a.val[q]? = b.val[q]?)
    (lt : (a.val[j]).val < (b.val[j]).val) : BLt (bytesOf a) (bytesOf b) := by
  apply lt_of_first_diff (j := j) (by simpa [bytesOf] using ha) (by simpa [bytesOf] using hb)
  · intro q hq
    rw [bytesOf_getElem?, bytesOf_getElem?, agree q hq]
  · simpa [bytesOf] using lt

theorem bytesOf_lt_of_prefix {a b : Slice U8} (len : a.val.length < b.val.length)
    (agree : ∀ q < a.val.length, a.val[q]? = b.val[q]?) : BLt (bytesOf a) (bytesOf b) := by
  apply lt_of_prefix (by simpa [bytesOf] using len)
  intro q hq
  rw [bytesOf_getElem?, bytesOf_getElem?, agree q (by simpa [bytesOf] using hq)]

/-! ### `cmp_bytes` -/

private theorem cmp_loop_stopped' (a b : Slice U8) (n i : Usize) (res : I32) (out : I32)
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

/-- `cmp_bytes_loop` from `i` with no difference found yet: a nonzero result is the sign of the
first difference in `[i, n)`. -/
theorem cmp_loop_nonzero (a b : Slice U8) (n : Usize) (hna : n.val ≤ a.val.length)
    (hnb : n.val ≤ b.val.length) :
    ∀ (fuel : Nat) (i : Usize) (res : I32), n.val - i.val = fuel →
      ssa.atoms.cmp_bytes_loop a b n i 0#i32 = ok res → res ≠ 0#i32 →
      ∃ j, i.val ≤ j ∧ j < n.val ∧ (∀ q, i.val ≤ q → q < j → a.val[q]? = b.val[q]?) ∧
        ∃ (ja : j < a.val.length) (jb : j < b.val.length),
          (res = (-1)#i32 ∧ (a.val[j]).val < (b.val[j]).val) ∨
          (res = 1#i32 ∧ (b.val[j]).val < (a.val[j]).val) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro i res hfuel h nz
  unfold ssa.atoms.cmp_bytes_loop at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at hr
  unfold ssa.atoms.cmp_bytes_loop.body at hr
  by_cases hin : i < n
  · have hin' : i.val < n.val := hin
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
    split at hres1
    · rename_i lt
      have := Result.ok_injective hres1
      subst this
      have := cmp_loop_stopped' a b n i3 _ res (by decide) h
      subst this
      exact ⟨i.val, Nat.le_refl _, hin', fun q h1 h2 => absurd h2 (by omega), hxa, hyb,
        .inl ⟨rfl, lt⟩⟩
    · split at hres1
      · rename_i _ gt
        have := Result.ok_injective hres1
        subst this
        have := cmp_loop_stopped' a b n i3 _ res (by decide) h
        subst this
        exact ⟨i.val, Nat.le_refl _, hin', fun q h1 h2 => absurd h2 (by omega), hxa, hyb,
          .inr ⟨rfl, gt⟩⟩
      · rename_i lt gt
        have r0 := Result.ok_injective hres1
        subst r0
        have same : a.val[i.val] = b.val[i.val] := by
          apply UScalar.eq_of_val_eq
          have lt' : ¬ (a.val[i.val]).val < (b.val[i.val]).val := lt
          have gt' : ¬ (a.val[i.val]).val > (b.val[i.val]).val := gt
          omega
        obtain ⟨j, hij, hjn, agree, rest⟩ := ih (n.val - i3.val) (by omega) i3 res rfl h nz
        refine ⟨j, by omega, hjn, fun q h1 h2 => ?_, rest⟩
        rcases Nat.eq_or_lt_of_le h1 with e | later
        · subst e
          rw [List.getElem?_eq_getElem hxa, List.getElem?_eq_getElem hyb, same]
        · exact agree q (by omega) h2
  · simp only [hin, ↓reduceIte] at hr
    have e := Result.ok_injective hr
    subst e
    dsimp only at h
    have := Result.ok_injective h
    subst this
    exact absurd rfl nz

/-- **`cmp_bytes` is the lexicographic comparison of the byte strings.** -/
theorem cmp_bytes_spec {a b : Slice U8} {r : I32} (h : ssa.atoms.cmp_bytes a b = ok r) :
    (r = (-1)#i32 ∧ BLt (bytesOf a) (bytesOf b)) ∨ (r = 0#i32 ∧ a.val = b.val) ∨
      (r = 1#i32 ∧ BLt (bytesOf b) (bytesOf a)) := by
  by_cases r0 : r = 0#i32
  · subst r0
    exact .inr (.inl ⟨rfl, cmp_bytes_zero h⟩)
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
    have e := Result.ok_injective h
    subst e
    have nz : res ≠ 0#i32 := by
      intro z; subst z; simp at c
    obtain ⟨j, _, hjn, agree, ja, jb, cases⟩ :=
      cmp_loop_nonzero a b n (by omega) (by omega) _ 0#usize res rfl hres nz
    rcases cases with ⟨rfl, lt⟩ | ⟨rfl, gt⟩
    · exact .inl ⟨rfl, bytesOf_lt_of_diff ja jb (fun q hq => agree q (by simp) hq) lt⟩
    · exact .inr (.inr ⟨rfl, bytesOf_lt_of_diff jb ja
        (fun q hq => (agree q (by simp) hq).symm) gt⟩)
  · rename_i c
    have rz : res = 0#i32 := by
      first
        | exact IScalar.eq_of_val_eq (by simpa using c)
        | simpa using c
    subst rz
    have agree := cmp_loop_zero a b n _ 0#usize rfl hres
    try dsimp only at h
    split at h
    · rename_i c1
      have c1' : a.val.length < b.val.length := by simpa [Slice.len_val] using c1
      have e := Result.ok_injective h
      subst e
      exact .inl ⟨rfl, bytesOf_lt_of_prefix c1' (fun q hq => agree q (by simp) (by omega))⟩
    · split at h
      · rename_i c1 c2
        have c2' : a.val.length > b.val.length := by simpa [Slice.len_val] using c2
        have e := Result.ok_injective h
        subst e
        exact .inr (.inr ⟨rfl, bytesOf_lt_of_prefix c2'
          (fun q hq => (agree q (by simp) (by omega)).symm)⟩)
      · have e := Result.ok_injective h
        subst e
        exact absurd rfl r0

/-! ### The key order: by name, then by index -/

/-- The name of appearance `x` of `v`, as bytes (`[]` past the end). -/
def nameAt (v : List String) (x : Nat) : List Nat :=
  ((v[x]?).map fun s => (beamc_core.utf8Bytes s).map (·.val)).getD []

/-- **The order `sort_by_name` sorts by**: name, then index. -/
def KeyLt (v : List String) (x y : U32) : Prop :=
  BLt (nameAt v x.val) (nameAt v y.val) ∨ (nameAt v x.val = nameAt v y.val ∧ x.val < y.val)

theorem keyLt_trans {v : List String} {x y z : U32} (h1 : KeyLt v x y) (h2 : KeyLt v y z) :
    KeyLt v x z := by
  rcases h1 with a | ⟨a, b⟩ <;> rcases h2 with c | ⟨c, d⟩
  · exact .inl (List.lt_trans a c)
  · exact .inl (c ▸ a)
  · exact .inl (a ▸ c)
  · exact .inr ⟨a.trans c, Nat.lt_trans b d⟩

theorem keyLt_name_le {v : List String} {x y : U32} (h : KeyLt v x y) :
    BLe (nameAt v x.val) (nameAt v y.val) := by
  rcases h with a | ⟨a, _⟩
  · exact List.le_of_lt a
  · exact a ▸ List.le_refl _

theorem nameAt_of_get {v : List String} {x : Nat} (hx : x < v.length) :
    nameAt v x = (beamc_core.utf8Bytes v[x]).map (·.val) := by
  unfold nameAt
  rw [List.getElem?_eq_getElem hx]
  rfl

/-- The name bytes `merge_names` / `finish` read for an index: `as_bytes` of `names[x]`. -/
theorem name_bytes {v : Slice String} {x : U32} {s : String} {b : Slice U8}
    (hs : Slice.index_usize v (UScalar.cast .Usize x) = ok s)
    (hb : alloc.string.String.as_bytes s = ok b) : bytesOf b = nameAt v.val x.val := by
  obtain ⟨hi, rfl⟩ := slice_index_ok hs
  have e := cast_u32_usize x
  unfold nameAt
  rw [bytesOf, as_bytes_val hb, ← e, List.getElem?_eq_getElem hi]
  rfl

/-! ### `merge_names` keeps the order -/

theorem seg_cons {α} (l : List α) {i hi : Nat} (h : i < hi) (hl : hi ≤ l.length) :
    seg l i hi = l[i]'(by omega) :: seg l (i + 1) hi := by
  unfold seg
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp

theorem seg_empty {α} (l : List α) {i hi : Nat} (h : hi ≤ i) : seg l i hi = [] := by
  unfold seg
  apply List.drop_eq_nil_of_le
  simp; omega

/-- One `merge_names` loop run, from runs `[i, mid)` and `[j, hi)` of `src` that are sorted by
`KeyLt`, the left one's indices below the right one's, and a sorted output `[lo, k)` below both,
writes a sorted `[lo, hi)`. -/
theorem merge_loop_sorted (src : Slice U32) (mid hi : Usize) (names : Slice String) (lo : Nat)
    (hsrc : hi.val ≤ src.val.length) :
    ∀ (fuel : Nat) (dst : Slice U32) (i j k : Usize) (out : Slice U32),
      hi.val - k.val = fuel →
      lo ≤ i.val → i.val ≤ mid.val → mid.val ≤ j.val → j.val ≤ hi.val →
      k.val + mid.val = i.val + j.val → lo ≤ k.val → hi.val ≤ dst.val.length →
      List.Pairwise (KeyLt names.val) (seg src.val i.val mid.val) →
      List.Pairwise (KeyLt names.val) (seg src.val j.val hi.val) →
      (∀ x ∈ seg src.val i.val mid.val, ∀ y ∈ seg src.val j.val hi.val, x.val < y.val) →
      List.Pairwise (KeyLt names.val) (seg dst.val lo k.val) →
      (∀ x ∈ seg dst.val lo k.val,
        ∀ y ∈ seg src.val i.val mid.val ++ seg src.val j.val hi.val, KeyLt names.val x y) →
      ssa.atoms.merge_names_loop src dst mid hi names i j k = ok out →
      List.Pairwise (KeyLt names.val) (seg out.val lo hi.val) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro dst i j k out hfuel hlo hi_mid hmid_j hj_hi hsum hlo_k hdst sortL sortR lr sortD below h
  unfold ssa.atoms.merge_names_loop at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at hr
  unfold ssa.atoms.merge_names_loop.body at hr
  by_cases hk : k < hi
  · have hk' : k.val < hi.val := hk
    simp only [hk, ↓reduceIte] at hr
    obtain ⟨tl, htl, hr⟩ := (bind_ok_iff _ _ _).mp hr
    -- what the choice tells about the two heads
    have tl_left : tl = true → ∃ him : i.val < mid.val,
        ∀ hjh : j.val < hi.val,
          BLe (nameAt names.val (src.val[i.val]'(by omega)).val)
            (nameAt names.val (src.val[j.val]'(by omega)).val) := by
      intro htrue
      by_cases hm : i < mid
      · have hm' : i.val < mid.val := hm
        refine ⟨hm', fun hjh => ?_⟩
        have hjh' : j < hi := hjh
        simp only [hm, hjh', ↓reduceIte, lift, bind_ok, bind_ok_iff] at htl
        obtain ⟨x1, hx1, s, hs, s1, hs1, y1, hy1, t, ht, t1, ht1, c, hc, htl⟩ := htl
        obtain ⟨_, rfl⟩ := slice_index_ok hx1
        obtain ⟨_, rfl⟩ := slice_index_ok hy1
        rw [← name_bytes hs hs1, ← name_bytes ht ht1]
        have e := Result.ok_injective htl
        rw [← e] at htrue
        have cle : c ≤ 0#i32 := by simpa using htrue
        rcases cmp_bytes_spec hc with ⟨rfl, lt⟩ | ⟨rfl, eq⟩ | ⟨rfl, _⟩
        · exact List.le_of_lt lt
        · rw [bytesOf, bytesOf, eq]; exact List.le_refl _
        · exact absurd cle (by decide)
      · simp only [hm, ↓reduceIte] at htl
        have := Result.ok_injective htl
        rw [← this] at htrue
        exact absurd (by simpa using htrue) hm
    have tl_right : tl = false → ∃ hjh : j.val < hi.val,
        ∀ him : i.val < mid.val,
          BLt (nameAt names.val (src.val[j.val]'(by omega)).val)
            (nameAt names.val (src.val[i.val]'(by omega)).val) := by
      intro hfalse
      by_cases hm : i < mid
      · have hm' : i.val < mid.val := hm
        by_cases hjh : j < hi
        · have hjh' : j.val < hi.val := hjh
          refine ⟨hjh', fun _ => ?_⟩
          simp only [hm, hjh, ↓reduceIte, lift, bind_ok, bind_ok_iff] at htl
          obtain ⟨x1, hx1, s, hs, s1, hs1, y1, hy1, t, ht, t1, ht1, c, hc, htl⟩ := htl
          obtain ⟨_, rfl⟩ := slice_index_ok hx1
          obtain ⟨_, rfl⟩ := slice_index_ok hy1
          rw [← name_bytes hs hs1, ← name_bytes ht ht1]
          have e := Result.ok_injective htl
          rw [← e] at hfalse
          have cgt : ¬ c ≤ 0#i32 := by simpa using hfalse
          rcases cmp_bytes_spec hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, gt⟩
          · exact absurd (by decide) cgt
          · exact absurd (by decide) cgt
          · exact gt
        · simp only [hm, hjh, ↓reduceIte] at htl
          have := Result.ok_injective htl
          rw [← this] at hfalse
          simp [hm] at hfalse
      · have : i.val = mid.val := by have : ¬ i.val < mid.val := hm; omega
        exact ⟨by omega, fun him => absurd him (by omega)⟩
    obtain ⟨⟨d1, i1, j1⟩, hstep, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨k1, hk1, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have nk := add_one_val hk1
    have e := Result.ok_injective hr
    subst e
    dsimp only at h
    split at hstep
    · rename_i htrue
      obtain ⟨him, headLe⟩ := tl_left htrue
      obtain ⟨x, hx, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
      obtain ⟨s, hs, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
      obtain ⟨i3, hi3, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
      have ni := add_one_val hi3
      have e := Result.ok_injective hstep
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨hisrc, rfl⟩ := slice_index_ok hx
      obtain ⟨hkd, hsv⟩ := slice_update_ok hs
      have segL := seg_cons src.val him (by omega)
      rw [segL] at sortL lr below
      have xr : ∀ y ∈ seg src.val (i.val + 1) mid.val ++ seg src.val j.val hi.val,
          KeyLt names.val src.val[i.val] y := by
        intro y hy
        rcases List.mem_append.mp hy with yl | yr
        · exact List.rel_of_pairwise_cons sortL yl
        · have hjh : j.val < hi.val := by
            rcases Nat.lt_or_ge j.val hi.val with c | c
            · exact c
            · rw [seg_empty _ c] at yr; simp at yr
          have segR := seg_cons src.val hjh (by omega)
          rw [segR] at yr
          have headR : KeyLt names.val src.val[i.val] (src.val[j.val]'(by omega)) := by
            rcases list_lt_or_eq_of_le (headLe hjh) with lt | eq
            · exact .inl lt
            · refine .inr ⟨eq, lr _ (List.mem_cons_self) _ ?_⟩
              rw [segR]; exact List.mem_cons_self
          rcases List.mem_cons.mp yr with rfl | ylater
          · exact headR
          · rw [segR] at sortR
            exact keyLt_trans headR (List.rel_of_pairwise_cons sortR ylater)
      refine ih (hi.val - k1.val) (by omega) _ _ _ k1 out rfl
        (by omega) (by omega) hmid_j hj_hi (by omega) (by omega)
        (by rw [hsv, List.length_set]; exact hdst)
        (by rw [ni]; exact sortL.of_cons) sortR
        (fun x hx y hy => lr x (by rw [ni] at hx; exact List.mem_cons_of_mem _ hx) y hy)
        ?_ ?_ h
      · rw [hsv, nk, seg_set _ _ (by omega) hkd]
        refine List.pairwise_append.mpr ⟨sortD, List.pairwise_singleton _ _, ?_⟩
        intro z hz w hw
        rw [List.mem_singleton] at hw
        subst hw
        exact below z hz _ (List.mem_append_left _ List.mem_cons_self)
      · rw [hsv, nk, seg_set _ _ (by omega) hkd, ni]
        intro z hz y hy
        rcases List.mem_append.mp hz with zd | zx
        · exact below z zd y (by
            rcases List.mem_append.mp hy with yl | yr
            · exact List.mem_append_left _ (List.mem_cons_of_mem _ yl)
            · exact List.mem_append_right _ yr)
        · rw [List.mem_singleton] at zx
          subst zx
          exact xr y hy
    · rename_i hfalse
      obtain ⟨hjh, headLt⟩ := tl_right (by simpa using hfalse)
      obtain ⟨x, hx, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
      obtain ⟨s, hs, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
      obtain ⟨j3, hj3, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
      have nj := add_one_val hj3
      have e := Result.ok_injective hstep
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨hjsrc, rfl⟩ := slice_index_ok hx
      obtain ⟨hkd, hsv⟩ := slice_update_ok hs
      have segR := seg_cons src.val hjh (by omega)
      rw [segR] at sortR lr below
      have xr : ∀ y ∈ seg src.val i.val mid.val ++ seg src.val (j.val + 1) hi.val,
          KeyLt names.val src.val[j.val] y := by
        intro y hy
        rcases List.mem_append.mp hy with yl | yr
        · have him : i.val < mid.val := by
            rcases Nat.lt_or_ge i.val mid.val with c | c
            · exact c
            · rw [seg_empty _ c] at yl; simp at yl
          have segL := seg_cons src.val him (by omega)
          rw [segL] at yl
          have headR : KeyLt names.val src.val[j.val] (src.val[i.val]'(by omega)) :=
            .inl (headLt him)
          rcases List.mem_cons.mp yl with rfl | ylater
          · exact headR
          · rw [segL] at sortL
            exact keyLt_trans headR (List.rel_of_pairwise_cons sortL ylater)
        · exact List.rel_of_pairwise_cons sortR yr
      refine ih (hi.val - k1.val) (by omega) _ _ _ k1 out rfl
        hlo hi_mid (by omega) (by omega) (by omega) (by omega)
        (by rw [hsv, List.length_set]; exact hdst)
        sortL (by rw [nj]; exact sortR.of_cons)
        (fun x hx y hy => lr x hx y (by rw [nj] at hy; exact List.mem_cons_of_mem _ hy))
        ?_ ?_ h
      · rw [hsv, nk, seg_set _ _ (by omega) hkd]
        refine List.pairwise_append.mpr ⟨sortD, List.pairwise_singleton _ _, ?_⟩
        intro z hz w hw
        rw [List.mem_singleton] at hw
        subst hw
        exact below z hz _ (List.mem_append_right _ List.mem_cons_self)
      · rw [hsv, nk, seg_set _ _ (by omega) hkd, nj]
        intro z hz y hy
        rcases List.mem_append.mp hz with zd | zx
        · exact below z zd y (by
            rcases List.mem_append.mp hy with yl | yr
            · exact List.mem_append_left _ yl
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ yr))
        · rw [List.mem_singleton] at zx
          subst zx
          exact xr y hy
  · have hk' : ¬ k.val < hi.val := hk
    simp only [hk, ↓reduceIte] at hr
    have e := Result.ok_injective hr
    subst e
    dsimp only at h
    have e := Result.ok_injective h
    subst e
    have hk_eq : k.val = hi.val := by omega
    rw [← hk_eq]
    exact sortD

/-! ### `sort_by_name` sorts -/

/-- Block `b` of width `w` of `l` (length `n`): `[b * w, min ((b + 1) * w) n)`. -/
def BlockSorted (v : List String) (l : List U32) (n w : Nat) : Prop :=
  ∀ b, b * w < n →
    List.Pairwise (KeyLt v) (seg l (b * w) (min (b * w + w) n)) ∧
    ∀ x ∈ seg l (b * w) (min (b * w + w) n), b * w ≤ x.val ∧ x.val < min (b * w + w) n

theorem seg_mem_bound {α} {l : List α} {lo hi : Nat} {x : α} (h : x ∈ seg l lo hi) :
    ∃ p, lo ≤ p ∧ p < hi ∧ ∃ hp : p < l.length, l[p] = x := by
  unfold seg at h
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem h
  simp only [List.length_drop, List.length_take] at hq
  refine ⟨lo + q, by omega, by omega, by omega, ?_⟩
  simp [List.getElem_drop, List.getElem_take]

theorem seg_congr {α} {l l' : List α} {lo hi : Nat} (hl : hi ≤ l.length) (hl' : hi ≤ l'.length)
    (same : ∀ p, lo ≤ p → p < hi → l[p]? = l'[p]?) : seg l lo hi = seg l' lo hi := by
  unfold seg
  apply List.ext_getElem?
  intro q
  simp only [List.getElem?_drop, List.getElem?_take]
  split
  · exact same _ (by omega) ‹_›
  · rfl

/-- One pass of `sort_by_name` merges each pair of sorted blocks of width `width` into a sorted
block of width `2 * width`. -/
theorem block_loop_sorted (idx : Slice U32) (names : Slice String) (n width : Usize)
    (hidx : idx.val.length = n.val) (hw : 1 ≤ width.val)
    (sorted : BlockSorted names.val idx.val n.val width.val) :
    ∀ (fuel : Nat) (buf : alloc.vec.Vec U32) (lo : Usize) (out : alloc.vec.Vec U32),
      n.val - lo.val = fuel → buf.val.length = n.val →
      (∃ c, lo.val = c * (2 * width.val)) →
      (∀ b, b * (2 * width.val) < min lo.val n.val →
        List.Pairwise (KeyLt names.val)
          (seg buf.val (b * (2 * width.val)) (min (b * (2 * width.val) + 2 * width.val) n.val)) ∧
        ∀ x ∈ seg buf.val (b * (2 * width.val)) (min (b * (2 * width.val) + 2 * width.val) n.val),
          b * (2 * width.val) ≤ x.val ∧
            x.val < min (b * (2 * width.val) + 2 * width.val) n.val) →
      ssa.atoms.sort_by_name_loop0_loop0 idx names n buf width lo = ok out →
      BlockSorted names.val out.val n.val (2 * width.val) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro buf lo out hfuel hbuf ⟨c, hc⟩ done h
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
    -- the two input blocks: `2c` and `2c + 1` of width `width`
    have eL : 2 * c * width.val = lo.val := by rw [hc, Nat.mul_assoc, Nat.mul_left_comm]
    have blockL := sorted (2 * c) (by rw [eL]; exact hlo')
    rw [eL, show min (lo.val + width.val) n.val = mid.val by omega] at blockL
    have blockR : List.Pairwise (KeyLt names.val) (seg idx.val mid.val hi.val) ∧
        ∀ x ∈ seg idx.val mid.val hi.val, mid.val ≤ x.val ∧ x.val < hi.val := by
      by_cases m : mid.val < n.val
      · have eR : (2 * c + 1) * width.val = mid.val := by
          rw [Nat.add_mul, Nat.one_mul, eL]; omega
        have bR := sorted (2 * c + 1) (by rw [eR]; exact m)
        rw [eR, show min (mid.val + width.val) n.val = hi.val by omega] at bR
        exact bR
      · rw [seg_empty _ (show hi.val ≤ mid.val by omega)]
        simp
    have sortedOut := merge_loop_sorted idx mid hi names lo.val (by omega) (hi.val - lo.val) sl lo
      mid lo s1 rfl (Nat.le_refl _) (by omega) (Nat.le_refl _) (by omega) rfl (Nat.le_refl _)
      (by rw [slv, hbuf]; omega) blockL.1 blockR.1
      (fun x hx y hy => by
        have := (blockL.2 x hx).2
        have := (blockR.2 y hy).1
        omega)
      (by simp [seg_self]) (by simp [seg_self]) hs1
    have b1v : (back s1).val = s1.val := by rw [hback]; rfl
    refine ih (n.val - lo1.val) (by omega) (back s1) lo1 out rfl (by rw [b1v, len, slv, hbuf])
      ⟨c + 1, by rw [lo1v, hc, Nat.add_mul, Nat.one_mul, i1v]⟩ ?_ h
    intro b hb
    rw [b1v]
    by_cases old : b * (2 * width.val) < min lo.val n.val
    · obtain ⟨s, inr⟩ := done b old
      have same : seg s1.val (b * (2 * width.val)) (min (b * (2 * width.val) + 2 * width.val) n.val) =
          seg buf.val (b * (2 * width.val)) (min (b * (2 * width.val) + 2 * width.val) n.val) := by
        have bc : b < c := by
          rcases Nat.lt_or_ge b c with x | x
          · exact x
          · exfalso
            have := Nat.mul_le_mul_right (2 * width.val) x
            rw [hc] at old; omega
        have bend : b * (2 * width.val) + 2 * width.val ≤ lo.val := by
          rw [hc]
          have := Nat.mul_le_mul_right (2 * width.val) (show b + 1 ≤ c by omega)
          rw [Nat.add_mul, Nat.one_mul] at this
          exact this
        apply seg_congr (by rw [len, slv, hbuf]; omega) (by rw [hbuf]; omega)
        intro p _ hp
        rw [keep p (.inl (by omega)), slv]
      rw [same]
      exact ⟨s, inr⟩
    · -- the block just merged
      have bc : b = c := by
        have hb' : b * (2 * width.val) < lo.val + 2 * width.val := by
          rw [lo1v] at hb; omega
        have lo_le : lo.val ≤ b * (2 * width.val) := by omega
        rw [hc] at hb' lo_le
        have h1 : c ≤ b := by
          by_contra x
          have := Nat.mul_lt_mul_of_pos_right (show b < c by omega) (show 0 < 2 * width.val by omega)
          omega
        have h2 : b < c + 1 := by
          by_contra x
          have := Nat.mul_le_mul_right (2 * width.val) (show c + 1 ≤ b by omega)
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        omega
      subst bc
      rw [← hc, show min (lo.val + 2 * width.val) n.val = hi.val by omega]
      refine ⟨sortedOut, fun x hx => ?_⟩
      have xm : x ∈ seg idx.val lo.val mid.val ++ seg idx.val mid.val hi.val := perm.mem_iff.mp hx
      rcases List.mem_append.mp xm with xl | xr
      · have := blockL.2 x xl; omega
      · have := blockR.2 x xr; omega
  · have hlo' : ¬ lo.val < n.val := hlo
    simp only [hlo, ↓reduceIte] at hr
    have e := Result.ok_injective hr
    subst e
    dsimp only at h
    have e := Result.ok_injective h
    subst e
    intro b hb
    exact done b (by omega)

/-- The passes of `sort_by_name` from `width` on, with blocks of `width` sorted, sort the whole. -/
theorem pass_loop_sorted (names : Slice String) (n : Usize) :
    ∀ (fuel : Nat) (idx : Slice U32) (buf : alloc.vec.Vec U32) (width : Usize) (out : Slice U32),
      n.val - width.val = fuel → 1 ≤ width.val →
      idx.val.length = n.val → buf.val.length = n.val →
      BlockSorted names.val idx.val n.val width.val →
      ssa.atoms.sort_by_name_loop0 idx names n buf width = ok out →
      List.Pairwise (KeyLt names.val) out.val := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro idx buf width out hfuel hw hidx hbuf sorted h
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
    obtain ⟨len1, _⟩ := block_loop_perm idx names n width hidx hw (n.val - 0) buf 0#usize buf1
      (by simp) hbuf (by simp) hb1
    have sorted1 := block_loop_sorted idx names n width hidx hw sorted (n.val - 0) buf 0#usize buf1
      (by simp) hbuf ⟨0, by simp⟩ (fun b hb => by simp at hb) hb1
    have copied := copy_loop_eq n buf1 len1 n.val idx 0#usize idx1 (by simp) hidx
      (fun p hp => by simp at hp) hi1
    refine ih (n.val - w1.val) (by omega) idx1 buf1 w1 out rfl (by omega)
      (by rw [copied, len1]) len1 ?_ h
    rw [copied, w1v, Nat.mul_comm]
    exact sorted1
  · have hwn' : ¬ width.val < n.val := hwn
    simp only [hwn, ↓reduceIte] at hr
    have e := Result.ok_injective hr
    subst e
    dsimp only at h
    have e := Result.ok_injective h
    subst e
    by_cases n0 : n.val = 0
    · rw [List.eq_nil_of_length_eq_zero (by omega : idx.val.length = 0)]
      exact List.Pairwise.nil
    · have b0 := (sorted 0 (by omega)).1
      simp only [Nat.zero_mul, Nat.zero_add, show min width.val n.val = n.val by omega] at b0
      unfold seg at b0
      rwa [List.drop_zero, List.take_of_length_le (by omega)] at b0

/-- **`sort_by_name` sorts `0 .. n` by name, ties by index.** -/
theorem sort_by_name_sorted {idx : Slice U32} {names : Slice String} {out : Slice U32}
    (range : idx.val.map (·.val) = List.range idx.val.length)
    (h : ssa.atoms.sort_by_name idx names = ok out) : List.Pairwise (KeyLt names.val) out.val := by
  unfold ssa.atoms.sort_by_name at h
  obtain ⟨buf, hbuf, h⟩ := (bind_ok_iff _ _ _).mp h
  have hb : buf.val = (alloc.vec.Vec.new U32).val.resize (Slice.len idx).val 0#u32 := by
    have s := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (Slice.len idx) 0#u32 rfl
    rw [hbuf] at s
    exact (WP.spec_ok buf).mp s
  have blen : buf.val.length = (Slice.len idx).val := by
    rw [hb]; simp [List.resize]
  have nlen : (Slice.len idx).val = idx.val.length := by simp [Slice.len_val]
  refine pass_loop_sorted names (Slice.len idx) _ idx buf 1#usize out rfl (by simp)
    (by rw [nlen]) blen ?_ h
  intro b hb
  simp only [Nat.mul_one, show (1#usize : Usize).val = 1 from rfl] at hb ⊢
  rw [nlen] at hb ⊢
  have e : min (b + 1) idx.val.length = b + 1 := by omega
  rw [e, seg_cons _ (by omega) (by omega), seg_self]
  have val : (idx.val[b]'hb).val = b := by
    have := congrArg (fun l => l[b]?) range
    simp only [List.getElem?_map, List.getElem?_eq_getElem hb, List.getElem?_range hb,
      Option.map_some] at this
    exact Option.some_injective _ this
  refine ⟨List.pairwise_singleton _ _, fun x hx => ?_⟩
  rw [List.mem_singleton] at hx
  subst hx
  omega

/-! ### `AtomCollector.finish`: first appearances and ids -/

/-- `b` is the first appearance of `a`'s name in `v`. -/
def IsFirst (v : List String) (a b : Nat) : Prop :=
  b ≤ a ∧ v[b]? = v[a]? ∧ ∀ x < b, v[x]? ≠ v[a]?

theorem keyLt_ne {v : List String} {x y : U32} (h : KeyLt v x y) : x.val ≠ y.val := by
  intro e
  rcases h with a | ⟨_, b⟩
  · rw [e] at a; exact List.lt_irrefl _ a
  · omega

/-- Equal names: a `KeyLt` pair is in index order. -/
theorem keyLt_same_name {v : List String} {x y : U32} (h : KeyLt v x y)
    (same : nameAt v x.val = nameAt v y.val) : x.val < y.val := by
  rcases h with a | ⟨_, b⟩
  · rw [same] at a; exact absurd a (List.lt_irrefl _)
  · exact b

theorem nameAt_congr {v : List String} {x y : Nat} (h : v[x]? = v[y]?) :
    nameAt v x = nameAt v y := by
  simp only [nameAt, h]

/-- In an order sorted by `KeyLt` that lists every appearance, an entry whose name differs from
its predecessor's (or that comes first) is the first appearance of its name. -/
theorem first_of_sorted {v : List String} {order : List U32}
    (sorted : List.Pairwise (KeyLt v) order)
    (onto : ∀ x < v.length, ∃ q, ∃ hq : q < order.length, (order[q]).val = x)
    {k : Nat} (hk : k < order.length)
    (head : ∀ hk1 : 0 < k, nameAt v (order[k - 1]'(by omega)).val ≠ nameAt v (order[k]).val) :
    ∀ x < (order[k]).val, x < v.length → v[x]? ≠ v[(order[k]).val]? := by
  intro x hx hxv same
  obtain ⟨q, hq, rfl⟩ := onto x hxv
  have nm := nameAt_congr same
  have pw := List.pairwise_iff_getElem.mp sorted
  rcases Nat.lt_trichotomy q k with lt | eq | gt
  · have kpos : 0 < k := by omega
    rcases Nat.eq_or_lt_of_le (show q ≤ k - 1 by omega) with e | lt'
    · subst e
      exact head kpos nm
    · have h1 := keyLt_name_le (pw q (k - 1) hq (by omega) lt')
      have h2 := keyLt_name_le (pw (k - 1) k (by omega) hk (by omega))
      rw [nm] at h1
      exact head kpos (List.le_antisymm h2 h1)
  · subst eq; omega
  · have := keyLt_same_name (pw k q hk hq gt) nm.symm
    omega

/-- What `finish_loop1` keeps for the processed positions `[0, k)` of `order`: each entry's
representative is the first appearance of its name. -/
theorem finish_loop1_first (v : alloc.vec.Vec String) (n : Usize) (order : alloc.vec.Vec U32)
    (sorted : List.Pairwise (KeyLt v.val) order.val) (hlen : order.val.length = n.val)
    (bound : ∀ q (hq : q < order.val.length), (order.val[q]).val < v.val.length)
    (onto : ∀ x < v.val.length, ∃ q, ∃ hq : q < order.val.length, (order.val[q]).val = x) :
    ∀ (fuel : Nat) (rep : alloc.vec.Vec U32) (k : Usize) (out : alloc.vec.Vec U32),
      n.val - k.val = fuel → k.val ≤ n.val → rep.val.length = v.val.length →
      (∀ p (hp : p < order.val.length), p < k.val → ∃ r, repOf rep (order.val[p]).val = some r ∧
        IsFirst v.val (order.val[p]).val r) →
      ssa.atoms.AtomCollector.finish_loop1 v n order rep k = ok out →
      out.val.length = v.val.length ∧
      ∀ p (hp : p < order.val.length), ∃ r, repOf out (order.val[p]).val = some r ∧
        IsFirst v.val (order.val[p]).val r := by
  have pw := List.pairwise_iff_getElem.mp sorted
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro rep k out hfuel hk hrep inv h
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
    have aBound := bound k.val hka
    -- the new representative of `a = order[k]`
    have step : ∃ y : U32, rep1.val = rep.val.set (order.val[k.val]).val y ∧
        IsFirst v.val (order.val[k.val]).val y.val := by
      have selfFirst : (∀ hk1 : 0 < k.val, nameAt v.val (order.val[k.val - 1]'(by omega)).val ≠
          nameAt v.val (order.val[k.val]).val) →
          IsFirst v.val (order.val[k.val]).val (order.val[k.val]).val := by
        intro head
        refine ⟨Nat.le_refl _, rfl, fun x hx => ?_⟩
        exact first_of_sorted sorted onto hka head x hx (by omega)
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
        have bytesA : bytesOf s1 = nameAt v.val (order.val[i.val]).val := by
          rw [← i2v, nameAt_of_get hsai, bytesOf, as_bytes_val hs1]
        have bytesB : bytesOf s3 = nameAt v.val (order.val[k.val]).val := by
          rw [← i3v, nameAt_of_get hsbi, bytesOf, as_bytes_val hs3]
        have iEq : order.val[i.val] = order.val[k.val - 1]'(by omega) := by
          simp only [iv]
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
          refine ⟨_, by rw [hset, i8v], ?_⟩
          -- the predecessor's representative
          obtain ⟨r, hr, first⟩ := inv i.val hii (by omega)
          have rv : (rep.val[i6.val]).val = r := by
            have := hr
            simp only [repOf, ← i6v, List.getElem?_map, List.getElem?_eq_getElem hi7i,
              Option.map_some] at this
            exact Option.some.inj this
          rw [rv]
          have sameOpt : v.val[(order.val[i.val]).val]? = v.val[(order.val[k.val]).val]? := by
            rw [← i2v, ← i3v, List.getElem?_eq_getElem hsai, List.getElem?_eq_getElem hsbi, same]
          have before : (order.val[i.val]).val < (order.val[k.val]).val :=
            keyLt_same_name (pw i.val k.val hii hka (by omega)) (nameAt_congr sameOpt)
          obtain ⟨r_le, r_name, r_min⟩ := first
          exact ⟨by omega, r_name.trans sameOpt, fun x hx => sameOpt ▸ r_min x hx⟩
        · rename_i nonzero
          obtain ⟨i5, hi5, hrep1⟩ := (bind_ok_iff _ _ _).mp hrep1
          have i5v : i5.val = (order.val[k.val]).val := by
            rw [← Result.ok_injective hi5]; exact cast_u32_usize _
          obtain ⟨⟨_, back⟩, hback, hrep1⟩ := (bind_ok_iff _ _ _).mp hrep1
          obtain ⟨hb, hset⟩ := vec_index_mut_ok hback
          have e := Result.ok_injective hrep1
          subst e
          refine ⟨_, by rw [hset, i5v], selfFirst fun _ eqn => ?_⟩
          rw [← iEq, ← bytesA, ← bytesB] at eqn
          rcases cmp_bytes_spec hi4 with ⟨_, lt⟩ | ⟨z, _⟩ | ⟨_, gt⟩
          · rw [eqn] at lt; exact List.lt_irrefl _ lt
          · exact nonzero z
          · rw [eqn] at gt; exact List.lt_irrefl _ gt
      · rename_i kzero
        obtain ⟨i, hi, hrep1⟩ := (bind_ok_iff _ _ _).mp hrep1
        have iv : i.val = (order.val[k.val]).val := by
          rw [← Result.ok_injective hi]; exact cast_u32_usize _
        obtain ⟨⟨_, back⟩, hback, hrep1⟩ := (bind_ok_iff _ _ _).mp hrep1
        obtain ⟨hb, hset⟩ := vec_index_mut_ok hback
        have e := Result.ok_injective hrep1
        subst e
        refine ⟨_, by rw [hset, iv], selfFirst fun kpos => ?_⟩
        exact absurd kpos (by simpa using kzero)
    obtain ⟨y, hy, first⟩ := step
    refine ih (n.val - k1.val) (by omega) rep1 k1 out rfl (by omega)
      (by rw [hy, List.length_set, hrep]) ?_ h
    intro p hp hpk
    rcases Nat.lt_or_ge p k.val with old | new
    · obtain ⟨r, hr, f⟩ := inv p hp old
      have ne : (order.val[p]).val ≠ (order.val[k.val]).val :=
        keyLt_ne (pw p k.val hp hka old)
      refine ⟨r, ?_, f⟩
      unfold repOf at hr ⊢
      rw [hy, List.getElem?_set_ne (Ne.symm ne)]
      exact hr
    · have pk : p = k.val := by omega
      subst pk
      refine ⟨y.val, ?_, first⟩
      unfold repOf
      rw [hy, List.getElem?_set_self (by omega)]
      rfl
  · have hin' : ¬ k.val < n.val := hin
    simp only [hin, ↓reduceIte] at hr
    have e := Result.ok_injective hr
    subst e
    try dsimp only at h
    have e := Result.ok_injective h
    subst e
    exact ⟨hrep, fun p hp => inv p hp (by omega)⟩

/-- What `finish_loop2` keeps up to appearance `i`: every appearance before `i` has an id whose
name is its name, `names` is duplicate-free, and each of its names appears before `i`. -/
theorem finish_loop2_ids (v : alloc.vec.Vec String) (n : Usize) (rep : alloc.vec.Vec U32)
    (hn : n.val = v.val.length)
    (reps : ∀ a < n.val, ∃ r, repOf rep a = some r ∧ IsFirst v.val a r) :
    ∀ (fuel : Nat) (i : Usize) (ids : alloc.vec.Vec U32) (names : alloc.vec.Vec String)
      (ids' : alloc.vec.Vec U32) (names' : alloc.vec.Vec String),
      n.val - i.val = fuel → i.val ≤ n.val → ids.val.length = n.val →
      n.val < 2 ^ 32 → names.val.length ≤ i.val → names.val.Nodup →
      (∀ j < i.val, ∃ g : U32, ids.val[j]? = some g ∧ names.val[g.val]? = v.val[j]?) →
      (∀ s ∈ names.val, ∃ j < i.val, v.val[j]? = some s) →
      ssa.atoms.AtomCollector.finish_loop2 v n i rep ids names = ok (ids', names') →
      ids'.val.length = n.val ∧ names'.val.Nodup ∧
      ∀ j < n.val, ∃ g : U32, ids'.val[j]? = some g ∧ names'.val[g.val]? = v.val[j]? := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro i ids names ids' names' hfuel hi hids small hnames nd idsOk named h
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
    obtain ⟨rr, hrr, rFirst⟩ := reps i.val hin'
    have rrv : (rep.val[i.val]).val = rr := by
      simp only [repOf, List.getElem?_map, List.getElem?_eq_getElem hii, Option.map_some] at hrr
      exact Option.some.inj hrr
    split at hstep
    · rename_i self
      have selfv : rr = i.val := by
        rw [← rrv, ← i2v]; exact congrArg UScalar.val self
      obtain ⟨⟨_, back⟩, hback, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
      obtain ⟨hib, hset⟩ := vec_index_mut_ok hback
      obtain ⟨i4, hi4, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
      have i4v : i4.val = names.val.length := by
        have small' : names.val.length < 2 ^ 32 := by omega
        rw [← Result.ok_injective hi4, cast_usize_u32 _ (by
          rw [alloc.vec.Vec.len_val]; exact small'), alloc.vec.Vec.len_val]
      obtain ⟨s, hs, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
      obtain ⟨hsi, rfl⟩ := vec_index_ok hs
      obtain ⟨s1, hs1, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
      obtain ⟨n2, hn2, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
      have e := Result.ok_injective hstep
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have s1v : s1 = v.val[i.val] := (Result.ok_injective hs1).symm
      have n2v := vec_push_ok hn2
      subst s1v
      have fresh : v.val[i.val] ∉ names.val := by
        intro mem
        obtain ⟨j, hj, vj⟩ := named _ mem
        rw [selfv] at rFirst
        exact rFirst.2.2 j hj (by rw [vj, List.getElem?_eq_getElem hsi])
      refine ih (n.val - i3.val) (by omega) i3 _ _ ids' names' rfl (by omega)
        (by rw [hset, List.length_set, hids]) small
        (by rw [n2v, List.length_append, ni]; simp; omega)
        (by rw [n2v]; exact List.nodup_append.mpr ⟨nd, List.pairwise_singleton _ _,
          fun a am b bm => by rw [List.mem_singleton] at bm; subst bm; exact fun e => fresh (e ▸ am)⟩)
        ?_ ?_ h
      · intro j hj
        rcases Nat.lt_or_ge j i.val with old | new
        · obtain ⟨g, hg, ng⟩ := idsOk j old
          refine ⟨g, ?_, ?_⟩
          · rw [hset, List.getElem?_set_ne (by omega)]; exact hg
          · rw [n2v]
            have : g.val < names.val.length := by
              rcases hx : names.val[g.val]? with _ | _
              · rw [hx] at ng
                have := (List.getElem?_eq_none_iff.mp hx)
                exact absurd ng (by rw [List.getElem?_eq_getElem (by omega)]; simp)
              · exact (List.getElem?_eq_some_iff.mp hx).1
            rw [List.getElem?_append_left this]; exact ng
        · have ji : j = i.val := by omega
          subst ji
          refine ⟨i4, ?_, ?_⟩
          · rw [hset, List.getElem?_set_self hib]
          · rw [n2v, i4v, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_eq_getElem hsi]
            rfl
      · intro t tm
        rw [n2v] at tm
        rcases List.mem_append.mp tm with old | new
        · obtain ⟨j, hj, vj⟩ := named t old
          exact ⟨j, by omega, vj⟩
        · rw [List.mem_singleton] at new
          subst new
          exact ⟨i.val, by omega, List.getElem?_eq_getElem hsi⟩
    · rename_i differ
      have rlt : rr < i.val := by
        have ne : rr ≠ i.val := by
          intro e
          apply differ
          apply UScalar.eq_of_val_eq
          rw [i2v, rrv, e]
        have := rFirst.1
        omega
      obtain ⟨i4, hi4, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
      have i4v : i4.val = rr := by
        rw [← Result.ok_injective hi4, cast_u32_usize, rrv]
      obtain ⟨i5, hi5, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
      obtain ⟨hi5i, rfl⟩ := vec_index_ok hi5
      obtain ⟨⟨_, back⟩, hback, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
      obtain ⟨hib, hset⟩ := vec_index_mut_ok hback
      have e := Result.ok_injective hstep
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ih (n.val - i3.val) (by omega) i3 _ names ids' names' rfl (by omega)
        (by rw [hset, List.length_set, hids]) small (by omega) nd ?_
        (fun t tm => by obtain ⟨j, hj, vj⟩ := named t tm; exact ⟨j, by omega, vj⟩) h
      intro j hj
      rcases Nat.lt_or_ge j i.val with old | new
      · obtain ⟨g, hg, ng⟩ := idsOk j old
        exact ⟨g, by rw [hset, List.getElem?_set_ne (by omega)]; exact hg, ng⟩
      · have ji : j = i.val := by omega
        subst ji
        obtain ⟨g, hg, ng⟩ := idsOk rr rlt
        have gv : ids.val[i4.val] = g := by
          rw [← i4v, List.getElem?_eq_getElem hi5i] at hg
          exact Option.some.inj hg
        refine ⟨ids.val[i4.val], ?_, ?_⟩
        · rw [hset, List.getElem?_set_self hib]
        · rw [gv, ng]
          exact rFirst.2.1
  · have hin' : ¬ i.val < n.val := hin
    simp only [hin, ↓reduceIte] at hr
    have e := Result.ok_injective hr
    subst e
    try dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hids, nd, fun j hj => idsOk j (by omega)⟩

/-- **`AtomCollector.finish` is positional and duplicate-free**: its `names` have no duplicates,
and every appearance's id names that appearance (for fewer than `2^32` appearances). -/
theorem finish_ids {col : ssa.atoms.AtomCollector} {tbl : ssa.atoms.AtomTable}
    (small : col.appearances.val.length < 2 ^ 32)
    (h : ssa.atoms.AtomCollector.finish col = ok tbl) :
    tbl.names.val.Nodup ∧ tbl.appearance_ids.val.length = col.appearances.val.length ∧
    ∀ k < col.appearances.val.length, ∃ g : U32,
      tbl.appearance_ids.val[k]? = some g ∧ tbl.names.val[g.val]? = col.appearances.val[k]? := by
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
  have slRange : sl.val.map (·.val) = List.range sl.val.length := by
    rw [slv, range1]
    have := congrArg List.length range1
    simp at this
    rw [this, nlen]
  have sorted := sort_by_name_sorted slRange hs2
  have dv : (alloc.vec.Vec.deref col.appearances).val = col.appearances.val := by
    first | rfl | simp [alloc.vec.Vec.deref]
  rw [dv] at sorted
  obtain ⟨rep, hrep, h⟩ := (bind_ok_iff _ _ _).mp h
  have replen : rep.val.length = col.appearances.val.length := by
    have s := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (alloc.vec.Vec.len col.appearances) 0#u32 rfl
    rw [hrep] at s
    rw [(WP.spec_ok rep).mp s, ← nlen]; simp [List.resize]
  obtain ⟨rep1, hrep1, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨ids, hids, h⟩ := (bind_ok_iff _ _ _).mp h
  have idslen : ids.val.length = col.appearances.val.length := by
    have s := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (alloc.vec.Vec.len col.appearances) 0#u32 rfl
    rw [hids] at s
    rw [(WP.spec_ok ids).mp s, ← nlen]; simp [List.resize]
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
  have bound : ∀ q (hq : q < (back s2).val.length),
      ((back s2).val[q]).val < col.appearances.val.length := by
    intro q hq
    have : ((back s2).val[q]).val ∈ (back s2).val.map (·.val) :=
      List.mem_map.mpr ⟨_, List.getElem_mem hq, rfl⟩
    exact List.mem_range.mp (mapPerm.mem_iff.mp this)
  have onto : ∀ x < col.appearances.val.length,
      ∃ q, ∃ hq : q < (back s2).val.length, ((back s2).val[q]).val = x := by
    intro x hx
    obtain ⟨y, ym, rfl⟩ := List.mem_map.mp (mapPerm.mem_iff.mpr (List.mem_range.mpr hx))
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem ym
    exact ⟨q, hq, rfl⟩
  have sortedBack : List.Pairwise (KeyLt col.appearances.val) (back s2).val := by
    rw [o2v]; exact sorted
  obtain ⟨_, firsts⟩ := finish_loop1_first col.appearances _ (back s2) sortedBack o2len bound onto
    _ rep 0#usize rep1 rfl (by simp) replen (fun p hp hpk => by simp at hpk) hrep1
  have reps : ∀ a < (alloc.vec.Vec.len col.appearances).val,
      ∃ r, repOf rep1 a = some r ∧ IsFirst col.appearances.val a r := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := onto a (by omega)
    exact firsts q hq
  obtain ⟨len', nd, idsOk⟩ := finish_loop2_ids col.appearances _ rep1 nlen reps _ 0#usize ids
    (alloc.vec.Vec.new String) ids1 names rfl (by simp) (by rw [idslen, nlen]) (by omega)
    (by simp) List.nodup_nil (fun j hj => by simp at hj) (fun s hs => by simp at hs) hnames
  exact ⟨nd, by rw [len', nlen], fun k hk => idsOk k (by omega)⟩

end BeamcProofs.Lift.AtomSort
