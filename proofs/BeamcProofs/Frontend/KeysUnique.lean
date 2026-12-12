/-
`beam::keys::first_repeated_key` (`crates/beamc-core/src/beam/keys.rs`, slice Beam): when it
finds no repeated key, the keys are distinct. The proof needs nothing about `sort_keyed`: it uses
only what `is_sorted_copy` checks of the sorted copy (each position of the input once, with its
key, keys never decreasing) and the neighbour comparison that follows.
-/
import BeamcCore.Beam.Funs
import BeamcProofs.Lift.AtomTable
import Mathlib.Data.Finset.Card

namespace BeamcProofs.Frontend.KeysUnique

open Aeneas Aeneas.Std Result beamc_core
open BeamcProofs.Lift.AtomTable (bind_ok_iff add_one_val slice_index_ok vec_index_ok
  vec_index_mut_ok vec_push_ok cast_u32_usize)

theorem deref_val {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  show (Slice.from v.val v.property).val = v.val
  rw [Slice.from_val]

/-- The first `k` entries of `sorted`, checked against `keys` by `is_sorted_copy`: each names a
position of `keys` holding its key, no two name the same position, and keys never decrease. -/
def Checked (keys sorted : List (U64 × U32)) (k : Nat) : Prop :=
  ∀ a, a < k → ∀ x, sorted[a]? = some x →
    (∃ y, keys[x.2.val]? = some y ∧ y.1 = x.1) ∧
    (∀ b, b < a → ∀ z, sorted[b]? = some z → z.2 ≠ x.2) ∧
    (∀ z, a ≠ 0 → sorted[a - 1]? = some z → z.1.val ≤ x.1.val)

theorem sorted_copy_loop_false (keys sorted : Slice (U64 × U32)) (n : Usize)
    (seen : alloc.vec.Vec Bool) (k : Usize) :
    beam.keys.is_sorted_copy_loop keys sorted n false seen k = ok false := by
  unfold beam.keys.is_sorted_copy_loop
  simp

theorem sorted_copy_loop (keys sorted : Slice (U64 × U32)) (n : Usize)
    (hn : n.val = keys.val.length) :
    ∀ (f : Nat) (seen : alloc.vec.Vec Bool) (k : Usize),
      sorted.val.length - k.val = f → k.val ≤ sorted.val.length →
      seen.val.length = n.val →
      (∀ a, a < k.val → ∀ x, sorted.val[a]? = some x → seen.val[x.2.val]? = some true) →
      Checked keys.val sorted.val k.val →
      beam.keys.is_sorted_copy_loop keys sorted n true seen k = ok true →
      Checked keys.val sorted.val sorted.val.length := by
  intro f
  induction f with
  | zero =>
    intro seen k hf hk _ _ hc _
    have e : k.val = sorted.val.length := by omega
    rw [← e]; exact hc
  | succ f ih =>
    intro seen k hf hk hlen hseen hc h
    have hlt : k < Slice.len sorted := by
      show k.val < (Slice.len sorted).val
      simp only [Slice.len_val, Slice.length]; omega
    unfold beam.keys.is_sorted_copy_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨⟨i1, i2⟩, hx, h⟩ := (bind_ok_iff _ _ _).mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨hkx, hxv⟩ := slice_index_ok hx
    have hxk : sorted.val[k.val]? = some (i1, i2) := by
      rw [hxv]; exact List.getElem?_eq_getElem hkx
    simp only [lift, bind_ok] at h
    obtain ⟨⟨ok2, seen1⟩, hif, h⟩ := (bind_ok_iff _ _ _).mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨k1, hk1, h⟩ := (bind_ok_iff _ _ _).mp h
    have hk1v := add_one_val hk1
    cases ok2 with
    | false => rw [sorted_copy_loop_false] at h; cases Result.ok_injective h
    | true =>
      have hp : (UScalar.cast .Usize i2).val = i2.val := cast_u32_usize i2
      -- the branch that kept `ok`
      split at hif
      · cases Result.ok_injective hif
      rename_i hpn
      have hpn' : i2.val < n.val := by
        have : ¬ (UScalar.cast .Usize i2).val ≥ n.val := fun g => hpn (by
          show (UScalar.cast .Usize i2) ≥ n; exact g)
        omega
      obtain ⟨b, hb, hif⟩ := (bind_ok_iff _ _ _).mp hif
      obtain ⟨hbi, hbv⟩ := vec_index_ok hb
      split at hif
      · cases Result.ok_injective hif
      rename_i hbf
      obtain ⟨⟨i3, i3'⟩, h3, hif⟩ := (bind_ok_iff _ _ _).mp hif
      simp only [uncurry_apply_pair] at hif
      obtain ⟨h3i, h3v⟩ := slice_index_ok h3
      split at hif
      · cases Result.ok_injective hif
      rename_i hkey
      obtain ⟨⟨old, back⟩, hmut, hif⟩ := (bind_ok_iff _ _ _).mp hif
      simp only [uncurry_apply_pair] at hif
      obtain ⟨_, hback⟩ := vec_index_mut_ok hmut
      have hkeyv : i3 = i1 := UScalar.eq_of_val_eq (by simpa using hkey)
      -- what the step checked
      have newSeen : seen1.val = seen.val.set i2.val true := by
        split at hif
        · obtain ⟨i4, hi4, hif⟩ := (bind_ok_iff _ _ _).mp hif
          obtain ⟨⟨i5, i5'⟩, h5, hif⟩ := (bind_ok_iff _ _ _).mp hif
          simp only [uncurry_apply_pair] at hif
          split at hif
          · cases Result.ok_injective hif
          · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hif)
            rw [hback, hp]
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hif)
          rw [hback, hp]
      have order : ∀ z, k.val ≠ 0 → sorted.val[k.val - 1]? = some z → z.1.val ≤ i1.val := by
        intro z hk0 hz
        split at hif
        · obtain ⟨i4, hi4, hif⟩ := (bind_ok_iff _ _ _).mp hif
          have hi4v : i4.val = k.val - 1 := by
            have := UScalar.sub_equiv k 1#usize
            rw [hi4] at this
            simp at this; omega
          obtain ⟨⟨i5, i5'⟩, h5, hif⟩ := (bind_ok_iff _ _ _).mp hif
          simp only [uncurry_apply_pair] at hif
          obtain ⟨h5i, h5v⟩ := slice_index_ok h5
          split at hif
          · cases Result.ok_injective hif
          · rename_i hle
            have hz' : sorted.val[k.val - 1]? = some (i5, i5') := by
              rw [← hi4v, h5v]; exact List.getElem?_eq_getElem h5i
            rw [hz] at hz'
            cases Option.some.inj hz'
            have : ¬ i5.val > i1.val := fun g => hle g
            simp only
            omega
        · rename_i hk0'
          exact absurd (by
            have : ¬ k.val > 0 := fun g => hk0' g
            omega) hk0
      have hbfalse : seen.val[i2.val]? = some false := by
        have : seen.val[(UScalar.cast .Usize i2).val]? = some b := by
          rw [hbv]; exact List.getElem?_eq_getElem hbi
        rw [hp] at this
        rw [this]
        cases b
        · rfl
        · exact absurd rfl hbf
      refine ih seen1 k1 (by omega) (by omega) (by rw [newSeen]; simp [hlen]) ?_ ?_ h
      · intro a ha x hxa
        rw [newSeen]
        rcases Nat.lt_or_ge a k.val with lt | ge
        · have old := hseen a lt x hxa
          by_cases same : x.2.val = i2.val
          · rw [same]; simp [List.getElem?_set]; omega
          · rw [List.getElem?_set_ne (Ne.symm same)]; exact old
        · have e : a = k.val := by omega
          subst e
          rw [hxk] at hxa
          cases Option.some.inj hxa
          simp [List.getElem?_set]; omega
      · intro a ha x hxa
        rcases Nat.lt_or_ge a k.val with lt | ge
        · exact hc a lt x hxa
        · have e : a = k.val := by omega
          subst e
          rw [hxk] at hxa
          cases Option.some.inj hxa
          refine ⟨⟨(i3, i3'), ?_, hkeyv⟩, ?_, order⟩
          · rw [h3v, ← hp]; exact List.getElem?_eq_getElem h3i
          · intro b' hb' z hz same
            have := hseen b' hb' z hz
            rw [same] at this
            simp only at this
            rw [hbfalse] at this
            cases this

/-- `is_sorted_copy keys sorted = ok true`: `sorted` has the length of `keys` and is checked. -/
theorem sorted_copy_true {keys sorted : Slice (U64 × U32)}
    (h : beam.keys.is_sorted_copy keys sorted = ok true) :
    sorted.val.length = keys.val.length ∧ Checked keys.val sorted.val sorted.val.length := by
  unfold beam.keys.is_sorted_copy at h
  obtain ⟨seen, hseen, h⟩ := (bind_ok_iff _ _ _).mp h
  have hs : seen.val = (alloc.vec.Vec.new Bool).val.resize (Slice.len keys).val false := by
    have s := alloc.vec.Vec.resize_spec core.clone.CloneBool (alloc.vec.Vec.new Bool)
      (Slice.len keys) false rfl
    rw [hseen] at s
    exact (WP.spec_ok seen).mp s
  by_cases e : Slice.len sorted = Slice.len keys
  · have el : sorted.val.length = keys.val.length := by
      have := congrArg (·.val) e
      simpa [Slice.len_val, Slice.length] using this
    refine ⟨el, ?_⟩
    simp only [e, decide_true] at h
    exact sorted_copy_loop keys sorted (Slice.len keys) (by simp [Slice.len_val, Slice.length]) _ seen 0#usize
      rfl (by simp) (by rw [hs]; simp [List.resize, Slice.len_val, Slice.length])
      (fun a ha => by simp at ha) (fun a ha => by simp at ha) h
  · simp only [e, decide_false] at h
    rw [sorted_copy_loop_false] at h
    cases Result.ok_injective h

/-- `first_repeated_key_loop1` returning `none`: from `k` on, neighbours have different keys. -/
theorem neighbours_loop (sorted : alloc.vec.Vec (U64 × U32)) :
    ∀ (f : Nat) (k : Usize), sorted.val.length - k.val = f → 1 ≤ k.val →
      beam.keys.first_repeated_key_loop1 sorted none k = ok none →
      ∀ j, k.val ≤ j → ∀ x z, sorted.val[j]? = some x → sorted.val[j - 1]? = some z →
        x.1 ≠ z.1 := by
  intro f
  induction f with
  | zero =>
    intro k hf _ _ j hj x z hx _
    have : sorted.val.length ≤ j := by omega
    rw [List.getElem?_eq_none this] at hx; cases hx
  | succ f ih =>
    intro k hf hk1 h j hj x z hx hz
    have hlt : k < alloc.vec.Vec.len sorted := by
      show k.val < (alloc.vec.Vec.len sorted).val
      rw [alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length]; omega
    unfold beam.keys.first_repeated_key_loop1 at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨⟨i1, i2⟩, hx1, h⟩ := (bind_ok_iff _ _ _).mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨hx1i, hx1v⟩ := vec_index_ok hx1
    obtain ⟨i3, hi3, h⟩ := (bind_ok_iff _ _ _).mp h
    have hi3v : i3.val = k.val - 1 := by
      have := UScalar.sub_equiv k 1#usize
      rw [hi3] at this
      simp at this; omega
    obtain ⟨⟨i4, i4'⟩, hx4, h⟩ := (bind_ok_iff _ _ _).mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨hx4i, hx4v⟩ := vec_index_ok hx4
    split at h
    · -- equal neighbours: the loop returns `some`
      exfalso
      have hlen : (alloc.vec.Vec.len sorted).val = sorted.val.length := by
        rw [alloc.vec.Vec.len_val]; try rfl
      unfold beam.keys.first_repeated_key_loop1 at h
      have : ¬ alloc.vec.Vec.len sorted < alloc.vec.Vec.len sorted := fun g => by
        have : (alloc.vec.Vec.len sorted).val < (alloc.vec.Vec.len sorted).val := g
        omega
      simp only [this, ↓reduceIte] at h
      cases Result.ok_injective h
    · rename_i ne
      obtain ⟨k1, hk1, h⟩ := (bind_ok_iff _ _ _).mp h
      have hk1v := add_one_val hk1
      rcases Nat.eq_or_lt_of_le hj with same | later
      · subst same
        have ex : sorted.val[k.val]? = some (i1, i2) := by
          rw [hx1v]; exact List.getElem?_eq_getElem hx1i
        have ez : sorted.val[k.val - 1]? = some (i4, i4') := by
          rw [← hi3v, hx4v]; exact List.getElem?_eq_getElem hx4i
        rw [ex] at hx; rw [ez] at hz
        cases Option.some.inj hx; cases Option.some.inj hz
        exact ne
      · exact ih k1 (by omega) (by omega) h j (by omega) x z hx hz

/-- Sorted and with distinct neighbours: strictly increasing. -/
theorem strict_of_neighbours {l : List (U64 × U32)}
    (le : ∀ a, a ≠ 0 → ∀ x z, l[a]? = some x → l[a - 1]? = some z → z.1.val ≤ x.1.val)
    (ne : ∀ a, 1 ≤ a → ∀ x z, l[a]? = some x → l[a - 1]? = some z → x.1 ≠ z.1) :
    ∀ d a b x z, b = a + d + 1 → l[a]? = some z → l[b]? = some x → z.1.val < x.1.val := by
  intro d
  induction d with
  | zero =>
    intro a b x z hb hz hx
    have hz' : l[b - 1]? = some z := by rw [show b - 1 = a by omega]; exact hz
    have l1 := le b (by omega) x z hx hz'
    have n1 := ne b (by omega) x z hx hz'
    have : x.1.val ≠ z.1.val := fun e => n1 (UScalar.eq_of_val_eq e)
    omega
  | succ d ih =>
    intro a b x z hb hz hx
    have hb1 : b - 1 < l.length := by
      have := (List.getElem?_eq_some_iff.mp hx).1; omega
    obtain ⟨y, hy⟩ : ∃ y, l[b - 1]? = some y := ⟨_, List.getElem?_eq_getElem hb1⟩
    have h1 := ih a (b - 1) y z (by omega) hz hy
    have l1 := le b (by omega) x y hx hy
    have n1 := ne b (by omega) x y hx hy
    have : x.1.val ≠ y.1.val := fun e => n1 (UScalar.eq_of_val_eq e)
    omega

/-- `first_repeated_key_loop0` pairs every key with its position: position `j` holds key `j`. -/
theorem loop0_keys (keys : Slice U64) :
    ∀ (f : Nat) (pairs : alloc.vec.Vec (U64 × U32)) (i : Usize) (out : alloc.vec.Vec (U64 × U32)),
      keys.val.length - i.val = f → i.val ≤ keys.val.length → pairs.val.length = i.val →
      (∀ (j : Nat) (y : U64 × U32), pairs.val[j]? = some y → keys.val[j]? = some y.1) →
      beam.keys.first_repeated_key_loop0 keys pairs i = ok out →
      out.val.length = keys.val.length ∧
        ∀ (j : Nat) (y : U64 × U32), out.val[j]? = some y → keys.val[j]? = some y.1 := by
  intro f
  induction f with
  | zero =>
    intro pairs i out hf hi hl hk h
    have hlt : ¬ i < Slice.len keys := fun g => by
      have : i.val < (Slice.len keys).val := g
      simp only [Slice.len_val, Slice.length] at this; omega
    unfold beam.keys.first_repeated_key_loop0 at h
    simp only [hlt, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨by omega, hk⟩
  | succ f ih =>
    intro pairs i out hf hi hl hk h
    have hlt : i < Slice.len keys := by
      show i.val < (Slice.len keys).val
      simp only [Slice.len_val, Slice.length]; omega
    unfold beam.keys.first_repeated_key_loop0 at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨k, hkx, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨hki, hkv⟩ := slice_index_ok hkx
    simp only [lift, bind_ok] at h
    obtain ⟨p1, hp1, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨i4, hi4, h⟩ := (bind_ok_iff _ _ _).mp h
    have hv := vec_push_ok hp1
    have hi4v := add_one_val hi4
    refine ih p1 i4 out (by omega) (by omega) (by rw [hv]; simp [hl, hi4v]) ?_ h
    intro j y hy
    rw [hv] at hy
    rcases Nat.lt_or_ge j pairs.val.length with lt | ge
    · rw [List.getElem?_append_left lt] at hy; exact hk j y hy
    · rw [List.getElem?_append_right ge] at hy
      have hj : j = pairs.val.length := by
        rcases Nat.eq_or_lt_of_le ge with e | g
        · exact e.symm
        · exfalso
          rw [List.getElem?_eq_none (by simp; omega)] at hy
          cases hy
      subst hj
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hy
      subst hy
      rw [hl, hkv]; exact List.getElem?_eq_getElem hki

/-- The checked copy lists every position of the input: `is_sorted_copy` names distinct positions
below the length, and as many as there are. -/
theorem checked_surj {P L : List (U64 × U32)} (hlen : L.length = P.length)
    (c : Checked P L L.length) :
    ∀ p, p < P.length → ∃ (a : Nat) (x : U64 × U32), L[a]? = some x ∧ x.2.val = p := by
  classical
  intro p hp
  have nd : (L.map (fun x : U64 × U32 => x.2.val)).Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map]
    have := (c j hj L[j] (List.getElem?_eq_getElem hj)).2.1 i hij L[i]
      (List.getElem?_eq_getElem hi)
    intro e; exact this (UScalar.eq_of_val_eq e)
  have sub : (L.map (fun x : U64 × U32 => x.2.val)).toFinset ⊆ Finset.range P.length := by
    intro m hm
    rw [List.mem_toFinset] at hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨a, ha, hxa⟩ := List.getElem_of_mem hx
    obtain ⟨y, hy, _⟩ := (c a ha x (by rw [← hxa]; exact List.getElem?_eq_getElem ha)).1
    rw [Finset.mem_range]
    exact (List.getElem?_eq_some_iff.mp hy).1
  have card : (Finset.range P.length).card ≤ (L.map (fun x : U64 × U32 => x.2.val)).toFinset.card := by
    rw [Finset.card_range, List.toFinset_card_of_nodup nd, List.length_map, hlen]
  have eq := Finset.eq_of_subset_of_card_le sub card
  have hm : p ∈ (L.map (fun x : U64 × U32 => x.2.val)).toFinset := by rw [eq]; exact Finset.mem_range.mpr hp
  rw [List.mem_toFinset] at hm
  obtain ⟨x, hx, hxp⟩ := List.mem_map.mp hm
  obtain ⟨a, ha, hxa⟩ := List.getElem_of_mem hx
  refine ⟨a, x, ?_, hxp⟩
  rw [← hxa]; exact List.getElem?_eq_getElem ha

/-- **`first_repeated_key keys = ok none` ⇒ the keys are distinct.** -/
theorem first_repeated_key_none {keys : Slice U64}
    (h : beam.keys.first_repeated_key keys = ok none) : keys.val.Nodup := by
  unfold beam.keys.first_repeated_key at h
  obtain ⟨pairs, hpairs, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨sorted, hsorted, h⟩ := (bind_ok_iff _ _ _).mp h
  simp only [lift, bind_ok] at h
  obtain ⟨s1, hs1, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_ok_iff _ _ _).mp h
  cases b with
  | false => simp at h
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨hlen, checked⟩ := sorted_copy_true hb
    have pk := loop0_keys keys _ (alloc.vec.Vec.with_capacity (U64 × U32) (Slice.len keys))
      0#usize pairs rfl (by simp) (by simp [alloc.vec.Vec.with_capacity])
      (by intro j y hy; simp [alloc.vec.Vec.with_capacity] at hy) hpairs
    have ne := neighbours_loop ((alloc.vec.Vec.deref_mut sorted).2 s1) _ 1#usize rfl (by simp) h
    -- one form for the checked sorted copy in `checked`, `hlen` and `ne`; `pairs` as itself
    simp only [alloc.vec.Vec.deref_mut, deref_val] at hlen checked ne
    obtain ⟨pl, pk⟩ := pk
    have strict := strict_of_neighbours
      (fun a ha x z hx hz => (checked a (by
          have := (List.getElem?_eq_some_iff.mp hx).1; omega) x hx).2.2 z ha hz)
      (fun a ha x z hx hz => ne a (by simpa using ha) x z hx hz)
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij e
    obtain ⟨a, x, hxa, hxi⟩ := checked_surj hlen checked i (by omega)
    obtain ⟨b', z, hzb, hzj⟩ := checked_surj hlen checked j (by omega)
    have ka := (List.getElem?_eq_some_iff.mp hxa).1
    have kb := (List.getElem?_eq_some_iff.mp hzb).1
    obtain ⟨y1, hy1, ey1⟩ := (checked a ka x hxa).1
    obtain ⟨y2, hy2, ey2⟩ := (checked b' kb z hzb).1
    rw [hxi] at hy1; rw [hzj] at hy2
    have k1 := pk i y1 hy1
    have k2 := pk j y2 hy2
    rw [List.getElem?_eq_getElem hi] at k1
    rw [List.getElem?_eq_getElem hj] at k2
    have same : x.1 = z.1 := by
      rw [← ey1, ← ey2]
      have := (Option.some.inj k1).symm.trans (e.trans (Option.some.inj k2))
      exact this
    have hab : a ≠ b' := by
      intro g; subst g
      rw [hxa] at hzb; cases Option.some.inj hzb; omega
    rcases Nat.lt_or_gt_of_ne hab with lt | gt
    · have := strict (b' - a - 1) a b' z x (by omega) hxa hzb
      rw [same] at this; omega
    · have := strict (a - b' - 1) b' a x z (by omega) hzb hxa
      rw [same] at this; omega

end BeamcProofs.Frontend.KeysUnique
