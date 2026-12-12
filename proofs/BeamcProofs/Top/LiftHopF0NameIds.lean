import BeamcProofs.Top.LiftHopF0ExportChecks
import BeamcProofs.Lift.AtomTable

/-! **Name ids (Front C, `EXPORT-ENTRY-F0`).** `beam.keys.name_ids` gives two atom positions the same
id only when they hold the same name: it checks that its sort order is a permutation of the
positions (`is_name_order`), and each id is the position itself or the id of an equal-named
predecessor in that order. -/

namespace BeamcProofs.Frontend.NameIds

open Aeneas Aeneas.Std Result beamc_core beam
open BeamcProofs.Lift.AtomTable (bind_ok_iff add_one_val slice_index_ok vec_index_ok vec_index_mut_ok
  utf8Bytes_inj cast_u32_usize)

theorem cmp_loop_zero (a b : Slice U8) (n : Usize) :
    ∀ (k : Nat) (i : Usize) (r : I32), n.val - i.val = k →
      beam.keys.cmp_bytes_loop a b n i 0#i32 = ok r → r = 0#i32 →
      ∀ j, i.val ≤ j → j < n.val → a.val[j]? = b.val[j]? := by
  intro k
  induction k with
  | zero => intro i r hk _ _ j hj hjn; omega
  | succ k ih =>
    intro i r hk h hr j hj hjn
    have hin : i < n := by show i.val < n.val; omega
    unfold beam.keys.cmp_bytes_loop at h
    simp only [hin, ↓reduceIte] at h
    obtain ⟨x, hx, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨y, hy, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨hxa, rfl⟩ := slice_index_ok hx
    obtain ⟨hyb, rfl⟩ := slice_index_ok hy
    obtain ⟨res1, hres1, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨i3, hi3, h⟩ := (bind_ok_iff _ _ _).mp h
    have ni := add_one_val hi3
    have stop : ∀ res, res ≠ 0#i32 → beam.keys.cmp_bytes_loop a b n i3 res = ok r → False := by
      intro res ne h'
      unfold beam.keys.cmp_bytes_loop at h'
      split at h' <;> (try split at h') <;>
        first
          | exact ne ((Result.ok_injective h').trans hr)
          | exact absurd ‹res = 0#i32› ne
    have r1 : res1 = 0#i32 ∧ a.val[i.val] = b.val[i.val] := by
      split at hres1
      · obtain rfl := (Result.ok_injective hres1).symm
        exact (stop _ (by decide) h).elim
      · split at hres1
        · obtain rfl := (Result.ok_injective hres1).symm
          exact (stop _ (by decide) h).elim
        · rename_i lt gt
          refine ⟨(Result.ok_injective hres1).symm, ?_⟩
          apply UScalar.eq_of_val_eq
          have lt' : ¬ (a.val[i.val]).val < (b.val[i.val]).val := lt
          have gt' : ¬ (a.val[i.val]).val > (b.val[i.val]).val := gt
          omega
    obtain ⟨rfl, same⟩ := r1
    rcases Nat.eq_or_lt_of_le hj with e | later
    · subst e
      rw [List.getElem?_eq_getElem hxa, List.getElem?_eq_getElem hyb, same]
    · exact ih i3 r (by omega) h hr j (by omega) hjn

/-- `beam.keys.cmp_bytes` returns 0 only on equal byte strings. -/
theorem keys_cmp_bytes_zero {a b : Slice U8} (h : beam.keys.cmp_bytes a b = ok 0#i32) :
    a.val = b.val := by
  unfold beam.keys.cmp_bytes at h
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
    have agree := cmp_loop_zero a b n _ 0#usize 0#i32 rfl hres rfl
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

/-- Two strings whose dereferenced bytes compare equal are equal. -/
theorem names_cmp_eq {s t : String} {x y : Str} {bx by' : Slice U8}
    (hx : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = ok x)
    (hy : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref t = ok y)
    (bx' : core.str.Str.as_bytes x = ok bx) (by'' : core.str.Str.as_bytes y = ok by')
    (zero : beam.keys.cmp_bytes bx by' = ok 0#i32) : s = t := by
  have same := keys_cmp_bytes_zero zero
  unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref at hx hy
  unfold core.str.Str.as_bytes at bx' by''
  split at hx
  · split at hy
    · rw [← Result.ok_injective bx', ← Result.ok_injective by'', ← Result.ok_injective hx,
        ← Result.ok_injective hy] at same
      simp [Slice.from_val] at same
      exact utf8Bytes_inj same
    · simp at hy
  · simp at hx

end BeamcProofs.Frontend.NameIds
