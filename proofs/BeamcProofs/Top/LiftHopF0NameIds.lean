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

theorem name_order_false {names : Slice String} {order : Slice U32} {n : Usize} {seen : alloc.vec.Vec Bool}
    {k : Usize} {r : Bool} (h : beam.keys.is_name_order_loop names order n false seen k = ok r) : r = false := by
  unfold beam.keys.is_name_order_loop at h
  simp at h
  exact h

/-- The invariant of `is_name_order`'s loop: `seen` marks exactly the positions listed so far,
which are distinct and below `n`. -/
def OrderInv (order : Slice U32) (n : Nat) (seen : alloc.vec.Vec Bool) (k : Nat) : Prop :=
  seen.val.length = n ∧
  (∀ (q : Nat) (b : Bool), seen.val[q]? = some b → (b = true ↔ q ∈ (order.val.take k).map (·.val))) ∧
  ((order.val.take k).map (·.val)).Nodup ∧ ∀ v ∈ (order.val.take k).map (·.val), v < n

theorem name_order_loop {names : Slice String} {order : Slice U32} {n : Usize} :
    ∀ (K : Nat) (seen : alloc.vec.Vec Bool) (k : Usize), order.val.length - k.val = K →
      beam.keys.is_name_order_loop names order n true seen k = ok true →
      OrderInv order n.val seen k.val → ∃ seen', OrderInv order n.val seen' order.val.length := by
  intro K
  induction K with
  | zero =>
    intro seen k hK h inv
    have e1 : order.val.take k.val = order.val := List.take_of_length_le (by omega)
    refine ⟨seen, ?_⟩
    unfold OrderInv at inv ⊢
    rw [List.take_length]
    rw [e1] at inv
    exact inv
  | succ K ih =>
    intro seen k hK h inv
    have hlt : k < Slice.len order := by
      show k.val < (Slice.len order).val
      rw [Slice.len_val]; simp only [Slice.length]; omega
    unfold beam.keys.is_name_order_loop at h
    simp only [↓reduceIte, hlt] at h
    obtain ⟨i1, hi1, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨hk, rfl⟩ := slice_index_ok hi1
    obtain ⟨p, hp, h⟩ := (bind_ok_iff _ _ _).mp h
    have pv : p.val = (order.val[k.val]).val := by
      rw [← Result.ok_injective hp]; exact cast_u32_usize _
    obtain ⟨⟨ok2, seen1⟩, hstep, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨k1, hk1, h⟩ := (bind_ok_iff _ _ _).mp h
    have nk := add_one_val hk1
    -- the step keeps `ok` true only when `p` is new and below `n`
    have step : ok2 = true → p.val < n.val ∧ seen.val[p.val]? = some false ∧
        seen1.val = seen.val.set p.val true := by
      intro okTrue
      subst okTrue
      split at hstep
      · simp at hstep
      · rename_i notGe
        have pn : p.val < n.val := by
          have : ¬ p.val ≥ n.val := notGe
          omega
        obtain ⟨b, hb, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
        obtain ⟨hbi, rfl⟩ := vec_index_ok hb
        split at hstep
        · simp at hstep
        · rename_i notSeen
          obtain ⟨⟨_, back⟩, hback, hstep⟩ := (bind_ok_iff _ _ _).mp hstep
          obtain ⟨_, backEq⟩ := vec_index_mut_ok hback
          refine ⟨pn, ?_, ?_⟩
          · rw [List.getElem?_eq_getElem hbi]; simpa using notSeen
          · simp only [Aeneas.Std.uncurry_apply_pair] at hstep
            split at hstep
            · repeat' (first
                | (rw [bind_ok_iff] at hstep; obtain ⟨_, _, hstep⟩ := hstep)
                | split at hstep)
              all_goals first
                | (have e := Result.ok_injective hstep; simp only [Prod.mk.injEq] at e
                   obtain ⟨_, rfl⟩ := e; exact backEq true)
                | (have e := Result.ok_injective hstep; simp only [Prod.mk.injEq] at e
                   obtain ⟨e1, _⟩ := e; cases e1)
            · have e := Result.ok_injective hstep
              simp only [Prod.mk.injEq] at e
              obtain ⟨_, rfl⟩ := e
              exact backEq true
    cases ok2 with
    | false => exact absurd (name_order_false h) (by simp)
    | true =>
      obtain ⟨pn, fresh, seenEq⟩ := step rfl
      obtain ⟨len, marks, nodup, below⟩ := inv
      have takeSucc : order.val.take k1.val = order.val.take k.val ++ [order.val[k.val]] := by
        rw [nk, List.take_succ, List.getElem?_eq_getElem hk]; rfl
      have notIn : p.val ∉ (order.val.take k.val).map (·.val) := by
        intro mem
        have := (marks p.val false fresh).mpr mem
        cases this
      refine ih seen1 k1 (by omega) h ⟨?_, ?_, ?_, ?_⟩
      · rw [seenEq, List.length_set, len]
      · intro q b at'
        rw [seenEq, List.getElem?_set] at at'
        rw [takeSucc, List.map_append, List.mem_append]
        split at at'
        · rename_i same
          subst same
          have e : b = true := by simp at at'; exact at'.2
          subst e
          simp [pv]
        · have := marks q b at'
          rw [this]
          rename_i ne
          simp only [List.map_cons, List.map_nil, List.mem_singleton]
          constructor
          · exact fun m => .inl m
          · rintro (m | m)
            · exact m
            · exact absurd (m.trans pv.symm).symm ne
      · rw [takeSucc, List.map_append, List.nodup_append]
        refine ⟨nodup, by simp, ?_⟩
        intro x xm y ym same
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at ym
        subst ym same
        exact notIn (pv ▸ xm)
      · intro v mem
        rw [takeSucc, List.map_append, List.mem_append] at mem
        rcases mem with old | new
        · exact below v old
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at new
          rw [new, ← pv]; exact pn

end BeamcProofs.Frontend.NameIds
