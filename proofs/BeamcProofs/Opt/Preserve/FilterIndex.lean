import BeamcProofs.Opt.Preserve.Filter
import BeamcProofs.Ssa.VerifyBuildSegments
/-
  Positions in a list with some elements deleted.

  `keptIndex p l i'` is the original index of the `i'`-th element of `l.filter p`. It is
  strictly monotone, hits exactly the kept positions, and a kept `l[i]` lands at index
  `((l.take i).filter p).length`. Deleting only instructions that carry no edge keeps the
  segment offsets of the remaining instructions.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa

/-- The original index in `l` of the `i'`-th element of `l.filter p` (arbitrary when out of range). -/
def keptIndex {α : Type} (p : α → Bool) : List α → Nat → Nat
  | [], _ => 0
  | x :: xs, 0 => if p x then 0 else keptIndex p xs 0 + 1
  | x :: xs, j + 1 => if p x then keptIndex p xs j + 1 else keptIndex p xs (j + 1) + 1

section
variable {α : Type} (p : α → Bool)

theorem keptIndex_cons_neg {x : α} (xs : List α) (i' : Nat) (hx : p x = false) :
    keptIndex p (x :: xs) i' = keptIndex p xs i' + 1 := by
  cases i' <;> simp [keptIndex, hx]

theorem keptIndex_cons_pos_zero {x : α} (xs : List α) (hx : p x = true) :
    keptIndex p (x :: xs) 0 = 0 := by
  simp [keptIndex, hx]

theorem keptIndex_cons_pos_succ {x : α} (xs : List α) (j : Nat) (hx : p x = true) :
    keptIndex p (x :: xs) (j + 1) = keptIndex p xs j + 1 := by
  simp [keptIndex, hx]

/-- `keptIndex` points at the kept element. -/
theorem keptIndex_spec :
    ∀ (l : List α) (i' : Nat) (h : i' < (l.filter p).length),
      ∃ hk : keptIndex p l i' < l.length,
        p (l[keptIndex p l i']'hk) = true ∧ (l.filter p)[i']'h = l[keptIndex p l i']'hk
  | [], i', h => by simp at h
  | x :: xs, i', h => by
    by_cases hx : p x = true
    · cases i' with
      | zero =>
        refine ⟨by simp [keptIndex_cons_pos_zero p xs hx], ?_, ?_⟩
        · simp only [keptIndex_cons_pos_zero p xs hx]; simpa using hx
        · simp only [keptIndex_cons_pos_zero p xs hx]; simp [hx]
      | succ j =>
        have hj : j < (xs.filter p).length := by simpa [List.filter_cons, hx] using h
        obtain ⟨hk, h1, h2⟩ := keptIndex_spec xs j hj
        refine ⟨by simp [keptIndex_cons_pos_succ p xs j hx]; omega, ?_, ?_⟩
        · simp only [keptIndex_cons_pos_succ p xs j hx]; simpa using h1
        · simp only [keptIndex_cons_pos_succ p xs j hx]; simpa [List.filter_cons, hx] using h2
    · have hx' : p x = false := by simpa using hx
      have hj : i' < (xs.filter p).length := by simpa [List.filter_cons, hx'] using h
      obtain ⟨hk, h1, h2⟩ := keptIndex_spec xs i' hj
      refine ⟨by simp [keptIndex_cons_neg p xs i' hx']; omega, ?_, ?_⟩
      · simp only [keptIndex_cons_neg p xs i' hx']; simpa using h1
      · simp only [keptIndex_cons_neg p xs i' hx']; simpa [List.filter_cons, hx'] using h2

theorem keptIndex_lt (l : List α) (i' : Nat) (h : i' < (l.filter p).length) :
    keptIndex p l i' < l.length :=
  (keptIndex_spec p l i' h).1

/-- `keptIndex` is strictly monotone on the positions of `l.filter p`. -/
theorem keptIndex_strictMono :
    ∀ (l : List α) (i' j' : Nat), i' < j' → j' < (l.filter p).length →
      keptIndex p l i' < keptIndex p l j'
  | [], _, _, _, h => by simp at h
  | x :: xs, i', j', hij, h => by
    by_cases hx : p x = true
    · obtain ⟨j, rfl⟩ : ∃ j, j' = j + 1 := ⟨j' - 1, by omega⟩
      have hj : j < (xs.filter p).length := by simpa [List.filter_cons, hx] using h
      rw [keptIndex_cons_pos_succ p xs j hx]
      cases i' with
      | zero => rw [keptIndex_cons_pos_zero p xs hx]; omega
      | succ i =>
        rw [keptIndex_cons_pos_succ p xs i hx]
        have := keptIndex_strictMono xs i j (by omega) hj
        omega
    · have hx' : p x = false := by simpa using hx
      have hj : j' < (xs.filter p).length := by simpa [List.filter_cons, hx'] using h
      rw [keptIndex_cons_neg p xs i' hx', keptIndex_cons_neg p xs j' hx']
      have := keptIndex_strictMono xs i' j' hij hj
      omega

/-- A kept `l[i]` is the `((l.take i).filter p).length`-th element of `l.filter p`. -/
theorem keptIndex_take :
    ∀ (l : List α) (i : Nat) (h : i < l.length), p l[i] = true →
      keptIndex p l ((l.take i).filter p).length = i
  | [], _, h, _ => by simp at h
  | x :: xs, i, h, hp => by
    cases i with
    | zero =>
      have hx : p x = true := by simpa using hp
      simp [keptIndex_cons_pos_zero p xs hx]
    | succ k =>
      have hk : k < xs.length := by simpa using h
      have hp' : p xs[k] = true := by simpa using hp
      have ih := keptIndex_take xs k hk hp'
      by_cases hx : p x = true
      · simp only [List.take_succ_cons, List.filter_cons, hx, ↓reduceIte, List.length_cons]
        rw [keptIndex_cons_pos_succ p xs _ hx, ih]
      · have hx' : p x = false := by simpa using hx
        simp only [List.take_succ_cons, List.filter_cons, hx', Bool.false_eq_true, ↓reduceIte]
        rw [keptIndex_cons_neg p xs _ hx', ih]

/-- Every kept position is hit by `keptIndex`. -/
theorem keptIndex_surj (l : List α) (i : Nat) (h : i < l.length) (hp : p l[i] = true) :
    ∃ i', i' < (l.filter p).length ∧ keptIndex p l i' = i := by
  obtain ⟨hlt, _⟩ := filter_take_getElem p l i h hp
  exact ⟨_, hlt, keptIndex_take p l i h hp⟩

end

/-! ### Segment offsets survive deleting edge-free instructions -/

theorem segOffset_cons_succ (x : ssa.SsaInstr) (xs : List ssa.SsaInstr) (k : Nat) :
    segOffset (x :: xs) (k + 1) = segEdgeCount x + segOffset xs k := by
  simp [segOffset, List.take_succ_cons]

theorem segEdgeCount_none {x : ssa.SsaInstr} (h : edgeOf x = none) : segEdgeCount x = 0 := by
  simp [segEdgeCount, h]

theorem segOffset_filter (p : ssa.SsaInstr → Bool) :
    ∀ (l : List ssa.SsaInstr), (∀ x ∈ l, p x = false → edgeOf x = none) →
      ∀ (i' : Nat), i' < (l.filter p).length →
        segOffset (l.filter p) i' = segOffset l (keptIndex p l i')
  | [], _, _, h => by simp at h
  | x :: xs, hnone, i', h => by
    have hnone' : ∀ y ∈ xs, p y = false → edgeOf y = none :=
      fun y hy => hnone y (List.mem_cons_of_mem _ hy)
    by_cases hx : p x = true
    · rw [List.filter_cons_of_pos hx]
      cases i' with
      | zero => rw [keptIndex_cons_pos_zero p xs hx, segOffset_zero, segOffset_zero]
      | succ j =>
        have hj : j < (xs.filter p).length := by simpa [List.filter_cons, hx] using h
        rw [keptIndex_cons_pos_succ p xs j hx, segOffset_cons_succ, segOffset_cons_succ,
          segOffset_filter p xs hnone' j hj]
    · have hx' : p x = false := by simpa using hx
      have hj : i' < (xs.filter p).length := by simpa [List.filter_cons, hx'] using h
      rw [List.filter_cons_of_neg (by simpa using hx'), keptIndex_cons_neg p xs i' hx',
        segOffset_cons_succ, segEdgeCount_none (hnone x List.mem_cons_self hx'), Nat.zero_add,
        segOffset_filter p xs hnone' i' hj]

theorem segOffset_filter_full (p : ssa.SsaInstr → Bool) :
    ∀ (l : List ssa.SsaInstr), (∀ x ∈ l, p x = false → edgeOf x = none) →
      segOffset (l.filter p) (l.filter p).length = segOffset l l.length
  | [], _ => by simp [segOffset]
  | x :: xs, hnone => by
    have hnone' : ∀ y ∈ xs, p y = false → edgeOf y = none :=
      fun y hy => hnone y (List.mem_cons_of_mem _ hy)
    have ih := segOffset_filter_full p xs hnone'
    by_cases hx : p x = true
    · rw [List.filter_cons_of_pos hx, List.length_cons, List.length_cons, segOffset_cons_succ,
        segOffset_cons_succ, ih]
    · have hx' : p x = false := by simpa using hx
      rw [List.filter_cons_of_neg (by simpa using hx'), List.length_cons, segOffset_cons_succ,
        segEdgeCount_none (hnone x List.mem_cons_self hx'), Nat.zero_add, ih]

end BeamcProofs.Opt.Preserve
