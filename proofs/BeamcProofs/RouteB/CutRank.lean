/-
LV ③ (checker r1 §3 (b)): the stutter rank of the cut checker.

A path certificate runs `len` tgt steps; step `i` either pairs with src progress (`src i = true`)
or is a tgt-only stutter. A path whose src walk is empty makes no src progress at all, so the
cut graph restricted to such paths must not cycle. The checker does no search: the certificate
gives every cut a number `cutRank`, and the checker only compares, for each empty-src path, that
the end cut's number is strictly below the start cut's. Every path is shorter than a bound `M`
(the checker compares `len < M`).

The measure of a tgt state at step `i` of path `p` counts the stutters left until the next src
progress inside `p`; if none is left it adds `M * (1 + cutRank (end p))` on top of the steps left.
This file proves the two facts the simulation needs:
* inside a path, a stutter step strictly lowers the measure (`rk_step`);
* across a cut, a stutter as the last step of `p` lands at step 0 of any path `q` that starts at
  `p`'s end cut with a strictly lower measure (`rk_cross`).
-/

namespace BeamcProofs.RouteB.CutRank

/-- The measure at step `i` of a path with `len` steps, progress mask `src`, and end value `T`. -/
def rkFrom (src : Nat → Bool) (len T : Nat) (i : Nat) : Nat :=
  if i < len then (if src i then 0 else 1 + rkFrom src len T (i + 1)) else T
termination_by len - i

theorem rkFrom_lt_len (src : Nat → Bool) (len T i : Nat) (h : i < len) :
    rkFrom src len T i = (if src i then 0 else 1 + rkFrom src len T (i + 1)) := by
  rw [rkFrom]; simp [h]

theorem rkFrom_end (src : Nat → Bool) (len T i : Nat) (h : ¬ i < len) :
    rkFrom src len T i = T := by
  rw [rkFrom]; simp [h]

/-- Upper bound: the steps left plus the end value. -/
theorem rkFrom_le (src : Nat → Bool) (len T : Nat) :
    ∀ k i, len - i = k → rkFrom src len T i ≤ (len - i) + T := by
  intro k
  induction k with
  | zero =>
    intro i hk
    by_cases h : i < len
    · omega
    · rw [rkFrom_end src len T i h]; omega
  | succ k ih =>
    intro i hk
    have h : i < len := by omega
    rw [rkFrom_lt_len src len T i h]
    split
    · omega
    · have := ih (i + 1) (by omega); omega

/-- If some step at or after `i` makes src progress, the measure is below the steps left. -/
theorem rkFrom_lt_of_src (src : Nat → Bool) (len T : Nat) :
    ∀ k i, len - i = k → ∀ j, i ≤ j → j < len → src j = true →
      rkFrom src len T i < len - i := by
  intro k
  induction k with
  | zero => intro i hk j hij hj _; omega
  | succ k ih =>
    intro i hk j hij hj hs
    have h : i < len := by omega
    rw [rkFrom_lt_len src len T i h]
    split
    · omega
    · rename_i hsi
      have hne : i ≠ j := by intro e; subst e; simp_all
      have := ih (i + 1) (by omega) j (by omega) hj hs
      omega

/-- If no step from `i` on makes src progress, the measure is exactly steps left plus `T`. -/
theorem rkFrom_eq_of_empty (src : Nat → Bool) (len T : Nat) :
    ∀ k i, len - i = k → (∀ j, i ≤ j → j < len → src j = false) →
      rkFrom src len T i = (len - i) + T := by
  intro k
  induction k with
  | zero =>
    intro i hk _
    rw [rkFrom_end src len T i (by omega)]; omega
  | succ k ih =>
    intro i hk he
    have h : i < len := by omega
    rw [rkFrom_lt_len src len T i h, he i (Nat.le_refl _) h]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have := ih (i + 1) (by omega) (fun j hj hl => he j (by omega) hl)
    omega

/-- A path as the rank sees it. -/
structure PathShape where
  len : Nat
  src : Nat → Bool
  startCut : Nat
  endCut : Nat

/-- The checker's rank conditions (checker r1 §3 (b), certificate-ranked form). -/
structure RankOk (M : Nat) (cutRank : Nat → Nat) (p : PathShape) : Prop where
  len_lt : p.len < M
  empty_desc : (∀ j, j < p.len → p.src j = false) → cutRank p.endCut < cutRank p.startCut

/-- The measure of the tgt state at step `i` of `p`. -/
def rk (M : Nat) (cutRank : Nat → Nat) (p : PathShape) (i : Nat) : Nat :=
  rkFrom p.src p.len (M * (1 + cutRank p.endCut)) i

/-- Inside a path: a stutter step lowers the measure. -/
theorem rk_step (M : Nat) (cutRank : Nat → Nat) (p : PathShape) (i : Nat)
    (hi : i + 1 < p.len) (hs : p.src i = false) :
    rk M cutRank p (i + 1) < rk M cutRank p i := by
  unfold rk
  rw [rkFrom_lt_len p.src p.len _ i (by omega), hs]
  simp

/-- Step 0 of any path is below `M * (1 + cutRank startCut)`. -/
theorem rk_start_lt (M : Nat) (cutRank : Nat → Nat) (q : PathShape) (ok : RankOk M cutRank q) :
    rk M cutRank q 0 < M * (1 + cutRank q.startCut) := by
  unfold rk
  by_cases he : ∀ j, j < q.len → q.src j = false
  · have heq := rkFrom_eq_of_empty q.src q.len (M * (1 + cutRank q.endCut)) _ 0 rfl
      (fun j _ hl => he j hl)
    have hd := ok.empty_desc he
    have hl := ok.len_lt
    have : M * (1 + cutRank q.endCut) + M ≤ M * (1 + cutRank q.startCut) := by
      have : 1 + cutRank q.endCut + 1 ≤ 1 + cutRank q.startCut := by omega
      calc M * (1 + cutRank q.endCut) + M = M * (1 + cutRank q.endCut + 1) := by
            rw [Nat.mul_add M _ 1, Nat.mul_one]
        _ ≤ M * (1 + cutRank q.startCut) := Nat.mul_le_mul_left _ this
    rw [heq]; omega
  · have ⟨j, hj, hs⟩ : ∃ j, j < q.len ∧ q.src j = true := by
      apply Classical.byContradiction; intro hn; apply he
      intro j hl; cases h : q.src j
      · rfl
      · exact absurd ⟨j, hl, h⟩ hn
    have := rkFrom_lt_of_src q.src q.len (M * (1 + cutRank q.endCut)) _ 0 rfl j
      (Nat.zero_le _) hj hs
    have hl := ok.len_lt
    have : M ≤ M * (1 + cutRank q.startCut) := by
      calc M = M * 1 := (Nat.mul_one M).symm
        _ ≤ M * (1 + cutRank q.startCut) := Nat.mul_le_mul_left _ (by omega)
    omega

/-- Across a cut: the last step of `p` is a stutter; any path `q` starting at `p`'s end cut is
entered at a strictly lower measure. -/
theorem rk_cross (M : Nat) (cutRank : Nat → Nat) (p q : PathShape) (i : Nat)
    (hi : i + 1 = p.len) (hs : p.src i = false) (hq : q.startCut = p.endCut)
    (okq : RankOk M cutRank q) :
    rk M cutRank q 0 < rk M cutRank p i := by
  have hstart := rk_start_lt M cutRank q okq
  rw [hq] at hstart
  unfold rk at hstart ⊢
  rw [rkFrom_lt_len p.src p.len _ i (by omega), hs]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [rkFrom_end p.src p.len _ (i + 1) (by omega)]
  omega

end BeamcProofs.RouteB.CutRank
