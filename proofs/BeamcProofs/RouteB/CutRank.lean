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

/-! ### The measure at a branch point

At step `i` the tgt choices so far fix a prefix; several certificate paths may extend it, and
which one tgt follows is decided only later. The measure of the prefix is the maximum of `rk`
over the paths that extend it (a finite list). The framework (P1's `Checker/Sim`) needs, for
the extensions of the prefix with this step's choice, that they agree on whether step `i` is
src progress, whether the path ends at `i + 1`, and on the end cut. -/

/-- Maximum of `rk · i` over the paths of `ps` selected by `ext`. -/
def rkMax (M : Nat) (cutRank : Nat → Nat) (ps : List PathShape) (ext : PathShape → Bool)
    (i : Nat) : Nat :=
  ((ps.filter ext).map fun p => rk M cutRank p i).foldr max 0

theorem foldr_max_ge : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.foldr max 0
  | [], _, h => by cases h
  | y :: l, x, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (foldr_max_ge l x h) (Nat.le_max_right _ _)

theorem foldr_max_lt : ∀ (l : List Nat) (B : Nat), 0 < B → (∀ x ∈ l, x < B) → l.foldr max 0 < B
  | [], _, h, _ => h
  | y :: l, B, h, hl => by
    simp only [List.foldr_cons]
    exact Nat.max_lt.mpr ⟨hl y (List.mem_cons_self ..),
      foldr_max_lt l B h (fun x hx => hl x (List.mem_cons_of_mem _ hx))⟩

theorem le_rkMax (M : Nat) (cutRank : Nat → Nat) {ps : List PathShape} {ext : PathShape → Bool}
    {p : PathShape} (hp : p ∈ ps) (he : ext p = true) (i : Nat) :
    rk M cutRank p i ≤ rkMax M cutRank ps ext i :=
  foldr_max_ge _ _ (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, he⟩, rfl⟩)

theorem rkMax_lt (M : Nat) (cutRank : Nat → Nat) {ps : List PathShape} {ext : PathShape → Bool}
    {i B : Nat} (hB : 0 < B) (h : ∀ p ∈ ps, ext p = true → rk M cutRank p i < B) :
    rkMax M cutRank ps ext i < B := by
  apply foldr_max_lt _ _ hB
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hp, he⟩ := List.mem_filter.mp hp
  exact h p hp he

/-- **A stutter inside the paths of a prefix.** The extensions `ext'` of the prefix with this
step's choice are extensions of the prefix (`ext`), make no src progress at step `i`, and go on
past `i + 1`; one of them exists (`covers`). -/
theorem rkMax_step (M : Nat) (cutRank : Nat → Nat) (ps : List PathShape)
    (ext ext' : PathShape → Bool) (i : Nat)
    (hsub : ∀ p ∈ ps, ext' p = true → ext p = true ∧ p.src i = false ∧ i + 1 < p.len)
    (hne : ∃ p ∈ ps, ext' p = true) :
    rkMax M cutRank ps ext' (i + 1) < rkMax M cutRank ps ext i := by
  obtain ⟨p₀, hp₀, he₀⟩ := hne
  obtain ⟨he₀', hs₀, hl₀⟩ := hsub p₀ hp₀ he₀
  have pos : 0 < rkMax M cutRank ps ext i :=
    Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) (rk_step M cutRank p₀ i hl₀ hs₀))
      (le_rkMax M cutRank hp₀ he₀' i)
  apply rkMax_lt M cutRank pos
  intro p hp he
  obtain ⟨he', hs, hl⟩ := hsub p hp he
  exact Nat.lt_of_lt_of_le (rk_step M cutRank p i hl hs) (le_rkMax M cutRank hp he' i)

/-- **A stutter across a cut.** Some extension `p` of the prefix ends at `i + 1` at cut `c` after
a stutter; every certificate path from `c` passes the rank check. The measure of the paths from
`c` at step 0 is below the prefix's. -/
theorem rkMax_cross (M : Nat) (cutRank : Nat → Nat) (ps : List PathShape)
    (ext : PathShape → Bool) (i c : Nat) {p : PathShape} (hp : p ∈ ps) (he : ext p = true)
    (hi : i + 1 = p.len) (hs : p.src i = false) (hc : p.endCut = c)
    (ok : ∀ q ∈ ps, q.startCut = c → RankOk M cutRank q) :
    rkMax M cutRank ps (fun q => decide (q.startCut = c)) 0 < rkMax M cutRank ps ext i := by
  have old : rk M cutRank p i = 1 + M * (1 + cutRank c) := by
    unfold rk
    rw [rkFrom_lt_len p.src p.len _ i (by omega), hs]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [rkFrom_end p.src p.len _ (i + 1) (by omega), hc]
  have le := le_rkMax M cutRank hp he i
  rw [old] at le
  refine Nat.lt_of_lt_of_le ?_ le
  apply rkMax_lt M cutRank (by omega)
  intro q hq hqc
  have hqc : q.startCut = c := of_decide_eq_true hqc
  have := rk_start_lt M cutRank q (ok q hq hqc)
  rw [hqc] at this
  omega

end BeamcProofs.RouteB.CutRank
