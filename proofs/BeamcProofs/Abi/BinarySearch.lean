import Lean.Elab.Tactic.Omega

namespace BeamcProofs.Abi

/-- Half-open binary search for native table partition points.
The predicate reads a row at each midpoint without constructing a key array. -/
def partitionFrom (accept : Nat → Bool) (lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := lo + (hi - lo) / 2
    if accept mid then partitionFrom accept (mid + 1) hi
    else partitionFrom accept lo mid
  else lo
termination_by hi - lo
decreasing_by all_goals omega

theorem partitionFrom_correct {accept : Nat → Bool} {size : Nat}
    (mono : ∀ i j, i ≤ j → j < size → accept j = true → accept i = true)
    (lo hi : Nat) (ordered : lo ≤ hi) (bound : hi ≤ size)
    (left : ∀ i < lo, accept i = true) (right : ∀ i, hi ≤ i → i < size → accept i = false) :
    let cut := partitionFrom accept lo hi
    lo ≤ cut ∧ cut ≤ hi ∧ (∀ i < cut, accept i = true) ∧
      (∀ i, cut ≤ i → i < size → accept i = false) := by
  rw [partitionFrom]
  split
  · rename_i nonempty
    let mid := lo + (hi - lo) / 2
    have hm₁ : lo ≤ mid := by dsimp [mid]; omega
    have hm₂ : mid < hi := by dsimp [mid]; omega
    change (let cut := if accept mid then partitionFrom accept (mid + 1) hi
        else partitionFrom accept lo mid
      lo ≤ cut ∧ cut ≤ hi ∧ (∀ i < cut, accept i = true) ∧
        (∀ i, cut ≤ i → i < size → accept i = false))
    split
    · rename_i yes
      obtain ⟨ha, hb, hc, hd⟩ := partitionFrom_correct mono (mid + 1) hi
        (by omega) bound (fun i h => mono i mid (by omega) (by omega) yes) right
      exact ⟨by omega, hb, hc, hd⟩
    · rename_i no
      obtain ⟨ha, hb, hc, hd⟩ := partitionFrom_correct mono lo mid hm₁ (by omega) left
        (fun i h hs => Bool.eq_false_or_eq_true (accept i) |>.elim
          (fun yes => (no (mono mid i h hs yes)).elim) id)
      exact ⟨ha, by omega, hc, hd⟩
  · rename_i empty
    have h : lo = hi := by omega
    exact ⟨Nat.le_refl _, ordered, left, by rwa [h]⟩
termination_by hi - lo
decreasing_by all_goals omega

/-- Array projection for a native slice. The fallback is unobservable at every
in-bounds index, including each midpoint reached by the search. -/
def keyAt (key : α → Nat) (table : Array α) (index : Nat) : Nat :=
  (table[index]?).elim 0 key

theorem keyAt_row {key : α → Nat} {table : Array α} {i : Nat} (hi : i < table.size) :
    keyAt key table i = key table[i] := by simp [keyAt, hi]

def partitionLE (key : α → Nat) (table : Array α) (pc : Nat) : Nat :=
  partitionFrom (fun i => decide (keyAt key table i ≤ pc)) 0 table.size

def KeysOrdered (key : α → Nat) (table : Array α) : Prop :=
  ∀ i j, i ≤ j → j < table.size → keyAt key table i ≤ keyAt key table j

theorem partitionLE_correct {key : α → Nat} {table : Array α} {pc : Nat}
    (sorted : KeysOrdered key table) :
    let cut := partitionLE key table pc
    cut ≤ table.size ∧ (∀ i < cut, keyAt key table i ≤ pc) ∧
      (∀ i, cut ≤ i → i < table.size → pc < keyAt key table i) := by
  obtain ⟨_, bound, before, after⟩ := partitionFrom_correct
    (accept := fun i => decide (keyAt key table i ≤ pc)) (size := table.size)
    (fun i j hij hj h => decide_eq_true (Nat.le_trans (sorted i j hij hj) (of_decide_eq_true h)))
    0 table.size (Nat.zero_le _) (Nat.le_refl _)
    (fun i hi => (Nat.not_lt_zero i hi).elim) (fun _ h hi => (Nat.not_le_of_lt hi h).elim)
  exact ⟨bound, fun i hi => of_decide_eq_true (before i hi),
    fun i hi hi' => Nat.lt_of_not_ge (of_decide_eq_false (after i hi hi'))⟩

/-- Index of the last row whose key is at most the PC, including the last of
equal-key rows. -/
def predecessor (key : α → Nat) (table : Array α) (pc : Nat) : Option Nat :=
  match partitionLE key table pc with
  | 0 => none
  | n + 1 => some n

theorem predecessor_eq_some_iff {key : α → Nat} {table : Array α} {pc i : Nat}
    (sorted : KeysOrdered key table) :
    predecessor key table pc = some i ↔
      i < table.size ∧ keyAt key table i ≤ pc ∧
        ∀ j, i < j → j < table.size → pc < keyAt key table j := by
  obtain ⟨bound, before, after⟩ := partitionLE_correct (pc := pc) sorted
  unfold predecessor
  cases h : partitionLE key table pc with
  | zero =>
    simp only [h] at bound before after
    constructor
    · simp
    · rintro ⟨hi, hkey, _⟩
      exact (Nat.not_lt_of_ge hkey (after i (Nat.zero_le _) hi)).elim
  | succ n =>
    simp only [h] at bound before after
    constructor
    · intro hni
      have eq : n = i := Option.some.inj hni
      subst i
      exact ⟨by omega, before n (by omega), fun j hj => after j (by omega)⟩
    · rintro ⟨hi, hkey, later⟩
      have hni : n = i := by
        by_cases same : n = i
        · exact same
        · rcases Nat.lt_or_gt_of_ne same with hlt | hgt
          · exact (Nat.not_lt_of_ge hkey (after i (by omega) hi)).elim
          · exact (Nat.not_lt_of_ge (before n (by omega)) (later n hgt (by omega))).elim
      simp [hni]

end BeamcProofs.Abi
