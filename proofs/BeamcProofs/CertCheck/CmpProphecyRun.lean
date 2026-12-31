import BeamcProofs.CertCheck.TermCmpWalk

/-!
# `CMPMEM-PROPHECY` from the run (LV)

The path's prophecy `cm e n` is the run's memory at the **first** point of the path whose slot
(epoch, number of writes) is `(e, n)` (`cmOf`). `CmpProphecy (cmOf R st i) R st i` then holds at
every point `j ≤ i` (`cmpProphecy_of_run`) from two step facts about the walk:

* **`SLOT-MONO`**: slots never go back: one step keeps the slot, or moves to a later one
  (lexicographic: a new epoch, or more writes in the same epoch). The checker's `new_epoch` raises
  `epoch` and empties `mem`; `apply_writes` only appends to `mem`.
* **`SLOT-MEM-SAME`**: a step that keeps the slot keeps the machine memory. Within an epoch, every
  machine store is one of the checker's writes (`HoldsM.mem`), so no new write means no store.

Two points with the same slot have every point between them at that slot too (monotone and equal
ends), so the memory is the same along the way. This is the well-definedness argument of the
`CMPMEM-PROPHECY` row, in Lean.
-/

namespace BeamcProofs.CertCheck.CmpProphecyRun

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.TermCmpWalk
open BeamcProofs.Sim (Memory)

/-- A point's slot: its epoch and its number of writes. -/
def slotOf (st : certcheck_mach.MState) : Nat × Nat := (st.epoch.val, st.mem.val.length)

/-- The lexicographic order of slots. -/
def SlotLe (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

theorem slotLe_refl (a : Nat × Nat) : SlotLe a a := Or.inr ⟨rfl, Nat.le_refl _⟩

theorem slotLe_trans {a b c : Nat × Nat} (h1 : SlotLe a b) (h2 : SlotLe b c) : SlotLe a c := by
  unfold SlotLe at *; omega

theorem slotLe_antisymm {a b : Nat × Nat} (h1 : SlotLe a b) (h2 : SlotLe b a) : a = b := by
  unfold SlotLe at *
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only at *
  have e1 : a1 = b1 := by omega
  have e2 : a2 = b2 := by omega
  rw [e1, e2]

/-- **`SLOT-MONO`** along the run up to `i` (named step fact). -/
def SlotMono (st : Nat → certcheck_mach.MState) (i : Nat) : Prop :=
  ∀ j, j < i → SlotLe (slotOf (st j)) (slotOf (st (j + 1)))

/-- **`SLOT-MEM-SAME`** along the run up to `i` (named step fact). -/
def SlotMemSame (R : Nat → BeamcProofs.SsaSym.W.Reads) (st : Nat → certcheck_mach.MState) (i : Nat) : Prop :=
  ∀ j, j < i → slotOf (st (j + 1)) = slotOf (st j) → (R (j + 1)).mem = (R j).mem

theorem slotLe_chain {st : Nat → certcheck_mach.MState} {i : Nat} (mono : SlotMono st i) {k : Nat} :
    ∀ m, k ≤ m → m ≤ i → SlotLe (slotOf (st k)) (slotOf (st m)) := by
  intro m
  induction m with
  | zero => intro hk _; have : k = 0 := by omega
            subst this; exact slotLe_refl _
  | succ m ih =>
    intro hk hm
    rcases Nat.lt_or_ge m k with h | h
    · have : k = m + 1 := by omega
      subst this; exact slotLe_refl _
    · exact slotLe_trans (ih h (by omega)) (mono m (by omega))

/-- **Same slot, same memory**: two points `k ≤ j ≤ i` with the same slot have the same memory. -/
theorem mem_of_same_slot {R : Nat → BeamcProofs.SsaSym.W.Reads} {st : Nat → certcheck_mach.MState} {i : Nat} (mono : SlotMono st i)
    (same : SlotMemSame R st i) {k : Nat} :
    ∀ j, k ≤ j → j ≤ i → slotOf (st j) = slotOf (st k) → (R j).mem = (R k).mem := by
  intro j
  induction j with
  | zero => intro hk _ _; have : k = 0 := by omega
            subst this; rfl
  | succ m ih =>
    intro hk hm hs
    rcases Nat.lt_or_ge m k with h | h
    · have : k = m + 1 := by omega
      subst this; rfl
    · -- `slot k ≤ slot m ≤ slot (m+1) = slot k`, so `slot m = slot k`.
      have l1 : SlotLe (slotOf (st k)) (slotOf (st m)) := slotLe_chain mono m h (by omega)
      have l2 : SlotLe (slotOf (st m)) (slotOf (st (m + 1))) := mono m (by omega)
      rw [hs] at l2
      have em : slotOf (st m) = slotOf (st k) := slotLe_antisymm l2 l1
      have step := same m (by omega) (by rw [hs, em])
      rw [step]; exact ih h (by omega) em

/-- **The prophecy**: the run's memory at the first point with the slot. -/
noncomputable def cmOf (R : Nat → BeamcProofs.SsaSym.W.Reads) (st : Nat → certcheck_mach.MState) (i : Nat) :
    Nat → Nat → Option Memory :=
  open Classical in
  fun e n => if h : ∃ j, j ≤ i ∧ slotOf (st j) = (e, n) then some (R (Nat.find h)).mem else none

/-- **`CMPMEM-PROPHECY` from the run**: with `SLOT-MONO` and `SLOT-MEM-SAME`, the prophecy `cmOf`
is every point's memory at its slot. -/
theorem cmpProphecy_of_run {R : Nat → BeamcProofs.SsaSym.W.Reads} {st : Nat → certcheck_mach.MState} {i : Nat}
    (mono : SlotMono st i) (same : SlotMemSame R st i) : CmpProphecy (cmOf R st i) R st i := by
  classical
  intro j hj
  unfold CmpProphecyAt cmOf
  have hex : ∃ j', j' ≤ i ∧ slotOf (st j') = ((st j).epoch.val, (st j).mem.val.length) :=
    ⟨j, hj, rfl⟩
  rw [dif_pos hex]
  congr 1
  have spec := Nat.find_spec hex
  have kle : Nat.find hex ≤ j := Nat.find_min' hex ⟨hj, rfl⟩
  exact (mem_of_same_slot mono same j kle hj spec.2.symm).symm

end BeamcProofs.CertCheck.CmpProphecyRun
