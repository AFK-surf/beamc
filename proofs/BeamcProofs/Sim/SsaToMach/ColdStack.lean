import BeamcProofs.Sim.MachToIsa.SpillReadWrite

namespace BeamcProofs.Sim.SsaToMach.CheckedBlock

/-- The runtime may replace any byte in `[sp - depth, sp)`. The depth bound
excludes wraparound into the eight-byte save slot at `sp + 16`. Bytes are
indexed from the bottom of the window. -/
structure StackWindow where
  depth : Nat
  separate : depth ≤ 2 ^ 64 - 24
  bytes : Nat → BitVec 8

def StackWindow.empty : StackWindow := ⟨0, by decide, fun _ => 0⟩

/-- The native x86 CALL writes its return address in little-endian order. -/
def StackWindow.callSlot (word : BitVec 64) : StackWindow :=
  ⟨8, by decide, fun i => word.extractLsb' (8 * i) 8⟩

def coldStack (stack : StackWindow) (sp : BitVec 64) (mem : Memory) : Memory := fun address =>
  let distance := (sp - address).toNat
  if 0 < distance ∧ distance ≤ stack.depth then stack.bytes (stack.depth - distance)
  else mem address

theorem coldStack_empty (sp : BitVec 64) (mem : Memory) :
    coldStack StackWindow.empty sp mem = mem := by
  funext address
  apply ite_eq_right
  change 0 < (sp - address).toNat ∧ (sp - address).toNat ≤ 0 → _
  omega

private theorem call_distance (sp : BitVec 64) {i : Nat} (hi : i < 8) :
    (sp - (sp - 8 + BitVec.ofNat 64 i)).toNat = 8 - i := by
  have cancel : sp - (sp - 8 + BitVec.ofNat 64 i) = 8 - BitVec.ofNat 64 i := by abel
  rw [cancel]
  interval_cases i <;> decide

private theorem call_byte (mem : Memory) (base word : BitVec 64) {i : Nat} (hi : i < 8) :
    (mem.write64 base word) (base + BitVec.ofNat 64 i) = word.extractLsb' (8 * i) 8 := by
  have different {a b : BitVec 64} (h : a ≠ b) : base + a ≠ base + b :=
    fun same => h (add_left_cancel same)
  interval_cases i <;> simp [Memory.write64, List.range_succ, Function.update, different]

theorem coldStack_callSlot (sp word : BitVec 64) (mem : Memory) :
    coldStack (StackWindow.callSlot word) sp mem = mem.write64 (sp - 8) word := by
  funext address
  change (if 0 < (sp - address).toNat ∧ (sp - address).toNat ≤ 8
    then word.extractLsb' (8 * (8 - (sp - address).toNat)) 8 else mem address) = _
  split
  · rename_i inside
    generalize hd : (sp - address).toNat = d at inside ⊢
    let i := 8 - d
    have hi : i < 8 := by dsimp [i]; omega
    have distance := call_distance sp hi
    have equal : sp - (sp - 8 + BitVec.ofNat 64 i) = sp - address := by
      apply BitVec.eq_of_toNat_eq
      rw [distance, hd]
      dsimp [i]
      omega
    have atByte : address = sp - 8 + BitVec.ofNat 64 i := by
      calc
        address = sp - (sp - address) := by abel
        _ = _ := by rw [← equal]; abel
    change word.extractLsb' (8 * i) 8 = _
    rw [atByte]
    exact (call_byte mem (sp - 8) word hi).symm
  · rename_i outside
    unfold Memory.write64
    have separate : ∀ i ∈ List.range 8, address ≠ sp - 8 + BitVec.ofNat 64 i := by
      intro i member equal
      have hi := List.mem_range.mp member
      apply outside
      rw [equal, call_distance sp hi]
      omega
    generalize List.range 8 = offsets at *
    induction offsets generalizing mem with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.foldl_cons]
      rw [← ih (Function.update mem (sp - 8 + BitVec.ofNat 64 i) (word.extractLsb' (8 * i) 8))
        (fun j member => separate j (List.mem_cons_of_mem _ member))]
      exact (Function.update_of_ne (separate i (List.mem_cons_self ..)) _ mem).symm

theorem coldStack_read64 (stack : StackWindow) (sp : BitVec 64) (mem : Memory) :
    (coldStack stack sp mem).read64 (sp + 16) = mem.read64 (sp + 16) := by
  have keep (offset : BitVec 64) (bounded : offset.toNat < 8) :
      coldStack stack sp mem (sp + 16 + offset) = mem (sp + 16 + offset) := by
    have offsetNat : (16#64 + offset).toNat = 16 + offset.toNat := by
      rw [BitVec.toNat_add]
      change (16 + offset.toNat) % 2 ^ 64 = 16 + offset.toNat
      rw [Nat.mod_eq_of_lt (by omega)]
    have outside : ¬ (sp - (sp + 16 + offset)).toNat ≤ stack.depth := by
      intro inside
      have depthBound := stack.separate
      have small : (sp - (sp + 16 + offset)).toNat + (16#64 + offset).toNat < 2 ^ 64 := by
        rw [offsetNat]
        omega
      have cancel : sp - (sp + 16 + offset) + (16#64 + offset) = 0 := by abel
      have sum := congrArg BitVec.toNat cancel
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt small, offsetNat] at sum
      change _ = 0 at sum
      omega
    exact ite_eq_right (fun inside => outside inside.2)
  have zero := keep 0 (by decide)
  rw [add_zero] at zero
  simp only [Memory.read64, keep 7 (by decide), keep 6 (by decide), keep 5 (by decide),
    keep 4 (by decide), keep 3 (by decide), keep 2 (by decide), keep 1 (by decide), zero]

end BeamcProofs.Sim.SsaToMach.CheckedBlock
