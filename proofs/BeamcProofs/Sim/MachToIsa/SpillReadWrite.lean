/- The 64-bit little-endian spill and reload inverse. -/
import BeamcProofs.Sim.MachToIsa.Memory
import BeamcProofs.BitDecode

namespace BeamcProofs.Sim.Memory

private theorem write_byte (m : Memory) (p w : BitVec 64) (i : Nat) (hi : i < 8) :
    (m.write64 p w) (p + BitVec.ofNat 64 i) = w.extractLsb' (8 * i) 8 := by
  have different {a b : BitVec 64} (h : a ≠ b) : p + a ≠ p + b := by
    intro he
    apply h
    exact add_left_cancel he
  interval_cases i <;> simp [write64, List.range_succ, Function.update, different]

/-- Every load of a just-spilled word at the same address returns exactly its
bits, including when the machine address wraps at the end of the address space. -/
theorem read64_write64_same (m : Memory) (p w : BitVec 64) :
    (m.write64 p w).read64 p = w := by
  unfold read64
  have h0 := write_byte m p w 0 (by decide)
  change (m.write64 p w) (p + 0) = _ at h0
  rw [add_zero] at h0
  change
    (m.write64 p w) (p + BitVec.ofNat 64 7) ++
    (m.write64 p w) (p + BitVec.ofNat 64 6) ++
    (m.write64 p w) (p + BitVec.ofNat 64 5) ++
    (m.write64 p w) (p + BitVec.ofNat 64 4) ++
    (m.write64 p w) (p + BitVec.ofNat 64 3) ++
    (m.write64 p w) (p + BitVec.ofNat 64 2) ++
    (m.write64 p w) (p + BitVec.ofNat 64 1) ++ (m.write64 p w) p = w
  rw [h0, write_byte m p w 1 (by decide), write_byte m p w 2 (by decide),
    write_byte m p w 3 (by decide), write_byte m p w 4 (by decide),
    write_byte m p w 5 (by decide), write_byte m p w 6 (by decide),
    write_byte m p w 7 (by decide)]
  repeat' rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_eq_self

private theorem write64_untouched (mem : Memory) (base word address : BitVec 64)
    (separate : ∀ i < 8, address ≠ base + BitVec.ofNat 64 i) :
    (mem.write64 base word) address = mem address := by
  unfold write64
  have outside : ∀ i ∈ List.range 8, address ≠ base + BitVec.ofNat 64 i :=
    fun i member => separate i (List.mem_range.mp member)
  clear separate
  generalize List.range 8 = offsets at *
  induction offsets generalizing mem with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun j member => outside j (List.mem_cons_of_mem _ member))]
    exact Function.update_of_ne (outside i (List.mem_cons_self ..)) _ mem

/-- A CALL return-address write below the stack pointer cannot alter a
word in the live save slot above it, even across address wraparound. -/
theorem read64_write64_callSlot (mem : Memory) (sp word : BitVec 64) :
    (mem.write64 (sp - 8) word).read64 (sp + 16) = mem.read64 (sp + 16) := by
  have keep (offset : BitVec 64) (bounded : offset.toNat < 8) :
      (mem.write64 (sp - 8) word) (sp + 16 + offset) = mem (sp + 16 + offset) := by
    apply write64_untouched
    intro i inside equal
    rw [sub_eq_add_neg, add_assoc, add_assoc] at equal
    have same := congrArg BitVec.toNat (add_left_cancel equal)
    change (16#64 + offset).toNat = (-8#64 + BitVec.ofNat 64 i).toNat at same
    have small : (16#64 + offset).toNat = 16 + offset.toNat := by
      rw [BitVec.toNat_add]
      change (16 + offset.toNat) % 2^64 = 16 + offset.toNat
      rw [Nat.mod_eq_of_lt (by omega)]
    have large : (-8#64 + BitVec.ofNat 64 i).toNat = 2^64 - 8 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
      change (2^64 - 8 + i) % 2^64 = 2^64 - 8 + i
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [small, large] at same
    omega
  have zero := keep 0 (by decide)
  rw [add_zero] at zero
  simp only [read64, keep 7 (by decide), keep 6 (by decide), keep 5 (by decide),
    keep 4 (by decide), keep 3 (by decide), keep 2 (by decide), keep 1 (by decide), zero]

end BeamcProofs.Sim.Memory
