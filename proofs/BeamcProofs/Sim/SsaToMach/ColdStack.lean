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
