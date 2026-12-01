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

end BeamcProofs.Sim.Memory
