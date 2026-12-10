/-
Facts about `FullRepr` (G2) and the `MachEv` heap view that the F0 template lemmas use.

* `FullRepr.functional`: in a fixed view a word represents at most one value (from
  `RefinesVal.functional`, `Spec/Value.lean`).
* `FullRepr.not_nonValue`: no value is represented by `THE_NON_VALUE` (`0x13`), so "returned
  `0x13`" and "returned a value" never both hold.
* `MachEv.heapView_write_outside`: a 64-bit store that stays outside the young generation
  `[youngLo, heap reg)` leaves the heap view unchanged (spills go to the stack).
* `MachEv.heapView_congr`: the view only reads memory, the process part and the heap register.
-/
import BeamcProofs.Sim.MachEv
import BeamcProofs.Sim.MachToIsa.X86Frame

namespace BeamcProofs.Sim

open BeamcProofs.Spec

/-- **Functionality.** A word represents at most one value in a given heap view. -/
theorem FullRepr.functional {h : HeapView} {w : BitVec 64} {v v' : FullVal}
    (r : FullRepr h w v) (r' : FullRepr h w v') : v = v' := by
  cases r with
  | legacy r =>
    cases r' with
    | legacy r' =>
      obtain ⟨o, ro, rfl⟩ := r
      obtain ⟨o', ro', rfl⟩ := r'
      rw [RefinesVal.functional ro ro' rfl]

theorem wordU_theNonValue : wordU (BitVec.ofNat 64 0x13) = termTheNonValue := by decide

/-- `THE_NON_VALUE` represents no value. -/
theorem FullRepr.not_nonValue {h : HeapView} {v : FullVal} :
    ¬ FullRepr h (BitVec.ofNat 64 0x13) v := by
  intro r
  cases r with
  | legacy r =>
    obtain ⟨o, ro, -⟩ := r
    exact ro.ne_theNonValue wordU_theNonValue

theorem FullRepr.not_theNonValue {h : HeapView} {v : FullVal} :
    ¬ FullRepr h MachEv.theNonValue v :=
  FullRepr.not_nonValue

namespace MachEv

variable {W : Type}

/-- The heap view only reads machine memory, the process part and the heap register. -/
theorem heapView_congr {arch : Arch} {prog : Prog} {s s' : State W}
    (mem : s'.m.mem = s.m.mem) (proc : s'.proc = s.proc)
    (heap : s'.m.regs arch.heapReg = s.m.regs arch.heapReg) :
    heapView arch prog s' = heapView arch prog s := by
  unfold heapView
  rw [mem, proc, heap]

/-- A store of 8 bytes at `a` that does not wrap around the address space and lies either
entirely below the young generation (`a + 8 ≤ youngLo`) or at or above the heap register
(`heap reg ≤ a`) misses every young word `[b, b + 8)` with `youngLo ≤ b` and
`b + 8 ≤ heap reg`, so it leaves the heap view unchanged. -/
theorem heapView_write_outside {arch : Arch} {prog : Prog} {s s' : State W} {a w : BitVec 64}
    (mem : s'.m.mem = s.m.mem.write64 a w) (proc : s'.proc = s.proc)
    (heap : s'.m.regs arch.heapReg = s.m.regs arch.heapReg)
    (noWrap : a.toNat + 8 ≤ 2 ^ 64)
    (outside : a.toNat + 8 ≤ s.proc.youngLo.toNat ∨
      (s.m.regs arch.heapReg).toNat ≤ a.toNat) :
    heapView arch prog s' = heapView arch prog s := by
  unfold heapView
  rw [proc, heap]
  congr 1
  funext b
  by_cases hin : s.proc.youngLo.toNat ≤ b ∧ b + 8 ≤ (s.m.regs arch.heapReg).toNat
  · rw [if_pos hin, if_pos hin]
    unfold Memory.words
    rw [mem]
    by_cases hb : b % 8 = 0 ∧ b < 2 ^ 64
    · rw [if_pos hb, if_pos hb]
      have far : Far (BitVec.ofNat 64 b) a := by
        unfold Far
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb.2]
        have := a.isLt
        constructor <;> omega
      rw [read64_write64_far _ _ _ _ far]
    · rw [if_neg hb, if_neg hb]
  · rw [if_neg hin, if_neg hin]

end MachEv

end BeamcProofs.Sim
