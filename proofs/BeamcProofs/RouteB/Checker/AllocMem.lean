import BeamcProofs.RouteB.Checker.MachInv
import BeamcProofs.CertCheck.MemRead
import BeamcProofs.Sim.MachToIsa.SpillReadWrite

/-! # The last write of a word (W-ALLOC-SOUND, memory half)

`alloc_at` accepts an object when each of its words is written once, by one aligned 8-byte write
of the wanted value, and every later write is apart from it. Then the path memory (`applyWrites`,
the epoch's entry memory with the epoch's writes in order) reads the wanted value there
(`applyWrites_last`).
-/

namespace BeamcProofs.RouteB.Checker.AllocMem

open Aeneas.Std
open BeamcProofs.Sim
open BeamcProofs.RouteB.Checker.MachInv (applyWrites)
open BeamcProofs.CertCheck.MemRead (write64_readSized_of_disjoint)

/-- `applyWrites` over an append. -/
theorem applyWrites_append (ρ : Nat → BitVec 64) (M : Memory) (xs ys : List (U32 × U8 × U32)) :
    applyWrites ρ M (xs ++ ys) = applyWrites ρ (applyWrites ρ M xs) ys := by
  unfold applyWrites; rw [List.foldl_append]

/-- Writes 8 bytes apart from an 8-byte read keep it. -/
theorem read64_applyWrites_apart (ρ : Nat → BitVec 64) (M : Memory) (ws : List (U32 × U8 × U32))
    (A : BitVec 64) (apart : ∀ x ∈ ws, 8 ≤ (A - ρ x.1.val).toNat ∧ 8 ≤ (ρ x.1.val - A).toNat) :
    (applyWrites ρ M ws).read64 A = M.read64 A := by
  induction ws generalizing M with
  | nil => rfl
  | cons x rest ih =>
    have e : applyWrites ρ M (x :: rest) = applyWrites ρ (M.write64 (ρ x.1.val) (ρ x.2.2.val)) rest := by
      unfold applyWrites; rw [List.foldl_cons]
    rw [e, ih _ (fun y hy => apart y (List.mem_cons_of_mem _ hy))]
    obtain ⟨h1, h2⟩ := apart x List.mem_cons_self
    have := write64_readSized_of_disjoint M (A := ρ x.1.val) (B := A) (v := ρ x.2.2.val) (wb := 8)
      (by simp) h1 h2
    simpa [Memory.readSized] using this

/-- **The last write of a word is what the path memory reads there**: the write at index `i` stores
`V` at `A`, and every later write is 8 bytes apart from `A`. -/
theorem applyWrites_last (ρ : Nat → BitVec 64) (M : Memory) (ws : List (U32 × U8 × U32))
    (A V : BitVec 64) (i : Nat) (hi : i < ws.length) (ha : ρ ws[i].1.val = A)
    (hv : ρ ws[i].2.2.val = V)
    (later : ∀ j (hj : j < ws.length), i < j →
      8 ≤ (A - ρ ws[j].1.val).toNat ∧ 8 ≤ (ρ ws[j].1.val - A).toNat) :
    (applyWrites ρ M ws).read64 A = V := by
  have split : ws = ws.take i ++ (ws[i] :: ws.drop (i + 1)) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  rw [split, applyWrites_append]
  have e : ∀ M', applyWrites ρ M' (ws[i] :: ws.drop (i + 1)) =
      applyWrites ρ (M'.write64 (ρ ws[i].1.val) (ρ ws[i].2.2.val)) (ws.drop (i + 1)) := by
    intro M'; unfold applyWrites; rw [List.foldl_cons]
  rw [e, read64_applyWrites_apart]
  · rw [ha, hv]; exact Memory.read64_write64_same _ _ _
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_drop]
    exact later _ _ (by omega)

/-- Two addresses `d` bytes apart, `8 ≤ d ≤ 2^64 - 8`, are 8 bytes apart both ways. -/
theorem apart_add (A : BitVec 64) (d : Nat) (h1 : 8 ≤ d) (h2 : d + 8 ≤ 2 ^ 64) :
    8 ≤ (A - (A + BitVec.ofNat 64 d)).toNat ∧ 8 ≤ ((A + BitVec.ofNat 64 d) - A).toNat := by
  constructor <;> bv_omega

/-- The same, below. -/
theorem apart_sub (A : BitVec 64) (d : Nat) (h1 : 8 ≤ d) (h2 : d + 8 ≤ 2 ^ 64) :
    8 ≤ (A - (A - BitVec.ofNat 64 d)).toNat ∧ 8 ≤ ((A - BitVec.ofNat 64 d) - A).toNat := by
  constructor <;> bv_omega

/-- Word `k` at `B + ob + 8k` and a write at `B + (offb + ob)` are 8 bytes apart, when the write's
offset `offb` from the object start is negative (as a signed word, at most `-8`), at least `8k + 8`
(below `2^63`), or at most `8k - 8`. -/
theorem word_apart (B ob offb : BitVec 64) (k : Nat) (hk : 8 * k + 8 ≤ 2 ^ 63)
    (ht : (2 ^ 63 ≤ offb.toNat ∧ offb.toNat + 8 ≤ 2 ^ 64) ∨
      (8 * k + 8 ≤ offb.toNat ∧ offb.toNat < 2 ^ 63) ∨ offb.toNat + 8 ≤ 8 * k) :
    8 ≤ ((B + ob + BitVec.ofNat 64 (8 * k)) - (B + (offb + ob))).toNat ∧
      8 ≤ ((B + (offb + ob)) - (B + ob + BitVec.ofNat 64 (8 * k))).toNat := by
  have e1 : (B + ob + BitVec.ofNat 64 (8 * k)) - (B + (offb + ob)) = BitVec.ofNat 64 (8 * k) - offb := by
    bv_omega
  have e2 : (B + (offb + ob)) - (B + ob + BitVec.ofNat 64 (8 * k)) = offb - BitVec.ofNat 64 (8 * k) := by
    bv_omega
  rw [e1, e2]
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1 <;> constructor <;> bv_omega

/-- A signed 64-bit word's bits: its value, or its value plus `2^64` when negative. -/
theorem i64_toNat (x : Aeneas.Std.I64) :
    (0 ≤ x.val ∧ x.val < 2 ^ 63 ∧ (x.bv.toNat : Int) = x.val) ∨
      (x.val < 0 ∧ -2 ^ 63 ≤ x.val ∧ (x.bv.toNat : Int) = x.val + 2 ^ 64) := by
  have hv : x.val = x.bv.toInt := rfl
  rw [hv, BitVec.toInt_eq_toNat_cond]
  have hl := x.bv.isLt
  split <;> [left; right] <;> refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> omega

end BeamcProofs.RouteB.Checker.AllocMem
