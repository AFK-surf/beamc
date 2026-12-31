/-
Evaluation lemmas for the Aeneas scalar primitives used by the extracted `beamc-core` models:
in-range shifts never fail and compute the `BitVec` shift. Used with
`simp (disch := decide) only [ushl_ok, ...]` on extracted definitions whose shift amounts are
literals, after which the remaining `bind`s of `ok` values reduce by `bind_ok`.
-/
import Aeneas

open Aeneas Aeneas.Std Result

namespace BeamcProofs

theorem ushl_ok {ty tys} (x : UScalar ty) (s : IScalar tys) (h0 : 0 ≤ s.val)
    (h : s.toNat < ty.numBits) : (x <<< s) = ok ⟨x.bv <<< s.toNat⟩ := by
  show UScalar.shiftLeft_IScalar x s = _
  unfold UScalar.shiftLeft_IScalar UScalar.shiftLeft
  simp only [ge_iff_le, h0, ite_true, h]
  rfl

theorem ushr_ok {ty tys} (x : UScalar ty) (s : IScalar tys) (h0 : 0 ≤ s.val)
    (h : s.toNat < ty.numBits) : (x >>> s) = ok ⟨x.bv >>> s.toNat⟩ := by
  show UScalar.shiftRight_IScalar x s = _
  unfold UScalar.shiftRight_IScalar UScalar.shiftRight
  simp only [ge_iff_le, h0, ite_true, h]
  rfl

theorem ushl_u_ok {ty tys} (x : UScalar ty) (s : UScalar tys)
    (h : s.val < ty.numBits) : (x <<< s) = ok ⟨x.bv <<< s.val⟩ := by
  show UScalar.shiftLeft_UScalar x s = _
  unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
  simp only [h, ite_true]
  rfl

theorem ushr_u_ok {ty tys} (x : UScalar ty) (s : UScalar tys)
    (h : s.val < ty.numBits) : (x >>> s) = ok ⟨x.bv >>> s.val⟩ := by
  show UScalar.shiftRight_UScalar x s = _
  unfold UScalar.shiftRight_UScalar UScalar.shiftRight
  simp only [h, ite_true]
  rfl

theorem i32_lit_val (k : Nat) (h) (_hk : k < 2 ^ 31) :
    (I32.ofInt (OfNat.ofNat k : Int) h).val = k := by
  simp only [I32.ofInt, IScalar.ofInt]
  rw [IScalar.ofInt_val_eq]; rfl

theorem i32_lit_toNat (k : Nat) (h) (hk : k < 2 ^ 31) :
    (I32.ofInt (OfNat.ofNat k : Int) h).toNat = k := by
  simp only [IScalar.toNat, i32_lit_val k h hk]; rfl

/-- Shift by an `i32` literal (the form Aeneas extracts for `x << 21`). -/
theorem ushl_lit {ty} (x : UScalar ty) (k : Nat) (h) (hk : k < ty.numBits) (hk' : k < 2 ^ 31) :
    (x <<< (I32.ofInt (no_index (OfNat.ofNat k : Int)) h)) = ok ⟨x.bv <<< k⟩ := by
  rw [ushl_ok _ _ (by rw [i32_lit_val k h hk']; exact Int.natCast_nonneg k) (by rw [i32_lit_toNat k h hk']; exact hk), i32_lit_toNat k h hk']

theorem ushr_lit {ty} (x : UScalar ty) (k : Nat) (h) (hk : k < ty.numBits) (hk' : k < 2 ^ 31) :
    (x >>> (I32.ofInt (no_index (OfNat.ofNat k : Int)) h)) = ok ⟨x.bv >>> k⟩ := by
  rw [ushr_ok _ _ (by rw [i32_lit_val k h hk']; exact Int.natCast_nonneg k)
    (by rw [i32_lit_toNat k h hk']; exact hk), i32_lit_toNat k h hk']

/-- `x / 8` on `u32` (the scaled-offset computations of the AArch64 encoder). -/
theorem u32_div8 (x : Std.U32) : x / 8#u32 = ok ⟨x.bv >>> 3⟩ := by
  show UScalar.div x 8#u32 = _
  unfold UScalar.div
  have h8 : (8#u32 : Std.U32).bv = BitVec.twoPow 32 3 := by decide
  simp only [h8]
  have h1 : (BitVec.twoPow 32 3 != 0) = true := by decide
  simp only [h1, ite_true]
  congr 2
  exact BitVec.udiv_twoPow_eq_of_lt (by decide)

/-- `x / 8` on `i32` (truncating signed division; never overflows). -/
theorem i32_div8 (x : Std.I32) : x / 8#i32 = ok ⟨x.bv.sdiv 8#32⟩ := by
  show IScalar.div x 8#i32 = _
  unfold IScalar.div
  have h8 : (8#i32 : Std.I32).val = 8 := by decide
  have hb : (8#i32 : Std.I32).bv = 8#32 := by decide
  simp [h8, hb]

/-! Checked arithmetic that stays in range succeeds. -/

theorem uadd_ok {ty} (x y : UScalar ty) (h : x.val + y.val ≤ UScalar.max ty) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  split at e
  · rename_i z hz; exact ⟨z, Result.match.isOk.mp hz, e.2.1⟩
  · exfalso; apply e; simp only [UScalar.inBounds]; have := UScalar.max_def ty
    have : 0 < 2 ^ ty.numBits := Nat.two_pow_pos _
    omega
  · exact e.elim

theorem usub_ok {ty} (x y : UScalar ty) (h : y.val ≤ x.val) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  have e := UScalar.sub_equiv x y
  split at e
  · rename_i z hz; exact ⟨z, Result.match.isOk.mp hz, by omega⟩
  · omega
  · exact e.elim

theorem umul_ok {ty} (x y : UScalar ty) (h : x.val * y.val ≤ UScalar.max ty) :
    ∃ z, x * y = ok z ∧ z.val = x.val * y.val := by
  have e := UScalar.mul_equiv x y
  have hm : x * y = UScalar.mul x y := rfl
  rw [hm]
  split at e
  · rename_i z hz; exact ⟨z, Result.match.isOk.mp hz, e.2.1⟩
  · omega
  · exact e.elim

theorem ineg_ok {ty} (x : IScalar ty) (h : IScalar.inBounds ty (-x.val)) :
    ∃ z, (-. x : Result (IScalar ty)) = ok z ∧ z.val = -x.val := by
  have e := IScalar.tryMk_eq ty (-x.val)
  have hn : (-. x : Result (IScalar ty)) = IScalar.tryMk ty (-x.val) := rfl
  rw [hn]
  split at e
  · rename_i z hz; exact ⟨z, Result.match.isOk.mp hz, e.1⟩
  · exact absurd h e
  · exact e.elim

theorem iadd_ok {ty} (x y : IScalar ty) (h : IScalar.inBounds ty (x.val + y.val)) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val := by
  have e := IScalar.add_equiv x y
  split at e
  · rename_i z hz; exact ⟨z, Result.match.isOk.mp hz, e.2.1⟩
  · exact absurd h e
  · exact e.elim

theorem imul_ok {ty} (x y : IScalar ty) (h1 : IScalar.min ty ≤ x.val * y.val)
    (h2 : x.val * y.val ≤ IScalar.max ty) : ∃ z, x * y = ok z ∧ z.val = x.val * y.val := by
  have e := IScalar.mul_equiv x y
  have hm : x * y = IScalar.mul x y := rfl
  rw [hm]
  split at e
  · rename_i z hz; exact ⟨z, Result.match.isOk.mp hz, e.2.2.1⟩
  · exact absurd ⟨h1, h2⟩ e
  · exact e.elim

theorem usize_max_ge : 4294967295 ≤ UScalar.max .Usize := by
  rw [UScalar.max_USize_eq]
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]

end BeamcProofs
