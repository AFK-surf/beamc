/- The conversions and roundings of the binary64 model give finite doubles: a signed 64-bit integer, a
rational below `2 ^ 1023`, the square root of a finite double, the negation of a finite double. -/
import BeamcProofs.Sim.MachToIsa.FloatArithmetic
import Batteries.Tactic.OpenPrivate

namespace BeamcProofs.Sim.F64

open private packRounded from BeamcProofs.Sim.MachToIsa.FloatArithmetic

theorem exponent_ofNat (n : Nat) : exponent (BitVec.ofNat 64 n) = n / 2 ^ 52 % 2048 := by
  simp only [exponent, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem finite_ofNat {sign field low : Nat} (hs : sign = 0 ∨ sign = 2 ^ 63) (hf : field < 2047)
    (hl : low < 2 ^ 52) : finite (BitVec.ofNat 64 (sign + field * 2 ^ 52 + low)) := by
  unfold finite
  rw [exponent_ofNat]
  rcases hs with rfl | rfl <;> omega

theorem packRounded_finite {sign : Nat} (hs : sign = 0 ∨ sign = 2 ^ 63) {exp : Int}
    (he : exp < 1023) (m : Nat) : finite (packRounded sign exp m) := by
  unfold packRounded
  split
  · rename_i h
    simpa using finite_ofNat hs (field := 0) (by omega) h
  · have carry : (if m = 2 ^ 53 then (1 : Int) else 0) ≤ 1 := by split <;> omega
    dsimp only
    generalize (if m = 2 ^ 53 then (1 : Int) else 0) = c at carry ⊢
    split
    · omega
    · exact finite_ofNat hs (by omega) (Nat.mod_lt _ (Nat.two_pow_pos 52))

theorem floorExp_le (num den : Nat) : floorExp num den ≤ num.log2 := by
  unfold floorExp
  dsimp only
  split <;> omega

theorem floorExp_lt {num den k : Nat} (hk : 0 < k) (h : num < 2 ^ k) : floorExp num den < k := by
  have hl : num.log2 < k := by
    by_cases h0 : num = 0
    · subst h0; simpa using hk
    · exact (Nat.log2_lt h0).mpr h
  have := floorExp_le num den
  omega

theorem rounded_finite {value : Rat} (h : value.num.natAbs < 2 ^ 1023) (negativeZero : Bool) :
    finite (rounded value negativeZero) := by
  have hs : ∀ (c : Prop) [Decidable c], (if c then 2 ^ 63 else 0) = 0 ∨ (if c then 2 ^ 63 else 0) = 2 ^ 63 := by
    intro c _; split <;> simp
  unfold rounded
  dsimp only
  split
  · have := finite_ofNat (hs (value.num < 0 ∨ value.num = 0 ∧ negativeZero = true)) (field := 0) (low := 0)
      (by omega) (by omega)
    simpa using this
  · exact packRounded_finite (hs _) (floorExp_lt (k := 1023) (by decide) h) _

theorem num_natAbs_mkRat_le (m : Int) (d : Nat) : (mkRat m d).num.natAbs ≤ m.natAbs := by
  by_cases hd : d = 0
  · subst hd; simp [Rat.mkRat_zero]
  · rw [Rat.num_mkRat, ite_eq_right hd]
    exact Int.natAbs_ediv_le_natAbs _ _

theorem decoded_num_lt {bits : BitVec 64} (h : finite bits) :
    (decoded bits).num.natAbs < 2 ^ (53 + 971) := by
  have low : fraction bits < 2 ^ 52 := (bits.extractLsb' 0 52).isLt
  unfold finite at h
  have mantissa : (if exponent bits = 0 then fraction bits else 2 ^ 52 + fraction bits) < 2 ^ 53 := by
    split <;> omega
  unfold decoded
  dsimp only
  generalize (if exponent bits = 0 then fraction bits else 2 ^ 52 + fraction bits) = m at mantissa ⊢
  have key : (if max (exponent bits) 1 < 1075 then mkRat m (2 ^ (1075 - max (exponent bits) 1))
      else Rat.ofInt (m * 2 ^ (max (exponent bits) 1 - 1075))).num.natAbs < 2 ^ (53 + 971) := by
    split
    · refine Nat.lt_of_le_of_lt (num_natAbs_mkRat_le _ _) (Nat.lt_of_lt_of_le mantissa ?_)
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · have e : max (exponent bits) 1 - 1075 ≤ 971 := by omega
      generalize max (exponent bits) 1 - 1075 = k at e ⊢
      change ((m : Int) * 2 ^ k).natAbs < _
      rw [Int.natAbs_mul, Int.natAbs_pow]
      calc m * 2 ^ k ≤ m * 2 ^ 971 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) e)
        _ < 2 ^ 53 * 2 ^ 971 := Nat.mul_lt_mul_of_pos_right mantissa (Nat.two_pow_pos _)
        _ ≤ 2 ^ (53 + 971) := by rw [Nat.pow_add]
  split
  · simpa using key
  · exact key

theorem sqrtWord_finite {bits : BitVec 64} (h : finite bits) : finite (sqrtWord bits) := by
  unfold sqrtWord
  dsimp only
  split
  · exact h
  · refine packRounded_finite (.inl rfl) ?_ _
    have := floorExp_lt (k := 53 + 971) (den := (decoded bits).den) (by decide) (decoded_num_lt h)
    omega

theorem ofSigned_finite (word : BitVec 64) : finite (ofSigned word) := by
  unfold ofSigned
  dsimp only
  split
  · unfold finite; decide
  · rename_i h0
    have bound : word.toInt.natAbs < 2 ^ 64 := by have := word.toInt_lt; have := word.le_toInt; omega
    have hl : word.toInt.natAbs.log2 < 64 := (Nat.log2_lt h0).mpr bound
    refine finite_ofNat (by split <;> simp) ?_ (Nat.mod_lt _ (Nat.two_pow_pos 52))
    generalize word.toInt.natAbs.log2 = l at hl ⊢
    split <;> split <;> omega

theorem ofNat_toNat (bits : UInt64) : BitVec.ofNat 64 bits.toNat = bits.toBitVec := by
  simp

theorem ofNat_ofNat_toNat (bits : BitVec 64) :
    BitVec.ofNat 64 (UInt64.ofNat bits.toNat).toNat = bits := by
  simp

theorem finite_negate {bits : UInt64} (h : finite (BitVec.ofNat 64 bits.toNat)) :
    finite (BitVec.ofNat 64 (bits ^^^ 0x8000000000000000).toNat) := by
  have e : exponent (BitVec.ofNat 64 (bits ^^^ 0x8000000000000000).toNat) =
      exponent (BitVec.ofNat 64 bits.toNat) := by
    rw [ofNat_toNat, ofNat_toNat]
    unfold exponent
    congr 1
    ext i hi
    simp only [UInt64.toBitVec_xor, BitVec.getElem_extractLsb', BitVec.getLsbD_xor]
    have : (0x8000000000000000 : UInt64).toBitVec.getLsbD (52 + i) = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [this, Bool.xor_false]
  unfold finite
  rw [e]
  exact h

end BeamcProofs.Sim.F64
