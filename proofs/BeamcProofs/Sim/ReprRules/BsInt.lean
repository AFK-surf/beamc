/-
# L2 rule `R_BS_INT_SMALL` (`mach_verify/check.rs` `is_small`)

An integer segment of constant width at most 56 bits (`bs_get_integer`, either endianness,
signed or not) is a fixnum: its magnitude is below `2^56`, inside `[fixMin, fixMax]`
(`2^59`). So the checker may treat the result word as a small (`IsFixnum`, then
`fullRepr_small`).
-/
import BeamcProofs.Spec.FullBinary

namespace BeamcProofs.Sim.ReprRules

open BeamcProofs.Spec

private theorem foldl_bits_lt (bits : List Bool) (acc : Nat) :
    bits.foldl (fun acc bit => 2 * acc + bit.toNat) acc < (acc + 1) * 2 ^ bits.length := by
  induction bits generalizing acc with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have := ih (2 * acc + b.toNat)
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    rw [Nat.pow_succ]
    calc _ < (2 * acc + b.toNat + 1) * 2 ^ bs.length := this
      _ ≤ (2 * (acc + 1)) * 2 ^ bs.length := Nat.mul_le_mul_right _ (by omega)
      _ = (acc + 1) * (2 ^ bs.length * 2) := by
        rw [Nat.mul_comm 2 (acc + 1), Nat.mul_assoc, Nat.mul_comm 2]

theorem BitSlice.unsigned_lt (s : BitSlice) : s.unsigned < 2 ^ s.bits.length := by
  have := foldl_bits_lt s.bits 0
  unfold BitSlice.unsigned
  simpa using this

theorem BitSlice.littleUnsigned_lt (n : Nat) (bits : List Bool) :
    BitSlice.littleUnsigned n bits < 256 ^ n := by
  induction n generalizing bits with
  | zero => simp [BitSlice.littleUnsigned]
  | succ n ih =>
    unfold BitSlice.littleUnsigned
    have h1 := BitSlice.unsigned_lt ⟨bits.take 8⟩
    have hl : (bits.take 8).length ≤ 8 := List.length_take_le 8 bits
    have h2 : 2 ^ (bits.take 8).length ≤ 256 :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) hl) (by decide)
    have h3 := ih (bits.drop 8)
    simp only at h1
    rw [Nat.pow_succ]
    generalize 256 ^ n = P at h3 ⊢
    omega

private theorem fixnum_of_raw (r P : Nat) (c : Prop) [Decidable c] (hr : r < 2 ^ 56)
    (hP : P ≤ 2 ^ 56) : IsFixnum (if c then (r : Int) - (P : Int) else (r : Int)) := by
  unfold IsFixnum fixMin fixMax
  split <;> constructor <;> omega

/-- `R_BS_INT_SMALL`: an integer segment of width at most 56 is a fixnum. -/
theorem rule_bs_int_small {s : BitSlice} (e : Endian) (signed : Bool)
    (w : s.bits.length ≤ 56) : IsFixnum (s.integer e signed) := by
  have pw : 2 ^ s.bits.length ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) w
  have ec : (2 : Int) ^ s.bits.length = ((2 ^ s.bits.length : Nat) : Int) := by norm_cast
  cases e with
  | big =>
    have raw : s.unsigned < 2 ^ 56 :=
      Nat.lt_of_lt_of_le (BitSlice.unsigned_lt s) (Nat.pow_le_pow_right (by decide) w)
    unfold BitSlice.integer
    dsimp only
    rw [ec]
    exact fixnum_of_raw _ _ _ raw pw
  | little =>
    have h := BitSlice.littleUnsigned_lt ((s.bits.length + 7) / 8) s.bits
    have hn : (s.bits.length + 7) / 8 ≤ 7 := by omega
    have h7 : 256 ^ ((s.bits.length + 7) / 8) ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) hn
    have raw : BitSlice.littleUnsigned ((s.bits.length + 7) / 8) s.bits < 2 ^ 56 := by
      have : (256 : Nat) ^ 7 = 2 ^ 56 := by decide
      omega
    unfold BitSlice.integer
    dsimp only
    rw [ec]
    exact fixnum_of_raw _ _ _ raw pw

end BeamcProofs.Sim.ReprRules
