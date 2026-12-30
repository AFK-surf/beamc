/- The tagged word identities used by the small-integer lowering. -/
import BeamcProofs.Abi
import BeamcProofs.Sim.MachToIsa.Flags
import BeamcProofs.Sim.MachToIsa.F64

namespace BeamcProofs.Sim.SsaToMach

open BeamcProofs.Abi

/-- The selector's low-nibble tag and its signed 60-bit payload. -/
def taggedSmall (x : BitVec 60) : BitVec 64 := x ++ (15#4)

theorem tagged_small_signed (x : BitVec 60) : (taggedSmall x).toInt = 16 * x.toInt + 15 := by
  exact BitVec.toInt_append (x := x) (y := 15#4)

theorem tagged_small_decode (x : BitVec 60) : smallValue ⟨taggedSmall x⟩ = x.toInt := by
  unfold smallValue
  change ((taggedSmall x).sshiftRight 4).toInt = x.toInt
  rw [BitVec.toInt_sshiftRight, tagged_small_signed, Int.shiftRight_eq_div_pow]
  omega

theorem tagged_small_band (a b : BitVec 60) :
    taggedSmall a &&& taggedSmall b = taggedSmall (a &&& b) := by
  unfold taggedSmall
  simpa only [BitVec.and_self] using
    (BitVec.and_append (x₁ := a) (x₂ := b) (y₁ := 15#4) (y₂ := 15#4))

theorem tagged_small_bor (a b : BitVec 60) :
    taggedSmall a ||| taggedSmall b = taggedSmall (a ||| b) := by
  unfold taggedSmall
  simpa only [BitVec.or_self] using
    (BitVec.or_append (x₁ := a) (x₂ := b) (y₁ := 15#4) (y₂ := 15#4))

theorem tagged_small_bxor (a b : BitVec 60) :
    (taggedSmall a ^^^ taggedSmall b) ||| 15#64 = taggedSmall (a ^^^ b) := by
  have h : (a ++ 15#4) ^^^ (b ++ 15#4) = (a ^^^ b) ++ (0#4) :=
    BitVec.xor_append (x₁ := a) (x₂ := b) (y₁ := 15#4) (y₂ := 15#4)
  change ((a ++ 15#4) ^^^ (b ++ 15#4)) ||| (0#60 ++ 15#4) = (a ^^^ b) ++ 15#4
  rw [h]
  simpa only [BitVec.or_zero, BitVec.zero_or] using
    (BitVec.or_append (x₁ := a ^^^ b) (x₂ := 0#60) (y₁ := 0#4) (y₂ := 15#4))

theorem tagged_small_bnot (a : BitVec 60) :
    taggedSmall a ^^^ (-16#64) = taggedSmall (~~~a) := by
  change (a ++ 15#4) ^^^ ((~~~(0#60)) ++ 0#4) = (~~~a) ++ 15#4
  simpa only [← BitVec.not_xor_right, BitVec.xor_zero] using
    (BitVec.xor_append (x₁ := a) (x₂ := ~~~(0#60)) (y₁ := 15#4) (y₂ := 0#4))

/-- The large right shift is a signed shift of the decoded payload. -/
theorem tagged_small_shift_right (x : BitVec 60) (k : Nat) :
    ((taggedSmall x).sshiftRight (k + 4)).toInt = x.toInt >>> k := by
  rw [Nat.add_comm k 4, BitVec.sshiftRight_add, BitVec.toInt_sshiftRight]
  congr 1
  exact tagged_small_decode x

private theorem signed64_sum_exact (a b : BitVec 64) :
    (a + b).toInt = a.toInt + b.toInt ↔
    -(2 ^ 63 : Int) ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt < 2 ^ 63 := by
  constructor
  · intro h
    rw [← h]
    exact ⟨BitVec.le_toInt (a + b), BitVec.toInt_lt⟩
  · rintro ⟨hlo, hhi⟩
    rw [BitVec.toInt_add]
    exact Int.bmod_eq_of_le hlo hhi

/-- The machine overflow test for the addition of the tagged left operand
and the tag-cleared right operand is exactly the 60-bit fixnum boundary. -/
theorem tagged_small_add_fast (a b : BitVec 60) :
    (addFlags (taggedSmall a) (b ++ 0#4)).v = false ↔
      smallMin ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt ≤ smallMax := by
  simp only [addFlags, awcFlags, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero,
    decide_eq_false_iff_not, not_ne_iff, Int.natCast_zero, Int.add_zero]
  change ((taggedSmall a + (b ++ 0#4)).toInt = (taggedSmall a).toInt + (b ++ 0#4).toInt) ↔ _
  rw [signed64_sum_exact, tagged_small_signed, BitVec.toInt_append_zero]
  unfold smallMin smallMax
  omega


/-- The tagged subtraction has the same signed 60-bit boundary as addition. -/
theorem tagged_small_sub_fast (a b : BitVec 60) :
    (subFlags (taggedSmall a) (b ++ 0#4)).v = false ↔
      smallMin ≤ a.toInt - b.toInt ∧ a.toInt - b.toInt ≤ smallMax := by
  rw [subFlags_v, decide_eq_false_iff_not, not_ne_iff]
  have hd : ∀ x y : BitVec 64, (x - y).toInt = x.toInt - y.toInt ↔
      -(2 ^ 63 : Int) ≤ x.toInt - y.toInt ∧ x.toInt - y.toInt < 2 ^ 63 := by
    intro x y
    constructor
    · intro h
      rw [← h]
      exact ⟨BitVec.le_toInt (x - y), BitVec.toInt_lt⟩
    · rintro ⟨hlo, hhi⟩
      rw [BitVec.toInt_sub]
      exact Int.bmod_eq_of_le hlo hhi
  rw [hd, tagged_small_signed, BitVec.toInt_append_zero]
  unfold smallMin smallMax
  omega

/-- The selector's zero and minus-one guards leave a quotient that
fits in the payload. Dividing by one is the identity. -/
theorem fixnum_div_fast {x y : Int} (hx : smallMin ≤ x ∧ x ≤ smallMax)
    (hy0 : y ≠ 0) (hyNeg : y ≠ -1) :
    smallMin ≤ x.tdiv y ∧ x.tdiv y ≤ smallMax := by
  by_cases hy : y = 1
  · subst y
    simpa using hx
  have hyAbs : 2 ≤ y.natAbs := by omega
  have hxAbs : x.natAbs ≤ 2 ^ 59 := by
    unfold smallMin smallMax at hx
    omega
  have hq : (x.tdiv y).natAbs < 2 ^ 59 := by
    rw [Int.natAbs_tdiv]
    change x.natAbs / y.natAbs < 2 ^ 59
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < y.natAbs)).mpr
    have hmul := Nat.mul_le_mul_left (2 ^ 59) hyAbs
    omega
  unfold smallMin smallMax
  omega

/-- Remainder needs the zero guard only. The result's magnitude is strictly
less than the nonzero divisor's magnitude. -/
theorem fixnum_rem_fast {x y : Int} (hy : smallMin ≤ y ∧ y ≤ smallMax) (hy0 : y ≠ 0) :
    smallMin ≤ x.tmod y ∧ x.tmod y ≤ smallMax := by
  have hr : (x.tmod y).natAbs < y.natAbs := by
    rw [Int.natAbs_tmod]
    exact Nat.mod_lt _ (by omega)
  unfold smallMin smallMax at hy ⊢
  omega


/-- The shift-and-compare guard used after truncation recognizes exactly the
signed values representable by a 60-bit payload. -/
theorem fixnum_sign_check (word : BitVec 64) :
    (word <<< 4).sshiftRight 4 = word ↔ smallMin ≤ word.toInt ∧ word.toInt ≤ smallMax := by
  unfold smallMin smallMax
  constructor
  · intro h
    have hlo := BitVec.le_toInt (word <<< 4)
    have hhi := BitVec.toInt_lt (x := word <<< 4)
    have he := congrArg BitVec.toInt h
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow] at he
    omega
  · rintro ⟨hlo, hhi⟩
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow,
      BitVec.toInt_shiftLeft_eq_toInt_shiftLeft_bmod, Int.shiftLeft_eq]
    change (word.toInt * 16).bmod (2 ^ 64) / 16 = word.toInt
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
    omega

/-- In the portable conversion range the sign guard returns the same answer
as comparing the mathematical truncation with the fixnum limits. -/
theorem float_trunc_small_guard (bits : BitVec 64) (h : F64.truncInRange bits) :
    let word := F64.truncWord bits
    (word <<< 4).sshiftRight 4 = word ↔ smallMin ≤ F64.trunc bits ∧ F64.trunc bits ≤ smallMax := by
  dsimp only
  have hw : (F64.truncWord bits).toInt = F64.trunc bits :=
    BitVec.toInt_ofInt_eq_self (by decide) h.2.1 h.2.2
  rw [fixnum_sign_check, hw]

end BeamcProofs.Sim.SsaToMach
