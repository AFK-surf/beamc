/- The signed high product compared to the sign extension of the low half. -/
import Mathlib.Data.BitVec

namespace BeamcProofs.Sim

def signedHigh64 (a b : BitVec 64) : BitVec 64 :=
  BitVec.ofInt 64 (a.toInt * b.toInt / 2 ^ 64)

def mulOverflow64 (a b : BitVec 64) : Bool :=
  decide ((a * b).toInt ≠ a.toInt * b.toInt)

theorem signed_high_eq_sign_iff (a b : BitVec 64) :
    signedHigh64 a b = (a * b).sshiftRight 63 ↔ (a * b).toInt = a.toInt * b.toInt := by
  let p : Int := a.toInt * b.toInt
  have hbound : - (2 ^ 126 : Int) ≤ p ∧ p ≤ 2 ^ 126 :=
    ⟨BitVec.le_toInt_mul_toInt, BitVec.toInt_mul_toInt_le⟩
  have hlow : (a * b).toInt = p.bmod (2 ^ 64) := BitVec.toInt_mul a b
  have hhiVal : (BitVec.ofInt 64 (p / 2 ^ 64)).toInt = p / 2 ^ 64 := by
    obtain ⟨hl, hh⟩ := hbound
    exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  change _ = _ ↔ (a * b).toInt = p
  rw [← BitVec.toInt_inj, signedHigh64, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  change (BitVec.ofInt 64 (p / 2 ^ 64)).toInt = _ ↔ _
  rw [hhiVal]
  change p / 2 ^ 64 = (a * b).toInt / 2 ^ 63 ↔ (a * b).toInt = p
  have hlo := BitVec.le_toInt (a * b)
  have hhi := BitVec.toInt_lt (x := a * b)
  change - (2 ^ 63 : Int) ≤ (a * b).toInt at hlo
  change (a * b).toInt < (2 ^ 63 : Int) at hhi
  rw [Int.bmod_def] at hlow
  split_ifs at hlow <;> omega

end BeamcProofs.Sim
