/- Binary64 integer conversions for the default floating-point control state. -/
import BeamcProofs.Sim.MachToIsa.Memory

namespace BeamcProofs.Sim.F64

def exponent (bits : BitVec 64) : Nat := (bits.extractLsb' 52 11).toNat

def fraction (bits : BitVec 64) : Nat := (bits.extractLsb' 0 52).toNat

def finite (bits : BitVec 64) : Prop := exponent bits < 2047

/-- Round an integral significand down to the chosen number of bits using
round-to-nearest, ties-to-even. -/
def roundRight (m : Nat) (shift : Nat) : Nat :=
  let scale := 2 ^ shift
  let q := m / scale
  let r := m % scale
  if scale < 2 * r ∨ (scale = 2 * r ∧ q % 2 = 1) then q + 1 else q

/-- Conversion from a signed 64-bit integer with the default rounding mode. -/
def ofSigned (word : BitVec 64) : BitVec 64 :=
  let magnitude := word.toInt.natAbs
  if magnitude = 0 then 0
  else
    let e := magnitude.log2
    let m := if e ≤ 52 then magnitude * 2 ^ (52 - e) else roundRight magnitude (e - 52)
    let carry := if m = 2 ^ 53 then 1 else 0
    let sign := if word.msb then 2 ^ 63 else 0
    BitVec.ofNat 64 (sign + (e + carry + 1023) * 2 ^ 52 + m % 2 ^ 52)

/-- Integer part of a finite binary64 number. Subnormals and signed zeros
both truncate to zero. A negative finite value is truncated toward zero. -/
def trunc (bits : BitVec 64) : Int :=
  let e := exponent bits
  let m := if e = 0 then fraction bits else 2 ^ 52 + fraction bits
  let magnitude := if e < 1075 then m / 2 ^ (1075 - e) else m * 2 ^ (e - 1075)
  if bits.msb then -(magnitude : Int) else (magnitude : Int)

/-- `bits` as the fraction `scaled / 2 ^ scaleBits`, sign included: the exact value of a finite normal double.
A subnormal is halved (its scale is `2 ^ 1074`), which keeps its sign and leaves it strictly between -1/2 and
1/2, so `floor`, `ceil` and `round` do not see the difference. -/
def scaleBits (bits : BitVec 64) : Nat := 1075 - exponent bits

def scaled (bits : BitVec 64) : Int :=
  let e := exponent bits
  let m := if e = 0 then fraction bits else 2 ^ 52 + fraction bits
  let m := if e < 1075 then m else m * 2 ^ (e - 1075)
  if bits.msb then -(m : Int) else (m : Int)

/-- The greatest integer not above a finite double, computed exactly. -/
def floor (bits : BitVec 64) : Int := (scaled bits).fdiv (2 ^ scaleBits bits)

/-- The least integer not below a finite double, computed exactly. -/
def ceil (bits : BitVec 64) : Int := -((-scaled bits).fdiv (2 ^ scaleBits bits))

/-- The integer nearest to a finite double, a half away from zero (C `round`), computed exactly. -/
def round (bits : BitVec 64) : Int :=
  let magnitude := (2 * (scaled bits).natAbs + 2 ^ scaleBits bits) / 2 ^ (scaleBits bits + 1)
  if bits.msb then -(magnitude : Int) else (magnitude : Int)

/-- 2.5, -2.5, 0.49999999999999994, -0.0, the least positive double and its negation, 2^53. -/
theorem rounding_examples :
    (floor 0x4004000000000000, ceil 0x4004000000000000, round 0x4004000000000000) = (2, 3, 3) ∧
    (floor 0xC004000000000000, ceil 0xC004000000000000, round 0xC004000000000000) = (-3, -2, -3) ∧
    (floor 0x3FDFFFFFFFFFFFFF, ceil 0x3FDFFFFFFFFFFFFF, round 0x3FDFFFFFFFFFFFFF) = (0, 1, 0) ∧
    (floor 0x8000000000000000, ceil 0x8000000000000000, round 0x8000000000000000) = (0, 0, 0) ∧
    (floor 1, ceil 1, round 1) = (0, 1, 0) ∧
    (floor 0x8000000000000001, ceil 0x8000000000000001, round 0x8000000000000001) = (-1, 0, 0) ∧
    (floor 0x4340000000000000, ceil 0x4340000000000000, round 0x4340000000000000) =
      (2 ^ 53, 2 ^ 53, 2 ^ 53) := by decide +kernel

def truncInRange (bits : BitVec 64) : Prop :=
  finite bits ∧ -(2 ^ 63 : Int) ≤ trunc bits ∧ trunc bits < (2 ^ 63 : Int)

/-- Architectural return word for the portable, finite truncation path. -/
def truncWord (bits : BitVec 64) : BitVec 64 := BitVec.ofInt 64 (trunc bits)

theorem ofSigned_ties :
    ofSigned 9007199254740993 = 0x4340000000000000 ∧
    ofSigned 9007199254740995 = 0x4340000000000002 := by decide

theorem trunc_signed_examples :
    truncWord 0xC045C00000000000 = -43 ∧ truncWord 0x4045C00000000000 = 43 := by decide

end BeamcProofs.Sim.F64
