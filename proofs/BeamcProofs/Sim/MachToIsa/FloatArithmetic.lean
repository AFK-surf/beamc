/- Scalar binary64 with finite operands and the default FP control state.
The arithmetic is exact over rationals until the IEEE round-to-nearest,
ties-to-even step. The model retains signed zero and permits subnormals
and overflow to infinity. Division by zero and negative square roots
take a separate exceptional path. -/
import BeamcProofs.Sim.MachToIsa.F64
import BeamcCore.Encode.Types

namespace BeamcProofs.Sim.F64

open beamc_core

def decoded (bits : BitVec 64) : Rat :=
  let e := exponent bits
  let m := if e = 0 then fraction bits else 2 ^ 52 + fraction bits
  let k := max e 1
  let q := if k < 1075 then mkRat m (2 ^ (1075 - k)) else Rat.ofInt (m * 2 ^ (k - 1075))
  if bits.msb then -q else q

def units (num den : Nat) (exp : Int) : Nat × Nat :=
  if 0 ≤ exp then (num, den * 2 ^ exp.toNat) else (num * 2 ^ exp.natAbs, den)

/-- Floor of the base-2 logarithm of the positive ratio. The difference of
the integer logarithms is either exact or one higher. -/
def floorExp (num den : Nat) : Int :=
  let trial := (num.log2 : Int) - den.log2
  let (n, d) := units num den trial
  if n < d then trial - 1 else trial

def roundQuot (n d : Nat) : Nat :=
  let q := n / d
  let twice := 2 * (n % d)
  if d < twice ∨ (d = twice ∧ q % 2 = 1) then q + 1 else q

private def packRounded (sign : Nat) (exp : Int) (m : Nat) : BitVec 64 :=
  if m < 2 ^ 52 then BitVec.ofNat 64 (sign + m)
  else
    let e := max (-1022) exp + if m = 2 ^ 53 then 1 else 0
    if 1024 ≤ e then BitVec.ofNat 64 (sign + 2047 * 2 ^ 52)
    else BitVec.ofNat 64 (sign + (e + 1023).toNat * 2 ^ 52 + m % 2 ^ 52)

def rounded (value : Rat) (negativeZero : Bool) : BitVec 64 :=
  let sign := if value.num < 0 ∨ (value.num = 0 ∧ negativeZero) then 2 ^ 63 else 0
  if value.num = 0 then BitVec.ofNat 64 sign
  else
    let e := floorExp value.num.natAbs value.den
    let (n, d) := units value.num.natAbs value.den (max (-1074) (e - 52))
    packRounded sign e (roundQuot n d)

def binEnabled (op : mach.FloatBin) (a b : BitVec 64) : Prop :=
  finite a ∧ finite b ∧ match op with
    | .Div => decoded b ≠ 0
    | _ => True

def binWord (op : mach.FloatBin) (a b : BitVec 64) : BitVec 64 :=
  let x := decoded a
  let y := decoded b
  match op with
  | .Add => rounded (x + y) (x == 0 && y == 0 && a.msb && b.msb)
  | .Sub => rounded (x - y) (x == 0 && y == 0 && a.msb && !b.msb)
  | .Mul => rounded (x * y) (a.msb != b.msb)
  | .Div => rounded (x / y) (a.msb != b.msb)

theorem binWord_add_comm (a b : BitVec 64) :
    binWord .Add a b = binWord .Add b a := by
  simp only [binWord]
  rw [add_comm (decoded a)]
  congr 1
  grind

theorem binWord_mul_comm (a b : BitVec 64) :
    binWord .Mul a b = binWord .Mul b a := by
  simp only [binWord]
  rw [mul_comm (decoded a)]
  congr 1
  exact bne_comm

def sqrtEnabled (bits : BitVec 64) : Prop :=
  finite bits ∧ 0 ≤ decoded bits

/-- The integer square root of the scaled ratio gives the lower neighbor.
Compare the square of the midpoint with the exact ratio to round once. -/
def sqrtWord (bits : BitVec 64) : BitVec 64 :=
  let value := decoded bits
  if value.num = 0 then bits
  else
    let e := floorExp value.num.natAbs value.den / 2
    let (n, d) := units value.num.natAbs value.den (2 * max (-1074) (e - 52))
    let m := Nat.sqrt (n / d)
    let mid := (2 * m + 1) ^ 2 * d
    let out := if mid < 4 * n ∨ (mid = 4 * n ∧ m % 2 = 1) then m + 1 else m
    packRounded 0 e out

theorem finite_sqrt_examples :
    sqrtWord 0x8000000000000000 = 0x8000000000000000 ∧
    sqrtWord 0x4030000000000000 = 0x4010000000000000 ∧
    sqrtWord 0x4000000000000000 = 0x3FF6A09E667F3BCD := by decide +kernel

theorem finite_binary_examples :
    binWord .Add 0x3FF8000000000000 0x4010000000000000 = 0x4016000000000000 ∧
    binWord .Div 0x3FF0000000000000 0x4024000000000000 = 0x3FB999999999999A ∧
    binWord .Mul 0x0010000000000000 0x3FE0000000000000 = 0x0008000000000000 ∧
    binWord .Mul 0x7FEFFFFFFFFFFFFF 0x4000000000000000 = 0x7FF0000000000000 := by decide +kernel

end BeamcProofs.Sim.F64
