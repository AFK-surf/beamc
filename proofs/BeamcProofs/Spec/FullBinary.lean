import BeamcProofs.Spec.FullValue

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Spec

inductive Endian where
  | big
  | little
  deriving Repr, DecidableEq

namespace BitSlice

def unsigned (slice : BitSlice) : Nat :=
  slice.bits.foldl (fun acc bit => 2 * acc + bit.toNat) 0

/-- Little-endian fields consume complete octets from least to most significant,
followed by any partial most-significant octet. -/
def littleUnsigned : Nat → List Bool → Nat
  | 0, _ => 0
  | n + 1, bits =>
    (BitSlice.mk (bits.take 8)).unsigned + 256 * littleUnsigned n (bits.drop 8)

def integer (slice : BitSlice) (endian : Endian) (signed : Bool) : Int :=
  let raw : Nat := match endian with
    | .big => slice.unsigned
    | .little => littleUnsigned ((slice.bits.length + 7) / 8) slice.bits
  if signed && slice.bits.length > 0 && raw.testBit (slice.bits.length - 1)
  then (raw : Int) - (2 : Int) ^ slice.bits.length
  else raw

def encodeInteger (endian : Endian) (width : Nat) (value : Int) : BitSlice :=
  let raw := (value % (2 : Int) ^ width).toNat
  ⟨(List.range width).map fun i =>
    let bit := match endian with
      | .big => width - 1 - i
      | .little => (i / 8) * 8 + min 8 (width - (i / 8) * 8) - 1 - i % 8
    raw.testBit bit⟩

end BitSlice

/-- Dynamic bit widths are small integers in the range of the word-sized
segment arithmetic. Unit zero has the same meaning as unit one. -/
def segmentWidth (size : FullVal) (unit : Nat) : Option Nat :=
  match size with
  | .int n =>
    let width := n.toNat * max 1 unit
    if 0 ≤ n ∧ n ≤ fixMax ∧ width < 2 ^ 64 then some width else none
  | _ => none

namespace BinaryFloat

private def roundScale (n : Nat) (shift : Int) : Nat :=
  if shift ≥ 0 then n * 2 ^ shift.toNat
  else
    let divisor := 2 ^ (-shift).toNat
    let q := n / divisor
    let twiceRemainder := 2 * (n % divisor)
    if twiceRemainder > divisor || (twiceRemainder == divisor && q % 2 == 1) then q + 1
    else q

/-- Encode a finite magnitude in IEEE binary format using round-to-nearest,
ties-to-even, including subnormal results. -/
private def finite (fractionBits exponentBits sign significand : Nat) (scale : Int) : Nat :=
  let bias : Int := (2 ^ (exponentBits - 1) - 1 : Nat)
  let signWord := sign * 2 ^ (fractionBits + exponentBits)
  let leading := 2 ^ fractionBits
  let e : Int := (Nat.log2 significand : Int) + scale
  if significand = 0 then signWord
  else if e < 1 - bias then
    signWord + roundScale significand (scale - (1 - bias) + fractionBits)
  else
    let rounded := roundScale significand (scale - e + fractionBits)
    let carry := leading * 2 ≤ rounded
    let exponent := e + bias + (if carry then 1 else 0)
    if exponent > 2 * bias then signWord + (2 ^ exponentBits - 1) * leading
    else signWord + exponent.toNat * leading + ((if carry then rounded / 2 else rounded) - leading)

private def exponent64 (bits : Nat) : Nat := (bits / 2 ^ 52) % 2048
private def exponent32 (bits : Nat) : Nat := (bits / 2 ^ 23) % 256

private def narrow32 (bits : Nat) : Nat :=
  let sign := bits / 2 ^ 63
  let exponent := exponent64 bits
  let fraction := bits % 2 ^ 52
  if exponent = 2047 then
    sign * 2 ^ 31 + 255 * 2 ^ 23 +
      (if fraction = 0 then 0 else (fraction / 2 ^ 29) ||| (2 ^ 22))
  else
    let significand := if exponent = 0 then fraction else 2 ^ 52 + fraction
    finite 23 8 sign significand ((max 1 exponent : Nat) - (1075 : Int))

/-- The half-precision encoding follows OTP's truncation of the single-precision
significand, including its canonical quiet NaN. -/
private def narrow16 (bits : Nat) : Nat :=
  let sign := (bits / 2 ^ 31) * 2 ^ 15
  let exponent := exponent32 bits
  let fraction := bits % 2 ^ 23
  let e : Int := (exponent : Int) - 112
  if exponent = 255 then sign + 0x7C00 + (if fraction = 0 then 0 else 0x200)
  else if e ≥ 31 then sign + 0x7C00
  else if e < -10 then sign
  else if e ≤ 0 then sign + (2 ^ 23 + fraction) / 2 ^ (14 - e).toNat
  else sign + e.toNat * 1024 + fraction / 2 ^ 13

private def roundedInteger (value : Nat) : Nat :=
  let shift := Nat.log2 value + 1 - 53
  roundScale value (-(shift : Int)) * 2 ^ shift

private def limbs (value : Nat) : Nat → List Nat
  | 0 => []
  | fuel + 1 => value % 2 ^ 64 :: limbs (value / 2 ^ 64) fuel

/-- Integer-to-float conversion rounds each machine limb and each addition in
the high-to-low loop, as the runtime does for bignums. -/
private def fromInt (value : Int) : Option Nat :=
  let magnitude := value.natAbs
  if magnitude ≥ 2 ^ 1024 then none
  else
    let words := limbs magnitude (Nat.log2 magnitude / 64 + 1)
    let rounded := words.foldr (fun limb acc => roundedInteger (acc * 2 ^ 64 + roundedInteger limb)) 0
    let bits := finite 52 11 (if value < 0 then 1 else 0) rounded 0
    if exponent64 bits = 2047 then none else some bits

def encode (width : Nat) (endian : Endian) (value : FullVal) : Option BitSlice := do
  let bits ← match value with
    | .floatBits bits => some bits.toNat
    | .int n => fromInt n
    | _ => none
  let encoded ← match width with
    | 64 => some bits
    | 32 =>
      let narrow := narrow32 bits
      if exponent64 bits ≠ 2047 ∧ exponent32 narrow = 255 then none else some narrow
    | 16 => some (narrow16 (narrow32 bits))
    | _ => none
  return BitSlice.encodeInteger endian width encoded

end BinaryFloat

inductive SegmentSize where
  | fixedBits (width : Nat)
  | defaultSize (unit : Nat)
  | fromOperand (unit : Nat)
  | wholeFromOperand (unit : Nat)
  deriving Repr

private def SegmentSize.resolve (allAtom : Nat) (size : SegmentSize) (rest : List FullVal) :
    Option (Option Nat × List FullVal) :=
  match size, rest with
  | .fixedBits width, _ => some (some width, rest)
  | .defaultSize _, _ => some (none, rest)
  | .fromOperand unit, value :: tail =>
    match value with
    | .atom atom => if atom = allAtom || atom = atomUndefined then some (none, tail) else none
    | _ => (segmentWidth value unit).map fun width => (some width, tail)
  | .wholeFromOperand _, _ :: tail => some (none, tail)
  | .fromOperand _, [] | .wholeFromOperand _, [] => none

private def SegmentSize.unit : SegmentSize → Nat
  | .fixedBits _ => 1
  | .defaultSize unit | .fromOperand unit | .wholeFromOperand unit => max 1 unit

inductive BinSegment where
  | integer (size : SegmentSize) (endian : Endian)
  | bits (size : SegmentSize)
  | float (size : SegmentSize) (endian : Endian)
  | string (bytes : List UInt8)
  | utf8
  | utf16 (endian : Endian)
  | utf32 (endian : Endian)
  deriving Repr

private def codepoint : FullVal → Option Nat
  | .int n =>
    if 0 ≤ n ∧ n ≤ 0x10FFFF ∧ (n < 0xD800 ∨ 0xDFFF < n) then some n.toNat else none
  | _ => none

/-- One descriptor reads its value and, when specified, a separate width operand.
String descriptors carry their bytes inline. Append and private append consume
a size operand but use the whole bitstring regardless of that operand's value. -/
def BinSegment.emit (allAtom : Nat) :
    BinSegment → List FullVal → Option (BitSlice × List FullVal)
  | .string bytes, args => some (BitSlice.ofBytes bytes, args)
  | .integer size endian, .int n :: args => do
    let (width, rest) ← size.resolve allAtom args
    let width := width.getD 8
    if (width + 7) / 8 > 2 ^ 30 then none
    else some (BitSlice.encodeInteger endian width n, rest)
  | .float size endian, value :: args => do
    let (width, rest) ← size.resolve allAtom args
    let bits ← BinaryFloat.encode (width.getD 64) endian value
    return (bits, rest)
  | .bits size, .bitstring slice :: args => do
    let (width, rest) ← size.resolve allAtom args
    match width with
    | some w => (slice.extract 0 w).map (·, rest)
    | none => if slice.bits.length % size.unit = 0 then some (slice, rest) else none
  | .utf8, value :: rest => do
    let cp ← codepoint value
    return (BitSlice.ofBytes (String.utf8EncodeCharFast (Char.ofNat cp)), rest)
  | .utf16 endian, value :: rest => do
    let cp ← codepoint value
    if cp < 0x10000 then some (BitSlice.encodeInteger endian 16 cp, rest)
    else
      let u := cp - 0x10000
      let hi := BitSlice.encodeInteger endian 16 (0xD800 + u / 1024 : Nat)
      let lo := BitSlice.encodeInteger endian 16 (0xDC00 + u % 1024 : Nat)
      some (⟨hi.bits ++ lo.bits⟩, rest)
  | .utf32 endian, value :: rest => do
    let cp ← codepoint value
    return (BitSlice.encodeInteger endian 32 cp, rest)
  | _, _ => none

def BinSegment.build (allAtom : Nat) : List BinSegment → List FullVal → Option (List Bool)
  | [], [] => some []
  | [], _ :: _ => none
  | segment :: segments, args => do
    let (part, args) ← segment.emit allAtom args
    let rest ← BinSegment.build allAtom segments args
    return part.bits ++ rest

end BeamcProofs.Spec
