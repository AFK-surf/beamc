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

/-- Round a binary64 value to binary16 once, to nearest with ties to even.
Overflow yields infinity without failing. OTP 29.1.2 `FP16_FROM_FP64`
(`erts/emulator/beam/erl_bits.c:45`, a `_Float16` cast or the fallback
`f64_to_f16` at `erl_bits.c:431`) performs this single rounding. -/
private def narrow16 (bits : Nat) : Nat :=
  let sign := bits / 2 ^ 63
  let exponent := exponent64 bits
  let fraction := bits % 2 ^ 52
  let significand := if exponent = 0 then fraction else 2 ^ 52 + fraction
  finite 10 5 sign significand ((max 1 exponent : Nat) - (1075 : Int))

/-- Store a double in a float segment of the given width. -/
private def ofDouble (width bits : Nat) : Option Nat :=
  match width with
  | 64 => some bits
  | 32 => some (narrow32 bits)
  | 16 => some (narrow16 bits)
  | _ => none

/-- OTP 29.1.2 `erts_bs_put_float` (`erts/emulator/beam/erl_bits.c:1341`).
A float term supplies its double. A small integer converts with one C cast
to the segment's format: `(double)` for 64 bits, `(float)` for 32 bits and
an exact `(double)` before the binary16 conversion. A bignum converts with
`big_to_double` (`erl_bits.c` via `big.c:2412`), one rounding of the exact
integer that fails when the magnitude reaches 2^1024; the 32- and 16-bit
segments then narrow that double. Narrowing to binary32 or binary16 rounds
to nearest and overflows to infinity without failing: the `ERTS_FP_ERROR`
checks after the 32-bit narrowing have an empty action, and the 16-bit path
checks only the double. Only a failed `big_to_double` or a non-number fails. -/
private def encodeBits (width : Nat) (value : FullVal) : Option Nat :=
  match value with
  | .floatBits bits => ofDouble width bits.toNat
  | .int n =>
    let sign := if n < 0 then 1 else 0
    if fixMin ≤ n ∧ n ≤ fixMax then
      match width with
      | 32 => some (finite 23 8 sign n.natAbs 0)
      | _ => ofDouble width (finite 52 11 sign n.natAbs 0)
    else
      let bits := finite 52 11 sign n.natAbs 0
      if exponent64 bits = 2047 then none else ofDouble width bits
  | _ => none

def encode (width : Nat) (endian : Endian) (value : FullVal) : Option BitSlice := do
  let encoded ← encodeBits width value
  return BitSlice.encodeInteger endian width encoded

private theorem ofDouble_rejects {width : Nat} (not16 : width ≠ 16) (not32 : width ≠ 32)
    (not64 : width ≠ 64) (bits : Nat) : ofDouble width bits = none := by
  unfold ofDouble
  split
  · contradiction
  · contradiction
  · contradiction
  · rfl

/-- Float segments exist only at 16, 32 and 64 bits. -/
theorem encode_rejects_width {width : Nat} (endian : Endian) (value : FullVal)
    (not16 : width ≠ 16) (not32 : width ≠ 32) (not64 : width ≠ 64) :
    encode width endian value = none := by
  have rejected : encodeBits width value = none := by
    unfold encodeBits
    cases value with
    | floatBits bits => exact ofDouble_rejects not16 not32 not64 _
    | int n =>
      dsimp only
      repeat (first | rfl | contradiction | exact ofDouble_rejects not16 not32 not64 _ | split)
    | _ => rfl
  simp [encode, rejected]

-- OTP 29.1.2 values of `<<X:W/float>>`, measured with compiled code.
#guard encode 64 .big (.int ((2 ^ 53 + 1) * 2 ^ 64 + 1)) ==
  some (BitSlice.encodeInteger .big 64 0x4740000000000001)
#guard encode 32 .big (.int (2 ^ 54 + 2 ^ 30 + 1)) ==
  some (BitSlice.encodeInteger .big 32 0x5A800001)
#guard encode 32 .big (.floatBits 0x7E37E43C8800759C) ==
  some (BitSlice.encodeInteger .big 32 0x7F800000)
#guard encode 32 .big (.int (2 ^ 200)) == some (BitSlice.encodeInteger .big 32 0x7F800000)
#guard encode 16 .big (.floatBits 0x3FF0030000000000) ==
  some (BitSlice.encodeInteger .big 16 0x3C01)
#guard encode 16 .big (.floatBits 0x40EFFE0000000000) ==
  some (BitSlice.encodeInteger .big 16 0x7C00)
#guard encode 16 .big (.int 70000) == some (BitSlice.encodeInteger .big 16 0x7C00)
#guard encode 64 .big (.int (2 ^ 1024)) == none
#guard encode 64 .big (.atom 0) == none
-- A bignum reaches a 32-bit segment through `big_to_double`, so it rounds twice.
#guard encode 32 .big (.int (2 ^ 64 + 2 ^ 40 + 1)) == some (BitSlice.encodeInteger .big 32 0x5F800000)

end BinaryFloat

inductive SegmentSize where
  | fixedBits (width : Nat)
  | defaultSize (unit : Nat)
  | fromOperand (unit : Nat)
  | wholeFromOperand (unit : Nat)
  deriving Repr

/-- OTP 29.1.2 `bs_create_bin` size phase (`erts/emulator/beam/emu/bs_instrs.tab:417`):
a size operand must be a nonnegative small integer whose product with the
unit stays below 2^63. A literal `all` is resolved by the loader
(`BSC_BINARY_ALL`) and lowered to `wholeFromOperand`; an `all` or any other
atom held in a register at run time is a `badarg`. -/
def createWidth (size : FullVal) (unit : Nat) : Option Nat :=
  match size with
  | .int n =>
    let width := n.toNat * max 1 unit
    if 0 ≤ n ∧ n ≤ fixMax ∧ width < 2 ^ 63 then some width else none
  | _ => none

/-- The exception class of a failed size: `system_limit` for a positive
bignum or a product of at least 2^63 bits, `badarg` otherwise
(`bs_instrs.tab:417–440`). -/
def createWidthLimited (size : FullVal) (unit : Nat) : Bool :=
  match size with
  | .int n => 0 ≤ n ∧ (fixMax < n ∨ 2 ^ 63 ≤ n.toNat * max 1 unit)
  | _ => false

private def SegmentSize.resolve (_allAtom : Nat) (size : SegmentSize) (rest : List FullVal) :
    Option (Option Nat × List FullVal) :=
  match size, rest with
  | .fixedBits width, _ => some (some width, rest)
  | .defaultSize _, _ => some (none, rest)
  | .fromOperand unit, value :: tail => (createWidth value unit).map fun width => (some width, tail)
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
    return (BitSlice.encodeInteger endian (width.getD 8) n, rest)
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

/-- Operands a segment consumes, and the unit of a size read from an operand. -/
private def BinSegment.shape : BinSegment → Nat × Option Nat
  | .string _ => (0, none)
  | .integer (.fromOperand unit) _ | .bits (.fromOperand unit) | .float (.fromOperand unit) _ =>
    (2, some unit)
  | .integer (.wholeFromOperand _) _ | .bits (.wholeFromOperand _) | .float (.wholeFromOperand _) _ =>
    (2, none)
  | _ => (1, none)

/-- Whether a failed construction raises `system_limit`: OTP computes every
segment size before it writes any value, and the first failing size decides
the exception (`bs_instrs.tab:375–470`). Every other failure is `badarg`. -/
def BinSegment.systemLimit : List BinSegment → List FullVal → Bool
  | [], _ => false
  | segment :: segments, args =>
    let (arity, unit) := segment.shape
    match unit, args.drop (arity - 1) with
    | some unit, size :: _ =>
      if (createWidth size unit).isSome then BinSegment.systemLimit segments (args.drop arity)
      else createWidthLimited size unit
    | _, _ => BinSegment.systemLimit segments (args.drop arity)

def BinSegment.build (allAtom : Nat) : List BinSegment → List FullVal → Option (List Bool)
  | [], [] => some []
  | [], _ :: _ => none
  | segment :: segments, args => do
    let (part, args) ← segment.emit allAtom args
    let rest ← BinSegment.build allAtom segments args
    return part.bits ++ rest

end BeamcProofs.Spec
