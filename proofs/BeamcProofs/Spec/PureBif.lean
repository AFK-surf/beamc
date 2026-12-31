import BeamcProofs.Spec.EventTrace
import BeamcProofs.Spec.FullValue
import BeamcProofs.Sim.MachToIsa.FloatArithmetic
import BeamcCore.Opt.Types

/-! # The pure-BIF table

The MFAs whose call is not an observable event at any layer (lead's ruling 12-12): `pureBif`
names them, `inlineBifOutcome` is their meaning; `pureArith` names three more, `erlang:'+'/2`, `'-'/2` and
`'*'/2`, with `arithBifOutcome`, and `pureTyped` five, `erlang:map_size/1`, `is_map_key/2`, `round/1`,
`ceil/1` and `floor/1`, with `typedBifOutcome`. `Runtime.callBif` (`Spec/FullRuntime.lean`)
consults all three (`pureOutcome`) before the oracle: a call of such an MFA does not reach `invokeBif`, leaves
the world unchanged and emits no event, so source, FullSsa, MachEv and the native trace all treat
it as a value.

The set of `pureBif` is production's: `Opt/FullPassSound/Fold/PureBifTable.lean` proves `pureBif` equal to the
extracted `opt.fold.inline_bif_of` (`crates/beamc-core/src/opt/fold.rs`), the function `fold_one`
rewrites `CallBif` to `Prim Bif` with, so the two cannot drift. That the outcomes are OTP 29.1.2's
is a fixed model clause (`TCB-ORACLE`), checked by `scripts/specfuzz/inlinebif.sh`, and that
beamrt returns them by `inlinebif.sh --beamrt` (`scripts/refsem-check.sh bif`).

## Inline BIF outcomes

`inlineBifOutcome` is the reference outcome of every inline BIF (`ssa::InlineBif`) on its
argument list, success and error alike, as in OTP 29.1.2: the value it returns, or the exception
it raises. One function covers every intrinsic, and it is the table MFAs' meaning in
`Runtime.bifStep`.

Evidence: `scripts/specfuzz/inlinebif.sh` evaluates `inlineBifOutcome` on every OTP 29.1.2
answer of these BIFs in `SpecFuzz/corpus/bif_answers.txt` plus generated success and error edge
cases (`SpecFuzz/README.md`, "Inline-BIF outcomes") and compares each result with OTP's byte for
byte, failing on any mismatch, missing or unevaluated result. The values and exception classes
also follow OTP's source, cited below per case. Agreement outside those cases stays a trusted
clause.

- Every integer result goes through `intOutcome`: an integer term is returned, a larger one raises
  `system_limit`. That is the bignum size rule of `Spec.intFits`, shared with `+ - *`. By design this is not OTP
  29.1.2's answer in one case, `band` of two negative integers whose result is wider than the widest integer: OTP
  raises `badarith` or gives a malformed term, the outcome here and beamrt's is `system_limit`
  (`docs/OTP29_CONFORMANCE.md`, Integer size limit).
- `tuple_size`, `byte_size` and `bit_size` measure an object in memory, which is a fixnum
  (`sizeOutcome`).
- The exception of a wrong operand is OTP's: `badarith` for `div rem band bor bxor bnot bsl bsr`
  (`erl_arith.c`), `badarg` for `element tuple_size hd tl byte_size bit_size trunc` and for a
  non-number given to `math:sqrt`, `badarith` for a `math:sqrt` whose result is not a float
  (`erl_math.c` `math_call_1`).
- `bsl` / `bsr` are evaluated by `shiftOutcome`, which never forms `2 ^ |k|` for a shift past the
  size limit or past the operand's bit length (OTP gives `system_limit`, 0 or -1 there,
  `erl_arith.c` `erts_shift`); `shiftOutcome_eq` proves it equal to `erlangShiftLeft`.

The numeric helpers they share with `FullPrim` (`intFits`, `numberDouble`) live here too.
-/

namespace BeamcProofs.Spec

open BeamcCore.Opt

/-- `system_limit`, preassigned by the compiler ABI (`beamc_core::abi::ATOM_SYSTEM_LIMIT`). -/
def atomSystemLimit : Nat := 17

/-- OTP's bignum size limit: on a 64-bit emulator a bignum has at most `BIG_ARITY_MAX`
= 65,535 digits of 64 bits (`erl_term.h:466`). -/
def bigArityMax : Nat := 65535

/-- Whether an integer is a term: its magnitude fits in `bigArityMax` 64-bit digits. An
arithmetic result that does not fit raises `system_limit` (`erl_arith.c` `do_big`, e.g.
`:434-447`; `big.c:3360`, `:3453`). One rule for every integer result.

Irreducible: the bound is `2 ^ 4194240`, which definitional unfolding must never try to
evaluate; proofs use `intFits_of_lt` and friends. -/
def intFits (n : Int) : Bool := decide (n.natAbs < 2 ^ (64 * bigArityMax))

/-- The only way to open `intFits`: it states the bound without evaluating it. -/
theorem intFits_iff (n : Int) : intFits n = true ↔ n.natAbs < 2 ^ (64 * bigArityMax) :=
  decide_eq_true_iff

attribute [irreducible] intFits

/-- Integer to binary64 conversion as in OTP 29.1.2 `fconv`. Small integers use the C conversion `(double) signed_val`
(`erts/emulator/beam/emu/float_instrs.tab`, `fconv`), which rounds to nearest,
ties to even. Bignums use `big_to_double` (`erts/emulator/beam/big.c:2412`),
which rounds the exact integer once to nearest, ties to even, and fails when
the magnitude is at least 2^1024 or rounds up to 2^1024. A failure raises
`badarith`. -/
def integerFloatBits (value : Int) : Option UInt64 :=
  if fixMin ≤ value ∧ value ≤ fixMax then
    some (UInt64.ofNat (Sim.F64.ofSigned (BitVec.ofInt 64 value)).toNat)
  else
    let bits := Sim.F64.rounded (Rat.ofInt value) false
    if Sim.F64.exponent bits < 2047 then some (UInt64.ofNat bits.toNat) else none

/-- The double that a number operand of mixed arithmetic converts to. -/
def numberDouble : FullVal → Option (Option UInt64)
  | .floatBits bits => some (some bits)
  | .int value => some (integerFloatBits value)
  | _ => none

/-- Two's-complement arbitrary-precision bitwise AND on `Int` (Erlang `band`). -/
def intLand : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m &&& n)
  | .ofNat m, .negSucc n => .ofNat (Nat.ldiff m n)
  | .negSucc m, .ofNat n => .ofNat (Nat.ldiff n m)
  | .negSucc m, .negSucc n => .negSucc (m ||| n)

/-- Two's-complement arbitrary-precision bitwise OR on `Int` (Erlang `bor`). -/
def intLor : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ||| n)
  | .ofNat m, .negSucc n => .negSucc (Nat.ldiff n m)
  | .negSucc m, .ofNat n => .negSucc (Nat.ldiff m n)
  | .negSucc m, .negSucc n => .negSucc (m &&& n)

/-- Two's-complement arbitrary-precision bitwise XOR on `Int` (Erlang `bxor`). -/
def intXor : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ^^^ n)
  | .ofNat m, .negSucc n => .negSucc (m ^^^ n)
  | .negSucc m, .ofNat n => .negSucc (m ^^^ n)
  | .negSucc m, .negSucc n => .ofNat (m ^^^ n)

/-- Two's-complement bitwise NOT on `Int` (Erlang `bnot`). -/
def intBnot (x : Int) : Int := -x - 1

/-- The exception `error:Reason`. The stack trace is always `.nil`: stack traces are outside
what the reference semantics compares (the differentials drop them before comparing, SPEC-OTP
`STACKTRACE-NIL`), and every BIF oracle of the spec gives `.nil`. -/
def bifError (reason : Nat) : BifOutcome := .raised ⟨.error, .atom reason, .nil⟩

/-- An integer result: returned when it is an integer term, `system_limit` otherwise. -/
def intOutcome (n : Int) : BifOutcome :=
  if intFits n then .returned (.int n) else bifError atomSystemLimit

/-- The size of an object in memory. It is a fixnum for every object a 64-bit address space can
hold (2^59 elements or bits need 2^56 bytes or more), and production's fact transfer relies on
that (`facts.rs`: `TupleSize | ByteSize | BitSize` give `SmallInt { lo: 0, hi: FIX_MAX }`). A
larger size is not representable as a fixnum and raises `system_limit`; OTP never meets it. -/
def sizeOutcome (n : Nat) : BifOutcome :=
  if (n : Int) ≤ fixMax then intOutcome n else bifError atomSystemLimit

/-- `x bsl k` (`bsr` is `x bsl -k`). A left shift of a non-zero `x` by at least
`64 * bigArityMax` bits has a magnitude of at least `2 ^ (64 * bigArityMax)`, so it raises
`system_limit` without computing it. A right shift by more than the bit length of `x` gives 0 or
-1. Otherwise the power is taken in `Nat` (GMP in compiled code). -/
def shiftOutcome (x k : Int) : BifOutcome :=
  if x = 0 then .returned (.int 0)
  else if 0 ≤ k then
    if 64 * bigArityMax ≤ k.toNat then bifError atomSystemLimit
    else intOutcome (x * ((2 ^ k.toNat : Nat) : Int))
  else if x.natAbs.log2 < (-k).toNat then .returned (.int (if x < 0 then -1 else 0))
  else intOutcome (x.fdiv ((2 ^ (-k).toNat : Nat) : Int))

/-- An integer operation on two integers; any other operand raises `badarith`. -/
def intBinOutcome (f : Int → Int → BifOutcome) : List FullVal → BifOutcome
  | [.int x, .int y] => f x y
  | _ => bifError atomBadarith

/-- `element/2`: the `index`-th element (1-based) of a tuple. -/
def elementOutcome : List FullVal → BifOutcome
  | [.int index, .tuple elems] =>
    if 1 ≤ index then
      match elems[(index - 1).toNat]? with
      | some value => .returned value
      | none => bifError atomBadarg
    else bifError atomBadarg
  | _ => bifError atomBadarg

def tupleSizeOutcome : List FullVal → BifOutcome
  | [.tuple elems] => sizeOutcome elems.length
  | _ => bifError atomBadarg

def hdOutcome : List FullVal → BifOutcome
  | [.cons head _] => .returned head
  | _ => bifError atomBadarg

def tlOutcome : List FullVal → BifOutcome
  | [.cons _ tail] => .returned tail
  | _ => bifError atomBadarg

def byteSizeOutcome : List FullVal → BifOutcome
  | [.bitstring slice] => sizeOutcome ((slice.bits.length + 7) / 8)
  | _ => bifError atomBadarg

def bitSizeOutcome : List FullVal → BifOutcome
  | [.bitstring slice] => sizeOutcome slice.bits.length
  | _ => bifError atomBadarg

/-- The result of `math:sqrt` on a double: `badarith` unless it is a float (`erl_math.c`). -/
def sqrtOfDouble (bits : UInt64) : BifOutcome :=
  if Sim.F64.exponent (BitVec.ofNat 64 bits.toNat) < 2047 ∧
      0 ≤ Sim.F64.decoded (BitVec.ofNat 64 bits.toNat) then
    .returned (.floatBits (UInt64.ofNat (Sim.F64.sqrtWord (BitVec.ofNat 64 bits.toNat)).toNat))
  else bifError atomBadarith

/-- `math:sqrt/1`: a non-number is `badarg`, a bignum without a double `badarith`. -/
def sqrtOutcome : List FullVal → BifOutcome
  | [operand] =>
    match numberDouble operand with
    | some (some bits) => sqrtOfDouble bits
    | some none => bifError atomBadarith
    | none => bifError atomBadarg
  | _ => bifError atomBadarg

/-- `trunc/1` of a finite double: the exact integer part (`Sim.F64.trunc`, no rounding). -/
def truncOutcome : List FullVal → BifOutcome
  | [.int n] => intOutcome n
  | [.floatBits bits] =>
    if Sim.F64.exponent (BitVec.ofNat 64 bits.toNat) < 2047 then
      intOutcome (Sim.F64.trunc (BitVec.ofNat 64 bits.toNat))
    else bifError atomBadarg
  | _ => bifError atomBadarg

def bnotOutcome : List FullVal → BifOutcome
  | [.int x] => intOutcome (intBnot x)
  | _ => bifError atomBadarith

/-- The reference outcome of an inline BIF on its arguments. -/
def inlineBifOutcome (intrinsic : ssa.InlineBif) (arguments : List FullVal) : BifOutcome :=
  match intrinsic with
  | .Element => elementOutcome arguments
  | .TupleSize => tupleSizeOutcome arguments
  | .Hd => hdOutcome arguments
  | .Tl => tlOutcome arguments
  | .ByteSize => byteSizeOutcome arguments
  | .BitSize => bitSizeOutcome arguments
  | .MathSqrt => sqrtOutcome arguments
  | .Trunc => truncOutcome arguments
  | .Rem =>
    intBinOutcome (fun x y => if y = 0 then bifError atomBadarith else intOutcome (x.tmod y)) arguments
  | .Div =>
    intBinOutcome (fun x y => if y = 0 then bifError atomBadarith else intOutcome (x.tdiv y)) arguments
  | .Band => intBinOutcome (fun x y => intOutcome (intLand x y)) arguments
  | .Bor => intBinOutcome (fun x y => intOutcome (intLor x y)) arguments
  | .Bxor => intBinOutcome (fun x y => intOutcome (intXor x y)) arguments
  | .Bsl => intBinOutcome shiftOutcome arguments
  | .Bsr => intBinOutcome (fun x k => shiftOutcome x (-k)) arguments
  | .Bnot => bnotOutcome arguments


inductive I64Op where
  | add | sub | mul
  deriving Repr

def I64Op.eval : I64Op → Int → Int → Int
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- Binary operations on float registers. -/
inductive FloatOp where
  | add | sub | mul | div
  deriving Repr, DecidableEq

def FloatOp.bin : FloatOp → beamc_core.mach.FloatBin
  | .add => .Add
  | .sub => .Sub
  | .mul => .Mul
  | .div => .Div

/-- The float branch of mixed arithmetic: both operands convert to doubles. -/
def mixedFloat (op : FloatOp) (a b : FullVal) : Option FullVal :=
  match numberDouble a, numberDouble b with
  | some (some x), some (some y) =>
    let r := Sim.F64.binWord op.bin (BitVec.ofNat 64 x.toNat) (BitVec.ofNat 64 y.toNat)
    if Sim.F64.exponent r < 2047 then some (.floatBits (UInt64.ofNat r.toNat)) else none
  | _, _ => none

/-- OTP 29.1.2 `erts_mixed_plus`, `erts_mixed_minus` and `erts_mixed_times`
(`erts/emulator/beam/erl_arith.c:358` and following): two integers give an
integer; when either operand is a float, an integer operand converts as
`(double) signed_val` or `big_to_double` (failing with `badarith`), the
operation rounds to nearest even, and a non-finite result is `badarith`.
Any other operand is `badarith`. -/
def mixedArithmetic (op : FloatOp) (f : Int → Int → Int) : FullVal → FullVal → Option FullVal
  | .int a, .int b => some (.int (f a b))
  | a, b => mixedFloat op a b

/-- A successful float branch reads two numbers and writes a float. -/
theorem mixedFloat_some {op : FloatOp} {a b value : FullVal} (h : mixedFloat op a b = some value) :
    (∃ bits, value = .floatBits bits) ∧ (numberDouble a).isSome ∧ (numberDouble b).isSome := by
  unfold mixedFloat at h
  cases ha : numberDouble a with
  | none => simp [ha] at h
  | some x =>
    cases x with
    | none => simp [ha] at h
    | some x =>
      cases hb : numberDouble b with
      | none => simp [ha, hb] at h
      | some y =>
        cases y with
        | none => simp [ha, hb] at h
        | some y =>
          simp only [ha, hb] at h
          split at h
          · cases h
            exact ⟨⟨_, rfl⟩, rfl, rfl⟩
          · cases h

/-- The float operation that mixed arithmetic uses for an `I64Op`. -/
def I64Op.floatOp : I64Op → FloatOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul

/-- The result of `+ - *` from `mixedArithmetic`: an integer result that is not a term raises `system_limit`, no
result raises `badarith`. -/
def arithClass : Option FullVal → Except Exception FullVal
  | some (.int r) =>
    if intFits r then .ok (.int r) else .error ⟨.error, .atom atomSystemLimit, .nil⟩
  | some value => .ok value
  | none => .error ⟨.error, .atom atomBadarith, .nil⟩

/-! ### `+ - *`

`erlang:'+'/2`, `'-'/2` and `'*'/2`. The source decoder reads a `gc_bif` of one of them as the primitive
`.add` / `.sub` / `.mul` (`Frontend/DecodeInstructions.lean`), a value with no event, whatever its failure
label. The lifter does so only outside a `try` / `catch` and without a failure label, and otherwise emits
`CallBif` (`lift.rs`). So the call must be the same value: `arithBifOutcome`, on the functions
`Prim.eval` uses for the primitive. -/

/-- `erlang:'+'/2`, `'-'/2` and `'*'/2` are `op` on their two arguments. -/
def arithBifOutcome (op : I64Op) : List FullVal → BifOutcome
  | [a, b] =>
    match arithClass (mixedArithmetic op.floatOp op.eval a b) with
    | .ok value => .returned value
    | .error exception => .raised exception
  | _ => bifError atomBadarith

/-! ### `map_size`, `is_map_key`, `round`, `ceil`, `floor`

The lifter drops the failure edge of these calls when the operand's type is known (`lift.rs`
`bif_operand_type`), so a call on a map, or on a number, must be a value. They are not entries of the optimizer's
table. -/

inductive TypedBif where
  | mapSize | isMapKey | round | ceil | floor
  deriving DecidableEq, Repr

/-- `error:{badmap, Value}`. -/
def badmapError (value : FullVal) : BifOutcome := .raised ⟨.error, .tuple [.atom atomBadmap, value], .nil⟩

/-- `map_size/1`. The number of bindings is a fixnum in OTP; it is returned as it is, whatever its size. -/
def mapSizeOutcome : List FullVal → BifOutcome
  | [.map entries] => .returned (.int entries.length)
  | [value] => badmapError value
  | _ => bifError atomBadarg

/-- `is_map_key(Key, Map)`: whether some key is `=:=` to `Key`. -/
def isMapKeyOutcome : List FullVal → BifOutcome
  | [key, .map entries] => .returned (FullVal.ofBool true (entries.any fun entry => entry.1.exactEq key))
  | [_, value] => badmapError value
  | _ => bifError atomBadarg

/-- `round/1`, `ceil/1`, `floor/1`: an integer is itself, a finite double its exact rounding (below `2 ^ 1024`,
so always an integer term). -/
def roundingOutcome (rounding : BitVec 64 → Int) : List FullVal → BifOutcome
  | [.int n] => .returned (.int n)
  | [.floatBits bits] =>
    if Sim.F64.exponent (BitVec.ofNat 64 bits.toNat) < 2047 then
      .returned (.int (rounding (BitVec.ofNat 64 bits.toNat)))
    else bifError atomBadarg
  | _ => bifError atomBadarg

def typedBifOutcome : TypedBif → List FullVal → BifOutcome
  | .mapSize => mapSizeOutcome
  | .isMapKey => isMapKeyOutcome
  | .round => roundingOutcome Sim.F64.round
  | .ceil => roundingOutcome Sim.F64.ceil
  | .floor => roundingOutcome Sim.F64.floor

/-- The arity-1 `erlang` entries of the pure-BIF table. -/
def pureUnaryByName (funName : String) : Option ssa.InlineBif :=
  if funName = "bnot" then some .Bnot
  else if funName = "tuple_size" then some .TupleSize
  else if funName = "hd" then some .Hd
  else if funName = "tl" then some .Tl
  else if funName = "byte_size" then some .ByteSize
  else if funName = "bit_size" then some .BitSize
  else if funName = "trunc" then some .Trunc
  else none

/-- The arity-2 `erlang` entries of the pure-BIF table. -/
def pureBinaryByName (funName : String) : Option ssa.InlineBif :=
  if funName = "element" then some .Element
  else if funName = "rem" then some .Rem
  else if funName = "div" then some .Div
  else if funName = "band" then some .Band
  else if funName = "bor" then some .Bor
  else if funName = "bxor" then some .Bxor
  else if funName = "bsl" then some .Bsl
  else if funName = "bsr" then some .Bsr
  else none

/-- The pure-BIF table by name: `erlang` `bnot tuple_size hd tl byte_size bit_size trunc` (arity
1), `element rem div band bor bxor bsl bsr` (arity 2), and `math:sqrt/1`. -/
def pureBifByName (modName funName : String) (arity : Nat) : Option ssa.InlineBif :=
  if modName = "erlang" then
    match arity with
    | 1 => pureUnaryByName funName
    | 2 => pureBinaryByName funName
    | _ => none
  else if arity = 1 ∧ modName = "math" ∧ funName = "sqrt" then some .MathSqrt
  else none

/-- The table on atom ids, read through the linked atom table `names` (an id past the table names
no atom and is not in it). -/
def pureBif (names : List String) (modAtom funAtom arity : Nat) : Option ssa.InlineBif :=
  match names[modAtom]?, names[funAtom]? with
  | some modName, some funName => pureBifByName modName funName arity
  | _, _ => none

/-- The arithmetic calls by name: `erlang:'+'/2`, `'-'/2`, `'*'/2`. Not entries of `pureBif`, which is the
optimizer's table (`opt::fold::inline_bif_of`). -/
def pureArithByName (modName funName : String) (arity : Nat) : Option I64Op :=
  if modName = "erlang" ∧ arity = 2 then
    if funName = "+" then some .add
    else if funName = "-" then some .sub
    else if funName = "*" then some .mul
    else none
  else none

/-- The arithmetic calls on atom ids, read as `pureBif` reads its table. -/
def pureArith (names : List String) (modAtom funAtom arity : Nat) : Option I64Op :=
  match names[modAtom]?, names[funAtom]? with
  | some modName, some funName => pureArithByName modName funName arity
  | _, _ => none

/-- `erlang` `map_size/1`, `is_map_key/2`, `round/1`, `ceil/1`, `floor/1` by name. -/
def pureTypedByName (modName funName : String) (arity : Nat) : Option TypedBif :=
  if modName = "erlang" then
    if arity = 1 then
      if funName = "map_size" then some .mapSize
      else if funName = "round" then some .round
      else if funName = "ceil" then some .ceil
      else if funName = "floor" then some .floor
      else none
    else if arity = 2 ∧ funName = "is_map_key" then some .isMapKey
    else none
  else none

/-- The same calls on atom ids, read as `pureBif` reads its table. -/
def pureTyped (names : List String) (modAtom funAtom arity : Nat) : Option TypedBif :=
  match names[modAtom]?, names[funAtom]? with
  | some modName, some funName => pureTypedByName modName funName arity
  | _, _ => none

/-- The outcome of a call that is a value: an MFA of `pureBif`, an arithmetic call or one of `pureTyped`.
`none`: the call is the oracle's. -/
def pureOutcome (names : List String) (modAtom funAtom : Nat) (args : List FullVal) : Option BifOutcome :=
  match pureBif names modAtom funAtom args.length with
  | some intrinsic => some (inlineBifOutcome intrinsic args)
  | none =>
    match pureArith names modAtom funAtom args.length with
    | some op => some (arithBifOutcome op args)
    | none => (pureTyped names modAtom funAtom args.length).map fun typed => typedBifOutcome typed args

theorem pureOutcome_of_pureBif {names : List String} {modAtom funAtom : Nat} {args : List FullVal}
    {intrinsic : ssa.InlineBif} (h : pureBif names modAtom funAtom args.length = some intrinsic) :
    pureOutcome names modAtom funAtom args = some (inlineBifOutcome intrinsic args) := by
  simp only [pureOutcome, h]

theorem pureOutcome_eq_none {names : List String} {modAtom funAtom : Nat} {args : List FullVal}
    (table : pureBif names modAtom funAtom args.length = none)
    (arith : pureArith names modAtom funAtom args.length = none)
    (typed : pureTyped names modAtom funAtom args.length = none) :
    pureOutcome names modAtom funAtom args = none := by
  simp only [pureOutcome, table, arith, typed, Option.map_none]

/-- An arithmetic call is not in the optimizer's table. -/
theorem pureBif_of_pureArith {names : List String} {modAtom funAtom arity : Nat} {op : I64Op}
    (h : pureArith names modAtom funAtom arity = some op) : pureBif names modAtom funAtom arity = none := by
  unfold pureArith at h
  unfold pureBif
  cases hm : names[modAtom]? with
  | none => rfl
  | some modName =>
    cases hf : names[funAtom]? with
    | none => rfl
    | some funName =>
      rw [hm, hf] at h
      simp only [pureArithByName] at h
      split_ifs at h with erlang plus minus times
      all_goals
        obtain ⟨rfl, arity⟩ := erlang
        subst funName
        simp [pureBifByName, arity, pureBinaryByName]

/-- A call that is no pure MFA is not in the optimizer's table. -/
theorem pureBif_of_pureOutcome_none {names : List String} {modAtom funAtom : Nat} {args : List FullVal}
    (h : pureOutcome names modAtom funAtom args = none) :
    pureBif names modAtom funAtom args.length = none := by
  cases table : pureBif names modAtom funAtom args.length with
  | none => rfl
  | some intrinsic => simp [pureOutcome_of_pureBif table] at h

/-- An arithmetic call is not in the optimizer's table, so its outcome is `arithBifOutcome`. -/
theorem pureOutcome_of_pureArith {names : List String} {modAtom funAtom : Nat} {args : List FullVal}
    {op : I64Op} (h : pureArith names modAtom funAtom args.length = some op) :
    pureOutcome names modAtom funAtom args = some (arithBifOutcome op args) := by
  have table := pureBif_of_pureArith h
  simp only [pureOutcome, table, h]

/-- A call of `pureTyped` is neither in the optimizer's table nor an arithmetic call. -/
theorem not_pure_of_pureTyped {names : List String} {modAtom funAtom arity : Nat} {typed : TypedBif}
    (h : pureTyped names modAtom funAtom arity = some typed) :
    pureBif names modAtom funAtom arity = none ∧ pureArith names modAtom funAtom arity = none := by
  unfold pureTyped at h
  unfold pureBif pureArith
  cases hm : names[modAtom]? with
  | none => exact ⟨rfl, rfl⟩
  | some modName =>
    cases hf : names[funAtom]? with
    | none => exact ⟨rfl, rfl⟩
    | some funName =>
      rw [hm, hf] at h
      simp only [pureTypedByName] at h
      split_ifs at h with erlang unary size round ceil floor key
      all_goals first
        | (subst modName funName arity
           simp [pureBifByName, pureArithByName, pureUnaryByName]; done)
        | (obtain ⟨rfl, rfl⟩ := key
           subst modName
           simp [pureBifByName, pureArithByName, pureBinaryByName])

theorem pureOutcome_of_pureTyped {names : List String} {modAtom funAtom : Nat} {args : List FullVal}
    {typed : TypedBif} (h : pureTyped names modAtom funAtom args.length = some typed) :
    pureOutcome names modAtom funAtom args = some (typedBifOutcome typed args) := by
  obtain ⟨table, arith⟩ := not_pure_of_pureTyped h
  simp only [pureOutcome, table, arith, h, Option.map_some]

/-! On an operand of the type `bif_operand_type` asks for, the call returns. -/

theorem mapSizeOutcome_map (entries : List (FullVal × FullVal)) :
    typedBifOutcome .mapSize [.map entries] = .returned (.int entries.length) := rfl

theorem isMapKeyOutcome_map (key : FullVal) (entries : List (FullVal × FullVal)) :
    typedBifOutcome .isMapKey [key, .map entries] =
      .returned (FullVal.ofBool true (entries.any fun entry => entry.1.exactEq key)) := rfl

theorem roundingOutcome_int (rounding : BitVec 64 → Int) (n : Int) :
    roundingOutcome rounding [.int n] = .returned (.int n) := rfl

/-- A float term is finite. -/
theorem roundingOutcome_float (rounding : BitVec 64 → Int) {bits : UInt64}
    (finite : Sim.F64.exponent (BitVec.ofNat 64 bits.toNat) < 2047) :
    roundingOutcome rounding [.floatBits bits] =
      .returned (.int (rounding (BitVec.ofNat 64 bits.toNat))) := by
  simp only [roundingOutcome, ite_eq_left finite]

/-- A call of another arity than 2 is no arithmetic call. -/
theorem pureArith_of_arity {names : List String} {modAtom funAtom arity : Nat} (other : arity ≠ 2) :
    pureArith names modAtom funAtom arity = none := by
  unfold pureArith
  split
  · simp [pureArithByName, other]
  · rfl

/-- `load_nif` is no arithmetic call. -/
theorem pureArith_load_nif {names : List String} {modAtom funAtom arity : Nat}
    (named : names[funAtom]? = some "load_nif") : pureArith names modAtom funAtom arity = none := by
  unfold pureArith
  rw [named]
  cases names[modAtom]? <;> simp [pureArithByName]

theorem pureTyped_load_nif {names : List String} {modAtom funAtom arity : Nat}
    (named : names[funAtom]? = some "load_nif") : pureTyped names modAtom funAtom arity = none := by
  unfold pureTyped
  rw [named]
  cases names[modAtom]? <;> simp [pureTypedByName]

/-- `load_nif` is not in the table, whatever its module and arity. -/
theorem pureBif_load_nif {names : List String} {modAtom funAtom arity : Nat}
    (named : names[funAtom]? = some "load_nif") : pureBif names modAtom funAtom arity = none := by
  unfold pureBif
  rw [named]
  cases names[modAtom]? with
  | none => rfl
  | some modName =>
    simp only [pureBifByName]
    split_ifs with erlang math
    · split <;> simp [pureUnaryByName, pureBinaryByName]
    · simp at math
    · rfl

end BeamcProofs.Spec
