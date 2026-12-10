import BeamcProofs.Spec.FullRuntime
import BeamcProofs.Spec.FullBinary
import BeamcProofs.Spec.FullCompare
import BeamcProofs.Spec.BeamSpec
import BeamcProofs.Sim.MachToIsa.FloatArithmetic

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Spec

inductive I64Op where
  | add | sub | mul
  deriving Repr

def I64Op.eval : I64Op → Int → Int → Int
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

inductive CallRep where
  | term | i64 | f64
  deriving Repr

/-- The boxed entry points accept BEAM terms. The worker receives the raw
integer and floating representations selected by its signature. -/
def CallRep.accepts : CallRep → FullVal → Bool
  | .i64, .i64 _ | .f64, .f64 _ => true
  | .term, .i64 _ | .term, .f64 _ | .term, .bool _ => false
  | .term, _ => true
  | _, _ => false

def CallRep.acceptsAll : List CallRep → List FullVal → Bool
  | [], [] => true
  | rep :: reps, value :: values => rep.accepts value && acceptsAll reps values
  | _, _ => false

inductive Comparison where
  | lt | ge | eq | ne | neExact
  deriving Repr

def Comparison.test (names : List String) (lhs rhs : FullVal) :
    Comparison → Option Bool
  | .neExact => some (!lhs.exactEq rhs)
  | op => do
    let order ← lhs.compareTerm names rhs
    return match op with
      | .lt => order == .lt
      | .ge => order != .lt
      | .eq => order == .eq
      | .ne => order != .eq
      | .neExact => false

-- F-A: frame management / type tests / timeout (OTP 29.1.2)

/-- The values a BEAM type test inspects. Match contexts are rejected by
`beam_validator:get_term_type/2` (`lib/compiler/src/beam_validator.erl:2903-2908`).
The raw stacktrace a `try_case` leaves in x(2) is an internal OTP object
(`beam_common.c:1051`, a tuple wrapping a fake bignum) whose type is not part of
the language, so a test on it is left undefined. The raw CoreSSA registers are
not terms. -/
def FullVal.typeTestOperand : FullVal → Bool
  | .matchCtx _ | .rawStacktrace .. | .i64 _ | .f64 _ | .bool _ => false
  | _ => true

/-- BEAM type-test instructions after the OTP 29.1.2 loader. Each case names
the body it follows in `erts/emulator/beam/emu/instrs.tab`. -/
inductive TypeTest where
  /-- `is_integer` 45 (`instrs.tab:975-979`): small or big integer. -/
  | integer
  /-- `is_float` 46 (`instrs.tab:951-955`). -/
  | float
  /-- `is_number` 47 (`instrs.tab:999-1003`): integer or float. -/
  | number
  /-- `is_pid` 49 (`instrs.tab:1005-1009`). -/
  | pid
  /-- `is_reference` 50 (`instrs.tab:1017-1021`). -/
  | reference
  /-- `is_port` 51 (`instrs.tab:1011-1015`). -/
  | port
  /-- `is_binary` 53 (`instrs.tab:939-943`): a bitstring with a whole number of bytes. -/
  | binary
  /-- `is_list` 55 (`instrs.tab:981-985`): a cons cell or nil. -/
  | list
  /-- `is_function` 77 (`instrs.tab:957-961`): any fun. -/
  | function
  /-- `is_boolean` 114 (`instrs.tab:933-937`): the atom `true` or `false`. -/
  | boolean
  /-- `is_function2` 115 (`instrs.tab:963-967` through `erl_is_function`,
  `erl_bif_op.c:237-267`): a fun whose arity equals the second operand. A
  negative or non-integer arity is a `badarg` there, which the instruction
  turns into a branch to its fail label. -/
  | functionArity
  /-- `is_bitstr` 129, loaded as `is_bitstring` (`ops.tab:796`, `instrs.tab:945-949`). -/
  | bitstring
  /-- `is_tagged_tuple` 159 (`instrs.tab:1023-1030`): a tuple of exactly `arity`
  elements whose first element is the atom `tag`. -/
  | taggedTuple (arity tag : Nat)
  /-- `is_any_native_record` 186 (`instrs.tab:1323-1327`). -/
  | anyNativeRecord
  /-- `is_native_record` 187 (`erl_record.c:214-221`): the definition's module and
  name. The instruction reads the record definition without checking the operand
  (`jit/x86/instr_records.cpp:47-72`), so a non-record operand is undefined. -/
  | nativeRecord (modAtom nameAtom : Nat)
  /-- `is_record_accessible` 190 (`ops.tab:1661-1664`, `erl_record.c:452-468`).
  Scope `external` requires an exported definition (`localModule = none`); any
  other scope also accepts a definition of the loading module. A non-record
  operand is undefined, as for `nativeRecord`. -/
  | recordAccessible (localModule : Option Nat)
  /-- `is_atom` 48 (`instrs.tab:927-931`). The reference front end decodes
  48/52/56/57 through `LiftGuard.TypeGuard`; these kinds let CoreSSA type tests
  share this decision. -/
  | atom
  /-- `is_nil` 52 (`instrs.tab:993-997`). -/
  | nil
  /-- `is_nonempty_list` 56 (`instrs.tab:881-886`). -/
  | nonEmptyList
  /-- `is_tuple` 57 (`instrs.tab:1042-1046`). -/
  | tuple
  /-- `is_map` 156's type part (`instrs.tab:987-991`). -/
  | map
  deriving Repr

/-- A `.legacy` fun only arises from embedding a core `Spec.Val` (`FullVal.ofVal`);
no FullBeam instruction creates one, and calling it is stuck as well
(`FullMachine` `callFun`). It carries no arity, so `is_function/2` on it is left
undefined. SPEC-UNMODELED: legacy fun arity. -/
private def funArity : FunRef → Option Nat
  | .local _ _ arity | .exported _ _ arity => some arity
  | .legacy _ => none

/-- `none` marks an operand outside the instruction's domain. -/
def TypeTest.check : TypeTest → List FullVal → Option Bool
  | .functionArity, [value, arity] =>
    if value.typeTestOperand && arity.typeTestOperand then
      match value with
      | .fn target _ => (funArity target).map fun n =>
        match arity with
        | .int a => a == (n : Int)
        | _ => false
      | _ => some false
    else none
  | test, [value] =>
    if !value.typeTestOperand then none else
    match test, value with
    | .integer, .int _ => some true
    | .float, .floatBits _ => some true
    | .number, .int _ | .number, .floatBits _ => some true
    | .pid, .pid _ => some true
    | .reference, .ref _ => some true
    | .port, .port _ => some true
    | .binary, .bitstring slice => some (slice.bits.length % 8 == 0)
    | .list, .cons _ _ | .list, .nil => some true
    | .function, .fn _ _ => some true
    | .boolean, .atom a => some (a == atomTrue || a == atomFalse)
    | .bitstring, .bitstring _ => some true
    | .atom, .atom _ => some true
    | .nil, .nil => some true
    | .nonEmptyList, .cons _ _ => some true
    | .tuple, .tuple _ => some true
    | .map, .map _ => some true
    | .taggedTuple arity tag, .tuple fields =>
      some (fields.length == arity && match fields with
        | .atom first :: _ => first == tag
        | _ => false)
    | .anyNativeRecord, .record .. => some true
    | .nativeRecord modAtom nameAtom, .record m n _ _ => some (m == modAtom && n == nameAtom)
    | .nativeRecord .., _ => none
    | .recordAccessible localModule, .record m _ visibility _ =>
      some (visibility == .exportedFields || localModule == some m)
    | .recordAccessible _, _ => none
    | .functionArity, _ => none
    | _, _ => some false
  | _, _ => none
-- F-B: float group (OTP 29.1.2 `fadd`/`fsub`/`fmul`/`fdiv`).
/-- Binary operations on float registers. -/
inductive FloatOp where
  | add | sub | mul | div
  deriving Repr, DecidableEq

def FloatOp.bin : FloatOp → beamc_core.mach.FloatBin
  | .add => .Add
  | .sub => .Sub
  | .mul => .Mul
  | .div => .Div

/-- Primitive arguments are resolved before evaluation. The enclosing machine determines
guard and exception control and binds the results. -/
inductive Prim where
  | move
  | discard
  | add | sub | mul
  | intDiv (raw : Bool)
  | intRem (raw : Bool)
  | makeTuple
  | tupleGet (index : Nat)
  | consHead | consTail
  | isFloat
  | requireExact
  | requireComparison (op : Comparison) (atomNames : List String)
  | boxI64 | unboxI64
  | floatBox | floatUnbox | floatFromTerm
  | checkedI64 (op : I64Op)
  /-- Exit-free I64 arithmetic (`overflow: None` in CoreSSA): the machine's two's-complement
  wrapping operation, which never fails (production Mach emits a plain `add`/`sub`/`imul`). The
  pass that introduces it proves that the exact result is in range at that point. -/
  | wrapI64 (op : I64Op)
  | cmpI64Lt | cmpI64Eq
  | cmpI64LtTerm | cmpI64EqTerm
  | reRaise
  | rawRaise
  | buildStacktrace
  | bsStartMatch
  | bsEnsure (width : Nat) (unit : Option Nat)
  | bsEnsureAtLeast (width unit : Nat) (boxed : Bool)
  | bsTestTail (width : Nat)
  | bsGetInteger (unit : Nat) (endian : Endian) (signed : Bool)
  | bsGetBinary (unit : Nat)
  | bsGetPosition
  | bsGetTail
  | bsMatchBits (expected : BitSlice)
  | bsSetPosition
  | bsSkip (unit : Nat)
  | bsCreateBin (segments : List BinSegment)
  | putMapAssoc
  | putMapExact
  | getMapElements
  | hasMapFields
  | putRecord (layout : RecordLayout) (create : Bool) (keys : List Nat)
  | updateRecord (size : Nat) (indices : List Nat)
  | getRecordElements (keys : List Nat)
  | makeFun (target : FunRef)
  | callBif (modAtom funAtom : Nat)
  | callBitstringSize (modAtom funAtom : Nat)
  | send
  | recvMarkerReserve
  | recvMarkerBind
  | recvMarkerUse
  | recvMarkerClear
  | loopRec
  | recvNext
  | removeMessage
  | gcSafepoint (words : Nat)
  -- F-A: frame management / type tests / timeout
  /-- A BEAM type test: no results; failure takes the fail label. -/
  | typeTest (test : TypeTest)
  /-- `init_yregs` 172 (`genop.tab:626-628`): each listed Y register receives
  nil, as the loader's `init_yregs` transform does (`ops.tab:120-121`). -/
  | nilFill (count : Nat)
  /-- `timeout` 22 (`emu/msg_instrs.tab:274-283`): `erts_msgq_set_save_first`
  resets the receive cursor to the first message. Tracing and timer flags have
  no counterpart here. -/
  | recvTimeout
  -- F-B: float group.
  /-- `fmove` from an X/Y register or literal into a float register (`fload`). -/
  | floatLoad
  /-- IEEE binary64 arithmetic on float registers with OTP's finiteness check. -/
  | floatArith (op : FloatOp)
  /-- `fnegate`: flip the sign bit of a float register. -/
  | floatNegate
  deriving Repr

inductive PrimOutcome (World : Type) where
  | values (values : List FullVal) (process : Process World) (trace : Trace := [])
  | failed (exception : Exception) (process : Process World) (trace : Trace := [])
  | malformed

private def badarg : Exception := ⟨.error, .atom atomBadarg, .nil⟩

/-- Plain lists are interpreted as an error-class trace. Other ordinary values
do not carry a stacktrace. -/
def unpackStacktrace : FullVal → ExcClass × FullVal
  | .rawStacktrace cls trace => (cls, trace)
  | trace@(.cons ..) => (.error, trace)
  | _ => (.error, .nil)

private def exceptionClass : FullVal → Option ExcClass
  | .atom id =>
    if id = Beam.classAtom .error then some .error
    else if id = Beam.classAtom .exit then some .exit
    else if id = Beam.classAtom .throw then some .throw
    else none
  | _ => none

private def taggedError (tag : Nat) (value : FullVal) : Exception :=
  ⟨.error, .tuple [.atom tag, value], .nil⟩

private def getCtx (process : Process World) : FullVal → Option (Nat × MatchCtx)
  | .matchCtx address => process.heap[address]?.map (address, ·)
  | _ => none

/-- OTP's size BIF instructions can consume a match context in place of a
materialized tail. Read the remaining bits without moving the cursor. -/
def bitstringSizeArgs (process : Process World) (args : List FullVal) : List FullVal :=
  match args with
  | [arg@(.matchCtx address)] =>
    [match process.heap[address]? with
    | some ctx => .bitstring ⟨ctx.slice.bits.drop ctx.position⟩
    | none => arg]
  | _ => args

@[simp] theorem bitstringSizeArgs_length (process : Process World) (args : List FullVal) :
    (bitstringSizeArgs process args).length = args.length := by
  cases args with
  | nil => rfl
  | cons arg rest =>
    cases rest with
    | nil => cases arg <;> rfl
    | cons _ _ => cases arg <;> rfl

theorem bitstringSizeArgs_matchCtx (process : Process World)
    (lookup : process.heap[address]? = some ctx) :
    bitstringSizeArgs process [.matchCtx address] =
      [.bitstring ⟨ctx.slice.bits.drop ctx.position⟩] := by
  simp [bitstringSizeArgs, lookup]

private def consume (process : Process World) (ref : FullVal) (width : MatchCtx → Option Nat)
    (read : BitSlice → List FullVal) : PrimOutcome World :=
  match getCtx process ref with
  | some (address, ctx) =>
    match (width ctx).bind ctx.take with
    | some (part, rest) => .values (read part) { process with
      heap := process.heap.set! address rest }
    | none => .failed badarg process
  | none => .failed badarg process

private def binaryWidth (runtime : Runtime World) (size : FullVal) (unit : Nat) (ctx : MatchCtx) :
    Option Nat :=
  match size with
  | .atom a =>
    if a = runtime.allAtom ∧ ctx.remaining % max 1 unit = 0 then some ctx.remaining else none
  | _ => segmentWidth size unit

private def mapGet (entries : List (FullVal × FullVal)) (key : FullVal) : Option FullVal :=
  entries.findSome? fun (k, v) => if k.exactEq key then some v else none

private def mapPut (entries : List (FullVal × FullVal)) (key value : FullVal) :
    List (FullVal × FullVal) :=
  match entries with
  | [] => [(key, value)]
  | (k, v) :: rest =>
    if k.exactEq key then (k, value) :: rest else (k, v) :: mapPut rest key value

private def mapPutMany (exact : Bool) (process : Process World) :
    List (FullVal × FullVal) → List FullVal → PrimOutcome World
  | entries, [] => .values [.map entries] process
  | entries, key :: value :: rest =>
    if exact && (mapGet entries key).isNone then .failed (taggedError atomBadkey key) process
    else mapPutMany exact process (mapPut entries key value) rest
  | _, [_] => .malformed

private def mapGetMany (withResults : Bool) (process : Process World)
    (args : List FullVal) : PrimOutcome World :=
  match args with
  | .map entries :: keys =>
    match keys.mapM (mapGet entries) with
    | some vals => .values (if withResults then vals else []) process
    | none => .failed badarg process
  | _ :: _ => .failed badarg process
  | [] => .malformed

private def updateFields : List (Nat × FullVal) → List Nat → List FullVal →
    Option (List (Nat × FullVal))
  | fields, [], [] => some fields
  | fields, key :: keys, value :: values =>
    if fields.any (·.1 == key) then
      updateFields (fields.map fun field => if field.1 = key then (key, value) else field) keys values
    else none
  | _, _, _ => none

private def updateTuple : List FullVal → List Nat → List FullVal → Option (List FullVal)
  | fields, [], [] => some fields
  | fields, i :: indices, value :: values =>
    if i < fields.length then updateTuple (fields.set i value) indices values else none
  | _, _, _ => none

private def arithmetic (f : Int → Int → Int) (process : Process World) :
    List FullVal → PrimOutcome World
  | [.int a, .int b] => .values [.int (f a b)] process
  | [_, _] => .failed ⟨.error, .atom atomBadarith, .nil⟩ process
  | _ => .malformed

private def divRem (rem raw : Bool) (process : Process World) : List FullVal → PrimOutcome World
  | [.int lhs, .int rhs] =>
    if raw then .malformed
    else if rhs = 0 then .failed ⟨.error, .atom atomBadarith, .nil⟩ process
    else .values [.int (if rem then lhs.tmod rhs else lhs.tdiv rhs)] process
  | [.i64 lhs, .i64 rhs] =>
    if !raw then .malformed
    else if rhs.toInt = 0 ∨
      (rem = false ∧ lhs.toInt = Int64.minValue.toInt ∧ rhs.toInt = -1) then
      .failed ⟨.error, .atom atomBadarith, .nil⟩ process
    else
      let result := if rem then lhs.toInt.tmod rhs.toInt else lhs.toInt.tdiv rhs.toInt
      .values [.i64 (Int64.ofInt result)] process
  | [_, _] =>
    if raw then .malformed else .failed ⟨.error, .atom atomBadarith, .nil⟩ process
  | _ => .malformed

/-- Integer to binary64 conversion as in OTP 29.1.2 `fconv` and
`erlang:float/1`. Small integers use the C conversion `(double) signed_val`
(`erts/emulator/beam/emu/float_instrs.tab`, `fconv`), which rounds to nearest,
ties to even. Bignums use `big_to_double` (`erts/emulator/beam/big.c:2412`),
which rounds the exact integer once to nearest, ties to even, and fails when
the magnitude is at least 2^1024 or rounds up to 2^1024. A failure raises
`badarith`. -/
private def integerFloatBits (value : Int) : Option UInt64 :=
  if fixMin ≤ value ∧ value ≤ fixMax then
    some (UInt64.ofNat (Sim.F64.ofSigned (BitVec.ofInt 64 value)).toNat)
  else
    let bits := Sim.F64.rounded (Rat.ofInt value) false
    if Sim.F64.exponent bits < 2047 then some (UInt64.ofNat bits.toNat) else none

/-- OTP 29.1.2 `FLOAT_OP` (`erts/emulator/beam/emu/float_instrs.tab`) and
the JIT `emit_float_instr` + `check_float_error`
(`erts/emulator/beam/jit/x86/instr_float.cpp`): compute the IEEE binary64
result with round-to-nearest, ties-to-even, then raise `badarith` unless it
is finite. Float registers hold only finite values, so division by a zero
divisor (an infinite or NaN quotient) also raises `badarith`. -/
private def floatArith (op : FloatOp) (process : Process World) (a b : UInt64) :
    PrimOutcome World :=
  let x : BitVec 64 := BitVec.ofNat 64 a.toNat
  let y : BitVec 64 := BitVec.ofNat 64 b.toNat
  if Sim.F64.exponent x < 2047 ∧ Sim.F64.exponent y < 2047 then
    if op = .div ∧ Sim.F64.decoded y = 0 then
      .failed ⟨.error, .atom atomBadarith, .nil⟩ process
    else
      let r := Sim.F64.binWord op.bin x y
      if Sim.F64.exponent r < 2047 then .values [.f64 (UInt64.ofNat r.toNat)] process
      else .failed ⟨.error, .atom atomBadarith, .nil⟩ process
  else .malformed

@[simp] private def evalIndependent (runtime : Runtime World) (process : Process World) :
    Prim → List FullVal → PrimOutcome World
  | .move, [value] => .values [value] process
  | .discard, [_] => .values [] process
  | .add, args => arithmetic (· + ·) process args
  | .sub, args => arithmetic (· - ·) process args
  | .mul, args => arithmetic (· * ·) process args
  | .intDiv raw, args => divRem false raw process args
  | .intRem raw, args => divRem true raw process args
  | .makeTuple, args => .values [.tuple args] process
  | .tupleGet index, [.tuple values] =>
    match values[index]? with
    | some value => .values [value] process
    | none => .malformed
  | .consHead, [.cons head _] => .values [head] process
  | .consTail, [.cons _ tail] => .values [tail] process
  | .isFloat, [.floatBits _] => .values [.bool true] process
  | .isFloat, [_] => .values [.bool false] process
  | .boxI64, [.i64 value] => .values [.int value.toInt] process
  | .unboxI64, [.int value] =>
    if fixMin ≤ value ∧ value ≤ fixMax then .values [.i64 (Int64.ofInt value)] process
    else .failed badarg process
  | .unboxI64, [_] => .failed badarg process
  | .floatBox, [.f64 bits] => .values [.floatBits bits] process
  | .floatUnbox, [.floatBits bits] => .values [.f64 bits] process
  | .floatUnbox, [_] => .failed badarg process
  | .floatFromTerm, [.floatBits bits] => .values [.f64 bits] process
  | .floatFromTerm, [.int value] =>
    match integerFloatBits value with
    | some bits => .values [.f64 bits] process
    | none => .failed ⟨.error, .atom atomBadarith, .nil⟩ process
  | .floatFromTerm, [_] => .failed ⟨.error, .atom atomBadarith, .nil⟩ process
  | .checkedI64 op, [.i64 a, .i64 b] =>
    let result := op.eval a.toInt b.toInt
    if Int64.minValue.toInt ≤ result ∧ result ≤ Int64.maxValue.toInt then
      .values [.i64 (Int64.ofInt result)] process
    else .failed ⟨.error, .atom atomBadarith, .nil⟩ process
  | .wrapI64 op, [.i64 a, .i64 b] => .values [.i64 (Int64.ofInt (op.eval a.toInt b.toInt))] process
  | .cmpI64Lt, [.i64 a, .i64 b] => .values [.bool (decide (a < b))] process
  | .cmpI64Eq, [.i64 a, .i64 b] => .values [.bool (a == b)] process
  | .cmpI64LtTerm, [.i64 a, .i64 b] => .values [.atom (if a < b then atomTrue else atomFalse)] process
  | .cmpI64EqTerm, [.i64 a, .i64 b] => .values [.atom (if a == b then atomTrue else atomFalse)] process
  | .requireExact, [a, b] =>
    if a.exactEq b then .values [] process else .failed badarg process
  | .requireComparison op atoms, [a, b] =>
    match op.test atoms a b with
    | some true => .values [] process
    | some false => .failed badarg process
    | none => .malformed
  | .reRaise, [raw, reason] =>
    let (cls, trace) := unpackStacktrace raw
    .failed ⟨cls, reason, trace⟩ process
  | .rawRaise, [cls, reason, raw] =>
    match exceptionClass cls with
    | some cls => .failed ⟨cls, reason, (unpackStacktrace raw).2⟩ process
    | none => .values [.atom atomBadarg] process
  | .buildStacktrace, [raw] => .values [(unpackStacktrace raw).2] process
  | .bsStartMatch, [.bitstring slice] =>
    .values [.matchCtx process.heap.size] { process with heap := process.heap.push ⟨slice, 0⟩ }
  | .bsStartMatch, [value] =>
    if (getCtx process value).isSome then .values [value] process else .failed badarg process
  | .bsEnsure width unit, [ref] =>
    match getCtx process ref with
    | none => .failed badarg process
    | some (_, ctx) =>
      let ok := match unit with
        | none => ctx.remaining == width
        | some u => width ≤ ctx.remaining && (ctx.remaining - width) % max 1 u == 0
      if ok then .values [] process else .failed badarg process
  | .bsEnsureAtLeast width unit boxed, [ref] =>
    match getCtx process ref with
    | none => .failed badarg process
    | some (_, ctx) =>
      let enough := decide (width ≤ ctx.remaining) && ((ctx.remaining - width) % max 1 unit == 0)
      .values [if boxed then .atom (if enough then atomTrue else atomFalse) else .bool enough] process
  | .bsTestTail width, [ref] =>
    let matched := match getCtx process ref with
      | some (_, ctx) => ctx.remaining == width
      | none => false
    .values [.bool matched] process
  | .bsGetInteger unit endian signed, [ref, size] =>
    consume process ref (fun _ => segmentWidth size unit) fun bits => [.int (bits.integer endian signed)]
  | .bsGetBinary unit, [ref, size] =>
    consume process ref (binaryWidth runtime size unit) fun bits => [.bitstring bits]
  | .bsGetTail, [ref] =>
    match getCtx process ref with
    | some (_, ctx) =>
      .values [.bitstring ⟨ctx.slice.bits.drop ctx.position⟩] process
    | none => .failed badarg process
  | .bsMatchBits expected, [ref] =>
    match getCtx process ref with
    | some (address, ctx) =>
      match ctx.take expected.bits.length with
      | some (part, rest) =>
        if part == expected then
          .values [] { process with heap := process.heap.set! address rest }
        else .failed badarg process
      | none => .failed badarg process
    | none => .failed badarg process
  | .bsGetPosition, [ref] =>
    match getCtx process ref with
    | some (_, ctx) => .values [.int ctx.position] process
    | none => .failed badarg process
  | .bsSetPosition, [ref, .int position] =>
    match getCtx process ref with
    | some (address, ctx) =>
      if position < 0 then .failed badarg process
      else match ctx.seek position.toNat with
        | some next => .values [] { process with heap := process.heap.set! address next }
        | none => .failed badarg process
    | none => .failed badarg process
  | .bsSetPosition, [_, _] => .failed badarg process
  | .bsSkip unit, [ref, size] => consume process ref (binaryWidth runtime size unit) fun _ => []
  | .bsCreateBin segments, vals =>
    match BinSegment.build runtime.allAtom segments vals with
    | some bits => .values [.bitstring ⟨bits⟩] process
    | none => .failed badarg process
  | .putMapAssoc, .map entries :: args => mapPutMany false process entries args
  | .putMapExact, .map entries :: args => mapPutMany true process entries args
  | .putMapAssoc, value :: _ | .putMapExact, value :: _ =>
    .failed (taggedError atomBadmap value) process
  | .getMapElements, args => mapGetMany true process args
  | .hasMapFields, args => mapGetMany false process args
  | .updateRecord size indices, .tuple fields :: vals =>
    if fields.length = size then
      match updateTuple fields indices vals with
      | some updated => .values [.tuple updated] process
      | none => .failed badarg process
    else .failed badarg process
  | .updateRecord .., _ :: _ => .failed badarg process
  | .makeFun target, env => .values [.fn target env] process
  | .send, [destination, msg] =>
    let (result, world) := runtime.send process.world process.pid destination msg
    match result with
    | .returned _ => .values [msg] { process with world } [.evSend process.pid destination msg]
    | .raised exception => .failed exception { process with world }
  | .recvMarkerReserve, [] =>
    let (id, mailbox) := process.mailbox.reserve runtime.markerSlots
    .values [.int id] { process with mailbox }
  | .recvMarkerBind, [.int id, .ref ref] =>
    .values [] { process with mailbox :=
      if id < 0 then process.mailbox else process.mailbox.bind id.toNat ref }
  | .recvMarkerUse, [.ref ref] =>
    .values [] { process with mailbox := process.mailbox.useMarker ref }
  | .recvMarkerClear, [.ref ref] =>
    .values [] { process with mailbox := process.mailbox.clearMarker ref }
  | .recvMarkerBind, [_, _] | .recvMarkerUse, [_] | .recvMarkerClear, [_] =>
    .values [] process
  | .loopRec, [] =>
    match process.mailbox.peek with
    | some msg => .values [msg.value] { process with
        mailbox := { process.mailbox with peeked := some msg } }
    | none => .failed badarg { process with mailbox := { process.mailbox with peeked := none } }
  | .recvNext, [] => .values [] { process with mailbox := process.mailbox.advance }
  | .removeMessage, [] =>
    match process.mailbox.remove with
    | some (msg, mailbox) => .values [] { process with mailbox } [.evRecv process.pid msg]
    | none => .malformed
  | .gcSafepoint words, [] => .values [] process [.evGcSafepoint words]
  -- F-A: frame management / type tests / timeout
  | .typeTest test, args =>
    match test.check args with
    | some true => .values [] process
    | some false => .failed badarg process
    | none => .malformed
  | .nilFill count, [] => .values (List.replicate count .nil) process
  | .recvTimeout, [] => .values [] { process with mailbox := process.mailbox.reset }
  -- F-B: float group. `fload` reads the double of a float term; the loader
  -- relies on `beam_validator` for the operand type, so other terms are stuck.
  | .floatLoad, [.floatBits bits] => .values [.f64 bits] process
  | .floatArith op, [.f64 a, .f64 b] => floatArith op process a b
  -- `i_fnegate` cannot fail: negating a finite double is finite.
  | .floatNegate, [.f64 a] => .values [.f64 (a ^^^ 0x8000000000000000)] process
  | _, _ => .malformed

/-- Module identity is observable only to caller-sensitive BIF dispatch and
operations that access native record fields. -/
def Prim.eval (runtime : Runtime World) (caller : Nat) (process : Process World)
    (op : Prim) (args : List FullVal) : PrimOutcome World :=
  match op with
  | .putRecord layout create keys =>
    match create, args with
    | true, vals =>
      if layout.accessible caller then
        match updateFields layout.defaults keys vals with
        | some fields =>
          .values [.record layout.modAtom layout.nameAtom layout.visibility fields] process
        | none => .failed badarg process
      else .failed badarg process
    | false, original@(.record modAtom nameAtom visibility fields) :: vals =>
      if layout.modAtom == modAtom && layout.nameAtom == nameAtom && layout.accessible caller then
        match updateFields fields keys vals with
        | some updated => .values [.record modAtom nameAtom visibility updated] process
        | none => .failed badarg process
      else .failed (taggedError atomBadrecord original) process
    | false, value :: _ => .failed (taggedError atomBadrecord value) process
    | false, [] => .malformed
  | .getRecordElements keys =>
    match args with
    | [.record modAtom _ visibility fields] =>
      if caller == modAtom || visibility == .exportedFields then
        match keys.mapM (fun key => fields.findSome? fun (k, v) => if k = key then some v else none) with
        | some vals => .values vals process
        | none => .failed badarg process
      else .failed badarg process
    | [_] => .failed badarg process
    | _ => .malformed
  | .callBif modAtom funAtom =>
    let (outcome, updated, ev) := runtime.callBif process caller modAtom funAtom args
    match outcome with
    | .returned val => .values [val] updated [ev]
    | .raised exc => .failed exc updated [ev]
  | .callBitstringSize modAtom funAtom =>
    let (outcome, updated, ev) :=
      runtime.callBif process caller modAtom funAtom (bitstringSizeArgs process args)
    match outcome with
    | .returned val => .values [val] updated [ev]
    | .raised exc => .failed exc updated [ev]
  | _ => evalIndependent runtime process op args

/-- Where the checked I64 operation succeeds, the wrapping one returns the
same result: the exact value is in range, so wrapping does not change it. -/
theorem Prim.eval_wrapI64_of_checked {runtime : Runtime World} {caller : Nat}
    {process : Process World} {op : I64Op} {args values : List FullVal} {after : Process World}
    {trace : Trace}
    (checked : Prim.eval runtime caller process (.checkedI64 op) args = .values values after trace) :
    Prim.eval runtime caller process (.wrapI64 op) args = .values values after trace := by
  change evalIndependent runtime process (.checkedI64 op) args = _ at checked
  change evalIndependent runtime process (.wrapI64 op) args = _
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp [evalIndependent] at checked
  · simp [evalIndependent] at checked
  · cases a <;> (try (simp [evalIndependent] at checked; done)) <;> cases b <;>
      (try (simp [evalIndependent] at checked; done))
    all_goals
      simp only [evalIndependent] at checked ⊢
      split at checked <;> first | exact checked | cases checked
  · simp [evalIndependent] at checked

/-- Wherever the checked I64 operation does not raise, the wrapping one
behaves identically (same values, or the same malformed outcome). -/
theorem Prim.eval_wrapI64_of_not_failed {runtime : Runtime World} {caller : Nat}
    {process : Process World} {op : I64Op} {args : List FullVal}
    (safe : ∀ exc after trace,
      Prim.eval runtime caller process (.checkedI64 op) args ≠ .failed exc after trace) :
    Prim.eval runtime caller process (.wrapI64 op) args =
      Prim.eval runtime caller process (.checkedI64 op) args := by
  change ∀ exc after trace, evalIndependent runtime process (.checkedI64 op) args ≠ _ at safe
  change evalIndependent runtime process (.wrapI64 op) args = evalIndependent runtime process (.checkedI64 op) args
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp [evalIndependent]
  · simp [evalIndependent]
  · cases a <;> (try (simp [evalIndependent]; done)) <;> cases b <;> (try (simp [evalIndependent]; done))
    all_goals
      simp only [evalIndependent] at safe ⊢
      split
      · rfl
      · rename_i outOfRange
        exact (safe _ _ _ (if_neg outOfRange)).elim
  · simp [evalIndependent]

/-- On a live context the production-style test returns a Boolean value and
leaves the match cursor and the process unchanged. -/
theorem Prim.eval_bsEnsureAtLeast (runtime : Runtime World) (caller : Nat)
    {process : Process World} {address width unit : Nat} {ctx : MatchCtx} (boxed : Bool)
    (live : process.heap[address]? = some ctx) :
    let enough := decide (width ≤ ctx.remaining) && ((ctx.remaining - width) % max 1 unit == 0)
    Prim.eval runtime caller process (.bsEnsureAtLeast width unit boxed) [.matchCtx address] =
      .values [if boxed then .atom (if enough then atomTrue else atomFalse) else .bool enough] process := by
  simp only [Prim.eval, evalIndependent, getCtx, live, Option.map_some]

theorem Prim.eval_bsEnsureAtLeast_missing (runtime : Runtime World) (caller : Nat)
    {process : Process World} {address width unit : Nat} (boxed : Bool)
    (missing : process.heap[address]? = none) :
    Prim.eval runtime caller process (.bsEnsureAtLeast width unit boxed) [.matchCtx address] =
      .failed ⟨.error, .atom atomBadarg, .nil⟩ process := by
  simp only [Prim.eval, evalIndependent, getCtx, missing, Option.map_none, badarg]

/-- The Boolean tail test reads the live cursor without advancing it. -/
theorem Prim.eval_bsTestTail_live (runtime : Runtime World) (caller : Nat)
    {process : Process World} {address width : Nat} {ctx : MatchCtx}
    (live : process.heap[address]? = some ctx) :
    Prim.eval runtime caller process (.bsTestTail width) [.matchCtx address] =
      .values [.bool (ctx.remaining == width)] process := by
  simp only [Prim.eval, evalIndependent, getCtx, live, Option.map_some]

theorem Prim.eval_bsTestTail_missing (runtime : Runtime World) (caller : Nat)
    {process : Process World} {address width : Nat}
    (missing : process.heap[address]? = none) :
    Prim.eval runtime caller process (.bsTestTail width) [.matchCtx address] =
      .values [.bool false] process := by
  simp only [Prim.eval, evalIndependent, getCtx, missing, Option.map_none]

theorem Prim.eval_callBitstringSize (runtime : Runtime World) (caller : Nat)
    (process : Process World) (modAtom funAtom : Nat) (args : List FullVal) :
    Prim.eval runtime caller process (.callBitstringSize modAtom funAtom) args =
      Prim.eval runtime caller process (.callBif modAtom funAtom) (bitstringSizeArgs process args) :=
  rfl

/-- FullSSA forms of the deterministic expressions keyed by CoreSSA GVN.
Literal definitions are represented by moves. Checked operations enter the
table only through their success edges. -/
def Prim.valueNumberable : Prim → Bool
  | .move | .add | .sub | .mul | .intDiv .. | .intRem .. | .unboxI64 |
    .checkedI64 .. | .wrapI64 .. | .cmpI64Eq | .cmpI64Lt | .cmpI64EqTerm | .cmpI64LtTerm |
    .tupleGet .. | .consHead | .consTail => true
  | _ => false

private def PrimOutcome.withProcess (process : Process World) :
    PrimOutcome World → PrimOutcome World
  | .values vals _ trace => .values vals process trace
  | .failed exception _ trace => .failed exception process trace
  | .malformed => .malformed

private theorem arithmetic_withProcess (f : Int → Int → Int)
    (before after : Process World) (args : List FullVal) :
    (arithmetic f before args).withProcess after = arithmetic f after args := by
  unfold arithmetic
  split <;> rfl

private theorem divRem_withProcess (rem raw : Bool)
    (before after : Process World) (args : List FullVal) :
    (divRem rem raw before args).withProcess after = divRem rem raw after args := by
  unfold divRem
  split <;> first
    | rfl
    | split <;> first
      | rfl
      | split <;> rfl

private theorem Prim.eval_numbered_withProcess (op : Prim) (eligible : op.valueNumberable = true)
    (runtime : Runtime World) (caller : Nat) (before after : Process World) (args : List FullVal) :
    (op.eval runtime caller before args).withProcess after = op.eval runtime caller after args := by
  cases op <;> simp only [Prim.valueNumberable, Bool.false_eq_true] at eligible
  case add => exact arithmetic_withProcess _ before after args
  case sub => exact arithmetic_withProcess _ before after args
  case mul => exact arithmetic_withProcess _ before after args
  case intDiv => exact divRem_withProcess _ _ before after args
  case intRem => exact divRem_withProcess _ _ before after args
  all_goals simp only [Prim.eval, evalIndependent]
  all_goals
    split
    all_goals first | contradiction | rfl | (split <;> rfl)

/-- A successful numbered expression can be replayed after unrelated
process activity, because its result depends only on its operands. -/
theorem Prim.replay_numbered_success (op : Prim) (eligible : op.valueNumberable = true)
    (runtime : Runtime World) (caller : Nat) (before after : Process World)
    (args values : List FullVal)
    (success : op.eval runtime caller before args = .values values before []) :
    op.eval runtime caller after args = .values values after [] := by
  rw [← op.eval_numbered_withProcess eligible runtime caller before after args, success]
  rfl

private def outcomeHeapMono (H : Nat) : PrimOutcome World → Prop
  | .values _ p _ => H ≤ p.heap.size
  | .failed _ p _ => H ≤ p.heap.size
  | .malformed => True

private theorem consume_heap_mono (proc : Process World) (ref : FullVal)
    (width : MatchCtx → Option Nat) (read : BitSlice → List FullVal) :
    outcomeHeapMono proc.heap.size (consume proc ref width read) := by
  unfold consume
  split
  · split
    · simp [outcomeHeapMono]
    · simp [outcomeHeapMono]
  · simp [outcomeHeapMono]

private theorem arithmetic_heap_mono (f : Int → Int → Int) (proc : Process World) (args : List FullVal) :
    outcomeHeapMono proc.heap.size (arithmetic f proc args) := by
  unfold arithmetic
  split <;> simp [outcomeHeapMono]

private theorem divRem_heap_mono (isRem raw : Bool) (proc : Process World) (args : List FullVal) :
    outcomeHeapMono proc.heap.size (divRem isRem raw proc args) := by
  unfold divRem
  split <;> (try split) <;> (try split) <;> simp [outcomeHeapMono]

private theorem mapGetMany_heap_mono (extract : Bool) (proc : Process World) (args : List FullVal) :
    outcomeHeapMono proc.heap.size (mapGetMany extract proc args) := by
  unfold mapGetMany
  cases args with
  | nil => simp [outcomeHeapMono]
  | cons v rest =>
    cases v <;> simp only [outcomeHeapMono]
    all_goals try exact Nat.le_refl _
    cases rest.mapM (mapGet _) <;> simp

private theorem mapPutMany_heap_mono (exactOnly : Bool) (proc : Process World)
    (entries : List (FullVal × FullVal)) (args : List FullVal) :
    outcomeHeapMono proc.heap.size (mapPutMany exactOnly proc entries args) := by
  match args with
  | [] => unfold mapPutMany; simp [outcomeHeapMono]
  | [_] => unfold mapPutMany; simp [outcomeHeapMono]
  | a :: b :: tail =>
    unfold mapPutMany
    split
    · simp [outcomeHeapMono]
    · exact mapPutMany_heap_mono exactOnly proc _ tail
  termination_by args.length

private theorem floatArith_heap_mono (op : FloatOp) (proc : Process World) (a b : UInt64) :
    outcomeHeapMono proc.heap.size (floatArith op proc a b) := by
  unfold floatArith
  dsimp only
  split
  · split
    · simp [outcomeHeapMono]
    · split <;> simp [outcomeHeapMono]
  · trivial

private theorem evalIndependent_heap_mono_outcome (runtime : Runtime World) (proc : Process World)
    (op : Prim) (args : List FullVal) :
    outcomeHeapMono proc.heap.size (evalIndependent runtime proc op args) := by
  unfold evalIndependent
  split
  all_goals first
    | exact Nat.le_refl _
    | trivial
    | exact consume_heap_mono proc _ _ _
    | exact arithmetic_heap_mono _ proc _
    | exact divRem_heap_mono _ _ proc _
    | exact mapGetMany_heap_mono _ proc _
    | exact mapPutMany_heap_mono _ proc _ _
    | exact floatArith_heap_mono _ proc _ _
    | ((try dsimp only); (try split) <;> (try split) <;> (try split) <;> simp [outcomeHeapMono])

/-- Every `Prim.eval` outcome preserves or grows `process.heap.size`. -/
protected theorem Prim.eval_heap_mono (runtime : Runtime World) (caller : Nat) (proc : Process World)
    (op : Prim) (args : List FullVal) :
    (∀ defs proc' tr, Prim.eval runtime caller proc op args = .values defs proc' tr →
      proc.heap.size ≤ proc'.heap.size) ∧
    (∀ exc proc' tr, Prim.eval runtime caller proc op args = .failed exc proc' tr →
      proc.heap.size ≤ proc'.heap.size) := by
  have hmono : outcomeHeapMono proc.heap.size (Prim.eval runtime caller proc op args) := by
    unfold Prim.eval
    split
    · repeat (first | exact Nat.le_refl _ | trivial | split)
    · repeat (first | exact Nat.le_refl _ | trivial | split)
    · unfold Runtime.callBif; dsimp only; split <;> exact Nat.le_refl _
    · unfold Runtime.callBif; dsimp only; split <;> exact Nat.le_refl _
    · exact evalIndependent_heap_mono_outcome runtime proc op args
  exact ⟨fun defs proc' tr h => by rw [h] at hmono; exact hmono,
    fun exc proc' tr h => by rw [h] at hmono; exact hmono⟩

/-- A successful `Prim.eval` of `.bsStartMatch` always yields a single live `.matchCtx addr`
with `addr < proc'.heap.size`. -/
protected theorem Prim.eval_bsStartMatch_live (runtime : Runtime World) (caller : Nat)
    (proc : Process World) (args defs : List FullVal) (proc' : Process World) (tr : Trace)
    (h : Prim.eval runtime caller proc .bsStartMatch args = .values defs proc' tr) :
    ∃ addr, defs = [.matchCtx addr] ∧ addr < proc'.heap.size := by
  unfold Prim.eval evalIndependent at h
  cases args with
  | nil => simp at h
  | cons v rest =>
    cases rest with
    | cons _ _ => simp at h
    | nil =>
      cases v with
      | bitstring slice =>
        simp at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨proc.heap.size, rfl, by simp⟩
      | matchCtx addr =>
        dsimp only at h
        unfold getCtx at h
        cases hget : proc.heap[addr]? with
        | none => simp [hget] at h
        | some ctx =>
          simp only [hget, Option.map_some, Option.isSome_some, ↓reduceIte, PrimOutcome.values.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨addr, rfl, (Array.getElem?_eq_some_iff.mp hget).1⟩
      | _ =>
        dsimp only at h
        unfold getCtx at h
        simp at h

end BeamcProofs.Spec
