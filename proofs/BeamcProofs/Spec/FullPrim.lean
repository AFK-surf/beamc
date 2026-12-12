import BeamcProofs.Spec.FullRuntime
import BeamcProofs.Spec.FullBinary
import BeamcProofs.Spec.FullCompare
import BeamcProofs.Spec.FullValueOrder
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
  48/52/56/57/58 as `LiftGuard.SourceGuard` rows, whose step is this decision
  (`LiftGuard.TypeGuard.toTest`); CoreSSA type tests share it as well. -/
  | atom
  /-- `is_nil` 52 (`instrs.tab:993-997`). -/
  | nil
  /-- `is_nonempty_list` 56 (`instrs.tab:881-886`). -/
  | nonEmptyList
  /-- `is_tuple` 57 (`instrs.tab:1042-1046`). -/
  | tuple
  /-- `is_map` 156's type part (`instrs.tab:987-991`). -/
  | map
  /-- `test_arity` 58 (`instrs.tab:1055-1059`): a tuple of exactly `arity`
  elements. The emulator reads the header word without a tag check, so a
  non-tuple operand is undefined (S-ARITY), as for `ExtPrim.tupleArity`. -/
  | testArity (arity : Nat)
  deriving Repr

/-- A `.legacy` fun only arises from embedding a core `Spec.Val` (`FullVal.ofVal`);
no FullBeam instruction creates one, and calling it is stuck as well
(`FullMachine` `callFun`). It carries no arity, so `is_function/2` on it is left
undefined. SPEC-UNMODELED: legacy fun arity. -/
private def funArity : FunRef → Option Nat
  | .local _ _ arity | .exported _ _ arity => some arity
  | .legacy _ => none

/-- `none` marks an operand outside the instruction's domain. Raw `.bool`, `.i64`
and `.f64` values are outside it: a `Term` register holds booleans as atoms
(S-BOOLREP, `FullVal.TermShape`), and once the wf rule that a `TypeTest` operand is
a `Term` and K2's `RegsTyped` are in, such an operand is unreachable. A match
context and a raw stacktrace are not terms either. -/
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
    | .testArity arity, .tuple fields => some (fields.length == arity)
    | .testArity _, _ => none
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

-- F-B: bitstring group.
/-- `system_limit`, preassigned by the compiler ABI (`beamc_core::abi::ATOM_SYSTEM_LIMIT`). -/
def atomSystemLimit : Nat := 17

/-- The exception of a failed `bs_create_bin`: `system_limit` when the first
failing segment size is too large, `badarg` otherwise. -/
def bsCreateBinFailure (segments : List BinSegment) (vals : List FullVal) : Exception :=
  if BinSegment.systemLimit segments vals then ⟨.error, .atom atomSystemLimit, .nil⟩
  else ⟨.error, .atom atomBadarg, .nil⟩

/-- Encodings read by `bs_get_utf8`/`bs_get_utf16`/`bs_get_utf32` and their skips. -/
inductive UtfEncoding where
  | utf8
  | utf16 (endian : Endian)
  | utf32 (endian : Endian)
  deriving Repr

-- F-B: tuple and record group.
/-- The record an access names, as the compiler's `RECORD_REF_ANY`,
`RECORD_REF_LOCAL` and `RECORD_REF_EXTERNAL`: any record (`'_'`), a record of
this name from any module (an atom id, `erl_get_local_record_field`,
`erl_record.c:470`), or an exported record of a module (a `{M, N}` id,
`erl_get_record_field`, `erl_record.c:512`). -/
inductive RecordRef where
  | any
  | local (nameAtom : Nat)
  | external (modAtom nameAtom : Nat)
  deriving Repr

def RecordRef.admits : RecordRef → Nat → Nat → RecordVisibility → Bool
  | .any, _, _, _ => true
  | .local n, _, nameAtom, _ => nameAtom == n
  | .external m n, modAtom, nameAtom, visibility =>
    modAtom == m && nameAtom == n && visibility == .exportedFields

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
  /-- `is_float`; `boxed` selects the result representation (`FullVal.ofBool`): the atom
  `true` / `false` for a `Term` destination, the raw `.bool` for a `Bool` one. -/
  | isFloat (boxed : Bool)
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
  -- F-B: bitstring group.
  /-- Read one code point from a match context; `skip` discards it. -/
  | bsGetUtf (encoding : UtfEncoding) (skip : Bool)
  /-- `bs_get_float2`: read a 16-, 32- or 64-bit IEEE float as a float term. -/
  | bsGetFloat (unit : Nat) (endian : Endian)
  /-- `bs_get_binary2` with the literal size `all`: the rest of the bits,
  whose length must be a multiple of the unit, without moving the position
  (`i_bs_get_binary_all2` as the JIT lowers it). -/
  | bsGetBinaryAll (unit : Nat)
  -- F-B: tuple and record group.
  /-- `set_tuple_element`: replace one element of a tuple in its register. -/
  | tupleSet (index : Nat)
  /-- `get_record_field`: read one field of a native record. -/
  | getRecordField (ref : RecordRef) (field : Nat)
  /-- `put_record` with the wildcard id: update fields of any native record. -/
  | updateNativeRecord (keys : List Nat)
  /-- `put_record` creation with a `{M, N}` id (`erl_create_native_record`,
  `erl_record.c:344`): the declaration of `(M, N)` if it is exported, resolved
  when the program is linked; `none` raises `{badrecord, {M, N}}`.
  Closed world: OTP resolves `{M, N}` against the modules loaded when the instruction
  runs; this semantics resolves it against every module of the program, as if all were
  loaded (the AOT build links the whole program). -/
  | createRecord (layout : Option RecordLayout) (modAtom nameAtom : Nat) (keys : List Nat)
  /-- A `{M, N}` creation of another module's record before the whole program is linked.
  It occurs only in single-module decoding: `LiftSourceNames.projectModules` replaces every
  one by `createRecord` (`LiftSourceNames.projectModules_no_pending`). It has no semantics
  (stuck). -/
  | createRecordPending (modAtom nameAtom : Nat) (keys : List Nat)
  /-- Checked `Term` arithmetic with a failure edge (CoreSSA `overflow: Some e`, production
  `mach.rs` `sel_arith_term`): the fixnum fast path only. Two fixnum operands whose exact
  result is a fixnum give that result; every other operand pair, floats and bignums
  included, takes the failure edge.
  This is IR semantics, defined by the production backend, not an OTP specification: the
  failure edge must lead to the slow path (the full `erlang:+` / `-` / `*`), and that is the
  obligation of the soundness proofs of the passes that produce or keep this row.
  The exception value is never read: `CoreToFullSsa.arith` selects `fixnumChecked` only for a
  row with a failure edge, so its `PrimBlock.failBlock` is `some target`, and `FullSsa.execPrim`
  on `.failed` with `some target` jumps to `target` without binding or raising the exception. -/
  | fixnumChecked (op : I64Op)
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

/-- A size operand read at run time must be an integer (OTP 29.1.2
`BS_GET_FIELD_SIZE`, `emu/bs_instrs.tab`); an atom `all` in a register
fails. Only a literal `all` selects the rest of the bits, which the
loader turns into `i_bs_get_binary_all2` (see `Prim.bsGetBinaryAll`). -/
private def binaryWidth (_runtime : Runtime World) (size : FullVal) (unit : Nat) (_ctx : MatchCtx) :
    Option Nat :=
  segmentWidth size unit

private def mapGet (entries : List (FullVal × FullVal)) (key : FullVal) : Option FullVal :=
  entries.findSome? fun (k, v) => if k.exactEq key then some v else none

/-- Replace the value of the binding whose key is `=:=` to `key`. -/
private def mapReplace (entries : List (FullVal × FullVal)) (key value : FullVal) :
    List (FullVal × FullVal) :=
  match entries with
  | [] => []
  | (k, v) :: rest =>
    if k.exactEq key then (k, value) :: rest else (k, v) :: mapReplace rest key value

/-- `Map#{key => value}`. Bindings stay ascending in `FullVal.keyCmp`, the one representation
of a map (`FullVal.MapSorted`, `FullValueOrder.lean`): a key `=:=` to a bound key keeps that
binding's place and takes the new value, a new key is inserted in order. -/
private def mapPut (entries : List (FullVal × FullVal)) (key value : FullVal) :
    List (FullVal × FullVal) :=
  if entries.any (fun kv => kv.1.exactEq key) then mapReplace entries key value
  else FullVal.insertKey key value entries

private theorem mapReplace_fst : ∀ (entries : List (FullVal × FullVal)) (key value : FullVal),
    (mapReplace entries key value).map Prod.fst = entries.map Prod.fst
  | [], _, _ => rfl
  | (k, v) :: rest, key, value => by
    simp only [mapReplace]; split <;> simp [mapReplace_fst rest key value]

private theorem mapReplace_sorted {key value : FullVal} (hv : FullVal.MapSorted value) :
    ∀ {entries : List (FullVal × FullVal)}, FullVal.MapSortedPairs entries →
      FullVal.MapSortedPairs (mapReplace entries key value)
  | [], _ => trivial
  | (k, v) :: rest, ⟨h₁, h₂, h₃⟩ => by
    simp only [mapReplace]; split
    · exact ⟨h₁, hv, h₃⟩
    · exact ⟨h₁, h₂, mapReplace_sorted hv h₃⟩

/-- `mapPut` keeps a map sorted. -/
private theorem mapPut_sorted {entries : List (FullVal × FullVal)} {key value : FullVal}
    (asc : FullVal.KeysAsc entries) (sorted : FullVal.MapSortedPairs entries)
    (hk : FullVal.MapSorted key) (hv : FullVal.MapSorted value) :
    FullVal.KeysAsc (mapPut entries key value) ∧ FullVal.MapSortedPairs (mapPut entries key value) := by
  unfold mapPut; split
  · refine ⟨?_, mapReplace_sorted hv sorted⟩
    rw [FullVal.keysAsc_iff, mapReplace_fst, ← FullVal.keysAsc_iff]; exact asc
  · exact ⟨FullVal.insertKey_asc asc, FullVal.insertKey_sorted hk hv sorted⟩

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

/-- The least atom id of a list. OTP walks record keys in flatmap key order,
which orders atoms by their atom-table index (`erts_cmp_flatmap_keys`,
`erts/emulator/beam/erl_utils.h:267`); the first offending key it meets is
therefore the one with the least index. -/
private def leastAtom : List Nat → Option Nat
  | [] => none
  | k :: ks => some ((leastAtom ks).elim k (min k))

/-- `{Tag, {{Module, Name}, Field}}` as raised by `erl_record.c`. -/
private def recordFieldError (tag modAtom nameAtom field : Nat) : Exception :=
  ⟨.error, .tuple [.atom tag, .tuple [.tuple [.atom modAtom, .atom nameAtom], .atom field]], .nil⟩

private def givenValue (keys : List Nat) (values : List FullVal) (key : Nat) : Option FullVal :=
  ((keys.zip values).find? (·.1 == key)).map Prod.snd

/-- OTP 29.1.2 `erl_update_native_record` (`erl_record.c`): a key that is
not a field raises `{badfield, {{M, N}, K}}`; the other fields keep their
values. -/
private def updateFields (badfield modAtom nameAtom : Nat)
    (fields : List (Nat × FullVal)) (keys : List Nat) (values : List FullVal) :
    Except Exception (List (Nat × FullVal)) :=
  match leastAtom (keys.filter fun key => !fields.any (·.1 == key)) with
  | some key => .error (recordFieldError badfield modAtom nameAtom key)
  | none => .ok (fields.map fun (key, old) => (key, (givenValue keys values key).getD old))

/-- OTP 29.1.2 `erl_create_local_native_record` (`erl_record.c`): an unknown
key raises `{badfield, …}`, which takes priority over a field without a
default that was not given, `{novalue, {{M, N}, F}}`. -/
private def createFields (layout : RecordLayout) (badfield novalue : Nat) (keys : List Nat)
    (values : List FullVal) : Except Exception (List (Nat × FullVal)) :=
  match leastAtom (keys.filter fun key => !layout.defaults.any (·.1 == key)) with
  | some key => .error (recordFieldError badfield layout.modAtom layout.nameAtom key)
  | none =>
    let missing := layout.defaults.filterMap fun (key, default) =>
      if default.isNone && !keys.contains key then some key else none
    match leastAtom missing with
    | some key => .error (recordFieldError novalue layout.modAtom layout.nameAtom key)
    | none => .ok (layout.defaults.map fun (key, default) =>
        (key, ((givenValue keys values key).orElse fun _ => default).getD .nil))

private def updateTuple : List FullVal → List Nat → List FullVal → Option (List FullVal)
  | fields, [], [] => some fields
  | fields, i :: indices, value :: values =>
    if i < fields.length then updateTuple (fields.set i value) indices values else none
  | _, _, _ => none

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

theorem mixedArithmetic_float {op : FloatOp} {f : Int → Int → Int} {a b : FullVal}
    (notInts : ¬ ∃ x y, a = .int x ∧ b = .int y) : mixedArithmetic op f a b = mixedFloat op a b := by
  unfold mixedArithmetic
  split
  · exact absurd ⟨_, _, rfl, rfl⟩ notInts
  · rfl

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

/-- A non-number operand makes mixed arithmetic fail. -/
theorem mixedArithmetic_none_of_nonNumber {op : FloatOp} {f : Int → Int → Int} {a b : FullVal}
    (bad : numberDouble a = none ∨ numberDouble b = none) : mixedArithmetic op f a b = none := by
  unfold mixedArithmetic
  split
  · simp [numberDouble] at bad
  · unfold mixedFloat
    rcases bad with bad | bad
    · rw [bad]
    · rw [bad]
      cases numberDouble a with
      | none => rfl
      | some x => cases x <;> rfl

/-- The float operation that mixed arithmetic uses for an `I64Op`. -/
def I64Op.floatOp : I64Op → FloatOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul

theorem mixedFloat_comm {op : FloatOp} (commutative : op = .add ∨ op = .mul) (a b : FullVal) :
    mixedFloat op a b = mixedFloat op b a := by
  unfold mixedFloat
  generalize numberDouble a = da
  generalize numberDouble b = db
  rcases da with _ | _ | x <;> rcases db with _ | _ | y
  all_goals try rfl
  have swap : Sim.F64.binWord op.bin (BitVec.ofNat 64 x.toNat) (BitVec.ofNat 64 y.toNat) =
      Sim.F64.binWord op.bin (BitVec.ofNat 64 y.toNat) (BitVec.ofNat 64 x.toNat) := by
    rcases commutative with rfl | rfl
    · exact Sim.F64.binWord_add_comm _ _
    · exact Sim.F64.binWord_mul_comm _ _
  simp only [swap]

theorem mixedArithmetic_comm {op : FloatOp} {f : Int → Int → Int}
    (fComm : ∀ x y, f x y = f y x) (commutative : op = .add ∨ op = .mul) (a b : FullVal) :
    mixedArithmetic op f a b = mixedArithmetic op f b a := by
  by_cases ints : ∃ x y, a = .int x ∧ b = .int y
  · obtain ⟨x, y, rfl, rfl⟩ := ints
    simp only [mixedArithmetic, fComm x y]
  · have swapped : ¬ ∃ x y, b = .int x ∧ a = .int y :=
      fun ⟨x, y, hb, ha⟩ => ints ⟨y, x, ha, hb⟩
    rw [mixedArithmetic_float ints, mixedArithmetic_float swapped]
    exact mixedFloat_comm commutative a b

/-- The fixnum fast path of checked `Term` arithmetic. -/
def fixnumArith (op : I64Op) : FullVal → FullVal → Option FullVal
  | .int a, .int b =>
    if fixMin ≤ a ∧ a ≤ fixMax ∧ fixMin ≤ b ∧ b ≤ fixMax ∧
        fixMin ≤ op.eval a b ∧ op.eval a b ≤ fixMax then
      some (.int (op.eval a b))
    else none
  | _, _ => none

theorem fixnumArith_some {op : I64Op} {a b : FullVal} {value : FullVal}
    (h : fixnumArith op a b = some value) :
    ∃ x y, a = .int x ∧ b = .int y ∧ value = .int (op.eval x y) ∧
      fixMin ≤ x ∧ x ≤ fixMax ∧ fixMin ≤ y ∧ y ≤ fixMax ∧
      fixMin ≤ op.eval x y ∧ op.eval x y ≤ fixMax := by
  unfold fixnumArith at h
  split at h
  · split at h
    · rename_i x y range
      cases h
      exact ⟨x, y, rfl, rfl, rfl, range⟩
    · cases h
  · cases h

/-- The boxed primitive that implements an `I64Op` on terms. -/
def I64Op.boxedPrim : I64Op → Prim
  | .add => .add
  | .sub => .sub
  | .mul => .mul

private def fixnumCheckedOutcome (op : I64Op) (process : Process World) :
    List FullVal → PrimOutcome World
  | [a, b] =>
    match fixnumArith op a b with
    | some value => .values [value] process
    | none => .failed ⟨.error, .atom atomBadarith, .nil⟩ process
  | _ => .malformed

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

private theorem pow64_le_bound (k : Nat) (small : k ≤ 64 * bigArityMax) :
    2 ^ k ≤ 2 ^ (64 * bigArityMax) :=
  Nat.pow_le_pow_right (by decide) small

theorem intFits_of_lt {n : Int} (small : n.natAbs < 2 ^ 64) : intFits n = true :=
  (intFits_iff n).mpr (Nat.lt_of_lt_of_le small (pow64_le_bound 64 (by simp [bigArityMax])))

theorem intFits_of_lt_pow127 {n : Int} (small : n.natAbs < 2 ^ 127) : intFits n = true :=
  (intFits_iff n).mpr (Nat.lt_of_lt_of_le small (pow64_le_bound 127 (by simp [bigArityMax])))

theorem int64_natAbs_le (x : Int64) : x.toInt.natAbs ≤ 2 ^ 63 := by
  have lo := BitVec.le_toInt x.toBitVec
  have hi := BitVec.toInt_lt (x := x.toBitVec)
  have same : x.toInt = x.toBitVec.toInt := rfl
  rw [← same] at lo hi
  norm_num at lo hi ⊢
  omega

/-- `+ - *` on two integers of at most 64 bits is an integer term. -/
theorem intFits_op_of_bounded (op : I64Op) {x y : Int} (hx : x.natAbs ≤ 2 ^ 63)
    (hy : y.natAbs ≤ 2 ^ 63) : intFits (op.eval x y) = true := by
  apply intFits_of_lt_pow127
  cases op
  · have sum := Int.natAbs_add_le x y
    simp only [I64Op.eval]
    norm_num at hx hy ⊢
    omega
  · have diff := Int.natAbs_sub_le x y
    simp only [I64Op.eval]
    norm_num at hx hy ⊢
    omega
  · simp only [I64Op.eval, Int.natAbs_mul]
    have prod := Nat.mul_le_mul hx hy
    have : (2 : Nat) ^ 63 * 2 ^ 63 < 2 ^ 127 := by norm_num
    omega

/-- `+ - *` on two 64-bit integers is an integer term. -/
theorem intFits_int64_op (op : I64Op) (x y : Int64) : intFits (op.eval x.toInt y.toInt) = true :=
  intFits_op_of_bounded op (int64_natAbs_le x) (int64_natAbs_le y)

/-- The outcome of `+ - *` from OTP mixed arithmetic: an integer result that is not a term
raises `system_limit`, no result raises `badarith`. -/
def arithOutcome (process : Process World) : Option FullVal → PrimOutcome World
  | some (.int r) =>
    if intFits r then .values [.int r] process
    else .failed ⟨.error, .atom atomSystemLimit, .nil⟩ process
  | some value => .values [value] process
  | none => .failed ⟨.error, .atom atomBadarith, .nil⟩ process

/-- A fixnum is an integer term. -/
theorem intFits_of_fixnum {z : Int} (lo : fixMin ≤ z) (hi : z ≤ fixMax) : intFits z = true := by
  apply intFits_of_lt
  simp only [fixMin, fixMax] at lo hi
  omega

/-- The outcome of mixed arithmetic on two integers whose result is a term. -/
theorem arithOutcome_int {process : Process World} {r : Int} (fits : intFits r = true) :
    arithOutcome process (some (.int r)) = .values [.int r] process := by
  simp only [arithOutcome, fits, ite_true]

/-- `arithOutcome` without the process: the result value, or the exception it raises. -/
def arithClass : Option FullVal → Except Exception FullVal
  | some (.int r) =>
    if intFits r then .ok (.int r) else .error ⟨.error, .atom atomSystemLimit, .nil⟩
  | some value => .ok value
  | none => .error ⟨.error, .atom atomBadarith, .nil⟩

theorem arithOutcome_eq_class (process : Process World) (r : Option FullVal) :
    arithOutcome process r =
      match arithClass r with
      | .ok value => .values [value] process
      | .error exception => .failed exception process := by
  rcases r with _ | v
  · rfl
  · cases v
    case int n =>
      cases fits : intFits n <;>
        simp only [arithOutcome, arithClass, fits, Bool.false_eq_true, ↓reduceIte]
    all_goals rfl

/-- A successful mixed-arithmetic outcome returns exactly the computed value. -/
theorem arithOutcome_values {process next : Process World} {r : Option FullVal}
    {results : List FullVal} {trace : Trace}
    (h : arithOutcome process r = .values results next trace) :
    ∃ v, r = some v ∧ results = [v] ∧ next = process ∧ trace = [] := by
  rcases r with _ | v
  · cases h
  · refine ⟨v, rfl, ?_⟩
    cases v
    case int n =>
      cases fits : intFits n <;>
        simp only [arithOutcome, fits, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩
    all_goals (cases h; exact ⟨rfl, rfl, rfl⟩)

private def arithmetic (op : FloatOp) (f : Int → Int → Int) (process : Process World) :
    List FullVal → PrimOutcome World
  | [a, b] => arithOutcome process (mixedArithmetic op f a b)
  | _ => .malformed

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

/-- The octet at index `i` of `bits`, if all of its bits are present. -/
private def octet (bits : List Bool) (i : Nat) : Option Nat :=
  if 8 * (i + 1) ≤ bits.length then some (BitSlice.mk ((bits.drop (8 * i)).take 8)).unsigned
  else none

private def continuation (byte : Nat) : Bool := byte / 64 == 2

/-- OTP 29.1.2 `erts_bs_get_utf8` (`erts/emulator/beam/erl_bits.c:2129`):
the lead byte selects the length (`C2`–`DF`: 2, `E0`–`EF`: 3, `F0`–`F7`: 4,
`80`–`C1` and `F8`–`FF` invalid), every following byte must be a
continuation byte, overlong 3- and 4-byte forms (`E0` followed by less than
`A0`, `F0` followed by less than `90`), surrogates and values above
`10FFFF` are rejected. Returns the code point and the bits consumed. -/
def utf8Decode (bits : List Bool) : Option (Nat × Nat) := do
  let b0 ← octet bits 0
  if b0 < 0x80 then return (b0, 8)
  else if b0 < 0xC2 then none
  else if b0 < 0xE0 then
    let a ← octet bits 1
    if !continuation a then none else
    return ((b0 - 0xC0) * 64 + (a - 0x80), 16)
  else if b0 < 0xF0 then
    let a ← octet bits 1
    let b ← octet bits 2
    if !continuation a || !continuation b || (b0 == 0xE0 && a < 0xA0) then none else
    let r := ((b0 - 0xE0) * 64 + (a - 0x80)) * 64 + (b - 0x80)
    if 0xD800 ≤ r ∧ r ≤ 0xDFFF then none else return (r, 24)
  else if b0 < 0xF8 then
    let a ← octet bits 1
    let b ← octet bits 2
    let c ← octet bits 3
    if !continuation a || !continuation b || !continuation c || (b0 == 0xF0 && a < 0x90)
    then none else
    let r := (((b0 - 0xF0) * 64 + (a - 0x80)) * 64 + (b - 0x80)) * 64 + (c - 0x80)
    if r > 0x10FFFF then none else return (r, 32)
  else none

/-- A 16-bit code unit in the given byte order. -/
private def codeUnit16 (bits : List Bool) (i : Nat) (endian : Endian) : Option Nat :=
  if 16 * (i + 1) ≤ bits.length then
    some ((BitSlice.mk ((bits.drop (16 * i)).take 16)).integer endian false).toNat
  else none

/-- OTP 29.1.2 `erts_bs_get_utf16` (`erl_bits.c:2224`): a unit outside
`D800`–`DFFF` is a code point; a high surrogate `D800`–`DBFF` must be
followed by a low surrogate `DC00`–`DFFF`; a lone low surrogate fails. -/
def utf16Decode (endian : Endian) (bits : List Bool) : Option (Nat × Nat) := do
  let w1 ← codeUnit16 bits 0 endian
  if w1 < 0xD800 ∨ 0xDFFF < w1 then return (w1, 16)
  else if 0xDBFF < w1 then none
  else
    let w2 ← codeUnit16 bits 1 endian
    if 0xDC00 ≤ w2 ∧ w2 ≤ 0xDFFF then
      return (((w1 % 1024) * 1024 + w2 % 1024) + 0x10000, 32)
    else none

/-- OTP 29.1.2 `ops.tab`: `bs_get_utf32` reads a 32-bit integer and
`i_bs_validate_unicode_retract` (`emu/bs_instrs.tab`) rejects values that
are not Unicode scalar values, restoring the position. -/
def utf32Decode (endian : Endian) (bits : List Bool) : Option (Nat × Nat) :=
  if 32 ≤ bits.length then
    let v := ((BitSlice.mk (bits.take 32)).integer endian false).toNat
    if v ≤ 0x10FFFF ∧ (v < 0xD800 ∨ 0xDFFF < v) then some (v, 32) else none
  else none

def UtfEncoding.decode : UtfEncoding → List Bool → Option (Nat × Nat)
  | .utf8 => utf8Decode
  | .utf16 endian => utf16Decode endian
  | .utf32 endian => utf32Decode endian

#guard utf8Decode (BitSlice.ofBytes [0xC3, 0xA9]).bits == some (0xE9, 16)
#guard utf8Decode (BitSlice.ofBytes [0xF0, 0x9F, 0x98, 0x80]).bits == some (0x1F600, 32)
#guard utf8Decode (BitSlice.ofBytes [0xE0, 0x80, 0x80]).bits == none
#guard utf8Decode (BitSlice.ofBytes [0xED, 0xA0, 0x80]).bits == none
#guard utf8Decode (BitSlice.ofBytes [0xF4, 0x90, 0x80, 0x80]).bits == none
#guard utf8Decode (BitSlice.ofBytes [0xC3]).bits == none
#guard utf16Decode .big (BitSlice.ofBytes [0xD8, 0x3D, 0xDE, 0x00]).bits == some (0x1F600, 32)
#guard utf16Decode .little (BitSlice.ofBytes [0x3D, 0xD8, 0x00, 0xDE]).bits == some (0x1F600, 32)
#guard utf16Decode .big (BitSlice.ofBytes [0xDC, 0x00]).bits == none
#guard utf32Decode .big (BitSlice.ofBytes [0, 0, 0xD8, 0]).bits == none

/-- Exact widening of a binary16 or binary32 encoding to binary64, or
`none` for an infinity or NaN. -/
private def widenFloat (fractionBits exponentBits raw : Nat) : Option UInt64 :=
  let fraction := raw % 2 ^ fractionBits
  let exponent := (raw / 2 ^ fractionBits) % 2 ^ exponentBits
  let negative := (raw / 2 ^ (fractionBits + exponentBits)) % 2 = 1
  let bias := 2 ^ (exponentBits - 1) - 1
  if exponent = 2 ^ exponentBits - 1 then none
  else
    let significand := if exponent = 0 then fraction else 2 ^ fractionBits + fraction
    let shift : Int := (max exponent 1 : Nat) - (bias : Int) - fractionBits
    let magnitude : Rat :=
      if 0 ≤ shift then Rat.ofInt (Int.ofNat (significand * 2 ^ shift.toNat))
      else mkRat (Int.ofNat significand) (2 ^ shift.natAbs)
    let value := if negative then -magnitude else magnitude
    some (UInt64.ofNat (Sim.F64.rounded value negative).toNat)

/-- OTP 29.1.2 `i_bs_get_float2` (`emu/bs_instrs.tab`) and
`erts_bs_get_float_2` (`erl_bits.c:550`): the size must be a small integer
from 0 to 64 before scaling by the unit; zero bits yield `0.0` without
moving; otherwise the width must be 16, 32 or 64, the bits must be present,
and an infinity or NaN fails. -/
def floatDecode (endian : Endian) (width : Nat) (bits : List Bool) : Option (UInt64 × Nat) :=
  if width = 0 then some (0, 0)
  else if width ≤ bits.length then
    let raw := ((BitSlice.mk (bits.take width)).integer endian false).toNat
    match width with
    | 64 => if (raw / 2 ^ 52) % 2048 = 2047 then none else some (UInt64.ofNat raw, 64)
    | 32 => (widenFloat 23 8 raw).map (·, 32)
    | 16 => (widenFloat 10 5 raw).map (·, 16)
    | _ => none
  else none

#guard floatDecode .big 32 (BitSlice.ofBytes [0x3F, 0x80, 0, 0]).bits ==
  some (0x3FF0000000000000, 32)
#guard floatDecode .big 16 (BitSlice.ofBytes [0x80, 0x01]).bits ==
  some (0xBE70000000000000, 16)
#guard floatDecode .big 32 (BitSlice.ofBytes [0x7F, 0x80, 0, 0]).bits == none
#guard floatDecode .big 0 [] == some (0, 0)

/-- Read a value of content-dependent width at the cursor and advance past
it. A failed read leaves the cursor in place. -/
private def consumeDecoded (process : Process World) (ref : FullVal)
    (decode : List Bool → Option (List FullVal × Nat)) : PrimOutcome World :=
  match getCtx process ref with
  | some (address, ctx) =>
    match decode (ctx.slice.bits.drop ctx.position) with
    | some (values, width) =>
      match ctx.seek (ctx.position + width) with
      | some next => .values values { process with heap := process.heap.set! address next }
      | none => .failed badarg process
    | none => .failed badarg process
  | none => .failed badarg process

/-- `bs_get_float2` with its size operand. -/
private def bsGetFloatAt (process : Process World) (ref size : FullVal) (unit : Nat)
    (endian : Endian) : PrimOutcome World :=
  match size with
  | .int n =>
    if 0 ≤ n ∧ n ≤ 64 then
      consumeDecoded process ref fun bits =>
        (floatDecode endian (n.toNat * unit) bits).map fun (value, width) =>
          ([.floatBits value], width)
    else .failed badarg process
  | _ => .failed badarg process

@[simp] private def evalIndependent (runtime : Runtime World) (process : Process World) :
    Prim → List FullVal → PrimOutcome World
  | .move, [value] => .values [value] process
  | .discard, [_] => .values [] process
  | .add, args => arithmetic .add (· + ·) process args
  | .sub, args => arithmetic .sub (· - ·) process args
  | .mul, args => arithmetic .mul (· * ·) process args
  | .fixnumChecked op, args => fixnumCheckedOutcome op process args
  | .intDiv raw, args => divRem false raw process args
  | .intRem raw, args => divRem true raw process args
  | .makeTuple, args => .values [.tuple args] process
  | .tupleGet index, [.tuple values] =>
    match values[index]? with
    | some value => .values [value] process
    | none => .malformed
  | .consHead, [.cons head _] => .values [head] process
  | .consTail, [.cons _ tail] => .values [tail] process
  | .isFloat boxed, [.floatBits _] => .values [FullVal.ofBool boxed true] process
  | .isFloat boxed, [_] => .values [FullVal.ofBool boxed false] process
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
  -- OTP's `beam_validator` admits `bs_ensure_at_least`, `bs_ensure_exactly`, `bs_test_unit` and
  -- the `ensure` commands of `bs_match` only on a match context (`#t_bs_context{}`), so a
  -- non-context here is undefined at the source and is `.malformed` (a stuck source, which the top
  -- premise `SafeFrom` excludes). A `.beam` the validator never checked may then differ (the
  -- compiled code raises where a fail label would be taken), which undefined behaviour allows.
  -- `bsStartMatch` on a non-context keeps OTP's `badarg`: a fail label is legal there.
  | .bsEnsure width unit, [ref] =>
    match getCtx process ref with
    | none => .malformed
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
    | none => .failed (bsCreateBinFailure segments vals) process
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
  -- F-B: bitstring group.
  | .bsGetUtf encoding skip, [ref] =>
    consumeDecoded process ref fun bits =>
      (encoding.decode bits).map fun (cp, width) => (if skip then [] else [.int cp], width)
  | .bsGetFloat unit endian, [ref, size] => bsGetFloatAt process ref size unit endian
  -- The OTP 29.1.2 JIT lowers `i_bs_get_binary_all2` to `ensure_at_least 0 Unit`
  -- followed by `get_tail` (`jit/x86/instr_bs.cpp`, `emit_i_bs_get_binary_all2`):
  -- the rest is read and the position stays where it was.
  | .bsGetBinaryAll unit, [ref] =>
    match getCtx process ref with
    | some (_, ctx) =>
      if ctx.remaining % max 1 unit = 0 then
        .values [.bitstring ⟨ctx.slice.bits.drop ctx.position⟩] process
      else .failed badarg process
    | none => .failed badarg process
  -- F-B: tuple and record group. `set_tuple_element` relies on
  -- `beam_validator` for a tuple and an index in range. OTP writes the element in
  -- place; the compiler emits it only on a tuple it has just built and that nothing
  -- else references yet, so a functional update is observably the same. The beamc
  -- runtime (`beamrt` `OP_TUPLE_SET_ELEMENT`) copies the tuple, which agrees.
  | .tupleSet index, [.tuple values, value] =>
    if index < values.length then .values [.tuple (values.set index value)] process
    else .malformed
  -- OTP 29.1.2 `erl_get_record_field` / `erl_get_local_record_field`.
  | .getRecordField ref field, [value] =>
    match value with
    | .record modAtom nameAtom visibility fields =>
      if ref.admits modAtom nameAtom visibility then
        match fields.find? (·.1 == field) with
        | some (_, found) => .values [found] process
        | none => .failed (recordFieldError runtime.badfieldAtom modAtom nameAtom field) process
      else .failed (taggedError atomBadrecord value) process
    | _ => .failed (taggedError atomBadrecord value) process
  -- `erl_update_native_record` ignores the id; the compiler tests the operand first.
  | .createRecord layout modAtom nameAtom keys, values =>
    if values.length = keys.length then
      match layout with
      | some layout =>
        match createFields layout runtime.badfieldAtom runtime.novalueAtom keys values with
        | .ok fields =>
          .values [.record layout.modAtom layout.nameAtom layout.visibility fields] process
        | .error exception => .failed exception process
      | none => .failed (taggedError atomBadrecord (.tuple [.atom modAtom, .atom nameAtom])) process
    else .malformed
  | .updateNativeRecord keys, .record modAtom nameAtom visibility fields :: values =>
    if values.length = keys.length then
      match updateFields runtime.badfieldAtom modAtom nameAtom fields keys values with
      | .ok updated => .values [.record modAtom nameAtom visibility updated] process
      | .error exception => .failed exception process
    else .malformed
  | _, _ => .malformed

/-- Module identity is observable only to caller-sensitive BIF dispatch and
operations that access native record fields. -/
def Prim.eval (runtime : Runtime World) (caller : Nat) (process : Process World)
    (op : Prim) (args : List FullVal) : PrimOutcome World :=
  match op with
  | .putRecord layout create keys =>
    match create, args with
    | true, vals =>
      if vals.length ≠ keys.length then .malformed
      else if layout.accessible caller then
        match createFields layout runtime.badfieldAtom runtime.novalueAtom keys vals with
        | .ok fields =>
          .values [.record layout.modAtom layout.nameAtom layout.visibility fields] process
        | .error exception => .failed exception process
      -- Source decoding creates through `putRecord` only by an atom id of the caller's own
      -- module, where the layout is always accessible. OTP's local creation checks no
      -- accessibility, so this branch has no OTP counterpart: stuck, as `tupleSet` is out of range.
      else .malformed
    -- OTP 29.1.2 `erl_update_native_record` (`erl_record.c:381`) ignores the id.
    | false, .record modAtom nameAtom visibility fields :: vals =>
      if vals.length ≠ keys.length then .malformed
      else
        match updateFields runtime.badfieldAtom modAtom nameAtom fields keys vals with
        | .ok updated => .values [.record modAtom nameAtom visibility updated] process
        | .error exception => .failed exception process
    | false, value :: _ => .failed (taggedError atomBadrecord value) process
    | false, [] => .malformed
  | .getRecordElements keys =>
    match args with
    -- OTP 29.1.2 `erl_get_record_elements` (`erl_record.c:223`) checks neither
    -- the caller nor the exported flag; a missing key takes the failure label.
    | [.record _ _ _ fields] =>
      match keys.mapM (fun key => fields.findSome? fun (k, v) => if k = key then some v else none) with
      | some vals => .values vals process
      | none => .failed badarg process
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

/-- A boxed `is_float` result has the boxed-term shape (`ReprOf .Term`). -/
theorem Prim.isFloat_boxed_shape {runtime : Runtime World} {caller : Nat} {process : Process World}
    {args outputs : List FullVal} {next : Process World} {events : Trace}
    (evaluated : Prim.eval runtime caller process (.isFloat true) args = .values outputs next events) :
    ∀ value ∈ outputs, FullVal.TermShape value := by
  change evalIndependent runtime process (.isFloat true) args = _ at evaluated
  rcases args with _ | ⟨arg, _ | ⟨second, rest⟩⟩
  · simp [evalIndependent] at evaluated
  · cases arg <;> simp only [evalIndependent] at evaluated <;> cases evaluated <;>
      simp [FullVal.ofBool, FullVal.TermShape.atom]
  · cases arg <;> cases second <;> simp [evalIndependent] at evaluated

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

/-- The tail test answers one raw `.bool` whenever it answers. -/
theorem Prim.bsTestTail_values (runtime : Runtime World) (caller : Nat)
    {process : Process World} {width : Nat} {args outs : List FullVal} {after : Process World}
    {trace : Trace} (evaluated : Prim.eval runtime caller process (.bsTestTail width) args =
      .values outs after trace) :
    ∃ value, outs = [.bool value] := by
  rcases args with _ | ⟨ref, _ | ⟨b, rest⟩⟩ <;>
    simp only [Prim.eval, evalIndependent] at evaluated
  all_goals first
    | (cases evaluated; exact ⟨_, rfl⟩)
    | (cases evaluated)
    | (split at evaluated <;> cases evaluated)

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
    .tupleGet .. | .consHead | .consTail | .fixnumChecked .. => true
  | _ => false

private def PrimOutcome.withProcess (process : Process World) :
    PrimOutcome World → PrimOutcome World
  | .values vals _ trace => .values vals process trace
  | .failed exception _ trace => .failed exception process trace
  | .malformed => .malformed

private theorem arithmetic_withProcess (op : FloatOp) (f : Int → Int → Int)
    (before after : Process World) (args : List FullVal) :
    (arithmetic op f before args).withProcess after = arithmetic op f after args := by
  unfold arithmetic
  split
  · unfold arithOutcome
    split
    · split <;> rfl
    all_goals rfl
  · rfl

private theorem fixnumChecked_withProcess (op : I64Op)
    (before after : Process World) (args : List FullVal) :
    (fixnumCheckedOutcome op before args).withProcess after = fixnumCheckedOutcome op after args := by
  unfold fixnumCheckedOutcome
  split
  · split <;> rfl
  · rfl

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
  case add => exact arithmetic_withProcess _ _ before after args
  case sub => exact arithmetic_withProcess _ _ before after args
  case mul => exact arithmetic_withProcess _ _ before after args
  case fixnumChecked => exact fixnumChecked_withProcess _ before after args
  case intDiv => exact divRem_withProcess _ _ before after args
  case intRem => exact divRem_withProcess _ _ before after args
  all_goals simp only [Prim.eval, evalIndependent]
  all_goals
    split
    all_goals first | contradiction | rfl | (split <;> rfl)

/-- `erlang:'+'/2` either returns one value or raises `badarith`, and the
outcome depends only on the operands. -/
theorem Prim.eval_add_cases (a b : FullVal) :
    (∃ r, ∀ {World : Type} (runtime : Runtime World) (caller : Nat) (p : Process World),
      Prim.eval runtime caller p .add [a, b] = .values [r] p []) ∨
    (∃ exc, ∀ {World : Type} (runtime : Runtime World) (caller : Nat) (p : Process World),
      Prim.eval runtime caller p .add [a, b] = .failed exc p []) := by
  cases h : mixedArithmetic .add (· + ·) a b with
  | none =>
    exact .inr ⟨⟨.error, .atom atomBadarith, .nil⟩, fun runtime caller p => by
      simp only [Prim.eval, evalIndependent, arithmetic, h, arithOutcome]⟩
  | some r =>
    by_cases big : ∃ z, r = .int z ∧ intFits z = false
    · obtain ⟨z, rfl, fits⟩ := big
      exact .inr ⟨⟨.error, .atom atomSystemLimit, .nil⟩, fun runtime caller p => by
        simp only [Prim.eval, evalIndependent, arithmetic, h, arithOutcome, fits,
          Bool.false_eq_true, ite_false]⟩
    · refine .inl ⟨r, fun runtime caller p => ?_⟩
      simp only [Prim.eval, evalIndependent, arithmetic, h]
      cases r
      case int z =>
        have fits : intFits z = true := by
          cases hz : intFits z
          · exact absurd ⟨z, rfl, hz⟩ big
          · rfl
        simp only [arithOutcome, fits, ite_true]
      all_goals simp only [arithOutcome]

private theorem arithmetic_values {fop : FloatOp} {f : Int → Int → Int} {process process' : Process World}
    {args results : List FullVal} {trace : Trace}
    (h : arithmetic fop f process args = .values results process' trace) :
    ∃ v, results = [v] ∧ ((∃ z, v = .int z) ∨ ∃ bits, v = .floatBits bits) := by
  unfold arithmetic at h
  split at h
  · rename_i a b
    cases hv : mixedArithmetic fop f a b with
    | none => rw [hv] at h; cases h
    | some v =>
      rw [hv] at h
      unfold mixedArithmetic at hv
      split at hv
      · cases hv
        simp only [arithOutcome] at h
        split at h
        · cases h; exact ⟨_, rfl, .inl ⟨_, rfl⟩⟩
        · cases h
      · obtain ⟨⟨bits, rfl⟩, -, -⟩ := mixedFloat_some hv
        cases h
        exact ⟨_, rfl, .inr ⟨bits, rfl⟩⟩
  · cases h

/-- A successful boxed `+ - *` writes one integer or one float. -/
theorem Prim.eval_boxed_arith_values (runtime : Runtime World) (caller : Nat)
    (process : Process World) (op : I64Op) {args results : List FullVal}
    {process' : Process World} {trace : Trace}
    (h : Prim.eval runtime caller process
      (match op with | .add => Prim.add | .sub => Prim.sub | .mul => Prim.mul) args =
        .values results process' trace) :
    ∃ v, results = [v] ∧ ((∃ z, v = .int z) ∨ ∃ bits, v = .floatBits bits) := by
  cases op <;> simp only [Prim.eval, evalIndependent] at h <;> exact arithmetic_values h

theorem Prim.eval_add_swap (runtime : Runtime World) (caller : Nat) (p : Process World)
    (a b : FullVal) : Prim.eval runtime caller p .add [a, b] = Prim.eval runtime caller p .add [b, a] := by
  have swap := mixedArithmetic_comm (op := .add) (f := (· + ·)) Int.add_comm (.inl rfl) a b
  simp only [Prim.eval, evalIndependent, arithmetic]
  rw [swap]

theorem Prim.eval_mul_swap (runtime : Runtime World) (caller : Nat) (p : Process World)
    (a b : FullVal) : Prim.eval runtime caller p .mul [a, b] = Prim.eval runtime caller p .mul [b, a] := by
  have swap := mixedArithmetic_comm (op := .mul) (f := (· * ·)) Int.mul_comm (.inr rfl) a b
  simp only [Prim.eval, evalIndependent, arithmetic]
  rw [swap]

/-- Where checked `Term` arithmetic stays on its fixnum fast path, the full
Erlang operation returns the same value: the fold that drops the failure edge
relies on it, as it does on `eval_wrapI64_of_checked` for I64. -/
theorem Prim.eval_boxed_of_fixnumChecked {runtime : Runtime World} {caller : Nat}
    {process : Process World} {op : I64Op} {args values : List FullVal} {after : Process World}
    {trace : Trace}
    (checked : Prim.eval runtime caller process (.fixnumChecked op) args =
      .values values after trace) :
    Prim.eval runtime caller process op.boxedPrim args = .values values after trace := by
  change evalIndependent runtime process (.fixnumChecked op) args = _ at checked
  simp only [evalIndependent] at checked
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · cases checked
  · cases checked
  · simp only [fixnumCheckedOutcome] at checked
    split at checked
    · rename_i value fast
      obtain ⟨x, y, rfl, rfl, rfl, -, -, -, -, lo, hi⟩ := fixnumArith_some fast
      cases checked
      have fits := intFits_of_fixnum lo hi
      have boxed : Prim.eval runtime caller process op.boxedPrim [.int x, .int y] =
          arithOutcome process (mixedArithmetic op.floatOp op.eval (.int x) (.int y)) := by
        cases op <;> rfl
      rw [boxed]
      exact arithOutcome_int fits
    · cases checked
  · cases checked

/-- The boxed primitive of an `I64Op` is OTP mixed arithmetic. -/
theorem Prim.eval_boxedPrim (runtime : Runtime World) (caller : Nat) (process : Process World)
    (op : I64Op) (a b : FullVal) :
    Prim.eval runtime caller process op.boxedPrim [a, b] =
      arithOutcome process (mixedArithmetic op.floatOp op.eval a b) := by
  cases op <;> rfl

/-- `+ - *` on two integers whose result is an integer term returns that integer. -/
theorem Prim.eval_boxedPrim_int (runtime : Runtime World) (caller : Nat) (process : Process World)
    (op : I64Op) (left right : Int) (fits : intFits (op.eval left right) = true) :
    Prim.eval runtime caller process op.boxedPrim [.int left, .int right] =
      .values [.int (op.eval left right)] process [] := by
  rw [Prim.eval_boxedPrim]
  exact arithOutcome_int fits

/-- The fast path of checked `Term` arithmetic. -/
theorem Prim.eval_fixnumChecked (runtime : Runtime World) (caller : Nat) (process : Process World)
    (op : I64Op) (a b : FullVal) :
    Prim.eval runtime caller process (.fixnumChecked op) [a, b] =
      match fixnumArith op a b with
      | some value => .values [value] process
      | none => .failed ⟨.error, .atom atomBadarith, .nil⟩ process := rfl

theorem fixnumArith_comm {op : I64Op} (commutative : op = .add ∨ op = .mul) (a b : FullVal) :
    fixnumArith op a b = fixnumArith op b a := by
  have swap : ∀ x y : Int, op.eval x y = op.eval y x := by
    rcases commutative with rfl | rfl
    · exact Int.add_comm
    · exact Int.mul_comm
  cases a <;> cases b <;> try rfl
  rename_i x y
  simp only [fixnumArith]
  rw [swap x y]
  by_cases fits : fixMin ≤ x ∧ x ≤ fixMax ∧ fixMin ≤ y ∧ y ≤ fixMax ∧
      fixMin ≤ op.eval y x ∧ op.eval y x ≤ fixMax
  · rw [if_pos fits, if_pos (by omega)]
  · rw [if_neg fits, if_neg (by omega)]

/-- The fixnum fast path of `+` and `*` is symmetric in its operands. -/
theorem Prim.eval_fixnumChecked_swap (runtime : Runtime World) (caller : Nat)
    (process : Process World) {op : I64Op} (commutative : op = .add ∨ op = .mul)
    (a b : FullVal) :
    Prim.eval runtime caller process (.fixnumChecked op) [a, b] =
      Prim.eval runtime caller process (.fixnumChecked op) [b, a] := by
  rw [Prim.eval_fixnumChecked, Prim.eval_fixnumChecked, fixnumArith_comm commutative a b]

/-- Wherever checked `Term` arithmetic does not take its failure edge, the
full Erlang operation behaves identically. -/
theorem Prim.eval_boxedPrim_of_not_failed {runtime : Runtime World} {caller : Nat}
    {process : Process World} {op : I64Op} {args : List FullVal}
    (safe : ∀ exc after trace,
      Prim.eval runtime caller process (.fixnumChecked op) args ≠ .failed exc after trace) :
    Prim.eval runtime caller process op.boxedPrim args =
      Prim.eval runtime caller process (.fixnumChecked op) args := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · cases op <;> rfl
  · cases op <;> rfl
  · rw [Prim.eval_fixnumChecked] at safe ⊢
    cases fast : fixnumArith op a b with
    | none =>
      rw [fast] at safe
      exact (safe _ _ _ rfl).elim
    | some value =>
      obtain ⟨x, y, rfl, rfl, rfl, -, -, -, -, lo, hi⟩ := fixnumArith_some fast
      rw [Prim.eval_boxedPrim]
      have fits := intFits_of_fixnum lo hi
      cases op <;> exact arithOutcome_int fits
  · cases op <;> rfl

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

private theorem arithmetic_heap_mono (op : FloatOp) (f : Int → Int → Int) (proc : Process World)
    (args : List FullVal) :
    outcomeHeapMono proc.heap.size (arithmetic op f proc args) := by
  unfold arithmetic
  split
  · unfold arithOutcome
    split
    · split <;> simp [outcomeHeapMono]
    all_goals simp [outcomeHeapMono]
  · simp [outcomeHeapMono]

private theorem fixnumChecked_heap_mono (op : I64Op) (proc : Process World)
    (args : List FullVal) :
    outcomeHeapMono proc.heap.size (fixnumCheckedOutcome op proc args) := by
  unfold fixnumCheckedOutcome
  split
  · split <;> simp [outcomeHeapMono]
  · simp [outcomeHeapMono]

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

private theorem consumeDecoded_heap_mono (proc : Process World) (ref : FullVal)
    (decode : List Bool → Option (List FullVal × Nat)) :
    outcomeHeapMono proc.heap.size (consumeDecoded proc ref decode) := by
  unfold consumeDecoded
  split
  · split
    · split <;> simp [outcomeHeapMono]
    · simp [outcomeHeapMono]
  · simp [outcomeHeapMono]

private theorem bsGetFloatAt_heap_mono (proc : Process World) (ref size : FullVal) (unit : Nat)
    (endian : Endian) :
    outcomeHeapMono proc.heap.size (bsGetFloatAt proc ref size unit endian) := by
  unfold bsGetFloatAt
  split
  · split
    · exact consumeDecoded_heap_mono proc _ _
    · simp [outcomeHeapMono]
  · simp [outcomeHeapMono]

private theorem evalIndependent_heap_mono_outcome (runtime : Runtime World) (proc : Process World)
    (op : Prim) (args : List FullVal) :
    outcomeHeapMono proc.heap.size (evalIndependent runtime proc op args) := by
  unfold evalIndependent
  split
  all_goals first
    | exact Nat.le_refl _
    | trivial
    | exact consume_heap_mono proc _ _ _
    | exact arithmetic_heap_mono _ _ proc _
    | exact fixnumChecked_heap_mono _ proc _
    | exact divRem_heap_mono _ _ proc _
    | exact mapGetMany_heap_mono _ proc _
    | exact mapPutMany_heap_mono _ proc _ _
    | exact floatArith_heap_mono _ proc _ _
    | exact consumeDecoded_heap_mono proc _ _
    | exact bsGetFloatAt_heap_mono proc _ _ _ _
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

/-! ## Result shapes of the primitives a `Prim` row lowers to -/

/-- A value that is not a raw machine word. -/
abbrev FullVal.NotRaw (v : FullVal) : Prop := (∀ n, v ≠ .i64 n) ∧ ∀ b, v ≠ .f64 b

private theorem mapPutMany_values {exact : Bool} {process process' : Process World}
    {results : List FullVal} {trace : Trace} :
    ∀ {entries : List (FullVal × FullVal)} {args : List FullVal},
      mapPutMany exact process entries args = .values results process' trace →
      ∃ updated, results = [.map updated]
  | entries, [], h => by
    simp only [mapPutMany, PrimOutcome.values.injEq] at h
    exact ⟨entries, h.1.symm⟩
  | _, [_], h => by simp [mapPutMany] at h
  | _, _ :: _ :: _, h => by
    simp only [mapPutMany] at h
    split at h
    · cases h
    · exact mapPutMany_values h

private theorem mapPutMany_sorted {exact : Bool} {process process' : Process World}
    {results : List FullVal} {trace : Trace} :
    ∀ {entries : List (FullVal × FullVal)} {args : List FullVal},
      FullVal.KeysAsc entries → FullVal.MapSortedPairs entries → FullVal.MapSortedList args →
      mapPutMany exact process entries args = .values results process' trace →
      FullVal.MapSortedList results
  | entries, [], asc, sorted, _, h => by
    simp only [mapPutMany, PrimOutcome.values.injEq] at h
    rw [← h.1]
    exact ⟨⟨asc, sorted⟩, trivial⟩
  | _, [_], _, _, _, h => by simp [mapPutMany] at h
  | _, _ :: _ :: _, asc, sorted, ⟨hk, hv, hr⟩, h => by
    simp only [mapPutMany] at h
    split at h
    · cases h
    · obtain ⟨asc', sorted'⟩ := mapPut_sorted asc sorted hk hv
      exact mapPutMany_sorted asc' sorted' hr h

/-- **The map update keeps maps sorted.** `put_map_assoc` / `put_map_exact` on map-sorted
operands return map-sorted values (`FullVal.MapSorted`): the canonical representation of maps
is an invariant of the map primitives. -/
theorem Prim.eval_putMap_sorted {runtime : Runtime World} {caller : Nat}
    {process process' : Process World} {p : Prim} {args results : List FullVal} {trace : Trace}
    (op : p = .putMapAssoc ∨ p = .putMapExact) (sorted : FullVal.MapSortedList args)
    (run : Prim.eval runtime caller process p args = .values results process' trace) :
    FullVal.MapSortedList results := by
  rcases op with rfl | rfl <;> change evalIndependent runtime process _ args = _ at run <;>
    rcases args with _ | ⟨m, rest⟩ <;> (try simp at run) <;>
    (cases m <;> simp only [evalIndependent] at run <;> try cases run) <;>
    exact mapPutMany_sorted sorted.1.1 sorted.1.2 sorted.2 run

private theorem getCtx_notRaw {process : Process World} {v : FullVal}
    (present : (getCtx process v).isSome = true) : v.NotRaw := by
  cases v <;> simp_all [getCtx, FullVal.NotRaw]

/-- Primitives whose results are never raw machine words. -/
def Prim.termResults : Prim → Bool
  | .floatBox | .putMapAssoc | .putMapExact | .updateRecord .. | .rawRaise | .reRaise
  | .bsStartMatch | .bsGetPosition | .bsSetPosition | .bsGetTail | .recvNext
  | .recvMarkerReserve | .recvMarkerBind | .recvMarkerUse | .recvMarkerClear => true
  | _ => false

theorem Prim.eval_termResults {runtime : Runtime World} {caller : Nat} {process process' : Process World}
    {p : Prim} {args results : List FullVal} {trace : Trace} (term : p.termResults = true)
    (run : Prim.eval runtime caller process p args = .values results process' trace) :
    ∀ v ∈ results, v.NotRaw := by
  cases p <;> simp only [Prim.termResults, Bool.false_eq_true] at term
  all_goals change evalIndependent runtime process _ args = _ at run
  case putMapAssoc | putMapExact =>
    rcases args with _ | ⟨m, rest⟩
    · simp at run
    · cases m <;> simp only [evalIndependent] at run <;> try cases run
      obtain ⟨updated, rfl⟩ := mapPutMany_values run
      simp [FullVal.NotRaw]
  all_goals
    simp only [evalIndependent] at run
    repeat' (split at run)
    all_goals first
      | contradiction
      | (cases run; done)
      | (obtain ⟨rfl, -, -⟩ := PrimOutcome.values.inj run; simp [FullVal.NotRaw]; done)
      | (obtain ⟨rfl, -, -⟩ := PrimOutcome.values.inj run
         intro v member
         simp only [List.mem_singleton] at member
         subst member
         exact getCtx_notRaw (by assumption))

/-- The float conversions return one unboxed float. -/
theorem Prim.eval_floatResult {runtime : Runtime World} {caller : Nat} {process process' : Process World}
    {p : Prim} {args results : List FullVal} {trace : Trace} (float : p = .floatUnbox ∨ p = .floatFromTerm)
    (run : Prim.eval runtime caller process p args = .values results process' trace) :
    ∃ bits, results = [.f64 bits] := by
  rcases float with rfl | rfl
  all_goals change evalIndependent runtime process _ args = _ at run
  all_goals
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at run
    · cases a <;> simp only [evalIndependent] at run
      all_goals first
        | contradiction
        | (cases run; done)
        | (obtain ⟨rfl, -, -⟩ := PrimOutcome.values.inj run; exact ⟨_, rfl⟩)
        | (split at run
           · obtain ⟨rfl, -, -⟩ := PrimOutcome.values.inj run; exact ⟨_, rfl⟩
           · cases run)
    · simp at run

/-- The Boolean tests return one truth value, in the representation their flag selects. -/
theorem Prim.eval_truthResult {runtime : Runtime World} {caller : Nat} {process process' : Process World}
    {p : Prim} {args results : List FullVal} {trace : Trace}
    {boxed : Bool} (test : p = .isFloat boxed ∨ ∃ width unit, p = .bsEnsureAtLeast width unit boxed)
    (run : Prim.eval runtime caller process p args = .values results process' trace) :
    ∃ b, results = [FullVal.ofBool boxed b] := by
  rcases test with rfl | ⟨width, unit, rfl⟩
  all_goals change evalIndependent runtime process _ args = _ at run
  all_goals
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at run
    · first
        | (cases a <;> simp only [evalIndependent] at run <;>
            (obtain ⟨rfl, -, -⟩ := PrimOutcome.values.inj run; exact ⟨_, rfl⟩))
        | (simp only [evalIndependent] at run
           split at run
           all_goals first
             | (cases run; done)
             | (obtain ⟨rfl, -, -⟩ := PrimOutcome.values.inj run; exact ⟨_, rfl⟩))
    · simp at run


/-! ## Maps stay sorted through every primitive

`FullRepr.functional` and `FullVal.exactEq_iff` need every value of a reachable state to be
map-sorted (`FullVal.MapSorted`). For the primitives: on map-sorted operands and a process whose
mailbox holds map-sorted messages, every primitive returns map-sorted values (or raises a
map-sorted exception) and leaves the mailbox map-sorted, given that the environment
(`Runtime.MapSortedContract`) answers BIFs and sends with map-sorted values. -/

namespace FullVal

theorem MapSortedList.of_mem : ∀ {vs : List FullVal}, MapSortedList vs → ∀ {v}, v ∈ vs → MapSorted v
  | [], _, _, h => absurd h List.not_mem_nil
  | _ :: _, ⟨hv, hr⟩, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact hv
    · exact MapSortedList.of_mem hr h

theorem MapSortedList.of_forall : ∀ {vs : List FullVal}, (∀ v ∈ vs, MapSorted v) → MapSortedList vs
  | [], _ => trivial
  | _ :: _, h => ⟨h _ (List.mem_cons_self ..), MapSortedList.of_forall fun v m => h v (List.mem_cons_of_mem _ m)⟩

theorem mapSortedList_iff {vs : List FullVal} : MapSortedList vs ↔ ∀ v ∈ vs, MapSorted v :=
  ⟨fun h _ m => h.of_mem m, MapSortedList.of_forall⟩

theorem MapSortedFields.of_forall :
    ∀ {fs : List (Nat × FullVal)}, (∀ f ∈ fs, MapSorted f.2) → MapSortedFields fs
  | [], _ => trivial
  | _ :: _, h => ⟨h _ (List.mem_cons_self ..), MapSortedFields.of_forall fun f m => h f (List.mem_cons_of_mem _ m)⟩

theorem MapSortedFields.of_mem : ∀ {fs : List (Nat × FullVal)}, MapSortedFields fs →
    ∀ {f}, f ∈ fs → MapSorted f.2
  | [], _, _, h => absurd h List.not_mem_nil
  | _ :: _, ⟨hv, hr⟩, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact hv
    · exact MapSortedFields.of_mem hr h

end FullVal

/-- An exception whose reason and stacktrace are map-sorted. -/
def Exception.MapSorted (e : Exception) : Prop :=
  FullVal.MapSorted e.reason ∧ FullVal.MapSorted e.stacktrace

def BifOutcome.MapSorted : BifOutcome → Prop
  | .returned v => FullVal.MapSorted v
  | .raised e => e.MapSorted

/-- A mailbox whose messages (and peeked message) are map-sorted. -/
def Mailbox.MapSorted (mb : Mailbox) : Prop :=
  (∀ m ∈ mb.messages, FullVal.MapSorted m.value) ∧ ∀ m, mb.peeked = some m → FullVal.MapSorted m.value

def Process.MapSorted (p : Process World) : Prop := p.mailbox.MapSorted

/-- **The environment's side of the invariant.** BIFs on map-sorted arguments, sends of
map-sorted messages and arriving messages are map-sorted. The environment builds every value it
returns through the runtime's own map code, which keeps maps canonical (`FullValueOrder.lean`). -/
structure Runtime.MapSortedContract (runtime : Runtime World) : Prop where
  callBif : ∀ world (req : BifRequest), FullVal.MapSortedList req.args →
    (runtime.invokeBif world req).1.MapSorted
  send : ∀ world pid dest msg, FullVal.MapSorted dest → FullVal.MapSorted msg →
    (runtime.send world pid dest msg).1.MapSorted
  wait : ∀ world pid timeout, ∀ ms, (runtime.wait world pid timeout).1 = .arrived ms →
    ∀ m ∈ ms, FullVal.MapSorted m.2

/-- The literal values a primitive carries (record defaults) are map-sorted. -/
def Prim.MapSorted : Prim → Prop
  | .putRecord layout _ _ => ∀ kd ∈ layout.defaults, ∀ d, kd.2 = some d → FullVal.MapSorted d
  | .createRecord (some layout) _ _ _ =>
    ∀ kd ∈ layout.defaults, ∀ d, kd.2 = some d → FullVal.MapSorted d
  | _ => True

namespace Mailbox

theorem MapSorted.peek {mb : Mailbox} (h : mb.MapSorted) {m : Message} (e : mb.peek = some m) :
    FullVal.MapSorted m.value := by
  unfold Mailbox.peek at e
  cases h1 : mb.messages.find? (fun m => m.priority && m.id ≥ mb.priorityCursor) with
  | some m' =>
    rw [h1] at e; simp only [Option.orElse_some, Option.some.injEq] at e; subst e
    exact h.1 _ (List.mem_of_find?_eq_some h1)
  | none =>
    rw [h1] at e; simp only [Option.orElse_none] at e
    exact h.1 _ (List.mem_of_find?_eq_some e)

theorem MapSorted.advance {mb : Mailbox} (h : mb.MapSorted) : mb.advance.MapSorted := by
  unfold Mailbox.advance; split
  · exact h
  · split <;> exact ⟨h.1, by simp⟩

theorem MapSorted.reset {mb : Mailbox} (h : mb.MapSorted) : mb.reset.MapSorted :=
  ⟨h.1, by simp [Mailbox.reset]⟩

theorem MapSorted.remove {mb mb' : Mailbox} {v : FullVal} (h : mb.MapSorted)
    (e : mb.remove = some (v, mb')) : FullVal.MapSorted v ∧ mb'.MapSorted := by
  unfold Mailbox.remove at e
  cases hp : mb.peeked with
  | none => simp [hp] at e
  | some msg =>
    simp only [hp, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨h.2 _ hp, fun m hm => h.1 m (List.mem_filter.mp hm).1, by simp [Mailbox.reset]⟩

theorem MapSorted.enqueue {mb : Mailbox} (h : mb.MapSorted) (priority : Bool) {v : FullVal}
    (hv : FullVal.MapSorted v) : (mb.enqueue priority v).MapSorted := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · simp only [Mailbox.enqueue, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact h.1 m hm
    · exact hv
  · simp only [Mailbox.enqueue] at hm
    split at hm
    · cases hm
    · exact h.2 m hm

theorem MapSorted.reserve {mb : Mailbox} (h : mb.MapSorted) (slots : Nat) :
    (mb.reserve slots).2.MapSorted := h

theorem MapSorted.bind {mb : Mailbox} (h : mb.MapSorted) (id : Nat) (ref : EntityId) :
    (mb.bind id ref).MapSorted := h

theorem MapSorted.useMarker {mb : Mailbox} (h : mb.MapSorted) (ref : EntityId) :
    (mb.useMarker ref).MapSorted := by
  unfold Mailbox.useMarker; split
  · exact h
  · exact ⟨h.1, by simp⟩

theorem MapSorted.clearMarker {mb : Mailbox} (h : mb.MapSorted) (ref : EntityId) :
    (mb.clearMarker ref).MapSorted := h

end Mailbox

/-- An outcome whose values (or exception) and process are map-sorted. -/
def PrimOutcome.MapSorted : PrimOutcome World → Prop
  | .values vs p _ => FullVal.MapSortedList vs ∧ p.MapSorted
  | .failed e p _ => e.MapSorted ∧ p.MapSorted
  | .malformed => True

private theorem badarg_sorted : (badarg : Exception).MapSorted := ⟨trivial, trivial⟩

private theorem taggedError_sorted {tag : Nat} {v : FullVal} (hv : FullVal.MapSorted v) :
    (taggedError tag v).MapSorted := ⟨⟨trivial, hv, trivial⟩, trivial⟩

private theorem unpackStacktrace_sorted {v : FullVal} (hv : FullVal.MapSorted v) :
    FullVal.MapSorted (unpackStacktrace v).2 := by
  unfold unpackStacktrace; split
  · exact hv
  · exact hv
  · trivial

private theorem mapGet_sorted {entries : List (FullVal × FullVal)} {key v : FullVal}
    (h : FullVal.MapSortedPairs entries) (e : mapGet entries key = some v) : FullVal.MapSorted v := by
  unfold mapGet at e
  obtain ⟨⟨k, v'⟩, hm, hs⟩ := List.exists_of_findSome?_eq_some e
  by_cases hk : k.exactEq key = true
  · simp only [hk, ↓reduceIte, Option.some.injEq] at hs; subst hs; exact (h.of_mem hm).2
  · simp [hk] at hs

private theorem consume_sorted {proc : Process World} {ref : FullVal}
    {width : MatchCtx → Option Nat} {read : BitSlice → List FullVal} (hp : proc.MapSorted)
    (hr : ∀ s, FullVal.MapSortedList (read s)) : PrimOutcome.MapSorted (consume proc ref width read) := by
  unfold consume
  split
  · split
    · exact ⟨hr _, hp⟩
    · exact ⟨badarg_sorted, hp⟩
  · exact ⟨badarg_sorted, hp⟩

private theorem consumeDecoded_sorted {proc : Process World} {ref : FullVal}
    {decode : List Bool → Option (List FullVal × Nat)} (hp : proc.MapSorted)
    (hd : ∀ bits vs w, decode bits = some (vs, w) → FullVal.MapSortedList vs) :
    PrimOutcome.MapSorted (consumeDecoded proc ref decode) := by
  unfold consumeDecoded
  split
  · split
    · next vs w hdec =>
      split
      · exact ⟨hd _ _ _ hdec, hp⟩
      · exact ⟨badarg_sorted, hp⟩
    · exact ⟨badarg_sorted, hp⟩
  · exact ⟨badarg_sorted, hp⟩

private theorem arithmetic_sorted (op : FloatOp) (f : Int → Int → Int) {proc : Process World}
    (hp : proc.MapSorted) (args : List FullVal) : PrimOutcome.MapSorted (arithmetic op f proc args) := by
  unfold arithmetic
  split
  · next a b =>
    have shape : ∀ v, mixedArithmetic op f a b = some v → FullVal.MapSorted v := by
      intro v hv
      unfold mixedArithmetic at hv
      split at hv
      · cases hv; trivial
      · unfold mixedFloat at hv
        split at hv
        · dsimp only at hv
          split at hv
          · cases hv; trivial
          · cases hv
        · cases hv
    unfold arithOutcome
    split
    · split
      · exact ⟨⟨trivial, trivial⟩, hp⟩
      · exact ⟨⟨trivial, trivial⟩, hp⟩
    · next v _ hv => exact ⟨⟨shape v hv, trivial⟩, hp⟩
    · exact ⟨⟨trivial, trivial⟩, hp⟩
  · trivial

private theorem fixnumChecked_sorted (op : I64Op) {proc : Process World} (hp : proc.MapSorted)
    (args : List FullVal) : PrimOutcome.MapSorted (fixnumCheckedOutcome op proc args) := by
  unfold fixnumCheckedOutcome
  split
  · next a b =>
    split
    · next v hv =>
      refine ⟨⟨?_, trivial⟩, hp⟩
      unfold fixnumArith at hv
      split at hv
      · split at hv
        · cases hv; trivial
        · cases hv
      · cases hv
    · exact ⟨⟨trivial, trivial⟩, hp⟩
  · trivial

private theorem divRem_sorted (isRem raw : Bool) {proc : Process World} (hp : proc.MapSorted)
    (args : List FullVal) : PrimOutcome.MapSorted (divRem isRem raw proc args) := by
  unfold divRem
  split <;> (try split) <;> (try split) <;> trivial

private theorem floatArith_sorted (op : FloatOp) {proc : Process World} (hp : proc.MapSorted)
    (a b : UInt64) : PrimOutcome.MapSorted (floatArith op proc a b) := by
  unfold floatArith
  dsimp only
  split
  · split
    · exact ⟨⟨trivial, trivial⟩, hp⟩
    · split
      · exact ⟨⟨trivial, trivial⟩, hp⟩
      · exact ⟨⟨trivial, trivial⟩, hp⟩
  · trivial

private theorem bsGetFloatAt_sorted {proc : Process World} (hp : proc.MapSorted) (ref size : FullVal)
    (unit : Nat) (endian : Endian) : PrimOutcome.MapSorted (bsGetFloatAt proc ref size unit endian) := by
  unfold bsGetFloatAt
  split
  · split
    · refine consumeDecoded_sorted hp fun bits vs w h => ?_
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨_, _⟩, _, he⟩ := h
      cases he; exact ⟨trivial, trivial⟩
    · exact ⟨badarg_sorted, hp⟩
  · exact ⟨badarg_sorted, hp⟩

private theorem mapM_mapGet_sorted {entries : List (FullVal × FullVal)}
    (h : FullVal.MapSortedPairs entries) :
    ∀ {keys : List FullVal} {vals : List FullVal}, keys.mapM (mapGet entries) = some vals →
      FullVal.MapSortedList vals
  | [], vals, e => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at e; subst e; trivial
  | k :: ks, vals, e => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at e
    obtain ⟨v, hk, vs, hr, rfl⟩ := e
    exact ⟨mapGet_sorted h hk, mapM_mapGet_sorted h hr⟩

private theorem mapGetMany_sorted (withResults : Bool) {proc : Process World} (hp : proc.MapSorted)
    {args : List FullVal} (ha : FullVal.MapSortedList args) :
    PrimOutcome.MapSorted (mapGetMany withResults proc args) := by
  unfold mapGetMany
  split
  · next entries keys =>
    split
    · next vals hv =>
      refine ⟨?_, hp⟩
      split
      · exact mapM_mapGet_sorted ha.1.2 hv
      · trivial
    · exact ⟨badarg_sorted, hp⟩
  · exact ⟨badarg_sorted, hp⟩
  · trivial

private theorem mapPutMany_sorted' (exact : Bool) {proc : Process World} (hp : proc.MapSorted) :
    ∀ {entries : List (FullVal × FullVal)} {args : List FullVal},
      FullVal.KeysAsc entries → FullVal.MapSortedPairs entries → FullVal.MapSortedList args →
      PrimOutcome.MapSorted (mapPutMany exact proc entries args)
  | entries, [], asc, sorted, _ => by
    simp only [mapPutMany]; exact ⟨⟨⟨asc, sorted⟩, trivial⟩, hp⟩
  | _, [_], _, _, _ => by simp only [mapPutMany]; trivial
  | _, _ :: _ :: _, asc, sorted, ⟨hk, hv, hr⟩ => by
    simp only [mapPutMany]
    split
    · exact ⟨taggedError_sorted hk, hp⟩
    · obtain ⟨asc', sorted'⟩ := mapPut_sorted asc sorted hk hv
      exact mapPutMany_sorted' exact hp asc' sorted' hr

private theorem recordFieldError_sorted (tag m n f : Nat) :
    (recordFieldError tag m n f).MapSorted :=
  ⟨⟨trivial, ⟨⟨trivial, trivial, trivial⟩, trivial, trivial⟩, trivial⟩, trivial⟩

private theorem givenValue_sorted {keys : List Nat} {values : List FullVal} {key : Nat} {v : FullVal}
    (hv : FullVal.MapSortedList values) (e : givenValue keys values key = some v) :
    FullVal.MapSorted v := by
  unfold givenValue at e
  simp only [Option.map_eq_some_iff] at e
  obtain ⟨⟨k, v'⟩, hf, rfl⟩ := e
  exact hv.of_mem (List.of_mem_zip (List.mem_of_find?_eq_some hf)).2

private theorem updateFields_ok {badfield m n : Nat} {fields : List (Nat × FullVal)}
    {keys : List Nat} {values : List FullVal} {updated : List (Nat × FullVal)}
    (hf : FullVal.MapSortedFields fields) (hv : FullVal.MapSortedList values)
    (e : updateFields badfield m n fields keys values = .ok updated) :
    FullVal.MapSortedFields updated := by
  unfold updateFields at e
  split at e
  · cases e
  · cases e
    refine FullVal.MapSortedFields.of_forall fun f hm => ?_
    simp only [List.mem_map] at hm
    obtain ⟨⟨key, old⟩, hm, rfl⟩ := hm
    dsimp only
    cases hg : givenValue keys values key with
    | none => exact hf.of_mem hm
    | some v => exact givenValue_sorted hv hg

private theorem updateFields_error {badfield m n : Nat} {fields : List (Nat × FullVal)}
    {keys : List Nat} {values : List FullVal} {e : Exception}
    (h : updateFields badfield m n fields keys values = .error e) : e.MapSorted := by
  unfold updateFields at h
  split at h
  · cases h; exact recordFieldError_sorted ..
  · cases h

private theorem createFields_ok {layout : RecordLayout} {badfield novalue : Nat}
    {keys : List Nat} {values : List FullVal} {fields : List (Nat × FullVal)}
    (hd : ∀ kd ∈ layout.defaults, ∀ d, kd.2 = some d → FullVal.MapSorted d)
    (hv : FullVal.MapSortedList values)
    (e : createFields layout badfield novalue keys values = .ok fields) :
    FullVal.MapSortedFields fields := by
  unfold createFields at e
  split at e
  · cases e
  · dsimp only at e
    split at e
    · cases e
    · cases e
      refine FullVal.MapSortedFields.of_forall fun f hm => ?_
      simp only [List.mem_map] at hm
      obtain ⟨⟨key, default⟩, hm, rfl⟩ := hm
      dsimp only
      cases hg : givenValue keys values key with
      | some v => simp only [Option.orElse_some, Option.getD_some]; exact givenValue_sorted hv hg
      | none =>
        simp only [Option.orElse_none]
        cases hdef : default with
        | none => trivial
        | some d => exact hd _ hm d hdef

private theorem createFields_error {layout : RecordLayout} {badfield novalue : Nat}
    {keys : List Nat} {values : List FullVal} {e : Exception}
    (h : createFields layout badfield novalue keys values = .error e) : e.MapSorted := by
  unfold createFields at h
  split at h
  · cases h; exact recordFieldError_sorted ..
  · dsimp only at h
    split at h
    · cases h; exact recordFieldError_sorted ..
    · cases h

private theorem updateTuple_sorted :
    ∀ {fields : List FullVal} {indices : List Nat} {values updated : List FullVal},
      FullVal.MapSortedList fields → FullVal.MapSortedList values →
      updateTuple fields indices values = some updated → FullVal.MapSortedList updated
  | _, [], [], _, hf, _, e => by simp only [updateTuple, Option.some.injEq] at e; subst e; exact hf
  | fields, i :: indices, v :: values, _, hf, ⟨hv, hr⟩, e => by
    simp only [updateTuple] at e
    split at e
    · refine updateTuple_sorted ?_ hr e
      refine FullVal.MapSortedList.of_forall fun w hw => ?_
      rcases List.mem_or_eq_of_mem_set hw with hw | rfl
      · exact hf.of_mem hw
      · exact hv
    · cases e
  | _, [], _ :: _, _, _, _, e => by simp [updateTuple] at e
  | _, _ :: _, [], _, _, _, e => by simp [updateTuple] at e


private theorem evalIndependent_sorted (runtime : Runtime World) (contract : runtime.MapSortedContract)
    {proc : Process World} (hp : proc.MapSorted) (op : Prim) (hop : op.MapSorted)
    (args : List FullVal) (ha : FullVal.MapSortedList args) :
    PrimOutcome.MapSorted (evalIndependent runtime proc op args) := by
  have nil_ok : ∀ n, FullVal.MapSortedList (List.replicate n FullVal.nil) := fun n =>
    FullVal.MapSortedList.of_forall fun v hv => by rw [List.eq_of_mem_replicate hv]; trivial
  unfold evalIndependent
  split
  all_goals first
    | trivial
    | exact arithmetic_sorted _ _ hp _
    | exact fixnumChecked_sorted _ hp _
    | exact divRem_sorted _ _ hp _
    | exact floatArith_sorted _ hp _ _
    | exact bsGetFloatAt_sorted hp _ _ _ _
    | exact mapGetMany_sorted _ hp ha
    | exact consume_sorted hp (fun _ => ⟨trivial, trivial⟩)
    | exact consume_sorted hp (fun _ => trivial)
    | exact mapPutMany_sorted' _ hp ha.1.1 ha.1.2 ha.2
    | exact ⟨taggedError_sorted ha.1, hp⟩
    | exact ⟨⟨ha.1.1, trivial⟩, hp⟩
    | exact ⟨⟨ha.1.2, trivial⟩, hp⟩
    | exact ⟨⟨unpackStacktrace_sorted ha.1, trivial⟩, hp⟩
    | exact ⟨⟨ha.2.1, unpackStacktrace_sorted ha.1⟩, hp⟩
    | exact ⟨nil_ok _, hp⟩
    | exact ⟨trivial, hp.reset⟩
    | exact ⟨trivial, hp.advance⟩
    | exact consumeDecoded_sorted hp fun bits vs w h => by
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨_, _⟩, _, he⟩ := h
        cases he; split <;> trivial
    | skip
  all_goals (try dsimp only) <;> (repeat' split) <;> (try dsimp only) <;> first
    | trivial
    | exact ⟨⟨by unfold FullVal.ofBool; split <;> trivial, trivial⟩, hp⟩
    | exact ⟨⟨FullVal.MapSortedList.of_mem ha.1 (List.mem_of_getElem? ‹_›), trivial⟩, hp⟩
    | exact ⟨by unfold bsCreateBinFailure; split <;> exact ⟨trivial, trivial⟩, hp⟩
    | exact ⟨⟨updateTuple_sorted ha.1 ha.2 ‹_›, trivial⟩, hp⟩
    | exact ⟨⟨ha.2.1, trivial⟩, hp⟩
    | (refine ⟨?_, hp⟩
       have h := contract.send proc.world proc.pid _ _ ha.1 ha.2.1
       rw [‹(runtime.send _ _ _ _).1 = _›] at h; exact h)
    | exact ⟨trivial, hp.useMarker _⟩
    | exact ⟨⟨hp.peek ‹_›, trivial⟩, ⟨hp.1, fun m hm => by cases hm; exact hp.peek ‹_›⟩⟩
    | exact ⟨badarg_sorted, ⟨hp.1, fun m hm => by cases hm⟩⟩
    | exact ⟨trivial, (hp.remove ‹_›).2⟩
    | (refine ⟨⟨FullVal.MapSortedList.of_forall fun w hw => ?_, trivial⟩, hp⟩
       rcases List.mem_or_eq_of_mem_set hw with hw | rfl
       · exact FullVal.MapSortedList.of_mem ha.1 hw
       · exact ha.2.1)
    | exact ⟨⟨FullVal.MapSortedFields.of_mem ha.1 (List.mem_of_find?_eq_some ‹_›), trivial⟩, hp⟩
    | exact ⟨⟨createFields_ok hop ha ‹_›, trivial⟩, hp⟩
    | exact ⟨createFields_error ‹_›, hp⟩
    | exact ⟨⟨updateFields_ok ha.1 ha.2 ‹_›, trivial⟩, hp⟩
    | exact ⟨updateFields_error ‹_›, hp⟩
    | exact ⟨⟨ha.2.1, unpackStacktrace_sorted ha.2.2.1⟩, hp⟩

private theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {vs : List β}, l.mapM f = some vs → ∀ {v}, v ∈ vs → ∃ x ∈ l, f x = some v
  | [], vs, e, _, hv => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at e; subst e; cases hv
  | x :: xs, vs, e, v, hv => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at e
    obtain ⟨w, hw, ws, hws, rfl⟩ := e
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨x, List.mem_cons_self .., hw⟩
    · obtain ⟨y, hy, he⟩ := mapM_some_mem hws hv
      exact ⟨y, List.mem_cons_of_mem _ hy, he⟩

private theorem bitstringSizeArgs_sorted {proc : Process World} {args : List FullVal}
    (ha : FullVal.MapSortedList args) : FullVal.MapSortedList (bitstringSizeArgs proc args) := by
  unfold bitstringSizeArgs
  split
  · split <;> exact ⟨trivial, trivial⟩
  · exact ha

private theorem callBif_sorted {runtime : Runtime World} (contract : runtime.MapSortedContract)
    {proc : Process World} (hp : proc.MapSorted) {caller m f : Nat} {args : List FullVal}
    (ha : FullVal.MapSortedList args) :
    (runtime.callBif proc caller m f args).1.MapSorted ∧
      (runtime.callBif proc caller m f args).2.1.MapSorted :=
  ⟨contract.callBif _ _ ha, hp⟩

/-- **Every primitive keeps maps sorted.** On map-sorted operands, in a process whose mailbox is
map-sorted, under an environment that answers with map-sorted values, a primitive's results (or
exception) and its process are map-sorted. -/
theorem Prim.eval_mapSorted {runtime : Runtime World} (contract : runtime.MapSortedContract)
    {caller : Nat} {proc : Process World} (hp : proc.MapSorted) {op : Prim} (hop : op.MapSorted)
    {args : List FullVal} (ha : FullVal.MapSortedList args) :
    (Prim.eval runtime caller proc op args).MapSorted := by
  unfold Prim.eval
  split
  · next layout create keys =>
    split
    · split
      · trivial
      · split
        · split
          · next fields hf => exact ⟨⟨createFields_ok hop ha hf, trivial⟩, hp⟩
          · next e he => exact ⟨createFields_error he, hp⟩
        · trivial
    · split
      · trivial
      · split
        · next u hu => exact ⟨⟨updateFields_ok ha.1 ha.2 hu, trivial⟩, hp⟩
        · next e he => exact ⟨updateFields_error he, hp⟩
    · exact ⟨taggedError_sorted ha.1, hp⟩
    · trivial
  · split
    · split
      · next vals hv =>
        refine ⟨FullVal.MapSortedList.of_forall fun v hm => ?_, hp⟩
        obtain ⟨k, -, hk⟩ := mapM_some_mem hv hm
        obtain ⟨⟨fk, fv⟩, hf, he⟩ := List.exists_of_findSome?_eq_some hk
        by_cases e : fk = k
        · simp only [e, ↓reduceIte, Option.some.injEq] at he; subst he
          exact FullVal.MapSortedFields.of_mem ha.1 hf
        · simp [e] at he
      · exact ⟨badarg_sorted, hp⟩
    · exact ⟨badarg_sorted, hp⟩
    · trivial
  · next m f =>
    have h := callBif_sorted contract hp (caller := caller) (m := m) (f := f) ha
    revert h
    generalize runtime.callBif proc caller m f args = r
    obtain ⟨outcome, updated, ev⟩ := r
    rintro ⟨ho, hu⟩
    cases outcome with
    | returned v => exact ⟨⟨ho, trivial⟩, hu⟩
    | raised e => exact ⟨ho, hu⟩
  · next m f =>
    have h := callBif_sorted contract hp (caller := caller) (m := m) (f := f)
      (bitstringSizeArgs_sorted (proc := proc) ha)
    revert h
    generalize runtime.callBif proc caller m f (bitstringSizeArgs proc args) = r
    obtain ⟨outcome, updated, ev⟩ := r
    rintro ⟨ho, hu⟩
    cases outcome with
    | returned v => exact ⟨⟨ho, trivial⟩, hu⟩
    | raised e => exact ⟨ho, hu⟩
  · exact evalIndependent_sorted runtime contract hp op hop args ha

end BeamcProofs.Spec
