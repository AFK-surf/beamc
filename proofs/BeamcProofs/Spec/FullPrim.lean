import BeamcProofs.Spec.FullRuntime
import BeamcProofs.Spec.FullBinary
import BeamcProofs.Spec.FullCompare
import BeamcProofs.Spec.FullValueOrder
import BeamcProofs.Spec.BeamSpec
import BeamcProofs.Sim.MachToIsa.FloatArithmetic
import BeamcProofs.Spec.ApplyFreeVal

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Spec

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

/-- `TypeTest.check` on an operand that is not a term: `none` for the tests whose instruction reads
the operand unchecked (`nativeRecord`, `recordAccessible`, `testArity`), `false` for the others. -/
def TypeTest.nonTermAnswer : TypeTest → Option Bool
  | .nativeRecord .. | .recordAccessible _ | .testArity _ => none
  | _ => some false

/-- `none` marks an operand outside the instruction's domain (`nativeRecord` /
`recordAccessible` / `testArity` on any other value, a term of the wrong kind or not a term:
the instruction reads the operand without a check). An operand that is not a term
(`typeTestOperand`: a raw `.bool`, `.i64` or `.f64`, a match context, a raw stacktrace) answers
`false` for every other test, as LiftGuard `TypeGuard.test` does: a `Term` register holds booleans as
atoms (S-BOOLREP, `FullVal.TermShape`), and no runtime answer holds such a value, so the
choice changes no run the theorems cover; it was stuck before (SAFEFROM-ORACLE-STUCK and the
source half of TYPETEST-OPERAND, lead's ruling 12-17). -/
def TypeTest.check : TypeTest → List FullVal → Option Bool
  | .functionArity, [value, arity] =>
    if value.typeTestOperand && arity.typeTestOperand then
      match value with
      | .fn target _ => (funArity target).map fun n =>
        match arity with
        | .int a => a == (n : Int)
        | _ => false
      | _ => some false
    else some false
  | test, [value] =>
    if !value.typeTestOperand then test.nonTermAnswer else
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
-- F-B: bitstring group.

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
  /-- `bs_start_match4` with `no_fail` or `resume`: `bsStartMatch` without a fail label. The compiled code has
  no failure edge, so an operand that is neither a bitstring nor a match context is `.malformed`. -/
  | bsStartMatchNoFail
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
  /-- `erlang:tuple_size/1`, `byte_size/1`, `bit_size/1`, `trunc/1`, `round/1`, `ceil/1` or `floor/1` called by a
  BIF instruction of a frame: `.malformed` on a value that is no term (`oversized`). -/
  | callSizeBif (modAtom funAtom : Nat)
  /-- `erlang:self/0` or `node/0` called by the instruction `bif0`, which cannot fail: `.malformed` where the
  runtime answers with an exception. -/
  | callTotalBif (modAtom funAtom : Nat)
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
    | none =>
      match keys.find? (fun k => (mapGet entries k).isNone) with
      | some k => .failed (taggedError atomBadkey k) process
      | none => .failed badarg process
  | m :: _ => .failed (taggedError atomBadmap m) process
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

def updateTuple : List FullVal → List Nat → List FullVal → Option (List FullVal)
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


theorem mixedArithmetic_float {op : FloatOp} {f : Int → Int → Int} {a b : FullVal}
    (notInts : ¬ ∃ x y, a = .int x ∧ b = .int y) : mixedArithmetic op f a b = mixedFloat op a b := by
  unfold mixedArithmetic
  split
  · exact absurd ⟨_, _, rfl, rfl⟩ notInts
  · rfl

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
  -- For `resume` `beam_validator` requires a match context. For `no_fail` it only narrows the operand's type to
  -- matchable (`validate_bs_start_match`: `update_type`, no check): it admits an operand of unknown type, and OTP
  -- does not check it at run time either (`SCOPE-BS-START-NOFAIL`).
  | .bsStartMatchNoFail, [value] =>
    match value with
    | .bitstring slice =>
      .values [.matchCtx process.heap.size] { process with heap := process.heap.push ⟨slice, 0⟩ }
    | _ => if (getCtx process value).isSome then .values [value] process else .malformed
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
  -- `bs_get_tail`, `bs_get_position`, `bs_set_position` and `bs_get_binary2` with size `all` have no failure
  -- for an operand that is not a match context: `beam_validator` admits only `#t_bs_context{}` there and
  -- OTP does not check at run time. `.malformed`, as for `bsEnsure`.
  | .bsGetTail, [ref] =>
    match getCtx process ref with
    | some (_, ctx) =>
      .values [.bitstring ⟨ctx.slice.bits.drop ctx.position⟩] process
    | none => .malformed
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
    | none => .malformed
  -- The validator asks for a position made by `bs_get_position`, but not that it came from this context. One
  -- past the end of this bitstring (taken from a longer one) passes it, and OTP does not check it at run
  -- time either: undefined, so `.malformed` too. A position from another context that is not past the end is
  -- not modelled: OTP counts it from the start of the underlying binary and `ctx.position` from the start of
  -- this slice, so the two may name different bits, and the result here is still `.values`.
  | .bsSetPosition, [ref, .int position] =>
    match getCtx process ref with
    | some (address, ctx) =>
      if position < 0 then .malformed
      else match ctx.seek position.toNat with
        | some next => .values [] { process with heap := process.heap.set! address next }
        | none => .malformed
    | none => .malformed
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
    -- The marker's place depends on what has arrived, so this is a look too.
    let process := runtime.lookIn process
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
    let process := runtime.lookIn process
    match process.mailbox.peek with
    | some msg => .values [msg.value] { process with
        mailbox := process.mailbox.setPeeked (some msg) }
    | none => .failed badarg { process with mailbox := process.mailbox.setPeeked none }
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
    | none => .malformed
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
    let (outcome, updated, trace) := runtime.callBif process caller modAtom funAtom args
    match outcome with
    | .returned val => .values [val] updated trace
    | .raised exc => .failed exc updated trace
  -- The lifter gives `tuple_size`, `byte_size`, `bit_size`, `trunc`, `round`, `ceil` and `floor` no failure edge
  -- where the operand's type is known (`bif_operand_type`, `lift.rs`): they always succeed on a term of that type.
  -- The outcomes of `Spec/PureBif` raise on a size past `fixMax`, on an integer past the bignum limit and on a
  -- double that is not finite, and no term is such a value (`oversized` says why). `.malformed` there: no run of the
  -- machine has it.
  | .callSizeBif modAtom funAtom =>
    if oversized process args then .malformed
    else
      let (outcome, updated, trace) := runtime.callBif process caller modAtom funAtom args
      match outcome with
      | .returned val => .values [val] updated trace
      | .raised exc => .failed exc updated trace
  -- `bif0` has no fail label, and OTP's loader accepts it for `self/0` and `node/0` only, as the instructions
  -- `self` and `node` (`ops.tab`), which have no failure exit. An answer of the oracle that raises is no run of OTP.
  | .callTotalBif modAtom funAtom =>
    let (outcome, updated, trace) := runtime.callBif process caller modAtom funAtom args
    match outcome with
    | .returned val => .values [val] updated trace
    | .raised _ => .malformed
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

theorem Prim.eval_callSizeBif (runtime : Runtime World) (caller : Nat)
    (process : Process World) (modAtom funAtom : Nat) (args : List FullVal) :
    Prim.eval runtime caller process (.callSizeBif modAtom funAtom) args =
      if oversized process args then .malformed
      else Prim.eval runtime caller process (.callBif modAtom funAtom) args :=
  rfl

/-- `callTotalBif` is the call, stuck where it raises. -/
theorem Prim.eval_callTotalBif (runtime : Runtime World) (caller : Nat)
    (process : Process World) (modAtom funAtom : Nat) (args : List FullVal) :
    Prim.eval runtime caller process (.callTotalBif modAtom funAtom) args =
      match Prim.eval runtime caller process (.callBif modAtom funAtom) args with
      | .failed _ _ _ => .malformed
      | outcome => outcome := by
  simp only [Prim.eval]
  generalize runtime.callBif process caller modAtom funAtom args = reply
  obtain ⟨outcome, updated, trace⟩ := reply
  cases outcome <;> rfl

/-- `callTotalBif` never fails. -/
theorem Prim.callTotalBif_not_failed (runtime : Runtime World) (caller : Nat) (process : Process World)
    (modAtom funAtom : Nat) (args : List FullVal) (exc : Exception) (next : Process World) (trace : Trace) :
    Prim.eval runtime caller process (.callTotalBif modAtom funAtom) args ≠ .failed exc next trace := by
  rw [Prim.eval_callTotalBif]
  split
  · simp
  · rename_i other
    exact other exc next trace

theorem Prim.eval_callTotalBif_of_returned {runtime : Runtime World} {caller : Nat} {process : Process World}
    {modAtom funAtom : Nat} {args : List FullVal} {value : FullVal}
    (returned : (runtime.bifCall process caller modAtom funAtom args).1 = .returned value) :
    Prim.eval runtime caller process (.callTotalBif modAtom funAtom) args =
      Prim.eval runtime caller process (.callBif modAtom funAtom) args := by
  simp only [Prim.eval, Runtime.callBif_bifStep]
  generalize runtime.bifCall process caller modAtom funAtom args = reply at returned ⊢
  obtain ⟨outcome, updated, trace⟩ := reply
  cases returned
  rfl

/-- Where `callTotalBif` is not stuck, the call returned, and it is that call. -/
theorem Prim.callTotalBif_returned {runtime : Runtime World} {caller : Nat} {process : Process World}
    {modAtom funAtom : Nat} {args : List FullVal}
    (runs : Prim.eval runtime caller process (.callTotalBif modAtom funAtom) args ≠ .malformed) :
    ∃ value, (runtime.bifCall process caller modAtom funAtom args).1 = .returned value ∧
      Prim.eval runtime caller process (.callTotalBif modAtom funAtom) args =
        Prim.eval runtime caller process (.callBif modAtom funAtom) args := by
  simp only [Prim.eval, Runtime.callBif_bifStep] at runs ⊢
  generalize runtime.bifCall process caller modAtom funAtom args = reply at runs ⊢
  obtain ⟨outcome, updated, trace⟩ := reply
  cases outcome with
  | returned value => exact ⟨value, rfl, rfl⟩
  | raised exc => exact absurd rfl runs

/-- On an argument that is not `oversized`, `callSizeBif` is the call. -/
theorem Prim.eval_callSizeBif_eq_callBif {runtime : Runtime World} {process : Process World}
    {args : List FullVal} (fits : oversized process args = false) (caller modAtom funAtom : Nat) :
    Prim.eval runtime caller process (.callSizeBif modAtom funAtom) args =
      Prim.eval runtime caller process (.callBif modAtom funAtom) args := by
  simp only [Prim.eval_callSizeBif, fits, Bool.false_eq_true, ↓reduceIte]

theorem sizeOutcome_of_fits {n : Nat} (fits : (n : Int) ≤ fixMax) :
    sizeOutcome n = .returned (.int n) := by
  have low : fixMin ≤ (n : Int) := by simp only [fixMin]; omega
  simp only [sizeOutcome, intOutcome, if_pos fits, intFits_of_fixnum low fits, ↓reduceIte]

/-- `tuple_size/1` returns on every tuple that is not `oversized`. -/
theorem Prim.callSizeBif_tuple {runtime : Runtime World} {process : Process World}
    {modAtom funAtom : Nat} {elems : List FullVal}
    (table : pureBif runtime.atomNames modAtom funAtom 1 = some .TupleSize)
    (fits : oversized process [.tuple elems] = false) (caller : Nat) :
    Prim.eval runtime caller process (.callSizeBif modAtom funAtom) [.tuple elems] =
      .values [.int elems.length] process [] := by
  have small : (elems.length : Int) ≤ fixMax := by simpa [oversized, bitstringSizeArgs] using fits
  have same : runtime.bifArgs process modAtom funAtom [.tuple elems] = [.tuple elems] :=
    Runtime.bifArgs_of_no_ctx (by simp) modAtom funAtom
  rw [Prim.eval_callSizeBif_eq_callBif fits]
  simp only [Prim.eval, Runtime.callBif_pure (args := [.tuple elems]) table, same, inlineBifOutcome,
    tupleSizeOutcome, sizeOutcome_of_fits small]

/-- `byte_size/1` and `bit_size/1` return on every bitstring, or match context, that is not `oversized`. -/
theorem Prim.callSizeBif_bitstring {runtime : Runtime World} {process : Process World}
    {modAtom funAtom : Nat} {arg : FullVal} {slice : BitSlice}
    (table : pureBif runtime.atomNames modAtom funAtom 1 = some .ByteSize ∨
      pureBif runtime.atomNames modAtom funAtom 1 = some .BitSize)
    (reads : bitstringSizeArgs process [arg] = [.bitstring slice])
    (fits : oversized process [arg] = false) (caller : Nat) :
    ∃ size : Nat, Prim.eval runtime caller process (.callSizeBif modAtom funAtom) [arg] =
      .values [.int size] process [] := by
  have small : (slice.bits.length : Int) ≤ fixMax := by simpa [oversized, reads] using fits
  have bytes : (((slice.bits.length + 7) / 8 : Nat) : Int) ≤ fixMax := by
    simp only [fixMax] at small ⊢; omega
  rw [Prim.eval_callSizeBif_eq_callBif fits]
  rcases table with table | table
  · have same : runtime.bifArgs process modAtom funAtom [arg] = [.bitstring slice] := by
      simp only [Runtime.bifArgs, List.length_singleton, table, reads]
    exact ⟨_, by simp only [Prim.eval, Runtime.callBif_pure (args := [arg]) table, same, inlineBifOutcome,
      byteSizeOutcome, sizeOutcome_of_fits bytes]; rfl⟩
  · have same : runtime.bifArgs process modAtom funAtom [arg] = [.bitstring slice] := by
      simp only [Runtime.bifArgs, List.length_singleton, table, reads]
    exact ⟨_, by simp only [Prim.eval, Runtime.callBif_pure (args := [arg]) table, same, inlineBifOutcome,
      bitSizeOutcome, sizeOutcome_of_fits small]; rfl⟩

private theorem mul_lt_two_pow {m k a b : Nat} (hm : m < 2 ^ a) (hk : k ≤ 2 ^ b) : m * k < 2 ^ (a + b) := by
  rw [Nat.pow_add]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m hk) (Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos b))

private theorem trunc_bound {bits : BitVec 64} (finite : Sim.F64.exponent bits < 2047) :
    (Sim.F64.trunc bits).natAbs < 2 ^ (53 + 971) := by
  have low : Sim.F64.fraction bits < 2 ^ 52 := (bits.extractLsb' 0 52).isLt
  have mantissa : (if Sim.F64.exponent bits = 0 then Sim.F64.fraction bits
      else 2 ^ 52 + Sim.F64.fraction bits) < 2 ^ 53 := by split <;> omega
  simp only [Sim.F64.trunc]
  generalize (if Sim.F64.exponent bits = 0 then Sim.F64.fraction bits
      else 2 ^ 52 + Sim.F64.fraction bits) = m at mantissa ⊢
  have magnitude : (if Sim.F64.exponent bits < 1075 then m / 2 ^ (1075 - Sim.F64.exponent bits)
      else m * 2 ^ (Sim.F64.exponent bits - 1075)) < 2 ^ (53 + 971) := by
    split
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
        (Nat.lt_of_lt_of_le mantissa (Nat.pow_le_pow_right (by decide) (Nat.le_add_right 53 971)))
    · exact mul_lt_two_pow mantissa (Nat.pow_le_pow_right (by decide) (by omega))
  split
  · rw [Int.natAbs_neg, Int.natAbs_natCast]; exact magnitude
  · rw [Int.natAbs_natCast]; exact magnitude

/-- A finite double truncates to an integer that is a term. -/
theorem intFits_trunc {bits : BitVec 64} (finite : Sim.F64.exponent bits < 2047) :
    intFits (Sim.F64.trunc bits) = true :=
  (intFits_iff _).mpr (Nat.lt_of_lt_of_le (trunc_bound finite) (pow64_le_bound (53 + 971) (by simp [bigArityMax])))

/-- `trunc/1` returns on every number that is a term. -/
theorem Prim.callSizeBif_trunc {runtime : Runtime World} {process : Process World}
    {modAtom funAtom : Nat} {arg : FullVal}
    (table : pureBif runtime.atomNames modAtom funAtom 1 = some .Trunc)
    (number : (∃ n, arg = .int n) ∨ ∃ bits, arg = .floatBits bits)
    (fits : oversized process [arg] = false) (caller : Nat) :
    ∃ n : Int, Prim.eval runtime caller process (.callSizeBif modAtom funAtom) [arg] =
      .values [.int n] process [] := by
  have same : runtime.bifArgs process modAtom funAtom [arg] = [arg] :=
    Runtime.bifArgs_of_no_ctx (by rcases number with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp) modAtom funAtom
  rw [Prim.eval_callSizeBif_eq_callBif fits]
  rcases number with ⟨n, rfl⟩ | ⟨bits, rfl⟩
  · have term : intFits n = true := by simpa [oversized, bitstringSizeArgs] using fits
    exact ⟨n, by simp only [Prim.eval, Runtime.callBif_pure (args := [.int n]) table, same,
      inlineBifOutcome, truncOutcome, intOutcome, term, ↓reduceIte]⟩
  · have finite : Sim.F64.exponent (BitVec.ofNat 64 bits.toNat) < 2047 := by
      simpa [oversized, bitstringSizeArgs] using fits
    exact ⟨_, by simp only [Prim.eval, Runtime.callBif_pure (args := [.floatBits bits]) table, same,
      inlineBifOutcome, truncOutcome, intOutcome, finite, intFits_trunc finite, ↓reduceIte]; rfl⟩

/-- `round/1`, `ceil/1` and `floor/1` return on every number that is a term. -/
theorem Prim.callSizeBif_rounding {runtime : Runtime World} {process : Process World}
    {modAtom funAtom : Nat} {arg : FullVal} {typed : TypedBif}
    (table : pureTyped runtime.atomNames modAtom funAtom 1 = some typed)
    (rounds : typed = .round ∨ typed = .ceil ∨ typed = .floor)
    (number : (∃ n, arg = .int n) ∨ ∃ bits, arg = .floatBits bits)
    (fits : oversized process [arg] = false) (caller : Nat) :
    ∃ n : Int, Prim.eval runtime caller process (.callSizeBif modAtom funAtom) [arg] =
      .values [.int n] process [] := by
  rw [Prim.eval_callSizeBif_eq_callBif fits]
  simp only [Prim.eval, Runtime.callBif_typed (args := [arg]) table]
  rcases number with ⟨n, rfl⟩ | ⟨bits, rfl⟩
  · exact ⟨n, by rcases rounds with rfl | rfl | rfl <;> rfl⟩
  · have finite : Sim.F64.exponent (BitVec.ofNat 64 bits.toNat) < 2047 := by
      simpa [oversized, bitstringSizeArgs] using fits
    rcases rounds with rfl | rfl | rfl <;>
      exact ⟨_, by simp only [typedBifOutcome, roundingOutcome_float _ finite]; rfl⟩

/-- `map_size/1` returns on every map. -/
theorem Prim.callBif_mapSize {runtime : Runtime World} {process : Process World} {modAtom funAtom : Nat}
    (table : pureTyped runtime.atomNames modAtom funAtom 1 = some .mapSize)
    (entries : List (FullVal × FullVal)) (caller : Nat) :
    Prim.eval runtime caller process (.callBif modAtom funAtom) [.map entries] =
      .values [.int entries.length] process [] := by
  simp only [Prim.eval, Runtime.callBif_typed (args := [.map entries]) table, mapSizeOutcome_map]

/-- `is_map_key/2` returns on every key and map. -/
theorem Prim.callBif_isMapKey {runtime : Runtime World} {process : Process World} {modAtom funAtom : Nat}
    (table : pureTyped runtime.atomNames modAtom funAtom 2 = some .isMapKey) (key : FullVal)
    (entries : List (FullVal × FullVal)) (caller : Nat) :
    Prim.eval runtime caller process (.callBif modAtom funAtom) [key, .map entries] =
      .values [FullVal.ofBool true (entries.any fun entry => entry.1.exactEq key)] process [] := by
  simp only [Prim.eval, Runtime.callBif_typed (args := [key, .map entries]) table, isMapKeyOutcome_map]

/-- FullSSA forms of the deterministic expressions keyed by CoreSSA GVN.
Literal definitions are represented by moves. Checked operations enter the
table only through their success edges. -/
def Prim.valueNumberable : Prim → Bool
  | .move | .add | .sub | .mul | .intDiv .. | .intRem .. | .unboxI64 |
    .isFloat .. | .floatUnbox | .floatFromTerm |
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

private theorem mapPutMany_withProcess (exact : Bool) (before after : Process World) :
    ∀ (entries : List (FullVal × FullVal)) (args : List FullVal),
      (mapPutMany exact before entries args).withProcess after = mapPutMany exact after entries args
  | _, [] => rfl
  | _, [_] => rfl
  | entries, key :: value :: rest => by
    unfold mapPutMany
    split
    · rfl
    · exact mapPutMany_withProcess exact before after (mapPut entries key value) rest

private theorem mapGetMany_withProcess (withResults : Bool) (before after : Process World)
    (args : List FullVal) :
    (mapGetMany withResults before args).withProcess after = mapGetMany withResults after args := by
  unfold mapGetMany
  split
  · split
    · rfl
    · split <;> rfl
  · rfl
  · rfl

/-- Map primitives (`hasMapFields`, `getMapElements`, `putMapAssoc`, `putMapExact`) neither read
nor modify the process state, caller module, or trace. -/
theorem Prim.eval_map_withProcess (op : Prim)
    (hop : op = .hasMapFields ∨ op = .getMapElements ∨ op = .putMapAssoc ∨ op = .putMapExact)
    (runtime : Runtime World) (c1 c2 : Nat) (before after : Process World) (args : List FullVal) :
    (op.eval runtime c1 before args).withProcess after = op.eval runtime c2 after args := by
  rcases hop with rfl | rfl | rfl | rfl
  · exact mapGetMany_withProcess false before after args
  · exact mapGetMany_withProcess true before after args
  · cases args with
    | nil => rfl
    | cons hd tl => cases hd <;> first | rfl | exact mapPutMany_withProcess false before after _ tl
  · cases args with
    | nil => rfl
    | cons hd tl => cases hd <;> first | rfl | exact mapPutMany_withProcess true before after _ tl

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

/-- The primitive and the call (`arithBifOutcome`, `Runtime.callBif_arith`) are the same value: the decoder may
read `erlang:'+'/2` as `.add`, the lifter may emit `CallBif`. -/
theorem Prim.eval_boxedPrim_eq_arithBif (runtime : Runtime World) (caller : Nat) (process : Process World)
    (op : I64Op) (a b : FullVal) :
    Prim.eval runtime caller process op.boxedPrim [a, b] =
      match arithBifOutcome op [a, b] with
      | .returned value => .values [value] process
      | .raised exception => .failed exception process := by
  rw [Prim.eval_boxedPrim, arithOutcome_eq_class]
  simp only [arithBifOutcome]
  cases arithClass (mixedArithmetic op.floatOp op.eval a b) <;> rfl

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
    cases rest.mapM (mapGet _) with
    | some _ => simp
    | none => cases rest.find? (fun k => (mapGet _ k).isNone) <;> simp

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
    | ((try dsimp only); (try split) <;> (try split) <;> (try split) <;>
        simp [outcomeHeapMono])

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
    · generalize hr : runtime.callBif proc caller _ _ _ = r
      have hh := congrArg (fun r : BifOutcome × Process World × Trace => r.2.1.heap) hr
      simp only [Runtime.callBif_heap] at hh
      obtain ⟨o, u, t⟩ := r
      dsimp only at hh
      cases o <;> simp only [outcomeHeapMono, hh, Nat.le_refl]
    · split
      · trivial
      · generalize hr : runtime.callBif proc caller _ _ _ = r
        have hh := congrArg (fun r : BifOutcome × Process World × Trace => r.2.1.heap) hr
        simp only [Runtime.callBif_heap] at hh
        obtain ⟨o, u, t⟩ := r
        dsimp only at hh
        cases o <;> simp only [outcomeHeapMono, hh, Nat.le_refl]
    · generalize hr : runtime.callBif proc caller _ _ _ = r
      have hh := congrArg (fun r : BifOutcome × Process World × Trace => r.2.1.heap) hr
      simp only [Runtime.callBif_heap] at hh
      obtain ⟨o, u, t⟩ := r
      dsimp only at hh
      cases o <;> simp only [outcomeHeapMono, hh, Nat.le_refl]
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
  | .bsStartMatch | .bsStartMatchNoFail | .bsGetPosition | .bsSetPosition | .bsGetTail | .recvNext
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


/-! ## Every primitive keeps `ApplyFree` (APPLY-VIA-CALLFUN-MACH step 3)

A primitive builds its results from its arguments, the mailbox and the builtin oracle, and builds
no export fun or `.legacy` fun except `makeFun` of its own target (`Prim.ApplyFreeOp`). So
`ApplyFree` arguments, an `ApplyFree` mailbox and `ApplyFree` builtin results give `ApplyFree`
results, exception and mailbox (`Prim.eval_applyFree`). -/

section ApplyFree

variable (names : Nat → String)

/-- Every message of the mailbox, and the peeked one, is `ApplyFree`. -/
abbrev Mailbox.ApplyFree (mb : Mailbox) : Prop :=
  (∀ m ∈ mb.messages, m.value.ApplyFree names) ∧ ∀ m, mb.peeked = some m → m.value.ApplyFree names

/-- A primitive's outcome whose values (or exception) and mailbox are `ApplyFree`. -/
def PrimOutcome.ApplyFree : PrimOutcome World → Prop
  | .values vals process _ => (∀ v ∈ vals, v.ApplyFree names) ∧ process.mailbox.ApplyFree names
  | .failed exception process _ => exception.ApplyFree names ∧ process.mailbox.ApplyFree names
  | .malformed => True

/-- The static operands of a primitive that may put a fun or a value into its result: `makeFun`'s
target is no `.legacy` fun and no export fun naming `erlang:apply/2,3`, and a record layout's
defaults are `ApplyFree`. -/
def Prim.ApplyFreeOp : Prim → Prop
  | .makeFun target => (∀ e, target ≠ .legacy e) ∧
      ∀ m f a, target = .exported m f a → ¬ IsApplyName names m f a
  | .putRecord layout _ _ => ∀ d ∈ layout.defaults, ∀ v, d.2 = some v → v.ApplyFree names
  | .createRecord (some layout) _ _ _ => ∀ d ∈ layout.defaults, ∀ v, d.2 = some v → v.ApplyFree names
  | _ => True

variable {names}

private theorem af_nil : FullVal.ApplyFree names .nil := .nil
private theorem af_atom (a : Nat) : FullVal.ApplyFree names (.atom a) := .atom a
private theorem af_int (n : Int) : FullVal.ApplyFree names (.int n) := .int n

private theorem exc_af_atom (c : ExcClass) (a : Nat) :
    Exception.ApplyFree names ⟨c, .atom a, .nil⟩ := ⟨.atom a, .nil⟩

private theorem badarg_af : Exception.ApplyFree names badarg := exc_af_atom _ _

private theorem taggedError_af {tag : Nat} {v : FullVal} (h : v.ApplyFree names) :
    (taggedError tag v).ApplyFree names :=
  ⟨.tuple (by intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [.atom _, h]), .nil⟩

private theorem recordFieldError_af (tag m n f : Nat) :
    (recordFieldError tag m n f).ApplyFree names := by
  refine ⟨.tuple ?_, .nil⟩
  intro x hx
  simp at hx
  rcases hx with rfl | rfl
  · exact .atom _
  · refine .tuple ?_
    intro y hy
    simp at hy
    rcases hy with rfl | rfl
    · exact .tuple (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> exact .atom _)
    · exact .atom _

theorem unpackStacktrace_af {raw : FullVal} (h : raw.ApplyFree names) :
    (unpackStacktrace raw).2.ApplyFree names := by
  cases raw
  case rawStacktrace cls t => cases h with | rawStacktrace ht => exact ht
  case cons => exact h
  all_goals exact .nil

private theorem mapGet_af {entries : List (FullVal × FullVal)}
    (h : ∀ e ∈ entries, e.1.ApplyFree names ∧ e.2.ApplyFree names) {key v : FullVal}
    (got : mapGet entries key = some v) : v.ApplyFree names := by
  unfold mapGet at got
  obtain ⟨⟨k, w⟩, mem, hw⟩ := List.exists_of_findSome?_eq_some got
  by_cases hk : k.exactEq key = true
  · simp only [hk, ite_true, Option.some.injEq] at hw
    subst hw; exact (h _ mem).2
  · simp [hk] at hw

private theorem mapReplace_af {key value : FullVal} (hv : value.ApplyFree names) :
    ∀ {entries : List (FullVal × FullVal)},
      (∀ e ∈ entries, e.1.ApplyFree names ∧ e.2.ApplyFree names) →
      ∀ e ∈ mapReplace entries key value, e.1.ApplyFree names ∧ e.2.ApplyFree names
  | [], _, _, he => by simp [mapReplace] at he
  | (k, w) :: rest, h, e, he => by
    unfold mapReplace at he
    split at he
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨(h _ (List.mem_cons_self ..)).1, hv⟩
      · exact h _ (List.mem_cons_of_mem _ he)
    · rcases List.mem_cons.mp he with rfl | he
      · exact h _ (List.mem_cons_self ..)
      · exact mapReplace_af hv (fun x hx => h x (List.mem_cons_of_mem _ hx)) e he

private theorem mapPut_af {entries : List (FullVal × FullVal)} {key value : FullVal}
    (h : ∀ e ∈ entries, e.1.ApplyFree names ∧ e.2.ApplyFree names)
    (hk : key.ApplyFree names) (hv : value.ApplyFree names) :
    ∀ e ∈ mapPut entries key value, e.1.ApplyFree names ∧ e.2.ApplyFree names := by
  unfold mapPut
  split
  · exact mapReplace_af hv h
  · intro e he
    rcases FullVal.mem_insertKey he with rfl | he
    · exact ⟨hk, hv⟩
    · exact h e he

private theorem mapPutMany_af (exactOnly : Bool) (proc : Process World)
    (hmb : proc.mailbox.ApplyFree names) :
    ∀ (entries : List (FullVal × FullVal)) (args : List FullVal),
      (∀ e ∈ entries, e.1.ApplyFree names ∧ e.2.ApplyFree names) →
      (∀ a ∈ args, a.ApplyFree names) →
      (mapPutMany exactOnly proc entries args).ApplyFree names
  | entries, [], h, _ => by
    unfold mapPutMany
    refine ⟨?_, hmb⟩
    intro v hv
    simp at hv
    subst hv
    exact .map (fun e he => (h e he).1) (fun e he => (h e he).2)
  | _, [_], _, _ => by unfold mapPutMany; trivial
  | entries, a :: b :: tail, h, ha => by
    unfold mapPutMany
    split
    · exact ⟨taggedError_af (ha a (by simp)), hmb⟩
    · exact mapPutMany_af exactOnly proc hmb _ tail
        (mapPut_af h (ha a (by simp)) (ha b (by simp)))
        (fun x hx => ha x (by simp [hx]))
  termination_by _ args => args.length

private theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ b ∈ l2, ∃ a ∈ l1, R a b
  | _, _, .nil, _, hb => by cases hb
  | _, _, .cons hr rest, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hr⟩
    · obtain ⟨a, ha, r⟩ := forall₂_mem_right rest b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, r⟩

private theorem mapGetMany_af (extract : Bool) (proc : Process World)
    (hmb : proc.mailbox.ApplyFree names) (args : List FullVal)
    (ha : ∀ a ∈ args, a.ApplyFree names) :
    (mapGetMany extract proc args).ApplyFree names := by
  unfold mapGetMany
  split
  · rename_i entries keys
    have hm : (FullVal.map entries).ApplyFree names := ha _ (by simp)
    have he : ∀ e ∈ entries, e.1.ApplyFree names ∧ e.2.ApplyFree names := by
      cases hm with
      | map h1 h2 => exact fun e m => ⟨h1 e m, h2 e m⟩
    split
    · rename_i vals got
      refine ⟨?_, hmb⟩
      split
      · intro v hv
        obtain ⟨k, -, hk⟩ := forall₂_mem_right (List.mapM_eq_some_iff_forall₂.mp got) v hv
        exact mapGet_af he hk
      · simp
    · split
      · rename_i k hk
        exact ⟨taggedError_af (ha k (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hk))), hmb⟩
      · exact ⟨badarg_af, hmb⟩
  · exact ⟨taggedError_af (ha _ (by simp)), hmb⟩
  · trivial

private theorem givenValue_af {keys : List Nat} {values : List FullVal}
    (h : ∀ v ∈ values, v.ApplyFree names) {key : Nat} {v : FullVal}
    (got : givenValue keys values key = some v) : v.ApplyFree names := by
  unfold givenValue at got
  obtain ⟨⟨k, w⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp got
  exact h _ (List.of_mem_zip (List.mem_of_find?_eq_some hf)).2

private theorem updateFields_ok_af {badfield m n : Nat} {fields : List (Nat × FullVal)}
    {keys : List Nat} {values : List FullVal} {updated : List (Nat × FullVal)}
    (hf : ∀ f ∈ fields, f.2.ApplyFree names) (hv : ∀ v ∈ values, v.ApplyFree names)
    (h : updateFields badfield m n fields keys values = .ok updated) :
    ∀ f ∈ updated, f.2.ApplyFree names := by
  unfold updateFields at h
  split at h
  · cases h
  · cases h
    intro f hm
    simp only [List.mem_map] at hm
    obtain ⟨⟨k, old⟩, mem, rfl⟩ := hm
    cases hg : givenValue keys values k with
    | none => simpa [hg] using hf _ mem
    | some w => simpa [hg] using givenValue_af hv hg

private theorem updateFields_error_af {badfield m n : Nat} {fields : List (Nat × FullVal)}
    {keys : List Nat} {values : List FullVal} {e : Exception}
    (h : updateFields badfield m n fields keys values = .error e) : e.ApplyFree names := by
  unfold updateFields at h
  split at h
  · cases h; exact recordFieldError_af _ _ _ _
  · cases h

private theorem createFields_ok_af {layout : RecordLayout} {badfield novalue : Nat}
    {keys : List Nat} {values : List FullVal} {fields : List (Nat × FullVal)}
    (hd : ∀ d ∈ layout.defaults, ∀ v, d.2 = some v → v.ApplyFree names)
    (hv : ∀ v ∈ values, v.ApplyFree names)
    (h : createFields layout badfield novalue keys values = .ok fields) :
    ∀ f ∈ fields, f.2.ApplyFree names := by
  unfold createFields at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · cases h
      intro f hm
      simp only [List.mem_map] at hm
      obtain ⟨⟨k, d⟩, mem, rfl⟩ := hm
      cases hg : givenValue keys values k with
      | some w => simpa [hg] using givenValue_af hv hg
      | none =>
        cases hdv : d with
        | none => simp only [Option.orElse, Option.getD]; exact .nil
        | some w => simpa [hg, hdv, Option.orElse] using hd _ mem w hdv

private theorem createFields_error_af {layout : RecordLayout} {badfield novalue : Nat}
    {keys : List Nat} {values : List FullVal} {e : Exception}
    (h : createFields layout badfield novalue keys values = .error e) : e.ApplyFree names := by
  unfold createFields at h
  split at h
  · cases h; exact recordFieldError_af _ _ _ _
  · dsimp only at h
    split at h
    · cases h; exact recordFieldError_af _ _ _ _
    · cases h

private theorem updateTuple_af :
    ∀ {fields : List FullVal} {indices : List Nat} {values updated : List FullVal},
      (∀ f ∈ fields, f.ApplyFree names) → (∀ v ∈ values, v.ApplyFree names) →
      updateTuple fields indices values = some updated → ∀ f ∈ updated, f.ApplyFree names
  | fields, [], [], updated, hf, _, h => by
    simp only [updateTuple, Option.some.injEq] at h; subst h; exact hf
  | fields, i :: indices, v :: values, updated, hf, hv, h => by
    simp only [updateTuple] at h
    split at h
    · refine updateTuple_af (fun x hx => ?_) (fun x hx => hv x (List.mem_cons_of_mem _ hx)) h
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hf x hx
      · exact hv _ (List.mem_cons_self ..)
    · cases h
  | _, [], _ :: _, _, _, _, h => by simp [updateTuple] at h
  | _, _ :: _, [], _, _, _, h => by simp [updateTuple] at h

private theorem arithOutcome_af (proc : Process World) (hmb : proc.mailbox.ApplyFree names)
    {r : Option FullVal} (hr : ∀ v, r = some v → v.ApplyFree names) :
    (arithOutcome proc r).ApplyFree names := by
  unfold arithOutcome
  split
  · split
    · exact ⟨by simp, hmb⟩
    · exact ⟨exc_af_atom _ _, hmb⟩
  · rename_i v _
    exact ⟨by simpa using hr v rfl, hmb⟩
  · exact ⟨exc_af_atom _ _, hmb⟩

private theorem mixedArithmetic_af {op : FloatOp} {f : Int → Int → Int} {a b v : FullVal}
    (h : mixedArithmetic op f a b = some v) : v.ApplyFree names := by
  unfold mixedArithmetic at h
  split at h
  · cases h; exact .int _
  · obtain ⟨⟨bits, rfl⟩, -⟩ := mixedFloat_some h
    exact .floatBits _

private theorem consume_af (proc : Process World) (hmb : proc.mailbox.ApplyFree names)
    (ref : FullVal) (width : MatchCtx → Option Nat) (read : BitSlice → List FullVal)
    (hread : ∀ s, ∀ v ∈ read s, v.ApplyFree names) :
    (consume proc ref width read).ApplyFree names := by
  unfold consume
  split
  · split
    · exact ⟨hread _, hmb⟩
    · exact ⟨badarg_af, hmb⟩
  · exact ⟨badarg_af, hmb⟩

private theorem consumeDecoded_af (proc : Process World) (hmb : proc.mailbox.ApplyFree names)
    (ref : FullVal) (decode : List Bool → Option (List FullVal × Nat))
    (hdec : ∀ bits vals w, decode bits = some (vals, w) → ∀ v ∈ vals, v.ApplyFree names) :
    (consumeDecoded proc ref decode).ApplyFree names := by
  unfold consumeDecoded
  split
  · split
    · rename_i vals w hd
      split
      · exact ⟨hdec _ _ _ hd, hmb⟩
      · exact ⟨badarg_af, hmb⟩
    · exact ⟨badarg_af, hmb⟩
  · exact ⟨badarg_af, hmb⟩

private theorem mailbox_af_reserve {mb : Mailbox} (h : mb.ApplyFree names) (k : Nat) :
    (mb.reserve k).2.ApplyFree names := h

private theorem mailbox_af_bind {mb : Mailbox} (h : mb.ApplyFree names) (i : Nat) (r : EntityId) :
    (mb.bind i r).ApplyFree names := h

private theorem mailbox_af_useMarker {mb : Mailbox} (h : mb.ApplyFree names) (r : EntityId) :
    (mb.useMarker r).ApplyFree names := by
  unfold Mailbox.useMarker
  split
  · exact h
  · exact ⟨h.1, fun _ hm => by cases hm⟩

private theorem mailbox_af_clearMarker {mb : Mailbox} (h : mb.ApplyFree names) (r : EntityId) :
    (mb.clearMarker r).ApplyFree names := h

private theorem mailbox_af_advance {mb : Mailbox} (h : mb.ApplyFree names) :
    mb.advance.ApplyFree names := by
  unfold Mailbox.advance
  split
  · exact h
  · split
    · exact ⟨h.1, fun _ hm => by cases hm⟩
    · exact ⟨h.1, fun _ hm => by cases hm⟩

private theorem mailbox_af_reset {mb : Mailbox} (h : mb.ApplyFree names) :
    mb.reset.ApplyFree names := ⟨h.1, fun _ hm => by cases hm⟩

private theorem mailbox_af_peek {mb : Mailbox} (h : mb.ApplyFree names) {m : Message}
    (hp : mb.peek = some m) : m.value.ApplyFree names := by
  unfold Mailbox.peek at hp
  cases h1 : mb.messages.find? (fun m => m.priority && m.id ≥ mb.priorityCursor) with
  | some m' =>
    rw [h1] at hp
    simp only [Option.orElse, Option.some.injEq] at hp
    subst hp
    exact h.1 _ (List.mem_of_find?_eq_some h1)
  | none =>
    rw [h1] at hp
    simp only [Option.orElse] at hp
    exact h.1 _ (List.mem_of_find?_eq_some hp)

private theorem mailbox_af_remove {mb : Mailbox} (h : mb.ApplyFree names) {v : FullVal}
    {mb' : Mailbox} (hr : mb.remove = some (v, mb')) : v.ApplyFree names ∧ mb'.ApplyFree names := by
  unfold Mailbox.remove at hr
  cases hp : mb.peeked with
  | none => simp [hp] at hr
  | some msg =>
    simp [hp] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨h.2 _ hp, ?_, fun _ hm => by cases hm⟩
    intro m hm
    exact h.1 _ (List.mem_filter.mp hm).1

theorem bitstringSizeArgs_af (proc : Process World) {args : List FullVal}
    (ha : ∀ a ∈ args, a.ApplyFree names) : ∀ a ∈ bitstringSizeArgs proc args, a.ApplyFree names := by
  unfold bitstringSizeArgs
  split
  · intro a hm
    simp at hm
    subst hm
    split
    · exact .bitstring _
    · exact .matchCtx _
  · exact ha

theorem bifArgs_af (runtime : Runtime World) (proc : Process World) (m f : Nat) {args : List FullVal}
    (ha : ∀ a ∈ args, a.ApplyFree names) : ∀ a ∈ runtime.bifArgs proc m f args, a.ApplyFree names := by
  unfold Runtime.bifArgs
  split
  · exact bitstringSizeArgs_af proc ha
  · exact bitstringSizeArgs_af proc ha
  · exact ha

private theorem af_ofBool (boxed b : Bool) : (FullVal.ofBool boxed b).ApplyFree names := by
  cases boxed <;> cases b <;> simp [FullVal.ofBool]

private theorem loopRec_af (runtime : Runtime World) (proc : Process World) (args : List FullVal)
    (hlook : (runtime.lookIn proc).mailbox.ApplyFree names) :
    (evalIndependent runtime proc .loopRec args).ApplyFree names := by
  cases args with
  | cons => trivial
  | nil =>
    simp only [evalIndependent]
    split
    · rename_i msg hm
      have hv := mailbox_af_peek hlook hm
      refine ⟨fun v h => ?_, hlook.1, fun m h => ?_⟩
      · simp only [List.mem_singleton] at h; subst h; exact hv
      · cases h; exact hv
    · exact ⟨badarg_af, hlook.1, fun m h => by cases h⟩

private theorem recvMarkerReserve_af (runtime : Runtime World) (proc : Process World)
    (args : List FullVal) (hlook : (runtime.lookIn proc).mailbox.ApplyFree names) :
    (evalIndependent runtime proc .recvMarkerReserve args).ApplyFree names := by
  cases args with
  | cons => trivial
  | nil =>
    refine ⟨fun v h => ?_, mailbox_af_reserve hlook runtime.markerSlots⟩
    simp only [List.mem_singleton] at h
    subst h
    exact .int _

private theorem evalIndependent_af (runtime : Runtime World) (proc : Process World) (op : Prim)
    (args : List FullVal) (hop : op.ApplyFreeOp names) (hargs : ∀ a ∈ args, a.ApplyFree names)
    (hmb : proc.mailbox.ApplyFree names)
    (hsend : ∀ d m e w, d.ApplyFree names → m.ApplyFree names →
      runtime.send proc.world proc.pid d m = (.raised e, w) → e.ApplyFree names)
    (hlook : (runtime.lookIn proc).mailbox.ApplyFree names) :
    (evalIndependent runtime proc op args).ApplyFree names := by
  by_cases isLook : op = .loopRec
  · subst isLook; exact loopRec_af runtime proc args hlook
  by_cases isReserve : op = .recvMarkerReserve
  · subst isReserve; exact recvMarkerReserve_af runtime proc args hlook
  unfold evalIndependent
  split
  all_goals first
    | exact absurd rfl isLook
    | exact absurd rfl isReserve
    | trivial
    | (unfold arithmetic; split
       · exact arithOutcome_af proc hmb (fun v h => mixedArithmetic_af h)
       · trivial)
    | (unfold fixnumCheckedOutcome; split
       · split
         · rename_i h
           obtain ⟨_, _, -, -, rfl, -⟩ := fixnumArith_some h
           exact ⟨by simp, hmb⟩
         · exact ⟨exc_af_atom _ _, hmb⟩
       · trivial)
    | (unfold divRem; split <;> (try split) <;> (try split) <;>
         first | trivial | exact ⟨by simp, hmb⟩ | exact ⟨exc_af_atom _ _, hmb⟩)
    | (unfold floatArith; dsimp only; split
       · split
         · exact ⟨exc_af_atom _ _, hmb⟩
         · split
           · exact ⟨by simp, hmb⟩
           · exact ⟨exc_af_atom _ _, hmb⟩
       · trivial)
    | (unfold bsGetFloatAt; split
       · split
         · exact consumeDecoded_af proc hmb _ _ (by
             intro bits vals w h v hv
             obtain ⟨⟨x, y⟩, -, he⟩ := Option.map_eq_some_iff.mp h
             cases he; simp at hv; subst hv; simp)
         · exact ⟨badarg_af, hmb⟩
       · exact ⟨badarg_af, hmb⟩)
    | (exact consumeDecoded_af proc hmb _ _ (by
         intro bits vals w h v hv
         obtain ⟨⟨x, y⟩, -, he⟩ := Option.map_eq_some_iff.mp h
         cases he; split at hv <;> simp_all))
    | (exact consume_af proc hmb _ _ _ (by intro s v hv; simp at hv; subst hv; simp))
    | (exact consume_af proc hmb _ _ _ (by intro s v hv; simp at hv))
    | (exact mapGetMany_af _ proc hmb args hargs)
    | (simp only [List.mem_cons, forall_eq_or_imp, af_map_iff] at hargs
       exact mapPutMany_af _ proc hmb _ _ (fun e he => ⟨hargs.1.1 e he, hargs.1.2 e he⟩) hargs.2)
    | (repeat' split
       all_goals (try simp only [apply_ite (PrimOutcome.ApplyFree names)])
       all_goals (try split_ifs)
       all_goals simp only [PrimOutcome.ApplyFree, Exception.ApplyFree, taggedError, badarg,
          recordFieldError, bsCreateBinFailure, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, and_true, af_tuple_iff, af_cons_iff, af_record_iff,
          af_map_iff, af_raw_iff] at hargs ⊢
       all_goals first
         | trivial
         | (refine ⟨?_, hmb⟩
            first
              | (intro v hv; cases hv; done)
              | exact .int _ | exact .floatBits _ | exact .f64 _ | exact .i64 _ | exact .bool _
              | exact .atom _ | exact .nil | exact .bitstring _ | exact .matchCtx _
              | exact af_ofBool _ _ | assumption | exact hargs.1 | exact hargs.2
              | exact unpackStacktrace_af hargs
              | (rename_i heq; exact hargs _ (List.mem_of_getElem? heq))
              | (simp; done)
            done)
         | exact ⟨⟨.atom _, .nil⟩, hmb⟩
         | (simp_all [af_ofBool, unpackStacktrace_af]; done)
         | exact ⟨fun _ h => h.elim, mailbox_af_useMarker hmb _⟩
         | exact ⟨fun _ h => h.elim, mailbox_af_clearMarker hmb _⟩
         | exact ⟨fun _ h => h.elim, mailbox_af_bind hmb _ _⟩
         | exact ⟨fun _ h => h.elim, mailbox_af_advance hmb⟩
         | exact ⟨fun _ h => h.elim, mailbox_af_reset hmb⟩
         | exact ⟨trivial, mailbox_af_useMarker hmb _⟩
         | exact ⟨trivial, mailbox_af_clearMarker hmb _⟩
         | exact ⟨trivial, mailbox_af_bind hmb _ _⟩
         | exact ⟨trivial, mailbox_af_advance hmb⟩
         | exact ⟨trivial, mailbox_af_reset hmb⟩
         | (rename_i heq; exact ⟨fun _ h => h.elim, (mailbox_af_remove hmb heq).2⟩)
         | (rename_i heq; exact ⟨trivial, (mailbox_af_remove hmb heq).2⟩)
         | (rename_i heq; have := mailbox_af_reserve hmb runtime.markerSlots; rw [heq] at this
            exact ⟨.int _, this⟩)
         | exact ⟨⟨.atom _, .nil⟩, hmb.1, fun m hm => by cases hm⟩
         | exact ⟨⟨⟨.atom _, hargs.1⟩, .nil⟩, hmb⟩
         | exact ⟨⟨⟨.atom _, hargs⟩, .nil⟩, hmb⟩
         | (split <;> exact ⟨⟨.atom _, .nil⟩, hmb⟩)
         | (rename_i heq; exact ⟨hsend _ _ _ _ hargs.1 hargs.2 heq, hmb⟩)
         | (rename_i heq; exact ⟨hsend _ _ _ _ (hargs _ (by simp)) (hargs _ (by simp)) heq, hmb⟩)
         | (rename_i heq; have := congrArg Prod.snd heq; simp only at this
            exact ⟨⟨hargs.2, this ▸ unpackStacktrace_af hargs.1⟩, hmb⟩)
         | (rename_i heq; exact ⟨mailbox_af_peek hmb heq, hmb.1,
              fun m hm => by cases hm; exact mailbox_af_peek hmb heq⟩)
         | exact ⟨trivial, hmb.1, fun m hm => by cases hm⟩
         | (rename_i heq; have := congrArg Prod.snd heq; simp only at this; subst this
            exact ⟨⟨hargs.2.1, unpackStacktrace_af hargs.1⟩, hmb⟩)
         | (rename_i heq; exact ⟨⟨hargs.2.1, unpackStacktrace_af hargs.2.2⟩, hmb⟩)
         | (rename_i heq; exact ⟨updateTuple_af hargs.1 hargs.2 heq, hmb⟩)
         | (rename_i heq; exact ⟨updateFields_ok_af hargs.1 hargs.2 heq, hmb⟩)
         | (rename_i heq; exact ⟨updateFields_error_af heq, hmb⟩)
         | (rename_i heq; exact ⟨createFields_ok_af hop hargs heq, hmb⟩)
         | (rename_i heq; exact ⟨createFields_error_af heq, hmb⟩)
         | (refine ⟨fun x hx => ?_, hmb⟩
            rcases List.mem_or_eq_of_mem_set hx with hx | rfl
            · exact hargs.1 x hx
            · exact hargs.2)
         | (rename_i heq; exact ⟨hargs _ (List.mem_of_find?_eq_some heq), hmb⟩)
         | (rename_i heq; exact ⟨(hargs.1 _ (List.mem_of_find?_eq_some heq)), hmb⟩)
         | (refine ⟨?_, hmb⟩
            rename_i target
            cases target with
            | «local» => exact .localFn hargs
            | exported m f a => exact .exportedFn (hop.2 m f a rfl) hargs
            | legacy e => exact absurd rfl (hop.1 e))
         | (split <;> simp_all [af_ofBool]; done))

/-- **Every primitive keeps `ApplyFree`.** -/
theorem Prim.eval_applyFree (runtime : Runtime World) (caller : Nat) (process : Process World)
    (op : Prim) (args : List FullVal) (hop : op.ApplyFreeOp names)
    (hargs : ∀ a ∈ args, a.ApplyFree names) (hmb : process.mailbox.ApplyFree names)
    (hbif : ∀ m f, (op = .callBif m f ∨ op = .callSizeBif m f ∧ oversized process args = false ∨
        op = .callTotalBif m f ∧ ∃ value, (runtime.bifCall process caller m f args).1 = .returned value) →
      (runtime.bifCall process caller m f args).1.ApplyFree names)
    (hsend : ∀ d m e w, d.ApplyFree names → m.ApplyFree names →
      runtime.send process.world process.pid d m = (.raised e, w) →
      e.ApplyFree names)
    (hlook : (runtime.lookIn process).mailbox.ApplyFree names) :
    (Prim.eval runtime caller process op args).ApplyFree names := by
  unfold Prim.eval
  split
  · -- `putRecord`
    split
    · split
      · trivial
      · split
        · split
          · rename_i heq; exact ⟨fun v hv => by
              simp only [List.mem_singleton] at hv; subst hv
              exact .record (createFields_ok_af hop hargs heq), hmb⟩
          · rename_i heq; exact ⟨createFields_error_af heq, hmb⟩
        · trivial
    · have hr := hargs _ (List.mem_cons_self ..)
      have hv : ∀ v ∈ _, FullVal.ApplyFree names v := fun v hv => hargs v (List.mem_cons_of_mem _ hv)
      simp only [af_record_iff] at hr
      split
      · trivial
      · split
        · rename_i heq; exact ⟨fun v hm => by
            simp only [List.mem_singleton] at hm; subst hm
            exact .record (updateFields_ok_af hr hv heq), hmb⟩
        · rename_i heq; exact ⟨updateFields_error_af heq, hmb⟩
    · exact ⟨taggedError_af (hargs _ (List.mem_cons_self ..)), hmb⟩
    · trivial
  · -- `getRecordElements`
    split
    · have hr := hargs _ (List.mem_singleton_self _)
      simp only [af_record_iff] at hr
      split
      · rename_i vals got
        refine ⟨fun v hv => ?_, hmb⟩
        obtain ⟨k, -, hk⟩ := forall₂_mem_right (List.mapM_eq_some_iff_forall₂.mp got) v hv
        obtain ⟨⟨k', w⟩, mem, hw⟩ := List.exists_of_findSome?_eq_some hk
        by_cases hkk : k' = k
        · simp only [hkk, ite_true, Option.some.injEq] at hw; subst hw; exact hr _ mem
        · simp [hkk] at hw
      · exact ⟨badarg_af, hmb⟩
    · exact ⟨badarg_af, hmb⟩
    · trivial
  · -- `callBif`
    have hb := hbif _ _ (.inl rfl)
    simp only [Runtime.callBif_bifStep]
    generalize runtime.bifCall process caller _ _ args = r at hb ⊢
    obtain ⟨o, w, t⟩ := r
    dsimp only
    cases o with
    | returned v => exact ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hb, hmb⟩
    | raised e => exact ⟨hb, hmb⟩
  · -- `callSizeBif`
    split
    · trivial
    · rename_i fits
      have hb := hbif _ _ (.inr (.inl ⟨rfl, by simpa using fits⟩))
      simp only [Runtime.callBif_bifStep]
      generalize runtime.bifCall process caller _ _ args = r at hb ⊢
      obtain ⟨o, w, t⟩ := r
      dsimp only
      cases o with
      | returned v =>
        exact ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hb, hmb⟩
      | raised e => exact ⟨hb, hmb⟩
  · -- `callTotalBif`
    have hb := fun returned => hbif _ _ (.inr (.inr ⟨rfl, returned⟩))
    simp only [Runtime.callBif_bifStep]
    generalize runtime.bifCall process caller _ _ args = r at hb ⊢
    obtain ⟨o, w, t⟩ := r
    dsimp only
    cases o with
    | returned v =>
      exact ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hb ⟨x, rfl⟩, hmb⟩
    | raised e => trivial
  · exact evalIndependent_af runtime process op args hop hargs hmb hsend hlook

end ApplyFree

section MailboxWorldIndep

private def mwIndep {World : Type} (proc : Process World) (mb' : Mailbox) (w' : World)
    (out out' : PrimOutcome World) : Prop :=
  match out with
  | .values defs proc' tr =>
    out' = .values defs { proc' with mailbox := mb', world := w' } tr ∧
    proc'.pid = proc.pid ∧ proc'.world = proc.world
  | .failed exc proc' tr =>
    out' = .failed exc { proc' with mailbox := mb', world := w' } tr ∧
    proc'.pid = proc.pid ∧ proc'.world = proc.world
  | .malformed => out' = .malformed

private theorem consume_mwIndep {World : Type} (proc : Process World) (mb' : Mailbox) (w' : World)
    (ref : FullVal) (width : MatchCtx → Option Nat) (read : BitSlice → List FullVal) :
    mwIndep proc mb' w' (consume proc ref width read)
      (consume { proc with mailbox := mb', world := w' } ref width read) := by
  have hgc : getCtx { proc with mailbox := mb', world := w' } ref = getCtx proc ref := by
    unfold getCtx; cases ref <;> rfl
  unfold consume
  rw [hgc]
  cases getCtx proc ref with
  | none => simp [mwIndep]
  | some p =>
    rcases p with ⟨addr, ctx⟩
    dsimp only
    cases (width ctx).bind ctx.take with
    | none => simp [mwIndep]
    | some pr => simp [mwIndep]

private theorem consumeDecoded_mwIndep {World : Type} (proc : Process World) (mb' : Mailbox)
    (w' : World) (ref : FullVal) (decode : List Bool → Option (List FullVal × Nat)) :
    mwIndep proc mb' w' (consumeDecoded proc ref decode)
      (consumeDecoded { proc with mailbox := mb', world := w' } ref decode) := by
  have hgc : getCtx { proc with mailbox := mb', world := w' } ref = getCtx proc ref := by
    unfold getCtx; cases ref <;> rfl
  unfold consumeDecoded
  rw [hgc]
  cases getCtx proc ref with
  | none => simp [mwIndep]
  | some p =>
    rcases p with ⟨addr, ctx⟩
    dsimp only
    cases decode (ctx.slice.bits.drop ctx.position) with
    | none => simp [mwIndep]
    | some pr =>
      rcases pr with ⟨values, width⟩
      dsimp only
      cases ctx.seek (ctx.position + width) with
      | none => simp [mwIndep]
      | some next => simp [mwIndep]

private theorem floatArith_mwIndep {World : Type} (proc : Process World) (mb' : Mailbox) (w' : World)
    (fop : FloatOp) (a b : UInt64) :
    mwIndep proc mb' w' (floatArith fop proc a b)
      (floatArith fop { proc with mailbox := mb', world := w' } a b) := by
  unfold floatArith
  dsimp only
  split
  · split <;> (try split) <;> simp [mwIndep]
  · simp [mwIndep]

private theorem arithmetic_mwIndep {World : Type} (proc : Process World) (mb' : Mailbox) (w' : World)
    (fop : FloatOp) (f : Int → Int → Int) (args : List FullVal) :
    mwIndep proc mb' w' (arithmetic fop f proc args)
      (arithmetic fop f { proc with mailbox := mb', world := w' } args) := by
  unfold arithmetic
  split
  · unfold arithOutcome
    split <;> (try split) <;> simp [mwIndep]
  · simp [mwIndep]

private theorem fixnumChecked_mwIndep {World : Type} (proc : Process World) (mb' : Mailbox)
    (w' : World) (iop : I64Op) (args : List FullVal) :
    mwIndep proc mb' w' (fixnumCheckedOutcome iop proc args)
      (fixnumCheckedOutcome iop { proc with mailbox := mb', world := w' } args) := by
  unfold fixnumCheckedOutcome
  split <;> (try split) <;> simp [mwIndep]

private theorem divRem_mwIndep {World : Type} (proc : Process World) (mb' : Mailbox) (w' : World)
    (isRem raw : Bool) (args : List FullVal) :
    mwIndep proc mb' w' (divRem isRem raw proc args)
      (divRem isRem raw { proc with mailbox := mb', world := w' } args) := by
  unfold divRem
  split <;> (try split) <;> (try split) <;> simp [mwIndep]

private theorem mapGetMany_mwIndep {World : Type} (proc : Process World) (mb' : Mailbox) (w' : World)
    (extract : Bool) (args : List FullVal) :
    mwIndep proc mb' w' (mapGetMany extract proc args)
      (mapGetMany extract { proc with mailbox := mb', world := w' } args) := by
  unfold mapGetMany
  cases args with
  | nil => simp [mwIndep]
  | cons v rest =>
    cases v <;> simp only [mwIndep]
    all_goals try (first | rfl | exact ⟨rfl, rfl, rfl⟩ | simp [mwIndep])
    cases rest.mapM (mapGet _) with
    | some _ => simp
    | none => cases rest.find? (fun k => (mapGet _ k).isNone) <;> simp

private theorem mapPutMany_mwIndep {World : Type} (proc : Process World) (mb' : Mailbox) (w' : World)
    (exactOnly : Bool) (entries : List (FullVal × FullVal)) (args : List FullVal) :
    mwIndep proc mb' w' (mapPutMany exactOnly proc entries args)
      (mapPutMany exactOnly { proc with mailbox := mb', world := w' } entries args) := by
  match args with
  | [] => unfold mapPutMany; simp [mwIndep]
  | [_] => unfold mapPutMany; simp [mwIndep]
  | a :: b :: tail =>
    unfold mapPutMany
    split
    · simp [mwIndep]
    · exact mapPutMany_mwIndep proc mb' w' exactOnly _ tail
  termination_by args.length

private theorem bsGetFloatAt_mwIndep {World : Type} (proc : Process World) (mb' : Mailbox)
    (w' : World) (ref size : FullVal) (unit : Nat) (endian : Endian) :
    mwIndep proc mb' w' (bsGetFloatAt proc ref size unit endian)
      (bsGetFloatAt { proc with mailbox := mb', world := w' } ref size unit endian) := by
  unfold bsGetFloatAt
  split
  · split
    · exact consumeDecoded_mwIndep proc mb' w' _ _
    · simp [mwIndep]
  · simp [mwIndep]

private theorem evalIndependent_mwIndep {World : Type} (runtime : Runtime World)
    (proc : Process World) (mb' : Mailbox) (w' : World) (op : Prim) (args : List FullVal)
    (hpure : match op with
      | .send | .recvMarkerReserve | .recvMarkerBind | .recvMarkerUse | .recvMarkerClear
      | .loopRec | .recvNext | .removeMessage | .recvTimeout => False
      | _ => True) :
    mwIndep proc mb' w' (evalIndependent runtime proc op args)
      (evalIndependent runtime { proc with mailbox := mb', world := w' } op args) := by
  have hgc : ∀ ref, getCtx { proc with mailbox := mb', world := w' } ref = getCtx proc ref :=
    fun ref => by unfold getCtx; cases ref <;> rfl
  unfold evalIndependent
  split
  all_goals first
    | exact hpure.elim
    | (simp [mwIndep]; done)
    | exact consume_mwIndep proc mb' w' _ _ _
    | exact arithmetic_mwIndep proc mb' w' _ _ _
    | exact fixnumChecked_mwIndep proc mb' w' _ _
    | exact divRem_mwIndep proc mb' w' _ _ _
    | exact mapGetMany_mwIndep proc mb' w' _ _
    | exact mapPutMany_mwIndep proc mb' w' _ _ _
    | exact floatArith_mwIndep proc mb' w' _ _ _
    | exact consumeDecoded_mwIndep proc mb' w' _ _
    | exact bsGetFloatAt_mwIndep proc mb' w' _ _ _ _
    | ((try dsimp only); (try simp only [hgc]); repeat (first | rfl | (simp [mwIndep]; done) | exact ⟨rfl, rfl, rfl⟩ | split))

/-- Mapping a process's `mailbox` and `world` leaves `Prim.eval` unchanged on every non-`send`,
non-mailbox, non-BIF primitive (preserving `pid`, `reds`, and `heap`). -/
protected theorem Prim.eval_with_mailbox_world {World : Type} {runtime : Runtime World}
    {caller : Nat} {proc : Process World} {op : Prim} {args : List FullVal}
    (mb' : Mailbox) (w' : World)
    (hpure : match op with
      | .send | .recvMarkerReserve | .recvMarkerBind | .recvMarkerUse | .recvMarkerClear
      | .loopRec | .recvNext | .removeMessage | .recvTimeout
      | .callBif _ _ | .callSizeBif _ _ | .callTotalBif _ _ => False
      | _ => True) :
    match Prim.eval runtime caller proc op args with
    | .values defs proc' tr =>
      Prim.eval runtime caller { proc with mailbox := mb', world := w' } op args =
        .values defs { proc' with mailbox := mb', world := w' } tr ∧
      proc'.pid = proc.pid ∧ proc'.world = proc.world
    | .failed exc proc' tr =>
      Prim.eval runtime caller { proc with mailbox := mb', world := w' } op args =
        .failed exc { proc' with mailbox := mb', world := w' } tr ∧
      proc'.pid = proc.pid ∧ proc'.world = proc.world
    | .malformed =>
      Prim.eval runtime caller { proc with mailbox := mb', world := w' } op args = .malformed := by
  change mwIndep proc mb' w'
    (Prim.eval runtime caller proc op args)
    (Prim.eval runtime caller { proc with mailbox := mb', world := w' } op args)
  unfold Prim.eval
  split
  · repeat (first | simp_all [mwIndep] | split)
  · repeat (first | simp_all [mwIndep] | split)
  · exact hpure.elim
  · exact hpure.elim
  · exact hpure.elim
  · exact evalIndependent_mwIndep runtime proc mb' w' op args
      (by cases op <;> first | exact hpure | trivial)

end MailboxWorldIndep

end BeamcProofs.Spec
