import BeamcProofs.Opt.Extracted.CoreToFullSsa

/-!
# Full-form translation of production SSA into `FullSsa`

`programExt` is the translation of the extracted production SSA program
(`ssa.SsaProgram`) that also produces the extended rows of `FullSsa`. It
follows `LiftSsaExt.instr` / `termBlock` branch by branch. Each Lift row is
lowered the way `LiftVertical.lowerBlock` lowers it: a row that has a reference
form uses that form, and only the remaining rows become `.ext` rows. The
target is `programExt = project ∘ LiftSsaExt.program`.

Where `CoreToFullSsa.program` succeeds, `programExt` gives the same program
(`programExt_of_program`), so the existing `program` can later be replaced by
`programExt`. The two agree only at the program level. At an exception edge
into a `try`/`catch` handler block, `instrExt` uses a caught row, while
`CoreToFullSsa.instr` would use an ordinary failure jump. Such handler blocks
start with `GetException` or `CatchValue`, and `CoreToFullSsa.instr` rejects
both, so `CoreToFullSsa.program` is never defined when one exists.
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open CoreToFullSsa.Internal (continuation placeFunctions moduleLayout findEntry)

/-! ## Exception edges -/

/-- The production ABI uses tags 1, 2 and 3 for throw, error and exit. -/
def exceptionClass (tag : U64) : Option ExcClass :=
  match tag.val with
  | 1 => some .throw
  | 2 => some .error
  | 3 => some .exit
  | _ => none

/-- A runtime check row that `lower_rt` inserts or removes: a reduction check (`RedsCheck`) or a
heap check (`HeapCheck`). -/
@[simp] def isRuntimeCheck : ssa.SsaInstr → Bool
  | .RedsCheck _ | .HeapCheck _ => true
  | _ => false

/-- The compactor and `lower_rt` may put runtime checks in front of a landing row: the landing is
the first row after every leading runtime check. `lift` does not keep a `HeapCheck` out of that
header: a `test_heap` between a handler label and its `try_case` lifts to a `HeapCheck` before the
`GetException` (`ssa/lift.rs`, `OP_TEST_HEAP` and `OP_TRY_CASE`). Skipping
all of them makes the decoder blind to runtime checks, so removing them
(`LowerRtReductionLink.strip`) keeps `handlerAt`. A heap check before `GetException` is a GC
safepoint: it only advances the pc and the current exception is a GC root, so the landing reads
the same exception. -/
def afterReductionHeader (body : List ssa.SsaInstr) : List ssa.SsaInstr :=
  body.dropWhile isRuntimeCheck

/-- A catch edge reads the exception in its own trampoline. A try edge may
instead go through a trampoline that only jumps to a row starting with
`GetException`. Any other failure continuation is an ordinary control-flow
edge. -/
def handlerAt (f : ssa.SsaFunction) (edge : ssa.BlockId) : Option HandlerKind := do
  let row ← f.blocks.val[edge.val]?
  match afterReductionHeader row.instrs.val with
  | .Prim _ .CatchValue _ none :: _ => some .catchHandler
  | .Prim _ .GetException _ none :: _ => some .tryHandler
  | [] => do
    let .Jump dst _ := row.term | none
    let landing ← f.blocks.val[dst.val]?
    match afterReductionHeader landing.instrs.val with
    | .Prim _ .GetException _ none :: _ => some .tryHandler
    | _ => none
  | _ => none

def exceptionTarget (f : ssa.SsaFunction) (base : Nat) (edge : ssa.BlockId) :
    Option ExceptionTarget := do
  let kind ← handlerAt f edge
  return ⟨blockPc f base edge.val, kind⟩

/-- A call with an exception edge is translated on its success path with the
existing calling convention and link checks. The separate edge says where the
exception is caught. -/
def callEdge : ssa.SsaInstr → Option (ssa.SsaInstr × ssa.BlockId)
  | .CallDirect dst id args (some edge) => some (.CallDirect dst id args none, edge)
  | .CallBif dst m n args (some edge) => some (.CallBif dst m n args none, edge)
  | .CallApply dst m n args (some edge) => some (.CallApply dst m n args none, edge)
  | .CallFun dst fn args (some edge) => some (.CallFun dst fn args none, edge)
  | .Prim dst (.Bif kind m n) args (some edge) =>
    some (.Prim dst (.Bif kind m n) args none, edge)
  | _ => none

/-- The failure edge named by the production instruction (`verify::instr_edge`). -/
def rawFailure : ssa.SsaInstr → Option ssa.BlockId
  | .Prim _ _ _ edge | .Add _ _ _ edge | .Sub _ _ _ edge | .Mul _ _ _ edge
  | .CallDirect _ _ _ edge | .CallBif _ _ _ _ edge | .CallApply _ _ _ _ edge
  | .CallFun _ _ _ edge | .RecvWait _ edge => edge
  | .UnboxI64 _ _ edge | .IntDiv _ _ _ edge | .IntRem _ _ _ edge => some edge
  | _ => none

theorem rawFailure_eq (i : ssa.SsaInstr) :
    ssa.verify.instr_edge i = Result.ok (rawFailure i) := by
  cases i <;> rfl

/-! ## Primitives -/

def extCmp : ssa.CmpOp → ExtCmp
  | .EqExact => .eqExact
  | .NeExact => .neExact
  | .Eq => .eq
  | .Ne => .ne
  | .Lt => .lt
  | .Ge => .ge

/-- Byte order of a production bit-syntax flag word. As in `mach/match_read.rs`
and the runtime (`beamrt::binary`), the native flag means little-endian on
every supported target. The byte order reads only the little (bit 1) and native
(bit 4) flags; the signed flag (bit 2) is read separately by integer reads, and
the aligned flag (bit 0) and any other bit are ignored. -/
def flagEndian (flags : U32) : Endian :=
  -- The usual flag words first, so that they reduce by evaluation.
  match flags.val with
  | 0 | 4 => .big
  | 2 | 6 => .little
  | n => if n.testBit 1 || n.testBit 4 then .little else .big

/-- Whether a binary segment takes its whole value: production marks a literal size `all` in the flag word
(`BS_FLAG_DEFAULT_SIZE`, bit 8), as OTP's loader does (`BSC_BINARY_ALL`), and the runtime does not read the
size operand of a marked segment (`beamrt::binary`). -/
def wholeBinary (flags : U32) : Bool :=
  -- The usual flag words first, so that they reduce by evaluation.
  match flags.val with
  | 0 | 2 | 4 | 6 => false
  | n => n.testBit 8

theorem wholeBinary_eq (flags : U32) : wholeBinary flags = flags.val.testBit 8 := by
  unfold wholeBinary
  split <;> rename_i h <;> (try rw [h]) <;> rfl

/-- Integer, float and binary descriptors read a value and a size, except that a
binary descriptor marked `wholeBinary` ignores the size it reads. String
descriptors carry their bytes in the table. The length must fit the
serialized u32, and the bits must be a multiple of the runtime's normalized
unit. -/
def createBinSegment (segment : ssa.BsSegment) : Option BinSegment :=
  match segment.kind with
  | .Integer => some (.integer (.fromOperand segment.unit.val) (flagEndian segment.flags))
  | .Binary =>
    some (.bits (match wholeBinary segment.flags with
      | true => .wholeFromOperand segment.unit.val
      | false => .fromOperand segment.unit.val))
  | .Append | .PrivateAppend => some (.bits (.wholeFromOperand segment.unit.val))
  | .Float => some (.float (.fromOperand segment.unit.val) (flagEndian segment.flags))
  | .String =>
    if segment.bytes.val.length < 2 ^ 32 ∧
        (segment.bytes.val.length * 8) % max 1 segment.unit.val = 0 then
      some (.string (segment.bytes.val.map fun byte => UInt8.ofNat byte.val))
    else none
  | _ => none

def utfBinSegment (segment : ssa.BsSegment) : Option BinSegment :=
  match segment.kind with
  | .Utf8 => some .utf8
  | .Utf16 => some (.utf16 (flagEndian segment.flags))
  | .Utf32 => some (.utf32 (flagEndian segment.flags))
  | _ => none

/-- The primitive table reads a value and a size for each non-string
descriptor. A UTF descriptor drops its size. -/
def createBinWithUtf {α : Type} : List ssa.BsSegment → List α → Option (List BinSegment × List α)
  | [], [] => some ([], [])
  | [], _ :: _ => none
  | segment :: tail, args => do
    let (op, kept, remaining) ←
      match segment.kind, args with
      | .String, _ => (createBinSegment segment).map fun op => (op, [], args)
      | _, value :: size :: rest =>
        match utfBinSegment segment with
        | some op => some (op, [value], rest)
        | none => (createBinSegment segment).map fun op => (op, [value, size], rest)
      | _, _ => none
    let (suffix, operands) ← createBinWithUtf tail remaining
    return (op :: suffix, kept ++ operands)

/-- The code-point encoding of a UTF bit-syntax row; UTF-16 and UTF-32 take
their byte order from the flags as integer reads do. -/
def utfEncoding (kind : ssa.BsKind) (flags : U32) : UtfEncoding :=
  match kind with
  | .Utf16 => .utf16 (flagEndian flags)
  | .Utf32 => .utf32 (flagEndian flags)
  | _ => .utf8

/-- A float read takes its byte order from the flags. A default-size mark
(`BS_FLAG_DEFAULT_SIZE`, bit 8) has no float meaning in OTP: such a row is
not translated. -/
def getFloat (unit flags : U32) : Option Prim :=
  if flags.val.testBit 8 then none else some (.bsGetFloat unit.val (flagEndian flags))

/-- An integer read with its byte order and signedness taken from the flags. -/
def getInteger (unit flags : U32) : Option ExtPrim :=
  some (.reference (.bsGetInteger unit.val (flagEndian flags) (flags.val.testBit 2)))

/-- The first `bits` bits of a string literal, as the source `bs_match_string`
decodes them (`Frontend/DecodeInstructions.lean`). -/
def matchStringBits (bits : U64) (bytes : alloc.vec.Vec U8) : BitSlice :=
  ⟨(BitSlice.ofBytes (bytes.val.map fun byte => UInt8.ofNat byte.val)).bits.take bits.val⟩

/-- What a row translation reads from the whole program: the atom names (term order) and
the native record declarations with the literal table their defaults point into. -/
structure ExtCtx where
  names : List String
  records : List ssa.SsaRecordDef
  literals : Array (Option FullVal)

/-- The context of a production program. -/
def ExtCtx.ofProgram (p : ssa.SsaProgram) : ExtCtx :=
  ⟨p.atom_table.val, p.records.val, literalTable p⟩

/-- The declaration of record `(modAtom, nameAtom)` as a runtime layout, from the program's
`Recs` chunks (`SsaProgram.records`), as `literalNode` reads a native record literal:
`some none` when no module declares it, `none` when a default value is not a translatable
literal. -/
def ExtCtx.layout (ctx : ExtCtx) (modAtom nameAtom : Nat) : Option (Option RecordLayout) :=
  match ctx.records.find? fun r => r.mod_atom.val == modAtom && r.name_atom.val == nameAtom with
  | none => some none
  | some r => do
    if r.field_atoms.val.length ≠ r.field_defaults.val.length then none else
    let defaults ← (r.field_atoms.val.zip r.field_defaults.val).mapM fun (field, value) =>
      match value with
      | none => some (field.val, none)
      | some id => do return (field.val, some (← ctx.literals[id.val]?.join))
    let visibility := if r.exported then RecordVisibility.exportedFields else .privateFields
    return some ⟨modAtom, nameAtom, visibility, defaults⟩

/-- The record an access names (`RECORD_REF_ANY` / `_LOCAL` / `_EXTERNAL`). -/
def recordRef : ssa.RecordRef → RecordRef
  | .Any => .any
  | .Local r => .local r.name_atom.val
  | .External r => .external r.mod_atom.val r.name_atom.val

/-- `put_record`. An update ignores the id (OTP `erl_update_native_record`, the source
`updateNativeRecord`). A local creation takes the declaration of the instruction's own module
whether exported or not: the lifter names the instruction's module in a `Local` id
(`ssa/lift.rs`, `record_ref`), so `Prim.putRecord`'s accessibility check holds, as for the
source's local creation (`DecodeInstructions`, `put_record` with an atom id). An external
`{M, N}` creation takes the exported declaration of `(M, N)`, or raises `{badrecord, {M, N}}`
(`Frontend.exportedLayout`, closed world as `LiftSourceNames.programRecords`). -/
def putRecordExt (ctx : ExtCtx) (record : ssa.RecordRef) (create : Bool) (keys : List Nat) :
    Option Prim :=
  match create, record with
  | false, _ => some (.updateNativeRecord keys)
  | true, .Local r => do
    let layout ← (← ctx.layout r.mod_atom.val r.name_atom.val)
    return .putRecord layout true keys
  | true, .External r => do
    let layout ← ctx.layout r.mod_atom.val r.name_atom.val
    return .createRecord (layout.filter (·.visibility == .exportedFields)) r.mod_atom.val
      r.name_atom.val keys
  | true, .Any => none

/-- The production primitives with a `FullSsa` meaning (`LiftSsaExt.prim`). -/
def primExt (ctx : ExtCtx) (op : ssa.PrimOp) : Option ExtPrim :=
  match prim op with
  | some old => some (.reference old)
  | none =>
    match op with
    | .Cmp kind => some (.comparison ctx.names (extCmp kind))
    | .TypeTest .Atom => some .isAtom
    | .TypeTest .Tuple => some .isTuple
    | .TypeTest .Map => some .isMap
    | .TypeTest .NonEmptyList => some .isCons
    | .TypeTest .Nil => some .isNil
    | .TestArity n => some (.tupleArity n.val)
    | .BsGet .Integer unit flags => getInteger unit flags
    | .BsGet .Binary unit _ => some (.reference (.bsGetBinary unit.val))
    | .BsGet .Float unit flags => (getFloat unit flags).map .reference
    | .BsGet .Utf8 _ flags => some (.reference (.bsGetUtf (utfEncoding .Utf8 flags) false))
    | .BsGet .Utf16 _ flags => some (.reference (.bsGetUtf (utfEncoding .Utf16 flags) false))
    | .BsGet .Utf32 _ flags => some (.reference (.bsGetUtf (utfEncoding .Utf32 flags) false))
    | .BsSkip .Integer unit _ => some (.bsSkipInteger unit.val)
    | .BsSkip .Utf8 _ flags => some (.reference (.bsGetUtf (utfEncoding .Utf8 flags) true))
    | .BsSkip .Utf16 _ flags => some (.reference (.bsGetUtf (utfEncoding .Utf16 flags) true))
    | .BsSkip .Utf32 _ flags => some (.reference (.bsGetUtf (utfEncoding .Utf32 flags) true))
    | .FloatArith .Add => some (.reference (.floatArith .add))
    | .FloatArith .Sub => some (.reference (.floatArith .sub))
    | .FloatArith .Mul => some (.reference (.floatArith .mul))
    | .FloatArith .Div => some (.reference (.floatArith .div))
    | .FloatArith .Neg => some (.reference .floatNegate)
    | .TupleSetElement index => some (.reference (.tupleSet index.val))
    | .BsTestTail width | .BsEnsureExactly width => some (.bsTestTail width.val)
    -- The unit test reads a live match context. A zero lower bound tests
    -- only divisibility; `boxResult` gives the flag its destination's representation.
    | .BsTestUnit unit => some (.reference (.bsEnsureAtLeast 0 unit.val false))
    | .BsCreateBin _ segments =>
      (segments.val.mapM createBinSegment).map fun bin => .reference (.bsCreateBin bin)
    | .CheckTimeout => some .checkTimeout
    | .Raise tag => (exceptionClass tag).map .raise
    | .GetRecordField record field => some (.reference (.getRecordField (recordRef record) field.val))
    | .PutRecord record create keys =>
      (putRecordExt ctx record create (keys.val.map (·.val))).map .reference
    | _ => none

/-- The reference primitive of a production Boolean test: it fails exactly
when the test is false (OTP jumps to the fail label). -/
def testPrim : ssa.PrimOp → Option Prim
  | .HasMapFields => some .hasMapFields
  | .BsMatchString bits bytes => some (.bsMatchBits (matchStringBits bits bytes))
  | .BsEqual bits value => some (.bsMatchBits (BitSlice.encodeInteger .big bits.val value.val))
  -- Type tests (`Prim.typeTest`): the source `is_*` instructions and the SSA tests share it.
  | .TypeTest .Integer => some (.typeTest .integer)
  | .TypeTest .Number => some (.typeTest .number)
  | .TypeTest .Pid => some (.typeTest .pid)
  | .TypeTest .Reference => some (.typeTest .reference)
  | .TypeTest .Port => some (.typeTest .port)
  | .TypeTest .Binary => some (.typeTest .binary)
  | .TypeTest .Bitstring => some (.typeTest .bitstring)
  | .TypeTest .List => some (.typeTest .list)
  | .TypeTest .Function => some (.typeTest .function)
  | .TypeTest .Boolean => some (.typeTest .boolean)
  | .TypeTest .AnyNativeRecord => some (.typeTest .anyNativeRecord)
  | .IsTaggedTuple arity tag => some (.typeTest (.taggedTuple arity.val tag.val))
  | .IsFunctionArity => some (.typeTest .functionArity)
  | .IsNativeRecord ref => some (.typeTest (.nativeRecord ref.mod_atom.val ref.name_atom.val))
  | .IsRecordAccessible .External => some (.typeTest (.recordAccessible none))
  | .IsRecordAccessible (.Module m) => some (.typeTest (.recordAccessible (some m.val)))
  | _ => none

/-- The result representation of a Boolean primitive, from the type of its one
destination (as `intComparison` does): boxed for a term, raw for a Boolean. The production
lifter gives the tests of `testPrim` a `Bool` destination (`lift.rs:2272`); optimized code may
write them to a `Term` destination, which then holds the atom (S-BOOLREP). -/
def boolRep (f : ssa.SsaFunction) : List ssa.ValId → Option Bool
  | [dst] =>
    match f.val_types.val[dst.val]? with
    | some .Term => some true
    | some .Bool => some false
    | _ => none
  | _ => none

/-- Whether an instruction is a `NifStart` row writing `dsts`. -/
def isNifQuery (dsts : List ssa.ValId) : ssa.SsaInstr → Bool
  | .Prim d .NifStart _ _ => d.val == dsts
  | _ => false

/-- Whether a row's body holds the `-nifs` query `dsts = NifStart [M, F, A]`. -/
def holdsNifQuery (dsts : List ssa.ValId) (b : ssa.SsaBlock) : Bool :=
  b.instrs.val.any (isNifQuery dsts)

/-- **The stub's arguments of a `-nifs` query** (`lift.rs` `lift_nif_start`). The query
`dsts = NifStart [M, F, A]` ends its row with `Branch loaded nif cont`, and the `nif` row is
`TailCallApply M F args` on the lifter's `x_args` at `nif_start`: the arguments a loaded NIF
receives, as `FullBeam.exec .nifStart` reads `x0 .. x(A-1)` there. Found from the first row that
holds the query (SSA defines `dsts` once). It reads the whole function (each row's query flag and
terminator, `nifArgs_congr`): a pass that rewrites a function's rows must show it keeps `nifArgs`
(as `nifArgs_strip`, `Setup.nifs_twin`), or its translation silently falls back to the entry
parameters. -/
def nifArgs (f : ssa.SsaFunction) (dsts : List ssa.ValId) : Option (List ssa.ValId) := do
  let b ← f.blocks.val.find? (holdsNifQuery dsts)
  let .Branch _ nif _ _ _ := b.term | none
  let row ← f.blocks.val[nif.val]?
  let .TailCallApply _ _ args := row.term | none
  return args.val

/-- The row `find?` selects carries the same terminator in two block lists that agree row by row
on the predicate and on the terminators. -/
theorem find_term_congr {p : ssa.SsaBlock → Bool} :
    ∀ {l l' : List ssa.SsaBlock}, l'.length = l.length →
      (∀ k (h1 : k < l.length) (h2 : k < l'.length), p l'[k] = p l[k]) →
      (∀ k (h1 : k < l.length) (h2 : k < l'.length), l'[k].term = l[k].term) →
      (l'.find? p).map (·.term) = (l.find? p).map (·.term)
  | [], [], _, _, _ => rfl
  | [], _ :: _, len, _, _ => by simp at len
  | _ :: _, [], len, _, _ => by simp at len
  | b :: bs, b' :: bs', len, preds, terms => by
    have p0 := preds 0 (by simp) (by simp)
    have t0 := terms 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at p0 t0
    have rest := find_term_congr (l := bs) (l' := bs') (by simpa using len)
      (fun k h1 h2 => preds (k + 1) (by simpa using h1) (by simpa using h2))
      (fun k h1 h2 => terms (k + 1) (by simpa using h1) (by simpa using h2))
    simp only [List.find?_cons, p0]
    split <;> simp_all

/-- **`nifArgs` reads only each row's query flag and terminator**: two functions that agree on those,
row by row, have the same stub arguments. -/
theorem nifArgs_congr {f f' : ssa.SsaFunction} (len : f'.blocks.val.length = f.blocks.val.length)
    (holds : ∀ d k (h1 : k < f.blocks.val.length) (h2 : k < f'.blocks.val.length),
      holdsNifQuery d f'.blocks.val[k] = holdsNifQuery d f.blocks.val[k])
    (terms : ∀ k (h1 : k < f.blocks.val.length) (h2 : k < f'.blocks.val.length),
      f'.blocks.val[k].term = f.blocks.val[k].term) :
    ∀ d, nifArgs f' d = nifArgs f d := by
  intro d
  have found := find_term_congr (p := holdsNifQuery d) len (holds d) terms
  have rowTerm : ∀ n : Nat, (f'.blocks.val[n]?).map (·.term) = (f.blocks.val[n]?).map (·.term) := by
    intro n
    by_cases inside : n < f.blocks.val.length
    · rw [List.getElem?_eq_getElem inside, List.getElem?_eq_getElem (by omega)]
      simp [terms n inside (by omega)]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  unfold nifArgs
  cases hf : f.blocks.val.find? (holdsNifQuery d) with
  | none =>
    rw [hf] at found
    cases hf' : f'.blocks.val.find? (holdsNifQuery d) with
    | none => rfl
    | some b' => rw [hf'] at found; cases found
  | some b =>
    rw [hf] at found
    cases hf' : f'.blocks.val.find? (holdsNifQuery d) with
    | none => rw [hf'] at found; cases found
    | some b' =>
      rw [hf'] at found
      have sameTerm : b'.term = b.term := Option.some.inj found
      have rows : ∀ n : Nat,
          (f'.blocks.val[n]?).bind (fun a => match a.term with
            | .TailCallApply _ _ args => some args.val
            | _ => none) =
          (f.blocks.val[n]?).bind (fun a => match a.term with
            | .TailCallApply _ _ args => some args.val
            | _ => none) := by
        intro n
        have rt := rowTerm n
        cases h1 : f.blocks.val[n]? <;> cases h2 : f'.blocks.val[n]? <;> simp_all
      simp only [Option.bind_eq_bind, Option.bind_some, sameTerm]
      split <;> first | exact rows _ | rfl

/-- The extended primitives whose result is a raw Boolean. -/
@[simp] def extProducesBool : ExtPrim → Bool
  | .comparison .. | .isAtom | .isTuple | .isMap | .isCons | .isNil | .tupleArity _
  | .bsTestTail _ => true
  | _ => false

/-- Every extended Boolean producer answers one raw `.bool`, the premise of
`ExtPrim.boxBool_shape`. -/
theorem extProducesBool_boolean {World : Type} {runtime : Runtime World} {caller : Nat}
    {process : Process World} {p : ExtPrim} {args outs : List FullVal} {after : Process World}
    {trace : Trace} (producer : extProducesBool p = true)
    (evaluated : p.eval runtime caller process args = .values outs after trace) :
    ∃ value, outs = [.bool value] := by
  cases p <;> simp only [extProducesBool, Bool.false_eq_true] at producer
  case bsTestTail width =>
    exact Prim.bsTestTail_values runtime caller (by simpa only [ExtPrim.eval] using evaluated)
  all_goals
    unfold ExtPrim.eval at evaluated
    split at evaluated <;> (try split at evaluated) <;> (try (cases evaluated; done)) <;>
      (try (cases evaluated; exact ⟨_, rfl⟩)) <;> simp_all

/-- A Boolean primitive in the representation its destination selects: a reference primitive
through `resultRep`, an extended one boxed (`ExtPrim.boxBool`) for a `Term` destination. -/
@[simp] def boxResult (f : ssa.SsaFunction) (dsts : List ssa.ValId) : ExtPrim → ExtPrim
  | .reference op => .reference (resultRep f dsts op)
  | other => if extProducesBool other && boxedFor f dsts then .boxBool other else other

/-- A primitive with the operands `FullSsa` expects. A UTF construction drops
the sizes of its UTF segments (`LiftSsaExt.primitiveWithOperands`). -/
def primitiveWithOperands (ctx : ExtCtx) (op : ssa.PrimOp) (args : List Operand) :
    Option (ExtPrim × List Operand) :=
  match primExt ctx op with
  | some translated => some (translated, args)
  | none =>
    match op with
    -- A new writable binary is empty: its size operand is only a capacity hint.
    | .BsInitWritable => some (.reference (.bsCreateBin []), [])
    | .BsCreateBin _ descriptors => do
      let (segments, operands) ← createBinWithUtf descriptors.val args
      return (ExtPrim.reference (.bsCreateBin segments), operands)
    | _ => none

/-- Lower an uncaught primitive row the way `LiftVertical.lowerBlock` does. A
row with a reference form uses it, and any other row becomes `.ext`. -/
def lowerPrimitive (op : ExtPrim) (args : List Operand) (writes : List Nat)
    (failure : Option Nat) : Block :=
  match op, args, failure with
  | .reference old, args, failure => .prim ⟨old, args, writes, failure⟩
  | .bsTestTail width, args, failure => .prim ⟨.bsTestTail width, args, writes, failure⟩
  | .raise kind, [arg], none => .control (.throwException kind arg (.constant .nil))
  | op, args, failure => .ext (.primitive op args writes failure)

/-- An exception edge into a handler block makes the primitive a caught row.
Any other failure edge stays an ordinary failure continuation. -/
def primitiveBlock (f : ssa.SsaFunction) (base : Nat) (op : ExtPrim) (args : List Operand)
    (writes : List Nat) (raw : Option ssa.BlockId) (lowered : Option Nat) : Block :=
  match raw.bind (exceptionTarget f base) with
  | some handler => .ext (.caughtPrimitive op args writes handler)
  | none => lowerPrimitive op args writes lowered

/-- A BIF call whose failure edge is not a handler block: a `{f,L}` fail label, which the lifter
reaches through a parameterless trampoline (`ssa/lift.rs`, `fail_edge`). The row is the BIF call
itself with an ordinary failure exit, like the source `.exec (.callBif m f) srcs [dst] (some L)`:
on a raised outcome it jumps to the edge and raises nothing. `ordinary` is the instruction with the
edge removed (`callEdge`).

The match is on the row's shape only, not on where the row came from. `lift.rs` also emits
`CallBif` for an external call to an import (`call_ext`, `CallTarget::Import`), whose edge
inside a try is `exc_edge`'s trampoline to the handler. Such a row does not reach this function
only because `exceptionTarget` follows that trampoline to its `GetException` landing and
`handlerAt` recognises it as a try handler, so `instrExt` takes the handler branch. If a landing
ever stopped starting with `GetException`, such a call would be projected here as a direct BIF
call with an ordinary jump instead of failing closed. A site lemma about this row must therefore
take, as an explicit premise, that the row comes from a source `bif` / `gc_bif` instruction, and
not infer that from the row's shape. -/
def bifFailure (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (ordinary : ssa.SsaInstr)
    (edge : ssa.BlockId) : Option Block :=
  match ordinary with
  | .CallBif dst modAtom funAtom args _ => do
    let failure ← continuation f base (some edge)
    return .prim ⟨.callBif modAtom.val funAtom.val, args.val.map (operand entry), [slot entry dst], failure⟩
  | .Prim dsts (.Bif _ modAtom funAtom) args _ =>
    match dsts.val with
    | [dst] => do
      let failure ← continuation f base (some edge)
      return .prim ⟨.callBif modAtom.val funAtom.val, args.val.map (operand entry), [slot entry dst],
        failure⟩
    | _ => none
  | _ => none

/-! ## Instructions, terminators, blocks -/

/-- One production instruction (`LiftSsaExt.instr`). `resume` is the edge of
the `Jump` that ends the block, passed only for the block's last instruction.
A wait row needs it. -/
def instrExt (ctx : ExtCtx) (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (i : ssa.SsaInstr) (link : Link) (resume : Option Edge) : Option Block :=
  match callEdge i with
  | some (ordinary, edge) =>
    match exceptionTarget f base edge with
    | some handler => do
      let .control call ← instr f base entry ordinary link | none
      return .ext (.caughtCall call handler)
    | none => bifFailure f base entry ordinary edge
  | none =>
    match instr f base entry i link with
    | some (.prim body) =>
      some (primitiveBlock f base (.reference body.op) body.args body.replacements
        (rawFailure i) body.failBlock)
    | some other => some other
    | none =>
      match i with
      | .Prim dsts op args fail => do
        let writes := dsts.val.map (slot entry)
        match op, args.val, fail with
        | .GetException, [], none => some (.ext (.landing .tryHandler writes))
        | .CatchValue, [], none => some (.ext (.landing .catchHandler writes))
        -- The legacy NIF marker is a no-op, like `Line`. The lifter emits it inside a
        -- handler region or when the arity reaches `CTX_X_MAX_ARGS` (`lift.rs:2614`).
        -- Same branch as `LiftSsaExt.instr` until L1 merges the two row types.
        | .NifStart, [], none =>
          if dsts.val.isEmpty then some (.prim ⟨.discard, [.constant .nil], [], none⟩) else none
        -- `loaded = NifStart [M, F, A]` of a `-nifs` stub (`lift.rs` `lift_nif_start`): the
        -- loaded NIF's call on the stub's arguments (`nifArgs`: the `x_args` the `nif` row's
        -- `TailCallApply` passes), or `false` into `loaded`. Where no `nif` row is found (never on
        -- the lifter's output, `LiftNifLoaded.nifArgs_placed`; a pass may reshape it) the row
        -- keeps the entry parameters, so the translation's domain does not depend on it.
        | .NifStart, [modId, funId, arityId], none => do
          let boxed ← boolRep f dsts.val
          let stubArgs := (nifArgs f dsts.val).getD entry
          return .ext (.nifStart (operand entry modId) (operand entry funId) (operand entry arityId)
            (stubArgs.map (operand entry)) writes boxed)
        -- A Boolean test, in the representation of its destination.
        | .HasMapFields, _, _ | .BsMatchString _ _, _, _ | .BsEqual _ _, _, _
        | .TypeTest .Integer, _, _ | .TypeTest .Number, _, _ | .TypeTest .Pid, _, _
        | .TypeTest .Reference, _, _ | .TypeTest .Port, _, _ | .TypeTest .Binary, _, _
        | .TypeTest .Bitstring, _, _ | .TypeTest .List, _, _ | .TypeTest .Function, _, _
        | .TypeTest .Boolean, _, _ | .TypeTest .AnyNativeRecord, _, _
        | .IsTaggedTuple _ _, _, _ | .IsFunctionArity, _, _ | .IsNativeRecord _, _, _
        | .IsRecordAccessible _, _, _ => do
          let test ← testPrim op
          let boxed ← boolRep f dsts.val
          let failure ← continuation f base fail
          return primitiveBlock f base (.test test boxed) (args.val.map (operand entry)) writes fail
            failure
        | _, _, _ => do
          let (translated, operands) ← primitiveWithOperands ctx op (args.val.map (operand entry))
          let failure ← continuation f base fail
          return primitiveBlock f base (boxResult f dsts.val translated) operands writes fail failure
      | .MakeCons dst head tail =>
        some (.ext (.primitive .makeCons [operand entry head, operand entry tail] [slot entry dst] none))
      | .RecvPeek msg flag =>
        match f.val_types.val[msg.val]?, f.val_types.val[flag.val]? with
        | some .Term, some .Bool => some (.ext (.recvPeek (slot entry msg) (slot entry flag)))
        | _, _ => none
      | .RecvWait (some duration) (some timedOut) => do
        let expired ← edge f base entry timedOut []
        let next ← resume
        return .ext (.recvWait (operand entry duration) expired.target next)
      | .RecvWait none none => resume.map fun next => .ext (.recvWaitForever next)
      | _ => none

/-- A terminator (`LiftSsaExt.term`). -/
def termExt (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (control : ssa.SsaTerm) (link : Link) : Option Term :=
  match control with
  | .Raise tag reason => do
    let cls ← exceptionClass tag
    return .throwException cls (operand entry reason) (.constant .nil)
  | _ => term f base entry (fun _ => none) control link

def selectKind : ssa.SwitchKind → SelectKind
  | .Exact => .exact
  | .TupleArity => .tupleArity

def switchKey : ssa.SwitchKey → FullVal
  | .Small n => .int n.val
  | .Atom n => .atom n.val

/-- Lower a select row at program point `pc` the way `LiftVertical.lowerBlock`
does. A constant selector becomes an unconditional edge. An exact test with
one key, edges without arguments, and one edge falling through to the next
row becomes a guard. Any other select stays an extended row. -/
def lowerSelect (kind : SelectKind) (value : Operand) (cases : List (FullVal × Edge))
    (fallback : Edge) (pc : Nat) : Block :=
  match value, kind, cases with
  | .constant v, kind, cases =>
    let e := selectDestination kind v cases fallback
    .control (.condBr (.constant (.bool true)) e e)
  | operand, .exact, [(key, yes)] =>
    if yes.arguments = [] ∧ fallback.arguments = [] then
      if yes.target = pc + 1 then
        .prim ⟨.requireExact, [operand, .constant key], [], some fallback.target⟩
      else if fallback.target = pc + 1 then
        .prim ⟨.requireComparison .neExact [], [operand, .constant key], [], some yes.target⟩
      else .ext (.select .exact operand [(key, yes)] fallback)
    else .ext (.select .exact operand [(key, yes)] fallback)
  | operand, kind, cases => .ext (.select kind operand cases fallback)

/-- The row of a terminator at program point `pc` (`LiftSsaExt.termBlock`). -/
def termBlockExt (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (control : ssa.SsaTerm) (link : Link) (pc : Nat) : Option Block :=
  match control with
  | .Switch value kind cases target args => do
    let lowered ← cases.val.mapM fun c =>
      (edge f base entry c.target c.args.val).map (switchKey c.key, ·)
    let fallback ← edge f base entry target args.val
    return lowerSelect (selectKind kind) (operand entry value) lowered fallback pc
  | _ => (termExt f base entry control link).map .control

/-- The edge a wait at the end of a block resumes along: the block's `Jump`. -/
def resumeEdge (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) :
    ssa.SsaTerm → Option Edge
  | .Jump dst args => edge f base entry dst args.val
  | _ => none

/-- The rows of a block body. Only the last instruction sees the resume edge. -/
def bodyExt (ctx : ExtCtx) (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (link : Link) (resume : Option Edge) : List ssa.SsaInstr → Option (List Block)
  | [] => some []
  | i :: rest => do
    let row ← instrExt ctx f base entry i link (if rest.isEmpty then resume else none)
    let rows ← bodyExt ctx f base entry link resume rest
    return row :: rows

/-- The rows of block number `index` of `f`. -/
def blockExt (ctx : ExtCtx) (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (link : Link) (b : ssa.SsaBlock) (index : Nat) : Option (List Block) := do
  let body ← bodyExt ctx f base entry link (resumeEdge f base entry b.term) b.instrs.val
  let tail ← termBlockExt f base entry b.term link (blockPc f base index + b.instrs.val.length)
  return body ++ [tail]

def functionExt (ctx : ExtCtx) (f : ssa.SsaFunction) (base : Nat) (link : Link) :
    Option (Array Block) := do
  let entry ← f.blocks.val.head?
  let blocks ← f.blocks.val.zipIdx.mapM fun (b, index) =>
    blockExt ctx f base entry.params.val link b index
  return blocks.flatten.toArray

def moduleCodeExt (p : ssa.SsaProgram) (link : Link) (modAtom : Nat) :
    Option (Nat × Array Block) := do
  let layout := moduleLayout p modAtom
  let members ← layout.mapM fun (f, base) => functionExt (.ofProgram p) f base link
  return (modAtom, members.foldl (· ++ ·) #[])

/-- The full-form translation of a production program. Its tables are those
of `program`. -/
def programExt (p : ssa.SsaProgram) (external : Exports)
    (funIndex : Option CoreToFullSsa.FunIndexTable) : Option Program := do
  let modules := (p.functions.val.map (·.mod_atom.val)).eraseDups
  let link := programLink p funIndex
  let code ← modules.mapM (moduleCodeExt p link)
  return {
    blocks := fun m => (code.lookup m).getD #[]
    atomTable := p.atom_table.val
    funs := link.funs
    exports := fun m n a =>
      match link.exportId m n a with
      | some id => ((findEntry (moduleLayout p m) id).map Export.function).getD .undefined
      | none => external m n a
  }

end BeamcProofs.Opt.Extracted.CoreToFullSsa
