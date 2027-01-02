import BeamcProofs.Opt.Extracted.CoreToFullSsaExt
import BeamcProofs.Opt.Extracted.LiftCompare
import BeamcProofs.Opt.Extracted.ProgramSimulation
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceCfg
import BeamcProofs.Spec.FullSsaSteps

namespace BeamcProofs.Sim.BeamToSsa.LiftSsaExt

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

set_option Elab.async false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted

inductive Primitive where
  | reference (op : Spec.Prim)
  | comparison (names : List String) (op : ssa.CmpOp)
  | isAtom
  | isTuple
  | isMap
  | isCons
  | isNil
  | makeCons
  | bsSkipInteger (unit : Nat)
  | bsTestTail (width : Nat)
  | tupleArity (count : Nat)
  | checkTimeout
  | raise (kind : ExcClass)
  | test (op : Spec.Prim) (boxed : Bool)
  /-- A Boolean primitive boxed for a `Term` destination (`Spec.FullSsa.ExtPrim.boxBool`). -/
  | boxBool (inner : Primitive)

/-! The production helpers shared with `CoreToFullSsa.programExt` have one
definition, in `Opt/Extracted/CoreToFullSsaExt.lean`. -/
export BeamcProofs.Opt.Extracted.CoreToFullSsa (exceptionClass createBinSegment utfBinSegment
  createBinWithUtf flagEndian utfEncoding getFloat switchKey isRuntimeCheck afterReductionHeader handlerAt exceptionTarget callEdge
  rawFailure rawFailure_eq matchStringBits testPrim boolRep recordRef putRecordExt)
export BeamcProofs.Spec.FullSsa (ExceptionTarget ExceptionTarget.handler)

/-- An integer read with its byte order and signedness taken from the flags
(`CoreToFullSsa.getInteger`). -/
private def getInteger (unit flags : U32) : Option Primitive :=
  some (.reference (.bsGetInteger unit.val (flagEndian flags) (flags.val.testBit 2)))

def prim (names : CoreToFullSsa.ExtCtx) (op : ssa.PrimOp) : Option Primitive :=
  match CoreToFullSsa.prim op with
  | some old => some (.reference old)
  | none =>
    match op with
    | .Cmp kind => some (.comparison names.names kind)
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
    -- only divisibility and returns the unboxed flag used by the branch.
    | .BsTestUnit unit => some (.reference (.bsEnsureAtLeast 0 unit.val false))
    | .BsCreateBin _ segments =>
      (segments.val.mapM createBinSegment).map fun bin => .reference (.bsCreateBin bin)
    | .CheckTimeout => some .checkTimeout
    | .Raise tag => (exceptionClass tag).map .raise
    | .GetRecordField record field => some (.reference (.getRecordField (recordRef record) field.val))
    | .PutRecord record create keys =>
      (putRecordExt names record create (keys.val.map (·.val))).map .reference
    | _ => none

private theorem prim_create_cons {names : CoreToFullSsa.ExtCtx} {unit : U32}
    {full tail : alloc.vec.Vec ssa.BsSegment} {head : ssa.BsSegment} {segment : BinSegment}
    {suffix : List BinSegment}
    (segments : full.val = head :: tail.val) (lowered : createBinSegment head = some segment)
    (translated : prim names (.BsCreateBin unit tail) = some (.reference (.bsCreateBin suffix))) :
    prim names (.BsCreateBin unit full) =
      some (.reference (.bsCreateBin (segment :: suffix))) := by
  change (tail.val.mapM createBinSegment).map (fun bin => Primitive.reference (.bsCreateBin bin)) =
    _ at translated
  obtain ⟨rest, found, equal⟩ := Option.map_eq_some_iff.mp translated
  cases equal
  simp [prim, CoreToFullSsa.prim, segments, lowered, found]

/-- A floating construction segment uses a value and its separate size
operand in either byte order. The same accepted suffix follows it. -/
theorem prim_create_float_prefix {names : CoreToFullSsa.ExtCtx} {unit floatUnit : U32}
    {bytes : alloc.vec.Vec U8} {full tail : alloc.vec.Vec ssa.BsSegment} {suffix : List BinSegment}
    (little : Bool)
    (segments : full.val = ⟨.Float, floatUnit, if little then 2#u32 else 0#u32, bytes⟩ :: tail.val)
    (translated : prim names (.BsCreateBin unit tail) = some (.reference (.bsCreateBin suffix))) :
    prim names (.BsCreateBin unit full) = some (.reference (.bsCreateBin
      (.float (.fromOperand floatUnit.val) (if little then .little else .big) :: suffix))) :=
  prim_create_cons segments (by cases little <;> rfl) translated

/-- Both append descriptors read the input bitstring and one ignored size
operand. Their unit applies to the entire input, before any suffix is built. -/
theorem prim_create_append_prefix {names : CoreToFullSsa.ExtCtx} {unit appendUnit flags : U32}
    {bytes : alloc.vec.Vec U8} {full tail : alloc.vec.Vec ssa.BsSegment} {suffix : List BinSegment}
    (privateAppend : Bool)
    (segments : full.val =
      ⟨if privateAppend then .PrivateAppend else .Append, appendUnit, flags, bytes⟩ :: tail.val)
    (translated : prim names (.BsCreateBin unit tail) = some (.reference (.bsCreateBin suffix))) :
    prim names (.BsCreateBin unit full) =
      some (.reference (.bsCreateBin (.bits (.wholeFromOperand appendUnit.val) :: suffix))) :=
  prim_create_cons segments (by cases privateAppend <;> rfl) translated

/-- An inline string can precede any supported construction suffix. The
literal's flags do not affect the bytes or consume an argument. -/
theorem prim_create_literal_prefix {names : CoreToFullSsa.ExtCtx} {unit strUnit flags : U32}
    {bytes : alloc.vec.Vec U8} {full tail : alloc.vec.Vec ssa.BsSegment} {suffix : List BinSegment}
    (segments : full.val = ⟨.String, strUnit, flags, bytes⟩ :: tail.val)
    (fits : bytes.val.length < 2 ^ 32) (aligned : (bytes.val.length * 8) % max 1 strUnit.val = 0)
    (translated : prim names (.BsCreateBin unit tail) = some (.reference (.bsCreateBin suffix))) :
    prim names (.BsCreateBin unit full) =
      some (.reference (.bsCreateBin (.string (bytes.val.map fun byte => UInt8.ofNat byte.val) :: suffix))) := by
  let literal := BinSegment.string (bytes.val.map fun byte => UInt8.ofNat byte.val)
  have head : createBinSegment ⟨.String, strUnit, flags, bytes⟩ = some literal := by
    change (if bytes.val.length < 2 ^ 32 ∧ (bytes.val.length * 8) % max 1 strUnit.val = 0
      then some literal else none) = some literal
    exact ite_eq_left ⟨fits, aligned⟩
  exact prim_create_cons segments head translated

/-- Reject an unencodable literal descriptor before emitting any SSA row. -/
theorem prim_create_literal_rejected {names : CoreToFullSsa.ExtCtx} {unit strUnit flags : U32}
    {bytes : alloc.vec.Vec U8} {full : alloc.vec.Vec ssa.BsSegment} {tail : List ssa.BsSegment}
    (segments : full.val = ⟨.String, strUnit, flags, bytes⟩ :: tail)
    (invalid : ¬ (bytes.val.length < 2 ^ 32 ∧
      (bytes.val.length * 8) % max 1 strUnit.val = 0)) :
    prim names (.BsCreateBin unit full) = none := by
  have head : createBinSegment ⟨.String, strUnit, flags, bytes⟩ = none := by
    change (if bytes.val.length < 2 ^ 32 ∧ (bytes.val.length * 8) % max 1 strUnit.val = 0
      then some (BinSegment.string (bytes.val.map fun byte => UInt8.ofNat byte.val)) else none) = none
    exact ite_eq_right invalid
  simp [prim, CoreToFullSsa.prim, segments, head]

/-- Success carries the operands expected by FullSSA. Previously supported
primitives use the original layout, and UTF construction adapts its sizes. -/
def primitiveWithOperands (names : CoreToFullSsa.ExtCtx) (op : ssa.PrimOp) (args : List FullSsa.Operand) :
    Option (Primitive × List FullSsa.Operand) :=
  match prim names op with
  | some translated => some (translated, args)
  | none =>
    match op with
    -- A new writable binary is empty: its size operand is only a capacity hint.
    | .BsInitWritable => some (.reference (.bsCreateBin []), [])
    | .BsCreateBin _ descriptors => do
      let (segments, operands) ← createBinWithUtf descriptors.val args
      return (Primitive.reference (.bsCreateBin segments), operands)
    | _ => none

@[simp] theorem primitiveWithOperands_of_prim {names : CoreToFullSsa.ExtCtx} {op : ssa.PrimOp}
    {translated : Primitive} (args : List FullSsa.Operand) (known : prim names op = some translated) :
    primitiveWithOperands names op args = some (translated, args) := by
  simp [primitiveWithOperands, known]

theorem prim_reference {names : CoreToFullSsa.ExtCtx} {op : ssa.PrimOp} {old : Spec.Prim}
    (existing : CoreToFullSsa.prim op = some old) :
    prim names op = some (.reference old) := by
  simp [prim, existing]

def Primitive.eval (runtime : Runtime World) (caller : Nat) (process : Process World) :
    Primitive → List FullVal → PrimOutcome World
  | .reference op, args => op.eval runtime caller process args
  | .comparison names kind, [left, right] =>
    match LiftCompare.comparisonResult names left right kind with
    | some answer => .values [.bool answer] process
    | none => .malformed
  | .isAtom, [value] => .values [.bool (match value with | .atom _ => true | _ => false)] process
  | .isTuple, [value] => .values [.bool (match value with | .tuple _ => true | _ => false)] process
  | .isMap, [value] => .values [.bool (match value with | .map _ => true | _ => false)] process
  | .isCons, [value] => .values [.bool (match value with | .cons _ _ => true | _ => false)] process
  | .isNil, [value] => .values [.bool (match value with | .nil => true | _ => false)] process
  -- `test_arity` assumes a tuple (see `Spec.ExtPrim.eval`): any other operand is stuck.
  | .tupleArity n, [.tuple fields] => .values [.bool (fields.length == n)] process
  | .makeCons, [head, tail] => .values [.cons head tail] process
  -- An integer width only, as the shared source operation (`segmentWidth`). OTP too fails on a size
  -- operand `all` (`emit_bs_get_field_size`, `jit/*/instr_bs.cpp`).
  | .bsSkipInteger unit, [context, .int size] =>
    (Prim.bsSkip unit).eval runtime caller process [context, .int size]
  | .bsSkipInteger _, [_, _] => .failed ⟨.error, .atom atomBadarg, .nil⟩ process
  | .bsTestTail width, args =>
    (Spec.Prim.bsTestTail width).eval runtime caller process args
  | .checkTimeout, [value] =>
    if (timeoutValue runtime value).isSome then .values [] process
    else .failed ⟨.error, .atom runtime.timeoutValueAtom, .nil⟩
      { process with mailbox := process.mailbox.reset }
  | .raise kind, [reason] => .failed ⟨kind, reason, .nil⟩ process []
  -- The same test as `FullSsa.ExtPrim.test`: one definition.
  | .test op boxed, args => (FullSsa.ExtPrim.test op boxed).eval runtime caller process args
  | .boxBool inner, args =>
    match inner.eval runtime caller process args with
    | .values [.bool value] next events => .values [FullVal.ofBool true value] next events
    | outcome => outcome
  | _, _ => .malformed

/-- The primitives whose result is a raw Boolean (`CoreToFullSsa.extProducesBool`). -/
@[simp] def Primitive.producesBool : Primitive → Bool
  | .comparison .. | .isAtom | .isTuple | .isMap | .isCons | .isNil | .tupleArity _
  | .bsTestTail _ => true
  | _ => false

/-- `CoreToFullSsa.boxResult` on the lift-side primitives. -/
@[simp] def boxResult (f : ssa.SsaFunction) (dsts : List ssa.ValId) : Primitive → Primitive
  | .reference op => .reference (CoreToFullSsa.resultRep f dsts op)
  | other => if other.producesBool && CoreToFullSsa.boxedFor f dsts then .boxBool other else other

/-- A destination that keeps Booleans raw leaves a non-reference primitive unchanged. -/
theorem boxResult_raw {f : ssa.SsaFunction} {dsts : List ssa.ValId}
    (raw : CoreToFullSsa.boxedFor f dsts = false) {p : Primitive}
    (notRef : ∀ op, p ≠ .reference op) : boxResult f dsts p = p := by
  cases p
  case reference op => exact absurd rfl (notRef op)
  all_goals simp [boxResult, raw]

/-- The representation depends on the function only through `boxedFor`. -/
theorem boxResult_of_boxedFor {f g : ssa.SsaFunction} {dsts : List ssa.ValId}
    (same : CoreToFullSsa.boxedFor f dsts = CoreToFullSsa.boxedFor g dsts) (p : Primitive) :
    boxResult f dsts p = boxResult g dsts p := by
  cases p <;> simp only [boxResult, same, CoreToFullSsa.resultRep_of_boxedFor same]

/-- SELECT_TUPLE_ARITY compares the field count; SELECT_VAL compares the term. -/
def selectMatches (kind : ssa.SwitchKind) (value key : FullVal) : Bool :=
  match kind with
  | .Exact => value.exactEq key
  | .TupleArity =>
    match value with
    | .tuple fields => (FullVal.int (Int.ofNat fields.length)).exactEq key
    | _ => false

def selectDestination (kind : ssa.SwitchKind) (value : FullVal) (cases : List (FullVal × α))
    (fallback : α) : α :=
  ((cases.find? fun (key, _) => selectMatches kind value key).map Prod.snd).getD fallback

inductive Block where
  | reference (block : FullSsa.Block)
  | primitive (op : Primitive) (args : List FullSsa.Operand)
    (writes : List Nat) (failure : Option Nat)
  | landing (kind : HandlerKind) (writes : List Nat)
  | caughtPrimitive (op : Primitive) (args : List FullSsa.Operand)
    (writes : List Nat) (handler : ExceptionTarget)
  | caughtCall (call : FullSsa.Term) (handler : ExceptionTarget)
  | select (kind : ssa.SwitchKind) (value : FullSsa.Operand)
    (cases : List (FullVal × FullSsa.Edge)) (fallback : FullSsa.Edge)
  | recvPeek (message flag : Nat)
  | recvWait (duration : FullSsa.Operand) (timedOut : Nat)
  | recvWaitForever

local elab "coreLowering%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

private theorem continuation_none (f : ssa.SsaFunction) (base : Nat) :
    (coreLowering% continuation) f base none = some none := rfl

/-- The ordinary failure edge of a primitive installs no block parameters. -/
theorem continuation_some {f : ssa.SsaFunction} {base : Nat} {edge : ssa.BlockId}
    {target : ssa.SsaBlock} (found : f.blocks.val[edge.val]? = some target)
    (empty : target.params.val = []) :
    CoreToFullSsa.Internal.continuation f base (some edge) =
      some (some (CoreToFullSsa.blockPc f base edge.val)) := by
  simp [CoreToFullSsa.Internal.continuation, found, empty]

theorem catch_trampoline_target {f : ssa.SsaFunction} {base : Nat} {edge : ssa.BlockId}
    {row : ssa.SsaBlock} {dsts : alloc.vec.Vec ssa.ValId} {rest : List ssa.SsaInstr}
    (found : f.blocks.val[edge.val]? = some row)
    (body : afterReductionHeader row.instrs.val =
      .Prim dsts .CatchValue (alloc.vec.Vec.new ssa.ValId) none :: rest) :
    exceptionTarget f base edge = some ⟨CoreToFullSsa.blockPc f base edge.val, .catchHandler⟩ := by
  simp [exceptionTarget, handlerAt, found, body]

theorem try_trampoline_target {f : ssa.SsaFunction} {base : Nat} {edge landing : ssa.BlockId}
    {row pad : ssa.SsaBlock} {args dsts : alloc.vec.Vec ssa.ValId} {rest : List ssa.SsaInstr}
    (found : f.blocks.val[edge.val]? = some row)
    (empty : afterReductionHeader row.instrs.val = [])
    (term : row.term = .Jump landing args)
    (padAt : f.blocks.val[landing.val]? = some pad)
    (body : afterReductionHeader pad.instrs.val =
      .Prim dsts .GetException (alloc.vec.Vec.new ssa.ValId) none :: rest) :
    exceptionTarget f base edge = some ⟨CoreToFullSsa.blockPc f base edge.val, .tryHandler⟩ := by
  simp [exceptionTarget, handlerAt, found, empty, term, padAt, body]

private def primitiveBlock (f : ssa.SsaFunction) (base : Nat) (op : Primitive)
    (args : List FullSsa.Operand) (writes : List Nat) (raw : Option ssa.BlockId)
    (lowered : Option Nat) : Block :=
  match raw.bind (exceptionTarget f base) with
  | some handler => .caughtPrimitive op args writes handler
  | none =>
    match op with
    | .reference old => .reference (.prim ⟨old, args, writes, lowered⟩)
    | _ => .primitive op args writes lowered

def instr (names : CoreToFullSsa.ExtCtx) (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (i : ssa.SsaInstr) (link : CoreToFullSsa.Link) : Option Block :=
  match callEdge i with
  | some (ordinary, edge) =>
    match exceptionTarget f base edge with
    | some handler => do
      let .control call ← CoreToFullSsa.instr f base entry ordinary link | none
      return .caughtCall call handler
    | none => (CoreToFullSsa.bifFailure f base entry ordinary edge).map .reference
  | none =>
    match CoreToFullSsa.instr f base entry i link with
    | some (.prim body) =>
      some (primitiveBlock f base (.reference body.op) body.args body.replacements (rawFailure i) body.failBlock)
    | some (.control old) => some (.reference (.control old))
    | some (.ext body) => some (.reference (.ext body))
    | none =>
      match i with
      | .MakeCons dst head tail =>
        some (.primitive .makeCons [CoreToFullSsa.operand entry head, CoreToFullSsa.operand entry tail]
          [CoreToFullSsa.slot entry dst] none)
      | .RecvPeek msg flag =>
        match f.val_types.val[msg.val]?, f.val_types.val[flag.val]? with
        | some .Term, some .Bool =>
          some (.recvPeek (CoreToFullSsa.slot entry msg) (CoreToFullSsa.slot entry flag))
        | _, _ => none
      | .RecvWait (some duration) (some timedOut) => do
        let edge ← CoreToFullSsa.edge f base entry timedOut []
        return .recvWait (CoreToFullSsa.operand entry duration) edge.target
      | .RecvWait none none => some .recvWaitForever
      | .Prim dsts op args fail => do
        let writes := dsts.val.map (CoreToFullSsa.slot entry)
        match op, args.val, fail with
        | .GetException, [], none => some (.landing .tryHandler writes)
        | .CatchValue, [], none => some (.landing .catchHandler writes)
        -- The legacy NIF marker is a no-op, like `Line`. The lifter emits it inside a
        -- handler region or when the arity reaches `CTX_X_MAX_ARGS` (`lift.rs:2614`).
        -- Same branch as `CoreToFullSsa.instrExt` until L1 merges the two row types.
        | .NifStart, [], none =>
          if dsts.val.isEmpty then some (.reference (.prim ⟨.discard, [.constant .nil], [], none⟩))
          else none
        -- `loaded = NifStart [M, F, A]` of a `-nifs` stub (`lift.rs` `lift_nif_start`): the
        -- `nifStart` row on the stub's arguments (`CoreToFullSsa.nifArgs`), as
        -- `CoreToFullSsa.instrExt` (NifStart link).
        | .NifStart, [modId, funId, arityId], none => do
          let boxed ← boolRep f dsts.val
          let stubArgs := (CoreToFullSsa.nifArgs f dsts.val).getD entry
          return .reference (.ext (.nifStart (CoreToFullSsa.operand entry modId)
            (CoreToFullSsa.operand entry funId) (CoreToFullSsa.operand entry arityId)
            (stubArgs.map (CoreToFullSsa.operand entry)) writes boxed))
        -- A Boolean test, in the representation of its destination
        -- (same branch as `CoreToFullSsa.instrExt`).
        | .HasMapFields, _, _ | .BsMatchString _ _, _, _ | .BsEqual _ _, _, _
        | .TypeTest .Integer, _, _ | .TypeTest .Number, _, _ | .TypeTest .Pid, _, _
        | .TypeTest .Reference, _, _ | .TypeTest .Port, _, _ | .TypeTest .Binary, _, _
        | .TypeTest .Bitstring, _, _ | .TypeTest .List, _, _ | .TypeTest .Function, _, _
        | .TypeTest .Boolean, _, _ | .TypeTest .AnyNativeRecord, _, _
        | .IsTaggedTuple _ _, _, _ | .IsFunctionArity, _, _ | .IsNativeRecord _, _, _
        | .IsRecordAccessible _, _, _ => do
          let test ← testPrim op
          let boxed ← boolRep f dsts.val
          let failure ← (coreLowering% continuation) f base fail
          return primitiveBlock f base (.test test boxed) (args.val.map (CoreToFullSsa.operand entry))
            writes fail failure
        | _, _, _ => do
          let (translated, operands) ← primitiveWithOperands names op
            (args.val.map (CoreToFullSsa.operand entry))
          let failure ← (coreLowering% continuation) f base fail
          -- A Boolean result in its destination's representation (S-BOOLREP), as
          -- `CoreToFullSsa.instrExt`: boxed for a `Term` destination.
          return primitiveBlock f base (boxResult f dsts.val translated) operands writes fail failure
      | _ => none

/-- The exact-width command of BS_MATCH has the same linked row as
BS_TEST_TAIL2, including its destinations and any failure continuation. -/
theorem ensure_exactly_instr (names : CoreToFullSsa.ExtCtx) (f : ssa.SsaFunction) (base : Nat)
    (entry : List ssa.ValId) (link : CoreToFullSsa.Link)
    (dsts args : alloc.vec.Vec ssa.ValId) (failure : Option ssa.BlockId) (width : U64) :
    instr names f base entry (.Prim dsts (.BsEnsureExactly width) args failure) link =
      instr names f base entry (.Prim dsts (.BsTestTail width) args failure) link := rfl

/-- A translated binary construction uses its projected operands and the
same ordinary failure continuation as the other bitstring primitives. -/
theorem binary_create_instruction {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {unit : U32}
    {descriptors : alloc.vec.Vec ssa.BsSegment} {segments : List BinSegment}
    {dsts args : alloc.vec.Vec ssa.ValId} {edge : ssa.BlockId} {target : ssa.SsaBlock}
    {operands : List FullSsa.Operand}
    (projected : primitiveWithOperands names (.BsCreateBin unit descriptors)
      (args.val.map (CoreToFullSsa.operand entry)) = some (.reference (.bsCreateBin segments), operands))
    (found : f.blocks.val[edge.val]? = some target) (empty : target.params.val = [])
    (ordinary : handlerAt f edge = none) :
    instr names f base entry (.Prim dsts (.BsCreateBin unit descriptors) args (some edge)) link =
      some (.reference (.prim ⟨.bsCreateBin segments, operands, dsts.val.map (CoreToFullSsa.slot entry),
        some (CoreToFullSsa.blockPc f base edge.val)⟩)) := by
  have next := continuation_some (base := base) found empty
  simp [instr, callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, projected, next,
    primitiveBlock, exceptionTarget, ordinary]

theorem landing_instruction {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} (kind : HandlerKind)
    (dsts : alloc.vec.Vec ssa.ValId) :
    instr names f base entry (.Prim dsts (match kind with
      | .tryHandler => .GetException
      | .catchHandler => .CatchValue) (alloc.vec.Vec.new ssa.ValId) none) link =
      some (.landing kind (dsts.val.map (CoreToFullSsa.slot entry))) := by
  cases kind <;> rfl

theorem raise_instruction {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {edge : ssa.BlockId}
    {row : ssa.SsaBlock} {handler : ExceptionTarget} {args dsts : alloc.vec.Vec ssa.ValId}
    (found : f.blocks.val[edge.val]? = some row) (empty : row.params.val = [])
    (target : exceptionTarget f base edge = some handler) :
    instr names f base entry (.Prim dsts (.Raise 2#u64) args (some edge)) link =
      some (.caughtPrimitive (.raise .error) (args.val.map (CoreToFullSsa.operand entry))
        (dsts.val.map (CoreToFullSsa.slot entry)) handler) := by
  have next := continuation_some (base := base) found empty
  simp [instr, callEdge, CoreToFullSsa.instr, prim, CoreToFullSsa.prim, next, primitiveBlock, target, exceptionClass]

/-- RAISE and RAW_RAISE use the same exception-edge projection as the
fixed-class primitive, but decode their class and traceback at runtime. -/
theorem runtime_raise_instruction {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {edge : ssa.BlockId}
    {row : ssa.SsaBlock} {handler : ExceptionTarget} {args dsts : alloc.vec.Vec ssa.ValId}
    (raw : Bool) (found : f.blocks.val[edge.val]? = some row) (empty : row.params.val = [])
    (target : exceptionTarget f base edge = some handler) :
    instr names f base entry (.Prim dsts (if raw then .RawRaise else .ReRaise) args (some edge)) link =
      some (.caughtPrimitive (.reference (if raw then .rawRaise else .reRaise))
        (args.val.map (CoreToFullSsa.operand entry)) (dsts.val.map (CoreToFullSsa.slot entry)) handler) := by
  have next := continuation_some (base := base) found empty
  cases raw <;> simp [instr, CoreToFullSsa.instr, CoreToFullSsa.prim,
    primitiveBlock, rawFailure, callEdge, next, target]

/-- **The NifStart link, lift side.** The stub's query `loaded = NifStart [M, F, A]` is the
`.reference` of `CoreToFullSsa.instrExt`'s `nifStart` row (`instrExt_nifStart_query`). -/
theorem instr_nifStart_query {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {dsts args : alloc.vec.Vec ssa.ValId} {modId funId arityId : ssa.ValId} {boxed : Bool}
    (isArgs : args.val = [modId, funId, arityId]) (rep : boolRep f dsts.val = some boxed) :
    instr names f base entry (.Prim dsts .NifStart args none) link =
      some (.reference (.ext (.nifStart (CoreToFullSsa.operand entry modId)
        (CoreToFullSsa.operand entry funId) (CoreToFullSsa.operand entry arityId)
        (((CoreToFullSsa.nifArgs f dsts.val).getD entry).map (CoreToFullSsa.operand entry))
        (dsts.val.map (CoreToFullSsa.slot entry)) boxed))) := by
  simp [instr, callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, isArgs, rep]

theorem instr_reference {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {i : ssa.SsaInstr} {link : CoreToFullSsa.Link}
    {old : FullSsa.Block} (existing : CoreToFullSsa.instr f base entry i link = some old)
    (noEdge : ssa.verify.instr_edge i = Result.ok none) :
    instr names f base entry i link = some (.reference old) := by
  have ordinary : callEdge i = none := by
    cases i <;> simp_all [ssa.verify.instr_edge, callEdge]
  have raw : rawFailure i = none := Result.ok_injective ((rawFailure_eq i).symm.trans noEdge)
  cases old with
  | ext => exact absurd existing CoreToFullSsa.instr_not_ext
  | prim => simp [instr, ordinary, existing, raw, primitiveBlock]
  | control => simp [instr, ordinary, existing]

/-- The terminator translation. It has the same cases as
`CoreToFullSsa.termExt` (`CoreToFullSsa.liftTerm_eq`); it keeps its own
equations for the lift-side proofs until L1 replaces it. -/
def term (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (control : ssa.SsaTerm) (link : CoreToFullSsa.Link) : Option FullSsa.Term :=
  match control with
  | .Raise tag reason => do
    let cls ← exceptionClass tag
    return .throwException cls (CoreToFullSsa.operand entry reason) (.constant .nil)
  | _ => CoreToFullSsa.term f base entry (fun _ => none) control link

theorem term_reference {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {control : ssa.SsaTerm} {link : CoreToFullSsa.Link} {lowered : FullSsa.Term}
    (existing : CoreToFullSsa.term f base entry (fun _ => none) control link = some lowered) :
    term f base entry control link = some lowered := by
  cases control <;> first | exact existing | cases existing

def termBlock (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (control : ssa.SsaTerm) (link : CoreToFullSsa.Link) : Option Block :=
  match control with
  | .Switch value kind cases target args => do
    let lowered ← cases.val.mapM fun c =>
      (CoreToFullSsa.edge f base entry c.target c.args.val).map (switchKey c.key, ·)
    let fallback ← CoreToFullSsa.edge f base entry target args.val
    return .select kind (CoreToFullSsa.operand entry value) lowered fallback
  | _ => (term f base entry control link).map fun tail => .reference (.control tail)

theorem termBlock_reference {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {control : ssa.SsaTerm} {link : CoreToFullSsa.Link} {lowered : FullSsa.Term}
    (existing : term f base entry control link = some lowered) :
    termBlock f base entry control link = some (.reference (.control lowered)) := by
  cases control <;> first
    | exact congrArg (Option.map fun tail => Block.reference (.control tail)) existing
    | cases existing

private def block (names : CoreToFullSsa.ExtCtx) (f : ssa.SsaFunction) (base : Nat)
    (entry : List ssa.ValId) (link : CoreToFullSsa.Link) (source : ssa.SsaBlock) :
    Option (List Block) := do
  let body ← source.instrs.val.mapM fun i => instr names f base entry i link
  let tail ← termBlock f base entry source.term link
  return body ++ [tail]

def function (names : CoreToFullSsa.ExtCtx) (f : ssa.SsaFunction) (base : Nat)
    (link : CoreToFullSsa.Link) : Option (Array Block) := do
  let entry ← f.blocks.val.head?
  let blocks ← f.blocks.val.mapM (block names f base entry.params.val link)
  return blocks.flatten.toArray

inductive Program where
  | reference (code : FullSsa.Program)
  | extended (tables : FullSsa.Program) (blocks : Nat → Array Block)

def Program.fetch (program : Program) (point : Point) : Option Block :=
  match program with
  | .reference code => (code.blocks point.modAtom)[point.pc]?.map .reference
  | .extended _ code => (code point.modAtom)[point.pc]?

def Program.tables : Program → FullSsa.Program
  | .reference code | .extended code _ => code

private def moduleCode (core : ssa.SsaProgram) (m : Nat)
    (funIndex : Option CoreToFullSsa.FunIndexTable) : Option (Nat × Array Block) := do
  let link := CoreToFullSsa.programLink core funIndex
  let code ← ((coreLowering% moduleLayout) core m).mapM fun (f, base) =>
    function (.ofProgram core) f base link
  return (m, code.foldl (· ++ ·) #[])

private def extendedProgram (core : ssa.SsaProgram) (external : Exports)
    (funIndex : Option CoreToFullSsa.FunIndexTable) : Option Program := do
  let modules := (core.functions.val.map (·.mod_atom.val)).eraseDups
  let link := CoreToFullSsa.programLink core funIndex
  let rows ← modules.mapM (fun m => moduleCode core m funIndex)
  let tables : FullSsa.Program := {
    blocks := fun _ => #[]
    atomTable := core.atom_table.val
    funs := link.funs
    exports := fun m n a =>
      match link.exportId m n a with
      | some id =>
        (((coreLowering% findEntry) ((coreLowering% moduleLayout) core m) id).map
          Export.function).getD .undefined
      | none => external m n a
  }
  return .extended tables (fun m => (rows.lookup m).getD #[])

def program (core : ssa.SsaProgram) (external : Exports)
    (funIndex : Option CoreToFullSsa.FunIndexTable) : Option Program :=
  match CoreToFullSsa.program core external funIndex with
  | some old => some (.reference old)
  | none => extendedProgram core external funIndex

theorem program_reference {core : ssa.SsaProgram} {external : Exports} {old : FullSsa.Program}
    (existing : CoreToFullSsa.program core external funIndex = some old) :
    program core external funIndex = some (.reference old) := by
  simp [program, existing]

open BeamcProofs.Opt.FullPassSound.Gvn (instructionCount lowered_block_pc)

private theorem block_width {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {source : ssa.SsaBlock}
    {result : List Block} (lowered : block names f base entry link source = some result) :
    result.length = source.instrs.val.length + 1 := by
  unfold block at lowered
  obtain ⟨body, bodyRun, tailRun⟩ := Option.bind_eq_some_iff.mp lowered
  obtain ⟨tail, _, placed⟩ := Option.bind_eq_some_iff.mp tailRun
  rw [← Option.some.inj placed, List.length_append, List.length_singleton,
    ← (List.mapM_eq_some_iff_forall₂.mp bodyRun).length_eq]

private theorem blocks_width {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {source : List ssa.SsaBlock} {lowered : List (List Block)}
    (related : List.Forall₂ (fun source code => block names f base entry link source = some code)
      source lowered) :
    lowered.flatten.length = instructionCount source + source.length := by
  induction related with
  | nil => rfl
  | cons compiled _ ih =>
    simp only [List.flatten_cons, List.length_append, block_width compiled, List.length_cons,
      instructionCount, List.map_cons, List.sum_cons] at *
    omega

private theorem mapM_at {α β : Type} {lower : α → Option β}
    {input : List α} {output : List β} {index : Nat} {x : α}
    (run : input.mapM lower = some output) (seen : input[index]? = some x) :
    ∃ y, output[index]? = some y ∧ lower x = some y := by
  have relation := List.mapM_eq_some_iff_forall₂.mp run
  clear run
  induction relation generalizing index with
  | nil => simp at seen
  | @cons head result source rest first linked ih =>
    cases index with
    | zero =>
      change some head = some x at seen
      cases Option.some.inj seen
      exact ⟨result, rfl, first⟩
    | succ index =>
      exact ih seen

/-- The extended function compiler uses the reference block offsets. Both
the last instruction and the control instruction occupy their actual PCs. -/
theorem function_block {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {link : CoreToFullSsa.Link} {out : Array Block} {row : Nat} {source : ssa.SsaBlock}
    (lowered : function names f base link = some out)
    (atRow : f.blocks.val[row]? = some source) :
    ∃ (entry : ssa.SsaBlock) (body : List Block) (tail : Block),
      f.blocks.val.head? = some entry ∧
      source.instrs.val.mapM (fun i => instr names f base entry.params.val i link) = some body ∧
      LiftSsaExt.termBlock f base entry.params.val source.term link = some tail ∧
      ∀ i ≤ body.length, out[CoreToFullSsa.blockPc f base row - base + i]? =
        (body ++ [tail])[i]? := by
  let before := f.blocks.val.take row
  let after := f.blocks.val.drop (row + 1)
  have inside := (List.getElem?_eq_some_iff.mp atRow).1
  have length : before.length = row := by simp [before, Nat.min_eq_left (Nat.le_of_lt inside)]
  have splitRows : f.blocks.val = before ++ source :: after := by
    have splitAt := List.take_append_drop row f.blocks.val
    rw [List.drop_eq_getElem_cons inside, (List.getElem?_eq_some_iff.mp atRow).2] at splitAt
    exact splitAt.symm
  obtain ⟨entry, head, lowered⟩ := Option.bind_eq_some_iff.mp lowered
  let compileBlock := block names f base entry.params.val link
  change (do
    let rows ← f.blocks.val.mapM compileBlock
    some rows.flatten.toArray) = _ at lowered
  rw [splitRows, List.mapM_append] at lowered
  obtain ⟨rows, ready, outEq⟩ := Option.bind_eq_some_iff.mp lowered
  cases prep : before.mapM compileBlock with
  | none => simp [prep] at ready
  | some earlierCode =>
    cases rowRun : compileBlock source with
    | none => simp [prep, rowRun] at ready
    | some current =>
      cases tailRun : after.mapM compileBlock with
      | none => simp [prep, rowRun, tailRun] at ready
      | some suffix =>
        have rowsEq : earlierCode ++ current :: suffix = rows := by
          simpa [prep, rowRun, tailRun] using ready
        obtain ⟨body, bodyRun, rowCode⟩ := Option.bind_eq_some_iff.mp rowRun
        obtain ⟨tail, termRun, placed⟩ := Option.bind_eq_some_iff.mp rowCode
        refine ⟨entry, body, tail, head, bodyRun, termRun, ?_⟩
        intro i present
        have size := blocks_width (List.mapM_eq_some_iff_forall₂.mp prep)
        have offset : CoreToFullSsa.blockPc f base row - base + i = earlierCode.flatten.length + i := by
          rw [← length, lowered_block_pc splitRows, size]
          omega
        rw [← Option.some.inj outEq, ← rowsEq, ← Option.some.inj placed, List.flatten_append,
          List.flatten_cons, List.getElem?_toArray, offset, List.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using Nat.lt_succ_of_le present)]

private theorem function_width {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {link : CoreToFullSsa.Link} {out : Array Block}
    (lowered : function names f base link = some out) :
    base + out.size = CoreToFullSsa.blockPc f base f.blocks.val.length := by
  obtain ⟨entry, _, lowered⟩ := Option.bind_eq_some_iff.mp lowered
  obtain ⟨rows, built, output⟩ := Option.bind_eq_some_iff.mp lowered
  rw [← Option.some.inj output]
  have size := blocks_width (List.mapM_eq_some_iff_forall₂.mp built)
  have fold (bs : List ssa.SsaBlock) (start : Nat) :
      bs.foldl (fun pc b => pc + b.instrs.val.length + 1) start =
        start + (instructionCount bs + bs.length) := by
    induction bs generalizing start with
    | nil => rfl
    | cons block rest ih =>
      simp only [List.foldl_cons, ih, instructionCount, List.map_cons, List.sum_cons, List.length_cons]
      omega
  simp only [List.size_toArray, size, CoreToFullSsa.blockPc, List.take_length, fold]

private theorem append_keeps_prefix {α : Type} (more : List (Array α)) (initial : Array α)
    (i : Nat) (inside : i < initial.size) :
    (more.foldl (· ++ ·) initial)[i]? = initial[i]? := by
  induction more generalizing initial with
  | nil => rfl
  | cons next rest ih =>
    rw [List.foldl_cons, ih (initial ++ next) (by simp only [Array.size_append]; omega),
      Array.getElem?_append_left inside]

private theorem place_function_at {α : Type}
    {lower : ssa.SsaFunction → Nat → Option (Array α)} {f : ssa.SsaFunction}
    (width : ∀ g base code, lower g base = some code →
      base + code.size = CoreToFullSsa.blockPc g base g.blocks.val.length)
    {functions : List ssa.SsaFunction} {start base : Nat} {members : List (Array α)}
    (present : (f, base) ∈ (coreLowering% placeFunctions) functions start)
    (compiled : List.Forall₂ (fun location code => lower location.1 location.2 = some code)
      ((coreLowering% placeFunctions) functions start) members)
    (initial : Array α) (initialWidth : initial.size = start) :
    ∃ code, lower f base = some code ∧
      ∀ i < code.size, (members.foldl (· ++ ·) initial)[base + i]? = code[i]? := by
  induction functions generalizing start members initial with
  | nil =>
    change (f, base) ∈ ([] : List (ssa.SsaFunction × Nat)) at present
    simp at present
  | cons current remaining ih =>
    change List.Forall₂ _ ((current, start) :: (coreLowering% placeFunctions) remaining
      (CoreToFullSsa.blockPc current start current.blocks.val.length)) members at compiled
    cases compiled with
    | cons bodyRun restRun =>
      rename_i body rest
      change (f, base) ∈ (current, start) :: _ at present
      rcases List.mem_cons.mp present with equal | later
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
        refine ⟨body, bodyRun, ?_⟩
        intro i inside
        rw [List.foldl_cons, append_keeps_prefix _ _ _
          (by simpa [Array.size_append, initialWidth] using inside),
          Array.getElem?_append_right (by omega), initialWidth, Nat.add_sub_cancel_left]
      · have nextWidth : (initial ++ body).size =
            CoreToFullSsa.blockPc current start current.blocks.val.length := by
          rw [Array.size_append, initialWidth]
          exact width current start body bodyRun
        exact ih later restRun (initial ++ body) nextWidth

private theorem placed_function {f : ssa.SsaFunction} {functions : List ssa.SsaFunction}
    (member : f ∈ functions) (start : Nat) :
    ∃ base, (f, base) ∈ (coreLowering% placeFunctions) functions start := by
  induction functions generalizing start with
  | nil => simp at member
  | cons first rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨start, List.mem_cons_self ..⟩
    · obtain ⟨base, placed⟩ := ih later (CoreToFullSsa.blockPc first start first.blocks.val.length)
      exact ⟨base, List.mem_cons_of_mem _ placed⟩

private theorem placed_function_member {functions : List ssa.SsaFunction}
    {f : ssa.SsaFunction} {base start : Nat}
    (placed : (f, base) ∈ (coreLowering% placeFunctions) functions start) : f ∈ functions := by
  induction functions generalizing start with
  | nil => cases placed
  | cons current rest ih =>
    change (f, base) ∈ (current, start) :: _ at placed
    rcases List.mem_cons.mp placed with equal | later
    · exact List.mem_cons.mpr (.inl (congrArg Prod.fst equal))
    · exact List.mem_cons.mpr (.inr (ih later))

/-- With unique function IDs, the canonical lookup and physical module
layout identify the same function and base PC. -/
theorem module_function_at_of_callee {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {base : Nat} (unique : (core.functions.val.map (fun g => g.id.val)).Nodup)
    (found : (CoreToFullSsa.programLink (funIndex := none) core).callee f.id = some (f, base)) :
    CoreToFullSsa.ModuleFunctionAt core f base := by
  change (coreLowering% callee) core f.id = _ at found
  obtain ⟨g, indexed, found⟩ := Option.bind_eq_some_iff.mp found
  split at found
  · cases found
  · obtain ⟨pc, lookedUp, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨sameFunction, sameBase⟩ := Prod.mk.inj (Option.some.inj found)
    subst g pc
    change List.findSome? (fun (row, start) => if row.id.val = f.id.val then some start else none)
      ((coreLowering% moduleLayout) core f.mod_atom.val) = some base at lookedUp
    obtain ⟨⟨row, start⟩, placed, resolved⟩ := List.exists_of_findSome?_eq_some lookedUp
    dsimp only at resolved
    split at resolved
    · rename_i sameId
      obtain rfl := Option.some.inj resolved
      have member := List.mem_filter.mp (placed_function_member
        (functions := core.functions.val.filter (fun g => g.mod_atom.val == f.mod_atom.val))
        (start := 0) placed)
      obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp member.1
      have rowAt : (core.functions.val.map (fun g => g.id.val))[i]? = some row.id.val := by
        simp [List.getElem?_map, atIndex]
      have calleeAt : (core.functions.val.map (fun g => g.id.val))[f.id.val]? = some f.id.val := by
        simp [List.getElem?_map, indexed]
      obtain ⟨leftIn, leftId⟩ := List.getElem?_eq_some_iff.mp rowAt
      obtain ⟨rightIn, rightId⟩ := List.getElem?_eq_some_iff.mp calleeAt
      have sameIndex : i = f.id.val :=
        (List.Nodup.getElem_inj_iff unique (hi := leftIn) (hj := rightIn)).mp
          (leftId.trans (sameId.trans rightId.symm))
      rw [sameIndex, indexed] at atIndex
      obtain rfl := Option.some.inj atIndex
      exact placed
    · cases resolved

private theorem module_lookup {α : Type} {m : Nat} {compile : Nat → Option (Nat × Array α)}
    (indexed : ∀ k row, compile k = some row → row.1 = k)
    {modules : List Nat} {rows : List (Nat × Array α)}
    (encoded : List.Forall₂ (fun moduleId row => compile moduleId = some row) modules rows)
    (known : m ∈ modules) :
    ∃ code, rows.lookup m = some code ∧ compile m = some (m, code) := by
  induction encoded with
  | nil => simp at known
  | @cons moduleId row rest data first _ ih =>
    obtain ⟨key, blocks⟩ := row
    have eq : key = moduleId := indexed _ _ first
    subst key
    by_cases same : m = moduleId
    · subst moduleId
      exact ⟨_, by simp, first⟩
    · obtain ⟨code, found, placed⟩ := ih (by simpa [same] using known)
      exact ⟨code, by simp [List.lookup, beq_eq_false_iff_ne.mpr same, found], placed⟩

/-- The extended module linker selects a concrete position for each
installed function, using the same block-width layout as the reference. -/
private theorem linked_function_at {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {blocks : Nat → Array Block} {f : ssa.SsaFunction} {base : Nat}
    (run : program core external funIndex = some (.extended tables blocks))
    (member : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base) :
    ∃ body, function (.ofProgram core) f base (CoreToFullSsa.programLink core funIndex) = some body ∧
      ∀ i < body.size, (blocks f.mod_atom.val)[base + i]? = body[i]? := by
  unfold program at run
  split at run
  · cases run
  let modules := (core.functions.val.map (·.mod_atom.val)).eraseDups
  have known : f.mod_atom.val ∈ modules := by
    simpa only [modules, List.mem_eraseDups] using List.mem_map.mpr ⟨f, member, rfl⟩
  obtain ⟨rows, lowered, built⟩ := Option.bind_eq_some_iff.mp run
  have indexed (k : Nat) (row : Nat × Array Block) (built : moduleCode core k funIndex = some row) :
      row.1 = k := by
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    exact (congrArg Prod.fst (Option.some.inj built)).symm
  obtain ⟨_, rowsRead, encoded⟩ := module_lookup indexed (List.mapM_eq_some_iff_forall₂.mp lowered) known
  obtain ⟨members, loweredMembers, moduleEq⟩ := Option.bind_eq_some_iff.mp encoded
  have rowsEq := congrArg Prod.snd (Option.some.inj moduleEq)
  have content : blocks f.mod_atom.val = members.foldl (· ++ ·) #[] := by
    have same := (Program.extended.inj (Option.some.inj built)).2
    rw [← same]
    simpa [rowsRead] using rowsEq.symm
  obtain ⟨body, compiled, read⟩ := place_function_at
    (fun _ _ _ run => function_width (names := .ofProgram core)
      (link := CoreToFullSsa.programLink core funIndex) run) placed
    (List.mapM_eq_some_iff_forall₂.mp loweredMembers) #[] rfl
  exact ⟨body, compiled, fun i inside => content ▸ read i inside⟩

/-- The extended linker selects a position from the production module layout. -/
theorem linked_function {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {blocks : Nat → Array Block} {f : ssa.SsaFunction}
    (run : program core external funIndex = some (.extended tables blocks)) (member : f ∈ core.functions.val) :
    ∃ (base : Nat) (compiled : Array Block),
      function (.ofProgram core) f base (CoreToFullSsa.programLink core funIndex) = some compiled ∧
      ∀ i < compiled.size, (blocks f.mod_atom.val)[base + i]? = compiled[i]? := by
  have inModule : f ∈ core.functions.val.filter (fun g => g.mod_atom.val == f.mod_atom.val) := by
    simp [member]
  obtain ⟨base, placed⟩ := placed_function inModule 0
  exact ⟨base, linked_function_at run member placed⟩

/-- Every instruction and the terminator in a retained row share the same
placement, including a row with an empty instruction list. -/
private theorem linked_rows_extended_at {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {blocks : Nat → Array Block} {f : ssa.SsaFunction} {base : Nat}
    (run : program core external funIndex = some (.extended tables blocks)) (member : f ∈ core.functions.val)
    (placed : CoreToFullSsa.ModuleFunctionAt core f base) :
    ∀ row source, f.blocks.val[row]? = some source →
    ∃ (entry : ssa.SsaBlock) (tail : Block),
      f.blocks.val.head? = some entry ∧
      LiftSsaExt.termBlock f base entry.params.val source.term (CoreToFullSsa.programLink core funIndex) =
        some tail ∧
      (blocks f.mod_atom.val)[CoreToFullSsa.blockPc f base row + source.instrs.val.length]? =
        some tail ∧
      ∀ (index : Nat) instruction, source.instrs.val[index]? = some instruction →
        ∃ actual, instr (.ofProgram core) f base entry.params.val instruction (CoreToFullSsa.programLink core funIndex) =
          some actual ∧ (blocks f.mod_atom.val)[CoreToFullSsa.blockPc f base row + index]? = some actual := by
  obtain ⟨compiled, one, lookup⟩ := linked_function_at run member placed
  intro row source atRow
  obtain ⟨entry, body, tail, entryAt, lowered, terminator, placements⟩ :=
    function_block one atRow
  have width := (List.mapM_eq_some_iff_forall₂.mp lowered).length_eq
  have baseLe : base ≤ CoreToFullSsa.blockPc f base row := by
    by_cases zero : row = 0
    · simp [zero, CoreToFullSsa.blockPc]
    · exact Nat.le_of_lt (CoreToFullSsa.blockPc_pos (Nat.pos_of_ne_zero zero)
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp atRow).1))
  have find (i : Nat) (inside : i ≤ body.length) (operation : Block)
      (found : (body ++ [tail])[i]? = some operation) :
      (blocks f.mod_atom.val)[CoreToFullSsa.blockPc f base row + i]? = some operation := by
    have relative := (placements i inside).trans found
    have absolute := lookup _ (Array.getElem?_eq_some_iff.mp relative).1
    simpa only [relative, ← Nat.add_assoc, Nat.add_sub_cancel' baseLe] using absolute
  refine ⟨entry, tail, entryAt, terminator, ?_, ?_⟩
  · rw [width]
    exact find body.length (Nat.le_refl _) _ (by simp)
  · intro index instruction atIndex
    obtain ⟨actual, atBody, translated⟩ := mapM_at lowered atIndex
    have inside := (List.getElem?_eq_some_iff.mp atBody).1
    exact ⟨actual, translated, find index (Nat.le_of_lt inside) _ ((List.getElem?_append_left inside).trans atBody)⟩

private theorem reference_function_at {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {f : ssa.SsaFunction} {base : Nat}
    (run : CoreToFullSsa.program core external funIndex = some tables)
    (member : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base) :
    ∃ body, CoreToFullSsa.function f base (fun _ => none)
        (CoreToFullSsa.programLink core funIndex) = some body ∧
      ∀ i < body.size, (tables.blocks f.mod_atom.val)[base + i]? = body[i]? := by
  let link := CoreToFullSsa.programLink core funIndex
  let compile := (coreLowering% moduleCode) core link
  let modules := (core.functions.val.map (·.mod_atom.val)).eraseDups
  have known : f.mod_atom.val ∈ modules := by
    simpa only [modules, List.mem_eraseDups] using List.mem_map.mpr ⟨f, member, rfl⟩
  obtain ⟨rows, lowered, built⟩ := Option.bind_eq_some_iff.mp run
  have indexed (k : Nat) (row : Nat × Array FullSsa.Block) (built : compile k = some row) :
      row.1 = k := by
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    exact (congrArg Prod.fst (Option.some.inj built)).symm
  have loweredRows : modules.mapM compile = some rows := lowered
  obtain ⟨_, rowsRead, encoded⟩ :=
    module_lookup indexed (List.mapM_eq_some_iff_forall₂.mp loweredRows) known
  obtain ⟨members, loweredMembers, moduleEq⟩ := Option.bind_eq_some_iff.mp encoded
  have rowsEq := congrArg Prod.snd (Option.some.inj moduleEq)
  have content : tables.blocks f.mod_atom.val = members.foldl (· ++ ·) #[] := by
    rw [← Option.some.inj built]
    simpa [rowsRead] using rowsEq.symm
  let lower (g : ssa.SsaFunction) (base : Nat) := CoreToFullSsa.function g base (fun _ => none) link
  have width (g : ssa.SsaFunction) (base : Nat) (body : Array FullSsa.Block)
      (lowered : lower g base = some body) :
      base + body.size = CoreToFullSsa.blockPc g base g.blocks.val.length := by
    obtain ⟨entry, head, _⟩ := Option.bind_eq_some_iff.mp lowered
    rw [BeamcProofs.Opt.FullPassSound.Gvn.lowered_function_size head lowered]
    unfold CoreToFullSsa.blockPc
    have fold (bs : List ssa.SsaBlock) (start : Nat) :
        bs.foldl (fun pc b => pc + b.instrs.val.length + 1) start =
          start + (instructionCount bs + bs.length) := by
      induction bs generalizing start with
      | nil => rfl
      | cons block rest ih =>
        simp only [List.foldl_cons, ih, instructionCount, List.map_cons, List.sum_cons, List.length_cons]
        omega
    rw [List.take_length, fold]
  obtain ⟨body, compiled, read⟩ := place_function_at (lower := lower) width placed
    (List.mapM_eq_some_iff_forall₂.mp loweredMembers) #[] rfl
  exact ⟨body, compiled, fun i inside => content ▸ read i inside⟩

def Program.lowerInstr (target : Program) (names : CoreToFullSsa.ExtCtx) (f : ssa.SsaFunction)
    (base : Nat) (entry : List ssa.ValId) (instruction : ssa.SsaInstr) (link : CoreToFullSsa.Link) :
    Option Block :=
  match target with
  | .reference _ => (CoreToFullSsa.instr f base entry instruction link).map .reference
  | .extended _ _ => instr names f base entry instruction link

theorem Program.lower_reference {target : Program} {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {instruction : ssa.SsaInstr} {link : CoreToFullSsa.Link}
    {body : FullSsa.Block} (current : CoreToFullSsa.instr f base entry instruction link = some body)
    (noEdge : ssa.verify.instr_edge instruction = Result.ok none) :
    target.lowerInstr names f base entry instruction link = some (.reference body) := by
  cases target with
  | reference => simp [Program.lowerInstr, current]
  | extended => exact instr_reference current noEdge

theorem Program.lower_landing {target : Program} {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {kind : HandlerKind}
    {dsts : alloc.vec.Vec ssa.ValId} {block : Block}
    (lowered : target.lowerInstr names f base entry (.Prim dsts (match kind with
      | .tryHandler => .GetException
      | .catchHandler => .CatchValue) (alloc.vec.Vec.new ssa.ValId) none) link = some block) :
    block = .landing kind (dsts.val.map (CoreToFullSsa.slot entry)) := by
  cases target with
  | reference =>
    cases kind <;> simp [Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended =>
    rw [Program.lowerInstr, landing_instruction] at lowered
    exact (Option.some.inj lowered).symm

/-- Whole-program placement exposes the same fetch interface for both projections. -/
theorem linked_rows_at {core : ssa.SsaProgram} {external : Exports} {target : Program}
    {f : ssa.SsaFunction} {base : Nat}
    (run : program core external funIndex = some target) (member : f ∈ core.functions.val)
    (placed : CoreToFullSsa.ModuleFunctionAt core f base) :
    ∀ row source, f.blocks.val[row]? = some source →
    ∃ (entry : ssa.SsaBlock) (tail : Block),
      f.blocks.val.head? = some entry ∧
      LiftSsaExt.termBlock f base entry.params.val source.term (CoreToFullSsa.programLink core funIndex) =
        some tail ∧
      target.fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row + source.instrs.val.length⟩ =
        some tail ∧
      ∀ (index : Nat) instruction, source.instrs.val[index]? = some instruction →
        ∃ actual, target.lowerInstr (.ofProgram core) f base entry.params.val instruction
            (CoreToFullSsa.programLink core funIndex) = some actual ∧
          target.fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row + index⟩ = some actual := by
  cases target with
  | extended tables blocks =>
    exact linked_rows_extended_at run member placed
  | reference tables =>
    have reference : CoreToFullSsa.program core external funIndex = some tables := by
      unfold program at run
      split at run
      · cases run
        assumption
      · obtain ⟨_, _, installed⟩ := Option.bind_eq_some_iff.mp run
        cases installed
    obtain ⟨compiled, compiledAt, lookup⟩ := reference_function_at reference member placed
    intro row source atRow
    obtain ⟨entry, head, _⟩ := Option.bind_eq_some_iff.mp compiledAt
    let before := f.blocks.val.take row
    let after := f.blocks.val.drop (row + 1)
    have inside := (List.getElem?_eq_some_iff.mp atRow).1
    have length : before.length = row := by simp [before, Nat.min_eq_left (Nat.le_of_lt inside)]
    have layout : f.blocks.val = before ++ source :: after := by
      have splitAt := List.take_append_drop row f.blocks.val
      rw [List.drop_eq_getElem_cons inside, (List.getElem?_eq_some_iff.mp atRow).2] at splitAt
      exact splitAt.symm
    obtain ⟨code, translated, codeWidth, placed⟩ :=
      BeamcProofs.Opt.FullPassSound.Gvn.lowered_function_block head layout compiledAt
    obtain ⟨body, bodyRun, codeRun⟩ := Option.bind_eq_some_iff.mp translated
    obtain ⟨term, termRun, codeEq⟩ := Option.bind_eq_some_iff.mp codeRun
    have width := (List.mapM_eq_some_iff_forall₂.mp bodyRun).length_eq
    have baseLe : base ≤ CoreToFullSsa.blockPc f base row := by
      by_cases zero : row = 0
      · simp [zero, CoreToFullSsa.blockPc]
      · exact Nat.le_of_lt (CoreToFullSsa.blockPc_pos (Nat.pos_of_ne_zero zero) (Nat.le_of_lt inside))
    have find (idx : Nat) (value : FullSsa.Block) (seen : code[idx]? = some value) :
        (Program.reference tables).fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row + idx⟩ =
          some (.reference value) := by
      have relative := (placed idx (List.getElem?_eq_some_iff.mp seen).1).trans seen
      rw [length] at relative
      have absolute := lookup _ (Array.getElem?_eq_some_iff.mp relative).1
      simpa only [Program.fetch, relative, ← Nat.add_assoc, Nat.add_sub_cancel' baseLe, Option.map_some]
        using congrArg (Option.map Block.reference) absolute
    refine ⟨entry, .reference (.control term), head, termBlock_reference (term_reference termRun), ?_, ?_⟩
    · apply find
      rw [← Option.some.inj codeEq, width]
      simp
    · intro index instruction atIndex
      obtain ⟨actual, bodyAt, lowered⟩ := mapM_at bodyRun atIndex
      refine ⟨.reference actual, by simp [Program.lowerInstr, lowered], find index actual ?_⟩
      rw [← Option.some.inj codeEq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp bodyAt).1]
      exact bodyAt

/-- A retained function has a linked placement in either program representation. -/
theorem linked_rows {core : ssa.SsaProgram} {external : Exports} {target : Program}
    {f : ssa.SsaFunction}
    (run : program core external funIndex = some target) (member : f ∈ core.functions.val) :
    ∃ base : Nat, ∀ row source, f.blocks.val[row]? = some source →
    ∃ (entry : ssa.SsaBlock) (tail : Block),
      f.blocks.val.head? = some entry ∧
      LiftSsaExt.termBlock f base entry.params.val source.term (CoreToFullSsa.programLink core funIndex) =
        some tail ∧
      target.fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row + source.instrs.val.length⟩ =
        some tail ∧
      ∀ (index : Nat) instruction, source.instrs.val[index]? = some instruction →
        ∃ actual, target.lowerInstr (.ofProgram core) f base entry.params.val instruction
            (CoreToFullSsa.programLink core funIndex) = some actual ∧
          target.fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row + index⟩ = some actual := by
  have inModule : f ∈ core.functions.val.filter (fun g => g.mod_atom.val == f.mod_atom.val) := by
    simp [member]
  obtain ⟨base, placed⟩ := placed_function inModule 0
  exact ⟨base, linked_rows_at run member placed⟩

/-- One row of the function-wide linking result. -/
theorem linked_row {core : ssa.SsaProgram} {external : Exports} {target : Program}
    {f : ssa.SsaFunction} {row : Nat} {source : ssa.SsaBlock}
    (run : program core external funIndex = some target)
    (member : f ∈ core.functions.val) (atRow : f.blocks.val[row]? = some source) :
    ∃ (base : Nat) (entry : ssa.SsaBlock) (tail : Block),
      f.blocks.val.head? = some entry ∧
      LiftSsaExt.termBlock f base entry.params.val source.term (CoreToFullSsa.programLink core funIndex) =
        some tail ∧
      target.fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row + source.instrs.val.length⟩ =
        some tail ∧
      ∀ (index : Nat) instruction, source.instrs.val[index]? = some instruction →
        ∃ actual, target.lowerInstr (.ofProgram core) f base entry.params.val instruction
            (CoreToFullSsa.programLink core funIndex) = some actual ∧
          target.fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row + index⟩ = some actual := by
  obtain ⟨base, rows⟩ := linked_rows run member
  obtain ⟨entry, term, head, translated, fetched, body⟩ := rows row source atRow
  exact ⟨base, entry, term, head, translated, fetched, body⟩

/-- A retained instruction and its block terminator are fetched
at positions computed by the actual whole-program linker. -/
theorem linked_block {core : ssa.SsaProgram} {external : Exports}
    {target : Program} {f : ssa.SsaFunction}
    {row index : Nat} {source : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (run : program core external funIndex = some target)
    (member : f ∈ core.functions.val) (atRow : f.blocks.val[row]? = some source)
    (atIndex : source.instrs.val[index]? = some instruction) :
    ∃ (base : Nat) (entry : List ssa.ValId) (body : Block) (tail : Block),
      target.lowerInstr (.ofProgram core) f base entry instruction (CoreToFullSsa.programLink core funIndex) = some body ∧
      LiftSsaExt.termBlock f base entry source.term (CoreToFullSsa.programLink core funIndex) =
        some tail ∧
      target.fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row + index⟩ = some body ∧
      target.fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row + source.instrs.val.length⟩ =
        some tail := by
  obtain ⟨base, entry, term, _, terminator, termAt, bodyAt⟩ := linked_row run member atRow
  obtain ⟨actual, translated, placed⟩ := bodyAt index instruction atIndex
  exact ⟨base, entry.params.val, actual, term, translated, terminator, placed, termAt⟩

/-- Values returned by the two production exception readers. Both consume the
pending exception, including the slot of the handler that caught it. -/
def landingValues (runtime : Runtime World) (kind : HandlerKind) (exc : Exception) : List FullVal :=
  match kind with
  | .tryHandler => [.atom (Beam.classAtom exc.cls), exc.reason, .rawStacktrace exc.cls exc.stacktrace]
  | .catchHandler =>
    [match exc.cls with
    | .throw => exc.reason
    | .exit => .tuple [.atom runtime.exceptionExitAtom, exc.reason]
    | .error => .tuple [.atom runtime.exceptionExitAtom, .tuple [exc.reason, exc.stacktrace]]]

/-- At an edge emitted by `exc_edge`, the exception payload remains live
through the synthetic jump to the reader. Ordinary guard-failure edges
have no such payload. The handler carries the source slot and kind. -/
def exceptionEdge (_runtime : Runtime World) (s : State World) (target : Nat)
    (handler : Handler) (exc : Exception) : TracedStep (State World) :=
  let next := s.atPc target
  .next [] { next with frame := { next.frame with caught := some (handler, exc) } }

private def execPrimitive (runtime : Runtime World) (s : State World)
    (op : Primitive) (args : List FullSsa.Operand) (writes : List Nat)
    (fail : State World → Exception → TracedStep (State World)) :
    TracedStep (State World) :=
  match args.mapM (FullSsa.Operand.read s.frame.regs) with
  | none => .stuck
  | some values =>
    match op.eval runtime s.currentModule s.process values with
    | .malformed => .stuck
    | .values defs process events =>
      match FullSsa.bindResults s.frame.regs writes defs with
      | none => .stuck
      | some regs => .next events { s.advance.withRegs regs with process }
    | .failed exception process events => (fail { s with process } exception).prepend events

private def installCallHandler (s : State World) (edge : ExceptionTarget) : State World :=
  { s with frame := { s.frame with handlers := [edge.handler] }, stack := [] }

private def finishCaughtCall (s : State World) : TracedStep (State World) → TracedStep (State World)
  | .next events next =>
    .next events { next with frame := { next.frame with handlers := [] }, stack := next.stack ++ s.stack }
  | .done events value => .done events value
  | .blocked events suspended => .blocked events { suspended with stack := suspended.stack ++ s.stack }
  | .stuck => .stuck

/-- Install the call's local handler before entering the reference call
routine. An entered callee retains it in its saved caller frame, where
`unwind` can find it. Synchronous calls leave the active frame clear. -/
private def execCaughtCall (runtime : Runtime World) (tables : FullSsa.Program) (s : State World)
    (call : FullSsa.Term) (handler : ExceptionTarget) : TracedStep (State World) :=
  if !s.frame.handlers.isEmpty then .stuck else
    finishCaughtCall s (FullSsa.execTerm runtime tables (installCallHandler s handler) call)

/-- A return PC points just past the call that installed the local handler.
Remove exactly that singleton on normal return. Reference code never
fetches an annotated call, and all other saved handlers are preserved. -/
def Program.returnCaller (p : Program) (caller : Continuation) : Continuation :=
  match caller.frame.point.pc, caller.frame.handlers with
  | pc + 1, [handler] =>
    match p.fetch ⟨caller.frame.point.modAtom, pc⟩ with
    | some (.caughtCall _ registered) =>
      if handler.slot = registered.handler.slot ∧ handler.target = registered.pc ∧
          handler.kind = registered.kind then
        { caller with frame := { caller.frame with handlers := [] } }
      else caller
    | _ => caller
  | _, _ => caller

theorem Program.returnCaller_clear (p : Program) (caller : Continuation)
    (plain : caller.frame.handlers = []) : p.returnCaller caller = caller := by
  unfold Program.returnCaller
  rw [plain]
  cases caller.frame.point.pc <;> rfl

theorem Program.returnCaller_reference (p : FullSsa.Program) (caller : Continuation) :
    (Program.reference p).returnCaller caller = caller := by
  unfold Program.returnCaller
  split
  · simp [Program.fetch]
  · rfl

@[simp] theorem Program.returnCaller_workerDsts (p : Program) (caller : Continuation) :
    (p.returnCaller caller).workerDsts = caller.workerDsts := by
  unfold Program.returnCaller
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

@[simp] theorem Program.returnCaller_callHandler (p : Program) (caller : Continuation) :
    (p.returnCaller caller).callHandler = caller.callHandler := by
  unfold Program.returnCaller
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

@[simp] theorem Program.returnCaller_dst (p : Program) (caller : Continuation) :
    (p.returnCaller caller).dst = caller.dst := by
  unfold Program.returnCaller
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem Program.returnCaller_write (p : Program) (caller : Continuation) (dst : Nat) (value : FullVal) :
    (p.returnCaller { caller with frame := { caller.frame with regs := caller.frame.regs.write dst value } }).frame =
      { (p.returnCaller caller).frame with regs := (p.returnCaller caller).frame.regs.write dst value } := by
  cases caller with
  | mk frame dsts worker =>
    cases frame with
    | mk point regs handlers caught =>
      cases point with
      | mk modAtom pc =>
        cases pc with
        | zero => rfl
        | succ pc =>
          cases handlers with
          | nil => rfl
          | cons handler outer =>
            cases outer with
            | cons => rfl
            | nil =>
              simp only [Program.returnCaller]
              split <;> first
                | split <;> rfl
                | rfl

def Program.returnInput (p : Program) (s : State World) : State World :=
  match s.stack with
  | [] => s
  | caller :: rest => { s with stack := p.returnCaller caller :: rest }

theorem Program.returnInput_reference (p : FullSsa.Program) (s : State World) :
    (Program.reference p).returnInput s = s := by
  unfold Program.returnInput
  cases members : s.stack with
  | nil => rfl
  | cons caller rest =>
    change { s with stack := (Program.reference p).returnCaller caller :: rest } = s
    rw [Program.returnCaller_reference, ← members]

/-- Whether `m:f(values)` from `next` (the state after the call's reduction charge) resolves to a
builtin whose call returns: the export table says `.builtin` and `Runtime.callBif` on `next`'s
process and module gives `.returned`. Exactly the call `invokeExport` makes on that path. -/
def resolvedReturns (runtime : Runtime World) (exports : Exports) (next : State World)
    (m f : Nat) (values : List FullVal) : Bool :=
  match exports m f values.length with
  | .builtin =>
    match (runtime.callBif next.process next.currentModule m f values).1 with
    | .returned _ => true
    | .raised _ => false
  | _ => false

/-- `resolvedReturns` after `invokeExport`'s unwrapping of `erlang:apply/2,3`: the unwrapped call,
from the state the unwrapped levels charged (`APPLY-VIA-CALLFUN`). -/
def builtinReturns (runtime : Runtime World) (exports : Exports) (next : State World)
    (m f : Nat) (values : List FullVal) : Bool :=
  if runtime.isApply m f values.length then
    match unwrapApply runtime m f values with
    | .call m' f' xs _ cost => resolvedReturns runtime exports (next.charge runtime cost).2 m' f' xs
    | _ => false
  else resolvedReturns runtime exports next m f values

theorem builtinReturns_of_not_apply {runtime : Runtime World} {exports : Exports} {next : State World}
    {m f : Nat} {values : List FullVal} (notApply : runtime.isApply m f values.length = false) :
    builtinReturns runtime exports next m f values = resolvedReturns runtime exports next m f values := by
  simp only [builtinReturns, notApply, Bool.false_eq_true, ↓reduceIte]

/-- Whether a tail call term synchronously returns from a builtin, decided by its resolution (the
operands read in `s`, the export table and the builtin's outcome after the call's charge), the
same resolution `FullSsa.execTerm` performs (`callExt`, `apply`, `callFun` all charge first and
call `invokeExport` on the charged state; `callFun` on an exported fun reaches `invokeExport` only
when the argument count equals the fun's arity, hence the `values.length == arity` conjunct).
Not decided by the events the step emits. It restates `execTerm`'s call resolution, so it must
change in step with `FullSsa.execTerm` / `callExt` / `apply` / `callFun`: a call form added there and
not here gets `false`, which fails closed (`tail_builtin_return` no longer proves). -/
def Program.tailBuiltinReturns (p : Program) (runtime : Runtime World) (s : State World) :
    FullSsa.Term → Bool
  | .callImport m f args .tail =>
    match args.mapM (FullSsa.Operand.read s.frame.regs) with
    | some values => builtinReturns runtime p.tables.exports (s.charge runtime 1).2 m f values
    | none => false
  | .callApply modOperand funOperand args .tail =>
    match modOperand.read s.frame.regs, funOperand.read s.frame.regs,
        args.mapM (FullSsa.Operand.read s.frame.regs) with
    | some (.atom m), some (.atom f), some values =>
      builtinReturns runtime p.tables.exports (s.charge runtime 1).2 m f values
    | _, _, _ => false
  | .callClosure funOperand args .tail =>
    match funOperand.read s.frame.regs, args.mapM (FullSsa.Operand.read s.frame.regs) with
    | some (.fn (.exported m f arity) _), some values =>
      values.length == arity && builtinReturns runtime p.tables.exports (s.charge runtime 1).2 m f values
    | _, _ => false
  | _ => false

/-- Whether the loaded NIF a `nif_start` query calls returns a value. The call is the tail `apply` of
the stub (`FullMachine.nifCall`), so it is resolved as `Program.tailBuiltinReturns` resolves one,
against the tables of that call (`nifExports`). It reads the operands as `FullSsa.execNifStart` does. -/
def nifReturns (runtime : Runtime World) (s : State World) (modOp funOp : FullSsa.Operand)
    (args : List FullSsa.Operand) : Bool :=
  match modOp.read s.frame.regs, funOp.read s.frame.regs, args.mapM (FullSsa.Operand.read s.frame.regs) with
  | some (.atom m), some (.atom f), some values =>
    builtinReturns runtime nifExports (s.charge runtime 1).2 m f values
  | _, _, _ => false

/-- A synchronous tail BIF return pops the saved caller. Remove the call-site handler from the
frame restored by that return. `returns` is the call's resolution
(`Program.tailBuiltinReturns`); the original step runs with its complete handler stack. -/
def Program.finishTailCall (p : Program) (s : State World) (returns : Bool)
    (result : TracedStep (State World)) : TracedStep (State World) :=
  match result with
  | .next events next =>
    match returns, s.stack with
    | true, caller :: rest =>
      if next.stack.length = rest.length then
        .next events { next with frame := (p.returnCaller { caller with frame := next.frame }).frame }
      else result
    | _, _ => result
  | _ => result

/-- A call that does not return from a builtin is left as it ran. -/
@[simp] theorem Program.finishTailCall_false (p : Program) (s : State World)
    (result : TracedStep (State World)) : p.finishTailCall s false result = result := by
  cases result <;> rfl

@[simp] theorem Program.finishTailCall_keeps_stack (p : Program) (s next : State World)
    (returns : Bool) (events : Trace) (width : next.stack.length = s.stack.length) :
    p.finishTailCall s returns (.next events next) = .next events next := by
  simp only [Program.finishTailCall]
  split
  · rw [width]
    simp_all
  · rfl

theorem Program.finishTailCall_reference (p : FullSsa.Program) (s : State World) (returns : Bool)
    (result : TracedStep (State World)) : (Program.reference p).finishTailCall s returns result = result := by
  cases result <;> simp only [Program.finishTailCall]
  case next events next =>
    split
    · simp [Program.returnCaller_reference]
    · rfl

def waitExpires (runtime : Runtime World) (s : State World) (value : FullVal) : Bool :=
  match timeoutValue runtime value with
  | some (some ticks) =>
    if ticks = 0 then true
    else match runtime.waitIn s.process (some ticks) with
      | .timedOut _ => true
      | _ => false
  | _ => false

/-- A successful wait takes the jump linked at the following PC. The
ordinary edge semantics applies its live-in bindings and reduction charge. -/
def execWait (runtime : Runtime World) (p : Program) (s : State World)
    (value : FullVal) (timedOut : Option Nat) : TracedStep (State World) :=
  match waitTimeout runtime s s.advance.frame.point.pc value with
  | .next trace next =>
    if (timeoutValue runtime value).isNone then .next trace next
    else if waitExpires runtime s value then
      .next trace (next.atPc (timedOut.getD next.frame.point.pc))
    else
      match p.fetch next.frame.point with
      | some (.reference (.control (.condBr (.constant (.bool true)) resumeEdge _))) =>
        (FullSsa.execEdge runtime next resumeEdge).prepend trace
      | _ => .stuck
  | other => other

def exec (runtime : Runtime World) (p : Program) (s : State World) :
    Block → TracedStep (State World)
  | .reference (.control (.ret operand)) =>
    FullSsa.execTerm runtime p.tables (p.returnInput s) (.ret operand)
  | .reference (.control (.retMany operands)) =>
    FullSsa.execTerm runtime p.tables (p.returnInput s) (.retMany operands)
  | .reference (.control (term@(.callImport _ _ _ .tail))) =>
    p.finishTailCall s (p.tailBuiltinReturns runtime s term) (FullSsa.execTerm runtime p.tables s term)
  | .reference (.control (term@(.callApply _ _ _ .tail))) =>
    p.finishTailCall s (p.tailBuiltinReturns runtime s term) (FullSsa.execTerm runtime p.tables s term)
  | .reference (.control (term@(.callClosure _ _ .tail))) =>
    p.finishTailCall s (p.tailBuiltinReturns runtime s term) (FullSsa.execTerm runtime p.tables s term)
  -- A loaded NIF returns to the stub's caller as a tail builtin does. With no NIF loaded the stack is
  -- kept, which `finishTailCall` leaves alone.
  | .reference (.ext (block@(.nifStart modOp funOp _ args _ _))) =>
    p.finishTailCall s (nifReturns runtime s modOp funOp args) (FullSsa.exec runtime p.tables s (.ext block))
  | .reference block => FullSsa.exec runtime p.tables s block
  | .primitive op args writes failure =>
    execPrimitive runtime s op args writes fun next exc =>
      match failure with
      | some target => jump runtime next target
      | none => next.raise exc
  | .caughtPrimitive op args writes handler =>
    execPrimitive runtime s op args writes fun next exc =>
      exceptionEdge runtime next handler.pc handler.handler exc
  | .caughtCall call handler => execCaughtCall runtime p.tables s call handler
  | .select kind operand cases fallback =>
    match operand.read s.frame.regs with
    | none => .stuck
    | some value => FullSsa.execEdge runtime s (selectDestination kind value cases fallback)
  | .recvPeek message flag =>
    let process := runtime.lookIn s.process
    let peeked := process.mailbox.peek
    -- An empty peek has no BEAM value. The emitted branch tests the flag
    -- before control can reach a block that uses the message slot.
    let regs : RegFile := fun slot =>
      if message = slot then peeked.map (·.value) else s.frame.regs slot
    .next [] { s.advance.withRegs (regs.write flag (.bool peeked.isSome)) with
      process := { process with mailbox := process.mailbox.setPeeked peeked } }
  | .recvWait duration timedOut =>
    match duration.read s.frame.regs with
    | some value => execWait runtime p s (FullSsa.waitValue runtime value) (some timedOut)
    | none => .stuck
  | .recvWaitForever =>
    execWait runtime p s (.atom runtime.infinityAtom) none
  | .landing kind writes =>
    match s.frame.caught with
    | some (handler, exc) =>
      if handler.kind = kind then
        match FullSsa.bindResults s.frame.regs writes (landingValues runtime kind exc) with
        | some regs => .next [] { s.advance with frame := { s.advance.frame with regs, caught := none } }
        | none => .stuck
      else .stuck
    | none => .stuck

/-- An unprotected fixed-class raise reads one operand and unwinds with
an empty stack trace in both representations. -/
theorem exec_raise_primitive (runtime : Runtime World) (p : Program)
    (code : FullSsa.Program) (s : State World) (kind : ExcClass)
    (arg : FullSsa.Operand) (writes : List Nat) :
    exec runtime p s (.primitive (.raise kind) [arg] writes none) =
      FullSsa.exec runtime code s (.control (.throwException kind arg (.constant .nil))) := by
  have nilRead : (FullSsa.Operand.constant .nil).read s.frame.regs = some .nil := rfl
  cases read : arg.read s.frame.regs with
  | none => simp [exec, execPrimitive, FullSsa.exec, FullSsa.execTerm, read, nilRead]
  | some reason =>
    simp [exec, execPrimitive, FullSsa.exec, FullSsa.execTerm, read, nilRead, Primitive.eval]
    cases s.raise ⟨kind, reason, .nil⟩ <;> rfl

/-- The extended primitive representation agrees with ordinary SSA when
both use the same reference operator and unprotected failure continuation. -/
theorem exec_reference_primitive (runtime : Runtime World) (p : Program)
    (code : FullSsa.Program) (s : State World) (op : Spec.Prim)
    (args : List FullSsa.Operand) (writes : List Nat) (failure : Option Nat) :
    exec runtime p s (.primitive (.reference op) args writes failure) =
      FullSsa.exec runtime code s (.prim ⟨op, args, writes, failure⟩) := by
  simp only [exec, execPrimitive, Primitive.eval, FullSsa.exec, FullSsa.execPrim]
  cases args.mapM (FullSsa.Operand.read s.frame.regs) with
  | none => rfl
  | some values =>
    dsimp only
    cases op.eval runtime s.currentModule s.process values with
    | malformed => rfl
    | failed => rfl
    | values defs process events =>
      dsimp only
      cases FullSsa.bindResults s.frame.regs writes defs <;> rfl

/-- The tail test uses the same reference Boolean operator in both machines. -/
theorem exec_test_tail_primitive (runtime : Runtime World) (p : Program)
    (code : FullSsa.Program) (s : State World) (width : Nat)
    (args : List FullSsa.Operand) (writes : List Nat) (failure : Option Nat) :
    exec runtime p s (.primitive (.bsTestTail width) args writes failure) =
      FullSsa.exec runtime code s (.prim ⟨.bsTestTail width, args, writes, failure⟩) := by
  calc
    _ = exec runtime p s (.primitive (.reference (.bsTestTail width)) args writes failure) := rfl
    _ = _ := exec_reference_primitive runtime p code s _ args writes failure

theorem exec_primitive_eq (runtime : Runtime World) (p : Program) (s : State World)
    (op : Primitive) (args : List FullSsa.Operand) (writes : List Nat) (failure : Option Nat) :
    exec runtime p s (.primitive op args writes failure) =
      match args.mapM (FullSsa.Operand.read s.frame.regs) with
      | none => .stuck
      | some values =>
        match op.eval runtime s.currentModule s.process values with
        | .malformed => .stuck
        | .values defs process events =>
          match FullSsa.bindResults s.frame.regs writes defs with
          | none => .stuck
          | some regs => .next events { s.advance.withRegs regs with process }
        | .failed exception process events =>
          (match failure with
           | some target => jump runtime { s with process } target
           | none => ({ s with process } : State World).raise exception).prepend events := rfl

theorem exec_caughtPrimitive_eq (runtime : Runtime World) (p : Program) (s : State World)
    (op : Primitive) (args : List FullSsa.Operand) (writes : List Nat) (handler : ExceptionTarget) :
    exec runtime p s (.caughtPrimitive op args writes handler) =
      match args.mapM (FullSsa.Operand.read s.frame.regs) with
      | none => .stuck
      | some values =>
        match op.eval runtime s.currentModule s.process values with
        | .malformed => .stuck
        | .values defs process events =>
          match FullSsa.bindResults s.frame.regs writes defs with
          | none => .stuck
          | some regs => .next events { s.advance.withRegs regs with process }
        | .failed exception process events =>
          (exceptionEdge runtime { s with process } handler.pc handler.handler exception).prepend events := rfl

theorem exec_caughtCall_eq (runtime : Runtime World) (p : Program) (s : State World)
    (call : FullSsa.Term) (handler : ExceptionTarget) :
    exec runtime p s (.caughtCall call handler) =
      if !s.frame.handlers.isEmpty then .stuck else
        match FullSsa.execTerm runtime p.tables
            { s with frame := { s.frame with handlers := [handler.handler] }, stack := [] } call with
        | .next events next =>
          .next events { next with frame := { next.frame with handlers := [] }, stack := next.stack ++ s.stack }
        | .done events value => .done events value
        | .blocked events suspended => .blocked events { suspended with stack := suspended.stack ++ s.stack }
        | .stuck => .stuck := rfl

def step (runtime : Runtime World) (p : Program) (s : State World) : TracedStep (State World) :=
  match p with
  | .reference old => FullSsa.step runtime old s
  | .extended _ blocks =>
    match (blocks s.currentModule)[s.frame.point.pc]? with
    | none => .stuck
    | some block => exec runtime p s block

theorem step_reference (runtime : Runtime World) (p : FullSsa.Program) (s : State World) :
    step runtime (.reference p) s = FullSsa.step runtime p s := rfl

private theorem exec_reference (runtime : Runtime World) (p : FullSsa.Program) (s : State World)
    (block : FullSsa.Block) : exec runtime (.reference p) s (.reference block) = FullSsa.exec runtime p s block := by
  cases block with
  | prim => rfl
  | ext body =>
    cases body with
    | nifStart => exact Program.finishTailCall_reference p s _ _
    | _ => rfl
  | control term =>
    cases term with
    | callImport m f args mode | callApply m f args mode =>
      cases mode <;> simp [exec, Program.tables, FullSsa.exec, Program.finishTailCall_reference]
    | callClosure fn args mode =>
      cases mode <;> simp [exec, Program.tables, FullSsa.exec, Program.finishTailCall_reference]
    | ret | retMany => simp [exec, Program.tables, FullSsa.exec, Program.returnInput_reference]
    | _ => rfl

theorem step_of_fetch (runtime : Runtime World) (p : Program) (s : State World) {block : Block}
    (fetched : p.fetch s.frame.point = some block) :
    step runtime p s = exec runtime p s block := by
  cases p with
  | reference code =>
    obtain ⟨original, atCode, equal⟩ := Option.map_eq_some_iff.mp fetched
    subst block
    rw [exec_reference]
    simp [step, FullSsa.step, State.currentModule, atCode]
  | extended tables blocks =>
    simp [step, State.currentModule, show (blocks s.frame.point.modAtom)[s.frame.point.pc]? = _ from fetched]

/-- Imports, dynamic application of an MFA, and calls through exported
closures reach the same export resolver after their distinct call event. -/
inductive ExportCallSite (regs : RegFile) (m f : Nat) (values : List FullVal) (mode : CallMode) :
    FullSsa.Term → Trace → Prop
  | imported (args : List FullSsa.Operand)
      (read : args.mapM (FullSsa.Operand.read regs) = some values) :
      ExportCallSite regs m f values mode (.callImport m f args mode) []
  | applied (modOp funOp : FullSsa.Operand) (args : List FullSsa.Operand)
      (readMod : modOp.read regs = some (.atom m))
      (readFun : funOp.read regs = some (.atom f))
      (read : args.mapM (FullSsa.Operand.read regs) = some values) :
      ExportCallSite regs m f values mode (.callApply modOp funOp args mode) [.evApply m f values]
  | closure (fn : FullSsa.Operand) (args : List FullSsa.Operand) (captures : List FullVal)
      (readFn : fn.read regs = some (.fn (.exported m f values.length) captures))
      (read : args.mapM (FullSsa.Operand.read regs) = some values) :
      ExportCallSite regs m f values mode (.callClosure fn args mode) [.evFunCall (.exported m f values.length) values]

abbrev TailExportSite (s : State World) (m f : Nat) (values : List FullVal) :=
  ExportCallSite s.frame.regs m f values .tail

theorem ExportCallSite.execute (runtime : Runtime World) (p : FullSsa.Program) {s : State World}
    {m f : Nat} {values : List FullVal} {mode : CallMode} {call : FullSsa.Term} {events : Trace}
    (site : ExportCallSite s.frame.regs m f values mode call events) :
    FullSsa.execTerm runtime p s call =
      (((invokeExport runtime p.exports p.funs (s.charge runtime 1).2 m f values mode).prepend events).prepend
        (s.charge runtime 1).1) := by
  cases site with
  | imported args read =>
    simp [FullSsa.execTerm, read, callExt, TracedStep.prepend]
    cases invokeExport runtime p.exports p.funs (s.charge runtime 1).2 m f values mode <;> rfl
  | applied modOp funOp args readMod readFun read =>
    simp [FullSsa.execTerm, readMod, readFun, read, apply]
  | closure fn args captures readFn read =>
    simp [FullSsa.execTerm, readFn, read, callFun]

theorem ExportCallSite.step_keep (runtime : Runtime World) (p : Program) {s : State World}
    {m f dst : Nat} {values : List FullVal} {call : FullSsa.Term} {events : Trace}
    (site : ExportCallSite s.frame.regs m f values (.keep dst) call events)
    (fetched : p.fetch s.frame.point = some (.reference (.control call))) :
    step runtime p s =
      (((invokeExport runtime p.tables.exports p.tables.funs (s.charge runtime 1).2 m f values (.keep dst)).prepend
        events).prepend (s.charge runtime 1).1) := by
  have run := site.execute runtime p.tables
  rw [step_of_fetch runtime p s fetched]
  cases site <;> exact run

/-- **The tail-return decision is the call's own resolution.** At an export call site,
`tailBuiltinReturns` resolves to the same `m:f(values)` on the same charged state
`(s.charge runtime 1).2` that the step hands to `invokeExport` (`ExportCallSite.execute`): it is
true exactly when that `invokeExport` takes its builtin path and `Runtime.callBif` returns. -/
theorem TailExportSite.tailBuiltinReturns (runtime : Runtime World) (p : Program) {s : State World}
    {m f : Nat} {values : List FullVal} {call : FullSsa.Term} {events : Trace}
    (site : TailExportSite s m f values call events) :
    p.tailBuiltinReturns runtime s call =
      builtinReturns runtime p.tables.exports (s.charge runtime 1).2 m f values := by
  cases site with
  | imported args read => simp [Program.tailBuiltinReturns, read]
  | applied modOp funOp args readMod readFun read =>
    simp [Program.tailBuiltinReturns, readMod, readFun, read]
  | closure fn args captures readFn read => simp [Program.tailBuiltinReturns, readFn, read]

/-- `builtinReturns` of a call that is not `erlang:apply/2,3` is true exactly on the builtin path
with a returned outcome. -/
theorem builtinReturns_eq_true {runtime : Runtime World} {exports : Exports} {next : State World}
    {m f : Nat} {values : List FullVal} (notApply : runtime.isApply m f values.length = false) :
    builtinReturns runtime exports next m f values = true ↔
      exports m f values.length = .builtin ∧
        ∃ value, (runtime.callBif next.process next.currentModule m f values).1 = .returned value := by
  rw [builtinReturns_of_not_apply notApply]
  unfold resolvedReturns
  constructor
  · intro h
    split at h
    · rename_i resolved
      split at h
      · rename_i value returned
        exact ⟨resolved, value, returned⟩
      · cases h
    · cases h
  · rintro ⟨resolved, value, returned⟩
    rw [resolved, returned]

theorem TailExportSite.step (runtime : Runtime World) (p : Program) {s : State World}
    {m f : Nat} {values : List FullVal} {call : FullSsa.Term} {events : Trace}
    (site : TailExportSite s m f values call events)
    (fetched : p.fetch s.frame.point = some (.reference (.control call))) :
    step runtime p s = p.finishTailCall s
      (builtinReturns runtime p.tables.exports (s.charge runtime 1).2 m f values)
      (((invokeExport runtime p.tables.exports p.tables.funs (s.charge runtime 1).2 m f values .tail).prepend events).prepend
        (s.charge runtime 1).1) := by
  have raw := ExportCallSite.execute runtime p.tables site
  have decided := site.tailBuiltinReturns runtime p
  rw [step_of_fetch runtime p s fetched]
  cases site <;> simp only [exec, raw, ← decided]

/-- Successful BIFs restore precisely the popped caller after writing its
result, with the original process update and all observable events. -/
theorem tail_builtin_return (runtime : Runtime World) (p : Program) {s : State World}
    {m f : Nat} {values : List FullVal} {call : FullSsa.Term} {events : Trace}
    {caller : Continuation} {rest : List Continuation} {regs : RegFile} {value : FullVal}
    {world : World} {bifTrace : Trace}
    (site : TailExportSite s m f values call events)
    (fetched : p.fetch s.frame.point = some (.reference (.control call)))
    (notApply : runtime.isApply m f values.length = false)
    (builtin : p.tables.exports m f values.length = .builtin)
    (saved : s.stack = caller :: rest)
    (returned : runtime.bifCall s.process s.currentModule m f values =
      (.returned value, world, bifTrace))
    (written : caller.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) [value] = some regs) :
    step runtime p s = .next ((s.charge runtime 1).1 ++ events ++ bifTrace)
      ⟨(p.returnCaller { caller with frame := { caller.frame with regs } }).frame,
        rest, { (s.charge runtime 1).2.process with world }⟩ := by
  let charged := (s.charge runtime 1).2
  have callResult : runtime.callBif charged.process charged.currentModule m f values =
      (.returned value, { charged.process with world }, bifTrace) :=
    Runtime.callBif_of_bifStep returned
  have decided : builtinReturns runtime p.tables.exports charged m f values = true :=
    (builtinReturns_eq_true notApply).mpr ⟨builtin, value, by rw [callResult]⟩
  rw [site.step runtime p fetched, decided, invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved,
    builtin]
  change p.finishTailCall s true (((_ : TracedStep (State World)).prepend events).prepend (s.charge runtime 1).1) = _
  rw [callResult]
  change p.finishTailCall s true ((((returnValue { charged with process := { charged.process with world } } value).prepend
    bifTrace).prepend events).prepend (s.charge runtime 1).1) = _
  have stack : charged.stack = caller :: rest := saved
  simp [returnValue, returnValues, stack, saved, written, TracedStep.prepend, Program.finishTailCall,
    List.append_assoc, charged]


theorem landing_step (runtime : Runtime World) (p : Program) (s : State World)
    {handler : Handler} {exc : Exception} {kind : HandlerKind} {writes : List Nat} {regs : RegFile}
    (atCode : p.fetch s.frame.point = some (.landing kind writes))
    (caught : s.frame.caught = some (handler, exc)) (kindEq : handler.kind = kind)
    (written : FullSsa.bindResults s.frame.regs writes (landingValues runtime kind exc) = some regs) :
    step runtime p s = .next [] { s.advance with frame := { s.advance.frame with regs, caught := none } } := by
  rw [step_of_fetch runtime p s atCode]
  simp [exec, caught, kindEq, written]

/-- Both program representations can fetch a primitive with its operands,
destination slots and failure continuation intact. -/
inductive PrimitiveBlock : Primitive → List FullSsa.Operand → List Nat → Option Nat → Block → Prop
  | reference (op : Spec.Prim) (args : List FullSsa.Operand) (writes : List Nat) (failure : Option Nat) :
      PrimitiveBlock (.reference op) args writes failure (.reference (.prim ⟨op, args, writes, failure⟩))
  | extended (op : Primitive) (args : List FullSsa.Operand) (writes : List Nat) (failure : Option Nat) :
      PrimitiveBlock op args writes failure (.primitive op args writes failure)

/-- A missing operand prevents primitive evaluation before either the
ordinary failure continuation or an installed exception edge can run. -/
theorem primitive_unbound_step {runtime : Runtime World} {program : Program} {t : State World}
    {args : List FullSsa.Operand} {op : Primitive} {writes : List Nat} {body : Block}
    (fetched : program.fetch t.frame.point = some body)
    (shape : (∃ failure, PrimitiveBlock op args writes failure body) ∨
      ∃ handler, body = .caughtPrimitive op args writes handler)
    (missing : args.mapM (FullSsa.Operand.read t.frame.regs) = none) :
    step runtime program t = .stuck := by
  rw [step_of_fetch runtime program t fetched]
  rcases shape with ⟨failure, shape⟩ | ⟨handler, rfl⟩
  · cases shape <;> simp only [exec, execPrimitive, FullSsa.exec, FullSsa.execPrim, missing]
  · simp only [exec, execPrimitive, missing]

theorem primitive_malformed_step {runtime : Runtime World} {program : Program} {t : State World}
    {args : List FullSsa.Operand} {op : Primitive} {writes : List Nat} {body : Block}
    {failure : Option Nat} {values : List FullVal}
    (fetched : program.fetch t.frame.point = some body)
    (shape : PrimitiveBlock op args writes failure body)
    (read : args.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (invalid : op.eval runtime t.currentModule t.process values = .malformed) :
    step runtime program t = .stuck := by
  rw [step_of_fetch runtime program t fetched]
  cases shape with
  | reference =>
    simp only [Primitive.eval] at invalid
    simp only [exec, FullSsa.exec, FullSsa.execPrim, read, invalid]
  | extended => simp only [exec, execPrimitive, read, invalid]

theorem caught_primitive_malformed {runtime : Runtime World} {program : Program} {t : State World}
    {args : List FullSsa.Operand} {op : Primitive} {writes : List Nat}
    {handler : ExceptionTarget} {values : List FullVal}
    (fetched : program.fetch t.frame.point = some (.caughtPrimitive op args writes handler))
    (read : args.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (invalid : op.eval runtime t.currentModule t.process values = .malformed) :
    step runtime program t = .stuck := by
  rw [step_of_fetch runtime program t fetched]
  simp only [exec, execPrimitive, read, invalid]

theorem primitive_success_step {runtime : Runtime World} {program : Program} {t : State World}
    {args : List FullSsa.Operand} {values : List FullVal} {op : Primitive}
    {writes : List Nat} {result : List FullVal} {regs : RegFile} {body : Block}
    (fetched : program.fetch t.frame.point = some body)
    (shape : PrimitiveBlock op args writes none body)
    (read : args.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (evaluated : op.eval runtime t.currentModule t.process values = .values result t.process [])
    (bound : FullSsa.bindResults t.frame.regs writes result = some regs) :
    step runtime program t = .next [] (t.advance.withRegs regs) := by
  rw [step_of_fetch runtime program t fetched]
  cases shape with
  | reference =>
    simp only [Primitive.eval] at evaluated
    simp [exec, FullSsa.exec, FullSsa.execPrim, read, evaluated, bound]
  | extended =>
    simp [exec, execPrimitive, read, evaluated, bound]
    rfl

theorem caught_primitive_success_step {runtime : Runtime World} {program : Program} {t : State World}
    {args : List FullSsa.Operand} {values : List FullVal} {op : Primitive}
    {writes : List Nat} {result : List FullVal} {regs : RegFile} {edge : ExceptionTarget}
    (fetched : program.fetch t.frame.point = some (.caughtPrimitive op args writes edge))
    (read : args.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (evaluated : op.eval runtime t.currentModule t.process values = .values result t.process [])
    (bound : FullSsa.bindResults t.frame.regs writes result = some regs) :
    step runtime program t = .next [] (t.advance.withRegs regs) := by
  rw [step_of_fetch runtime program t fetched]
  simp [exec, execPrimitive, read, evaluated, bound]
  rfl

/-- An immediate failure of a caught call enters its annotated local edge
without changing the saved stack. This includes bad operands and undef. -/
theorem caught_call_fault {runtime : Runtime World} {p : Program} {s : State World}
    {call : FullSsa.Term} {edge : ExceptionTarget} {exc : Exception} {events : Trace}
    (fetched : p.fetch s.frame.point = some (.caughtCall call edge)) (clear : s.frame.handlers = [])
    (raw : ∀ u : State World, u.frame.regs = s.frame.regs →
      FullSsa.execTerm runtime p.tables u call =
        ((u.charge runtime 1).2.raise exc).prepend ((u.charge runtime 1).1 ++ events)) :
    step runtime p s =
      (exceptionEdge runtime (s.charge runtime 1).2 edge.pc edge.handler exc).prepend
        ((s.charge runtime 1).1 ++ events) := by
  rw [step_of_fetch runtime p s fetched]
  simp only [exec, execCaughtCall, clear, List.isEmpty_nil, Bool.not_true]
  rw [raw (installCallHandler s edge) rfl, State.raise, unwind.eq_def]
  simp [installCallHandler, finishCaughtCall, exceptionEdge, ExceptionTarget.handler, TracedStep.prepend, State.atPc, State.charge, clear]

/-- `caught_call_fault` for a call that raises after unwrapping `erlang:apply/2,3`
(`APPLY-VIA-CALLFUN`): the raise happens on the state charged again by the unwrapped levels. -/
theorem caught_call_unwrapped_fault {runtime : Runtime World} {p : Program} {s : State World}
    {call : FullSsa.Term} {edge : ExceptionTarget} {exc : Exception} {events evs : Trace} {cost : Nat}
    (fetched : p.fetch s.frame.point = some (.caughtCall call edge)) (clear : s.frame.handlers = [])
    (raw : ∀ u : State World, u.frame.regs = s.frame.regs →
      FullSsa.execTerm runtime p.tables u call =
        ((((u.charge runtime 1).2.charge runtime cost).2.raise exc).prepend
          ((u.charge runtime 1).1 ++ (events ++ (((u.charge runtime 1).2.charge runtime cost).1 ++ evs))))) :
    step runtime p s =
      (exceptionEdge runtime ((s.charge runtime 1).2.charge runtime cost).2 edge.pc edge.handler exc).prepend
        ((s.charge runtime 1).1 ++ (events ++ (((s.charge runtime 1).2.charge runtime cost).1 ++ evs))) := by
  rw [step_of_fetch runtime p s fetched]
  simp only [exec, execCaughtCall, clear, List.isEmpty_nil, Bool.not_true]
  rw [raw (installCallHandler s edge) rfl, State.raise, unwind.eq_def]
  simp [installCallHandler, finishCaughtCall, exceptionEdge, ExceptionTarget.handler, TracedStep.prepend, State.atPc, State.charge, clear]

theorem caught_primitive_step (runtime : Runtime World) (p : Program) (s : State World)
    {op : Primitive} {args : List FullSsa.Operand} {writes : List Nat} {handler : ExceptionTarget}
    {values : List FullVal} {exc : Exception} {process : Process World} {events : Trace}
    (fetched : p.fetch s.frame.point = some (.caughtPrimitive op args writes handler))
    (read : args.mapM (FullSsa.Operand.read s.frame.regs) = some values)
    (eval : op.eval runtime s.currentModule s.process values = .failed exc process events) :
    step runtime p s =
      (exceptionEdge runtime { s with process } handler.pc handler.handler exc).prepend events := by
  rw [step_of_fetch runtime p s fetched]
  simp [exec, execPrimitive, read, eval]

theorem unhandled_primitive_step (runtime : Runtime World) (p : Program) (s : State World)
    {op : Primitive} {args : List FullSsa.Operand} {writes : List Nat} {body : Block}
    {values : List FullVal} {exc : Exception} {process : Process World} {events : Trace}
    (fetched : p.fetch s.frame.point = some body) (unhandled : PrimitiveBlock op args writes none body)
    (read : args.mapM (FullSsa.Operand.read s.frame.regs) = some values)
    (eval : op.eval runtime s.currentModule s.process values = .failed exc process events) :
    step runtime p s = (({ s with process } : State World).raise exc).prepend events := by
  rw [step_of_fetch runtime p s fetched]
  cases unhandled with
  | reference =>
    change Spec.Prim.eval runtime s.currentModule s.process _ _ = _ at eval
    simp [exec, FullSsa.exec, FullSsa.execPrim, read, eval]
  | extended => simp [exec, execPrimitive, read, eval]

theorem ordinary_failure_step (runtime : Runtime World) (p : Program) (s : State World)
    {op : Primitive} {args : List FullSsa.Operand} {writes : List Nat} {exit : Nat} {body : Block}
    {values : List FullVal} {exc : Exception} {process : Process World} {events : Trace}
    (fetched : p.fetch s.frame.point = some body) (ordinary : PrimitiveBlock op args writes (some exit) body)
    (read : args.mapM (FullSsa.Operand.read s.frame.regs) = some values)
    (eval : op.eval runtime s.currentModule s.process values = .failed exc process events) :
    step runtime p s = (jump runtime { s with process } exit).prepend events := by
  rw [step_of_fetch runtime p s fetched]
  cases ordinary with
  | reference =>
    change Spec.Prim.eval runtime s.currentModule s.process _ _ = _ at eval
    simp [exec, FullSsa.exec, FullSsa.execPrim, read, eval]
  | extended => simp [exec, execPrimitive, read, eval]

/-- The saved continuation carries the edge of the suspended call and its
original return destinations. -/
def protectedContinuation (s : State World) (edge : ExceptionTarget)
    (dst : Nat) (workerDsts : Option (List Nat)) : Continuation :=
  ⟨{ s.advance.frame with handlers := [edge.handler] }, dst, workerDsts, none⟩

theorem caught_direct_entry (runtime : Runtime World) (p : Program) (s : State World)
    {pc : Nat} {args : List FullSsa.Operand} {dsts : List Nat} {edge : ExceptionTarget}
    {values : List FullVal}
    (fetched : p.fetch s.frame.point = some (.caughtCall (.callDirect pc args (.keepMany dsts)) edge))
    (plain : s.frame.handlers = [])
    (read : args.mapM (FullSsa.Operand.read s.frame.regs) = some values) :
    step runtime p s = .next (s.charge runtime 1).1
      ⟨⟨⟨s.currentModule, pc⟩, fun slot => values[slot]?, [], none⟩,
        protectedContinuation s edge 0 (some dsts) :: s.stack, (s.charge runtime 1).2.process⟩ := by
  rw [step_of_fetch runtime p s fetched]
  simp [exec, execCaughtCall, finishCaughtCall, installCallHandler, plain, FullSsa.execTerm, read, callLocal, enterCall, State.charge,
    State.currentModule, State.advance, State.atPc, TracedStep.prepend, protectedContinuation]

private theorem caught_export_execute (runtime : Runtime World) (p : Program) (s : State World)
    {m f dst : Nat} {values : List FullVal} {call : FullSsa.Term} {events : Trace} {edge : ExceptionTarget}
    (site : ExportCallSite s.frame.regs m f values (.keep dst) call events)
    (fetched : p.fetch s.frame.point = some (.caughtCall call edge)) (clear : s.frame.handlers = []) :
    let localCall := installCallHandler s edge
    step runtime p s = finishCaughtCall s
      (((invokeExport runtime p.tables.exports p.tables.funs (localCall.charge runtime 1).2 m f values (.keep dst)).prepend events).prepend
        (s.charge runtime 1).1) := by
  rw [step_of_fetch runtime p s fetched]
  have localSite : ExportCallSite (installCallHandler s edge).frame.regs m f values (.keep dst) call events := site
  have run := ExportCallSite.execute runtime p.tables localSite
  simp only [exec, execCaughtCall, clear, List.isEmpty_nil, Bool.not_true, run]
  rfl

theorem caught_export_entry (runtime : Runtime World) (p : Program) (s : State World)
    {m f pc dst : Nat} {values : List FullVal} {call : FullSsa.Term} {events : Trace} {edge : ExceptionTarget}
    (site : ExportCallSite s.frame.regs m f values (.keep dst) call events)
    (fetched : p.fetch s.frame.point = some (.caughtCall call edge)) (clear : s.frame.handlers = [])
    (notApply : runtime.isApply m f values.length = false)
    (resolved : p.tables.exports m f values.length = .function pc) :
    step runtime p s = .next ((s.charge runtime 1).1 ++ events)
      ⟨⟨⟨m, pc⟩, fun slot => values[slot]?, [], none⟩,
        protectedContinuation s edge dst none :: s.stack, (s.charge runtime 1).2.process⟩ := by
  rw [caught_export_execute runtime p s site fetched clear]
  simp [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, resolved, finishCaughtCall,
    installCallHandler, enterCall, protectedContinuation,
    State.charge, State.advance, State.atPc, TracedStep.prepend]

/-- The local closure uses its actual linked lambda entry and appends the
captured environment to the explicit arguments. -/
theorem caught_local_closure_entry (runtime : Runtime World) (p : Program) (s : State World)
    {m index pc dst : Nat} {fn : FullSsa.Operand} {args : List FullSsa.Operand} {edge : ExceptionTarget}
    {values captures : List FullVal}
    (fetched : p.fetch s.frame.point = some (.caughtCall (.callClosure fn args (.keep dst)) edge))
    (clear : s.frame.handlers = [])
    (readFn : fn.read s.frame.regs = some (.fn (.local m index values.length) captures))
    (read : args.mapM (FullSsa.Operand.read s.frame.regs) = some values)
    (linked : p.tables.funs m index = some ⟨pc, ⟨values.length, captures.length⟩⟩) :
    step runtime p s = .next ((s.charge runtime 1).1 ++ [.evFunCall (.local m index values.length) values])
      ⟨⟨⟨m, pc⟩, fun slot => (values ++ captures)[slot]?, [], none⟩,
        protectedContinuation s edge dst none :: s.stack, (s.charge runtime 1).2.process⟩ := by
  rw [step_of_fetch runtime p s fetched]
  simp only [exec, execCaughtCall, clear, List.isEmpty_nil, Bool.not_true, FullSsa.execTerm]
  have localFn : fn.read (installCallHandler s edge).frame.regs = _ := readFn
  have localArgs : args.mapM (FullSsa.Operand.read (installCallHandler s edge).frame.regs) = _ := read
  rw [localFn, localArgs]
  simp [callFun, linked, finishCaughtCall, installCallHandler, enterCall, protectedContinuation,
    State.charge, State.advance, State.atPc, TracedStep.prepend]

/-- A protected synchronous export call returns or enters its local exception
edge after the charge, call-kind event and BIF event, without creating a
saved continuation. -/
theorem caught_export_builtin (runtime : Runtime World) (p : Program) (s : State World)
    {m f dst : Nat} {values : List FullVal} {call : FullSsa.Term} {events : Trace} {edge : ExceptionTarget}
    {outcome : BifOutcome} {process : Process World} {bifTrace : Trace}
    (site : ExportCallSite s.frame.regs m f values (.keep dst) call events)
    (fetched : p.fetch s.frame.point = some (.caughtCall call edge)) (clear : s.frame.handlers = [])
    (notApply : runtime.isApply m f values.length = false)
    (resolved : p.tables.exports m f values.length = .builtin)
    (called : runtime.callBif (s.charge runtime 1).2.process s.currentModule m f values =
      (outcome, process, bifTrace)) :
    let trace := (s.charge runtime 1).1 ++ events ++ bifTrace
    step runtime p s = match outcome with
      | .returned value => .next trace { s.advance.withRegs (s.frame.regs.write dst value) with process }
      | .raised exc => (exceptionEdge runtime { s with process } edge.pc edge.handler exc).prepend trace := by
  dsimp only
  rw [caught_export_execute runtime p s site fetched clear]
  let localCall := installCallHandler s edge
  let charged := (localCall.charge runtime 1).2
  have same : runtime.callBif charged.process charged.currentModule m f values =
      (outcome, process, bifTrace) := called
  change finishCaughtCall s ((((invokeExport runtime p.tables.exports p.tables.funs charged m f values (.keep dst)).prepend
    events).prepend (s.charge runtime 1).1)) = _
  rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, resolved, same]
  cases outcome with
  | returned value =>
    let written := ({ charged with process } : State World).advance.withRegs (s.frame.regs.write dst value)
    change finishCaughtCall s ((((TracedStep.next [] written).prepend bifTrace).prepend events).prepend
      (s.charge runtime 1).1) = _
    simp [finishCaughtCall, installCallHandler, charged, localCall, written, State.charge, State.advance,
      State.atPc, State.withRegs, TracedStep.prepend, clear, List.append_assoc]
  | raised exception =>
    have landed : ({ charged with process } : State World).raise exception = .next []
        ⟨{ (s.atPc edge.pc).frame with handlers := [], caught := some (edge.handler, exception) }, [], process⟩ := by
      rw [State.raise, unwind.eq_def]
      rfl
    change finishCaughtCall s ((((({ charged with process } : State World).raise exception).prepend
      bifTrace).prepend events).prepend (s.charge runtime 1).1) = _
    rw [landed]
    simp [finishCaughtCall, exceptionEdge, State.atPc, TracedStep.prepend, clear, List.append_assoc]

theorem caught_import_entry (runtime : Runtime World) (p : Program) (s : State World)
    {modAtom funAtom pc dst : Nat} {args : List FullSsa.Operand} {edge : ExceptionTarget}
    {values : List FullVal}
    (fetched : p.fetch s.frame.point = some (.caughtCall (.callImport modAtom funAtom args (.keep dst)) edge))
    (plain : s.frame.handlers = [])
    (read : args.mapM (FullSsa.Operand.read s.frame.regs) = some values)
    (notApply : runtime.isApply modAtom funAtom values.length = false)
    (resolved : p.tables.exports modAtom funAtom values.length = .function pc) :
    step runtime p s = .next (s.charge runtime 1).1
      ⟨⟨⟨modAtom, pc⟩, fun slot => values[slot]?, [], none⟩,
        protectedContinuation s edge dst none :: s.stack, (s.charge runtime 1).2.process⟩ := by
  simpa only [List.append_nil] using caught_export_entry runtime p s
    (.imported args read) fetched plain notApply resolved

theorem caught_import_raised (runtime : Runtime World) (p : Program) (s : State World)
    {args : List FullSsa.Operand} {handler : ExceptionTarget} {m n dst : Nat}
    {values : List FullVal} {exc : Exception} {process : Process World} {bifTrace : Trace}
    (fetched : p.fetch s.frame.point = some (.caughtCall (.callImport m n args (.keep dst)) handler))
    (plain : s.frame.handlers = [])
    (read : args.mapM (FullSsa.Operand.read s.frame.regs) = some values)
    (notApply : runtime.isApply m n values.length = false)
    (imported : p.tables.exports m n values.length = .builtin)
    (outcome : runtime.callBif (s.charge runtime 1).2.process s.currentModule m n values =
      (.raised exc, process, bifTrace)) :
    step runtime p s =
      (exceptionEdge runtime { s with process } handler.pc handler.handler exc).prepend
        ((s.charge runtime 1).1 ++ bifTrace) := by
  simpa only [List.append_nil] using caught_export_builtin runtime p s
    (.imported args read) fetched plain notApply imported outcome

theorem returnCaller_protected (p : Program) (s : State World) {call : FullSsa.Term}
    {edge : ExceptionTarget} (dst : Nat) (workerDsts : Option (List Nat))
    (fetched : p.fetch s.frame.point = some (.caughtCall call edge))
    (plain : s.frame.handlers = []) :
    p.returnCaller (protectedContinuation s edge dst workerDsts) =
      ⟨s.advance.frame, dst, workerDsts, none⟩ := by
  unfold Program.returnCaller
  change (match p.fetch s.frame.point with
    | some (.caughtCall _ registered) =>
      if edge.handler.slot = registered.handler.slot ∧ edge.handler.target = registered.pc ∧
          edge.handler.kind = registered.kind then
        (⟨{ s.advance.frame with handlers := [] }, dst, workerDsts, none⟩ : Continuation)
      else protectedContinuation s edge dst workerDsts
    | _ => protectedContinuation s edge dst workerDsts) = _
  rw [fetched]
  simp [ExceptionTarget.handler, State.advance, State.atPc, plain]

theorem caught_call_normal_return (runtime : Runtime World) (p : Program) (caller callee : State World)
    {call : FullSsa.Term} {edge : ExceptionTarget} {dst : Nat} {workerDsts : Option (List Nat)}
    {term : FullSsa.Term} {operands : List FullSsa.Operand}
    {values : List FullVal} {regs : RegFile}
    (atCall : p.fetch caller.frame.point = some (.caughtCall call edge))
    (atReturn : p.fetch callee.frame.point = some (.reference (.control term)))
    (returnShape : term = .retMany operands ∨ ∃ operand, term = .ret operand ∧ operands = [operand])
    (plain : caller.frame.handlers = [])
    (saved : callee.stack = protectedContinuation caller edge dst workerDsts :: caller.stack)
    (read : operands.mapM (FullSsa.Operand.read callee.frame.regs) = some values)
    (written : caller.frame.regs.writeMany (workerDsts.getD [dst]) values = some regs) :
    step runtime p callee = .next [] ⟨{ caller.advance.frame with regs }, caller.stack, callee.process⟩ := by
  rw [step_of_fetch runtime p callee atReturn]
  have cleared : p.returnInput callee =
      { callee with stack := ⟨caller.advance.frame, dst, workerDsts, none⟩ :: caller.stack } := by
    simp only [Program.returnInput, saved, returnCaller_protected p caller dst workerDsts atCall plain]
  rcases returnShape with rfl | ⟨operand, rfl, rfl⟩
  · simp [exec, cleared, FullSsa.execTerm, read, returnValues, State.advance, State.atPc, written]
  · cases reads : operand.read callee.frame.regs with
    | none => simp [reads] at read
    | some value =>
      have equal : [value] = values := by simpa [reads] using read
      subst values
      simp [exec, cleared, FullSsa.execTerm, reads, returnValue, returnValues, State.advance, State.atPc, written]

def handlerLanding (frame : Frame) (handler : Handler) (handlers : List Handler)
    (exc : Exception) : Frame :=
  { frame with point := { frame.point with pc := handler.target }, handlers, caught := some (handler, exc) }

/-- Each skipped frame has no handler. Enter the first saved handler with
the original caller's registers and the suffix below that caller. -/
theorem unwind_to_saved_handler (process : Process World) (exc : Exception)
    (active : Frame) (skipped rest : List Continuation) (caller : Continuation)
    (handler : Handler) (handlers : List Handler)
    (clear : active.handlers = []) (skippedClear : ∀ prior ∈ skipped, prior.frame.handlers = [])
    (skippedPlain : ∀ prior ∈ skipped, prior.callHandler = none) (callerPlain : caller.callHandler = none)
    (registered : caller.frame.handlers = handler :: handlers) :
    unwind process exc active (skipped ++ caller :: rest) =
      .next [] ⟨handlerLanding caller.frame handler handlers exc, rest, process⟩ := by
  induction skipped generalizing active with
  | nil =>
    rw [List.nil_append, unwind.eq_def]
    dsimp only
    rw [clear]
    dsimp only
    rw [callerPlain]
    change unwind process exc caller.frame rest = _
    rw [unwind.eq_def]
    dsimp only
    rw [registered]
    rfl
  | cons prior rest ih =>
    rw [List.cons_append, unwind.eq_def]
    dsimp only
    rw [clear]
    dsimp only
    rw [skippedPlain prior (by simp)]
    exact ih prior.frame (skippedClear prior (by simp)) (fun c hc => skippedClear c (by simp [hc]))
      (fun c hc => skippedPlain c (by simp [hc]))

theorem unwind_next_silent {process : Process World} {exception : Exception}
    {frame : Frame} {stack : List Continuation} {events : Trace} {after : State World}
    (run : unwind process exception frame stack = .next events after) : events = [] :=
  (BeamcProofs.Spec.FullSsa.Steps.unwind_next run).1

theorem raise_to_saved_handler (s : State World) (exc : Exception)
    (skipped rest : List Continuation) (caller : Continuation)
    (handler : Handler) (handlers : List Handler)
    (clear : s.frame.handlers = []) (skippedClear : ∀ prior ∈ skipped, prior.frame.handlers = [])
    (skippedPlain : ∀ prior ∈ skipped, prior.callHandler = none) (callerPlain : caller.callHandler = none)
    (registered : caller.frame.handlers = handler :: handlers) (saved : s.stack = skipped ++ caller :: rest) :
    s.raise exc = .next [] ⟨handlerLanding caller.frame handler handlers exc, rest, s.process⟩ := by
  simpa only [State.raise, saved] using
    unwind_to_saved_handler s.process exc s.frame skipped rest caller handler handlers clear skippedClear
      skippedPlain callerPlain registered

private theorem unwind_to_protected (caller : State World) (process : Process World) (exc : Exception)
    (edge : ExceptionTarget) (dst : Nat) (workerDsts : Option (List Nat))
    (skipped : List Continuation) (active : Frame) (clear : active.handlers = [])
    (skippedClear : ∀ prior ∈ skipped, prior.frame.handlers = [])
    (skippedPlain : ∀ prior ∈ skipped, prior.callHandler = none) :
    unwind process exc active
      (skipped ++ protectedContinuation caller edge dst workerDsts :: caller.stack) =
      .next [] ⟨{ caller.frame with
                  point := ⟨caller.currentModule, edge.pc⟩
                  handlers := []
                  caught := some (edge.handler, exc) }, caller.stack, process⟩ :=
  unwind_to_saved_handler process exc active skipped caller.stack
    (protectedContinuation caller edge dst workerDsts) edge.handler [] clear skippedClear skippedPlain rfl rfl

/-- A raise can cross any number of handler-free frames. The saved call
site supplies the landing point and original caller registers. -/
theorem raise_to_protected (caller callee : State World) (exc : Exception)
    (edge : ExceptionTarget) (dst : Nat) (workerDsts : Option (List Nat))
    (skipped : List Continuation) (clear : callee.frame.handlers = [])
    (skippedClear : ∀ prior ∈ skipped, prior.frame.handlers = [])
    (skippedPlain : ∀ prior ∈ skipped, prior.callHandler = none)
    (saved : callee.stack = skipped ++ protectedContinuation caller edge dst workerDsts :: caller.stack) :
    callee.raise exc = .next []
      ⟨{ caller.frame with
          point := ⟨caller.currentModule, edge.pc⟩
          handlers := []
          caught := some (edge.handler, exc) }, caller.stack, callee.process⟩ := by
  simpa only [State.raise, saved] using
    unwind_to_protected caller callee.process exc edge dst workerDsts skipped callee.frame clear skippedClear
      skippedPlain

/-- The same three tail calls propagate a BIF fault with the original saved
handler present. The returned-BIF test does not intercept that landing. -/
theorem tail_builtin_raise_to_protected (runtime : Runtime World) (p : Program)
    (caller callee : State World) (edge : ExceptionTarget) (dst : Nat) (workerDsts : Option (List Nat))
    {m f : Nat} {values : List FullVal} {call : FullSsa.Term} {events : Trace}
    {exception : Exception} {world : World} {skipped : List Continuation} {bifTrace : Trace}
    (site : TailExportSite callee m f values call events)
    (fetched : p.fetch callee.frame.point = some (.reference (.control call)))
    (notApply : runtime.isApply m f values.length = false)
    (builtin : p.tables.exports m f values.length = .builtin)
    (raised : runtime.bifCall callee.process callee.currentModule m f values =
      (.raised exception, world, bifTrace))
    (clear : callee.frame.handlers = [])
    (skippedClear : ∀ prior ∈ skipped, prior.frame.handlers = [])
    (skippedPlain : ∀ prior ∈ skipped, prior.callHandler = none)
    (saved : callee.stack = skipped ++ protectedContinuation caller edge dst workerDsts :: caller.stack) :
    let charged := callee.charge runtime 1
    step runtime p callee = .next (charged.1 ++ events ++ bifTrace)
      ⟨handlerLanding caller.frame edge.handler [] exception, caller.stack,
        { charged.2.process with world }⟩ := by
  let charged := (callee.charge runtime 1).2
  let raisedState := { charged with process := { charged.process with world } }
  have callResult : runtime.callBif charged.process charged.currentModule m f values =
      (.raised exception, raisedState.process, bifTrace) :=
    Runtime.callBif_of_bifStep raised
  have decided : builtinReturns runtime p.tables.exports charged m f values = false := by
    simp [builtinReturns, resolvedReturns, notApply, builtin, callResult]
  rw [site.step runtime p fetched, decided, Program.finishTailCall_false,
    invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, builtin]
  change (((_ : TracedStep (State World)).prepend events).prepend
    (callee.charge runtime 1).1) = _
  rw [callResult]
  change ((((raisedState.raise exception).prepend
    bifTrace).prepend events).prepend (callee.charge runtime 1).1) = _
  rw [raise_to_protected caller raisedState exception edge dst workerDsts skipped clear skippedClear skippedPlain saved]
  cases frames : callee.stack with
  | nil =>
    simp [TracedStep.prepend, frames, handlerLanding, ExceptionTarget.handler,
      State.currentModule, List.append_assoc, raisedState, charged]
  | cons head rest =>
    simp [TracedStep.prepend, frames, handlerLanding, ExceptionTarget.handler,
      State.currentModule, List.append_assoc, raisedState, charged]

/-- A fault in the original tail-call step keeps the saved handler intact.
These cases have only a charge and, where applicable, a call-kind event. -/
inductive TailCallFault (runtime : Runtime World) (p : Program) (s : State World) :
    FullSsa.Term → Exception → Trace → Prop
  | missing {m f : Nat} {values : List FullVal} {term : FullSsa.Term} {events : Trace} :
      TailExportSite s m f values term events → runtime.isApply m f values.length = false →
      p.tables.exports m f values.length = .undefined →
      TailCallFault runtime p s term ⟨.error, .atom atomUndef, .nil⟩ events
  | badApply (modOp funOp : FullSsa.Operand) (args : List FullSsa.Operand)
      (m f : FullVal) (values : List FullVal) :
      modOp.read s.frame.regs = some m → funOp.read s.frame.regs = some f →
      args.mapM (FullSsa.Operand.read s.frame.regs) = some values →
      (∀ a b, (m, f) ≠ (.atom a, .atom b)) →
      TailCallFault runtime p s (.callApply modOp funOp args .tail) badarg []
  | badClosure (fn : FullSsa.Operand) (args : List FullSsa.Operand)
      (value : FullVal) (values : List FullVal) :
      fn.read s.frame.regs = some value →
      args.mapM (FullSsa.Operand.read s.frame.regs) = some values →
      (∀ target env, value ≠ .fn target env) →
      TailCallFault runtime p s (.callClosure fn args .tail) ⟨.error, .tuple [.atom atomBadfun, value], .nil⟩ []
  | badArity (fn : FullSsa.Operand) (args : List FullSsa.Operand)
      (target : FunRef) (captures values : List FullVal) :
      fn.read s.frame.regs = some (.fn target captures) →
      args.mapM (FullSsa.Operand.read s.frame.regs) = some values →
      (match target with
        | .local _ _ arity | .exported _ _ arity => values.length ≠ arity
        | .legacy _ => False) →
      TailCallFault runtime p s (.callClosure fn args .tail)
        ⟨.error, .tuple [.atom atomBadarity, .tuple [.fn target captures, values.foldr FullVal.cons .nil]], .nil⟩
        [.evFunCall target values]

private theorem prepend_empty (step : TracedStep (State World)) : step.prepend [] = step := by
  cases step <;> rfl

/-- A faulting tail call does not return from a builtin. -/
theorem TailCallFault.not_returns {runtime : Runtime World} {p : Program} {s : State World}
    {term : FullSsa.Term} {exc : Exception} {events : Trace}
    (fault : TailCallFault runtime p s term exc events) : p.tailBuiltinReturns runtime s term = false := by
  cases fault with
  | missing site notApply missing =>
    rw [site.tailBuiltinReturns runtime p]
    simp [builtinReturns, resolvedReturns, notApply, missing]
  | badApply modOp funOp args m f values readMod readFun read invalid =>
    simp only [Program.tailBuiltinReturns, readMod, readFun, read]
    cases m <;> cases f <;> first | exact (invalid _ _ rfl).elim | rfl
  | badClosure fn args value values readFn read notFn =>
    simp only [Program.tailBuiltinReturns, readFn, read]
    cases value <;> first | exact (notFn _ _ rfl).elim | rfl
  | badArity fn args target captures values readFn read mismatch =>
    simp only [Program.tailBuiltinReturns, readFn, read]
    cases target with
    | «local» => rfl
    | legacy => rfl
    | exported m f arity =>
      change values.length ≠ arity at mismatch
      simp [mismatch]

private theorem TailCallFault.raw {runtime : Runtime World} {p : Program} {s : State World}
    {term : FullSsa.Term} {exc : Exception} {events : Trace}
    (fault : TailCallFault runtime p s term exc events) (fetched : p.fetch s.frame.point = some (.reference (.control term))) :
    step runtime p s =
      ((((s.charge runtime 1).2.raise exc).prepend events).prepend (s.charge runtime 1).1) := by
  have quiet := fault.not_returns
  cases fault with
  | missing site notApply missing =>
    rw [site.step runtime p fetched, ← site.tailBuiltinReturns runtime p, quiet,
      Program.finishTailCall_false]
    simp [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, missing]
  | badApply modOp funOp args m f values readMod readFun read invalid =>
    rw [step_of_fetch runtime p s fetched]
    simp only [exec, quiet, Program.finishTailCall_false, FullSsa.execTerm, readMod, readFun, read,
      apply, prepend_empty]
    cases m <;> try rfl
    cases f <;> try rfl
    exact (invalid _ _ rfl).elim
  | badClosure fn args value values readFn read _ =>
    rw [step_of_fetch runtime p s fetched]
    simp only [exec, quiet, Program.finishTailCall_false, FullSsa.execTerm, readFn, read, callFun,
      prepend_empty]
  | badArity fn args target captures values readFn read mismatch =>
    rw [step_of_fetch runtime p s fetched]
    simp only [exec, quiet, Program.finishTailCall_false]
    cases target with
    | «local» m i arity =>
      change values.length ≠ arity at mismatch
      simp [FullSsa.execTerm, readFn, read, callFun, mismatch]
    | exported m f arity =>
      change values.length ≠ arity at mismatch
      simp [FullSsa.execTerm, readFn, read, callFun, mismatch]
    | legacy => exact False.elim mismatch

/-- Unprotected imported, apply and closure faults reach the first saved
handler with the original events and caller registers. -/
theorem tail_fault_to_protected (runtime : Runtime World) (p : Program)
    (caller callee : State World) (edge : ExceptionTarget) (dst : Nat) (workerDsts : Option (List Nat))
    {term : FullSsa.Term} {exc : Exception} {events : Trace} {skipped : List Continuation}
    (fault : TailCallFault runtime p callee term exc events)
    (fetched : p.fetch callee.frame.point = some (.reference (.control term)))
    (clear : callee.frame.handlers = [])
    (skippedClear : ∀ prior ∈ skipped, prior.frame.handlers = [])
    (skippedPlain : ∀ prior ∈ skipped, prior.callHandler = none)
    (saved : callee.stack = skipped ++ protectedContinuation caller edge dst workerDsts :: caller.stack) :
    step runtime p callee = .next ((callee.charge runtime 1).1 ++ events)
      ⟨handlerLanding caller.frame edge.handler [] exc, caller.stack, (callee.charge runtime 1).2.process⟩ := by
  have ran := fault.raw fetched
  have raised := raise_to_protected caller (callee.charge runtime 1).2 exc edge dst workerDsts skipped
    clear skippedClear skippedPlain saved
  rw [ran, raised]
  simp only [TracedStep.prepend, List.append_nil, handlerLanding, State.currentModule,
    ExceptionTarget.handler]

theorem throw_exception_step (runtime : Runtime World) (p : Program) (s : State World)
    {cls : ExcClass} {reason trace : FullSsa.Operand} {value stacktrace : FullVal}
    (fetched : p.fetch s.frame.point = some (.reference (.control (.throwException cls reason trace))))
    (readReason : reason.read s.frame.regs = some value)
    (readTrace : trace.read s.frame.regs = some stacktrace) :
    step runtime p s = s.raise ⟨cls, value, stacktrace⟩ := by
  rw [step_of_fetch runtime p s fetched]
  simp [exec, FullSsa.exec, FullSsa.execTerm, readReason, readTrace]

theorem raise_try_clause_step (runtime : Runtime World) (p : Program) (s : State World)
    {reason : FullSsa.Operand} {value : FullVal}
    (fetched : p.fetch s.frame.point = some (.reference (.control (.raiseTryClause reason))))
    (read : reason.read s.frame.regs = some value) :
    step runtime p s = s.raise ⟨.error, .tuple [.atom runtime.tryClauseAtom, value], .nil⟩ := by
  rw [step_of_fetch runtime p s fetched]
  simp [exec, FullSsa.exec, FullSsa.execTerm, read, tryCaseEnd]

/-- A fault in compiled code can pass any number of handler-free intervening
continuations. The first protected call supplies the landing PC and original
caller registers, and consumes its one-shot handler. -/
theorem compiled_failure_unwinds_to_saved_call (runtime : Runtime World) (p : Program)
    (caller callee : State World) {edge : ExceptionTarget} {dst : Nat}
    {workerDsts : Option (List Nat)} {skipped : List Continuation}
    {op : Primitive} {args : List FullSsa.Operand} {writes : List Nat} {body : Block}
    {values : List FullVal} {exc : Exception} {process : Process World} {events : Trace}
    (fetched : p.fetch callee.frame.point = some body)
    (unhandled : PrimitiveBlock op args writes none body)
    (read : args.mapM (FullSsa.Operand.read callee.frame.regs) = some values)
    (eval : op.eval runtime callee.currentModule callee.process values = .failed exc process events)
    (clear : callee.frame.handlers = []) (skippedClear : ∀ prior ∈ skipped, prior.frame.handlers = [])
    (skippedPlain : ∀ prior ∈ skipped, prior.callHandler = none)
    (saved : callee.stack = skipped ++ protectedContinuation caller edge dst workerDsts :: caller.stack) :
    step runtime p callee = .next events
      ⟨{ caller.frame with
             point := ⟨caller.currentModule, edge.pc⟩
             handlers := []
             caught := some (edge.handler, exc) }, caller.stack, process⟩ := by
  rw [unhandled_primitive_step runtime p callee fetched unhandled read eval]
  change (unwind process exc callee.frame callee.stack).prepend events = _
  rw [saved, unwind_to_protected caller process exc edge dst workerDsts skipped callee.frame clear skippedClear skippedPlain]
  simp [TracedStep.prepend]

/-- The production compare instruction evaluates the boxed comparison into
the very SSA slot consumed by its conditional terminator. -/
theorem comparison_instruction {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {names : CoreToFullSsa.ExtCtx}
    {kind : ssa.CmpOp} {dst lhs rhs : ssa.ValId} {code : ssa.SsaInstr}
    (emitted : ssa.lift.comparison_instr dst kind lhs rhs = Result.ok code)
    (boolDst : f.val_types.val[dst.val]? = some .Bool) :
    instr names f base entry code link =
      some (.primitive (.comparison names.names kind)
        [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs]
        [CoreToFullSsa.slot entry dst] none) := by
  obtain ⟨dsts, args, rfl, destinations, operands⟩ := LiftCompare.comparison_emission emitted
  simp [instr, callEdge, primitiveBlock, CoreToFullSsa.instr, CoreToFullSsa.prim, prim,
    destinations, operands, continuation_none, CoreToFullSsa.boxedFor, boolDst]

/-- A boolean-producing primitive followed by its branch executes the
edge selected by that exact boolean slot. -/
theorem boolean_branch_transfer (runtime : Runtime World) (program : Program) (target : State World)
    {op : Primitive} {operands : List FullSsa.Operand} {terms : List FullVal}
    {dst : Nat} {yes no : FullSsa.Edge} {passes : Bool} {values : List (Nat × FullVal)}
    {test : Block} (compareAt : program.fetch target.frame.point = some test)
    (testShape : PrimitiveBlock op operands [dst] none test)
    (branchAt : program.fetch target.advance.frame.point =
      some (.reference (.control (.condBr (.param (dst + 1)) yes no))))
    (readOperands : operands.mapM (FullSsa.Operand.read target.frame.regs) = some terms)
    (evaluates : op.eval runtime target.currentModule target.process terms =
      .values [.bool passes] target.process [])
    (readEdge : (if passes then yes else no).arguments.mapM (fun (slot, operand) =>
      (operand.read (target.frame.regs.write dst (.bool passes))).map (slot, ·)) = some values) :
    let taken := (if passes then yes else no).target
    let afterWrites := (target.advance.withRegs (values.foldl (fun regs (slot, value) =>
      regs.write slot value) (target.frame.regs.write dst (.bool passes))))
    ∃ trace next, jump runtime afterWrites taken = .next trace next ∧
      ProgramSimulation.Steps (step runtime program) target trace next ∧
      ∃ compared, step runtime program target = .next [] compared ∧
        step runtime program compared = .next trace next := by
  dsimp only
  let compared := target.advance.withRegs (target.frame.regs.write dst (.bool passes))
  have first : step runtime program target = .next [] compared := by
    rw [step_of_fetch runtime program target compareAt]
    cases testShape
    case reference =>
      change Spec.Prim.eval runtime target.currentModule target.process _ _ = _ at evaluates
      simp [exec, FullSsa.exec, FullSsa.execPrim, readOperands, evaluates,
        FullSsa.bindResults, compared, State.advance, State.withRegs, State.atPc]
    case extended =>
      simp [exec, execPrimitive, readOperands, evaluates,
        FullSsa.bindResults, compared, State.advance, State.withRegs, State.atPc]
  have nextCode : program.fetch compared.frame.point =
      some (.reference (.control (.condBr (.param (dst + 1)) yes no))) := branchAt
  have readBool : (FullSsa.Operand.param (dst + 1)).read compared.frame.regs = some (.bool passes) := by
    simp [FullSsa.Operand.read, compared, State.withRegs, State.advance, State.atPc, RegFile.write]
  let written := target.advance.withRegs (values.foldl (fun regs (slot, value) =>
    regs.write slot value) (target.frame.regs.write dst (.bool passes)))
  let taken := (if passes then yes else no).target
  have second : step runtime program compared = jump runtime written taken := by
    rw [step_of_fetch runtime program compared nextCode]
    simp only [exec, FullSsa.exec, FullSsa.execTerm, readBool, FullSsa.execEdge]
    change (match (if passes then yes else no).arguments.mapM (fun (slot, operand) =>
        (operand.read (target.frame.regs.write dst (.bool passes))).map (slot, ·)) with
      | none => TracedStep.stuck
      | some args =>
        jump runtime (compared.withRegs (args.foldl (fun regs (slot, value) => regs.write slot value)
          (target.frame.regs.write dst (.bool passes)))) taken) = _
    rw [readEdge]
    rfl
  have continues : ∃ trace next, jump runtime written taken = .next trace next := by
    unfold jump
    split
    · rcases charged : written.charge runtime 1 with ⟨trace, state⟩
      exact ⟨trace, state.atPc taken, rfl⟩
    · exact ⟨[], written.atPc taken, rfl⟩
  obtain ⟨trace, next, jumpStep⟩ := continues
  refine ⟨trace, next, jumpStep, ?_, compared, first, second.trans jumpStep⟩
  simpa only [List.append_nil, List.nil_append] using
    ProgramSimulation.Steps.next first (.next (second.trans jumpStep) (.refl next))

/-- **A boolean test that updates the process, then its branch** (`boolean_branch_transfer` for a
test such as `bsMatchBits` that advances a match context when it holds): the same two steps, the
branch running on the process the test returned. -/
theorem boolean_branch_transfer_process (runtime : Runtime World) (program : Program) (target : State World)
    {op : Primitive} {operands : List FullSsa.Operand} {terms : List FullVal}
    {dst : Nat} {yes no : FullSsa.Edge} {passes : Bool} {values : List (Nat × FullVal)}
    {test : Block} {process' : Process World} (compareAt : program.fetch target.frame.point = some test)
    (testShape : PrimitiveBlock op operands [dst] none test)
    (branchAt : program.fetch target.advance.frame.point =
      some (.reference (.control (.condBr (.param (dst + 1)) yes no))))
    (readOperands : operands.mapM (FullSsa.Operand.read target.frame.regs) = some terms)
    (evaluates : op.eval runtime target.currentModule target.process terms =
      .values [.bool passes] process' [])
    (readEdge : (if passes then yes else no).arguments.mapM (fun (slot, operand) =>
      (operand.read (target.frame.regs.write dst (.bool passes))).map (slot, ·)) = some values) :
    let taken := (if passes then yes else no).target
    let afterWrites := ({ target with process := process' }.advance.withRegs (values.foldl (fun regs (slot, value) =>
      regs.write slot value) (target.frame.regs.write dst (.bool passes))))
    ∃ trace next, jump runtime afterWrites taken = .next trace next ∧
      ProgramSimulation.Steps (step runtime program) target trace next ∧
      ∃ compared, step runtime program target = .next [] compared ∧
        step runtime program compared = .next trace next := by
  dsimp only
  let compared := { target with process := process' }.advance.withRegs (target.frame.regs.write dst (.bool passes))
  have first : step runtime program target = .next [] compared := by
    rw [step_of_fetch runtime program target compareAt]
    cases testShape
    case reference =>
      change Spec.Prim.eval runtime target.currentModule target.process _ _ = _ at evaluates
      simp [exec, FullSsa.exec, FullSsa.execPrim, readOperands, evaluates,
        FullSsa.bindResults, compared, State.advance, State.withRegs, State.atPc]
    case extended =>
      simp [exec, execPrimitive, readOperands, evaluates,
        FullSsa.bindResults, compared, State.advance, State.withRegs, State.atPc]
  have nextCode : program.fetch compared.frame.point =
      some (.reference (.control (.condBr (.param (dst + 1)) yes no))) := branchAt
  have readBool : (FullSsa.Operand.param (dst + 1)).read compared.frame.regs = some (.bool passes) := by
    simp [FullSsa.Operand.read, compared, State.withRegs, State.advance, State.atPc, RegFile.write]
  let written := { target with process := process' }.advance.withRegs (values.foldl (fun regs (slot, value) =>
    regs.write slot value) (target.frame.regs.write dst (.bool passes)))
  let taken := (if passes then yes else no).target
  have second : step runtime program compared = jump runtime written taken := by
    rw [step_of_fetch runtime program compared nextCode]
    simp only [exec, FullSsa.exec, FullSsa.execTerm, readBool, FullSsa.execEdge]
    change (match (if passes then yes else no).arguments.mapM (fun (slot, operand) =>
        (operand.read (target.frame.regs.write dst (.bool passes))).map (slot, ·)) with
      | none => TracedStep.stuck
      | some args =>
        jump runtime (compared.withRegs (args.foldl (fun regs (slot, value) => regs.write slot value)
          (target.frame.regs.write dst (.bool passes)))) taken) = _
    rw [readEdge]
    rfl
  have continues : ∃ trace next, jump runtime written taken = .next trace next := by
    unfold jump
    split
    · rcases charged : written.charge runtime 1 with ⟨trace, state⟩
      exact ⟨trace, state.atPc taken, rfl⟩
    · exact ⟨[], written.atPc taken, rfl⟩
  obtain ⟨trace, next, jumpStep⟩ := continues
  refine ⟨trace, next, jumpStep, ?_, compared, first, second.trans jumpStep⟩
  simpa only [List.append_nil, List.nil_append] using
    ProgramSimulation.Steps.next first (.next (second.trans jumpStep) (.refl next))

/-- A boolean-producing primitive followed by its branch executes the
edge selected by that exact boolean slot. -/
theorem boolean_branch_steps (runtime : Runtime World) (tables : FullSsa.Program)
    (blocks : Nat → Array Block) (target : State World)
    {op : Primitive} {operands : List FullSsa.Operand} {terms : List FullVal}
    {dst : Nat} {yes no : FullSsa.Edge} {passes : Bool} {values : List (Nat × FullVal)}
    (compareAt : (blocks target.currentModule)[target.frame.point.pc]? =
      some (.primitive op operands [dst] none))
    (branchAt : (blocks target.currentModule)[target.frame.point.pc + 1]? =
      some (.reference (.control (.condBr (.param (dst + 1)) yes no))))
    (readOperands : operands.mapM (FullSsa.Operand.read target.frame.regs) = some terms)
    (evaluates : op.eval runtime target.currentModule target.process terms =
      .values [.bool passes] target.process [])
    (targetForward : target.frame.point.pc + 1 < (if passes then yes else no).target)
    (readEdge : (if passes then yes else no).arguments.mapM (fun (slot, operand) =>
      (operand.read (target.frame.regs.write dst (.bool passes))).map (slot, ·)) = some values) :
    ProgramSimulation.Steps (step runtime (.extended tables blocks)) target []
      ((target.withRegs (values.foldl (fun regs (slot, value) => regs.write slot value)
        (target.frame.regs.write dst (.bool passes)))).atPc (if passes then yes else no).target) := by
  obtain ⟨trace, next, took, steps, _⟩ := boolean_branch_transfer runtime (.extended tables blocks) target
    compareAt (.extended _ _ _ _) branchAt readOperands evaluates readEdge
  simp [jump, State.withRegs, State.advance, State.atPc, Nat.not_le.mpr targetForward] at took
  obtain ⟨rfl, rfl⟩ := took
  exact steps

/-- One BEAM comparison guard corresponds to the two linked operations
that compute the boolean and take the matching conditional edge. -/
theorem comparison_steps (runtime : Runtime World) (beam : FullBeam.Program)
    (tables : FullSsa.Program) (blocks : Nat → Array Block)
    (source target : State World) {kind : ssa.CmpOp} {names : List String}
    {left right : FullBeam.Src} {lhs rhs : FullSsa.Operand} {x y : FullVal}
    {failure dst : Nat} {yes no : FullSsa.Edge} {passes : Bool}
    {values : List (Nat × FullVal)}
    (decides : LiftCompare.comparisonResult names x y kind = some passes)
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.exec (LiftCompare.comparisonPrim names kind) [left, right] [] (some failure)))
    (compareAt : (blocks target.currentModule)[target.frame.point.pc]? =
      some (.primitive (.comparison names kind) [lhs, rhs] [dst] none))
    (branchAt : (blocks target.currentModule)[target.frame.point.pc + 1]? =
      some (.reference (.control (.condBr (.param (dst + 1)) yes no))))
    (sourceLeft : left.read source.frame.regs = some x)
    (sourceRight : right.read source.frame.regs = some y)
    (targetLeft : lhs.read target.frame.regs = some x)
    (targetRight : rhs.read target.frame.regs = some y)
    (sourceForward : source.frame.point.pc < failure)
    (targetForward : target.frame.point.pc + 1 < (if passes then yes else no).target)
    (readEdge : (if passes then yes else no).arguments.mapM (fun (slot, operand) =>
      (operand.read (target.frame.regs.write dst (.bool passes))).map (slot, ·)) = some values) :
    FullBeam.step runtime beam source = .next [] (if passes then source.advance else source.atPc failure) ∧
    ProgramSimulation.Steps (step runtime (.extended tables blocks)) target []
      ((target.withRegs (values.foldl (fun regs (slot, value) => regs.write slot value)
        (target.frame.regs.write dst (.bool passes)))).atPc (if passes then yes else no).target) := by
  have operands : [lhs, rhs].mapM (FullSsa.Operand.read target.frame.regs) = some [x, y] := by
    simp [targetLeft, targetRight]
  have evaluates : (Primitive.comparison names kind).eval runtime target.currentModule
      target.process [x, y] = .values [.bool passes] target.process [] := by
    simp [Primitive.eval, decides]
  refine ⟨?_, boolean_branch_steps runtime tables blocks target compareAt branchAt
    operands evaluates targetForward readEdge⟩
  have observed := LiftCompare.comparison_eval runtime source.currentModule source.process names kind
    x y passes decides
  cases passes <;>
    simp [FullBeam.step, beamCode, FullBeam.exec, sourceLeft, sourceRight, observed,
      RegFile.writeMany, TracedStep.prepend, jump, Nat.not_le.mpr sourceForward,
      State.advance, State.withRegs, State.atPc]


/-- **A float primitive row (M1 floats).** `fconv` and the float arithmetic lower to their reference
primitive: with no edge the ordinary primitive row, with an edge to a handler landing the caught
primitive row. -/
theorem float_prim_instr {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {dsts args : alloc.vec.Vec ssa.ValId}
    {op : ssa.PrimOp} {fail : Option ssa.BlockId} {body : Block}
    (float : (∃ k, op = .FloatArith k) ∨ op = .FloatFromTerm)
    (lowered : instr names f base entry (.Prim dsts op args fail) link = some body) :
    ∃ top, prim names op = some top ∧
      (fail = none → PrimitiveBlock top (args.val.map (CoreToFullSsa.operand entry))
        (dsts.val.map (CoreToFullSsa.slot entry)) none body) ∧
      (∀ edge handler, fail = some edge → exceptionTarget f base edge = some handler →
        body = .caughtPrimitive top (args.val.map (CoreToFullSsa.operand entry))
          (dsts.val.map (CoreToFullSsa.slot entry)) handler) := by
  have go : ∀ top, prim names op = some top →
      (∀ a, CoreToFullSsa.Internal.continuation f base fail = some a →
        instr names f base entry (.Prim dsts op args fail) link =
          some (primitiveBlock f base top (args.val.map (CoreToFullSsa.operand entry))
            (dsts.val.map (CoreToFullSsa.slot entry)) fail a)) →
      ∃ top, prim names op = some top ∧
        (fail = none → PrimitiveBlock top (args.val.map (CoreToFullSsa.operand entry))
          (dsts.val.map (CoreToFullSsa.slot entry)) none body) ∧
        (∀ edge handler, fail = some edge → exceptionTarget f base edge = some handler →
          body = .caughtPrimitive top (args.val.map (CoreToFullSsa.operand entry))
            (dsts.val.map (CoreToFullSsa.slot entry)) handler) := by
    intro top named shape
    refine ⟨top, named, ?_, ?_⟩
    · intro hf
      subst hf
      rw [shape none (continuation_none f base)] at lowered
      obtain rfl := Option.some.inj lowered
      cases top <;> simp only [primitiveBlock, Option.bind_none] <;> constructor
    · intro edge handler hf caught
      subst hf
      cases hc : CoreToFullSsa.Internal.continuation f base (some edge) with
      | none =>
        exfalso
        rcases float with ⟨k, rfl⟩ | rfl
        · cases k <;> simp [instr, callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, primitiveWithOperands,
            prim, hc] at lowered
        · simp [instr, callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, hc] at lowered
      | some a =>
        rw [shape _ hc] at lowered
        obtain rfl := Option.some.inj lowered
        simp [primitiveBlock, caught]
  rcases float with ⟨k, rfl⟩ | rfl
  · cases k
    case Sqrt =>
      exfalso
      cases fail <;> simp [instr, callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, primitiveWithOperands,
        prim] at lowered
    all_goals
      refine go _ rfl fun a hc => ?_
      simp [instr, callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, primitiveWithOperands, prim, hc]
  · refine go _ rfl fun a hc => ?_
    cases fail <;> simp [instr, callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, prim, hc, rawFailure]

end BeamcProofs.Sim.BeamToSsa.LiftSsaExt
