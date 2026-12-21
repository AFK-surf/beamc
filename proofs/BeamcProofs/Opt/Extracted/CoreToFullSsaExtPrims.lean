import BeamcProofs.Opt.Extracted.CoreToFullSsaExtSelect

/-!
# Rows of `programExt`: simple primitives

These lemmas cover comparisons, type tests, `MakeCons` and the bit-syntax
primitives. Each one is an uncaught primitive row lowered by `lowerPrimitive`:
a reference form when one exists, otherwise an extended `primitive` row
(`instrExt_prim_uncaught`). An extended primitive row evaluates its `ExtPrim`
on the operands it reads (`exec_extPrimitive_values`,
`exec_extPrimitive_failed`).
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa

set_option maxHeartbeats 1000000 in
/-- An uncaught production primitive outside the domain of `instr` becomes
the lowered row of its `FullSsa` primitive. -/
theorem instrExt_prim_uncaught {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge} {op : ssa.PrimOp}
    {dsts args : alloc.vec.Vec ssa.ValId} {translated : ExtPrim} {operands : List Operand}
    (notOld : prim op = none) (notBif : ∀ k m n, op ≠ .Bif k m n)
    (notLanding : op ≠ .GetException ∧ op ≠ .CatchValue)
    (notTest : testPrim op = none)
    (lowered : primitiveWithOperands names op (args.val.map (operand entry)) = some (translated, operands)) :
    instrExt names f base entry (.Prim dsts op args none) link resume =
      some (lowerPrimitive (boxResult f dsts.val translated) operands (dsts.val.map (slot entry)) none) := by
  cases op
  case Bif k m n => exact absurd rfl (notBif k m n)
  case GetException => exact absurd rfl notLanding.1
  case CatchValue => exact absurd rfl notLanding.2
  case NifStart => simp [primitiveWithOperands, primExt, prim] at lowered
  case HasMapFields => simp [testPrim] at notTest
  case BsMatchString => simp [testPrim] at notTest
  case BsEqual => simp [testPrim] at notTest
  case IsTaggedTuple => simp [testPrim] at notTest
  case IsFunctionArity => simp [testPrim] at notTest
  case IsNativeRecord => simp [testPrim] at notTest
  case IsRecordAccessible scope => cases scope <;> simp [testPrim] at notTest
  case TypeTest t =>
    cases t <;> first
      | (simp [testPrim] at notTest; done)
      | simp_all [instrExt, callEdge, instr, CoreToFullSsa.Internal.continuation, primitiveBlock]
  all_goals simp_all [instrExt, callEdge, instr, CoreToFullSsa.Internal.continuation, primitiveBlock]

/-- A production primitive outside the domain of `instr`, with an ordinary
failure edge (none, or a parameterless block that is not a handler), becomes
the lowered row of its `FullSsa` primitive with that failure continuation. -/
theorem instrExt_prim_lowered {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge} {op : ssa.PrimOp}
    {dsts args : alloc.vec.Vec ssa.ValId} {fail : Option ssa.BlockId} {failure : Option Nat}
    {translated : ExtPrim} {operands : List Operand}
    (notOld : prim op = none) (notBif : ∀ k m n, op ≠ .Bif k m n)
    (notLanding : op ≠ .GetException ∧ op ≠ .CatchValue ∧ op ≠ .NifStart)
    (notTest : testPrim op = none)
    (lowered : primitiveWithOperands names op (args.val.map (operand entry)) = some (translated, operands))
    (exit : CoreToFullSsa.Internal.continuation f base fail = some failure)
    (ordinary : fail.bind (exceptionTarget f base) = none) :
    instrExt names f base entry (.Prim dsts op args fail) link resume =
      some (lowerPrimitive (boxResult f dsts.val translated) operands (dsts.val.map (slot entry))
        failure) := by
  have noCall : callEdge (.Prim dsts op args fail) = none := by
    cases fail with
    | none => cases op <;> rfl
    | some e => cases op <;> first | rfl | exact absurd rfl (notBif _ _ _)
  have noInstr : instr f base entry (.Prim dsts op args fail) link = none := by
    cases fail with
    | none => cases op <;> first | exact absurd rfl (notBif _ _ _) | simp_all [instr]
    | some e => cases op <;> simp_all [instr]
  have plain : ∀ t o w, primitiveBlock f base t o w fail failure = lowerPrimitive t o w failure := by
    intro t o w
    simp only [primitiveBlock, ordinary]
  unfold instrExt
  rw [noCall]
  simp only [noInstr]
  cases op
  case GetException => exact absurd rfl notLanding.1
  case CatchValue => exact absurd rfl notLanding.2.1
  case NifStart => exact absurd rfl notLanding.2.2
  case HasMapFields => simp [testPrim] at notTest
  case BsMatchString => simp [testPrim] at notTest
  case BsEqual => simp [testPrim] at notTest
  case IsTaggedTuple => simp [testPrim] at notTest
  case IsFunctionArity => simp [testPrim] at notTest
  case IsNativeRecord => simp [testPrim] at notTest
  case IsRecordAccessible scope => cases scope <;> simp [testPrim] at notTest
  case TypeTest t =>
    cases t <;> first
      | (simp [testPrim] at notTest; done)
      | simp [lowered, exit, plain]
  all_goals simp [lowered, exit, plain]

/-- An arity test with an ordinary failure edge. -/
theorem instrExt_testArity_fail {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge} {n : U32}
    {dsts args : alloc.vec.Vec ssa.ValId} {e : ssa.BlockId} {target : ssa.SsaBlock}
    (found : f.blocks.val[e.val]? = some target) (empty : target.params.val = [])
    (ordinary : handlerAt f e = none) :
    instrExt names f base entry (.Prim dsts (.TestArity n) args (some e)) link resume =
      some (.ext (.primitive (boxResult f dsts.val (.tupleArity n.val)) (args.val.map (operand entry))
        (dsts.val.map (slot entry)) (some (blockPc f base e.val)))) := by
  by_cases boxed : boxedFor f dsts.val = true <;>
    simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands,
      CoreToFullSsa.Internal.continuation, found, empty, primitiveBlock, exceptionTarget, ordinary,
      lowerPrimitive, boxed]

/-- A timeout check with an ordinary failure edge. -/
theorem instrExt_checkTimeout_fail {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge}
    {dsts args : alloc.vec.Vec ssa.ValId} {e : ssa.BlockId} {target : ssa.SsaBlock}
    (found : f.blocks.val[e.val]? = some target) (empty : target.params.val = [])
    (ordinary : handlerAt f e = none) :
    instrExt names f base entry (.Prim dsts .CheckTimeout args (some e)) link resume =
      some (.ext (.primitive .checkTimeout (args.val.map (operand entry))
        (dsts.val.map (slot entry)) (some (blockPc f base e.val)))) := by
  simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands,
    CoreToFullSsa.Internal.continuation, found, empty, primitiveBlock, exceptionTarget, ordinary,
    lowerPrimitive]

theorem instrExt_makeCons {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge} {dst head tail : ssa.ValId} :
    instrExt names f base entry (.MakeCons dst head tail) link resume =
      some (.ext (.primitive .makeCons [operand entry head, operand entry tail] [slot entry dst] none)) := by
  simp [instrExt, callEdge, instr]

/-- An extended primitive that produces values writes them and advances. -/
theorem exec_extPrimitive_values (runtime : Runtime World) (p : Program) (s : State World)
    (op : ExtPrim) (args : List Operand) (writes : List Nat) (failure : Option Nat)
    (values : List FullVal) (defs : List FullVal) (process : Process World) (events : Trace)
    (regs : RegFile)
    (read : args.mapM (Operand.read s.frame.regs) = some values)
    (eval : op.eval runtime s.currentModule s.process values = .values defs process events)
    (bind : bindResults s.frame.regs writes defs = some regs) :
    exec runtime p s (.ext (.primitive op args writes failure)) =
      .next events { s.advance.withRegs regs with process } := by
  simp [exec, execExt, execExtPrimitive, read, eval, bind]

/-- An extended primitive that fails takes its failure edge, or raises. -/
theorem exec_extPrimitive_failed (runtime : Runtime World) (p : Program) (s : State World)
    (op : ExtPrim) (args : List Operand) (writes : List Nat) (failure : Option Nat)
    (values : List FullVal) (exc : Exception) (process : Process World) (events : Trace)
    (read : args.mapM (Operand.read s.frame.regs) = some values)
    (eval : op.eval runtime s.currentModule s.process values = .failed exc process events) :
    exec runtime p s (.ext (.primitive op args writes failure)) =
      (match failure with
        | some target => jump runtime { s with process } target
        | none => ({ s with process } : State World).raise exc).prepend events := by
  simp [exec, execExt, execExtPrimitive, read, eval]
  cases failure <;> rfl

/-! ## The primitives -/

theorem primExt_cmp {names : ExtCtx} {kind : ssa.CmpOp} :
    primExt names (.Cmp kind) = some (.comparison names.names (extCmp kind)) := rfl

theorem primExt_isAtom {names : ExtCtx} : primExt names (.TypeTest .Atom) = some .isAtom := rfl
theorem primExt_isTuple {names : ExtCtx} : primExt names (.TypeTest .Tuple) = some .isTuple := rfl
theorem primExt_isMap {names : ExtCtx} : primExt names (.TypeTest .Map) = some .isMap := rfl
theorem primExt_isCons {names : ExtCtx} :
    primExt names (.TypeTest .NonEmptyList) = some .isCons := rfl
theorem primExt_isNil {names : ExtCtx} : primExt names (.TypeTest .Nil) = some .isNil := rfl

theorem primExt_bsTestTail {names : ExtCtx} {width : U64} :
    primExt names (.BsTestTail width) = some (.bsTestTail width.val) := rfl

theorem primExt_bsEnsureExactly {names : ExtCtx} {width : U64} :
    primExt names (.BsEnsureExactly width) = some (.bsTestTail width.val) := rfl

theorem primExt_bsTestUnit {names : ExtCtx} {unit : U32} :
    primExt names (.BsTestUnit unit) = some (.reference (.bsEnsureAtLeast 0 unit.val false)) := rfl

/-- An integer skip ignores the flag word. -/
theorem primExt_bsSkipInteger {names : ExtCtx} {unit flags : U32} :
    primExt names (.BsSkip .Integer unit flags) = some (.bsSkipInteger unit.val) := rfl

/-- A binary read ignores the flag word. -/
theorem primExt_bsGetBinary {names : ExtCtx} {unit flags : U32} :
    primExt names (.BsGet .Binary unit flags) = some (.reference (.bsGetBinary unit.val)) := rfl

/-- An integer read takes its byte order and signedness from the flag word.
Native order is little-endian. -/
theorem primExt_bsGetInteger {names : ExtCtx} {unit flags : U32} :
    primExt names (.BsGet .Integer unit flags) =
      some (.reference (.bsGetInteger unit.val (flagEndian flags) (flags.val.testBit 2))) := rfl

/-- A new writable binary is the empty construction. Its size operand is dropped. -/
theorem primitiveWithOperands_bsInitWritable {names : ExtCtx} {args : List Operand} :
    primitiveWithOperands names .BsInitWritable args = some (.reference (.bsCreateBin []), []) := rfl

/-- The legacy NIF marker is a no-op row. -/
theorem instrExt_nifStart_legacy {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge}
    {dsts args : alloc.vec.Vec ssa.ValId} (noDsts : dsts.val = []) (noArgs : args.val = []) :
    instrExt names f base entry (.Prim dsts .NifStart args none) link resume =
      some (.prim ⟨.discard, [.constant .nil], [], none⟩) := by
  simp [instrExt, callEdge, instr, prim, noDsts, noArgs]

/-- The `-nifs` stub's query `loaded = NifStart [M, F, A]` (`lift.rs` `lift_nif_start`) is the
`nifStart` row: the loaded NIF's call on the stub's arguments (`nifArgs`, the `x_args` of the `nif`
row's `TailCallApply`), or the Boolean `false` into `loaded` in its representation (`boolRep`). -/
theorem instrExt_nifStart_query {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge}
    {dsts args : alloc.vec.Vec ssa.ValId} {modId funId arityId : ssa.ValId} {boxed : Bool}
    (isArgs : args.val = [modId, funId, arityId]) (rep : boolRep f dsts.val = some boxed) :
    instrExt names f base entry (.Prim dsts .NifStart args none) link resume =
      some (.ext (.nifStart (operand entry modId) (operand entry funId) (operand entry arityId)
        (((nifArgs f dsts.val).getD entry).map (operand entry)) (dsts.val.map (slot entry)) boxed)) := by
  simp [instrExt, callEdge, instr, prim, isArgs, rep]

theorem primExt_bsCreateBin {names : ExtCtx} {unit : U32}
    {descriptors : alloc.vec.Vec ssa.BsSegment} {segments : List BinSegment}
    (encoded : descriptors.val.mapM createBinSegment = some segments) :
    primExt names (.BsCreateBin unit descriptors) = some (.reference (.bsCreateBin segments)) := by
  simp [primExt, prim, encoded]

/-- `get_record_field` reads the named field of the record the reference names. -/
theorem primExt_getRecordField {names : ExtCtx} {record : ssa.RecordRef} {field : U32} :
    primExt names (.GetRecordField record field) =
      some (.reference (.getRecordField (recordRef record) field.val)) := by
  simp [primExt, prim]

/-- A record update ignores the id (OTP `erl_update_native_record`). -/
theorem primExt_putRecord_update {names : ExtCtx} {record : ssa.RecordRef}
    {keys : alloc.vec.Vec U32} :
    primExt names (.PutRecord record false keys) =
      some (.reference (.updateNativeRecord (keys.val.map (·.val)))) := by
  simp [primExt, prim, putRecordExt]

/-- A local creation takes the declaration of `(M, N)` whether exported or not. -/
theorem primExt_putRecord_local {names : ExtCtx} {r : ssa.RecordName}
    {keys : alloc.vec.Vec U32} {layout : RecordLayout}
    (declared : names.layout r.mod_atom.val r.name_atom.val = some (some layout)) :
    primExt names (.PutRecord (.Local r) true keys) =
      some (.reference (.putRecord layout true (keys.val.map (·.val)))) := by
  simp [primExt, prim, putRecordExt, declared]

/-- An external creation takes the exported declaration of `(M, N)`, if any. -/
theorem primExt_putRecord_external {names : ExtCtx} {r : ssa.RecordName}
    {keys : alloc.vec.Vec U32} {layout : Option RecordLayout}
    (declared : names.layout r.mod_atom.val r.name_atom.val = some layout) :
    primExt names (.PutRecord (.External r) true keys) =
      some (.reference (.createRecord (layout.filter (·.visibility == .exportedFields))
        r.mod_atom.val r.name_atom.val (keys.val.map (·.val)))) := by
  simp [primExt, prim, putRecordExt, declared]

theorem testPrim_isRecordAccessible_external :
    testPrim (.IsRecordAccessible .External) = some (.typeTest (.recordAccessible none)) := rfl

theorem testPrim_isRecordAccessible_module {m : U32} :
    testPrim (.IsRecordAccessible (.Module m)) = some (.typeTest (.recordAccessible (some m.val))) :=
  rfl

/-- A construction with a UTF segment drops that segment's size operand. -/
theorem primitiveWithOperands_utf {names : ExtCtx} {unit : U32}
    {descriptors : alloc.vec.Vec ssa.BsSegment} {args : List Operand}
    {segments : List BinSegment} {operands : List Operand}
    (plain : descriptors.val.mapM createBinSegment = none)
    (adapted : createBinWithUtf descriptors.val args = some (segments, operands)) :
    primitiveWithOperands names (.BsCreateBin unit descriptors) args =
      some (.reference (.bsCreateBin segments), operands) := by
  simp [primitiveWithOperands, primExt, prim, plain, adapted]

/-! ## What the extended primitives compute -/

theorem eval_comparison (runtime : Runtime World) (caller : Nat) (process : Process World)
    (names : List String) (kind : ExtCmp) (left right : FullVal) (answer : Bool)
    (result : kind.result names left right = some answer) :
    (ExtPrim.comparison names kind).eval runtime caller process [left, right] =
      .values [.bool answer] process := by
  simp [ExtPrim.eval, result]

theorem eval_makeCons (runtime : Runtime World) (caller : Nat) (process : Process World)
    (head tail : FullVal) :
    ExtPrim.makeCons.eval runtime caller process [head, tail] = .values [.cons head tail] process := rfl

theorem eval_isCons (runtime : Runtime World) (caller : Nat) (process : Process World) (value : FullVal) :
    ExtPrim.isCons.eval runtime caller process [value] =
      .values [.bool (match value with | .cons _ _ => true | _ => false)] process := rfl

theorem eval_isNil (runtime : Runtime World) (caller : Nat) (process : Process World) (value : FullVal) :
    ExtPrim.isNil.eval runtime caller process [value] =
      .values [.bool (match value with | .nil => true | _ => false)] process := rfl

theorem eval_isAtom (runtime : Runtime World) (caller : Nat) (process : Process World) (value : FullVal) :
    ExtPrim.isAtom.eval runtime caller process [value] =
      .values [.bool (match value with | .atom _ => true | _ => false)] process := rfl

theorem eval_isTuple (runtime : Runtime World) (caller : Nat) (process : Process World) (value : FullVal) :
    ExtPrim.isTuple.eval runtime caller process [value] =
      .values [.bool (match value with | .tuple _ => true | _ => false)] process := rfl

theorem eval_isMap (runtime : Runtime World) (caller : Nat) (process : Process World) (value : FullVal) :
    ExtPrim.isMap.eval runtime caller process [value] =
      .values [.bool (match value with | .map _ => true | _ => false)] process := rfl


/-! ## Boolean tests -/

/-- A production Boolean test becomes a `test` row of its reference primitive,
in the representation of its destination, with an ordinary failure edge. -/
theorem instrExt_test {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge} {op : ssa.PrimOp}
    {dsts args : alloc.vec.Vec ssa.ValId} {fail : Option ssa.BlockId} {failure : Option Nat}
    {test : Prim} {boxed : Bool}
    (tested : testPrim op = some test) (rep : boolRep f dsts.val = some boxed)
    (exit : CoreToFullSsa.Internal.continuation f base fail = some failure)
    (ordinary : fail.bind (exceptionTarget f base) = none) :
    instrExt names f base entry (.Prim dsts op args fail) link resume =
      some (.ext (.primitive (.test test boxed) (args.val.map (operand entry))
        (dsts.val.map (slot entry)) failure)) := by
  have plain : primitiveBlock f base (.test test boxed) (args.val.map (operand entry))
      (dsts.val.map (slot entry)) fail failure =
      .ext (.primitive (.test test boxed) (args.val.map (operand entry)) (dsts.val.map (slot entry))
        failure) := by
    simp only [primitiveBlock, ordinary, lowerPrimitive]
  cases op
  case TypeTest t =>
    cases t <;> simp only [testPrim, reduceCtorEq, Option.some.injEq] at tested <;> subst tested <;>
      cases fail <;> simp_all [instrExt, callEdge, instr, prim, testPrim]
  case IsRecordAccessible scope =>
    cases scope <;> simp only [testPrim, reduceCtorEq, Option.some.injEq] at tested <;>
      subst tested <;> cases fail <;> simp_all [instrExt, callEdge, instr, prim, testPrim]
  all_goals simp only [testPrim, reduceCtorEq, Option.some.injEq] at tested
  all_goals
    subst tested
    cases fail <;> simp_all [instrExt, callEdge, instr, prim, testPrim]

/-- The result representation follows the destination type. -/
theorem boolRep_term {f : ssa.SsaFunction} {dst : ssa.ValId}
    (typed : f.val_types.val[dst.val]? = some .Term) : boolRep f [dst] = some true := by
  simp [boolRep, typed]

theorem boolRep_bool {f : ssa.SsaFunction} {dst : ssa.ValId}
    (typed : f.val_types.val[dst.val]? = some .Bool) : boolRep f [dst] = some false := by
  simp [boolRep, typed]

/-! ## Native records -/

theorem primExt_putRecord {ctx : ExtCtx} {record : ssa.RecordRef} {create : Bool}
    {keys : alloc.vec.Vec U32} :
    primExt ctx (.PutRecord record create keys) =
      (putRecordExt ctx record create (keys.val.map (·.val))).map .reference := rfl

/-- An update ignores the id, as OTP's `erl_update_native_record` and the source's
`updateNativeRecord` do. -/
theorem putRecordExt_update {ctx : ExtCtx} {record : ssa.RecordRef} {keys : List Nat} :
    putRecordExt ctx record false keys = some (.updateNativeRecord keys) := rfl

/-- A local creation uses its module's own declaration, exported or not. -/
theorem putRecordExt_local {ctx : ExtCtx} {r : ssa.RecordName} {keys : List Nat}
    {layout : RecordLayout} (declared : ctx.layout r.mod_atom.val r.name_atom.val = some (some layout)) :
    putRecordExt ctx (.Local r) true keys = some (.putRecord layout true keys) := by
  simp [putRecordExt, declared]

/-- An external `{M, N}` creation uses the exported declaration of `(M, N)`; an undeclared or
unexported one raises `{badrecord, {M, N}}` (`createRecord none`). -/
theorem putRecordExt_external {ctx : ExtCtx} {r : ssa.RecordName} {keys : List Nat}
    {layout : Option RecordLayout} (declared : ctx.layout r.mod_atom.val r.name_atom.val = some layout) :
    putRecordExt ctx (.External r) true keys =
      some (.createRecord (layout.filter (·.visibility == .exportedFields)) r.mod_atom.val
        r.name_atom.val keys) := by
  simp [putRecordExt, declared]

/-- The anonymous id `'_'` only updates (`lift.rs` never creates by it). -/
theorem putRecordExt_any_create {ctx : ExtCtx} {keys : List Nat} :
    putRecordExt ctx .Any true keys = none := rfl

/-- An undeclared record has no layout; a declaration with untranslatable defaults has none
either, so its creation row is not translated. -/
theorem ExtCtx.layout_undeclared {ctx : ExtCtx} {m n : Nat}
    (none_found : ctx.records.find? (fun r => r.mod_atom.val == m && r.name_atom.val == n) = none) :
    ctx.layout m n = some none := by
  simp [ExtCtx.layout, none_found]

end BeamcProofs.Opt.Extracted.CoreToFullSsa
