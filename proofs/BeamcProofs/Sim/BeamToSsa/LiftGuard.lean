import BeamcProofs.Sim.BeamToSsa.LiftSsaExt
import BeamcProofs.Sim.BeamToSsa.LiftCfgSim
import BeamcProofs.Opt.Extracted.LiftControl

namespace BeamcProofs.Sim.BeamToSsa.LiftGuard

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted

private def comparisonOpcode : ssa.CmpOp → U16
  | .Lt => 39#u16
  | .Ge => 40#u16
  | .Eq => 41#u16
  | .Ne => 42#u16
  | .EqExact => 43#u16
  | .NeExact => 44#u16

private def comparisonBody (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (kind : ssa.CmpOp) : Result (core.result.Result Unit CompileError × FnLift) := do
  let cop ← ok kind
  let ba ← Slice.index_usize a 1#usize
  let (r, self1) ← FnLift.read self input ba idx
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let ba1 ← Slice.index_usize a 2#usize
    let (r1, self2) ← FnLift.read self1 input ba1 idx
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (cond, self3) ← FnLift.new_val self2 ssa.ValType.Bool
      let si ← ssa.lift.comparison_instr cond cop val val1
      let self4 ← FnLift.emit self3 si
      let ba2 ← Slice.index_usize a 0#usize
      let i ← BeamcCore.Lift.ssa.lift.label_of ba2
      let (r2, self5) ← FnLift.branch_on self4 input cond i idx
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok (), self5)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame CompileError) residual
        ok (r3, self5)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame CompileError) residual
      ok (r2, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame CompileError) residual
    ok (r1, self1)

private theorem comparison_body_eq (state : FnLift) (input : LiftInput) (args : Slice beam.BeamArg)
    (index : Usize) (kind : ssa.CmpOp) :
    FnLift.lift_guard state input args (comparisonOpcode kind) index =
      comparisonBody state input args index kind := by
  cases kind <;> rfl

/-- The six comparison opcodes enter the real comparison helper and pass the
emitted boolean and resolved failure label to the actual branch primitive. -/
theorem comparison_dispatch (state leftState rightState allocated compared after : FnLift)
    (input : LiftInput) (index block : Usize)
    {ins : beam.BeamInstr} {left right : beam.BeamArg} {failure : U32}
    {lhs rhs condition : ssa.ValId} {kind : ssa.CmpOp} {comparison : ssa.SsaInstr}
    (atIndex : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode.val = LiftCompare.comparisonOpcode kind)
    (leftArg : ins.args.val[1]? = some left) (rightArg : ins.args.val[2]? = some right)
    (failArg : ins.args.val[0]? = some (.Label failure))
    (readLeft : FnLift.read state input left index = ok (.Ok lhs, leftState))
    (readRight : FnLift.read leftState input right index = ok (.Ok rhs, rightState))
    (allocate : FnLift.new_val rightState .Bool = ok (condition, allocated))
    (makeCompare : ssa.lift.comparison_instr condition kind lhs rhs = ok comparison)
    (emit : FnLift.emit allocated comparison = ok compared)
    (branch : FnLift.branch_on compared input condition failure index = ok (.Ok (), after)) :
    FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) := by
  have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok ins := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, atIndex]
  let args := alloc.vec.Vec.deref ins.args
  have readA : Slice.index_usize args 1#usize = ok left := by
    simp [args, Slice.index_usize, leftArg]
  have readB : Slice.index_usize args 2#usize = ok right := by
    simp [args, Slice.index_usize, rightArg]
  have readFail : Slice.index_usize args 0#usize = ok (.Label failure) := by
    simp [args, Slice.index_usize, failArg]
  have op : ins.opcode = comparisonOpcode kind := by
    apply UScalar.eq_of_val_eq
    cases kind <;> exact opcode
  have guardRun : FnLift.lift_guard state input args ins.opcode index = ok (.Ok (), after) := by
    rw [op, comparison_body_eq]
    simp [comparisonBody, readA, readB, readFail, readLeft, readRight, allocate, makeCompare, emit, branch,
      BeamcCore.Lift.ssa.lift.label_of, core.result.Result.Insts.CoreOpsTry.branch]
  unfold FnLift.lift_instr
  rw [indexed, bind_ok, op]
  have selected := op ▸ guardRun
  cases kind
  all_goals
    change (do
      let (outcome, next) ← FnLift.lift_guard state input args _ index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch outcome
      match flow with
      | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame CompileError) residual
        ok (err, next)) = _
    rw [selected]
    change Std.bind (ok (core.result.Result.Ok (), after)) _ = _
    rw [bind_ok]
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
    rw [bind_ok]

/-- Invert the six real comparison dispatches through operand reads, boolean
allocation and emission, and the production conditional branch. -/
theorem comparison_dispatch_parts {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {ins : beam.BeamInstr} {kind : ssa.CmpOp}
    (found : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode.val = LiftCompare.comparisonOpcode kind)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ lhsArg rhsArg failArg lhsState rhsState lhs rhs cond allocated compare emitted label,
      Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok lhsArg ∧
      Slice.index_usize (alloc.vec.Vec.deref ins.args) 2#usize = ok rhsArg ∧
      Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok failArg ∧
      FnLift.read state input lhsArg index = ok (.Ok lhs, lhsState) ∧
      FnLift.read lhsState input rhsArg index = ok (.Ok rhs, rhsState) ∧
      FnLift.new_val rhsState .Bool = ok (cond, allocated) ∧
      ssa.lift.comparison_instr cond kind lhs rhs = ok compare ∧
      FnLift.emit allocated compare = ok emitted ∧
      BeamcCore.Lift.ssa.lift.label_of failArg = ok label ∧
      FnLift.branch_on emitted input cond label index = ok (.Ok (), after) ∧ skip = 0#usize := by
  have opcodeEq : ins.opcode = comparisonOpcode kind := by
    apply UScalar.eq_of_val_eq
    cases kind <;> exact opcode
  let args := alloc.vec.Vec.deref ins.args
  have dispatch : FnLift.lift_instr state input index block = (do
    let (result, next) ← FnLift.lift_guard state input args (comparisonOpcode kind) index
    let flow ← core.result.Result.Insts.CoreOpsTry.branch result
    match flow with
    | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
    | .Break residual =>
      let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Usize (core.convert.FromSame CompileError) residual
      ok (err, next)) := by
    rw [FnLift.lift_instr, LiftRegisters.indexed_of_getElem? _ index ins found, bind_ok, opcodeEq]
    cases kind <;> rfl
  rw [dispatch] at run
  obtain ⟨⟨result, next⟩, body, done⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases result with
  | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at done
  | Ok finished =>
    cases finished
    simp [core.result.Result.Insts.CoreOpsTry.branch] at done
    obtain ⟨width, rfl⟩ := done
    rw [comparison_body_eq] at body
    simp only [comparisonBody, bind_ok] at body
    obtain ⟨lhsArg, first, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
    obtain ⟨⟨out, lhsState⟩, readLeft, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
    cases out with
    | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at body
    | Ok lhs =>
      change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Ok (E := CompileError) lhs)) _ = _ at body
      rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at body
      obtain ⟨rhsArg, second, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
      obtain ⟨⟨out, rhsState⟩, readRight, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
      cases out with
      | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at body
      | Ok rhs =>
        change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
          (core.result.Result.Ok (E := CompileError) rhs)) _ = _ at body
        rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at body
        obtain ⟨⟨cond, allocated⟩, fresh, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
        obtain ⟨compare, make, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
        obtain ⟨emitted, emit, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
        obtain ⟨failArg, failure, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
        obtain ⟨label, decoded, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
        obtain ⟨⟨out, final⟩, branch, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
        cases out with
        | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at body
        | Ok finished =>
          cases finished
          simp [core.result.Result.Insts.CoreOpsTry.branch] at body
          subst final
          exact ⟨lhsArg, rhsArg, failArg, lhsState, rhsState, lhs, rhs, cond, allocated, compare, emitted, label,
            first, second, failure, readLeft, readRight, fresh, make, emit, decoded, branch, width.symm⟩

inductive TypeGuard where
  | atom | nil | nonemptyList | tuple | tupleArity (arity : U64)

def TypeGuard.opcode : TypeGuard → U16
  | .atom => 48#u16
  | .nil => 52#u16
  | .nonemptyList => 56#u16
  | .tuple => 57#u16
  | .tupleArity _ => 58#u16

def TypeGuard.operation : TypeGuard → ssa.PrimOp
  | .atom => .TypeTest .Atom
  | .nil => .TypeTest .Nil
  | .nonemptyList => .TypeTest .NonEmptyList
  | .tuple => .TypeTest .Tuple
  | .tupleArity arity => .TestArity (UScalar.cast .U32 arity)

def TypeGuard.primitive : TypeGuard → LiftSsaExt.Primitive
  | .atom => .isAtom
  | .nil => .isNil
  | .nonemptyList => .isCons
  | .tuple => .isTuple
  | .tupleArity arity => .tupleArity (UScalar.cast .U32 arity).val

/-- The reference decision of each guard: `TypeTest.check` is the one source of truth for
every BEAM type test, guard rows included. Source arities retain the full encoded natural
number; the compiler primitive takes a U32, so its cast agreement is checked separately. -/
def TypeGuard.toTest : TypeGuard → TypeTest
  | .atom => .atom
  | .nil => .nil
  | .nonemptyList => .nonEmptyList
  | .tuple => .tuple
  | .tupleArity arity => .testArity arity.val

/-- The guard's answer: `TypeTest.check`, with `false` where it is undefined. Meaningful only
under `TypeGuard.defined`, where the source step runs. -/
def TypeGuard.test (guard : TypeGuard) (value : FullVal) : Bool :=
  (TypeTest.check guard.toTest [value]).getD false

/-- Where the guard is defined: where `TypeTest.check` is. `test_arity` assumes a tuple:
OTP's JIT and beamc's Mach (`mach.rs` `sel_tuple_tests`) both read the boxed header without a
tag check, so the operation on any other term has no meaning and the source step is stuck
there (S-ARITY). A raw `.bool`, `.i64` or `.f64`, a match context and a raw stacktrace are
outside every type test (`TypeTest.check`). -/
def TypeGuard.defined (guard : TypeGuard) (value : FullVal) : Bool :=
  (TypeTest.check guard.toTest [value]).isSome

def TypeGuard.CastSound : TypeGuard → Prop
  | .tupleArity arity => (UScalar.cast .U32 arity).val = arity.val
  | _ => True

theorem TypeGuard.target_eval (guard : TypeGuard) (sound : guard.CastSound)
    (runtime : Runtime World) (caller : Nat) (process : Process World) (value : FullVal)
    (defined : guard.defined value = true) :
    guard.primitive.eval runtime caller process [value] =
      .values [.bool (guard.test value)] process [] := by
  cases guard <;> cases value <;>
    simp_all [TypeGuard.CastSound, TypeGuard.test, TypeGuard.defined, TypeGuard.primitive,
      TypeGuard.toTest, TypeTest.check, FullVal.typeTestOperand, LiftSsaExt.Primitive.eval]

private def TypeGuard.arityOperand (guard : TypeGuard) (args : alloc.vec.Vec beam.BeamArg) : Prop :=
  match guard with
  | .tupleArity arity => args.val[2]? = some (.Unsigned arity)
  | _ => True

def singletonArgument (value : ssa.ValId) : alloc.vec.Vec ssa.ValId :=
  alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [value]))

private theorem singletonArgument_values (value : ssa.ValId) :
    (singletonArgument value).val = [value] := rfl

/-- The production type guards read one operand, emit a boolean primitive and
branch on the newly allocated value. The arity guard uses the extracted cast. -/
theorem type_guard_dispatch (state readState allocated tested after : FnLift) (input : LiftInput)
    (index block : Usize) (guard : TypeGuard)
    {ins : beam.BeamInstr} {source : beam.BeamArg} {failure : U32}
    {subject condition : ssa.ValId} {instruction : ssa.SsaInstr}
    (atIndex : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = guard.opcode)
    (sourceArg : ins.args.val[1]? = some source) (failArg : ins.args.val[0]? = some (.Label failure))
    (arityArg : guard.arityOperand ins.args)
    (read : FnLift.read state input source index = ok (.Ok subject, readState))
    (allocate : FnLift.new_val readState .Bool = ok (condition, allocated))
    (emitShape : ssa.lift.result_primitive condition guard.operation (singletonArgument subject)
      none = ok instruction)
    (emit : FnLift.emit allocated instruction = ok tested)
    (branch : FnLift.branch_on tested input condition failure index = ok (.Ok (), after)) :
    FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) := by
  have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok ins := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, atIndex]
  let args := alloc.vec.Vec.deref ins.args
  have readSource : Slice.index_usize args 1#usize = ok source := by
    simp [args, Slice.index_usize, sourceArg]
  have readFail : Slice.index_usize args 0#usize = ok (.Label failure) := by
    simp [args, Slice.index_usize, failArg]
  have test : FnLift.test readState input guard.operation (singletonArgument subject) failure index =
      ok (.Ok (), after) := by
    simp [FnLift.test, FnLift.prim1, allocate, emitShape, emit, branch]
  let unary (tt : ssa.TypeTest) : Result (core.result.Result Unit CompileError × FnLift) := do
    let tt ← ok tt
    let ba ← Slice.index_usize args 1#usize
    let (r, self1) ← FnLift.read state input ba index
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | .Continue value =>
      let y ← lift (Std.Array.to_slice (Array.make 1#usize [value]))
      let operands := alloc.slice.Slice.into_vec y
      let ba1 ← Slice.index_usize args 0#usize
      let label ← BeamcCore.Lift.ssa.lift.label_of ba1
      let (r1, self2) ← FnLift.test self1 input (.TypeTest tt) operands label index
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | .Continue _ => ok (core.result.Result.Ok (), self2)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame CompileError) residual
        ok (err, self2)
    | .Break residual =>
      let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame CompileError) residual
      ok (err, self1)
  have unaryRun (tt : ssa.TypeTest)
      (tested : FnLift.test readState input (.TypeTest tt) (singletonArgument subject) failure index =
        ok (.Ok (), after)) : unary tt = ok (.Ok (), after) := by
    simp only [singletonArgument] at tested
    simp [unary, readSource, read, lift, readFail, BeamcCore.Lift.ssa.lift.label_of,
      tested, core.result.Result.Insts.CoreOpsTry.branch]
  have guardRun : FnLift.lift_guard state input args guard.opcode index = ok (.Ok (), after) := by
    cases guard with
    | atom => exact unaryRun .Atom test
    | nil => exact unaryRun .Nil test
    | nonemptyList => exact unaryRun .NonEmptyList test
    | tuple => exact unaryRun .Tuple test
    | tupleArity arity =>
      have arityOperand : ins.args.val[2]? = some (.Unsigned arity) := arityArg
      have readArity : Slice.index_usize args 2#usize = ok (.Unsigned arity) := by
        simp [args, Slice.index_usize, arityOperand]
      change (do
        let ba ← Slice.index_usize args 1#usize
        let (r, self1) ← FnLift.read state input ba index
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue value =>
          let ba1 ← Slice.index_usize args 2#usize
          let i ← BeamcCore.Lift.ssa.lift.uval ba1
          let count ← lift (UScalar.cast .U32 i)
          let y ← lift (Std.Array.to_slice (Array.make 1#usize [value]))
          let operands := alloc.slice.Slice.into_vec y
          let ba2 ← Slice.index_usize args 0#usize
          let label ← BeamcCore.Lift.ssa.lift.label_of ba2
          let (r1, self2) ← FnLift.test self1 input (.TestArity count) operands label index
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | .Continue _ => ok (core.result.Result.Ok (), self2)
          | .Break residual =>
            let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame CompileError) residual
            ok (err, self2)
        | .Break residual =>
          let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame CompileError) residual
          ok (err, self1)) = _
      simp only [TypeGuard.operation, singletonArgument] at test
      simp [readSource, read, readArity, BeamcCore.Lift.ssa.lift.uval, lift, readFail,
        BeamcCore.Lift.ssa.lift.label_of, test, core.result.Result.Insts.CoreOpsTry.branch]
  unfold FnLift.lift_instr
  rw [indexed, bind_ok, opcode]
  cases guard
  all_goals
    change (do
      let (outcome, next) ← FnLift.lift_guard state input args _ index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch outcome
      match flow with
      | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame CompileError) residual
        ok (err, next)) = _
    rw [guardRun]
    change Std.bind (ok (core.result.Result.Ok (), after)) _ = _
    rw [bind_ok]
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
    rw [bind_ok]

/-- The extracted guard emitter projects to exactly the singleton test and
condition slot used by its conditional edge. -/
theorem type_guard_instruction {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {names : CoreToFullSsa.ExtCtx} {guard : TypeGuard}
    {condition subject : ssa.ValId} {instruction : ssa.SsaInstr}
    (emitted : ssa.lift.result_primitive condition guard.operation (singletonArgument subject)
      none = ok instruction) :
    LiftSsaExt.instr names f base entry instruction link =
      some (.primitive guard.primitive [CoreToFullSsa.operand entry subject]
        [CoreToFullSsa.slot entry condition] none) := by
  obtain ⟨dsts, rfl, outputs⟩ := LiftControl.result_primitive_spec emitted
  cases guard
  all_goals
    change some (LiftSsaExt.Block.primitive _
      ((singletonArgument subject).val.map (CoreToFullSsa.operand entry))
      (dsts.val.map (CoreToFullSsa.slot entry)) none) = _
    rw [singletonArgument_values, outputs]
    rfl


structure SourceGuard where
  guard : TypeGuard
  subject : FullBeam.Src
  failure : Nat

private def decodeTypeGuardKind (ins : beam.BeamInstr) : Option (TypeGuard × Nat) :=
  match ins.opcode.val with
  | 48 => some (.atom, 2)
  | 52 => some (.nil, 2)
  | 56 => some (.nonemptyList, 2)
  | 57 => some (.tuple, 2)
  | 58 => do
    let .Unsigned arity ← ins.args.val[2]? | none
    if arity.val ≤ U32.max then some (.tupleArity arity, 3) else none
  | _ => none

/-- Decode the production type guards whose source semantics extend the
frozen FullBEAM instruction set. -/
def decodeTypeGuard (ctx : Frontend.Context) (ins : beam.BeamInstr) : Option SourceGuard := do
  let (guard, count) ← decodeTypeGuardKind ins
  if ins.args.val.length != count then none else
  let subject ← ctx.src (← ins.args.val[1]?)
  let failure ← (← ctx.failTarget (← ins.args.val[0]?))
  return ⟨guard, subject, failure⟩

/-- The source decoder accepts a tuple-arity test only when its production
cast preserves the encoded arity and all three operands are present. -/
theorem decoded_tuple_arity {ctx : Frontend.Context} {ins : beam.BeamInstr} {arity : U64}
    {guard : SourceGuard} (opcode : ins.opcode.val = 58)
    (arityAt : ins.args.val[2]? = some (.Unsigned arity))
    (decoded : decodeTypeGuard ctx ins = some guard) :
    ins.args.val.length = 3 ∧ (UScalar.cast .U32 arity).val = arity.val := by
  have bounded : arity.val ≤ U32.max := by
    by_contra outside
    simp [decodeTypeGuard, decodeTypeGuardKind, opcode, arityAt, outside] at decoded
  have operands : ins.args.val.length = 3 := by
    by_contra wrongLength
    simp [decodeTypeGuard, decodeTypeGuardKind, opcode, arityAt, bounded, wrongLength] at decoded
  refine ⟨operands, UScalar.cast_val_mod_pow_of_inBounds_eq .U32 arity ?_⟩
  rw [U32.max_eq] at bounded
  exact Nat.lt_succ_of_le bounded

theorem decoded_type_guard_cast {ctx : Frontend.Context} {ins : beam.BeamInstr} {guard : SourceGuard}
    (decoded : decodeTypeGuard ctx ins = some guard) : guard.guard.CastSound := by
  have actual := decoded
  unfold decodeTypeGuard at actual
  obtain ⟨⟨kind, width⟩, op, rest⟩ := Option.bind_eq_some_iff.mp actual
  have kindEq : guard.guard = kind := by
    by_cases widthOk : ins.args.val.length = width
    · simp [widthOk, Option.bind_eq_some_iff] at rest
      obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := rest
      rfl
    · simp [widthOk] at rest
  rw [kindEq]
  unfold decodeTypeGuardKind at op
  split at op
  · obtain rfl := (Prod.mk.inj (Option.some.inj op)).1
    trivial
  · obtain rfl := (Prod.mk.inj (Option.some.inj op)).1
    trivial
  · obtain rfl := (Prod.mk.inj (Option.some.inj op)).1
    trivial
  · obtain rfl := (Prod.mk.inj (Option.some.inj op)).1
    trivial
  · rename_i opcode
    obtain ⟨operand, atOperand, op⟩ := Option.bind_eq_some_iff.mp op
    cases operand <;> simp only at op
    all_goals try cases op
    rename_i arity
    split at op
    · obtain rfl := (Prod.mk.inj (Option.some.inj op)).1
      exact (decoded_tuple_arity opcode atOperand decoded).2
    · cases op
  · cases op

def SourceGuard.step (runtime : Runtime World) (source : State World)
    (instruction : SourceGuard) : TracedStep (State World) :=
  match instruction.subject.read source.frame.regs with
  | none => .stuck
  | some value =>
    if instruction.guard.defined value then
      if instruction.guard.test value then .next [] source.advance
      else jump runtime source instruction.failure
    else .stuck

/-- Source data instructions without a single reference-machine primitive.
Their operands are read before any destination is assigned. -/
inductive SourceDataOp where
  | makeCons
  | splitCons
  | swap

structure SourceData where
  op : SourceDataOp
  args : List FullBeam.Src
  writes : List Nat

def SourceDataOp.eval : SourceDataOp → List FullVal → Option (List FullVal)
  | .makeCons, [head, tail] => some [.cons head tail]
  | .splitCons, [.cons head tail] => some [head, tail]
  | .swap, [left, right] => some [right, left]
  | _, _ => none

def SourceData.step (instruction : SourceData) (state : State World) : TracedStep (State World) :=
  match do
      let operands ← instruction.args.mapM (FullBeam.Src.read state.frame.regs)
      let results ← instruction.op.eval operands
      state.frame.regs.writeMany instruction.writes results with
  | some regs => .next [] (state.advance.withRegs regs)
  | none => .stuck

def decodeData (ctx : Frontend.Context) (ins : beam.BeamInstr) : Option SourceData :=
  match ins.opcode.val, ins.args.val with
  | 69, [head, tail, dst] =>
    return ⟨.makeCons, [← ctx.src head, ← ctx.src tail], [← Frontend.register dst]⟩
  | 65, [src, head, tail] =>
    return ⟨.splitCons, [← ctx.src src], [← Frontend.register head, ← Frontend.register tail]⟩
  | 169, [left, right] => do
    let left ← Frontend.register left
    let right ← Frontend.register right
    return ⟨.swap, [.reg left, .reg right], [left, right]⟩
  | _, _ => none

structure SourceSelect where
  kind : ssa.SwitchKind
  operand : FullBeam.Src
  cases : List (FullBeam.Src × Nat)
  fallback : Nat

def SourceSelect.readCases (select : SourceSelect) (regs : RegFile) :
    Option (List (FullVal × Nat)) :=
  select.cases.mapM fun (key, pc) => (key.read regs).map (·, pc)

def SourceSelect.step (select : SourceSelect) (runtime : Runtime World) (state : State World) :
    TracedStep (State World) :=
  match select.operand.read state.frame.regs, select.readCases state.frame.regs with
  | some value, some cases =>
    jump runtime state (LiftSsaExt.selectDestination select.kind value cases select.fallback)
  | _, _ => .stuck

-- The production scanner consumes pairs and ignores a trailing unpaired entry.
private def selectCases (ctx : Frontend.Context) : List beam.BeamArg →
    Option (List (FullBeam.Src × Nat))
  | key :: label :: tail => do
    return ((← ctx.src key), (← ctx.jumpTarget label)) :: (← selectCases ctx tail)
  | _ => some []

/-- The case list decodes when every key (even position, with a label after it) is a source and
every label (odd position) a jump target. -/
theorem selectCases_isSome (ctx : Frontend.Context) : ∀ (l : List beam.BeamArg),
    (∀ (m : Nat) (a : beam.BeamArg), m % 2 = 0 → m + 1 < l.length → l[m]? = some a → (ctx.src a).isSome) →
    (∀ (m : Nat) (a : beam.BeamArg), m % 2 = 1 → l[m]? = some a → (ctx.jumpTarget a).isSome) →
    (selectCases ctx l).isSome
  | [], _, _ => by simp [selectCases]
  | [_], _, _ => by simp [selectCases]
  | key :: label :: tail, keys, labels => by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (keys 0 key rfl (by simp) rfl)
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (labels 1 label rfl rfl)
    have rest := selectCases_isSome ctx tail
      (fun m a even inside at' => keys (m + 2) a (by omega) (by simp; omega) (by simpa using at'))
      (fun m a odd at' => labels (m + 2) a (by omega) (by simpa using at'))
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp rest
    simp [selectCases, hk, hp, hcs]

def decodeSelect (ctx : Frontend.Context) (ins : beam.BeamInstr) : Option SourceSelect := do
  let kind ← match ins.opcode.val with
    | 59 => some ssa.SwitchKind.Exact
    | 60 => some ssa.SwitchKind.TupleArity
    | _ => none
  let value :: fail :: .List entries :: _ := ins.args.val | none
  return ⟨kind, ← ctx.src value, ← selectCases ctx entries.val, ← ctx.jumpTarget fail⟩

/-- Fixed exception reasons use either an atom or a two-field tagged tuple. -/
inductive SourceRaise where
  | atom (tag : Nat)
  | tagged (tag : Nat) (operand : FullBeam.Src)

def SourceRaise.reason (instruction : SourceRaise) (regs : RegFile) : Option FullVal :=
  match instruction with
  | .atom tag => some (.atom tag)
  | .tagged tag arg => (arg.read regs).map fun value => .tuple [.atom tag, value]

def SourceRaise.step (instruction : SourceRaise) (state : State World) :
    TracedStep (State World) :=
  match instruction.reason state.frame.regs with
  | some reason => state.raise ⟨.error, reason, .nil⟩
  | none => .stuck

def decodeRaise (ctx : Frontend.Context) (ins : beam.BeamInstr) : Option SourceRaise :=
  let tagged (tag : U32) := do
    let arg ← ins.args.val[0]?
    return SourceRaise.tagged tag.val (← ctx.src arg)
  match ins.opcode.val with
  | 72 => tagged beamc_core.abi.ATOM_BADMATCH
  | 73 => some (.atom beamc_core.abi.ATOM_IF_CLAUSE.val)
  | 74 => tagged beamc_core.abi.ATOM_CASE_CLAUSE
  | 180 => tagged beamc_core.abi.ATOM_BADRECORD
  | _ => none

-- F-A: frame management (OTP 29.1.2)

/-- `trim N Remaining` (genop 136, `genop.tab:493-496`) drops the N lowest Y
slots of the frame: the loader keeps only `i_trim N` (`emu/ops.tab:135`), whose
body is `E += N` (`emu/instrs.tab:593-604`). The remaining slots are renumbered,
y(i) becoming the old y(i + N), and the frame holds `Remaining` slots
(`beam_validator.erl:620-626` requires `N + Remaining` to be the frame size).
The validator renumbers uninitialized slots as well (`trim_stack`,
`beam_validator.erl:2046-2060`), so a slot is copied with its absence. Y slots
occupy `[1024, 2048)` of the register file (`Frontend.register`); X registers
and the scratch slots above are untouched. The whole Y window shifts down by N
(`E += N` moves every slot, not only the `Remaining` ones): slots at or above
`Remaining` are outside the frame, the validator never lets them be read, and
a slot whose old slot `i + N` lies past the window becomes absent. -/
structure SourceTrim where
  count : Nat
  remaining : Nat

def SourceTrim.regs (instruction : SourceTrim) (regs : RegFile) : RegFile := fun slot =>
  if 1024 ≤ slot ∧ slot < 2048 then
    if slot + instruction.count < 2048 then regs (slot + instruction.count) else none
  else regs slot

/-- A handler's catch tag lives in its Y slot, so the window shift renumbers it too: a tag in
y(j) with `j ≥ N` is in y(j - N) after `trim N` (`E += N`), which is the slot the later `try_end`,
`try_case` and `catch_end` name (`beam_validator` checks them against the trimmed frame). A tag in
y(j) with `j < N` would be trimmed away: OTP's validator rejects that, and so does the lifter
(`apply_stack` fails when a row's slot is below N, `ssa/lift.rs:1660`), so this branch is
unreachable in the reference machine and the handler is left unchanged. -/
def SourceTrim.handler (instruction : SourceTrim) (handler : Handler) : Handler :=
  if 1024 + instruction.count ≤ handler.slot then { handler with slot := handler.slot - instruction.count }
  else handler

/-- The frame after `trim N`: the Y window shifts down by N (`SourceTrim.regs`), and so do the
catch tags of the active handlers and of a caught exception's handler (between landing and
`catch_end` the tag is still in its Y slot). -/
def SourceTrim.shift (instruction : SourceTrim) (frame : Frame) : Frame :=
  { frame with
    regs := instruction.regs frame.regs
    handlers := frame.handlers.map instruction.handler
    caught := frame.caught.map fun caught => (instruction.handler caught.1, caught.2) }

def SourceTrim.step (instruction : SourceTrim) (state : State World) : TracedStep (State World) :=
  .next [] { state.advance with frame := instruction.shift state.advance.frame }

/-- The frame has at most 1024 Y slots (`Frontend.register`). -/
def decodeTrim (ins : beam.BeamInstr) : Option SourceTrim :=
  match ins.opcode.val, ins.args.val with
  | 136, [.Unsigned count, .Unsigned remaining] =>
    if count.val + remaining.val ≤ 1024 then some ⟨count.val, remaining.val⟩ else none
  | _, _ => none

/-- Example of the renumbering: after `trim N Remaining`, Y register i
(slot `1024 + i`, see `Frontend.register`) holds what Y register `i + N` held,
for every `i` with `i + N` inside the window (in particular every `i < Remaining`). -/
theorem SourceTrim.regs_kept (instruction : SourceTrim) (regs : RegFile) {i : Nat}
    (inside : i + instruction.count < 1024) :
    instruction.regs regs (1024 + i) = regs (1024 + (i + instruction.count)) := by
  simp only [SourceTrim.regs]
  rw [if_pos ⟨by omega, by omega⟩, if_pos (by omega), Nat.add_assoc]

/-- A Y register whose old slot `i + N` lies past the window is absent. -/
theorem SourceTrim.regs_dropped (instruction : SourceTrim) (regs : RegFile) {i : Nat}
    (outside : 1024 ≤ i + instruction.count) (bounded : i < 1024) :
    instruction.regs regs (1024 + i) = none := by
  simp only [SourceTrim.regs]
  rw [if_pos ⟨by omega, by omega⟩, if_neg (by omega)]

/-- X registers and slots above the Y window are unchanged. -/
theorem SourceTrim.regs_other (instruction : SourceTrim) (regs : RegFile) {slot : Nat}
    (outside : slot < 1024 ∨ 2048 ≤ slot) :
    instruction.regs regs slot = regs slot := by
  simp only [SourceTrim.regs]
  rw [if_neg (by omega)]

theorem register_yreg (r : U32) (bounded : r.val < 1024) :
    Frontend.register (.YReg r) = some (1024 + r.val) := by
  simp [Frontend.register, bounded]

inductive SourceInstruction where
  | reference (instruction : FullBeam.Instr)
  | guard (instruction : SourceGuard)
  | data (instruction : SourceData)
  | select (instruction : SourceSelect)
  | raise (instruction : SourceRaise)
  | missingClosure
  | tailClosure (fn : FullBeam.Src) (args : List FullBeam.Src)
  -- F-A: frame management
  | trim (instruction : SourceTrim)

def lowerSource (ctx : Frontend.Context) (pc : Nat) (ins : beam.BeamInstr) :
    Option (List SourceInstruction) :=
  match Frontend.lowerInstruction ctx pc ins with
  | some instructions => some (instructions.map SourceInstruction.reference)
  | none =>
    match decodeTypeGuard ctx ins with
    | some guard => some [.guard guard]
    | none =>
      match decodeData ctx ins with
      | some data => some [.data data]
      | none =>
        match decodeSelect ctx ins with
        | some select => some [.select select]
        | none =>
          match decodeRaise ctx ins with
          | some instruction => some [.raise instruction]
          | none => (decodeTrim ins).map fun instruction => [.trim instruction]

def sourcePieces (ctx : Frontend.Context) : Option (List (List SourceInstruction)) :=
  ctx.module.code.val.zipIdx.mapM fun (ins, index) => do
    let pc ← ctx.offsets[index]?
    lowerSource ctx pc ins

private theorem lowered_guard_cast {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {row : List SourceInstruction} {guard : SourceGuard}
    (lowered : lowerSource ctx pc ins = some row) (member : .guard guard ∈ row) :
    guard.guard.CastSound := by
  unfold lowerSource at lowered
  split at lowered
  · cases lowered
    simp at member
  · split at lowered
    · rename_i actual decoded
      cases lowered
      have same : guard = actual := by simpa using member
      subst actual
      exact decoded_type_guard_cast decoded
    · split at lowered
      · cases lowered
        simp at member
      · split at lowered
        · cases lowered
          simp at member
        · split at lowered
          · cases lowered
            simp at member
          · obtain ⟨instruction, _, lower⟩ := Option.map_eq_some_iff.mp lowered
            cases lower
            simp at member

private theorem source_pieces_guard_cast {ctx : Frontend.Context}
    {pieces : List (List SourceInstruction)} {guard : SourceGuard}
    (lowered : sourcePieces ctx = some pieces) (member : .guard guard ∈ pieces.flatten) :
    guard.guard.CastSound := by
  unfold sourcePieces at lowered
  have paired := List.mapM_eq_some_iff_forall₂.mp lowered
  clear lowered
  generalize ctx.module.code.val.zipIdx = inputs at paired
  induction paired with
  | nil => simp at member
  | @cons input row inputs rows first _ ih =>
    rcases List.mem_append.mp member with inRow | inRest
    · obtain ⟨pc, _, decoded⟩ := Option.bind_eq_some_iff.mp first
      exact lowered_guard_cast (pc := pc) (ins := input.1) decoded inRow
    · exact ih inRest

inductive SourceProgram where
  | reference (program : FullBeam.Program)
  | extended (tables : FullBeam.Program) (code : Nat → Array SourceInstruction)

local elab "sourceLowering%" helper:ident : term => do
  let moduleName := `BeamcProofs.Frontend.DecodeToFullBeam
  let qualified := `BeamcProofs.Frontend |>.append helper.getId
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName qualified)

private def extendedModule (link : Frontend.Linkage) (module : beam.BeamModule)
    (literals : List (Option FullVal)) : Option SourceProgram := do
  if !Frontend.tablesAccepted module then none else
    let ctx ← Frontend.moduleContext link module literals
    let rows ← sourcePieces ctx
    let exports ← (sourceLowering% exportEntries) ctx
    let funs ← (sourceLowering% localFunEntries) ctx
    if ¬ (exports.map Prod.fst).Nodup then none else
      let code := rows.flatten.toArray
      let tables : FullBeam.Program := {
        code := fun _ => #[]
        atomTable := link.names
        funs := fun m i => if m = ctx.modAtom then funs.lookup i else none
        -- A builtin before the module's own export of the name, as in `projectModule` (#1352).
        exports := fun m n a =>
          if link.builtin m n a then .builtin
          else if m = ctx.modAtom then
            match exports.toArray.findSome? (fun (key, pc) =>
              if key = (n, a) then some pc else none) with
            | some pc => .function pc
            | none => .undefined
          else .undefined
      }
      return .extended tables (fun m => if m = ctx.modAtom then code else #[])

/-- Recognized type guards extend only the source instruction decoder.
Functions, exports and offsets use the existing front-end tables. -/
def projectSource (link : Frontend.Linkage) (module : beam.BeamModule)
    (literals : List (Option FullVal)) : Option SourceProgram :=
  match Frontend.projectModule link module literals with
  | some original => some (.reference original)
  | none => extendedModule link module literals

/-- **A module projects** (through the reference projection, or else the extended source) when its
tables are accepted, every instruction lowers under `lowerSource`, and its export / local fun
tables build (`Frontend.moduleTables_some`). -/
theorem projectSource_isSome {link : Frontend.Linkage} {module : beam.BeamModule}
    {literals : List (Option FullVal)} {ctx : Frontend.Context}
    (accepted : Frontend.tablesAccepted module = true)
    (hctx : Frontend.moduleContext link module literals = some ctx)
    (pieces : (sourcePieces ctx).isSome)
    (tables : ∃ entries fs, (sourceLowering% exportEntries) ctx = some entries ∧
      (sourceLowering% localFunEntries) ctx = some fs ∧ (List.map Prod.fst entries).Nodup) :
    (projectSource link module literals).isSome := by
  unfold projectSource
  split
  · rfl
  · obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp pieces
    obtain ⟨entries, fs, he, hf, nd⟩ := tables
    simp [extendedModule, accepted, hctx, hps, he, hf, nd]

theorem project_source_reference {link : Frontend.Linkage} {module : beam.BeamModule}
    {literals : List (Option FullVal)} {p : FullBeam.Program}
    (projected : Frontend.projectModule link module literals = some p) :
    projectSource link module literals = some (.reference p) := by
  simp [projectSource, projected]

theorem project_source_fetch {link : Frontend.Linkage} {module : beam.BeamModule}
    {literals : List (Option FullVal)} {tables : FullBeam.Program}
    {code : Nat → Array SourceInstruction} {ctx : Frontend.Context}
    {pieces : List (List SourceInstruction)} {pc : Nat} {op : SourceInstruction}
    (projected : projectSource link module literals = some (.extended tables code))
    (context : Frontend.moduleContext link module literals = some ctx)
    (lowered : sourcePieces ctx = some pieces)
    (atIndex : pieces.flatten[pc]? = some op) :
    (code ctx.modAtom)[pc]? = some op := by
  unfold projectSource at projected
  split at projected
  · cases projected
  unfold extendedModule at projected
  split at projected
  · cases projected
  obtain ⟨actualCtx, ctxAt, projected⟩ := Option.bind_eq_some_iff.mp projected
  rw [context] at ctxAt
  obtain rfl := Option.some.inj ctxAt
  obtain ⟨actual, rows, finished⟩ := Option.bind_eq_some_iff.mp projected
  change sourcePieces ctx = some actual at rows
  rw [lowered] at rows
  obtain rfl := Option.some.inj rows
  obtain ⟨_, _, finished⟩ := Option.bind_eq_some_iff.mp finished
  obtain ⟨_, _, finished⟩ := Option.bind_eq_some_iff.mp finished
  split at finished
  · cases finished
  have result := (SourceProgram.extended.inj (Option.some.inj finished)).2
  rw [← result]
  simpa using atIndex

def sourceStep (runtime : Runtime World) (program : SourceProgram)
    (source : State World) : TracedStep (State World) :=
  match program with
  | .reference old => FullBeam.step runtime old source
  | .extended tables code =>
    match (code source.currentModule)[source.frame.point.pc]? with
    | some (.reference ins) => FullBeam.exec runtime tables source ins
    | some (.guard guard) => guard.step runtime source
    | some (.data instruction) => instruction.step source
    | some (.select instruction) => instruction.step runtime source
    | some (.raise instruction) => instruction.step source
    | some (.tailClosure fn args) =>
      -- Preserve ordinary source behavior under a handler. Compiled tail
      -- sites require an empty handler stack.
      FullBeam.exec runtime tables source (.callFun fn args
        (if source.frame.handlers.isEmpty then .tail else .keep 0))
    | some (.trim instruction) => instruction.step source
    | some .missingClosure | none => .stuck

theorem source_step_reference (runtime : Runtime World) (p : FullBeam.Program) (s : State World) :
    sourceStep runtime (.reference p) s = FullBeam.step runtime p s := rfl

def SourceProgram.fetch (program : SourceProgram) (point : Point) : Option SourceInstruction :=
  match program with
  | .reference old => (old.code point.modAtom)[point.pc]?.map SourceInstruction.reference
  | .extended _ code => (code point.modAtom)[point.pc]?

theorem source_fetch_guard (runtime : Runtime World) (p : SourceProgram) (s : State World)
    {instruction : SourceGuard} (fetched : p.fetch s.frame.point = some (.guard instruction)) :
    sourceStep runtime p s = instruction.step runtime s := by
  cases p with
  | reference => simp [SourceProgram.fetch, Option.map_eq_some_iff] at fetched
  | extended tables code =>
    change (code s.currentModule)[s.frame.point.pc]? = some (.guard instruction) at fetched
    simp only [sourceStep, fetched]

theorem source_fetch_data (runtime : Runtime World) (p : SourceProgram) (state : State World)
    {instruction : SourceData} (fetched : p.fetch state.frame.point = some (.data instruction)) :
    sourceStep runtime p state = instruction.step state := by
  cases p with
  | reference =>
    simp [SourceProgram.fetch, Option.map_eq_some_iff] at fetched
  | extended tables code =>
    change (code state.currentModule)[state.frame.point.pc]? = some (.data instruction) at fetched
    simp only [sourceStep, fetched]

theorem source_fetch_select (runtime : Runtime World) (p : SourceProgram) (s : State World)
    {instruction : SourceSelect} (fetched : p.fetch s.frame.point = some (.select instruction)) :
    sourceStep runtime p s = instruction.step runtime s := by
  cases p with
  | reference => simp [SourceProgram.fetch, Option.map_eq_some_iff] at fetched
  | extended tables code =>
    change (code s.currentModule)[s.frame.point.pc]? = some (.select instruction) at fetched
    simp only [sourceStep, fetched]

theorem source_fetch_raise (runtime : Runtime World) (p : SourceProgram) (s : State World)
    {instruction : SourceRaise} (fetched : p.fetch s.frame.point = some (.raise instruction)) :
    sourceStep runtime p s = instruction.step s := by
  cases p with
  | reference => simp [SourceProgram.fetch, Option.map_eq_some_iff] at fetched
  | extended tables code =>
    change (code s.currentModule)[s.frame.point.pc]? = some (.raise instruction) at fetched
    simp only [sourceStep, fetched]

theorem source_fetch_trim (runtime : Runtime World) (p : SourceProgram) (s : State World)
    {instruction : SourceTrim} (fetched : p.fetch s.frame.point = some (.trim instruction)) :
    sourceStep runtime p s = instruction.step s := by
  cases p with
  | reference => simp [SourceProgram.fetch, Option.map_eq_some_iff] at fetched
  | extended tables code =>
    change (code s.currentModule)[s.frame.point.pc]? = some (.trim instruction) at fetched
    simp only [sourceStep, fetched]

def SourceProgram.tables : SourceProgram → FullBeam.Program
  | .reference code | .extended code _ => code

/-- A projected module's export table names a registered builtin `.builtin` (#1352). -/
theorem projectSource_exports_builtin {link : Frontend.Linkage} {mod : beam.BeamModule}
    {literals : List (Option FullVal)} {p : LiftGuard.SourceProgram}
    (projected : projectSource link mod literals = some p) {m n a : Nat}
    (builtin : link.builtin m n a = true) : p.tables.exports m n a = .builtin := by
  unfold projectSource at projected
  split at projected
  · rename_i original reference
    cases projected
    unfold Frontend.projectModule at reference
    split at reference
    · cases reference
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at reference
    obtain ⟨_, _, _, _, _, _, _, _, reference⟩ := reference
    split at reference
    · cases reference
    simp only [Option.pure_def, Option.some.injEq] at reference
    subst reference
    simp [SourceProgram.tables, builtin]
  · unfold extendedModule at projected
    split at projected
    · cases projected
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
    obtain ⟨_, _, _, _, _, _, _, _, projected⟩ := projected
    split at projected
    · cases projected
    simp only [Option.pure_def, Option.some.injEq] at projected
    subst projected
    simp [SourceProgram.tables, builtin]

/-- A projected module's export table names a function only for a name the runtime registers no
builtin of (both projections check `link.builtin` first, #1352). -/
theorem projectSource_function_not_builtin {link : Frontend.Linkage} {mod : beam.BeamModule}
    {literals : List (Option FullVal)} {p : SourceProgram}
    (projected : projectSource link mod literals = some p) {m n a pc : Nat}
    (exported : p.tables.exports m n a = .function pc) : link.builtin m n a = false := by
  cases h : link.builtin m n a
  · rfl
  · rw [projectSource_exports_builtin projected h] at exported
    cases exported


theorem source_fetch_tail_closure (runtime : Runtime World) (p : SourceProgram) (s : State World)
    {fn : FullBeam.Src} {args : List FullBeam.Src}
    (fetched : p.fetch s.frame.point = some (.tailClosure fn args)) (clear : s.frame.handlers = []) :
    sourceStep runtime p s = FullBeam.exec runtime p.tables s (.callFun fn args .tail) := by
  cases p with
  | reference => simp [SourceProgram.fetch, Option.map_eq_some_iff] at fetched
  | extended tables code =>
    change (code s.currentModule)[s.frame.point.pc]? = some (.tailClosure fn args) at fetched
    simp only [sourceStep, SourceProgram.tables, fetched, clear, List.isEmpty_nil, ite_true]

/-- The cast needed by a target guard follows from source projection. -/
theorem project_source_guard_cast {link : Frontend.Linkage} {module : beam.BeamModule}
    {literals : List (Option FullVal)} {program : SourceProgram} {point : Point}
    {guard : SourceGuard} (projected : projectSource link module literals = some program)
    (fetched : program.fetch point = some (.guard guard)) : guard.guard.CastSound := by
  unfold projectSource at projected
  split at projected
  · cases projected
    simp [SourceProgram.fetch, Option.map_eq_some_iff] at fetched
  unfold extendedModule at projected
  split at projected
  · cases projected
  obtain ⟨ctx, _, projected⟩ := Option.bind_eq_some_iff.mp projected
  obtain ⟨pieces, lowered, projected⟩ := Option.bind_eq_some_iff.mp projected
  obtain ⟨_, _, projected⟩ := Option.bind_eq_some_iff.mp projected
  obtain ⟨_, _, projected⟩ := Option.bind_eq_some_iff.mp projected
  split at projected
  · cases projected
  · cases projected
    by_cases atModule : point.modAtom = ctx.modAtom
    · have present : pieces.flatten[point.pc]? = some (.guard guard) := by
        simpa [SourceProgram.fetch, atModule] using fetched
      exact source_pieces_guard_cast lowered (List.mem_of_getElem? present)
    · simp [SourceProgram.fetch, atModule] at fetched

theorem source_fetch_reference (runtime : Runtime World) (p : SourceProgram) (s : State World)
    {ins : FullBeam.Instr} (fetched : p.fetch s.frame.point = some (.reference ins)) :
    sourceStep runtime p s = FullBeam.exec runtime p.tables s ins := by
  cases p with
  | reference old =>
    obtain ⟨found, atCode, equal⟩ := Option.map_eq_some_iff.mp fetched
    obtain rfl := SourceInstruction.reference.inj equal
    simp [sourceStep, FullBeam.step, State.currentModule, atCode, SourceProgram.tables]
  | extended tables code => simp [sourceStep, SourceProgram.tables, State.currentModule,
      show (code s.frame.point.modAtom)[s.frame.point.pc]? = _ from fetched]

/-- The additive source guard and its two target operations use the same
decision for any operand value, with independent source and target slots. -/
theorem type_guard_steps (runtime : Runtime World) (tables : FullSsa.Program)
    (blocks : Nat → Array LiftSsaExt.Block) (source target : State World)
    (guard : SourceGuard) (castSound : guard.guard.CastSound)
    {operand : FullSsa.Operand} {subject : FullVal}
    {dst : Nat} {yes no : FullSsa.Edge}
    (typeAt : (blocks target.currentModule)[target.frame.point.pc]? =
      some (.primitive guard.guard.primitive [operand] [dst] none))
    (branchAt : (blocks target.currentModule)[target.frame.point.pc + 1]? =
      some (.reference (.control (.condBr (.param (dst + 1)) yes no))))
    (sourceRead : guard.subject.read source.frame.regs = some subject)
    (defined : guard.guard.defined subject = true)
    (targetRead : operand.read target.frame.regs = some subject)
    (sourceForward : source.frame.point.pc < guard.failure)
    (targetForward : ∀ passes : Bool,
      target.frame.point.pc + 1 < (if passes then yes else no).target)
    (readEdge : ∀ passes : Bool, ∃ values,
      (if passes then yes else no).arguments.mapM (fun (slot, argument) =>
        (argument.read (target.frame.regs.write dst (.bool passes))).map (slot, ·)) = some values) :
    ∃ (passes : Bool) (values : List (Nat × FullVal)),
      guard.step runtime source = .next [] (if passes then source.advance else source.atPc guard.failure) ∧
      ProgramSimulation.Steps (LiftSsaExt.step runtime (.extended tables blocks)) target []
        ((target.withRegs (values.foldl (fun regs (slot, value) => regs.write slot value)
          (target.frame.regs.write dst (.bool passes)))).atPc (if passes then yes else no).target) := by
  let passes := guard.guard.test subject
  have targetEval := guard.guard.target_eval castSound runtime target.currentModule target.process subject
    defined
  obtain ⟨values, arguments⟩ := readEdge passes
  refine ⟨passes, values, ?_, LiftSsaExt.boolean_branch_steps runtime tables blocks target
    typeAt branchAt (by simp [targetRead]) targetEval (targetForward passes) arguments⟩
  by_cases decision : guard.guard.test subject = true <;>
    simp [SourceGuard.step, sourceRead, defined, passes, jump, Nat.not_le.mpr sourceForward, decision]

/-- The last tested value and its branch retain consecutive PCs through
compaction and whole-program projection. The branch arguments and arm
order come from the actual compactor and linker. -/
theorem linked_guard_site {p : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {code : Nat → Array LiftSsaExt.Block}
    {f : ssa.SsaFunction} {blocks : alloc.vec.Vec ssa.SsaBlock}
    (installed : f ∈ p.functions.val)
    (projected : LiftSsaExt.program p external = some (.extended tables code))
    (fits : blocks.val.length < ssa.verify.NONE.val)
    (compacted : ssa.verify.compact_and_mark_loops_core blocks = ok (.Ok f.blocks))
    {blockIndex instrIndex : Nat} {original : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {condition : ssa.ValId} {yes no : ssa.BlockId} {yesArgs noArgs : alloc.vec.Vec ssa.ValId}
    (row : blocks.val[blockIndex]? = some original)
    (reached : LiftReachability.Reachable blocks blockIndex)
    (read : original.instrs.val[instrIndex]? = some instruction)
    (last : instrIndex + 1 = original.instrs.val.length)
    (noEdge : ssa.verify.instr_edge instruction = ok none)
    (branch : original.term = .Branch condition yes yesArgs no noArgs) :
    ∃ (pc base : Nat) (entry : List ssa.ValId) (actual : LiftSsaExt.Block)
      (yesEdge noEdge : FullSsa.Edge) (yesDense noDense : U32),
      LiftSsaExt.instr (.ofProgram p) f base entry instruction (CoreToFullSsa.programLink p) =
        some actual ∧
      CoreToFullSsa.edge f base entry yesDense yesArgs.val = some yesEdge ∧
      CoreToFullSsa.edge f base entry noDense noArgs.val = some noEdge ∧
      (code f.mod_atom.val)[pc]? = some actual ∧
      (code f.mod_atom.val)[pc + 1]? =
        some (.reference (.control (.condBr (CoreToFullSsa.operand entry condition) yesEdge noEdge))) := by
  obtain ⟨dense, yesDense, noDense, final, index, finalRow, finalRead, finalLast, finalBranch⟩ :=
    LiftCfgSim.compacted_guard_block fits compacted row reached read last noEdge branch
  obtain ⟨base, entry, actual, term, translated, exit, atCode, atTerm⟩ :=
    LiftSsaExt.linked_block projected installed finalRow finalRead
  change LiftSsaExt.instr (.ofProgram p) f base entry instruction (CoreToFullSsa.programLink p) =
    some actual at translated
  change (code f.mod_atom.val)[CoreToFullSsa.blockPc f base dense.val + index]? = some actual at atCode
  change (code f.mod_atom.val)[CoreToFullSsa.blockPc f base dense.val + final.instrs.val.length]? =
    some term at atTerm
  rw [finalBranch] at exit
  simp only [LiftSsaExt.termBlock] at exit
  obtain ⟨referenceTerm, refRun, refBlock⟩ := Option.map_eq_some_iff.mp exit
  subst term
  change (do
    let yesEdge ← CoreToFullSsa.edge f base entry yesDense yesArgs.val
    let noEdge ← CoreToFullSsa.edge f base entry noDense noArgs.val
    some (FullSsa.Term.condBr (CoreToFullSsa.operand entry condition) yesEdge noEdge)) = some referenceTerm at refRun
  obtain ⟨yesEdge, yesRun, exit⟩ := Option.bind_eq_some_iff.mp refRun
  obtain ⟨noEdge, noRun, exit⟩ := Option.bind_eq_some_iff.mp exit
  rw [← Option.some.inj exit, ← finalLast, ← Nat.add_assoc] at atTerm
  exact ⟨CoreToFullSsa.blockPc f base dense.val + index, base, entry, actual,
    yesEdge, noEdge, yesDense, noDense, translated, yesRun, noRun, atCode, atTerm⟩

/-- A production type-guard emission yields the boolean and branch fetches
for the real linked states, without a target-layout premise. -/
theorem linked_type_guard_site {p : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {code : Nat → Array LiftSsaExt.Block}
    {f : ssa.SsaFunction} {blocks : alloc.vec.Vec ssa.SsaBlock}
    (installed : f ∈ p.functions.val)
    (projected : LiftSsaExt.program p external = some (.extended tables code))
    (fits : blocks.val.length < ssa.verify.NONE.val)
    (compacted : ssa.verify.compact_and_mark_loops_core blocks = ok (.Ok f.blocks))
    {i index : Nat} {original : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {guard : TypeGuard} {condition subject : ssa.ValId}
    {yes no : ssa.BlockId} {yesArgs noArgs : alloc.vec.Vec ssa.ValId}
    (row : blocks.val[i]? = some original) (reached : LiftReachability.Reachable blocks i)
    (read : original.instrs.val[index]? = some instruction)
    (last : index + 1 = original.instrs.val.length)
    (emitted : ssa.lift.result_primitive condition guard.operation (singletonArgument subject)
      none = ok instruction)
    (branch : original.term = .Branch condition yes yesArgs no noArgs) :
    ∃ (pc : Nat) (entry : List ssa.ValId) (yesEdge noEdge : FullSsa.Edge),
      (code f.mod_atom.val)[pc]? = some (.primitive guard.primitive
        [CoreToFullSsa.operand entry subject] [CoreToFullSsa.slot entry condition] none) ∧
      (code f.mod_atom.val)[pc + 1]? = some (.reference (.control
        (.condBr (CoreToFullSsa.operand entry condition) yesEdge noEdge))) := by
  have noEdge : ssa.verify.instr_edge instruction = ok none := by
    obtain ⟨_, rfl, _⟩ := LiftControl.result_primitive_spec emitted
    rfl
  obtain ⟨pc, _, entry, _, yesEdge, noEdge, _, _, lowered, _, _, atGuard, atBranch⟩ :=
    linked_guard_site installed projected fits compacted row reached read last noEdge branch
  rw [type_guard_instruction emitted] at lowered
  exact ⟨pc, entry, yesEdge, noEdge, Option.some.inj lowered ▸ atGuard, atBranch⟩

/-- A source type test uses the operand read by the real lift. The target
steps start at the linked test and take the adjacent branch from the
production condition slot. -/
theorem linked_type_guard_steps (runtime : Runtime World)
    {p : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {code : Nat → Array LiftSsaExt.Block}
    {f : ssa.SsaFunction} {blocks : alloc.vec.Vec ssa.SsaBlock}
    (installed : f ∈ p.functions.val)
    (projected : LiftSsaExt.program p external = some (.extended tables code))
    (fits : blocks.val.length < ssa.verify.NONE.val)
    (compacted : ssa.verify.compact_and_mark_loops_core blocks = ok (.Ok f.blocks))
    {i index : Nat} {original : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (guard : SourceGuard) (castSound : guard.guard.CastSound) {condition subject : ssa.ValId}
    {yes no : ssa.BlockId} {yesArgs noArgs : alloc.vec.Vec ssa.ValId}
    (row : blocks.val[i]? = some original) (reached : LiftReachability.Reachable blocks i)
    (read : original.instrs.val[index]? = some instruction)
    (last : index + 1 = original.instrs.val.length)
    (emitted : ssa.lift.result_primitive condition guard.guard.operation (singletonArgument subject)
      none = ok instruction)
    (branch : original.term = .Branch condition yes yesArgs no noArgs)
    (source target : State World) {value : FullVal}
    (sourceRead : guard.subject.read source.frame.regs = some value)
    (defined : guard.guard.defined value = true)
    (moduleAt : target.currentModule = f.mod_atom.val)
    (forward : source.frame.point.pc < guard.failure) :
    ∃ (pc : Nat) (entry : List ssa.ValId) (yesEdge noEdge : FullSsa.Edge),
      let slot := CoreToFullSsa.slot entry condition
      (CoreToFullSsa.operand entry subject).read target.frame.regs = some value →
      (∀ passes : Bool, pc + 1 < (if passes then yesEdge else noEdge).target) →
      (∀ passes : Bool, ∃ values,
        (if passes then yesEdge else noEdge).arguments.mapM (fun (slot, argument) =>
          (argument.read (target.frame.regs.write (CoreToFullSsa.slot entry condition)
            (.bool passes))).map (slot, ·)) = some values) →
      ∃ (passes : Bool) (values : List (Nat × FullVal)),
        guard.step runtime source =
          .next [] (if passes then source.advance else source.atPc guard.failure) ∧
        ProgramSimulation.Steps (LiftSsaExt.step runtime (.extended tables code)) (target.atPc pc) []
          (((target.atPc pc).withRegs (values.foldl (fun regs (dst, value) => regs.write dst value)
            (target.frame.regs.write slot (.bool passes)))).atPc (if passes then yesEdge else noEdge).target) := by
  obtain ⟨pc, entry, yesEdge, noEdge, atGuard, atBranch⟩ :=
    linked_type_guard_site installed projected fits compacted row reached read last emitted branch
  refine ⟨pc, entry, yesEdge, noEdge, ?_⟩
  dsimp only
  intro related targetForward edgeArguments
  have targetModule : (target.atPc pc).currentModule = f.mod_atom.val := moduleAt
  have testCode : (code (target.atPc pc).currentModule)[(target.atPc pc).frame.point.pc]? =
      some (.primitive guard.guard.primitive [CoreToFullSsa.operand entry subject]
        [CoreToFullSsa.slot entry condition] none) := by
    rw [targetModule]
    exact atGuard
  have branchCode : (code (target.atPc pc).currentModule)[(target.atPc pc).frame.point.pc + 1]? =
      some (.reference (.control (.condBr (.param (CoreToFullSsa.slot entry condition + 1))
        yesEdge noEdge))) := by
    rw [targetModule]
    exact atBranch
  exact type_guard_steps runtime tables code source (target.atPc pc) guard castSound testCode branchCode
    sourceRead defined related forward targetForward edgeArguments

/-- The production comparison emitter shares the same linked conditional
placement as the type tests. -/
theorem linked_comparison_site {p : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {code : Nat → Array LiftSsaExt.Block}
    {f : ssa.SsaFunction} {blocks : alloc.vec.Vec ssa.SsaBlock}
    (installed : f ∈ p.functions.val)
    (projected : LiftSsaExt.program p external = some (.extended tables code))
    (fits : blocks.val.length < ssa.verify.NONE.val)
    (compacted : ssa.verify.compact_and_mark_loops_core blocks = ok (.Ok f.blocks))
    {i index : Nat} {original : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {kind : ssa.CmpOp} {condition lhs rhs : ssa.ValId}
    {yes no : ssa.BlockId} {yesArgs noArgs : alloc.vec.Vec ssa.ValId}
    (row : blocks.val[i]? = some original) (reached : LiftReachability.Reachable blocks i)
    (read : original.instrs.val[index]? = some instruction)
    (last : index + 1 = original.instrs.val.length)
    (emitted : ssa.lift.comparison_instr condition kind lhs rhs = ok instruction)
    (branch : original.term = .Branch condition yes yesArgs no noArgs) :
    ∃ (pc : Nat) (entry : List ssa.ValId) (yesEdge noEdge : FullSsa.Edge),
      (code f.mod_atom.val)[pc]? = some (.primitive (.comparison p.atom_table.val kind)
        [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs]
        [CoreToFullSsa.slot entry condition] none) ∧
      (code f.mod_atom.val)[pc + 1]? = some (.reference (.control
        (.condBr (CoreToFullSsa.operand entry condition) yesEdge noEdge))) := by
  have noEdge : ssa.verify.instr_edge instruction = ok none := by
    obtain ⟨_, _, rfl, _, _⟩ := LiftCompare.comparison_emission emitted
    rfl
  obtain ⟨pc, _, entry, _, yesEdge, noEdge, _, _, lowered, _, _, atGuard, atBranch⟩ :=
    linked_guard_site installed projected fits compacted row reached read last noEdge branch
  rw [LiftSsaExt.comparison_instruction emitted] at lowered
  exact ⟨pc, entry, yesEdge, noEdge, Option.some.inj lowered ▸ atGuard, atBranch⟩

end BeamcProofs.Sim.BeamToSsa.LiftGuard
