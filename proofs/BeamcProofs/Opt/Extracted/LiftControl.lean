import BeamcProofs.Opt.Extracted.LiftCompare
import BeamcProofs.Opt.Extracted.LiftPure

namespace BeamcProofs.Opt.Extracted.LiftControl

open Aeneas Aeneas.Std BeamcCore.Opt Spec FullMachine Result
open BeamcProofs.Ssa (bind_eq_ok push_ok)

private abbrev Arguments := alloc.vec.Vec ssa.ValId

theorem result_primitive_spec {dst : ssa.ValId} {op : ssa.PrimOp} {args : Arguments}
    {fail : Option ssa.BlockId} {emitted : ssa.SsaInstr}
    (run : ssa.lift.result_primitive dst op args fail = ok emitted) :
    ∃ dsts, emitted = .Prim dsts op args fail ∧ dsts.val = [dst] := by
  unfold ssa.lift.result_primitive at run
  obtain ⟨dsts, pushed, result⟩ := (bind_eq_ok _ _ _).mp run
  refine ⟨dsts, (Result.ok_injective result).symm, ?_⟩
  rw [push_ok _ _ _ pushed]
  rfl

/-- The same production emitter preserves every guard's operands and destination.
Float tests already have a primitive interpretation in the reference SSA machine. -/
theorem float_test_projection (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (link : CoreToFullSsa.Link) (dst subject : ssa.ValId) (args : Arguments) (emitted : ssa.SsaInstr)
    (run : ssa.lift.result_primitive dst (.TypeTest .Float) args none = ok emitted)
    (arguments : args.val = [subject]) :
    CoreToFullSsa.instr f base entry emitted link =
      some (.prim ⟨.isFloat (CoreToFullSsa.boxedFor f [dst]),
        [CoreToFullSsa.operand entry subject], [CoreToFullSsa.slot entry dst], none⟩) := by
  obtain ⟨dsts, rfl, outputs⟩ := result_primitive_spec run
  change some (FullSsa.Block.prim ⟨CoreToFullSsa.resultRep f dsts.val (.isFloat false),
    args.val.map (CoreToFullSsa.operand entry), dsts.val.map (CoreToFullSsa.slot entry), none⟩) = _
  simp [arguments, outputs, CoreToFullSsa.resultRep]

theorem float_test_step (runtime : Runtime World) (ssap : FullSsa.Program) (state : State World)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link)
    (dst subject : ssa.ValId) (args : Arguments) (emitted : ssa.SsaInstr) (value : FullVal)
    (emission : ssa.lift.result_primitive dst (.TypeTest .Float) args none = ok emitted)
    (arguments : args.val = [subject])
    (layout : ∀ code, CoreToFullSsa.instr f base entry emitted link = some code →
      (ssap.blocks state.currentModule)[state.frame.point.pc]? = some code)
    (read : (CoreToFullSsa.operand entry subject).read state.frame.regs = some value) :
    let result := match value with | .floatBits _ => true | _ => false
    FullSsa.step runtime ssap state = .next []
      (state.advance.withRegs (state.frame.regs.write (CoreToFullSsa.slot entry dst)
        (FullVal.ofBool (CoreToFullSsa.boxedFor f [dst]) result))) := by
  have code := layout _ (float_test_projection f base entry link dst subject args emitted emission arguments)
  simp only [FullSsa.step, code, FullSsa.exec, FullSsa.execPrim, List.mapM_cons, read]
  cases value <;> rfl

theorem finish_switch_block (blocks : Slice ssa.SsaBlock) (current : U32)
    (subject : ssa.ValId) (kind : ssa.SwitchKind) (alternatives : alloc.vec.Vec ssa.SwitchCase)
    (fallback : ssa.BlockId) (fallbackArgs : Arguments) (inside : current.val < blocks.val.length) :
    ∃ out, ssa.lift.finish_switch blocks (some current) subject kind alternatives fallback fallbackArgs =
        ok (out, none) ∧
      out.val = blocks.val.set current.val
        { blocks.val[current.val] with term := .Switch subject kind alternatives fallback fallbackArgs } := by
  simpa only [ssa.lift.finish_switch] using
    LiftEmission.terminate_block_spec blocks current
      (.Switch subject kind alternatives fallback fallbackArgs) inside

def arithmeticInstr (dst lhs rhs : ssa.ValId) : ssa.lift.ArithmeticOp → ssa.SsaInstr
  | .Add => .Add dst lhs rhs none
  | .Sub => .Sub dst lhs rhs none
  | .Mul => .Mul dst lhs rhs none

def arithmeticPrim : ssa.lift.ArithmeticOp → Prim
  | .Add => .add
  | .Sub => .sub
  | .Mul => .mul

def arithmeticName : ssa.lift.ArithmeticOp → String
  | .Add => "+"
  | .Sub => "-"
  | .Mul => "*"

theorem lower_arithmetic_bif (ctx : Frontend.Context) (index : U64) (m n : Nat)
    (lhs rhs dst : beamc_core.beam.BeamArg) (left right : FullBeam.Src) (slot : Nat)
    (op : ssa.lift.ArithmeticOp)
    (resolved : ctx.import index.val = some (m, n, 2))
    (moduleName : ctx.link.names[m]? = some "erlang")
    (functionName : ctx.link.names[n]? = some (arithmeticName op))
    (lhsRead : ctx.src lhs = some left) (rhsRead : ctx.src rhs = some right)
    (write : Frontend.register dst = some slot) :
    Frontend.lowerBif ctx none index [lhs, rhs] dst =
      some (.exec (arithmeticPrim op) [left, right] [slot]) := by
  cases op <;> simp [Frontend.lowerBif, resolved, moduleName, functionName,
    lhsRead, rhsRead, write] <;> rfl

theorem lower_bitwise_bif (ctx : Frontend.Context) (index : U64) (m n : Nat)
    (lhs rhs dst : beamc_core.beam.BeamArg) (left right : FullBeam.Src) (slot : Nat)
    (funName : String) (bitwise : funName ∈ ["band", "bor", "bxor", "bsl", "bsr"])
    (resolved : ctx.import index.val = some (m, n, 2))
    (moduleName : ctx.link.names[m]? = some "erlang")
    (functionName : ctx.link.names[n]? = some funName)
    (lhsRead : ctx.src lhs = some left) (rhsRead : ctx.src rhs = some right)
    (write : Frontend.register dst = some slot) :
    Frontend.lowerBif ctx none index [lhs, rhs] dst =
      some (.exec (.callBif m n) [left, right] [slot]) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at bitwise
  rcases bitwise with rfl | rfl | rfl | rfl | rfl <;>
    simp [Frontend.lowerBif, resolved, moduleName, functionName, lhsRead, rhsRead, write] <;> rfl

theorem arithmetic_emission {dst lhs rhs : ssa.ValId} {m n : U32}
    {args : Arguments} {op : ssa.lift.ArithmeticOp} {emitted : ssa.SsaInstr}
    (run : ssa.lift.bif_instr dst m n args none (some op) = ok emitted)
    (order : args.val = [lhs, rhs]) :
    emitted = arithmeticInstr dst lhs rhs op := by
  have first : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) args 0#usize =
      ok lhs := by
    rw [alloc.vec.Vec.index_slice_index]
    simp [alloc.vec.Vec.index_usize, order]
  have second : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) args 1#usize =
      ok rhs := by
    rw [alloc.vec.Vec.index_slice_index]
    simp [alloc.vec.Vec.index_usize, order]
  cases op <;> simpa [ssa.lift.bif_instr, arithmeticInstr, first, second] using run.symm

theorem arithmetic_projection (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (link : CoreToFullSsa.Link) (dst lhs rhs : ssa.ValId) (m n : U32)
    (args : Arguments) (op : ssa.lift.ArithmeticOp) (emitted : ssa.SsaInstr)
    (run : ssa.lift.bif_instr dst m n args none (some op) = ok emitted)
    (order : args.val = [lhs, rhs]) (typed : f.val_types.val[dst.val]? = some .Term) :
    CoreToFullSsa.instr f base entry emitted link =
      some (.prim ⟨arithmeticPrim op, [CoreToFullSsa.operand entry lhs,
        CoreToFullSsa.operand entry rhs], [CoreToFullSsa.slot entry dst], none⟩) := by
  rw [arithmetic_emission run order]
  cases op
  all_goals
    change some (FullSsa.Block.prim
      ⟨(if (match f.val_types.val[dst.val]? with | some .I64 => true | _ => false) then _ else _),
        [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs],
        [CoreToFullSsa.slot entry dst], none⟩) = _
    simp [typed, arithmeticPrim]

def arithmeticValue (lhs rhs : Int) : ssa.lift.ArithmeticOp → FullVal
  | .Add => .int (lhs + rhs)
  | .Sub => .int (lhs - rhs)
  | .Mul => .int (lhs * rhs)

/-- The result of `erlang:'+'`, `'-'` or `'*'` on any operands
(`Spec.mixedArithmetic`); `none` raises `badarith`. -/
def arithmeticResult : ssa.lift.ArithmeticOp → FullVal → FullVal → Option FullVal
  | .Add => mixedArithmetic .add (· + ·)
  | .Sub => mixedArithmetic .sub (· - ·)
  | .Mul => mixedArithmetic .mul (· * ·)

theorem arithmeticResult_int (kind : ssa.lift.ArithmeticOp) (lhs rhs : Int) :
    arithmeticResult kind (.int lhs) (.int rhs) = some (arithmeticValue lhs rhs kind) := by
  cases kind <;> rfl

def arithmeticOp : ssa.lift.ArithmeticOp → I64Op
  | .Add => .add
  | .Sub => .sub
  | .Mul => .mul

theorem arithmeticPrim_eq (kind : ssa.lift.ArithmeticOp) :
    arithmeticPrim kind = (arithmeticOp kind).boxedPrim := by
  cases kind <;> rfl

theorem arithmeticValue_eq (lhs rhs : Int) (kind : ssa.lift.ArithmeticOp) :
    arithmeticValue lhs rhs kind = .int ((arithmeticOp kind).eval lhs rhs) := by
  cases kind <;> rfl

theorem arithmeticResult_eq (kind : ssa.lift.ArithmeticOp) (lhs rhs : FullVal) :
    arithmeticResult kind lhs rhs =
      mixedArithmetic (arithmeticOp kind).floatOp (arithmeticOp kind).eval lhs rhs := by
  cases kind <;> rfl

/-- `erlang:'+'`, `'-'` and `'*'`: the mixed-arithmetic result, `system_limit` for an
integer result that is not a term, `badarith` for no result. -/
theorem arithmeticPrim_eval {World : Type} (runtime : Runtime World) (caller : Nat)
    (process : Process World) (kind : ssa.lift.ArithmeticOp) (lhs rhs : FullVal) :
    (arithmeticPrim kind).eval runtime caller process [lhs, rhs] =
      arithOutcome process (arithmeticResult kind lhs rhs) := by
  rw [arithmeticPrim_eq, Prim.eval_boxedPrim, arithmeticResult_eq]

theorem arithmeticPrim_eval_int {World : Type} {runtime : Runtime World} {caller : Nat}
    {process : Process World} {kind : ssa.lift.ArithmeticOp} {lhs rhs : Int}
    (fits : intFits ((arithmeticOp kind).eval lhs rhs) = true) :
    (arithmeticPrim kind).eval runtime caller process [.int lhs, .int rhs] =
      .values [arithmeticValue lhs rhs kind] process [] := by
  rw [arithmeticPrim_eq, arithmeticValue_eq]
  exact Prim.eval_boxedPrim_int runtime caller process _ lhs rhs fits

theorem arithClass_int {kind : ssa.lift.ArithmeticOp} {lhs rhs : Int}
    (fits : intFits ((arithmeticOp kind).eval lhs rhs) = true) :
    arithClass (arithmeticResult kind (.int lhs) (.int rhs)) = .ok (arithmeticValue lhs rhs kind) := by
  rw [arithmeticResult_int, arithmeticValue_eq]
  simp only [arithClass, fits, ↓reduceIte]

theorem bif_emission {dst : ssa.ValId} {m n : U32} {args : Arguments} {fail : Option ssa.BlockId}
    {emitted : ssa.SsaInstr} (run : ssa.lift.bif_instr dst m n args fail none = ok emitted) :
    emitted = .CallBif dst m n args fail :=
  (Result.ok_injective run).symm

/-- An instruction emitted by `lift_bif` can call the primitive directly. The
identically shaped named external call uses the call/charge projection instead. -/
def bifOperation (entry : List ssa.ValId) : ssa.SsaInstr → Option FullSsa.Block
  | .CallBif dst m n args none =>
    some (.prim ⟨.callBif m.val n.val, args.val.map (CoreToFullSsa.operand entry),
      [CoreToFullSsa.slot entry dst], none⟩)
  | _ => none

theorem lift_bif_result (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (entry : List ssa.ValId) (dst : ssa.ValId) (m n : U32) (args : Arguments)
    (emitted : ssa.SsaInstr) (sources : List FullBeam.Src) (beamDst : Nat)
    (values : List FullVal) (returned : FullVal) (process : Process World) (event : Event)
    (run : ssa.lift.bif_instr dst m n args none none = ok emitted)
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.exec (.callBif m.val n.val) sources [beamDst]))
    (layout : ∀ code, bifOperation entry emitted = some code →
      (ssap.blocks target.currentModule)[target.frame.point.pc]? = some code)
    (beamRead : sources.mapM (FullBeam.Src.read source.frame.regs) = some values)
    (ssaRead : (args.val.map (CoreToFullSsa.operand entry)).mapM
      (FullSsa.Operand.read target.frame.regs) = some values)
    (sameProcess : target.process = source.process) (sameModule : target.currentModule = source.currentModule)
    (call : runtime.callBif source.process source.currentModule m.val n.val values =
      (.returned returned, process, event)) :
    FullBeam.step runtime beam source =
      .next [event] { source.advance.withRegs (source.frame.regs.write beamDst returned) with process } ∧
    FullSsa.step runtime ssap target =
      .next [event] { target.advance.withRegs
        (target.frame.regs.write (CoreToFullSsa.slot entry dst) returned) with process } := by
  have shape := bif_emission run
  subst emitted
  have ssaCode := layout (.prim ⟨.callBif m.val n.val, args.val.map (CoreToFullSsa.operand entry),
    [CoreToFullSsa.slot entry dst], none⟩) rfl
  constructor
  · simp [FullBeam.step, beamCode, FullBeam.exec, beamRead, Prim.eval, call, RegFile.writeMany]
  · rw [FullSsa.step, ssaCode]
    simp [FullSsa.exec, FullSsa.execPrim, ssaRead, Prim.eval, sameModule, sameProcess, call,
      FullSsa.bindResults]
    rfl

end BeamcProofs.Opt.Extracted.LiftControl
