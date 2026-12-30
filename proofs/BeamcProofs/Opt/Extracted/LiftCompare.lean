import BeamcProofs.Opt.Extracted.LiftBridge

namespace BeamcProofs.Opt.Extracted.LiftCompare

open Aeneas Aeneas.Std BeamcCore.Opt Spec FullMachine
open Result
open BeamcProofs.Ssa (bind_eq_ok push_ok)

def comparisonOpcode : ssa.CmpOp → Nat
  | .Lt => 39
  | .Ge => 40
  | .Eq => 41
  | .Ne => 42
  | .EqExact => 43
  | .NeExact => 44

def comparisonPrim (names : List String) : ssa.CmpOp → Prim
  | .Lt => .requireComparison .lt names
  | .Ge => .requireComparison .ge names
  | .Eq => .requireComparison .eq names
  | .Ne => .requireComparison .ne names
  | .EqExact => .requireExact
  | .NeExact => .requireComparison .neExact names

def comparisonResult (names : List String) (left right : FullVal) : ssa.CmpOp → Option Bool
  | .EqExact => some (left.exactEq right)
  | .NeExact => Comparison.test names left right .neExact
  | .Eq => Comparison.test names left right .eq
  | .Ne => Comparison.test names left right .ne
  | .Lt => Comparison.test names left right .lt
  | .Ge => Comparison.test names left right .ge

theorem comparison_eval (runtime : Runtime World) (m : Nat) (process : Process World)
    (names : List String) (kind : ssa.CmpOp) (x y : FullVal) (passes : Bool)
    (result : comparisonResult names x y kind = some passes) :
    (comparisonPrim names kind).eval runtime m process [x, y] =
      if passes then .values [] process [] else .failed FullMachine.badarg process [] := by
  cases kind
  case EqExact =>
    have observed : x.exactEq y = passes := Option.some.inj result
    cases passes
    · simp [comparisonPrim, Prim.eval, observed]
      rfl
    · simp [comparisonPrim, Prim.eval, observed]
  all_goals
    simp only [comparisonResult] at result
    cases passes
    · simp [comparisonPrim, Prim.eval, result]
      rfl
    · simp [comparisonPrim, Prim.eval, result]

theorem lower_comparison (ctx : Frontend.Context) (pc : Nat)
    (ins : beamc_core.beam.BeamInstr) (kind : ssa.CmpOp)
    (fail lhs rhs : beamc_core.beam.BeamArg) (a b : FullBeam.Src) (exit : Option Nat)
    (op : ins.opcode.val = comparisonOpcode kind) (shape : ins.args.val = [fail, lhs, rhs])
    (readLeft : ctx.src lhs = some a) (readRight : ctx.src rhs = some b)
    (resolved : ctx.failTarget fail = some exit) :
    Frontend.lowerInstruction ctx pc ins = some
      [.exec (comparisonPrim ctx.link.names kind) [a, b] [] exit] := by
  cases kind <;> simp only [comparisonOpcode] at op
  all_goals
    simp only [Frontend.lowerInstruction, op, shape]
    first
    | change ((do
        let left ← ctx.src lhs
        let right ← ctx.src rhs
        let destination ← ctx.failTarget fail
        return .exec .requireExact [left, right] [] destination) :
        Option FullBeam.Instr).map (· :: []) = _
    | change (((do
        let left ← ctx.src lhs
        let right ← ctx.src rhs
        let destination ← ctx.failTarget fail
        return .exec (.requireComparison _ ctx.link.names) [left, right] [] destination) :
        Option FullBeam.Instr) <|> none).map (· :: []) = _
    simp [readLeft, readRight, resolved, comparisonPrim]

theorem comparison_emission {dst lhs rhs : ssa.ValId} {kind : ssa.CmpOp}
    {emitted : ssa.SsaInstr} (run : ssa.lift.comparison_instr dst kind lhs rhs = ok emitted) :
    ∃ dsts args, emitted = .Prim dsts (.Cmp kind) args none ∧
      dsts.val = [dst] ∧ args.val = [lhs, rhs] := by
  unfold ssa.lift.comparison_instr at run
  obtain ⟨left, pushedLeft, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨args, pushedRight, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨dsts, pushedDst, run⟩ := (bind_eq_ok _ _ _).mp run
  refine ⟨dsts, args, by simpa using run.symm, ?_, ?_⟩
  · rw [push_ok _ _ _ pushedDst]
    rfl
  · rw [push_ok _ _ _ pushedRight, push_ok _ _ _ pushedLeft]
    rfl

theorem finish_branch_block (blocks : Slice ssa.SsaBlock) (current : U32)
    (cond : ssa.ValId) (success failure : ssa.BlockId) (failureArgs : alloc.vec.Vec ssa.ValId)
    (inside : current.val < blocks.val.length) :
    ∃ out, ssa.lift.finish_branch blocks (some current) cond success failure failureArgs =
        ok (out, some success) ∧
      out.val = blocks.val.set current.val
        { blocks.val[current.val] with
          term := ssa.SsaTerm.Branch cond success (alloc.vec.Vec.new ssa.ValId) failure failureArgs } := by
  obtain ⟨out, closed, shape⟩ := LiftEmission.terminate_block_spec blocks current
    (.Branch cond success (alloc.vec.Vec.new ssa.ValId) failure failureArgs) inside
  exact ⟨out, by simp [ssa.lift.finish_branch, closed, bind_ok], shape⟩

/-- Project the compare-and-branch pair as a guard and a success branch.
The current reference primitive discards the comparison result. The failure
edge must therefore have no arguments, as it jumps directly to its block. -/
def comparisonGuard (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (names : List String) (ins : ssa.SsaInstr) (term : ssa.SsaTerm) :
    Option FullSsa.PrimBlock := do
  let .Prim dsts (.Cmp kind) args none := ins | none
  let .Branch cond _ _ failure failureArgs := term | none
  if dsts.val ≠ [cond] ∨ !failureArgs.val.isEmpty then none else
  let edge ← CoreToFullSsa.edge f base entry failure []
  return ⟨comparisonPrim names kind, args.val.map (CoreToFullSsa.operand entry), [],
    some edge.target⟩

theorem guard_projection (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (names : List String) (dst lhs rhs : ssa.ValId) (kind : ssa.CmpOp)
    (success failure : ssa.BlockId) (successArgs failureArgs : alloc.vec.Vec ssa.ValId)
    (emitted : ssa.SsaInstr) (edge : FullSsa.Edge)
    (comparison : ssa.lift.comparison_instr dst kind lhs rhs = ok emitted)
    (noArgs : failureArgs.val = [])
    (resolved : CoreToFullSsa.edge f base entry failure [] = some edge) :
    comparisonGuard f base entry names emitted (.Branch dst success successArgs failure failureArgs) =
      some ⟨comparisonPrim names kind, [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs],
        [], some edge.target⟩ := by
  obtain ⟨dsts, args, rfl, destinations, operands⟩ := comparison_emission comparison
  simp [comparisonGuard, destinations, operands, noArgs, resolved]

theorem finish_branch_projection (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (localEntry : ssa.FuncId → Option Nat) (link : CoreToFullSsa.Link)
    (blocks out : Slice ssa.SsaBlock) (current : U32) (cond : ssa.ValId)
    (success failure : ssa.BlockId) (failureArgs : alloc.vec.Vec ssa.ValId)
    (inside : current.val < blocks.val.length)
    (run : ssa.lift.finish_branch blocks (some current) cond success failure failureArgs =
      ok (out, some success))
    (yes no : FullSsa.Edge) (successEdge : CoreToFullSsa.edge f base entry success [] = some yes)
    (failureEdge : CoreToFullSsa.edge f base entry failure failureArgs.val = some no) :
    ∃ block, out.val[current.val]? = some block ∧
      CoreToFullSsa.term f base entry localEntry block.term link =
        some (.condBr (CoreToFullSsa.operand entry cond) yes no) := by
  obtain ⟨updated, finished, shape⟩ := finish_branch_block blocks current cond success failure
    failureArgs inside
  rw [run] at finished
  have same : out = updated := by simpa using finished
  subst updated
  refine ⟨_, by rw [shape, List.getElem?_set_self inside], ?_⟩
  simp [CoreToFullSsa.term, alloc.vec.Vec.new, successEdge, failureEdge]

theorem guard_steps (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (kind : ssa.CmpOp) (names : List String) (a b : FullBeam.Src)
    (left right : FullSsa.Operand) (x y : FullVal) (sourceFail targetFail : Nat)
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.exec (comparisonPrim names kind) [a, b] [] (some sourceFail)))
    (ssaCode : (ssap.blocks target.currentModule)[target.frame.point.pc]? =
      some (.prim ⟨comparisonPrim names kind, [left, right], [], some targetFail⟩))
    (beamLeft : a.read source.frame.regs = some x) (beamRight : b.read source.frame.regs = some y)
    (leftRead : left.read target.frame.regs = some x)
    (rightRead : right.read target.frame.regs = some y)
    (forwardSource : source.frame.point.pc < sourceFail)
    (forwardTarget : target.frame.point.pc < targetFail)
    (passes : Bool)
    (result : comparisonResult names x y kind = some passes) :
    FullBeam.step runtime beam source =
      .next [] (if passes then source.advance else source.atPc sourceFail) ∧
    FullSsa.step runtime ssap target =
      .next [] (if passes then target.advance else target.atPc targetFail) := by
  have eval := fun m p => comparison_eval runtime m p names kind x y passes result
  cases passes <;>
    constructor <;>
    simp [FullBeam.step, FullBeam.exec, FullSsa.step, FullSsa.exec, FullSsa.execPrim,
      beamCode, ssaCode, beamLeft, beamRight, leftRead, rightRead, eval,
      FullSsa.bindResults, RegFile.writeMany, TracedStep.prepend, jump,
      Nat.not_le.mpr forwardSource, Nat.not_le.mpr forwardTarget] <;>
    rfl

theorem branch_step (runtime : Runtime World) (p : FullSsa.Program) (state : State World)
    (entry : List ssa.ValId) (cond : ssa.ValId) (yes no : FullSsa.Edge) (condition : Bool)
    (code : (p.blocks state.currentModule)[state.frame.point.pc]? =
      some (.control (.condBr (CoreToFullSsa.operand entry cond) yes no)))
    (read : (CoreToFullSsa.operand entry cond).read state.frame.regs = some (.bool condition)) :
    FullSsa.step runtime p state =
      FullSsa.execEdge runtime state (if condition then yes else no) := by
  simp [FullSsa.step, FullSsa.exec, FullSsa.execTerm, code, read]

/-- The emitted comparison, when projected with its matching failure
edge, makes the same branch decision as the decoded BEAM guard. -/
theorem lift_guard_steps (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (names : List String)
    (dst lhs rhs : ssa.ValId) (kind : ssa.CmpOp) (emitted : ssa.SsaInstr)
    (success failure : ssa.BlockId) (successArgs failureArgs : alloc.vec.Vec ssa.ValId)
    (out : Slice ssa.SsaBlock) (current : U32) (block : ssa.SsaBlock) (edge : FullSsa.Edge)
    (a b : FullBeam.Src) (x y : FullVal) (sourceFail : Nat)
    (comparison : ssa.lift.comparison_instr dst kind lhs rhs = ok emitted)
    (termAt : out.val[current.val]? = some block)
    (termShape : block.term = .Branch dst success successArgs failure failureArgs)
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.exec (comparisonPrim names kind) [a, b] [] (some sourceFail)))
    (placed : ∀ (block : ssa.SsaBlock) code, out.val[current.val]? = some block →
      comparisonGuard f base entry names emitted block.term = some code →
      (ssap.blocks target.currentModule)[target.frame.point.pc]? = some (.prim code))
    (noArgs : failureArgs.val = [])
    (resolved : CoreToFullSsa.edge f base entry failure [] = some edge)
    (beamLeft : a.read source.frame.regs = some x) (beamRight : b.read source.frame.regs = some y)
    (leftRead : (CoreToFullSsa.operand entry lhs).read target.frame.regs = some x)
    (rightRead : (CoreToFullSsa.operand entry rhs).read target.frame.regs = some y)
    (forwardSource : source.frame.point.pc < sourceFail)
    (forwardTarget : target.frame.point.pc < edge.target)
    (passes : Bool) (decides : comparisonResult names x y kind = some passes) :
    FullBeam.step runtime beam source =
      .next [] (if passes then source.advance else source.atPc sourceFail) ∧
    FullSsa.step runtime ssap target =
      .next [] (if passes then target.advance else target.atPc edge.target) := by
  have translated := guard_projection f base entry names dst lhs rhs kind success failure
    successArgs failureArgs emitted edge comparison noArgs resolved
  rw [← termShape] at translated
  exact guard_steps runtime beam ssap source target kind names a b _ _ x y sourceFail edge.target
    beamCode (placed _ _ termAt translated) beamLeft beamRight leftRead rightRead
    forwardSource forwardTarget passes decides

end BeamcProofs.Opt.Extracted.LiftCompare
