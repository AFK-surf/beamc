import BeamcProofs.Opt.FullPassSound.Fold.ReferenceRules
import BeamcProofs.Opt.FullPassSound.Fold.FactUpdates

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open Extracted.CoreToFullSsa (operand)
open FactsProofs (gamma)

local elab "coreLowering%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

private abbrev checkedArithmeticInstruction (op : I64Op) (dst lhs rhs : ssa.ValId)
    (exit : ssa.BlockId) : ssa.SsaInstr :=
  arithmeticInstruction op dst lhs rhs (some exit)

/-- Under the same typed reads as the verifier, the actual range test for
removing an arithmetic failure edge supplies a successful reference step. -/
theorem cleared_overflow_evaluates {f : ssa.SsaFunction} {fi : Usize}
    {facts : opt.facts.Facts} {entry : List ssa.ValId} {base : Nat}
    {link : CoreToFullSsa.Link} {old new : ssa.SsaInstr} {body : PrimBlock}
    {runtime : Runtime World} {state : State World}
    (removed : ClearedOverflow fi facts old new)
    (lowered : CoreToFullSsa.instr f base entry old link = some (.prim body))
    (boxed : ∀ {dst lhs rhs fail op},
      old = checkedArithmeticInstruction op dst lhs rhs fail →
      f.val_types.val[dst.val]? ≠ some .I64 →
      ∃ left right : Int, (operand entry lhs).read state.frame.regs = some (.int left) ∧
        (operand entry rhs).read state.frame.regs = some (.int right))
    (raw : ∀ {dst lhs rhs fail op},
      old = checkedArithmeticInstruction op dst lhs rhs fail →
      f.val_types.val[dst.val]? = some .I64 →
      ∃ left right : Int64, (operand entry lhs).read state.frame.regs = some (.i64 left) ∧
        (operand entry rhs).read state.frame.regs = some (.i64 right))
    (valid : ∀ {id fact value}, operand entry id ∈ body.args →
      opt.facts.Facts.val facts fi id = ok fact →
      (operand entry id).read state.frame.regs = some value → gamma fact (factValue value)) :
    ∃ args values, body.args.mapM (Operand.read state.frame.regs) = some args ∧
      body.op.eval runtime state.currentModule state.process args = .values values state.process [] := by
  have executes (op : I64Op) (dst lhs rhs : ssa.ValId) (fail : ssa.BlockId)
      {left right learned : witness.ValFact}
      (atLeft : opt.facts.Facts.val facts fi lhs = ok left)
      (atRight : opt.facts.Facts.val facts fi rhs = ok right)
      (certified : opt.facts.arith_proven_small (i64ArithmeticCode op) left right = ok (some learned))
      (source : old = checkedArithmeticInstruction op dst lhs rhs fail)
      (code : (coreLowering% arith) f base entry op dst lhs rhs (some fail) = some (.prim body)) :
      ∃ args values, body.args.mapM (Operand.read state.frame.regs) = some args ∧
        body.op.eval runtime state.currentModule state.process args = .values values state.process [] := by
    obtain ⟨exit, continuation, operation⟩ := Option.bind_eq_some_iff.mp code
    by_cases typed : f.val_types.val[dst.val]? = some .I64
    · obtain ⟨x, y, hx, hy⟩ := raw (op := op) source typed
      have repr : (coreLowering% isI64) f dst = true := by
        change (match f.val_types.val[dst.val]? with | some .I64 => true | _ => false) = _
        rw [typed]
      have bodyEq : body = ⟨.checkedI64 op, [operand entry lhs, operand entry rhs],
        [CoreToFullSsa.slot entry dst], exit⟩ := by
        simp only [repr, ite_true] at operation
        exact (Block.prim.inj (Option.some.inj operation)).symm
      subst body
      have vLeft : gamma left (.int x.toInt) := valid List.mem_cons_self atLeft hx
      have vRight : gamma right (.int y.toInt) := valid (List.mem_cons_of_mem _ List.mem_cons_self) atRight hy
      refine ⟨[.i64 x, .i64 y], _, ?_, checked_i64_eval_of_facts op x y certified vLeft
        vRight runtime _ _⟩
      simp [hx, hy]
    · obtain ⟨x, y, hx, hy⟩ := boxed (op := op) source typed
      have repr : (coreLowering% isI64) f dst = false := by
        change (match f.val_types.val[dst.val]? with | some .I64 => true | _ => false) = _
        cases valueType : f.val_types.val[dst.val]? with
        | none => rfl
        | some actual =>
          cases actual <;> try rfl
          exact absurd valueType typed
      have bodyEq : body = ⟨boxedArithmetic op, [operand entry lhs, operand entry rhs],
        [CoreToFullSsa.slot entry dst], exit⟩ := by
        cases op <;> simp only [repr, Bool.false_eq_true, ↓reduceIte] at operation <;>
          exact (Block.prim.inj (Option.some.inj operation)).symm
      subst body
      refine ⟨[.int x, .int y], _, ?_, boxed_arithmetic_eval op x y runtime _ _⟩
      simp [hx, hy]
  cases removed with
  | @add dst lhs rhs fail small =>
    obtain ⟨left, right, learned, atLeft, atRight, certified⟩ := small
    exact executes .add dst lhs rhs fail atLeft atRight certified rfl lowered
  | @sub dst lhs rhs fail small =>
    obtain ⟨left, right, learned, atLeft, atRight, certified⟩ := small
    exact executes .sub dst lhs rhs fail atLeft atRight certified rfl lowered
  | @mul dst lhs rhs fail small =>
    obtain ⟨left, right, learned, atLeft, atRight, certified⟩ := small
    exact executes .mul dst lhs rhs fail atLeft atRight certified rfl lowered

end BeamcProofs.Opt.FullPassSound.Fold
