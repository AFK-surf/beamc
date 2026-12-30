import BeamcProofs.Opt.FullPassSound.Fold.ReferenceRules
import BeamcProofs.Opt.FullPassSound.Fold.FactUpdates
import BeamcProofs.Opt.FullPassSound.Fold.FactRanges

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

private theorem read_arithmetic_args {regs : RegFile} {lhs rhs : Operand} {args : List FullVal}
    (read : [lhs, rhs].mapM (Operand.read regs) = some args) :
    ∃ a b, lhs.read regs = some a ∧ rhs.read regs = some b ∧ args = [a, b] := by
  cases left : lhs.read regs with
  | none => simp [left] at read
  | some a =>
    cases right : rhs.read regs with
    | none => simp [left, right] at read
    | some b => exact ⟨a, b, rfl, rfl, by simpa [left, right] using read.symm⟩

/-- The actual range test prevents the checked operation from using its
failure edge. Raw values of the wrong representation make the operation
malformed. Boxed arithmetic requires its successful reads to be boxed. -/
theorem cleared_overflow_cannot_fail {f : ssa.SsaFunction} {fi : Usize}
    {facts : opt.facts.Facts} {entry : List ssa.ValId} {base : Nat}
    {link : CoreToFullSsa.Link} {old new : ssa.SsaInstr} {body : PrimBlock}
    {runtime : Runtime World} {state : State World}
    (removed : ClearedOverflow fi facts old new)
    (formed : FactRowsWellFormed facts.vals)
    (lowered : CoreToFullSsa.instr f base entry old link = some (.prim body))
    (boxed : ∀ {dst lhs rhs fail op left right},
      old = checkedArithmeticInstruction op dst lhs rhs fail →
      f.val_types.val[dst.val]? ≠ some .I64 →
      (operand entry lhs).read state.frame.regs = some left →
      (operand entry rhs).read state.frame.regs = some right →
      ∃ a b : Int, left = .int a ∧ right = .int b)
    (valid : ∀ {id fact value}, operand entry id ∈ body.args →
      opt.facts.Facts.val facts fi id = ok fact →
      (operand entry id).read state.frame.regs = some value → gamma fact (factValue value)) :
    PrimitiveCannotFail runtime state body := by
  have executes (op : I64Op) (dst lhs rhs : ssa.ValId) (fail : ssa.BlockId)
      {left right learned : witness.ValFact}
      (atLeft : opt.facts.Facts.val facts fi lhs = ok left)
      (atRight : opt.facts.Facts.val facts fi rhs = ok right)
      (certified : opt.facts.arith_proven_small (i64ArithmeticCode op) left right = ok (some learned))
      (source : old = checkedArithmeticInstruction op dst lhs rhs fail)
      (code : (coreLowering% arith) f base entry op dst lhs rhs (some fail) = some (.prim body)) :
      PrimitiveCannotFail runtime state body := by
    obtain ⟨exit, continuation, operation⟩ := Option.bind_eq_some_iff.mp code
    by_cases typed : f.val_types.val[dst.val]? = some .I64
    · have repr : (coreLowering% isI64) f dst = true := by
        change (match f.val_types.val[dst.val]? with | some .I64 => true | _ => false) = _
        rw [typed]
      have bodyEq : body = ⟨.checkedI64 op, [operand entry lhs, operand entry rhs],
        [CoreToFullSsa.slot entry dst], exit⟩ := by
        simp only [repr, ite_true] at operation
        exact (Block.prim.inj (Option.some.inj operation)).symm
      subst body
      intro args exception process trace reads failed
      obtain ⟨x, y, hx, hy, rfl⟩ := read_arithmetic_args reads
      cases x <;> try solve | cases failed
      case i64 x =>
        cases y <;> try solve | cases failed
        case i64 y =>
          have vLeft : gamma left (.int x.toInt) := valid List.mem_cons_self atLeft hx
          have vRight : gamma right (.int y.toInt) := valid (List.mem_cons_of_mem _ List.mem_cons_self) atRight hy
          rw [checked_i64_eval_of_facts op x y certified vLeft vRight runtime _ _] at failed
          cases failed
    · have repr : (coreLowering% isI64) f dst = false := by
        change (match f.val_types.val[dst.val]? with | some .I64 => true | _ => false) = _
        cases valueType : f.val_types.val[dst.val]? with
        | none => rfl
        | some actual =>
          cases actual <;> try rfl
          exact absurd valueType typed
      have bodyEq : body = ⟨.fixnumChecked op, [operand entry lhs, operand entry rhs],
        [CoreToFullSsa.slot entry dst], exit⟩ := by
        simp only [repr, Bool.false_eq_true, ↓reduceIte, Option.isNone_some] at operation
        exact (Block.prim.inj (Option.some.inj operation)).symm
      subst body
      intro args exception process trace reads failed
      obtain ⟨x, y, hx, hy, rfl⟩ := read_arithmetic_args reads
      obtain ⟨a, b, rfl, rfl⟩ := boxed (op := op) source typed hx hy
      have vLeft : gamma left (.int a) := valid List.mem_cons_self atLeft hx
      have vRight : gamma right (.int b) := valid (List.mem_cons_of_mem _ List.mem_cons_self) atRight hy
      rw [fixnum_checked_eval op (fixnum_of_proven_small certified
        (fact_well_formed_of_val formed atLeft) (fact_well_formed_of_val formed atRight) vLeft vRight)
        runtime _ _] at failed
      cases failed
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
