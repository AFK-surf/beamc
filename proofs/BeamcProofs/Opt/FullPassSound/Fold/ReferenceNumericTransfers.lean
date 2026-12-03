import BeamcProofs.Opt.FullPassSound.Fold.ReferenceTransfers
import BeamcProofs.Opt.FullPassSound.Fold.ArithmeticExecution
import BeamcProofs.Opt.FullPassSound.Fold.DivisionExecution

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (operand slot)
open FactsProofs (gamma)

local elab "coreLowering%" helper:ident : term => do
  let namespaceName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore namespaceName (namespaceName.append helper.getId))

local elab "unfoldCoreLowering " helper:ident " at " hyp:ident : tactic => do
  let namespaceName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  let declaration := Lean.mkPrivateNameCore namespaceName (namespaceName.append helper.getId)
  Lean.Elab.Tactic.unfoldLocalDecl declaration (← Lean.Elab.Tactic.getFVarId hyp)

variable {program : Program} {f : ssa.SsaFunction} {base row index : Nat}
  {code : ReferenceFunctionCode program f base} {runtime : Runtime World} {fi : Usize}
  {block : ssa.SsaBlock} {dst lhs rhs : ssa.ValId} {value : FullVal}
  {facts : opt.facts.Facts} {table : alloc.vec.Vec witness.ValFact}
  {left right learned : witness.ValFact}

private def loweredArithmetic (raw : Bool) (op : I64Op) : Prim :=
  if raw then .checkedI64 op else boxedArithmetic op

private theorem arithmetic_success {op : I64Op} {raw : Bool} {a b value : FullVal}
    {runtime : Runtime World} {caller : Nat} {before after : Process World} {trace : Trace}
    (eval : (loweredArithmetic raw op).eval runtime caller before [a, b] = .values [value] after trace) :
    ArithmeticValues op (loweredArithmetic raw op) [a, b] value ∧ after = before ∧ trace = [] := by
  cases raw with
  | false =>
    cases op <;> cases a <;> try solve | cases eval
    all_goals
      cases b <;> try solve | cases eval
    all_goals
      cases eval
      exact ⟨.boxed _ _, rfl, rfl⟩
  | true =>
    cases a <;> try solve | cases eval
    case i64 x =>
      cases b <;> try solve | cases eval
      case i64 y =>
        change (if Int64.minValue.toInt ≤ op.eval x.toInt y.toInt ∧
          op.eval x.toInt y.toInt ≤ Int64.maxValue.toInt then
          PrimOutcome.values [.i64 (Int64.ofInt (op.eval x.toInt y.toInt))] before []
          else .failed ⟨.error, .atom atomBadarith, .nil⟩ before []) = _ at eval
        split at eval
        · cases eval
          exact ⟨.raw x y, rfl, rfl⟩
        · cases eval

private theorem reference_arithmetic_body {link : CoreToFullSsa.Link} {entry : List ssa.ValId}
    {op : I64Op} {failure : Option ssa.BlockId} {actual : Block}
    (lowered : CoreToFullSsa.instr f base entry (arithmeticInstruction op dst lhs rhs failure) link = some actual) :
    ∃ exit, actual = .prim ⟨loweredArithmetic ((coreLowering% isI64) f dst) op,
      [operand entry lhs, operand entry rhs], [slot entry dst], exit⟩ := by
  have calculation : (coreLowering% arith) f base entry op dst lhs rhs failure = some actual := by
    cases op <;> exact lowered
  change ((coreLowering% continuation) f base failure).bind _ = some actual at calculation
  obtain ⟨exit, _, next⟩ := Option.bind_eq_some_iff.mp calculation
  refine ⟨exit, (Option.some.inj next).symm.trans ?_⟩
  cases op <;> rfl

/-- The range learned at the actual arithmetic definition holds for every
dominated observation of its result. Checked Term uses the approved
fixnum bound on a successful reference write. -/
theorem reference_transfer_arithmetic {op : I64Op} {failure : Option ssa.BlockId} {checkedTerm : Bool}
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[index]? = some (arithmeticInstruction op dst lhs rhs failure))
    (known : ValueFacts (ReferenceSlotValues code runtime fi) facts.vals)
    (stored : facts.vals.val[fi.val]? = some table)
    (lookupLeft : opt.facts.get table.deref lhs = ok left)
    (lookupRight : opt.facts.get table.deref rhs = ok right)
    (transfer : opt.facts.arith_fact (i64ArithmeticCode op) left right checkedTerm = ok learned)
    (checked : checkedTerm = true → ∃ z, factValue value = .int z ∧ fixMin ≤ z ∧ z ≤ fixMax)
    (realized : ReferenceSlotValues code runtime fi fi.val dst.val value) :
    gamma learned (factValue value) := by
  obtain ⟨actual, _, lowered⟩ := code.instruction_at atRow atInstruction
  obtain ⟨fail, rfl⟩ := reference_arithmetic_body lowered
  have writes : dst ∈ verifierDestinations (arithmeticInstruction op dst lhs rhs failure) := by
    cases op <;> exact List.mem_cons_self
  obtain ⟨before, a, b, process, trace, eval, readLeft, readRight⟩ :=
    reference_binary_write verified fits edgesFit atRow atInstruction writes lowered known stored realized
  obtain ⟨shape, rfl, rfl⟩ := arithmetic_success eval
  exact reference_arithmetic_fact shape eval (readLeft _ lookupLeft) (readRight _ lookupRight) checked transfer

private theorem reference_division_body {link : CoreToFullSsa.Link} {entry : List ssa.ValId}
    {rem : Bool} {failure : ssa.BlockId} {actual : Block}
    (lowered : CoreToFullSsa.instr f base entry
      (if rem then .IntRem dst lhs rhs failure else .IntDiv dst lhs rhs failure) link = some actual) :
    ∃ raw exit, actual = .prim ⟨divisionOperation rem raw,
      [operand entry lhs, operand entry rhs], [slot entry dst], exit⟩ := by
  have calculation : (coreLowering% divide) f base entry rem dst lhs rhs failure = some actual := by
    cases rem <;> exact lowered
  cases rem <;> unfoldCoreLowering divide at calculation
  all_goals
    dsimp only at calculation
    split at calculation
  all_goals try solve | cases calculation
  all_goals
    change ((coreLowering% continuation) f base (some failure)).bind _ = some actual at calculation
    obtain ⟨exit, _, next⟩ := Option.bind_eq_some_iff.mp calculation
    first | exact ⟨false, exit, (Option.some.inj next).symm⟩
          | exact ⟨true, exit, (Option.some.inj next).symm⟩

theorem reference_transfer_division {rem : Bool} {failure : ssa.BlockId}
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[index]? =
      some (if rem then .IntRem dst lhs rhs failure else .IntDiv dst lhs rhs failure))
    (known : ValueFacts (ReferenceSlotValues code runtime fi) facts.vals)
    (stored : facts.vals.val[fi.val]? = some table)
    (lookupLeft : opt.facts.get table.deref lhs = ok left)
    (lookupRight : opt.facts.get table.deref rhs = ok right)
    (transfer : divisionFact rem left right = ok learned)
    (realized : ReferenceSlotValues code runtime fi fi.val dst.val value) :
    gamma learned (factValue value) ∧ FactWellFormed learned := by
  obtain ⟨actual, _, lowered⟩ := code.instruction_at atRow atInstruction
  obtain ⟨raw, fail, rfl⟩ := reference_division_body lowered
  have writes : dst ∈ verifierDestinations
      (if rem then .IntRem dst lhs rhs failure else .IntDiv dst lhs rhs failure) := by
    cases rem <;> exact List.mem_cons_self
  obtain ⟨before, a, b, process, trace, eval, readLeft, readRight⟩ :=
    reference_binary_write verified fits edgesFit atRow atInstruction writes lowered known stored realized
  exact reference_div_rem_execution (readLeft _ lookupLeft) (readRight _ lookupRight) transfer eval

end BeamcProofs.Opt.FullPassSound.Fold
