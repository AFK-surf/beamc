import BeamcProofs.Opt.FullPassSound.Fold.MaterializationGuard
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceNumericTransfers

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open CoreToFullSsa (operand)
open FactsProofs (gamma)

/-- Operand representations used by the production materializer,
restricted to instructions it actually turns into constants. -/
inductive MaterializationReads (f : ssa.SsaFunction) (entry : List ssa.ValId) (regs : RegFile) :
    ssa.ValId → ssa.SsaInstr → Prop where
  | box {dst src : ssa.ValId} {value : Int64} :
      f.val_types.val[dst.val]? = some .Term →
      (operand entry src).read regs = some (.i64 value) →
      MaterializationReads f entry regs dst (.BoxI64 dst src)
  | unbox {dst src : ssa.ValId} {failure : ssa.BlockId} {value : Int} :
      f.val_types.val[dst.val]? = some .I64 →
      (operand entry src).read regs = some (.int value) →
      MaterializationReads f entry regs dst (.UnboxI64 dst src failure)
  | comparison {dst lhs rhs : ssa.ValId} {left right : Int64} (same : Bool) :
      f.val_types.val[dst.val]? = some .Term →
      (operand entry lhs).read regs = some (.i64 left) →
      (operand entry rhs).read regs = some (.i64 right) →
      MaterializationReads f entry regs dst (if same then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs)
  | boxedArithmetic {dst lhs rhs : ssa.ValId} {left right : Int}
      {op : I64Op} {failure : Option ssa.BlockId} :
      f.val_types.val[dst.val]? = some .Term →
      (operand entry lhs).read regs = some (.int left) →
      (operand entry rhs).read regs = some (.int right) →
      MaterializationReads f entry regs dst (arithmeticInstruction op dst lhs rhs failure)
  | clearedRaw {dst lhs rhs : ssa.ValId} {left right : Int64}
      {op : I64Op} {failure : ssa.BlockId} :
      f.val_types.val[dst.val]? = some .I64 →
      (operand entry lhs).read regs = some (.i64 left) →
      (operand entry rhs).read regs = some (.i64 right) →
      MaterializationReads f entry regs dst (arithmeticInstruction op dst lhs rhs (some failure))

private theorem unbox_materialization_test {f : ssa.SsaFunction} {facts : opt.facts.Facts} {fi : Usize}
    {dst src : ssa.ValId} {fail : ssa.BlockId} {checked : ssa.SsaInstr}
    (fromSource : checked = .UnboxI64 dst src fail ∨ ClearedOverflow fi facts (.UnboxI64 dst src fail) checked)
    (guard : MaterializationGuard f fi facts checked) : opt.fold.is_int facts fi src = ok true := by
  rcases fromSource with rfl | impossible
  · generalize shape : ssa.SsaInstr.UnboxI64 dst src fail = instruction at guard
    cases guard
    all_goals first
      | (cases shape; assumption)
      | cases shape
      | (cases ‹Bool› <;> cases shape)
      | (cases ‹I64Op› <;> cases shape)
  · cases impossible

private theorem materialized_raw_range {f : ssa.SsaFunction} {fi : Usize} {facts : opt.facts.Facts}
    {op : I64Op} {dst lhs rhs : ssa.ValId} {failure : ssa.BlockId} {checked : ssa.SsaInstr}
    (fromSource : checked = arithmeticInstruction op dst lhs rhs (some failure) ∨
      ClearedOverflow fi facts (arithmeticInstruction op dst lhs rhs (some failure)) checked)
    (guard : MaterializationGuard f fi facts checked) :
    ∃ left right result, opt.facts.Facts.val facts fi lhs = ok left ∧
      opt.facts.Facts.val facts fi rhs = ok right ∧
      opt.facts.arith_proven_small (i64ArithmeticCode op) left right = ok (some result) := by
  rcases fromSource with rfl | removed
  · generalize shape : arithmeticInstruction op dst lhs rhs (some failure) = instruction at guard
    cases op <;> cases guard
    all_goals first
      | cases shape
      | (cases ‹Bool› <;> cases shape)
      | (cases ‹I64Op› <;> cases shape)
  · cases op <;> cases removed <;> assumption

/-- Once the used representation is known, the production guard and the
actual operand facts supply the successful reference evaluation. -/
theorem materialization_evaluates_from_reads {f checkedIn : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {body : PrimBlock} {instruction : ssa.SsaInstr}
    {dst : ssa.ValId} {runtime : Runtime World} {state : State World} {fi : Usize} {facts : opt.facts.Facts}
    (compiled : CoreToFullSsa.instr f base entry instruction link = some (.prim body))
    (operands : MaterializationReads f entry state.frame.regs dst instruction)
    (guarded : ∃ checked, (checked = instruction ∨ ClearedOverflow fi facts instruction checked) ∧
      MaterializationGuard checkedIn fi facts checked)
    (wellFormed : FactRowsWellFormed facts.vals)
    (valid : ∀ {id fact value}, operand entry id ∈ body.args →
      opt.facts.Facts.val facts fi id = ok fact →
      (operand entry id).read state.frame.regs = some value → gamma fact (factValue value)) :
    ∃ args value, body.args.mapM (Operand.read state.frame.regs) = some args ∧
      body.op.eval runtime state.currentModule state.process args = .values [value] state.process [] ∧
      MaterializationRep f dst value := by
  cases operands with
  | box typed read => exact box_materialization_evaluates compiled typed read
  | @unbox src failure value typed read =>
    obtain ⟨checked, tests, enabled⟩ := guarded
    obtain ⟨exit, _, lowered⟩ := Option.bind_eq_some_iff.mp compiled
    have readsSrc : operand entry src ∈ body.args := by
      cases Option.some.inj lowered
      exact List.mem_cons_self
    exact unbox_materialization_evaluates compiled typed read wellFormed
      (unbox_materialization_test tests enabled) (fun stored => valid readsSrc stored read)
  | comparison equality typed left right =>
    exact comparison_materialization_evaluates (equality := equality) compiled typed left right
  | @boxedArithmetic lhs rhs left right op failure typed readLeft readRight =>
    cases failure with
    | none => exact boxed_arithmetic_materialization compiled typed readLeft readRight
    | some failure =>
      obtain ⟨checked, tests, enabled⟩ := guarded
      obtain ⟨leftFact, rightFact, _, leftAt, rightAt, range⟩ := materialized_raw_range tests enabled
      obtain ⟨exit, shape⟩ := reference_arithmetic_body compiled
      cases Block.prim.inj shape
      exact checked_boxed_arithmetic_materialization compiled typed readLeft readRight range
        (fact_well_formed_of_val wellFormed leftAt) (fact_well_formed_of_val wellFormed rightAt)
        (valid List.mem_cons_self leftAt readLeft)
        (valid (List.mem_cons_of_mem _ List.mem_cons_self) rightAt readRight)
  | @clearedRaw lhs rhs left right op failure typed readLeft readRight =>
    obtain ⟨checked, tests, enabled⟩ := guarded
    obtain ⟨leftFact, rightFact, _, leftAt, rightAt, range⟩ := materialized_raw_range tests enabled
    obtain ⟨exit, shape⟩ := reference_raw_arithmetic_body typed compiled
    cases Block.prim.inj shape
    exact raw_arithmetic_materialization compiled typed readLeft readRight range
      (valid List.mem_cons_self leftAt readLeft)
      (valid (List.mem_cons_of_mem _ List.mem_cons_self) rightAt readRight)

end BeamcProofs.Opt.FullPassSound.Fold
