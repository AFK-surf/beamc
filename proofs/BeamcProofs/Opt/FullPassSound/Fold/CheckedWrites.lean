import BeamcProofs.Opt.FullPassSound.Fold.CheckedClaims
import BeamcProofs.Opt.FullPassSound.Fold.BoxTransfer
import BeamcProofs.Opt.FullPassSound.Fold.ArithmeticExecution
import BeamcProofs.Opt.FullPassSound.Fold.ReturnFacts

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (push_ok)
open Spec
open FactsCheckProofs (InstrOK get_eq)
open FactsProofs (gamma leq_eq leq_sound)

theorem checked_written_value {sourceProgram : ssa.SsaProgram} {f : ssa.SsaFunction}
    {fi : Usize} {facts : opt.facts.Facts} {instruction : ssa.SsaInstr}
    {table : alloc.vec.Vec witness.ValFact}
    {destinations : alloc.vec.Vec ssa.ValId} {outputs : alloc.vec.Vec witness.ValFact}
    {id : ssa.ValId} {index : Nat} {result : FullVal}
    (checked : InstrOK sourceProgram fi.val instruction facts)
    (accepted : opt.util.BitSet.contains facts.accepted fi = ok true)
    (functionAt : sourceProgram.functions.val[fi.val]? = some f)
    (tableAt : facts.vals.val[fi.val]? = some table)
    (defines : opt.ir.instr_defs instruction (alloc.vec.Vec.new _) = ok destinations)
    (learned : opt.facts.transfer f sourceProgram.literals.deref instruction table.deref facts.rets.deref
      (alloc.vec.Vec.new _) = ok outputs)
    (destination : destinations.val[index]? = some id)
    (valid : TransferFacts (fun _ _ value => value = result) fi destinations outputs) :
    gamma (FactsCheckProofs.getP table.val id) (factValue result) := by
  have inputClaim : opt.facts.get table.deref id =
      ok (FactsCheckProofs.getP table.val id) := by
    rw [get_eq, FactsCheckProofs.deref_val]
  have covers := checked_transfer_covers_claim checked accepted functionAt tableAt destination learned defines inputClaim
  have check : opt.facts.leq (outputs.val.getD index .Any) (FactsCheckProofs.getP table.val id) = ok true := by
    rw [leq_eq, covers]
  apply leq_sound _ _ check
  rw [List.getD_eq_getElem?_getD]
  cases computed : outputs.val[index]? with
  | none => trivial
  | some fact => exact valid destination computed rfl

/-- Execution of an integer box preserves the fact the production checker
approved for the raw operand. -/
theorem checked_box_result {sourceProgram : ssa.SsaProgram} {facts : opt.facts.Facts}
    {fi : Usize} {dst src : ssa.ValId}
    {runtime : Runtime World} {caller : Nat} {process returned : Process World}
    {input output : FullVal} {trace : Trace}
    {table : alloc.vec.Vec witness.ValFact}
    (checked : InstrOK sourceProgram fi.val (.BoxI64 dst src) facts)
    (accepted : opt.util.BitSet.contains facts.accepted fi = ok true)
    (tableAt : facts.vals.val[fi.val]? = some table)
    (known : gamma (FactsCheckProofs.getP table.val src) (factValue input))
    (evaluated : Prim.eval runtime caller process .boxI64 [input] = .values [output] returned trace) :
    gamma (FactsCheckProofs.getP table.val dst) (factValue output) := by
  have inspected := checked
  obtain ⟨f, actual, outputs, destinations, functionAt, atRow, transfers, defines, _, _⟩ := inspected
  cases Option.some.inj (atRow.symm.trans tableAt)
  have destination : destinations.val[0]? = some dst := by
    change alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst = ok destinations at defines
    rw [push_ok _ _ _ defines]
    rfl
  have same : factValue output = factValue input := by
    cases input <;> cases evaluated
    rfl
  have valid : TransferFacts (fun _ _ value => value = output) fi destinations outputs := by
    refine transfer_box_i64 (realized := fun _ _ value => value = output) (fi := fi) defines transfers ?_
    intro fact value read actualValue
    change value = output at actualValue
    rw [get_eq, FactsCheckProofs.deref_val] at read
    cases Result.ok_injective read
    rw [actualValue, same]
    exact known
  exact checked_written_value checked accepted functionAt tableAt defines transfers destination valid

/-- Successful checked unboxing preserves the argument's fact and also
justifies the default fixnum range used by the transfer. -/
theorem checked_unbox_result {sourceProgram : ssa.SsaProgram} {facts : opt.facts.Facts}
    {fi : Usize} {dst src : ssa.ValId} {failure : ssa.BlockId}
    {runtime : Runtime World} {caller : Nat} {process returned : Process World}
    {input output : FullVal} {trace : Trace}
    {table : alloc.vec.Vec witness.ValFact}
    (checked : InstrOK sourceProgram fi.val (.UnboxI64 dst src failure) facts)
    (accepted : opt.util.BitSet.contains facts.accepted fi = ok true)
    (tableAt : facts.vals.val[fi.val]? = some table)
    (known : gamma (FactsCheckProofs.getP table.val src) (factValue input))
    (evaluated : Prim.eval runtime caller process .unboxI64 [input] = .values [output] returned trace) :
    gamma (FactsCheckProofs.getP table.val dst) (factValue output) := by
  have inspected := checked
  obtain ⟨f, actual, outputs, destinations, functionAt, atRow, transfers, defines, _, _⟩ := inspected
  cases Option.some.inj (atRow.symm.trans tableAt)
  have destination : destinations.val[0]? = some dst := by
    change alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst = ok destinations at defines
    rw [push_ok _ _ _ defines]
    rfl
  obtain ⟨same, bounded⟩ := reference_unbox_int_fact runtime caller process evaluated
  have valid : TransferFacts (fun _ _ value => value = output) fi destinations outputs := by
    refine transfer_unbox_i64 (realized := fun _ _ value => value = output) (fi := fi)
      defines transfers ?_ (fun _ sameOutput => sameOutput.symm ▸ bounded)
    intro fact value read actualValue
    change value = output at actualValue
    rw [get_eq, FactsCheckProofs.deref_val] at read
    cases Result.ok_injective read
    rw [actualValue, same]
    exact known
  exact checked_written_value checked accepted functionAt tableAt defines transfers destination valid

/-- The approved checked-Term bound and the two actual operand facts
justify the successful arithmetic write checked by the witness verifier. -/
theorem checked_arithmetic_result {sourceProgram : ssa.SsaProgram} {facts : opt.facts.Facts}
    {fi : Usize} {dst lhs rhs : ssa.ValId} {op : I64Op} {failure : Option ssa.BlockId}
    {runtime : Runtime World} {caller : Nat} {process : Process World} {primitive : Prim}
    {a b output : FullVal} {table : alloc.vec.Vec witness.ValFact}
    (checked : InstrOK sourceProgram fi.val (arithmeticInstruction op dst lhs rhs failure) facts)
    (accepted : opt.util.BitSet.contains facts.accepted fi = ok true)
    (tableAt : facts.vals.val[fi.val]? = some table)
    (first : gamma (FactsCheckProofs.getP table.val lhs) (factValue a))
    (second : gamma (FactsCheckProofs.getP table.val rhs) (factValue b))
    (shape : ArithmeticValues op primitive [a, b] output)
    (evaluated : primitive.eval runtime caller process [a, b] = .values [output] process [])
    (bounded : ∀ f, sourceProgram.functions.val[fi.val]? = some f → failure.isSome = true →
      opt.facts.is_term f dst = ok true → ∃ z, factValue output = .int z ∧ fixMin ≤ z ∧ z ≤ fixMax) :
    gamma (FactsCheckProofs.getP table.val dst) (factValue output) := by
  have inspected := checked
  obtain ⟨f, actual, outputs, destinations, functionAt, atRow, transfers, defines, _, _⟩ := inspected
  cases Option.some.inj (atRow.symm.trans tableAt)
  have pushDef : alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst = ok destinations := by
    cases op <;> exact defines
  have destination : destinations.val[0]? = some dst := by
    rw [push_ok _ _ _ pushDef]
    rfl
  let checkedTerm := if failure.isSome then opt.facts.is_term f dst else ok false
  have computation : (do
      let left ← opt.facts.get table.deref lhs
      let right ← opt.facts.get table.deref rhs
      let term ← checkedTerm
      let fact ← opt.facts.arith_fact (i64ArithmeticCode op) left right term
      alloc.vec.Vec.push (alloc.vec.Vec.new witness.ValFact) fact) = ok outputs := by
    cases op <;> cases failure <;>
      simpa [checkedTerm, arithmeticInstruction, i64ArithmeticCode, opt.facts.transfer,
        core.option.Option.is_some, Std.bind_assoc] using transfers
  rw [get_eq, get_eq, FactsCheckProofs.deref_val] at computation
  simp only [bind_ok, BeamcProofs.Ssa.bind_eq_ok] at computation
  obtain ⟨term, typed, fact, learned, pushed⟩ := computation
  have resultFact := reference_arithmetic_fact shape evaluated first second (fun yes => by
    subst term
    by_cases has : failure.isSome = true
    · exact bounded f functionAt has (by simpa only [checkedTerm, has, ite_true] using typed)
    · have impossible : (ok false : Result Bool) = ok true := by
        simpa only [checkedTerm, ite_eq_right has] using typed
      cases Result.ok_injective impossible) learned
  have valid : TransferFacts (fun _ _ value => value = output) fi destinations outputs := by
    refine singleton_transfer_facts (realized := fun _ _ value => value = output) (fi := fi) pushDef pushed ?_
    intro value equal
    change value = output at equal
    rwa [equal]
  exact checked_written_value checked accepted functionAt tableAt defines transfers destination valid

/-- The witness verifier compares each direct call destination with the
matching callee return fact. At a resumed call, the actual return supplies
exactly the fact needed for that caller slot. -/
theorem checked_direct_return_destination
    {sourceProgram : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Usize}
    {destinations arguments : alloc.vec.Vec ssa.ValId} {callee : ssa.FuncId}
    {failure : Option ssa.BlockId} {table : alloc.vec.Vec witness.ValFact}
    {index : Nat} {id : ssa.ValId} {value : FullVal}
    (checked : InstrOK sourceProgram fi.val (.CallDirect destinations callee arguments failure) facts)
    (accepted : opt.util.BitSet.contains facts.accepted fi = ok true)
    (tableAt : facts.vals.val[fi.val]? = some table)
    (destination : destinations.val[index]? = some id)
    (returned : gamma (directReturnFact facts.rets.deref callee.val index) (factValue value)) :
    gamma (FactsCheckProofs.getP table.val id) (factValue value) := by
  have inspected := checked
  obtain ⟨f, actual, outputs, defs, functionAt, atRow, transfer, defines, _, _⟩ := inspected
  cases Option.some.inj (atRow.symm.trans tableAt)
  have readDef : defs.val[index]? = some id := by
    rw [Dce.production_destinations defines]
    exact destination
  have claim : opt.facts.get table.deref id = ok (FactsCheckProofs.getP table.val id) := by
    rw [get_eq, FactsCheckProofs.deref_val]
  have covers := checked_transfer_covers_claim checked accepted functionAt tableAt readDef transfer defines claim
  apply leq_sound _ _ (by rw [leq_eq, covers])
  rw [List.getD_eq_getElem?_getD]
  cases fromResult : outputs.val[index]? with
  | none => trivial
  | some fact =>
    have runs : opt.facts.transfer_loop0 destinations facts.rets.deref (alloc.vec.Vec.new witness.ValFact)
        (UScalar.cast .Usize callee) 0#usize = ok outputs := by
      simpa only [opt.facts.transfer, lift, bind_ok] using transfer
    have learnedAt := direct_return_facts runs fromResult
    rw [BeamcProofs.Ssa.cast_usize] at learnedAt
    exact learnedAt.symm ▸ returned

end BeamcProofs.Opt.FullPassSound.Fold
