import BeamcProofs.Opt.FullPassSound.Fold.CheckedWrites
import BeamcProofs.Opt.FullPassSound.Fold.ComparisonFacts
import BeamcProofs.Opt.FullPassSound.Fold.BranchComparisonValues
import BeamcProofs.Opt.FullPassSound.Fold.DivisionExecution

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Spec
open FactsCheckProofs (InstrOK get_eq getP)
open FactsProofs (gamma)

private theorem comparison_eval_fact {equality boxed : Bool}
    {runtime : Runtime World} {caller : Nat} {process after : Process World}
    {left right learned : witness.ValFact} {a b output : FullVal} {tested : U8} {trace : Trace}
    (lhs : gamma left (factValue a)) (rhs : gamma right (factValue b))
    (testedAt : (if equality then opt.facts.decide_eq left right else opt.facts.decide_lt left right) = ok tested)
    (inferred : opt.facts.bool_fact tested = ok learned)
    (evaluated : (comparisonOp equality boxed).eval runtime caller process [a, b] =
      .values [output] after trace) :
    gamma learned (factValue output) := by
  cases equality <;> cases a <;> cases b <;> try solve | cases boxed <;> cases evaluated
  case false.i64.i64 x y =>
    have same : factValue output = factValue (.bool (decide (x < y))) := by
      cases boxed
      all_goals
        have outputAt := (List.cons.inj (PrimOutcome.values.inj evaluated).1).1
        rw [← outputAt]
      by_cases less : x < y <;> simp [factValue, less, atomFalse, atomTrue]
    rw [same]
    exact integer_lt_fact lhs rhs testedAt inferred
  case true.i64.i64 x y =>
    have exactWord : (x == y) = decide (x.toInt = y.toInt) := by
      by_cases equal : x = y
      · subst y
        simp
      · have projected : x.toInt ≠ y.toInt := fun h =>
          equal (by simpa only [Int64.ofInt_toInt] using congrArg Int64.ofInt h)
        cases same : x == y
        · simp only [projected, decide_false]
        · exact False.elim (equal (beq_iff_eq.mp same))
    have same : factValue output = factValue (.bool (x == y)) := by
      cases boxed
      all_goals
        have outputAt := (List.cons.inj (PrimOutcome.values.inj evaluated).1).1
        rw [← outputAt]
      cases x == y <;> simp [factValue, atomFalse, atomTrue]
    rw [same, exactWord]
    exact integer_eq_fact lhs rhs testedAt inferred

private theorem checked_binary_result {core : ssa.SsaProgram} {facts : opt.facts.Facts}
    {fi : Usize} {dst lhs rhs : ssa.ValId} {opcode : ssa.SsaInstr}
    {a b output : FullVal} {table : alloc.vec.Vec witness.ValFact}
    (checked : InstrOK core fi.val opcode facts)
    (accepted : opt.util.BitSet.contains facts.accepted fi = ok true)
    (tableAt : facts.vals.val[fi.val]? = some table)
    (left : gamma (getP table.val lhs) (factValue a))
    (right : gamma (getP table.val rhs) (factValue b))
    {infer : witness.ValFact → witness.ValFact → Result witness.ValFact}
    (defs : opt.ir.instr_defs opcode (alloc.vec.Vec.new ssa.ValId) =
      alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst)
    (computes : ∀ f, opt.facts.transfer f core.literals.deref opcode table.deref facts.rets.deref
      (alloc.vec.Vec.new witness.ValFact) = (do
        let first ← opt.facts.get table.deref lhs
        let second ← opt.facts.get table.deref rhs
        let fact ← infer first second
        alloc.vec.Vec.push (alloc.vec.Vec.new witness.ValFact) fact))
    (correct : ∀ {l r fact}, gamma l (factValue a) → gamma r (factValue b) →
      infer l r = ok fact → gamma fact (factValue output)) :
    gamma (getP table.val dst) (factValue output) := by
  have inspected := checked
  obtain ⟨f, actual, outputs, destinations, functionAt, atRow, transfer, defines, _, _⟩ := inspected
  cases Option.some.inj (atRow.symm.trans tableAt)
  have pushDef := defs ▸ defines
  have destination : destinations.val[0]? = some dst := by
    rw [push_ok _ _ _ pushDef]
    rfl
  have computation := (computes f).symm.trans transfer
  rw [get_eq, get_eq, FactsCheckProofs.deref_val] at computation
  simp only [bind_ok, bind_eq_ok] at computation
  obtain ⟨fact, learned, pushed⟩ := computation
  have result := correct left right learned
  have valid : TransferFacts (fun _ _ value => value = output) fi destinations outputs := by
    refine singleton_transfer_facts (realized := fun _ _ value => value = output) (fi := fi)
      pushDef pushed ?_
    intro v observed
    change v = output at observed
    rwa [observed]
  exact checked_written_value checked accepted functionAt tableAt defines transfer destination valid

/-- A comparison uses the checker transfer for its actual input pair. -/
theorem checked_comparison_result {core : ssa.SsaProgram} {facts : opt.facts.Facts}
    {fi : Usize} {dst lhs rhs : ssa.ValId} {equality boxed : Bool}
    {runtime : Runtime World} {caller : Nat} {process after : Process World} {trace : Trace}
    {a b output : FullVal} {table : alloc.vec.Vec witness.ValFact}
    (checked : InstrOK core fi.val (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs) facts)
    (accepted : opt.util.BitSet.contains facts.accepted fi = ok true)
    (tableAt : facts.vals.val[fi.val]? = some table)
    (left : gamma (getP table.val lhs) (factValue a))
    (right : gamma (getP table.val rhs) (factValue b))
    (evaluated : (comparisonOp equality boxed).eval runtime caller process [a, b] =
      .values [output] after trace) :
    gamma (getP table.val dst) (factValue output) := by
  let infer l r := Std.bind (if equality then opt.facts.decide_eq l r else opt.facts.decide_lt l r) opt.facts.bool_fact
  refine checked_binary_result checked accepted tableAt left right (infer := infer)
    (by cases equality <;> rfl) (fun _ => by
      cases equality <;> simp only [infer, opt.facts.transfer, Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]) ?_
  intro l r fact lFact rFact made
  change Std.bind _ opt.facts.bool_fact = ok fact at made
  rw [bind_eq_ok] at made
  obtain ⟨test, tested, computed⟩ := made
  exact comparison_eval_fact lFact rFact tested computed evaluated

/-- The checker comparison also covers the actual signed division or
remainder result written to its destination. -/
theorem checked_division_result {core : ssa.SsaProgram} {facts : opt.facts.Facts}
    {fi : Usize} {dst lhs rhs : ssa.ValId} {failure : ssa.BlockId} {rem raw : Bool}
    {runtime : Runtime World} {caller : Nat} {process after : Process World} {trace : Trace}
    {a b output : FullVal} {table : alloc.vec.Vec witness.ValFact}
    (checked : InstrOK core fi.val (if rem then .IntRem dst lhs rhs failure else .IntDiv dst lhs rhs failure) facts)
    (accepted : opt.util.BitSet.contains facts.accepted fi = ok true)
    (tableAt : facts.vals.val[fi.val]? = some table)
    (left : gamma (getP table.val lhs) (factValue a))
    (right : gamma (getP table.val rhs) (factValue b))
    (evaluated : (divisionOperation rem raw).eval runtime caller process [a, b] =
      .values [output] after trace) :
    gamma (getP table.val dst) (factValue output) :=
  checked_binary_result checked accepted tableAt left right (infer := divisionFact rem)
    (by cases rem <;> rfl) (fun _ => by cases rem <;> rfl)
    (fun l r learned => (reference_div_rem_execution l r learned evaluated).1)

end BeamcProofs.Opt.FullPassSound.Fold
