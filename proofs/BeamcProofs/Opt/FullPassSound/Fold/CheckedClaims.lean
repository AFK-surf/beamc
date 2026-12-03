import BeamcProofs.Opt.FactsCheckSound
import BeamcProofs.Opt.FullPassSound.Fold.ArithmeticTransfer
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeArithmeticRule

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open FactsCheckProofs (InstrOK)

/-- A nontrivial claim for a destination in an accepted function must
cover its actual abstract transfer. This is the production check at
opt/facts.rs:1884–1903, including definitions with no successful write. -/
theorem checked_transfer_covers_claim {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {fi : Usize} {facts : opt.facts.Facts} {instruction : ssa.SsaInstr}
    {defs : alloc.vec.Vec ssa.ValId} {values learned : alloc.vec.Vec witness.ValFact}
    {destination : ssa.ValId} {claimed : witness.ValFact} {position : Nat}
    (validated : InstrOK core fi.val instruction facts)
    (accepted : opt.util.BitSet.contains facts.accepted fi = ok true)
    (functionAt : core.functions.val[fi.val]? = some f)
    (valueRow : facts.vals.val[fi.val]? = some values)
    (atDest : defs.val[position]? = some destination)
    (output : opt.facts.transfer f core.literals.deref instruction values.deref facts.rets.deref
      (alloc.vec.Vec.new witness.ValFact) = ok learned)
    (defines : opt.ir.instr_defs instruction (alloc.vec.Vec.new ssa.ValId) = ok defs)
    (claim : opt.facts.get values.deref destination = ok claimed) :
    FactsProofs.leqP (learned.val.getD position .Any) claimed = true := by
  obtain ⟨source, row, transfer, destinations, atSource, atRow, computation, definitions, checked, _⟩ := validated
  cases Option.some.inj (atSource.symm.trans functionAt)
  cases Option.some.inj (atRow.symm.trans valueRow)
  cases Result.ok_injective (computation.symm.trans output)
  cases Result.ok_injective (definitions.symm.trans defines)
  have hacc : InterfProofs.bmem facts.accepted fi.val = true := by
    rw [InterfProofs.contains_eq] at accepted
    exact Result.ok_injective accepted
  obtain ⟨within, sameDest⟩ := List.getElem?_eq_some_iff.mp atDest
  have stable := checked hacc position within
  rw [sameDest] at stable
  rw [FactsCheckProofs.get_eq, FactsCheckProofs.deref_val] at claim
  simpa only [Result.ok_injective claim] using stable

/-- In the unchecked arithmetic case, a certificate that claims a
nontrivial result requires a successful production range computation.
A merely vacuous runtime fact at an overflowing result cannot justify
constant materialization. -/
theorem unchecked_arithmetic_has_range {op : U8} {a b learned claimed : witness.ValFact}
    (run : opt.facts.arith_fact op a b false = ok learned)
    (covers : FactsProofs.leqP learned claimed = true) (useful : claimed ≠ .Any) :
    ∃ certified, opt.facts.arith_proven_small op a b = ok (some certified) ∧ certified = learned := by
  unfold opt.facts.arith_fact at run
  rw [bind_eq_ok] at run
  obtain ⟨candidate, computed, run⟩ := run
  cases candidate with
  | none =>
    cases Result.ok_injective run
    cases claimed <;> contradiction
  | some fact =>
    cases Result.ok_injective run
    exact ⟨_, computed, rfl⟩

/-- Recover the arithmetic interval from the exact computed transfer and
its checked coverage, including a candidate from the local solver. -/
theorem arithmetic_range_of_transfer {f : ssa.SsaFunction}
    {lits : Slice ssa.LitNode} {values : Slice witness.ValFact}
    {rets : Slice (alloc.vec.Vec witness.ValFact)} {op : Spec.I64Op}
    {dst lhs rhs : ssa.ValId} {out : alloc.vec.Vec witness.ValFact} {left right claimed : witness.ValFact}
    (transferred : opt.facts.transfer f lits (arithmeticInstruction op dst lhs rhs) values rets
      (alloc.vec.Vec.new witness.ValFact) = ok out)
    (readLeft : opt.facts.get values lhs = ok left)
    (readRight : opt.facts.get values rhs = ok right)
    (covers : FactsProofs.leqP (out.val.getD 0 .Any) claimed = true)
    (useful : claimed ≠ .Any) :
    ∃ computed, opt.facts.arith_proven_small (i64ArithmeticCode op) left right = ok (some computed) := by
  have transfer : ∃ learned, opt.facts.arith_fact (i64ArithmeticCode op) left right false = ok learned ∧
      out.val = [learned] := by
    cases op <;> simp only [arithmeticInstruction, i64ArithmeticCode, opt.facts.transfer, readLeft,
      readRight, bind_ok] at transferred ⊢
    all_goals
      change Std.bind (opt.facts.arith_fact _ left right false) _ = _ at transferred
      rw [bind_eq_ok] at transferred
      obtain ⟨learned, computed, written⟩ := transferred
      exact ⟨learned, computed, push_ok _ _ _ written⟩
  obtain ⟨learned, computation, contents⟩ := transfer
  rw [contents] at covers
  have covered : FactsProofs.leqP learned claimed = true := covers
  obtain ⟨fact, range, _⟩ := unchecked_arithmetic_has_range computation covered useful
  exact ⟨fact, range⟩


/-- An accepted initial claim for an actual unchecked arithmetic instruction
can be informative only if the production checker obtained a range for it. -/
theorem checked_arithmetic_range {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {fi : Usize} {facts : opt.facts.Facts} {op : Spec.I64Op}
    {dst lhs rhs : ssa.ValId} {row : alloc.vec.Vec witness.ValFact} {left right claimed : witness.ValFact}
    (checked : InstrOK core fi.val (arithmeticInstruction op dst lhs rhs) facts)
    (accepted : opt.util.BitSet.contains facts.accepted fi = ok true)
    (functionAt : core.functions.val[fi.val]? = some f)
    (valueRow : facts.vals.val[fi.val]? = some row)
    (readLeft : opt.facts.get row.deref lhs = ok left)
    (readRight : opt.facts.get row.deref rhs = ok right)
    (claim : opt.facts.get row.deref dst = ok claimed) (useful : claimed ≠ .Any) :
    ∃ computed, opt.facts.arith_proven_small (i64ArithmeticCode op) left right = ok (some computed) := by
  have inspected := checked
  obtain ⟨actual, stored, out, destinations, actualAt, storedAt, transferred, defines, _⟩ := inspected
  have fEq := Option.some.inj (actualAt.symm.trans functionAt)
  have rowEq := Option.some.inj (storedAt.symm.trans valueRow)
  subst actual
  subst stored
  have dsts : destinations.val = [dst] := by
    cases op <;> exact push_ok _ _ _ defines
  have position : destinations.val[0]? = some dst := by simp [dsts]
  have coverage := checked_transfer_covers_claim checked accepted functionAt valueRow
    position transferred defines claim
  exact arithmetic_range_of_transfer transferred readLeft readRight coverage useful

end BeamcProofs.Opt.FullPassSound.Fold
