import BeamcProofs.Opt.FactsCheckSound
import BeamcProofs.Opt.FullPassSound.Fold.ArithmeticTransfer

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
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

end BeamcProofs.Opt.FullPassSound.Fold
