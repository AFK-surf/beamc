import BeamcProofs.Opt.FullPassSound.Fold.ReferenceFacts
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeRegisterScope

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (operand slot)

/-- Every initialized slot in the current scope satisfies the predicate
for its own SSA definition. -/
def ScopedValues {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (valid : ssa.ValId → FullVal → Prop)
    (pc : Nat) (regs : RegFile) : Prop :=
  ∀ {id : ssa.ValId} {value : FullVal}, ReferenceValueInScope code id pc →
    (operand code.entry.params.val id).read regs = some value →
    valid id value

/-- Every initialized slot in the current scope respects the claims for its
own SSA definition. Facts of out-of-scope slots do not constrain reads. -/
def ScopedFacts {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (table : Slice witness.ValFact)
    (pc : Nat) (regs : RegFile) : Prop :=
  ∀ {id : ssa.ValId} {value : FullVal}, ReferenceValueInScope code id pc →
    (operand code.entry.params.val id).read regs = some value →
    FactsProofs.gamma (FactsCheckProofs.getP table.val id) (factValue value)

theorem ScopedValues.move {program : Program} {f : ssa.SsaFunction} {base old new : Nat}
    {code : ReferenceFunctionCode program f base} {predicate : ssa.ValId → FullVal → Prop}
    {before after : RegFile} {writes : List Nat} (checked : ScopedValues code predicate old before)
    (edge : code.cfg.edge old new writes) (effect : RegisterEffect before after writes)
    (updated : ∀ {id : ssa.ValId} {value : FullVal}, ReferenceValueInScope code id new →
      (ReferenceWriteSite f base id new ∨ slot code.entry.params.val id ∈ writes) →
      (operand code.entry.params.val id).read after = some value →
      predicate id value) :
    ScopedValues code predicate new after := by
  intro id value scope read
  rcases scope_before_or_written edge scope with earlier | defined
  · by_cases wrote : slot code.entry.params.val id ∈ writes
    · exact updated scope (.inr wrote) read
    · change after (slot code.entry.params.val id) = some value at read
      rw [effect.unchanged _ wrote] at read
      exact checked earlier read
  · exact updated scope (.inl defined) read

theorem ScopedFacts.move {program : Program} {f : ssa.SsaFunction} {base old new : Nat}
    {code : ReferenceFunctionCode program f base} {table : Slice witness.ValFact}
    {before after : RegFile} {writes : List Nat} (checked : ScopedFacts code table old before)
    (edge : code.cfg.edge old new writes) (effect : RegisterEffect before after writes)
    (updated : ∀ {id : ssa.ValId} {value : FullVal}, ReferenceValueInScope code id new →
      (ReferenceWriteSite f base id new ∨ slot code.entry.params.val id ∈ writes) →
      (operand code.entry.params.val id).read after = some value →
      FactsProofs.gamma (FactsCheckProofs.getP table.val id) (factValue value)) :
    ScopedFacts code table new after :=
  ScopedValues.move checked edge effect updated

end BeamcProofs.Opt.FullPassSound.Fold
