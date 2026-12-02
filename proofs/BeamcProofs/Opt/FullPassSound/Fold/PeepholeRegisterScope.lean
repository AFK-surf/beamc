import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceValues
import BeamcProofs.Opt.FullPassSound.Gvn.OperandLayout

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open Extracted.CoreToFullSsa (slot operand)

/-- A source register that becomes in scope along a reference CFG edge
must be defined at the destination of that edge. -/
theorem scope_before_or_written {program : Program} {f : ssa.SsaFunction} {base before after : Nat}
    {code : ReferenceFunctionCode program f base} {id : ssa.ValId} {writes : List Nat}
    (edge : code.cfg.edge before after writes)
    (valid : ReferenceValueInScope code id after) :
    ReferenceValueInScope code id before ∨ ReferenceWriteSite f base id after := by
  obtain ⟨definition, site, dominates⟩ := valid
  by_cases arrival : after = definition
  · exact .inr (arrival.symm ▸ site)
  left
  refine ⟨definition, site, ?_⟩
  rcases dominates with entered | forced
  · exact .inl entered
  · exact .inr (fun bypass => forced (bypass.tail ⟨⟨writes, edge⟩, arrival⟩))

/-- Agreement is indexed by the original SSA values that can be read at
this source PC. A representative may occupy one of the newly allocated
target registers. -/
def ScopedRegisterAgreement {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (representative : ssa.ValId → ssa.ValId)
    (pc : Nat) (source target : RegFile) : Prop :=
  ∀ id, ReferenceValueInScope code id pc →
    target (slot code.entry.params.val (representative id)) = source (slot code.entry.params.val id)

theorem ScopedRegisterAgreement.transfer {program : Program} {f : ssa.SsaFunction} {base before after : Nat}
    {code : ReferenceFunctionCode program f base} {representative : ssa.ValId → ssa.ValId}
    {s s' t t' : RegFile} {writes targetWrites : List Nat}
    (edge : code.cfg.edge before after writes)
    (old : ScopedRegisterAgreement code representative before s t)
    (sourceKept : ∀ reg, reg ∉ writes → s' reg = s reg)
    (targetKept : ∀ reg, reg ∉ targetWrites → t' reg = t reg)
    (updated : ∀ id, ReferenceValueInScope code id after →
      (ReferenceWriteSite f base id after ∨ slot code.entry.params.val id ∈ writes ∨
        slot code.entry.params.val (representative id) ∈ targetWrites) →
      t' (slot code.entry.params.val (representative id)) = s' (slot code.entry.params.val id)) :
    ScopedRegisterAgreement code representative after s' t' := by
  intro id valid
  rcases scope_before_or_written edge valid with earlier | defined
  · by_cases recorded : slot code.entry.params.val id ∈ writes
    · exact updated id valid (.inr (.inl recorded))
    by_cases moved : slot code.entry.params.val (representative id) ∈ targetWrites
    · exact updated id valid (.inr (.inr moved))
    rw [targetKept _ moved, sourceKept _ recorded]
    exact old id earlier
  · exact updated id valid (.inl defined)

theorem ScopedRegisterAgreement.read {program : Program} {f : ssa.SsaFunction} {base pc : Nat}
    {code : ReferenceFunctionCode program f base} {aliases : Slice ssa.ValId}
    {s t : RegFile} (agreement : ScopedRegisterAgreement code (replacementId aliases) pc s t)
    {id : ssa.ValId} (scope : ReferenceValueInScope code id pc) :
    (rewriteReferenceOperand code.entry.params.val aliases (operand code.entry.params.val id)).read t =
      (operand code.entry.params.val id).read s := by
  rw [rewrite_reference_operand]
  exact agreement id scope

end BeamcProofs.Opt.FullPassSound.Fold
