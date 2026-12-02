import BeamcProofs.Opt.FullPassSound.Gvn.SoundScan

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted.CoreToFullSsa (operand slot)

private def sourceIdAtSlot (entry : List ssa.ValId) (index : Nat) : Option ssa.ValId :=
  if index < entry.length then entry[index]?
  else if index - entry.length < 2 ^ 32 then
    some ⟨BitVec.ofNat 32 (index - entry.length)⟩
  else none

private theorem source_id_at_slot (entry : List ssa.ValId) (id : ssa.ValId) :
    sourceIdAtSlot entry (slot entry id) = some id := by
  unfold slot
  cases atEntry : entry.idxOf? id with
  | none =>
    unfold sourceIdAtSlot
    have outside : ¬entry.length + id.val < entry.length := by omega
    rw [ite_eq_right outside, Nat.add_sub_cancel_left]
    have fits : id.val < 2 ^ 32 := id.bv.isLt
    rw [ite_eq_left fits]
    apply congrArg some
    apply UScalar.eq_of_val_eq
    change (BitVec.ofNat 32 id.val).toNat = id.val
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  | some index =>
    obtain ⟨inside, found, _⟩ := List.idxOf?_eq_some_iff.mp atEntry
    unfold sourceIdAtSlot
    rw [ite_eq_left inside, List.getElem?_eq_getElem inside, found]

/-- Transport the actual resolved CoreSSA substitution to the register
numbers used by reference lowering. Constants and the invalid parameter
zero have no SSA identifier to rewrite. -/
def rewriteReferenceOperand (entry : List ssa.ValId) (aliases : Slice ssa.ValId) : Operand → Operand
  | .param (index + 1) =>
    match sourceIdAtSlot entry index with
    | some value => operand entry (replacementId aliases value)
    | none => .param (index + 1)
  | other => other

theorem rewrite_reference_operand (entry : List ssa.ValId) (aliases : Slice ssa.ValId) (id : ssa.ValId) :
    rewriteReferenceOperand entry aliases (operand entry id) = operand entry (replacementId aliases id) := by
  simp only [operand, rewriteReferenceOperand, source_id_at_slot]

theorem production_reference_operand {entry : List ssa.ValId} {aliases : Slice ssa.ValId}
    {source target : ssa.ValId} (edited : opt.ir.r source aliases = ok target) :
    rewriteReferenceOperand entry aliases (operand entry source) = operand entry target := by
  rw [rewrite_reference_operand, production_operand_replacement edited]

theorem production_reference_operand_list {entry : List ssa.ValId}
    {aliases input output : Slice ssa.ValId} (edited : opt.ir.r_all input aliases = ok output) :
    (input.val.map (operand entry)).map (rewriteReferenceOperand entry aliases) =
      output.val.map (operand entry) := by
  simp only [production_operand_list_replacement edited, List.map_map, Function.comp_def,
    rewrite_reference_operand]

theorem ScopedAliases.replacement {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World} {aliases : Slice ssa.ValId}
    (valid : ScopedAliases code runtime aliases) (id : ssa.ValId) :
    f.val_types.val[id.val]? = f.val_types.val[(replacementId aliases id).val]? ∧
      ReferenceValueAlias code runtime id (replacementId aliases id) := by
  unfold replacementId
  cases lookup : aliases.val[id.val]? with
  | none => exact ⟨rfl, ReferenceValueAlias.refl id⟩
  | some replacement => exact valid id replacement lookup

/-- A resolved operand reads the same reference value when the original
operand's source definition dominates this instruction. -/
theorem ScopedAliases.rewrite_reference_read {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World} {aliases : Slice ssa.ValId}
    (valid : ScopedAliases code runtime aliases) {id : ssa.ValId}
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (run : ReferenceRun code.cfg runtime program process args callers state)
    (scope : ReferenceValueInScope code id state.frame.point.pc) :
    (rewriteReferenceOperand code.entry.params.val aliases (operand code.entry.params.val id)).read state.frame.regs =
      (operand code.entry.params.val id).read state.frame.regs := by
  rw [rewrite_reference_operand]
  exact ((valid.replacement id).2.sameValue run scope).symm

end BeamcProofs.Opt.FullPassSound.Gvn
