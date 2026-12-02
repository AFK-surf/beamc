import BeamcProofs.Opt.FullPassSound.Licm.PreparedShape
import BeamcProofs.Opt.FullPassSound.Licm.MotionShape

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std
open BeamcCore.Opt

private theorem block_id_cast (index : Usize) (fits : index.val < 2 ^ 32) :
    (UScalar.cast .U32 index).val = index.val := by
  rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt fits]

/-- Original block IDs still resolve with the same binders after preparation. -/
theorem PreparedAppend.original_target {f prepared : ssa.SsaFunction} {header ph : Usize}
    {outside : List U32} (prep : PreparedAppend f prepared header ph outside)
    {id : ssa.BlockId} {row : ssa.SsaBlock} (found : f.blocks.val[id.val]? = some row) :
    ∃ next, prepared.blocks.val[id.val]? = some next ∧ next.params = row.params := by
  have mapped := prep.rows id.val row found
  split at mapped
  · obtain ⟨next, after, changed⟩ := mapped
    exact ⟨next, after, changed.params⟩
  · exact ⟨row, mapped, rfl⟩

/-- The redirect preserves the width of the original binding, using the
fresh block's parameter vector on the one changed destination. -/
theorem PreparedAppend.redirected_target {f prepared : ssa.SsaFunction} {header ph : Usize}
    {outside : List U32} (prep : PreparedAppend f prepared header ph outside)
    (fits : f.blocks.val.length < 2 ^ 32) {id : ssa.BlockId} {row : ssa.SsaBlock}
    (found : f.blocks.val[id.val]? = some row) :
    ∃ next, prepared.blocks.val[
      (replaceDestination (UScalar.cast .U32 header) (UScalar.cast .U32 ph) id).val]? = some next ∧
      next.params.val.length = row.params.val.length := by
  unfold replaceDestination
  by_cases redirects : id = UScalar.cast .U32 header
  · subst id
    rw [ite_eq_left rfl]
    have headerFits := (List.getElem?_eq_some_iff.mp prep.headerAt).1.trans fits
    have phFits : ph.val < 2 ^ 32 := prep.preheaderIndex ▸ fits
    rw [block_id_cast ph phFits]
    have lookup := found
    rw [block_id_cast header headerFits] at lookup
    have same : row = prep.originalHeader := Option.some.inj (lookup.symm.trans prep.headerAt)
    exact ⟨_, prep.newRow, same ▸ prep.slots.width⟩
  · rw [ite_eq_right redirects]
    obtain ⟨next, after, same⟩ := prep.original_target found
    exact ⟨next, after, congrArg (fun params : alloc.vec.Vec ssa.ValId => params.val.length) same⟩

theorem MotionShape.target_reference_parameters {prepared result : ssa.SsaFunction}
    {positions : CandidatePositions} {ph : Usize} (motion : MotionShape prepared result positions ph)
    {id : ssa.BlockId} {row : ssa.SsaBlock} (found : prepared.blocks.val[id.val]? = some row) :
    ∃ next, result.blocks.val[id.val]? = some next ∧ next.params = row.params := by
  obtain ⟨next, lookup, _, params, _, _⟩ := motion.rows id.val row found
  exact ⟨next, lookup, params⟩

theorem MotionShape.target_after_redirect {f prepared result : ssa.SsaFunction}
    {positions : CandidatePositions} {header ph : Usize} {outside : List U32}
    (prep : PreparedAppend f prepared header ph outside)
    (motion : MotionShape prepared result positions ph) (fits : f.blocks.val.length < 2 ^ 32)
    {id : ssa.BlockId} {row : ssa.SsaBlock} (found : f.blocks.val[id.val]? = some row) :
    ∃ next, result.blocks.val[
      (replaceDestination (UScalar.cast .U32 header) (UScalar.cast .U32 ph) id).val]? = some next ∧
      next.params.val.length = row.params.val.length := by
  obtain ⟨middle, preparedTarget, sameWidth⟩ := prep.redirected_target fits found
  obtain ⟨next, obtained, sameParams⟩ := motion.target_reference_parameters preparedTarget
  exact ⟨next, obtained, by rw [sameParams, sameWidth]⟩

end BeamcProofs.Opt.FullPassSound.Licm
