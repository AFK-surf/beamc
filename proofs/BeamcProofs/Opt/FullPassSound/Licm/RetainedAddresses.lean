import BeamcProofs.Opt.FullPassSound.Licm.LinkedRetained

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Gvn
open Extracted.CoreToFullSsa (blockPc)

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external}

private theorem HoistRound.prepared_row_width
    (supported : ∀ block ∈ round.source.blocks.val, ReferenceTerm block.term)
    {row : Nat} {old : ssa.SsaBlock} (found : round.source.blocks.val[row]? = some old) :
    ∃ prepared, round.original.blocks.val[row]? = some prepared ∧
      prepared.instrs.val.length = old.instrs.val.length := by
  obtain ⟨outside, _, reused | appended⟩ := round.prepared_shape supported
  · exact ⟨old, reused.1.symm ▸ found, rfl⟩
  · obtain ⟨prep⟩ := appended
    have atRow := prep.rows row old found
    split at atRow
    · obtain ⟨prepared, read, effect⟩ := atRow
      exact ⟨prepared, read, by rw [effect.instructions, List.length_map]⟩
    · exact ⟨old, atRow, rfl⟩

theorem LinkedRetainedRows.address (rows : LinkedRetainedRows linked)
    {row col : Nat} {old : ssa.SsaBlock} (found : round.source.blocks.val[row]? = some old)
    (width : col ≤ old.instrs.val.length) :
    roundLayout linked.edit round.candidates.val round.source.mod_atom.val
      (blockPc round.source linked.edit.referenceBase row + col) =
      blockPc round.result linked.edit.referenceBase row + retainedColumn round.candidates.val row col := by
  obtain ⟨result, atResult, _, _, _⟩ := rows.rows row old found
  have atTarget := (List.getElem?_eq_some_iff.mp atResult).1
  rw [← linked.source_eq] at found
  rw [← linked.result_eq] at atTarget
  rw [← linked.source_eq, ← linked.result_eq]
  exact roundLayout.column linked.edit round.candidates.val found atTarget width

theorem LinkedRetainedRows.next_address (rows : LinkedRetainedRows linked)
    {row col : Nat} {old : ssa.SsaBlock} (found : round.source.blocks.val[row]? = some old)
    (width : col < old.instrs.val.length) (retained : candidateAt round.candidates.val row col = false) :
    roundLayout linked.edit round.candidates.val round.source.mod_atom.val
      (blockPc round.source linked.edit.referenceBase row + col + 1) =
      roundLayout linked.edit round.candidates.val round.source.mod_atom.val
        (blockPc round.source linked.edit.referenceBase row + col) + 1 := by
  rw [Nat.add_assoc, rows.address found width, rows.address found width.le,
    retainedColumn_step, retained]
  simp only [Bool.false_eq_true, ite_false, Nat.add_assoc]

/-- Only the preheader row can have extra instructions before its old
control operation. Every other terminator is at the usual compacted PC. -/
theorem LinkedRetainedRows.terminator_address (rows : LinkedRetainedRows linked)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    {row : Nat} {old new : ssa.SsaBlock} (found : round.source.blocks.val[row]? = some old)
    (compiled : round.result.blocks.val[row]? = some new) (other : row ≠ round.preheader.val) :
    roundLayout linked.edit round.candidates.val round.source.mod_atom.val
        (blockPc round.source linked.edit.referenceBase row + old.instrs.val.length) =
      blockPc round.result linked.edit.referenceBase row + new.instrs.val.length := by
  have supported := reference_term_supported linked.original
  have cols : ∀ block ∈ round.source.blocks.val, block.instrs.val.length ≤ 2 ^ 32 :=
    fun _ inSource => ((Gvn.block_instruction_width inSource).trans_lt fits).le
  obtain ⟨prepared, atPrepared, width⟩ := round.prepared_row_width supported found
  obtain ⟨motion, _, _⟩ := round.motion_shape supported rowsFit cols
  obtain ⟨result, atResult, _, _, actual⟩ := motion.retained_instructions atPrepared
  have same := Option.some.inj (atResult.symm.trans compiled)
  subst result
  rw [rows.address found (Nat.le_refl _)]
  simp only [other, ite_false, width, Nat.add_zero] at actual
  rw [actual]

end BeamcProofs.Opt.FullPassSound.Licm
