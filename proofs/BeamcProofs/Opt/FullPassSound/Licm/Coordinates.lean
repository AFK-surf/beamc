import BeamcProofs.Opt.FullPassSound.Licm.MotionShape
import BeamcProofs.Opt.FullPassSound.Shared.RowCompaction

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt

private theorem zip_keep_compacts (keep : Nat → Bool) (code : List α) (start : Nat) :
    ((code.zipIdx start).filter fun pair => keep pair.2).map Prod.fst =
      Compaction.compact (fun column => keep (start + column)) code := by
  induction code generalizing start with
  | nil => rfl
  | cons head tail ih =>
    have shift : (fun column => keep (start + (column + 1))) =
        (fun column => keep (start + 1 + column)) := by
      funext column
      rw [show start + (column + 1) = start + 1 + column by omega]
    simp only [List.zipIdx_cons, List.filter_cons, Compaction.compact, Nat.add_zero, shift]
    split <;> simp only [List.map_cons, ih]

theorem keepInstructions_compaction (positions : List (U32 × U32)) (row : Nat)
    (instructions : List ssa.SsaInstr) :
    keepInstructions positions row instructions =
      Compaction.compact (fun column => !(candidateAt positions row column)) instructions := by
  unfold keepInstructions
  simpa only [Nat.zero_add] using
    zip_keep_compacts (fun column => !(candidateAt positions row column)) instructions 0

/-- Relocate an original column to the retained prefix of its target row.
The insertion row's original terminator maps to the first inserted instruction. -/
def retainedColumn (positions : List (U32 × U32)) (row column : Nat) : Nat :=
  Compaction.position (fun i => !(candidateAt positions row i)) column

theorem MotionShape.retained_instructions {source target : ssa.SsaFunction}
    {positions : CandidatePositions} {ph : Usize} (motion : MotionShape source target positions ph)
    {row : Nat} {block : ssa.SsaBlock} (read : source.blocks.val[row]? = some block) :
    ∃ result, target.blocks.val[row]? = some result ∧
      (∀ col opcode, block.instrs.val[col]? = some opcode →
        candidateAt positions.val row col = false →
        result.instrs.val[retainedColumn positions.val row col]? = some opcode) ∧
      (∀ index opcode, motion.inserted[index]? = some opcode → row = ph.val →
        result.instrs.val[retainedColumn positions.val row block.instrs.val.length + index]? =
          some opcode) ∧
      result.instrs.val.length = retainedColumn positions.val row block.instrs.val.length +
        (if row = ph.val then motion.inserted.length else 0) := by
  obtain ⟨result, found, _, _, _, contents⟩ := motion.rows row block read
  have keptLength :
      (keepInstructions positions.val row block.instrs.val).length =
        retainedColumn positions.val row block.instrs.val.length := by
    rw [keepInstructions_compaction, Compaction.compact_length]
    rfl
  refine ⟨result, found, ?_, ?_, ?_⟩
  · intro col opcode old kept
    have lookup : (keepInstructions positions.val row block.instrs.val)[
        retainedColumn positions.val row col]? = some opcode := by
      rw [keepInstructions_compaction]
      exact (Compaction.compact_lookup _ _ _ (by simp [kept])).trans old
    rw [contents, List.getElem?_append_left (List.getElem?_eq_some_iff.mp lookup).1]
    exact lookup
  · rintro index opcode selected rfl
    rw [contents, ite_eq_left rfl, List.getElem?_append_right (by omega), keptLength,
      Nat.add_sub_cancel_left]
    exact selected
  · rw [contents, List.length_append, keptLength]
    split <;> rfl

theorem retainedColumn_step (positions : List (U32 × U32)) (row col : Nat) :
    retainedColumn positions row (col + 1) = retainedColumn positions row col +
      if candidateAt positions row col then 0 else 1 := by
  unfold retainedColumn
  rw [Compaction.position_next]
  cases candidateAt positions row col <;> rfl

end BeamcProofs.Opt.FullPassSound.Licm
