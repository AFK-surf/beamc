import BeamcProofs.Opt.FullPassSound.Licm.LoweredRows

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Gvn (mapInstructionExits)

def HoistRound.redirectFrom {fi : Usize} {p q : ssa.SsaProgram} {fx fx' : opt.facts.Facts}
    (round : HoistRound fi p q fx fx') (outside : List U32) (row : Nat) :
    ssa.BlockId → ssa.BlockId :=
  if round.preheader.val = round.source.blocks.val.length ∧
    outside.any (fun pred => pred.val == row) = true
  then replaceDestination (UScalar.cast .U32 round.header) (UScalar.cast .U32 round.preheader)
  else id

/-- The compacted row retains the old binders and precisely the old
instructions that were not selected. The redirection depends on the
actual exterior-predecessor scan. -/
theorem HoistRound.retained_rows {fi : Usize} {p q : ssa.SsaProgram} {fx fx' : opt.facts.Facts}
    (round : HoistRound fi p q fx fx')
    (supported : ∀ block ∈ round.source.blocks.val, ReferenceTerm block.term)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    (columnsFit : ∀ block ∈ round.source.blocks.val, block.instrs.val.length ≤ 2 ^ 32) :
    ∃ outside : alloc.vec.Vec U32,
      opt.licm.preheader_loop0 round.header round.body round.graph (alloc.vec.Vec.new _)
        0#usize = ok outside ∧
      ∀ row original, round.source.blocks.val[row]? = some original →
        ∃ actual,
          round.result.blocks.val[row]? = some actual ∧ actual.params = original.params ∧
          actual.term = mapNormalExits (round.redirectFrom outside.val row) original.term ∧
          ∀ col opcode, original.instrs.val[col]? = some opcode →
            candidateAt round.candidates.val row col = false →
            actual.instrs.val[retainedColumn round.candidates.val row col]? =
              some (mapInstructionExits (round.redirectFrom outside.val row) opcode) := by
  obtain ⟨motion, _, _⟩ := round.motion_shape supported rowsFit columnsFit
  obtain ⟨outside, scanned, shape⟩ := round.prepared_shape supported
  refine ⟨outside, scanned, ?_⟩
  intro row original found
  suffices prepared : ∃ middle,
      round.original.blocks.val[row]? = some middle ∧ middle.params = original.params ∧
      middle.term = mapNormalExits (round.redirectFrom outside.val row) original.term ∧
      middle.instrs.val = original.instrs.val.map (mapInstructionExits (round.redirectFrom outside.val row)) by
    obtain ⟨middle, middleAt, sameParams, term, instructions⟩ := prepared
    obtain ⟨actual, atActual, _, actualParams, actualTerm, _⟩ := motion.rows row middle middleAt
    obtain ⟨readActual, atSame, reads, _, _⟩ := motion.retained_instructions middleAt
    have identical := Option.some.inj (atSame.symm.trans atActual)
    subst readActual
    refine ⟨actual, atActual, actualParams.trans sameParams, actualTerm.trans term, ?_⟩
    intro col opcode atOriginal kept
    apply reads col _ ?_ kept
    rw [instructions, List.getElem?_map, atOriginal, Option.map_some]
  rcases shape with reused | appended
  · obtain ⟨same, beforeEnd⟩ := reused
    have notAppended : round.preheader.val ≠ round.source.blocks.val.length := by
      rw [same] at beforeEnd
      omega
    have redirect : round.redirectFrom outside.val row = id := by
      simp [HoistRound.redirectFrom, notAppended]
    exact ⟨original, same.symm ▸ found, rfl, by rw [redirect, normal_exits_id],
      by rw [redirect, show mapInstructionExits id = id from funext instructions_id, List.map_id]⟩
  · obtain ⟨prep⟩ := appended
    have atMiddle := prep.rows row original found
    cases selected : outside.val.any (fun pred => pred.val == row) with
    | false =>
      have redirect : round.redirectFrom outside.val row = id := by
        simp [HoistRound.redirectFrom, selected]
      have middle : round.original.blocks.val[row]? = some original := by
        simpa only [selected, Bool.false_eq_true, ite_false] using atMiddle
      exact ⟨original, middle, rfl, by rw [redirect, normal_exits_id],
        by rw [redirect, show mapInstructionExits id = id from funext instructions_id, List.map_id]⟩
    | true =>
      rw [selected, ite_eq_left rfl] at atMiddle
      obtain ⟨middle, atMiddle, changed⟩ := atMiddle
      have redirect : round.redirectFrom outside.val row =
          replaceDestination (UScalar.cast .U32 round.header) (UScalar.cast .U32 round.preheader) := by
        simp [HoistRound.redirectFrom, prep.preheaderIndex, selected]
      refine ⟨middle, atMiddle, changed.params, ?_, ?_⟩
      · rw [changed.term, redirect, normal_exits_redirect]
      · rw [changed.instructions, redirect]
        exact congrArg (fun rewrite => original.instrs.val.map rewrite)
          (funext fun op => (instructions_redirect _ _ op).symm)

theorem HoistRound.inserted_at {fi : Usize} {p q : ssa.SsaProgram} {fx fx' : opt.facts.Facts}
    (round : HoistRound fi p q fx fx')
    (supported : ∀ block ∈ round.source.blocks.val, ReferenceTerm block.term)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    (columnsFit : ∀ block ∈ round.source.blocks.val, block.instrs.val.length ≤ 2 ^ 32) :
    ∃ original actual inserted begin,
      round.original.blocks.val[round.preheader.val]? = some original ∧
      round.result.blocks.val[round.preheader.val]? = some actual ∧
      round.candidates.val.mapM (instructionAt round.source) = some inserted ∧
      begin = retainedColumn round.candidates.val round.preheader.val original.instrs.val.length ∧
      actual.instrs.val.length = begin + inserted.length ∧
      ∀ index op, inserted[index]? = some op → actual.instrs.val[begin + index]? = some op := by
  obtain ⟨motion, read, _⟩ := round.motion_shape supported rowsFit columnsFit
  obtain ⟨_, _, reused | appended⟩ := round.prepared_shape supported
  · have atPh : round.original.blocks.val[round.preheader.val]? =
        some round.original.blocks.val[round.preheader.val] := List.getElem?_eq_getElem reused.2
    let original := round.original.blocks.val[round.preheader.val]
    obtain ⟨actual, atActual, _, atInsert, size⟩ := motion.retained_instructions atPh
    rw [ite_eq_left rfl] at size
    exact ⟨original, actual, motion.inserted, _, atPh, atActual, read, rfl, size,
      fun index op atOpcode => atInsert index op atOpcode rfl⟩
  · obtain ⟨prep⟩ := appended
    obtain ⟨actual, atActual, _, atInsert, size⟩ := motion.retained_instructions prep.newRow
    rw [ite_eq_left rfl] at size
    exact ⟨_, actual, motion.inserted, _, prep.newRow, atActual, read, rfl, size,
      fun index op atOpcode => atInsert index op atOpcode rfl⟩

end BeamcProofs.Opt.FullPassSound.Licm
