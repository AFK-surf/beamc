import BeamcProofs.Opt.FullPassSound.Fold.InstructionFrame

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt

/-- The resulting instruction is determined by the two extracted rules
applied to the original instruction and the original value types. -/
def FoldedInstruction (atoms : Slice String) (facts : opt.facts.Facts) (fi : Usize)
    (f : ssa.SsaFunction) (original updated : ssa.SsaInstr) : Prop :=
  ∃ intrinsic folded,
    opt.fold.inline_bif atoms original = ok intrinsic ∧
    opt.fold.fold_instr f fi facts (intrinsic.getD original) = ok folded ∧
    updated = folded.getD (intrinsic.getD original)

def arenaInstruction (functions : Functions) (fi b : Usize) (column : Nat) : Option ssa.SsaInstr := do
  let f ← functions.val[fi.val]?
  let row ← f.blocks.val[b.val]?
  row.instrs.val[column]?

/-- The sweep rewrites exactly the prefix it has visited, referring to the
original, never an earlier edited instruction, at each processed slot. -/
theorem InstructionSweep.instruction_at {atoms facts fi b initial cursor updated}
    (sweep : InstructionSweep atoms facts fi b 0#usize initial cursor updated)
    {f : ssa.SsaFunction} {row : ssa.SsaBlock}
    (functionAt : initial.val[fi.val]? = some f) (rowAt : f.blocks.val[b.val]? = some row) :
    ∀ {column : Nat} {original : ssa.SsaInstr}, row.instrs.val[column]? = some original →
      ∃ result, arenaInstruction updated fi b column = some result ∧
        if column < cursor then FoldedInstruction atoms facts fi f original result
        else result = original := by
  induction sweep with
  | start =>
    intro column original found
    exact ⟨original, by simp [arenaInstruction, functionAt, rowAt, found], by simp⟩
  | @next index before after earlier changeAt ih =>
    intro column original found
    obtain ⟨current, currentRow, previous, intrinsic, folded, currentAt, currentRowAt,
      previousAt, inlined, foldedAt, assigned⟩ := changeAt.changed
    obtain ⟨prior, priorAt, beforeRule⟩ := ih found
    have atPrior : currentRow.instrs.val[column]? = some prior := by
      simpa [arenaInstruction, currentAt, currentRowAt] using priorAt
    let new := folded.getD (intrinsic.getD previous)
    have arenaAfter : after.val[fi.val]? = some (replaceInstruction current currentRow b index new) := by
      rw [assigned]
      exact vector_get_set (List.getElem?_eq_some_iff.mp currentAt).1
    have rowAfter : (replaceInstruction current currentRow b index new).blocks.val[b.val]? =
        some { currentRow with instrs := currentRow.instrs.set index new } :=
      vector_get_set (List.getElem?_eq_some_iff.mp currentRowAt).1
    have atOutput {result : ssa.SsaInstr}
        (stored : (currentRow.instrs.set index new).val[column]? = some result) :
        arenaInstruction after fi b column = some result := by
      unfold arenaInstruction
      rw [arenaAfter]
      change (do
        let block ← (replaceInstruction current currentRow b index new).blocks.val[b.val]?
        block.instrs.val[column]?) = _
      rw [rowAfter]
      exact stored
    by_cases chosen : column = index.val
    · subst column
      have oldMatches : previous = original := by
        have oldEq := Option.some.inj (previousAt.symm.trans atPrior)
        rw [ite_eq_right (Nat.lt_irrefl _)] at beforeRule
        exact oldEq.trans beforeRule
      subst previous
      have stored : (currentRow.instrs.set index new).val[index.val]? = some new :=
        vector_get_set (List.getElem?_eq_some_iff.mp previousAt).1
      refine ⟨new, atOutput stored, ?_⟩
      rw [ite_eq_left (Nat.lt_succ_self _)]
      refine ⟨intrinsic, folded, inlined, ?_, rfl⟩
      obtain ⟨priorInstructions, layout, _⟩ := earlier.row_frame functionAt rowAt
      have same : current.val_types = f.val_types := by
        have fFound : before.val[fi.val]? =
            some { f with blocks := f.blocks.set b { row with instrs := priorInstructions } } := by
          rw [layout]
          exact vector_get_set (List.getElem?_eq_some_iff.mp functionAt).1
        have paired := Option.some.inj (currentAt.symm.trans fFound)
        have types := congrArg ssa.SsaFunction.val_types paired
        exact types
      rw [← fold_instruction_same_types (f := replaceInstruction current currentRow b index
          (intrinsic.getD original)) (g := f) same fi facts]
      exact foldedAt
    · have preserved : (currentRow.instrs.set index new).val[column]? = some prior := by
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm chosen)]
        exact atPrior
      refine ⟨prior, atOutput preserved, ?_⟩
      have equalCut : column < index.val + 1 ↔ column < index.val := by omega
      simpa only [equalCut] using beforeRule

end BeamcProofs.Opt.FullPassSound.Fold
