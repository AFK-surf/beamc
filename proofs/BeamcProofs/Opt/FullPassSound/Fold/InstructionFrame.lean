import BeamcProofs.Opt.FullPassSound.Fold.InstructionSweep

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt

/-- Only the instruction vector of the selected block can change, and each
instruction contributes exactly one slot to that vector. -/
theorem InstructionSweep.row_frame {atoms facts fi b start initial cursor updated}
    (sweep : InstructionSweep atoms facts fi b start initial cursor updated)
    {f : ssa.SsaFunction} {row : ssa.SsaBlock}
    (functionAt : initial.val[fi.val]? = some f) (rowAt : f.blocks.val[b.val]? = some row) :
    ∃ instructions : alloc.vec.Vec ssa.SsaInstr,
      updated = initial.set fi { f with blocks := f.blocks.set b { row with instrs := instructions } } ∧
      instructions.val.length = row.instrs.val.length := by
  induction sweep with
  | start =>
    exact ⟨row.instrs, by simp [vector_set_self rowAt, vector_set_self functionAt], rfl⟩
  | @next index before after _ changeAt ih =>
    obtain ⟨previous, arena, width⟩ := ih
    obtain ⟨current, block, instruction, intrinsic, folded, currentAt, blockAt, _, _, _, replaced⟩ :=
      changeAt.changed
    have atFunction : before.val[fi.val]? =
        some { f with blocks := f.blocks.set b { row with instrs := previous } } := by
      rw [arena]
      exact vector_get_set (List.getElem?_eq_some_iff.mp functionAt).1
    obtain rfl := Option.some.inj (currentAt.symm.trans atFunction)
    have atBlock :
        (f.blocks.set b { row with instrs := previous }).val[b.val]? =
          some { row with instrs := previous } :=
      vector_get_set (List.getElem?_eq_some_iff.mp rowAt).1
    obtain rfl := Option.some.inj (blockAt.symm.trans atBlock)
    rw [replaced, arena, replaceInstruction, vector_set_twice, vector_set_twice]
    exact ⟨_, rfl, by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using width⟩

/-- The extracted materializer reads type annotations only. -/
private theorem materialize_same_types {f g : ssa.SsaFunction}
    (types : f.val_types = g.val_types) (fi : Usize) (facts : opt.facts.Facts)
    (instruction : ssa.SsaInstr) :
    opt.fold.materialize_constant f fi facts instruction =
      opt.fold.materialize_constant g fi facts instruction := by
  unfold opt.fold.materialize_constant
  simp only [opt.fold.ty, types]

theorem fold_instruction_same_types {f g : ssa.SsaFunction}
    (types : f.val_types = g.val_types) (fi : Usize) (facts : opt.facts.Facts)
    (instruction : ssa.SsaInstr) :
    opt.fold.fold_instr f fi facts instruction = opt.fold.fold_instr g fi facts instruction := by
  unfold opt.fold.fold_instr
  simp only [materialize_same_types types]

end BeamcProofs.Opt.FullPassSound.Fold
