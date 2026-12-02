import BeamcProofs.Opt.FullPassSound.Shared.FunctionEdit

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine
open Extracted.CoreToFullSsa (blockPc)

variable {input output : ssa.SsaProgram} {fi : Usize}

/-- Relocate PCs in the selected function according to its surviving rows.
Other functions in its module shift by the change in code size, including
the instructions and terminator of an appended preheader. -/
def motionLayout (edit : FunctionReplacement input output fi) (inside : Nat → Nat) : PcLayout :=
  fun modAtom pc =>
    if modAtom ≠ edit.original.mod_atom.val ∨ pc ≤ edit.referenceBase then pc
    else
      let oldEnd := blockPc edit.original edit.referenceBase edit.original.blocks.val.length
      let newEnd := blockPc edit.updated edit.referenceBase edit.updated.blocks.val.length
      if oldEnd ≤ pc then newEnd + (pc - oldEnd)
      else edit.referenceBase + inside (pc - edit.referenceBase)

theorem motionLayout_entries (edit : FunctionReplacement input output fi) (inside : Nat → Nat)
    (nonempty : edit.referenceBase <
      blockPc edit.original edit.referenceBase edit.original.blocks.val.length) :
    edit.RelocatesEntries (motionLayout edit inside) := by
  intro source target placed
  cases placed with
  | otherModule other => simp [motionLayout, other]
  | @before f base lower =>
    have startBefore : base ≤ edit.referenceBase := by
      rw [reference_blockPc_add_base] at lower
      omega
    simp [motionLayout, startBefore]
  | @after f base same later =>
    have strict : ¬ base ≤ edit.referenceBase := Nat.not_le_of_gt (nonempty.trans_le later)
    simp [motionLayout, same, strict, later]
  | selected => simp [motionLayout]

/-- A program address outside the selected interval is translated by the
same offset as the enclosing function's entry. -/
theorem motionLayout_unchanged {edit : FunctionReplacement input output fi}
    (inside : Nat → Nat) {f g : ssa.SsaFunction} {base relocated pc : Nat}
    (nonempty : edit.referenceBase <
      blockPc edit.original edit.referenceBase edit.original.blocks.val.length)
    (paired : FunctionPlacement edit (f, base) (g, relocated))
    (different : f.mod_atom.val ≠ edit.original.mod_atom.val ∨ base ≠ edit.referenceBase)
    (starts : base ≤ pc) (within : pc < blockPc f base f.blocks.val.length) :
    g = f ∧ motionLayout edit inside f.mod_atom.val pc = relocated + (pc - base) := by
  cases paired with
  | otherModule other =>
    exact ⟨rfl, by simpa [motionLayout, other] using (Nat.add_sub_of_le starts).symm⟩
  | before prior =>
    have earlier : pc ≤ edit.referenceBase := within.le.trans prior
    exact ⟨rfl, by simpa [motionLayout, earlier] using (Nat.add_sub_of_le starts).symm⟩
  | after same later =>
    have beyond := later.trans starts
    have strict : ¬ pc ≤ edit.referenceBase := Nat.not_le_of_gt (nonempty.trans_le beyond)
    refine ⟨rfl, ?_⟩
    simp only [motionLayout, same, ne_eq, not_true_eq_false, strict, or_false, ite_false,
      beyond, ite_true]
    omega
  | selected => exact False.elim (different.elim (fun h => h rfl) (fun h => h rfl))

end BeamcProofs.Opt.FullPassSound.Licm
