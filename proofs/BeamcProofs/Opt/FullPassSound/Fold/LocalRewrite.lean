import BeamcProofs.Opt.FullPassSound.Fold.LinkedPoints
import BeamcProofs.Opt.FullPassSound.Fold.Intrinsic
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceRules

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open Extracted.CoreToFullSsa (blockPc)
open Gvn (ReferenceRelocation)

variable {input output : ssa.SsaProgram} {fi : Usize}
  {initial final : opt.facts.Facts} {useExec : Bool}
  {run : FoldExecution input output fi initial final useExec} {source target : Program}

/-- The current linked references agree on unchanged code after relocation,
including function bodies reached through direct and closure calls. -/
theorem LinkedFold.relocation (lowered : LinkedFold run source target) :
    ReferenceRelocation lowered.edit.pcLayout lowered.edit.original lowered.edit.updated
      lowered.edit.referenceBase lowered.edit.referenceBase
      (CoreToFullSsa.programLink (funIndex := none) input) (CoreToFullSsa.programLink (funIndex := none) output) := by
  refine ⟨lowered.edit.header.modAtom, ?_, ?_, ?_, lowered.edit.linked_callee,
    lowered.edit.linked_export_ids, ?_, lowered.edit.linked_literals, by first | rfl | (exact moved.funIndex) | (exact relocation.funIndex)⟩
  · have fields := congrArg ssa.SsaFunction.val_types lowered.shape.codeOnly
    exact fields
  · intro row
    cases found : lowered.edit.original.blocks.val[row]? with
    | none =>
      have outside := List.getElem?_eq_none_iff.mp found
      have absent : lowered.edit.updated.blocks.val[row]? = none :=
        List.getElem?_eq_none_iff.mpr (lowered.shape.width.symm ▸ outside)
      rw [absent]
    | some block =>
      obtain ⟨after, read, shape⟩ := lowered.shape.rows found
      rw [read, Option.map_some, Option.map_some, shape.params]
  · intro row inside
    have here := lowered.edit.column_pc (List.getElem?_eq_getElem inside) (column := 0) (Nat.zero_le _)
    simpa only [Nat.add_zero, Compaction.position] using here.symm
  · rw [lowered.linked.closureRelocation]
    exact lowered.edit.pcLayout.closure_signatures _

/-- The production Fold rule runs on the original value types. An inlined
BIF keeps its exact import and is left alone by the constant folder. -/
theorem LinkedFold.linked_rule (lowered : LinkedFold run source target)
    {old new : ssa.SsaInstr}
    (changeAt : FoldedInstruction input.atom_table.deref final fi run.original old new) :
    (∃ folded,
      opt.fold.fold_instr lowered.edit.updated fi final old = ok folded ∧ new = folded.getD old) ∨
      opt.fold.inline_bif input.atom_table.deref old = ok (some new) := by
  obtain ⟨intrinsic, folded, ranInline, ranFold, result⟩ := changeAt
  cases intrinsic with
  | none =>
    refine .inl ⟨folded, ?_, result⟩
    have same : lowered.edit.updated.val_types = run.original.val_types := by
      rw [← lowered.original]
      exact lowered.relocation.valueTypes
    rw [fold_instruction_same_types same fi final]
    exact ranFold
  | some replacement =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, form⟩ := inline_bif_shape ranInline
    rw [Option.getD_some, form, fold_instr_prim_unchanged] at ranFold
    have unchanged : folded = none := (Result.ok_injective ranFold).symm
    subst folded
    change new = replacement at result
    exact .inr (result.symm ▸ ranInline)

theorem LinkedFold.unchanged_instruction (lowered : LinkedFold run source target)
    {old : ssa.SsaInstr} {before after : Block}
    (sourceCode : CoreToFullSsa.instr lowered.edit.original lowered.edit.referenceBase
      lowered.code.original.entry.params.val old (CoreToFullSsa.programLink (funIndex := none) input) = some before)
    (targetCode : CoreToFullSsa.instr lowered.edit.updated lowered.edit.referenceBase
      lowered.code.original.entry.params.val old (CoreToFullSsa.programLink (funIndex := none) output) = some after) :
    after = rewriteBlock (lowered.edit.pcLayout lowered.edit.original.mod_atom.val) id before := by
  rw [lowered.relocation.instruction, sourceCode, Option.map_some] at targetCode
  exact (Option.some.inj targetCode).symm

theorem LinkedFold.unchanged_terminator (lowered : LinkedFold run source target)
    {old : ssa.SsaTerm} {before after : Term}
    (sourceCode : CoreToFullSsa.term lowered.edit.original lowered.edit.referenceBase
      lowered.code.original.entry.params.val (fun _ => none) old (CoreToFullSsa.programLink (funIndex := none) input) = some before)
    (targetCode : CoreToFullSsa.term lowered.edit.updated lowered.edit.referenceBase
      lowered.code.original.entry.params.val (fun _ => none) old (CoreToFullSsa.programLink (funIndex := none) output) = some after) :
    Block.control after = rewriteBlock (lowered.edit.pcLayout lowered.edit.original.mod_atom.val) id
      (.control before) := by
  have moved := lowered.relocation.terminator lowered.code.original.entry.params.val old
  rw [sourceCode, targetCode, Option.map_some, Option.map_some, Option.map_some] at moved
  exact Option.some.inj moved

end BeamcProofs.Opt.FullPassSound.Fold
