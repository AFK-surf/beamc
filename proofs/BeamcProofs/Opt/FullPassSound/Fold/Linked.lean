import BeamcProofs.Opt.FullPassSound.Fold.FunctionFrame
import BeamcProofs.Opt.FullPassSound.Dce.Closure
import BeamcProofs.Opt.FullPassSound.Gvn.ProgramPass

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted
open Extracted.CoreToFullSsa (blockPc)
open Gvn (ReferenceEditCode ReferenceExternalEntries LinkedReference)

variable {input output : ssa.SsaProgram} {fi : Usize}
  {initial final : opt.facts.Facts} {useExec : Bool}

/-- The Fold transformation keeps all original slots. Code layout changes
only when the executable mask drops instructions from a dead block. -/
structure LinkedFold (run : FoldExecution input output fi initial final useExec)
    (source target : Program) where
  edit : FunctionEdit input output fi
  original : edit.original = run.original
  shape : FunctionShape edit.original edit.updated
  linked : LinkedReference edit source target
  keepsAllSlots : linked.maskAt = fun _ _ => false
  code : ReferenceEditCode edit source target

private theorem same_entry_params {f g : ssa.SsaFunction} (shape : FunctionShape f g)
    (first second : ssa.SsaBlock)
    (before : f.blocks.val.head? = some first) (after : g.blocks.val.head? = some second) :
    second.params = first.params := by
  rw [List.head?_eq_getElem?] at before after
  obtain ⟨matching, found, keeps⟩ := shape.rows before
  have same := Option.some.inj (found.symm.trans after)
  exact same ▸ keeps.params

theorem linked_fold {run : FoldExecution input output fi initial final useExec}
    {edit : FunctionEdit input output fi} {source target : Program} {external : Exports}
    (original : edit.original = run.original) (shape : FunctionShape edit.original edit.updated)
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : CoreToFullSsa.program (funIndex := none) output (edit.pcLayout.exports external) = some target)
    (entries : ReferenceExternalEntries input external)
    (declarations : Dce.checkClosureDeclarations input output = true) :
    Nonempty (LinkedFold run source target) := by
  obtain ⟨code⟩ := Gvn.reference_edit_code edit before after (same_entry_params shape)
  have closures : (CoreToFullSsa.programLink (funIndex := none) output).funs =
      edit.pcLayout.closures (CoreToFullSsa.programLink (funIndex := none) input).funs := by
    apply reference_closures_of_preserved_counts edit.pcLayout
      (fun _ _ found => edit.paired_functions found)
      (fun _ missing => edit.no_function_lookup missing) edit.linked_entry
    exact fun _ _ found named boxed => Dce.checked_closure_count declarations found named boxed
  exact ⟨⟨edit, original, shape, ⟨external, before, after, entries, closures, fun _ _ => false⟩, rfl,
    code⟩⟩

/-- Actual source and destination terminators are reached at the original
and relocated row ends. -/
theorem LinkedFold.terminators_at {run : FoldExecution input output fi initial final useExec}
    {source target : Program} (lowered : LinkedFold run source target)
    {row : Nat} {block : ssa.SsaBlock}
    (found : lowered.edit.original.blocks.val[row]? = some block) :
    ∃ block' old new,
      lowered.edit.updated.blocks.val[row]? = some block' ∧
      (source.blocks lowered.edit.original.mod_atom.val)[blockPc lowered.edit.original
        lowered.edit.referenceBase row + block.instrs.val.length]? = some (.control old) ∧
      (target.blocks lowered.edit.original.mod_atom.val)[lowered.edit.pcLayout
        lowered.edit.original.mod_atom.val (blockPc lowered.edit.original lowered.edit.referenceBase row +
          block.instrs.val.length)]? = some (.control new) ∧
      CoreToFullSsa.term lowered.edit.original lowered.edit.referenceBase
        lowered.code.original.entry.params.val (fun _ => none) block.term (CoreToFullSsa.programLink (funIndex := none) input) =
        some old ∧
      CoreToFullSsa.term lowered.edit.updated lowered.edit.referenceBase
        lowered.code.original.entry.params.val (fun _ => none) block'.term (CoreToFullSsa.programLink (funIndex := none) output) =
        some new := by
  obtain ⟨block', found', width⟩ := lowered.edit.row_width found
  obtain ⟨old, oldAt, oldTerm⟩ := lowered.code.original.terminator_at found
  obtain ⟨new, newAt, newTerm⟩ := lowered.code.updated.terminator_at found'
  have relocated := lowered.edit.column_pc found (Nat.le_refl block.instrs.val.length)
  rw [← width] at relocated
  have sameModule : lowered.edit.updated.mod_atom.val = lowered.edit.original.mod_atom.val :=
    congrArg (fun (value : U32) => value.val) lowered.edit.header.modAtom
  rw [sameModule, ← relocated] at newAt
  rw [lowered.code.originalResolve, lowered.code.originalLink] at oldTerm
  rw [lowered.code.updatedResolve, lowered.code.updatedLink, lowered.code.entryParams] at newTerm
  exact ⟨block', old, new, found', oldAt, newAt, oldTerm, newTerm⟩

end BeamcProofs.Opt.FullPassSound.Fold
