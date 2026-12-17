import BeamcProofs.Opt.Extracted.SroaEditLayout
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceCode
/-
  The lowered code of one call edit.

  The edited caller is lowered at the caller's base. Under the edit's PC
  layout, each retained position of the caller (`CallEdit.keep`) moves to
  its edited PC, the rest of the module shifts, and every linker table is
  related (`CallEdit.link_relocation`, `CallEdit.block_location`). So the
  edited code at a retained position is the lowering of the caller's
  instruction there, relocated by the layout and with its operands read
  through the edit's substitution (`CallEdit.code_kept`). At the redirected
  call the instruction is the new call to the worker. Each terminator is
  the caller's, relocated and substituted (`CallEdit.code_term`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Specret (Values Blocks Functions Instructions)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink)

variable {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}

theorem mapInstructionExits_self (instruction : ssa.SsaInstr) :
    mapInstructionExits id instruction = instruction := by
  cases instruction <;> simp [mapInstructionExits]

section Edit

variable (edit : CallEdit before after gi fi wid arity tuple) (p0 : ssa.SsaProgram)
include edit

/-- The edit's closure table moves every entry by the edit's layout. -/
theorem CallEdit.linked_closures :
    (programLink (funIndex := none) { p0 with functions := after }).funs =
      (edit.functionEdit p0).pcLayout.closures (programLink (funIndex := none) { p0 with functions := before }).funs := by
  let run := edit.functionEdit p0
  apply reference_closures_of_preserved_counts run.pcLayout
    (fun _ _ found => run.paired_functions found) (fun _ absent => run.no_function_lookup absent)
    run.linked_entry
  intro index _ _ _ _
  exact CoreToFullSsa.captureCounts_set_lookup_eq (after := edit.updated) edit.callerAt run.output
    (fun idx => congrArg (fun l => List.lookup idx l) edit.make_fun_pairs) index

/-- The edited caller is linked like the caller, under the edit's layout. -/
theorem CallEdit.link_relocation :
    ReferenceLinkRelocation (edit.functionEdit p0).pcLayout edit.caller edit.updated
      (programLink (funIndex := none) { p0 with functions := before }) (programLink (funIndex := none) { p0 with functions := after }) := by
  let run := edit.functionEdit p0
  refine ⟨run.header.modAtom, run.linked_callee, run.linked_export_ids, ?_, run.linked_literals, by first | rfl | (exact moved.funIndex) | (exact relocation.funIndex)⟩
  rw [edit.linked_closures p0]
  exact run.pcLayout.closure_signatures _

theorem CallEdit.block_params (row : Nat) :
    (edit.updated.blocks.val[row]?).map ssa.SsaBlock.params = (edit.caller.blocks.val[row]?).map ssa.SsaBlock.params := by
  cases found : edit.caller.blocks.val[row]? with
  | some original =>
    obtain ⟨next, nextAt, params, _⟩ := edit.compacted_row found
    rw [nextAt, Option.map_some, Option.map_some, params]
  | none =>
    have outside : edit.caller.blocks.val.length ≤ row := by
      by_contra inside
      rw [List.getElem?_eq_getElem (by omega)] at found
      cases found
    rw [List.getElem?_eq_none (by rw [edit.updated_rows_length]; exact outside)]

theorem CallEdit.block_location (row : Nat) (inside : row < edit.caller.blocks.val.length) :
    blockPc edit.updated (edit.functionEdit p0).referenceBase row =
      (edit.functionEdit p0).pcLayout edit.caller.mod_atom.val
        (blockPc edit.caller (edit.functionEdit p0).referenceBase row) :=
  FunctionPlacement.block_location (run := edit.functionEdit p0) .selected row inside

/-- The edited PC of a retained caller position. -/
theorem CallEdit.kept_pc {row column : Nat} {original : ssa.SsaBlock}
    (atRow : edit.caller.blocks.val[row]? = some original) (within : column ≤ original.instrs.val.length) :
    (edit.functionEdit p0).pcLayout edit.caller.mod_atom.val
        (blockPc edit.caller (edit.functionEdit p0).referenceBase row + column) =
      blockPc edit.updated (edit.functionEdit p0).referenceBase row + Compaction.position (edit.keep row) column :=
  (edit.functionEdit p0).column_pc (block := original) atRow within

variable {source target : Program} (code : ReferenceEditCode (edit.functionEdit p0) source target)

/-- **A retained instruction is the caller's, relocated and substituted.**
At the redirected call it is the new call to the worker, lowered in the
caller's program. -/
theorem CallEdit.code_kept (typed : TableRespects edit.types edit.substAfter)
    {row column : Nat} {original : ssa.SsaBlock} {x : ssa.SsaInstr} {body : Block}
    (atRow : edit.caller.blocks.val[row]? = some original) (atX : (edit.source row original)[column]? = some x)
    (kept : KeptBy tuple x = true)
    (types : ∀ id ∈ referenceTypeReads x, id.val < edit.caller.val_types.val.length)
    (lowered : CoreToFullSsa.instr edit.caller (edit.functionEdit p0).referenceBase code.original.entry.params.val x
      code.original.link = some body) :
    (target.blocks edit.caller.mod_atom.val)[(edit.functionEdit p0).pcLayout edit.caller.mod_atom.val
        (blockPc edit.caller (edit.functionEdit p0).referenceBase row + column)]? =
      some (rewriteBlock ((edit.functionEdit p0).pcLayout edit.caller.mod_atom.val)
        (rewriteReferenceOperand code.original.entry.params.val edit.aliases) body) := by
  let run := edit.functionEdit p0
  let base := run.referenceBase
  let entry := code.original.entry.params.val
  obtain ⟨next, nextAt, _, _, _, instrs⟩ := edit.compacted_row atRow
  obtain ⟨x', atX', subst⟩ := instrs column x atX kept
  have within : column ≤ original.instrs.val.length := by
    rw [← edit.source_length row original]; exact (List.getElem?_eq_some_iff.mp atX).1.le
  obtain ⟨actual, read, compiled⟩ := code.updated.instruction_at nextAt atX'
  rw [code.entryParams, code.updatedLink] at compiled
  rw [code.originalLink] at lowered
  have substituted := lower_instruction_substitution (f := edit.updated) (base := base) (entry := entry)
    (link := programLink (funIndex := none) { p0 with functions := after }) subst (fun changed => edit.aliases_typed typed changed)
  have relocated := (edit.link_relocation p0).instructionWithTypes (base := base) (relocated := base) entry x id
    (fun id member => by
      have bound := types id member
      rw [edit.updated_types, edit.current_shape.2.1, List.getElem?_append_left bound])
    (by
      have exits := referenceRelocatedContinuation run.pcLayout edit.block_params (edit.block_location p0)
        (BeamcProofs.Ssa.edgeOf x)
      simpa only [Option.map_id, id_eq] using exits)
  rw [mapInstructionExits_self, lowered, Option.map_some] at relocated
  rw [relocated, Option.map_some, rewriteBlock_comp] at substituted
  have correct := Option.some.inj (compiled.symm.trans substituted)
  rw [edit.kept_pc p0 atRow within]
  have moduleAt : run.updated.mod_atom = edit.caller.mod_atom := run.header.modAtom
  rw [moduleAt] at read
  exact read.trans (congrArg some correct)

/-- **Each terminator is the caller's, relocated and substituted.** -/
theorem CallEdit.code_term {row : Nat} {original : ssa.SsaBlock} {old : Term}
    (atRow : edit.caller.blocks.val[row]? = some original)
    (lowered : CoreToFullSsa.term edit.caller (edit.functionEdit p0).referenceBase code.original.entry.params.val
      code.original.resolve original.term code.original.link = some old) :
    (target.blocks edit.caller.mod_atom.val)[(edit.functionEdit p0).pcLayout edit.caller.mod_atom.val
        (blockPc edit.caller (edit.functionEdit p0).referenceBase row + original.instrs.val.length)]? =
      some (rewriteBlock ((edit.functionEdit p0).pcLayout edit.caller.mod_atom.val)
        (rewriteReferenceOperand code.original.entry.params.val edit.aliases) (.control old)) := by
  let run := edit.functionEdit p0
  let base := run.referenceBase
  let entry := code.original.entry.params.val
  obtain ⟨next, nextAt, _, termSubst, width, _⟩ := edit.compacted_row atRow
  obtain ⟨actual, read, compiled⟩ := code.updated.terminator_at nextAt
  rw [code.entryParams, code.updatedLink, code.updatedResolve] at compiled
  rw [code.originalLink, code.originalResolve] at lowered
  have substituted := lower_terminator_substitution (f := edit.updated) (base := base) (entry := entry)
    (localEntry := fun _ => none) (link := programLink (funIndex := none) { p0 with functions := after }) termSubst
  have relocated := (edit.link_relocation p0).terminator (base := base) (relocated := base)
    edit.block_params (edit.block_location p0) entry original.term
  rw [lowered, Option.map_some, Option.map_some] at relocated
  have compiled' : CoreToFullSsa.term edit.updated base entry (fun _ => none) next.term
      (programLink (funIndex := none) { p0 with functions := after }) = some actual := compiled
  rw [relocated, Option.map_some, rewriteBlock_comp, compiled', Option.map_some] at substituted
  have correct := Option.some.inj substituted
  rw [edit.kept_pc p0 atRow le_rfl, ← width]
  have moduleAt : run.updated.mod_atom = edit.caller.mod_atom := run.header.modAtom
  rw [moduleAt] at read
  exact read.trans (congrArg some correct)

end Edit

end BeamcProofs.Opt.Extracted.Sroa
