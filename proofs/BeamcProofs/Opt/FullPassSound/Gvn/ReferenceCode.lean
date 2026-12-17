import BeamcProofs.Opt.FullPassSound.Gvn.ModuleLayout

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted
open Extracted.CoreToFullSsa (blockPc)

private theorem ScopedAliases.substitution_type {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World} {aliases : Slice ssa.ValId}
    (sound : ScopedAliases code runtime aliases) {old new : ssa.ValId}
    (rewrite : opt.ir.r old aliases = ok new) :
    f.val_types.val[old.val]? = f.val_types.val[new.val]? := by
  exact (sound.rewrite_operand rewrite).1

/-- The source and target code slices of the actual optimized function. -/
structure SelectedReferenceCode {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) (source target : Program) where
  original : ReferenceFunctionCode source run.original run.referenceBase
  updated : ReferenceFunctionCode target run.updated run.referenceBase
  originalResolve : original.resolve = fun _ => none
  updatedResolve : updated.resolve = fun _ => none
  originalLink : original.link = CoreToFullSsa.programLink (funIndex := none) input
  updatedLink : updated.link = CoreToFullSsa.programLink (funIndex := none) optimized
  entryParams : updated.entry.params = original.entry.params

structure ReferenceEditCode {input optimized : ssa.SsaProgram} {fi : Usize}
    (edit : FunctionEdit input optimized fi) (source target : Program) where
  original : ReferenceFunctionCode source edit.original edit.referenceBase
  updated : ReferenceFunctionCode target edit.updated edit.referenceBase
  originalResolve : original.resolve = fun _ => none
  updatedResolve : updated.resolve = fun _ => none
  originalLink : original.link = CoreToFullSsa.programLink (funIndex := none) input
  updatedLink : updated.link = CoreToFullSsa.programLink (funIndex := none) optimized
  entryParams : updated.entry.params = original.entry.params

theorem reference_edit_code {input optimized : ssa.SsaProgram} {fi : Usize}
    (edit : FunctionEdit input optimized fi) {source target : Program} {external external' : Exports}
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : CoreToFullSsa.program (funIndex := none) optimized external' = some target)
    (params : ∀ first second, edit.original.blocks.val.head? = some first →
      edit.updated.blocks.val.head? = some second → second.params = first.params) :
    Nonempty (ReferenceEditCode edit source target) := by
  obtain ⟨oldAt, newAt⟩ := edit.selected_locations
  have stored : edit.updated ∈ optimized.functions.val := by
    apply List.mem_of_getElem? (i := fi.val)
    simp only [edit.output, alloc.vec.Vec.set_val_eq,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp edit.sourceAt).1]
  obtain ⟨old, oldResolve, oldLink⟩ := linked_reference_function_at before
    (List.mem_of_getElem? edit.sourceAt) oldAt
  obtain ⟨new, newResolve, newLink⟩ := linked_reference_function_at after stored newAt
  exact ⟨⟨old, new, oldResolve, newResolve, oldLink, newLink,
    params old.entry new.entry old.entryRead new.entryRead⟩⟩

theorem GvnExecution.selected_code {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) {source target : Program} {external external' : Exports}
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : CoreToFullSsa.program (funIndex := none) optimized external' = some target) :
    Nonempty (SelectedReferenceCode run source target) := by
  have paramsAt : ∀ old new, run.original.blocks.val.head? = some old →
      run.updated.blocks.val.head? = some new → new.params = old.params := by
    intro old new oldEntry newEntry
    have params := run.final_block_params 0
    rw [List.head?_eq_getElem?] at newEntry oldEntry
    change run.updated.blocks.val[0]? = some new at newEntry
    change run.original.blocks.val[0]? = some old at oldEntry
    rw [newEntry, oldEntry, Option.map_some, Option.map_some] at params
    exact Option.some.inj params
  obtain ⟨code⟩ := reference_edit_code run.functionEdit before after paramsAt
  exact ⟨⟨code.original, code.updated, code.originalResolve, code.updatedResolve,
    code.originalLink, code.updatedLink, code.entryParams⟩⟩

private theorem GvnExecution.selected_pc {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) {row column : Nat} {block : ssa.SsaBlock}
    (source : run.original.blocks.val[row]? = some block) (inside : column ≤ block.instrs.val.length) :
    run.pcLayout run.original.mod_atom.val (blockPc run.original run.referenceBase row + column) =
      blockPc run.updated run.referenceBase row + Compaction.position (retainedAt run.marks.val[row]?) column := by
  exact run.functionEdit.column_pc source inside

/-- Physical operand rewrite through the scan table at this location,
then through the final resolved table. -/
def selectedOperandRewrite (entry : List ssa.ValId) (resolved : Slice ssa.ValId)
    (before : Option (Slice ssa.ValId)) : Operand → Operand :=
  rewriteReferenceOperand entry resolved ∘ (before.map (rewriteReferenceOperand entry)).getD id

/-- The actual target code at a retained original PC has exactly the
corresponding production operand rewrites and relocated control addresses. -/
theorem SelectedReferenceCode.instruction {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    {run : GvnExecution input optimized fi removed} {source target : Program}
    (code : SelectedReferenceCode run source target) {runtime : Runtime World}
    (scannedSound : ScannedOperands code.original runtime run.scanned)
    (resolvedSound : ScopedAliases code.original runtime run.resolved)
    {row column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (atBlock : run.original.blocks.val[row]? = some block)
    (atInstr : block.instrs.val[column]? = some instruction)
    (kept : retainedAt run.marks.val[row]? column = true) :
    ∃ (original : Block) (snapshot : Option (Slice ssa.ValId)),
      (∀ aliases, snapshot = some aliases → ScopedAliases code.original runtime aliases) ∧
      (source.blocks run.original.mod_atom.val)[blockPc run.original run.referenceBase row + column]? = some original ∧
      (target.blocks run.original.mod_atom.val)[run.pcLayout run.original.mod_atom.val
        (blockPc run.original run.referenceBase row + column)]? =
        some (rewriteBlock (run.pcLayout run.original.mod_atom.val)
          (selectedOperandRewrite code.original.entry.params.val run.resolved snapshot) original) := by
  obtain ⟨scanned, patched, scannedAt, patchedAt, _, _, _⟩ :=
    scanShape_instruction run.scan_and_compaction.1.symm atBlock atInstr
  obtain ⟨oldBlock, oldInstr, already, inputAt, sourceOfRewrite⟩ := scannedSound.lookup scannedAt patchedAt
  cases Option.some.inj (already.symm.trans atBlock)
  cases Option.some.inj (inputAt.symm.trans atInstr)
  obtain ⟨final, rewritten, finalAt, rewrittenAt, finalRewrite⟩ :=
    run.final_retained_instruction scannedAt patchedAt kept
  obtain ⟨original, originalAt, loweredOriginal⟩ := code.original.instruction_at atBlock atInstr
  obtain ⟨updated, updatedAt, loweredUpdated⟩ := code.updated.instruction_at finalAt rewrittenAt
  have relocation : ReferenceRelocation run.pcLayout run.original run.updated run.referenceBase run.referenceBase
      (CoreToFullSsa.programLink (funIndex := none) input) (CoreToFullSsa.programLink (funIndex := none) optimized) :=
    (ProductionFunctionLayout.selected (run := run)).reference_relocation
  have mappedPc := run.selected_pc atBlock (List.getElem?_eq_some_iff.mp atInstr).1.le
  rw [relocation.moduleAtom] at updatedAt
  rw [← mappedPc] at updatedAt
  rw [code.entryParams, code.updatedLink, relocation.instruction, ← code.originalLink,
    lower_instruction_substitution finalRewrite (fun rewrite => resolvedSound.substitution_type rewrite)] at loweredUpdated
  rcases sourceOfRewrite with same | ⟨earlier, inScope, rewrittenByScan⟩
  · subst patched
    rw [loweredOriginal, Option.map_some, Option.map_some, rewriteBlock_comp] at loweredUpdated
    have equal : updated = rewriteBlock (run.pcLayout run.original.mod_atom.val)
        (selectedOperandRewrite code.original.entry.params.val run.resolved none) original :=
      (Option.some.inj loweredUpdated).symm
    refine ⟨original, none, ?_, originalAt, by rw [← equal]; exact updatedAt⟩
    intro _ impossible
    cases impossible
  · rw [lower_instruction_substitution rewrittenByScan (fun rewrite => inScope.substitution_type rewrite),
      loweredOriginal, Option.map_some, Option.map_some, Option.map_some, rewriteBlock_comp,
      rewriteBlock_comp] at loweredUpdated
    have equal : updated = rewriteBlock (run.pcLayout run.original.mod_atom.val)
        (selectedOperandRewrite code.original.entry.params.val run.resolved (some earlier)) original :=
      (Option.some.inj loweredUpdated).symm
    refine ⟨original, some earlier, ?_, originalAt, by rw [← equal]; exact updatedAt⟩
    intro other same
    cases Option.some.inj same
    exact inScope

/-- A retained terminator appears at its exact relocated PC with the final
alias table applied to all branch arguments and ABI operands. -/
theorem SelectedReferenceCode.terminator {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    {run : GvnExecution input optimized fi removed} {source target : Program}
    (code : SelectedReferenceCode run source target) {row : Nat} {block : ssa.SsaBlock}
    (atBlock : run.original.blocks.val[row]? = some block) :
    ∃ original,
      (source.blocks run.original.mod_atom.val)[blockPc run.original run.referenceBase row +
        block.instrs.val.length]? = some (.control original) ∧
      (target.blocks run.original.mod_atom.val)[run.pcLayout run.original.mod_atom.val
        (blockPc run.original run.referenceBase row + block.instrs.val.length)]? =
        some (rewriteBlock (run.pcLayout run.original.mod_atom.val)
          (rewriteReferenceOperand code.original.entry.params.val run.resolved) (.control original)) := by
  obtain ⟨final, finalAt, rewrite⟩ := run.final_terminator atBlock
  obtain ⟨widthBlock, widthAt, newWidth⟩ := run.final_row_width atBlock
  cases Option.some.inj (widthAt.symm.trans finalAt)
  obtain ⟨original, originalAt, loweredOriginal⟩ := code.original.terminator_at atBlock
  obtain ⟨updated, updatedAt, loweredUpdated⟩ := code.updated.terminator_at finalAt
  have relocation : ReferenceRelocation run.pcLayout run.original run.updated run.referenceBase run.referenceBase
      (CoreToFullSsa.programLink (funIndex := none) input) (CoreToFullSsa.programLink (funIndex := none) optimized) :=
    (ProductionFunctionLayout.selected (run := run)).reference_relocation
  have targetPc := run.selected_pc atBlock (Nat.le_refl block.instrs.val.length)
  rw [← newWidth] at targetPc
  rw [relocation.moduleAtom, ← targetPc] at updatedAt
  rw [code.updatedResolve, code.updatedLink, code.entryParams] at loweredUpdated
  rw [code.originalResolve, code.originalLink] at loweredOriginal
  have rewritten := lower_terminator_substitution (f := run.original) (base := run.referenceBase)
    (entry := code.original.entry.params.val) (localEntry := fun _ => none)
    (link := CoreToFullSsa.programLink (funIndex := none) input) rewrite
  rw [loweredOriginal, Option.map_some, Option.map_some] at rewritten
  have same := relocation.terminator code.original.entry.params.val final.term
  rw [loweredUpdated, rewritten, Option.map_some, Option.map_some, rewriteBlock_comp] at same
  have sameBlock : Block.control updated = rewriteBlock (run.pcLayout run.original.mod_atom.val)
      (rewriteReferenceOperand code.original.entry.params.val run.resolved) (.control original) :=
    Option.some.inj same
  exact ⟨original, originalAt, by rw [← sameBlock]; exact updatedAt⟩

end BeamcProofs.Opt.FullPassSound.Gvn
