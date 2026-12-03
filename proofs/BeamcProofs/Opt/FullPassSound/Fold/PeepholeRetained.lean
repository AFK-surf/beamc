import BeamcProofs.Opt.FullPassSound.Fold.PeepholeLinked
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeRegisterScope
import BeamcProofs.Opt.FullPassSound.Licm.LowerOperations

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open Extracted.CoreToFullSsa (blockPc instr term)
open BeamcProofs.Ssa (edgeOf)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final}
  {source target : Program} {external : Exports} {coordinates : PeepholeCoordinates run}

private theorem PeepholeExecution.block_params (run : PeepholeExecution input output fi initial final)
    (row : Nat) : (run.updated.blocks.val[row]?).map ssa.SsaBlock.params =
      (run.original.blocks.val[row]?).map ssa.SsaBlock.params := by
  cases atSource : run.original.blocks.val[row]? with
  | none =>
    have absent := List.getElem?_eq_none_iff.mp atSource
    rw [← run.function_frame.2.2.1] at absent
    rw [List.getElem?_eq_none_iff.mpr absent]
  | some block =>
    obtain ⟨_, atTarget, _, same⟩ := run.function_frame.2.2.2 atSource
    rw [atTarget, Option.map_some, Option.map_some, same]

private theorem PeepholeCoordinates.block_entry (coordinates : PeepholeCoordinates run)
    (row : Nat) (bound : row < run.original.blocks.val.length) :
    blockPc run.updated run.replacement.referenceBase row =
      coordinates.layout run.original.mod_atom.val (blockPc run.original run.replacement.referenceBase row) := by
  simpa only [Nat.add_zero, PeepholeCoordinates.column, List.take_zero, List.flatten_nil, List.length_nil]
    using (coordinates.address (List.getElem?_eq_getElem bound) (Nat.zero_le _)).symm

/-- An unchanged control operation keeps its original branch destinations
and uses the alias tables observed by both production substitution passes. -/
theorem LinkedPeephole.terminator (linked : LinkedPeephole run coordinates source target external)
    {row : U32} {original : ssa.SsaBlock}
    (found : run.original.blocks.val[row.val]? = some original) :
    ∃ (old : Term) (snapshot : Option (Slice ssa.ValId)),
      (∀ aliases, snapshot = some aliases → ∃ after : PeepholeBlockState,
        PeepholeBlockStage run after ∧
        aliases = after.origins.subst.deref) ∧
      (source.blocks run.original.mod_atom.val)[blockPc run.original run.replacement.referenceBase row.val +
        original.instrs.val.length]? = some (.control old) ∧
      (target.blocks run.original.mod_atom.val)[coordinates.layout run.original.mod_atom.val
        (blockPc run.original run.replacement.referenceBase row.val + original.instrs.val.length)]? =
        some (rewriteBlock (coordinates.layout run.original.mod_atom.val)
          (selectedOperandRewrite linked.original.entry.params.val run.resolved snapshot) (.control old)) := by
  obtain ⟨staged, finalBlock, atStage, atTarget, _, rewrite⟩ := (coordinates.row found).code
  obtain ⟨old, oldAt, oldLowered⟩ := linked.original.terminator_at found
  obtain ⟨new, newAt, newLowered⟩ := linked.updated.terminator_at atTarget
  rw [linked.originalResolve] at oldLowered
  rw [linked.updatedResolve, linked.entryParams] at newLowered
  have mappedPc := coordinates.terminator_address found atTarget
  have moduleEq := congrArg (fun atom : U32 => atom.val) linked.linked.moduleAtom
  rw [moduleEq, ← mappedPc] at newAt
  have relocation := linked.linked.terminator
    (base := run.replacement.referenceBase) (relocated := run.replacement.referenceBase)
    run.block_params coordinates.block_entry
    linked.original.entry.params.val finalBlock.term
  rw [newLowered, Option.map_some,
    lower_terminator_substitution (aliases := run.resolved) rewrite.term] at relocation
  rcases run.staged_terminator found atStage with same | ⟨after, scanned, changed⟩
  · rw [same, oldLowered] at relocation
    simp only [Option.map_some, rewriteBlock_comp, Function.comp_id, Function.id_comp] at relocation
    refine ⟨old, none, ?_, oldAt, ?_⟩
    · intro _ impossible
      cases impossible
    · exact newAt.trans (congrArg some (Option.some.inj relocation))
  · rw [lower_terminator_substitution changed, oldLowered] at relocation
    simp only [Option.map_some, rewriteBlock_comp, Function.comp_id, Function.id_comp] at relocation
    refine ⟨old, some after.origins.subst.deref, ?_, oldAt, ?_⟩
    · intro _ same
      cases Option.some.inj same
      exact ⟨after, scanned, rfl⟩
    · exact newAt.trans (congrArg some (Option.some.inj relocation))

/-- Relocation of one original instruction depends only on the original
type slots it reads and the preserved block parameters of its failure edge. -/
theorem LinkedPeephole.lower_retained (linked : LinkedPeephole run coordinates source target external)
    {instruction : ssa.SsaInstr} {compiled : Block}
    (types : ∀ id ∈ referenceTypeReads instruction, id.val < run.original.val_types.val.length)
    (original : instr run.original run.replacement.referenceBase linked.original.entry.params.val
      instruction linked.original.link = some compiled) :
    instr run.updated run.replacement.referenceBase linked.original.entry.params.val
        instruction linked.updated.link =
      some (rewriteBlock (coordinates.layout run.original.mod_atom.val) id compiled) := by
  have sameTypes : ∀ id ∈ referenceTypeReads instruction,
      run.updated.val_types.val[id.val]? = run.original.val_types.val[id.val]? := by
    intro id reads
    obtain ⟨added, appended⟩ := run.function_frame.2.1
    rw [← appended, List.getElem?_append_left (types id reads)]
  have exit := referenceRelocatedContinuation (base := run.replacement.referenceBase)
    (relocated := run.replacement.referenceBase) coordinates.layout run.block_params
    coordinates.block_entry (edgeOf instruction)
  have moved := linked.linked.instructionWithTypes (base := run.replacement.referenceBase)
    (relocated := run.replacement.referenceBase)
    linked.original.entry.params.val instruction id sameTypes
    (by simpa only [Option.map_id, id_eq] using exit)
  rw [Licm.instructions_id, original, Option.map_some] at moved
  exact moved

/-- A singleton retained chunk decodes to the original operation with the
actual scan-time and final operand substitutions. Type comparisons use
the target table, which already contains the new raw slots. -/
theorem LinkedPeephole.retained_instruction_at (linked : LinkedPeephole run coordinates source target external)
    {row column offset : Nat} {original : ssa.SsaBlock} {chunk : List ssa.SsaInstr} {instruction staged : ssa.SsaInstr}
    {snapshot : Slice ssa.ValId}
    (found : run.original.blocks.val[row]? = some original)
    (atSource : original.instrs.val[column]? = some instruction)
    (piece : (coordinates.chunks row)[column]? = some chunk)
    (emitted : chunk[offset]? = some staged)
    (scan : opt.ir.instr_subst_uses instruction snapshot = ok staged)
    (types : ∀ id ∈ referenceTypeReads instruction, id.val < run.original.val_types.val.length)
    (typed : ∀ id : ssa.ValId, run.updated.val_types.val[id.val]? =
      run.updated.val_types.val[(replacementId run.resolved id).val]?)
    (aliases : SnapshotResolves run.resolved (some snapshot)) :
    ∃ old,
      (source.blocks run.original.mod_atom.val)[blockPc run.original run.replacement.referenceBase row + column]? =
        some old ∧
      (target.blocks run.original.mod_atom.val)[coordinates.layout run.original.mod_atom.val
        (blockPc run.original run.replacement.referenceBase row + column) + offset]? =
        some (rewriteBlock (coordinates.layout run.original.mod_atom.val)
          (selectedOperandRewrite linked.original.entry.params.val run.resolved (some snapshot)) old) := by
  obtain ⟨old, oldAt, lowered⟩ := linked.original.instruction_at found atSource
  obtain ⟨rewritten, compiled, rewrite, newAt, decoded⟩ :=
    linked.emitted_reference_code found piece emitted
  have finalTypes {a b : ssa.ValId} (read : opt.ir.r a run.resolved = ok b) :
      run.updated.val_types.val[a.val]? = run.updated.val_types.val[b.val]? := by
    rw [production_operand_replacement read]
    exact typed a
  rw [← linked.updatedLink, lower_instruction_substitution rewrite finalTypes,
    lower_instruction_substitution scan (aliases.preserves_types typed), linked.lower_retained types lowered] at decoded
  simp only [Option.map_some, rewriteBlock_comp, Function.comp_id, Function.id_comp] at decoded
  have moduleEq := congrArg (fun atom : U32 => atom.val) linked.linked.moduleAtom
  rw [moduleEq, ← coordinates.address found (List.getElem?_eq_some_iff.mp atSource).1.le] at newAt
  exact ⟨old, oldAt, newAt.trans (congrArg some (Option.some.inj decoded).symm)⟩

theorem LinkedPeephole.retained_instruction (linked : LinkedPeephole run coordinates source target external)
    {row column : Nat} {original : ssa.SsaBlock} {instruction staged : ssa.SsaInstr}
    {snapshot : Slice ssa.ValId}
    (found : run.original.blocks.val[row]? = some original)
    (atSource : original.instrs.val[column]? = some instruction)
    (piece : (coordinates.chunks row)[column]? = some [staged])
    (scan : opt.ir.instr_subst_uses instruction snapshot = ok staged)
    (types : ∀ id ∈ referenceTypeReads instruction, id.val < run.original.val_types.val.length)
    (typed : ∀ id : ssa.ValId, run.updated.val_types.val[id.val]? =
      run.updated.val_types.val[(replacementId run.resolved id).val]?)
    (aliases : SnapshotResolves run.resolved (some snapshot)) :
    ∃ old,
      (source.blocks run.original.mod_atom.val)[blockPc run.original run.replacement.referenceBase row + column]? =
        some old ∧
      (target.blocks run.original.mod_atom.val)[coordinates.layout run.original.mod_atom.val
        (blockPc run.original run.replacement.referenceBase row + column)]? =
        some (rewriteBlock (coordinates.layout run.original.mod_atom.val)
          (selectedOperandRewrite linked.original.entry.params.val run.resolved (some snapshot)) old) := by
  obtain ⟨old, loaded, moved⟩ := linked.retained_instruction_at found atSource piece
    (offset := 0) rfl scan types typed aliases
  exact ⟨old, loaded, by simpa only [Nat.add_zero] using moved⟩

end BeamcProofs.Opt.FullPassSound.Fold
