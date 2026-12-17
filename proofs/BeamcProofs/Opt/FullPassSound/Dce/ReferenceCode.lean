import BeamcProofs.Opt.FullPassSound.Dce.Lowering
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceCode
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceLowering

namespace BeamcProofs.Opt.FullPassSound.Dce

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open Gvn (ReferenceFunctionCode linked_reference_function_at reference_function_success
  reference_program_after_edit)

variable {input optimized : ssa.SsaProgram} {index : Usize}
  {run : DceExecution input optimized index}

/-- Every terminator compiled by the reference lowerer belongs to the
fragment enumerated by the production DCE edge proof. -/
theorem reference_supported {f : ssa.SsaFunction} {program : Program} {base : Nat}
    (code : ReferenceFunctionCode program f base) :
    ∀ block ∈ f.blocks.val, noSwitch block.term := by
  intro block member
  obtain ⟨row, found⟩ := List.getElem?_of_mem member
  obtain ⟨term, _, lowered⟩ := code.terminator_at found
  cases type : block.term <;> try trivial
  simp only [type, CoreToFullSsa.term] at lowered
  cases lowered

theorem source_entry_params {program : Program}
    (code : ReferenceFunctionCode program run.original run.edit.referenceBase) :
    code.entry.params.val = run.selection.entry.params.val := by
  have first := code.entryRead
  rw [List.head?_eq_getElem?] at first
  exact congrArg (fun b : ssa.SsaBlock => b.params.val) (Option.some.inj
    (first.symm.trans run.selection.entryAt))

theorem DceExecution.selected_function_lowering (run : DceExecution input optimized index)
    {program : Program} (code : ReferenceFunctionCode program run.original run.edit.referenceBase)
    (oldResolver : code.resolve = fun _ => none) (oldLink : code.link = CoreToFullSsa.programLink (funIndex := none) input)
    (fit : run.original.blocks.val.length ≤ 2 ^ 32)
    (preserves : checkClosureDeclarations input optimized = true) :
    ∃ lowered, CoreToFullSsa.function run.updated run.edit.referenceBase (fun _ => none)
      (CoreToFullSsa.programLink (funIndex := none) optimized) = some lowered := by
  obtain ⟨entry, found, args⟩ := run.selection.entry_params
  have first : run.updated.blocks.val.head? = some entry := by simpa only [List.head?_eq_getElem?] using found
  have same := args.trans (source_entry_params (run := run) code).symm
  apply reference_function_success first
  · intro row member instruction present
    obtain ⟨r, atRow⟩ := List.getElem?_of_mem member
    obtain ⟨i, atInstr⟩ := List.getElem?_of_mem present
    have inside : r < run.original.blocks.val.length :=
      run.selection.block_count ▸ (List.getElem?_eq_some_iff.mp atRow).1
    have beforeAt := List.getElem?_eq_getElem inside
    obtain ⟨next, nextAt, retained⟩ := run.selection.compacted_row beforeAt
    have rowEq := Option.some.inj (nextAt.symm.trans atRow)
    subst row
    rw [retained] at atInstr
    obtain ⟨_, _, _, originalAt⟩ := Compaction.compact_preimage _ _ _ atInstr
    obtain ⟨body, _, sourceBody⟩ := code.instruction_at beforeAt originalAt
    rw [same]
    rw [oldLink] at sourceBody
    exact ⟨_, run.retained_lowering preserves sourceBody⟩
  · intro row member
    obtain ⟨r, atRow⟩ := List.getElem?_of_mem member
    have inside : r < run.original.blocks.val.length :=
      run.selection.block_count ▸ (List.getElem?_eq_some_iff.mp atRow).1
    have beforeAt := List.getElem?_eq_getElem inside
    obtain ⟨body, _, sourceBody⟩ := code.terminator_at beforeAt
    rw [oldResolver, oldLink] at sourceBody
    rw [same]
    have targetBody := run.terminator_lowering preserves fit (reference_supported code) beforeAt atRow sourceBody
    cases result : CoreToFullSsa.term run.updated run.edit.referenceBase code.entry.params.val
        (fun _ => none) row.term (CoreToFullSsa.programLink (funIndex := none) optimized) with
    | none => rw [result] at targetBody; cases targetBody
    | some translated => exact ⟨translated, rfl⟩

/-- Successful source lowering implies successful target lowering after
the real DCE run, including the effect on all module and closure addresses. -/
theorem DceExecution.reference_lowering (run : DceExecution input optimized index)
    {program : Program} {external : Exports}
    (original : CoreToFullSsa.program (funIndex := none) input external = some program)
    (fit : run.original.blocks.val.length ≤ 2 ^ 32)
    (preserves : checkClosureDeclarations input optimized = true) :
    ∃ target, CoreToFullSsa.program (funIndex := none) optimized (run.edit.pcLayout.exports external) = some target := by
  obtain ⟨code, resolve, linked⟩ := linked_reference_function_at original
    (List.mem_of_getElem? run.sourceAt) run.edit.selected_locations.1
  exact reference_program_after_edit run.edit original (run.linked_closures preserves)
    (run.selected_function_lowering code resolve linked fit preserves)

open Extracted.CoreToFullSsa (blockPc)
open Gvn (ReferenceEditCode reference_edit_code)

theorem DceExecution.selected_code (run : DceExecution input optimized index)
    {source target : Program} {external external' : Exports}
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : CoreToFullSsa.program (funIndex := none) optimized external' = some target) :
    Nonempty (ReferenceEditCode run.edit source target) := by
  apply reference_edit_code run.edit before after
  intro old new oldEntry newEntry
  rw [List.head?_eq_getElem?] at oldEntry newEntry
  change run.original.blocks.val[0]? = some old at oldEntry
  change run.updated.blocks.val[0]? = some new at newEntry
  obtain ⟨selected, selectedAt, params⟩ := run.selection.entry_params
  cases Option.some.inj (oldEntry.symm.trans run.selection.entryAt)
  cases Option.some.inj (newEntry.symm.trans selectedAt)
  apply alloc.vec.Vec.ext
  exact params

theorem DceExecution.selected_instruction
    (run : DceExecution input optimized index)
    {source target : Program} (code : ReferenceEditCode run.edit source target)
    (preserves : checkClosureDeclarations input optimized = true)
    {row column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr} {body : Block}
    (atRow : run.original.blocks.val[row]? = some block)
    (atInstr : block.instrs.val[column]? = some instruction)
    (kept : run.selection.keep row column = true)
    (lowered : CoreToFullSsa.instr run.original run.edit.referenceBase code.original.entry.params.val
      instruction code.original.link = some body) :
    (target.blocks run.original.mod_atom.val)[run.edit.pcLayout run.original.mod_atom.val
      (blockPc run.original run.edit.referenceBase row + column)]? =
      some (rewriteBlock (run.edit.pcLayout run.original.mod_atom.val) id body) := by
  obtain ⟨next, nextAt, nextInstr⟩ := run.selection.retained_instruction atRow atInstr kept
  obtain ⟨actual, read, compiled⟩ := code.updated.instruction_at nextAt nextInstr
  rw [code.entryParams, code.updatedLink] at compiled
  rw [code.originalLink] at lowered
  have correct := Option.some.inj ((run.retained_lowering preserves lowered).symm.trans compiled)
  have pc := run.edit.column_pc atRow (List.getElem?_eq_some_iff.mp atInstr).1.le
  change (target.blocks run.edit.updated.mod_atom.val)[blockPc run.edit.updated run.edit.referenceBase row +
    Compaction.position (run.edit.keep row) column]? = some actual at read
  rw [run.edit.header.modAtom, ← pc, ← correct] at read
  exact read

theorem DceExecution.selected_terminator
    (run : DceExecution input optimized index)
    {source target : Program} (code : ReferenceEditCode run.edit source target)
    (preserves : checkClosureDeclarations input optimized = true)
    (fit : run.original.blocks.val.length ≤ 2 ^ 32)
    {row : Nat} {block : ssa.SsaBlock} {body : Term}
    (atRow : run.original.blocks.val[row]? = some block)
    (lowered : CoreToFullSsa.term run.original run.edit.referenceBase code.original.entry.params.val
      code.original.resolve block.term code.original.link = some body) :
    (target.blocks run.original.mod_atom.val)[run.edit.pcLayout run.original.mod_atom.val
      (blockPc run.original run.edit.referenceBase row + block.instrs.val.length)]? =
      some (loweredExit (run.edit.pcLayout run.original.mod_atom.val)
        (liveSlot run.selection.live code.original.entry.params.val) block.term body) := by
  obtain ⟨next, nextAt, width⟩ := run.selection.row_width atRow
  obtain ⟨actual, read, compiled⟩ := code.updated.terminator_at nextAt
  rw [code.entryParams, code.updatedLink, code.updatedResolve] at compiled
  rw [code.originalLink, code.originalResolve] at lowered
  change CoreToFullSsa.term run.updated run.edit.referenceBase code.original.entry.params.val
    (fun _ => none) next.term (CoreToFullSsa.programLink (funIndex := none) optimized) = some actual at compiled
  have translated := run.terminator_lowering preserves fit (reference_supported code.original) atRow nextAt lowered
  rw [compiled, Option.map_some] at translated
  have pc := run.edit.column_pc atRow (Nat.le_refl block.instrs.val.length)
  change run.edit.pcLayout run.original.mod_atom.val
    (blockPc run.original run.edit.referenceBase row + block.instrs.val.length) =
    blockPc run.updated run.edit.referenceBase row +
      Compaction.position (run.selection.keep row) block.instrs.val.length at pc
  rw [← width] at pc
  change (target.blocks run.updated.mod_atom.val)[blockPc run.updated run.edit.referenceBase row +
    next.instrs.val.length]? = some (.control actual) at read
  have moduleAt := run.edit.header.modAtom
  change run.updated.mod_atom = run.original.mod_atom at moduleAt
  rw [moduleAt, ← pc, Option.some.inj translated] at read
  exact read

end BeamcProofs.Opt.FullPassSound.Dce
