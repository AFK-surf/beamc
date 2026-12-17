import BeamcProofs.Opt.FullPassSound.Fold.PeepholeCodeLayout
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceCode
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceValues
import BeamcProofs.Opt.FullPassSound.Dce.Closure
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceWalk

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open Extracted.CoreToFullSsa (blockPc blockPc_pos programLink)
open Gvn (ReferenceFunctionCode ReferenceExternalEntries ReferenceLinkRelocation ReferenceRun)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final}
  {source target : Program} {external : Exports}

/-- The actual transformed function and its predecessor are lowered in
their original module, with later function entries and continuations moved. -/
structure LinkedPeephole (run : PeepholeExecution input output fi initial final)
    (coordinates : PeepholeCoordinates run) (source target : Program) (external : Exports) where
  original : ReferenceFunctionCode source run.original run.replacement.referenceBase
  updated : ReferenceFunctionCode target run.updated run.replacement.referenceBase
  originalResolve : original.resolve = fun _ => none
  updatedResolve : updated.resolve = fun _ => none
  originalLink : original.link = programLink (funIndex := none) input
  updatedLink : updated.link = programLink (funIndex := none) output
  entryParams : updated.entry.params = original.entry.params
  entries : run.replacement.RelocatesEntries coordinates.layout
  externalEntries : ReferenceExternalEntries input external
  closures : (programLink (funIndex := none) output).funs = coordinates.layout.closures (programLink (funIndex := none) input).funs
  linked : ReferenceLinkRelocation coordinates.layout run.original run.updated original.link updated.link
  sourceTranslation : CoreToFullSsa.program (funIndex := none) input external = some source
  targetTranslation : CoreToFullSsa.program (funIndex := none) output (coordinates.layout.exports external) = some target

/-- Reuse the production module linker for the actual Peephole output.
The closure check is the same signature check used by Fold and DCE. -/
theorem linked_peephole (coordinates : PeepholeCoordinates run)
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : CoreToFullSsa.program (funIndex := none) output (coordinates.layout.exports external) = some target)
    (externalEntries : ReferenceExternalEntries input external)
    (checkedClosures : Dce.checkClosureDeclarations input output = true) :
    Nonempty (LinkedPeephole run coordinates source target external) := by
  let edit := run.replacement
  obtain ⟨original, resolves, link⟩ := Gvn.linked_reference_function_at before
    (List.mem_of_getElem? run.originalAt) edit.selected_locations.1
  have targetAt : output.functions.val[fi.val]? = some run.updated := by
    have arena := congrArg ssa.SsaProgram.functions run.outputIs
    rw [arena]
    exact vector_get_set (List.getElem?_eq_some_iff.mp run.originalAt).1
  obtain ⟨updated, resolves', link'⟩ := Gvn.linked_reference_function_at after
    (List.mem_of_getElem? targetAt) edit.selected_locations.2
  have first := original.entryRead
  have second := updated.entryRead
  rw [List.head?_eq_getElem?] at first second
  obtain ⟨next, found, _, params⟩ := run.function_frame.2.2.2 first
  have same := Option.some.inj (found.symm.trans second)
  have entryParams : updated.entry.params = original.entry.params := same ▸ params
  have atEntry : 0 < run.original.blocks.val.length := (List.getElem?_eq_some_iff.mp first).1
  have endAfterEntry := blockPc_pos (f := run.original) (base := edit.referenceBase)
    atEntry (Nat.le_refl _)
  have entries : edit.RelocatesEntries coordinates.layout :=
    Licm.rowLayout.entries edit coordinates.column endAfterEntry
  have closures : (programLink (funIndex := none) output).funs =
      coordinates.layout.closures (programLink (funIndex := none) input).funs := by
    apply reference_closures_of_preserved_counts coordinates.layout
      (fun _ _ found => edit.paired_functions found)
      (fun _ missing => edit.no_function_lookup missing)
      (edit.linked_entry entries)
    exact fun _ _ found named boxed => Dce.checked_closure_count checkedClosures found named boxed
  have relocation : ReferenceLinkRelocation coordinates.layout run.original run.updated original.link updated.link := by
    rw [link, link']
    refine ⟨edit.header.modAtom, edit.linked_callee entries, edit.linked_export_ids, ?_, edit.linked_literals, by first | rfl | (exact moved.funIndex) | (exact relocation.funIndex)⟩
    rw [closures]
    exact coordinates.layout.closure_signatures _
  exact ⟨⟨original, updated, resolves, resolves', link, link', entryParams, entries, externalEntries,
    closures, relocation, before, after⟩⟩

theorem LinkedPeephole.reference_tables {coordinates : PeepholeCoordinates run}
    (linked : LinkedPeephole run coordinates source target external) :
    target.exports = coordinates.layout.exports source.exports ∧
      target.funs = coordinates.layout.closures source.funs ∧ target.atomTable = source.atomTable :=
  run.replacement.reference_tables linked.entries linked.closures
    linked.sourceTranslation linked.targetTranslation

theorem LinkedPeephole.external_relocation {coordinates : PeepholeCoordinates run}
    (linked : LinkedPeephole run coordinates source target external) :
    ReferenceExternalEntries output (coordinates.layout.exports external) :=
  Gvn.reference_external_relocation run.replacement linked.entries linked.externalEntries

/-- Every instruction on a source execution is in a row visited by the production scan. -/
theorem LinkedPeephole.reached_row {coordinates : PeepholeCoordinates run}
    (linked : LinkedPeephole run coordinates source target external)
    {runtime : Runtime World} {initialProcess : Process World} {args : List FullVal}
    {state : State World} {point : Licm.SourcePoint run.original}
    (history : Gvn.ReferenceRun linked.original.cfg runtime source initialProcess args
      state.stack state)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (atPoint : point.pc run.replacement.referenceBase = state.frame.point.pc) :
    point.row ∈ run.cfg.rpo.val := by
  obtain ⟨_, path, _⟩ := history.functionRun.reaching
  obtain ⟨reached, address, seen⟩ := Licm.ReferenceFunctionCode.projects_walk
    linked.original run.built rowsFit path
  have same := Licm.SourcePoint.pc_injective (address.trans atPoint.symm)
  subst reached
  exact Gvn.production_block_rpo_complete (Gvn.production_cfg_rpo run.built)
    (Gvn.production_cfg_arrays run.built).1 seen

theorem LinkedPeephole.visited_chunk (linked : LinkedPeephole run coordinates source target external)
    {runtime : Runtime World} {state : State World} {process : Process World} {args : List FullVal}
    (history : ReferenceRun linked.original.cfg runtime source process args state.stack state)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {chunk : List ssa.SsaInstr}
    (fits : run.original.blocks.val.length < 2 ^ 32)
    (rowAt : run.original.blocks.val[row.val]? = some block) (columnAt : column ≤ block.instrs.val.length)
    (piece : (coordinates.chunks row.val)[column]? = some chunk)
    (pc : state.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column) :
    ∃ start, PeepholeRowEntry run row start ∧
      PeepholeChunkAt input.literals.deref fi block.instrs 0#usize start column
      (((coordinates.chunks row.val).take column).flatten) chunk := by
  let point : Licm.SourcePoint run.original := ⟨row, block, rowAt, column, columnAt⟩
  have visit := linked.reached_row history fits (point := point) pc.symm
  obtain ⟨start, entry, scanned⟩ := (coordinates.row rowAt).visited row rfl visit
  exact ⟨start, entry, scanned piece⟩

theorem LinkedPeephole.emitted_reference_code {coordinates : PeepholeCoordinates run}
    (linked : LinkedPeephole run coordinates source target external) {row column offset : Nat}
    {block : ssa.SsaBlock} {chunk : List ssa.SsaInstr} {instruction : ssa.SsaInstr}
    (found : run.original.blocks.val[row]? = some block)
    (piece : (coordinates.chunks row)[column]? = some chunk)
    (member : chunk[offset]? = some instruction) :
    ∃ rewritten compiled,
      opt.ir.instr_subst_uses instruction run.resolved = ok rewritten ∧
      (target.blocks run.updated.mod_atom.val)[blockPc run.updated run.replacement.referenceBase row +
        coordinates.column row column + offset]? = some compiled ∧
      CoreToFullSsa.instr run.updated run.replacement.referenceBase linked.original.entry.params.val
        rewritten (programLink (funIndex := none) output) = some compiled := by
  obtain ⟨_, updated, _, atTarget, _, _⟩ := (coordinates.row found).code
  obtain ⟨rewritten, atInst, evaluated⟩ := coordinates.instruction_at found atTarget piece member
  obtain ⟨compiled, located, decoded⟩ := linked.updated.instruction_at atTarget atInst
  rw [linked.entryParams, linked.updatedLink] at decoded
  rw [Nat.add_assoc]
  exact ⟨rewritten, compiled, evaluated, located, decoded⟩

end BeamcProofs.Opt.FullPassSound.Fold
