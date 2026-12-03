import BeamcProofs.Opt.FullPassSound.Fold.PeepholeArithmeticReads
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeFactsAtCursor
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceFacts
import BeamcProofs.Opt.FullPassSound.Fold.FactRanges
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceReachable

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final}
  {source target : Program} {external : Exports} {coordinates : PeepholeCoordinates run}
  {runtime : Runtime World}

/-- Facts for original slots concern the reachable source execution. The
Peephole scan can add facts for allocations without changing those claims. -/
structure PeepholeSourceFacts (linked : LinkedPeephole run coordinates source target external)
    (runtime : Runtime World) : Prop where
  values : ValueFacts (ReferenceSlotValues linked.original runtime fi) initial.vals
  ranges : FactRowsWellFormed initial.vals
  table : ∃ row, initial.vals.val[fi.val]? = some row ∧ run.original.val_types.val.length ≤ row.val.length

theorem PairedPeephole.reachable_history_at
    {linked : LinkedPeephole run coordinates source target external}
    {s t : State World} (paired : PairedPeephole linked runtime s t)
    {row : U32} {column : Nat} {block : ssa.SsaBlock}
    (moduleAt : s.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block) (inside : column ≤ block.instrs.val.length)
    (pc : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column) :
    ∃ process args, ReachableReferenceRun linked.original.cfg runtime source process args s.stack s := by
  obtain ⟨_, _, history⟩ := paired.history_at moduleAt rowAt inside pc
  have inFunction := history.functionRun.inFunction linked.original.closed
  change run.replacement.referenceBase ≤ s.frame.point.pc ∧
    s.frame.point.pc < run.replacement.referenceBase + linked.original.compiled.size at inFunction
  rw [← linked.original.end_pc] at inFunction
  obtain ⟨_, _, reached, _, _, _⟩ := paired
  exact reachable_reference_history run.originalAt linked.sourceTranslation linked.externalEntries
    linked.original linked.originalLink linked.originalResolve rfl reached moduleAt inFunction

/-- A non-fresh representative reads its original fact even at a later
production scan cursor after one or more allocations. -/
theorem PairedPeephole.original_slot_fact
    {linked : LinkedPeephole run coordinates source target external}
    {s t : State World} (paired : PairedPeephole linked runtime s t)
    (verifiedFacts : PeepholeSourceFacts linked runtime)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {start current : PeepholeRowState} {src used : ssa.ValId} {fact : witness.ValFact} {value : FullVal}
    (moduleAt : s.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (pc : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (entry : PeepholeRowEntry run row start)
    (visited : PeepholeRow input.literals.deref fi block.instrs 0#usize start column current)
    (inputRead : src ∈ verifierInstructionUses instruction)
    (substituted : replacementId current.origins.subst.deref src = used)
    (bound : used.val < run.original.val_types.val.length)
    (factRead : opt.facts.Facts.val current.facts fi used = ok fact)
    (sourceRead : (operand linked.original.entry.params.val src).read s.frame.regs = some value)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32) :
    FactsProofs.gamma fact (factValue value) := by
  obtain ⟨table, atTable, width⟩ := verifiedFacts.table
  have inside := (List.getElem?_eq_some_iff.mp instructionAt).1
  obtain ⟨process, args, history⟩ := paired.reachable_history_at moduleAt rowAt inside.le pc
  obtain ⟨_, fields, _⟩ := Gvn.production_substitution_frame run.applied
  have typesFit : run.updated.val_types.val.length ≤ 2 ^ 32 := by
    rw [congrArg ssa.SsaFunction.val_types fields]
    exact tableFit
  obtain ⟨_, sameRead, scope⟩ := paired.original_representative moduleAt rowAt instructionAt pc entry visited
    inputRead substituted verified codeFit rowsFit edgesFit typesFit tableFit bound
  have claim := PeepholeFactRowsExtend.original_read (entry.value_facts_extend visited)
    atTable (bound.trans_le width) factRead
  obtain ⟨_, _, reached, _, _, _⟩ := paired
  exact verifiedFacts.values atTable claim
    ⟨rfl, used, process, args, s.stack, s, rfl, reached, history, scope, sameRead.symm.trans sourceRead⟩

/-- The boxed inputs to expanded arithmetic come from original source
definitions, so their actual scan facts are among the original claims. -/
theorem PairedPeephole.arithmetic_operand_fact
    {linked : LinkedPeephole run coordinates source target external}
    {s t : State World} (paired : PairedPeephole linked runtime s t)
    (verifiedFacts : PeepholeSourceFacts linked runtime)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {start current : PeepholeRowState} {src raw : ssa.ValId} {constants : List (ssa.ValId × I64)}
    {fact : witness.ValFact} {value : FullVal}
    (moduleAt : s.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (pc : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (entry : PeepholeRowEntry run row start)
    (visited : PeepholeRow input.literals.deref fi block.instrs 0#usize start column current)
    (inputRead : src ∈ verifierInstructionUses instruction)
    (origin : PeepholeOperandOrigin current.origins.origins
      (replacementId current.origins.subst.deref src) raw constants)
    (factRead : opt.facts.Facts.val current.facts fi (replacementId current.origins.subst.deref src) = ok fact)
    (sourceRead : (operand linked.original.entry.params.val src).read s.frame.regs = some value)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32) :
    FactsProofs.gamma fact (factValue value) := by
  have bound : (replacementId current.origins.subst.deref src).val < run.original.val_types.val.length := by
    cases origin with
    | boxed read =>
      have inside := (List.getElem?_eq_some_iff.mp instructionAt).1
      obtain ⟨staged, stagedAt, prefixCode⟩ := entry.output_prefix rowAt visited inside.le
      have recorded := linked.origin_instruction_of_prefix entry visited stagedAt prefixCode read (by intro eq; cases eq)
      have entryAt := entry
      obtain ⟨_, _, _, _, _, _, atRank, _⟩ := entryAt
      obtain ⟨_, _, _, _, _, _, _, producerRow, _, producerOpcode, described, producerEntry, site, _⟩ :=
        recorded.source_site (List.mem_of_getElem? atRank)
      obtain ⟨_, fields, _⟩ := Gvn.production_substitution_frame run.applied
      have typesFit : run.updated.val_types.val.length ≤ 2 ^ 32 := by
        rw [congrArg ssa.SsaFunction.val_types fields]
        exact tableFit
      obtain ⟨_, _, original, _, defined, _⟩ := site.origin_preimage producerEntry producerRow
        (List.mem_of_getElem? producerOpcode) described (read := raw) rfl typesFit
      exact Licm.verified_destination_bounds verified codeFit (List.mem_of_getElem? producerRow)
        (List.mem_of_getElem? original) _ defined
    | literal read _ =>
      obtain ⟨_, _, _, producerRow, producerOpcode, _⟩ :=
        paired.small_literal_operand moduleAt rowAt instructionAt pc entry visited inputRead rfl read
          verified codeFit rowsFit edgesFit tableFit
      exact Licm.verified_destination_bounds verified codeFit (List.mem_of_getElem? producerRow)
        (List.mem_of_getElem? producerOpcode) _ List.mem_cons_self
  exact paired.original_slot_fact verifiedFacts moduleAt rowAt instructionAt pc entry visited inputRead rfl
    bound factRead sourceRead verified codeFit rowsFit edgesFit tableFit

end BeamcProofs.Opt.FullPassSound.Fold
