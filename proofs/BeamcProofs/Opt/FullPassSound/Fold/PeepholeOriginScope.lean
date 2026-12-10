import BeamcProofs.Opt.FullPassSound.Fold.PeepholePathProjection
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeDirection

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final}
  {source target : Program} {external : Exports} {coordinates : PeepholeCoordinates run}
  {runtime : Runtime World}

private theorem LinkedPeephole.mapped_pc_in_function
    (_linked : LinkedPeephole run coordinates source target external) (use : Licm.SourcePoint run.original) :
    let base := run.replacement.referenceBase
    let pc := coordinates.layout run.original.mod_atom.val (use.pc base)
    base ≤ pc ∧ pc < blockPc run.updated base run.updated.blocks.val.length := by
  obtain ⟨targetBlock, atTarget, _, _⟩ := run.function_frame.2.2.2 use.atRow
  have mapped := coordinates.address use.atRow use.inRow
  have final := (coordinates.address use.atRow (Nat.le_refl _)).symm.trans
    (coordinates.terminator_address use.atRow atTarget)
  have width := (coordinates.column_monotone use.row.val use.inRow).trans_eq (Nat.add_left_cancel final)
  change run.replacement.referenceBase ≤ coordinates.layout run.original.mod_atom.val _ ∧ _ < _
  simp only [Licm.SourcePoint.pc]
  rw [mapped]
  constructor
  · have earlier := (header_before_column (base := run.replacement.referenceBase) (destination := 0) atTarget width).mpr (Nat.zero_le _)
    exact earlier
  · apply Nat.lt_of_not_ge
    intro after
    have outside := (header_before_column atTarget width).mp after
    exact (Nat.not_lt_of_ge outside) (List.getElem?_eq_some_iff.mp atTarget).1

private theorem lookup_deref (table : alloc.vec.Vec ssa.ValId) (id : ssa.ValId) :
    replacementId table.deref id = replacementId table.slice id := by
  simp only [replacementId, BeamcProofs.Ssa.deref_val]
  rfl

/-- An original final representative has the same read in both paired
frames and its own source definition is in scope at the use. -/
theorem PairedPeephole.original_representative
    {linked : LinkedPeephole run coordinates source target external}
    {before compared : State World} (paired : PairedPeephole linked runtime before compared)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {start current : PeepholeRowState} {src used : ssa.ValId}
    (moduleAt : before.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (entry : PeepholeRowEntry run row start)
    (visited : PeepholeRow input.literals.deref fi block.instrs 0#usize start column current)
    (inputRead : src ∈ verifierInstructionUses instruction)
    (substituted : replacementId current.origins.subst.deref src = used)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (typesFit : run.updated.val_types.val.length ≤ 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (usedBound : used.val < run.original.val_types.val.length) :
    (operand linked.original.entry.params.val src).read before.frame.regs =
        (operand linked.original.entry.params.val used).read compared.frame.regs ∧
    (operand linked.original.entry.params.val src).read before.frame.regs =
        (operand linked.original.entry.params.val used).read before.frame.regs ∧
    ReferenceValueInScope linked.original used before.frame.point.pc := by
  obtain ⟨active, masks, reached, callers, same, registers⟩ := paired
  have inside := (List.getElem?_eq_some_iff.mp instructionAt).1.le
  let use : Licm.SourcePoint run.original := ⟨row, block, rowAt, column, inside⟩
  have selected := selected_at_coordinate active moduleAt rowAt inside pc
  have srcScope := ReferenceFunctionCode.verifier_use_in_scope linked.original
    verified codeFit edgesFit rowAt instructionAt inputRead
  have raw := entry.lookup_is_final_of_scope rowAt visited inside linked.original rowsFit verified codeFit src srcScope
  have lookup : replacementId current.origins.subst.slice src = used := by
    simpa only [lookup_deref] using substituted
  have chosen := raw.trans lookup
  obtain ⟨rank, _, _, _, _, _, atRank, _⟩ := entry
  have supported := linked.raw_representative_at_use verified codeFit rowsFit edgesFit typesFit
    (use := use) atRank srcScope
  have usedInScope : ReferenceValueInScope linked.original used (use.pc run.replacement.referenceBase) := by
    rcases supported.2 with declared | fresh
    · exact chosen ▸ declared
    · exact (Nat.not_lt_of_ge (chosen ▸ fresh) usedBound).elim
  have within := run.raw_substitution_within verified codeFit
  have allFixed := linked.fixed_aliases verified codeFit rowsFit edgesFit typesFit
  have representativeAt : replacementId run.resolved src = used := by
    rw [run.resolved_of_fixed_aliases tableFit within allFixed, run.completed_replacement tableFit within, chosen]
  have fixed : replacementId run.resolved used = used := by
    have scanFixed := supported.1
    change replacementId run.rawSubstitution.slice (replacementId run.rawSubstitution.slice src) =
      replacementId run.rawSubstitution.slice src at scanFixed
    rw [chosen] at scanFixed
    exact run.resolved_fixed_slot tableFit within scanFixed
  have scope := registers.1 selected
  have sameRead := scope.read (pc.symm ▸ srcScope : ReferenceValueInScope linked.original src before.frame.point.pc)
  rw [rewrite_reference_operand, representativeAt] at sameRead
  have originalScope : ReferenceValueInScope linked.original used before.frame.point.pc := pc.symm ▸ usedInScope
  have representativeRead := scope.read originalScope
  rw [rewrite_reference_operand, fixed] at representativeRead
  exact ⟨sameRead.symm, sameRead.symm.trans representativeRead, originalScope⟩

/-- A verified operand's final representative has the same value in the
paired frame. An original definition can be tracked through the actual
target activation whenever its relocated commit dominates the use. -/
theorem PairedPeephole.register_read_at_use
    {linked : LinkedPeephole run coordinates source target external}
    {before compared : State World} (paired : PairedPeephole linked runtime before compared)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {start current : PeepholeRowState} {src used : ssa.ValId}
    (moduleAt : before.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (entry : PeepholeRowEntry run row start)
    (visited : PeepholeRow input.literals.deref fi block.instrs 0#usize start column current)
    (inputRead : src ∈ verifierInstructionUses instruction)
    (substituted : replacementId current.origins.subst.deref src = used)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (typesFit : run.updated.val_types.val.length ≤ 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (targetReached : ProgramReachable runtime target compared)
    (usedBound : used.val < run.original.val_types.val.length)
    (relocatedScope : ∀ (use : Licm.SourcePoint run.original) (_ : use.row = row),
      ReferenceValueInScope linked.original used (use.pc run.replacement.referenceBase) →
      ReferenceValueInScope linked.updated used
        (coordinates.layout run.original.mod_atom.val (use.pc run.replacement.referenceBase))) :
    (operand linked.original.entry.params.val src).read before.frame.regs =
        (operand linked.original.entry.params.val used).read compared.frame.regs ∧
    ReferenceValueInScope linked.original used before.frame.point.pc ∧
    ReferenceValueInScope linked.updated used compared.frame.point.pc ∧
    ∃ (process : Process World) (args : List FullVal),
      ReferenceRun linked.updated.cfg runtime target process args compared.stack compared := by
  obtain ⟨sameRead, _, originalScope⟩ := paired.original_representative moduleAt rowAt instructionAt pc
    entry visited inputRead substituted verified codeFit rowsFit edgesFit typesFit tableFit usedBound
  obtain ⟨_, _, _, _, same, _⟩ := paired
  let use : Licm.SourcePoint run.original :=
    ⟨row, block, rowAt, column, (List.getElem?_eq_some_iff.mp instructionAt).1.le⟩
  have usedInScope : ReferenceValueInScope linked.original used (use.pc run.replacement.referenceBase) := by
    change ReferenceValueInScope linked.original used (blockPc run.original run.replacement.referenceBase row.val + column)
    rwa [← pc]
  have relatedPc := congrArg Point.pc same.point
  change compared.frame.point.pc = coordinates.layout before.currentModule before.frame.point.pc at relatedPc
  rw [moduleAt, pc] at relatedPc
  have targetScope := relocatedScope use rfl usedInScope
  have mappedInside := linked.mapped_pc_in_function use
  have moduleTarget : compared.currentModule = run.updated.mod_atom.val :=
    same.moduleAtom.trans (moduleAt.trans (congrArg UScalar.val linked.linked.moduleAtom).symm)
  exact ⟨sameRead, originalScope, relatedPc.symm ▸ targetScope,
    linked.target_history targetReached moduleTarget (relatedPc.symm ▸ mappedInside)⟩

/-- A real operand of an erased instruction reads the same register as
its production origin in the target. That origin's commit is in scope
at the relocated source PC, in the actual target activation. -/
theorem PairedPeephole.register_origin_use
    {linked : LinkedPeephole run coordinates source target external}
    {before compared : State World} (paired : PairedPeephole linked runtime before compared)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {start current : PeepholeRowState} {src used payload : ssa.ValId} {origin : opt.fold.Origin}
    (moduleAt : before.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (entry : PeepholeRowEntry run row start)
    (visited : PeepholeRow input.literals.deref fi block.instrs 0#usize start column current)
    (inputRead : src ∈ verifierInstructionUses instruction)
    (substituted : replacementId current.origins.subst.deref src = used)
    (recorded : linked.OriginInstruction row current.output.val.length used origin)
    (payloadUsed : OriginReadsRegister origin payload)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (typesFit : run.updated.val_types.val.length ≤ 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (targetReached : ProgramReachable runtime target compared) :
    (operand linked.original.entry.params.val src).read before.frame.regs =
        (operand linked.original.entry.params.val used).read compared.frame.regs ∧
    ReferenceValueInScope linked.original used before.frame.point.pc ∧
    ReferenceValueInScope linked.updated used compared.frame.point.pc ∧
    ∃ (process : Process World) (args : List FullVal),
      ReferenceRun linked.updated.cfg runtime target process args compared.stack compared := by
  have entryTrace := entry
  obtain ⟨rank, _, _, _, _, _, atRank, _⟩ := entryTrace
  have seen := List.mem_of_getElem? atRank
  obtain ⟨producerRow, producerBlock, producerColumn, offset, chunk, opcode, producerStart, atProducerRow,
      atChunk, atOffset, described, producerEntry, producerSite, _⟩ := recorded.source_site seen
  obtain ⟨instruction, _, atInstruction, _, defined, _⟩ :=
    producerSite.origin_preimage producerEntry atProducerRow (List.mem_of_getElem? atOffset) described payloadUsed typesFit
  have bound := Licm.verified_destination_bounds verified codeFit
    (List.mem_of_getElem? atProducerRow) (List.mem_of_getElem? atInstruction) used defined
  exact paired.register_read_at_use moduleAt rowAt instructionAt pc
    entry visited inputRead substituted verified codeFit rowsFit edgesFit
    typesFit tableFit targetReached bound
    (fun use same available => (show linked.OriginInstruction use.row current.output.val.length used origin from
      same.symm ▸ recorded).register_scope payloadUsed (same.symm ▸ seen) available verified codeFit typesFit)

/-- The register recorded by an actual origin is fixed. It is either
a fresh arithmetic slot or an original operand in scope at this use. -/
theorem LinkedPeephole.OriginInstruction.payload_at_use
    {linked : LinkedPeephole run coordinates source target external}
    {use : Licm.SourcePoint run.original} {id payload : ssa.ValId}
    {prefixLength : Nat} {origin : opt.fold.Origin}
    (recorded : linked.OriginInstruction use.row prefixLength id origin)
    (reads : OriginReadsRegister origin payload) (visited : use.row ∈ run.cfg.rpo.val)
    (originalScope : ReferenceValueInScope linked.original id (use.pc run.replacement.referenceBase))
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (fits : run.updated.val_types.val.length ≤ 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32) :
    replacementId run.rawSubstitution.slice payload = payload ∧
    replacementId run.resolved payload = payload ∧
      (ReferenceValueInScope linked.original payload (use.pc run.replacement.referenceBase) ∨
        run.original.val_types.val.length ≤ payload.val) := by
  let base := run.replacement.referenceBase
  obtain ⟨producerRow, block, column, _, _, _, start, atRow, _, atOffset,
    description, entry, site, _⟩ := recorded.source_site visited
  obtain ⟨instruction, cursor, atInstruction, scanned, defines, originRead⟩ :=
    site.origin_preimage entry atRow (List.mem_of_getElem? atOffset) description reads fits
  rcases originRead with ⟨operand, verifierRead, asPayload⟩ | fresh
  · have inside := (List.getElem?_eq_some_iff.mp atInstruction).1
    let point : Licm.SourcePoint run.original := ⟨producerRow, block, atRow, column, inside.le⟩
    have before := ReferenceFunctionCode.verifier_use_in_scope linked.original
      verified codeFit edgesFit atRow atInstruction verifierRead
    have representativeAt := entry.lookup_is_final_of_scope atRow scanned inside.le linked.original rowsFit verified codeFit operand before
    have matchPayload : replacementId run.rawSubstitution.slice operand = payload := by
      apply representativeAt.trans
      simpa only [lookup_deref] using asPayload
    obtain ⟨rank, _, _, _, _, _, atRank, _⟩ := entry
    obtain ⟨fixed, available⟩ := linked.raw_representative_at_use verified codeFit rowsFit edgesFit fits
      (use := point) atRank before
    change replacementId run.rawSubstitution.slice (replacementId run.rawSubstitution.slice operand) =
      replacementId run.rawSubstitution.slice operand at fixed
    change ReferenceValueInScope linked.original (replacementId run.rawSubstitution.slice operand)
      (point.pc base) ∨ run.original.val_types.val.length ≤ (replacementId run.rawSubstitution.slice operand).val
      at available
    rw [matchPayload] at fixed available
    refine ⟨fixed, run.resolved_fixed_slot tableFit (run.raw_substitution_within verified codeFit) fixed,
      available.imp_left ?_⟩
    intro contained
    obtain ⟨producer, written, dominates⟩ := originalScope
    have actual : ReferenceWriteSite run.original base id
        (blockPc run.original base producerRow.val + (column + 1)) :=
      ReferenceWriteSite.instruction atRow atInstruction defines
    rw [written.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit) actual] at dominates
    exact linked.original.scope_through_continuation atRow inside contained dominates
  · have outside : run.rawSubstitution.val.length ≤ payload.val :=
      (run.raw_substitution_length verified codeFit).symm ▸ fresh
    have fixed : replacementId run.rawSubstitution.slice payload = payload := by
      change run.rawSubstitution.val[payload.val]?.getD payload = payload
      rw [List.getElem?_eq_none_iff.mpr outside]
      rfl
    exact ⟨fixed, run.fresh_alias_fixed verified codeFit tableFit fresh, .inr fresh⟩

/-- The source instruction cannot have already defined its own value
at an earlier point in the same activation. -/
theorem reference_destination_not_in_own_scope {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) {row column : Nat}
    {block : ssa.SsaBlock} {instruction : ssa.SsaInstr} {dst : ssa.ValId}
    (rowAt : f.blocks.val[row]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (defines : dst ∈ verifierDestinations instruction)
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (reachable : Relation.ReflTransGen (CfgSuccessor code.cfg) base (blockPc f base row + column)) :
    ¬ ReferenceValueInScope code dst (blockPc f base row + column) := by
  intro available
  obtain ⟨writer, written, dominates⟩ := available
  have own : ReferenceWriteSite f base dst (blockPc f base row + (column + 1)) :=
    ReferenceWriteSite.instruction rowAt instructionAt defines
  rw [written.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits) own] at dominates
  exact (earlier_writer_dominates_continuation code rowAt (List.getElem?_eq_some_iff.mp instructionAt).1
    reachable dominates).1 rfl

/-- An origin operand remains its own representative, and an instruction
that uses it cannot define that same slot. -/
theorem LinkedPeephole.OriginInstruction.erased_payload
    {linked : LinkedPeephole run coordinates source target external}
    {before : State World} {process : Process World} {args : List FullVal}
    (history : ReferenceRun linked.original.cfg runtime source process args before.stack before)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {start current : PeepholeRowState} {result used payload : ssa.ValId} {origin : opt.fold.Origin}
    {prefixLength : Nat}
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (entry : PeepholeRowEntry run row start)
    (visited : PeepholeRow input.literals.deref fi block.instrs 0#usize start column current)
    (defines : result ∈ verifierDestinations instruction)
    (recorded : linked.OriginInstruction row prefixLength used origin)
    (reads : OriginReadsRegister origin payload)
    (originalScope : ReferenceValueInScope linked.original used before.frame.point.pc)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (fits : run.updated.val_types.val.length ≤ 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32) :
    replacementId run.resolved payload = payload ∧ result ≠ payload ∧
    replacementId current.origins.subst.deref payload = payload := by
  let use : Licm.SourcePoint run.original :=
    ⟨row, block, rowAt, column, (List.getElem?_eq_some_iff.mp instructionAt).1.le⟩
  have atUse : ReferenceValueInScope linked.original used (use.pc run.replacement.referenceBase) := by
    change ReferenceValueInScope linked.original used (blockPc run.original run.replacement.referenceBase row.val + column)
    rwa [← pc]
  have entryTrace := entry
  obtain ⟨rank, _, _, _, _, _, atRank, _⟩ := entryTrace
  obtain ⟨rawFixed, fixed, available | fresh⟩ := recorded.payload_at_use (use := use) reads
    (List.mem_of_getElem? atRank) atUse verified codeFit rowsFit edgesFit fits tableFit
  · refine ⟨fixed, ?_, ?_⟩
    · intro same
      exact reference_destination_not_in_own_scope linked.original rowAt instructionAt defines verified codeFit
        (pc ▸ reference_history_path history) (same.symm ▸ available)
    · rw [lookup_deref]
      exact (entry.lookup_is_final_of_scope rowAt visited (List.getElem?_eq_some_iff.mp instructionAt).1.le
        linked.original rowsFit verified codeFit payload available).symm.trans rawFixed
  · have bound := Licm.verified_destination_bounds verified codeFit
      (List.mem_of_getElem? rowAt) (List.mem_of_getElem? instructionAt) result defines
    exact ⟨fixed, (fun same => Nat.not_lt_of_ge fresh (same ▸ bound)), entry.fresh_lookup rowAt visited
      (List.getElem?_eq_some_iff.mp instructionAt).1.le verified codeFit fresh⟩

/-- A reached definition's normal continuation has its source
instruction as the preceding point in the reference path. -/
private theorem reference_reaches_definition {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) {row column : Nat} {block : ssa.SsaBlock}
    (rowAt : f.blocks.val[row]? = some block) (inside : column < block.instrs.val.length)
    {pc : Nat} (path : Relation.ReflTransGen (CfgSuccessor code.cfg) base pc)
    (dominates : DominatesFrom (CfgSuccessor code.cfg) base (blockPc f base row + (column + 1)) pc) :
    Relation.ReflTransGen (CfgSuccessor code.cfg) base (blockPc f base row + column) := by
  let writer := blockPc f base row + (column + 1)
  have afterEntry : base < writer := instruction_continuation_after_base (List.getElem?_eq_some_iff.mp rowAt).1
  have forgetAvoidance {atPc : Nat} (avoids : PathAvoids (CfgSuccessor code.cfg) pc base atPc) :
      Relation.ReflTransGen (CfgSuccessor code.cfg) base atPc := by
    induction avoids with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail step.1
  have toWriter : Relation.ReflTransGen (CfgSuccessor code.cfg) base writer := by
    by_cases here : writer = pc
    · exact here.symm ▸ path
    · exact forgetAvoidance (strict_dominator_prefix here path dominates)
  have contained {atPc : Nat} (visited : Relation.ReflTransGen (CfgSuccessor code.cfg) base atPc) :
      code.cfg.contains atPc := by
    induction visited with
    | refl => exact ⟨Nat.le_refl _, code.closed.entry⟩
    | tail _ step ih => obtain ⟨_, edge⟩ := step; exact code.closed.successor ih edge
  generalize writerIs : writer = destination at toWriter
  cases toWriter with
  | refl => exact (Nat.ne_of_gt afterEntry writerIs).elim
  | tail previous final =>
    obtain ⟨writes, step⟩ := final
    rw [← writerIs] at step
    have exactOpcode := code.instruction_predecessor rowAt inside (contained previous) step
    exact exactOpcode ▸ previous

/-- A retained origin cannot read its own output slot. The verifier and
actual reference path apply at the defining instruction, including loops. -/
theorem LinkedPeephole.OriginInstruction.distinct_payload
    {linked : LinkedPeephole run coordinates source target external}
    {row : U32} {prefixLength : Nat} {id payload : ssa.ValId} {origin : opt.fold.Origin}
    (recorded : linked.OriginInstruction row prefixLength id origin)
    (reads : OriginReadsRegister origin payload)
    (verified : ssa.verify.verify_code run.updated = ok 0#u8)
    (codeFit : instructionCount run.updated.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.updated = ok graph → graph.slist.val.length < 2 ^ 32)
    {state : State World} {process : Process World} {args : List FullVal}
    (history : ReferenceRun linked.updated.cfg runtime target process args state.stack state)
    (available : ReferenceValueInScope linked.updated id state.frame.point.pc) :
    id ≠ replacementId run.resolved payload := by
  intro same
  obtain ⟨originRow, block, column, opcode, rewritten, _, description, remap, rowAt, atInstruction, _⟩ := recorded
  have destination : id ∈ verifierDestinations opcode := by
    cases description <;> simp_all only [verifierDestinations, List.mem_cons, List.not_mem_nil, or_false]
  have operandRead : payload ∈ verifierInstructionUses opcode := by
    cases description <;> simp_all only [OriginReadsRegister, verifierInstructionUses, List.mem_cons,
      List.not_mem_nil, or_false]
  have defines : id ∈ verifierDestinations rewritten := by
    rwa [verifier_destinations_substitution remap]
  have readsOperand : replacementId run.resolved payload ∈ verifierInstructionUses rewritten := by
    rw [verifier_reads_substitution remap]
    exact List.mem_map_of_mem operandRead
  rw [← same] at readsOperand
  have original := ReferenceFunctionCode.verifier_use_in_scope linked.updated verified codeFit edgesFit rowAt atInstruction readsOperand
  obtain ⟨writer, wrote, dominates⟩ := available
  have site := ReferenceWriteSite.instruction (base := run.replacement.referenceBase) rowAt atInstruction defines
  rw [wrote.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit) site] at dominates
  have executed := reference_reaches_definition linked.updated rowAt (List.getElem?_eq_some_iff.mp atInstruction).1
    (reference_history_path history) dominates
  exact reference_destination_not_in_own_scope linked.updated rowAt atInstruction defines verified codeFit executed original

/-- Information shared by the erased round trips and projections. Both
the register reads and the surviving slots come from the actual scan. -/
theorem PairedPeephole.erased_registers
    {linked : LinkedPeephole run coordinates source target external}
    {before compared : State World} (paired : PairedPeephole linked runtime before compared)
    {process : Process World} {args : List FullVal}
    (history : ReferenceRun linked.original.cfg runtime source process args before.stack before)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {start current : PeepholeRowState} {dst src used payload : ssa.ValId} {origin : opt.fold.Origin}
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (entry : PeepholeRowEntry run row start)
    (visited : PeepholeRow input.literals.deref fi block.instrs 0#usize start column current)
    (inputRead : src ∈ verifierInstructionUses instruction)
    (defines : dst ∈ verifierDestinations instruction)
    (substituted : replacementId current.origins.subst.deref src = used)
    (recorded : linked.OriginInstruction row current.output.val.length used origin)
    (reads : OriginReadsRegister origin payload)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (targetVerified : ssa.verify.verify_code run.updated = ok 0#u8)
    (targetCodeFit : instructionCount run.updated.blocks.val < 2 ^ 32)
    (targetEdgesFit : ∀ graph, ssa.verify.build_segments run.updated = ok graph → graph.slist.val.length < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (targetReached : ProgramReachable runtime target compared) :
    (operand linked.original.entry.params.val src).read before.frame.regs =
        (operand linked.original.entry.params.val used).read compared.frame.regs ∧
    replacementId run.resolved payload = payload ∧ dst ≠ payload ∧
    replacementId current.origins.subst.deref payload = payload ∧ used ≠ replacementId run.resolved payload ∧
    ReferenceValueInScope linked.updated used compared.frame.point.pc ∧
    ∃ (process : Process World) (args : List FullVal),
      ReferenceRun linked.updated.cfg runtime target process args compared.stack compared := by
  obtain ⟨_, fields, _⟩ := Gvn.production_substitution_frame run.applied
  have typesFit : run.updated.val_types.val.length ≤ 2 ^ 32 := by
    rw [congrArg ssa.SsaFunction.val_types fields]
    exact tableFit
  obtain ⟨equalRead, originalScope, targetScope, targetProcess, targetArgs, targetHistory⟩ :=
    paired.register_origin_use history.functionRun.inModule rowAt instructionAt pc entry visited inputRead
      substituted recorded reads verified codeFit rowsFit edgesFit typesFit tableFit targetReached
  obtain ⟨fixed, different, lookup⟩ := recorded.erased_payload history rowAt instructionAt pc entry visited defines reads
    originalScope verified codeFit rowsFit edgesFit typesFit tableFit
  have distinct := recorded.distinct_payload reads targetVerified targetCodeFit targetEdgesFit targetHistory targetScope
  exact ⟨equalRead, fixed, different, lookup, distinct, targetScope, targetProcess, targetArgs, targetHistory⟩

end BeamcProofs.Opt.FullPassSound.Fold
