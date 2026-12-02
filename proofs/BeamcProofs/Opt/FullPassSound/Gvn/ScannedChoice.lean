import BeamcProofs.Opt.FullPassSound.Gvn.ScopedSubstitution

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted.CoreToFullSsa (blockPc operand slot)
open BeamcProofs.Ssa (cast_usize)

/-- A number computed by the scan at a verified source location. The alias
table is the one consulted when this particular key was made. -/
structure ScannedKeySite {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (runtime : Runtime World)
    (row column : Std.U32) (key : opt.gvn.Key) (destination : ssa.ValId) where
  block : ssa.SsaBlock
  source : ssa.SsaInstr
  patched : ssa.SsaInstr
  aliases : Slice ssa.ValId
  atBlock : f.blocks.val[row.val]? = some block
  atSource : block.instrs.val[column.val]? = some source
  sound : ScopedAliases code runtime aliases
  rewritten : opt.ir.instr_subst_uses source aliases = ok patched
  numbered : opt.gvn.key_of f.val_types.deref patched = ok (some (key, destination))

variable {program : Program} {f : ssa.SsaFunction} {base : Nat}
variable {code : ReferenceFunctionCode program f base} {runtime : Runtime World}
variable {row column : Std.U32} {key : opt.gvn.Key} {destination : ssa.ValId}

private theorem ScannedKeySite.source_code
    (site : ScannedKeySite code runtime row column key destination) :
    ∃ body : PrimBlock,
      (program.blocks f.mod_atom.val)[blockPc f base row.val + column.val]? = some (.prim body) ∧
      Extracted.CoreToFullSsa.instr f base code.entry.params.val site.source code.link = some (.prim body) ∧
      body.op.valueNumberable = true ∧ body.replacements = [slot code.entry.params.val destination] ∧
      destination ∈ verifierDestinations site.source ∧
      ReadsVerifierOperands site.source code.entry.params.val body.args := by
  obtain ⟨actual, placed, lowered⟩ := code.instruction_at site.atBlock site.atSource
  have tag : (keyOperands site.source).map Prod.fst = some key.op :=
    (production_operand_substitution_frame site.rewritten).2.2.symm.trans
      (congrArg (Option.map Prod.fst) (production_key_components site.numbered).1)
  obtain ⟨body, recorded, rfl, numbered, writes, declaration, verified, reads⟩ :=
    lowered_keyed_result tag lowered
  have written := (production_operand_substitution_frame site.rewritten).2.1.symm.trans
    (production_key_destination site.numbered)
  have same : recorded = destination :=
    single_destination_injective _ _ (declaration.symm.trans written)
  subst recorded
  exact ⟨body, placed, lowered, numbered, writes, by simp [verified], reads⟩

private theorem ScannedKeySite.operand_scope
    (site : ScannedKeySite code runtime row column key destination)
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    {values : List Operand} (reads : ReadsVerifierOperands site.source code.entry.params.val values)
    {id : ssa.ValId} (member : operand code.entry.params.val id ∈ values) :
    ReferenceValueInScope code id (blockPc f base row.val + column.val) := by
  let r := UScalar.cast .Usize row
  let c := UScalar.cast .Usize column
  have rValue : r.val = row.val := cast_usize _
  have cValue : c.val = column.val := cast_usize _
  have atBlock : f.blocks.val[r.val]? = some site.block := by rw [rValue]; exact site.atBlock
  obtain ⟨rFits, blockAt⟩ := List.getElem?_eq_some_iff.mp atBlock
  have atInstruction : f.blocks.val[r.val].instrs.val[c.val]? = some site.source := by
    rw [blockAt, cValue]
    exact site.atSource
  obtain ⟨cFits, instructionAt⟩ := List.getElem?_eq_some_iff.mp atInstruction
  rw [← rValue, ← cValue]
  apply code.keyed_reads_in_scope accepted fits edgesFit r rFits c cFits ?_ member
  rwa [instructionAt]

/-- The cached representative replays a matched duplicate before the source
executes it, using the exact substitutions from both scan visits. -/
theorem ScannedKeySite.cached_match {firstRow firstColumn : Std.U32} {representative : ssa.ValId}
    {segments : opt.cfg.SegCfg}
    (duplicate : ScannedKeySite code runtime row column key destination)
    (retained : ScannedKeySite code runtime firstRow firstColumn key representative)
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (built : opt.cfg.build_seg f = ok segments)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (gvnEdgesFit : ∀ starts edges : alloc.vec.Vec Std.U32,
      opt.cfg.dom_intervals (UScalar.cast .Usize segments.total) starts.deref edges.deref =
        ok (segments.dom_pre, segments.dom_last) → edges.val.length < 2 ^ 32)
    (verifierEdgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (available : segments.available f (.Instr firstRow firstColumn) row column = ok true)
    {process : Process World} {args : List FullVal} {callers : List Continuation} {previous : State World}
    (before : ReferenceRun code.cfg runtime program process args callers previous)
    (atPrevious : previous.frame.point.pc = blockPc f base row.val + column.val) :
    ∃ body : PrimBlock,
      (program.blocks previous.currentModule)[previous.frame.point.pc]? = some (.prim body) ∧
      body.op.valueNumberable = true ∧ body.replacements = [slot code.entry.params.val destination] ∧
      Available runtime previous.currentModule previous.frame.regs
        (slot code.entry.params.val representative) body.op body.args := by
  obtain ⟨body, placed, lowered, numberable, writes, _, reads⟩ := duplicate.source_code
  obtain ⟨earlierBody, _, earlierCode, earlierNumbered, earlierWrites, earlierDef, earlierReads⟩ :=
    retained.source_code
  have inside := (List.getElem?_eq_some_iff.mp duplicate.atSource).1
  have retainedInside := (List.getElem?_eq_some_iff.mp retained.atSource).1
  have dominatesRead : DominatesFrom (CfgSuccessor code.cfg) base
      (blockPc f base firstRow.val + (firstColumn.val + 1)) (blockPc f base row.val + column.val) :=
    .inr (code.available_dominates_pc built fits gvnEdgesFit duplicate.atBlock inside available)
  have cached := code.cached_at_gvn_use accepted built fits gvnEdgesFit verifierEdgesFit
    retained.atBlock retained.atSource earlierCode earlierDef earlierWrites earlierNumbered earlierReads
    duplicate.atBlock inside available atPrevious before
  have scopeEarlier (id : ssa.ValId) (operandAt : operand code.entry.params.val id ∈ earlierBody.args) :
      ReferenceValueInScope code id previous.frame.point.pc := by
    rw [atPrevious]
    apply code.scope_through_continuation retained.atBlock retainedInside ?_ dominatesRead
    exact retained.operand_scope accepted fits verifierEdgesFit earlierReads operandAt
  have scopeHere (id : ssa.ValId) (operandAt : operand code.entry.params.val id ∈ body.args) :
      ReferenceValueInScope code id previous.frame.point.pc := by
    rw [atPrevious]
    exact duplicate.operand_scope accepted fits verifierEdgesFit reads operandAt
  have same := retained.sound.equal_scanned_keys duplicate.sound before earlierCode lowered
    retained.rewritten duplicate.rewritten retained.numbered duplicate.numbered scopeEarlier scopeHere
  have evaluated := cached.of_equal_evaluation earlierNumbered same
  have actual : (program.blocks previous.currentModule)[previous.frame.point.pc]? = some (.prim body) := by
    rw [before.functionRun.inModule, atPrevious]
    exact placed
  exact ⟨body, actual, numberable, writes, evaluated⟩

/-- The source write reached from a real scan match establishes the new
scoped alias. Both source instructions are compared using the exact keys
computed after the substitutions in force at their respective scan visits. -/
theorem ScannedKeySite.alias_of_match {firstRow firstColumn : Std.U32} {representative : ssa.ValId}
    {segments : opt.cfg.SegCfg}
    (duplicate : ScannedKeySite code runtime row column key destination)
    (retained : ScannedKeySite code runtime firstRow firstColumn key representative)
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (built : opt.cfg.build_seg f = ok segments)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (gvnEdgesFit : ∀ starts edges : alloc.vec.Vec Std.U32,
      opt.cfg.dom_intervals (UScalar.cast .Usize segments.total) starts.deref edges.deref =
        ok (segments.dom_pre, segments.dom_last) → edges.val.length < 2 ^ 32)
    (verifierEdgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (available : segments.available f (.Instr firstRow firstColumn) row column = ok true) :
    ReferenceValueAlias code runtime destination representative := by
  obtain ⟨_, _, _, _, _, defined, _⟩ := duplicate.source_code
  obtain ⟨_, _, _, _, _, earlierDef, _⟩ := retained.source_code
  have inside := (List.getElem?_eq_some_iff.mp duplicate.atSource).1
  have earlierSite := ReferenceWriteSite.instruction (base := base) retained.atBlock retained.atSource earlierDef
  have duplicateSite := ReferenceWriteSite.instruction (base := base) duplicate.atBlock duplicate.atSource defined
  have afterBase := instruction_continuation_after_base (base := base) (index := column.val)
    (List.getElem?_eq_some_iff.mp duplicate.atBlock).1
  have dominatesRead : DominatesFrom (CfgSuccessor code.cfg) base
      (blockPc f base firstRow.val + (firstColumn.val + 1)) (blockPc f base row.val + column.val) :=
    .inr (code.available_dominates_pc built fits gvnEdgesFit duplicate.atBlock inside available)
  have here : DominatesFrom (CfgSuccessor code.cfg) base
      (blockPc f base row.val + (column.val + 1)) (blockPc f base row.val + (column.val + 1)) := by
    refine .inr fun path => ?_
    have denies : ∀ pc, PathAvoids (CfgSuccessor code.cfg) (blockPc f base row.val + (column.val + 1)) base pc →
        pc = blockPc f base row.val + (column.val + 1) → False := by
      intro pc walk atWriter
      cases walk with
      | refl => exact (Nat.ne_of_lt afterBase) atWriter
      | tail _ edge => exact edge.2 atWriter
    exact denies _ path rfl
  obtain ⟨pc, isSite, dominatesWrite⟩ := code.scope_through_continuation duplicate.atBlock inside
    ⟨_, earlierSite, dominatesRead⟩ here
  have sameSite := isSite.unique (verified_unique_destinations accepted fits) earlierSite
  refine ReferenceValueAlias.of_write accepted fits duplicateSite earlierSite
    (Nat.ne_of_gt afterBase) (sameSite ▸ dominatesWrite) ?_
  intro process arguments callers state run located
  obtain ⟨previous, _, before, atPrevious, transfer⟩ :=
    ReferenceRun.at_instruction_continuation code duplicate.atBlock inside run located
  obtain ⟨_, actual, numbered, writes, evaluated⟩ :=
    duplicate.cached_match retained accepted built fits gvnEdgesFit verifierEdgesFit available before atPrevious
  obtain ⟨_, _, step⟩ := transfer.primitive actual
  exact evaluated.duplicate_write numbered actual writes step

end BeamcProofs.Opt.FullPassSound.Gvn
