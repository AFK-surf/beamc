import BeamcProofs.Opt.FullPassSound.Licm.LoopEntry
import BeamcProofs.Opt.FullPassSound.Licm.LinkedRetained
import BeamcProofs.Opt.FullPassSound.Licm.RegisterFlow

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcProofs.Ssa (cast_usize edgeOf vidx_ok)
open Spec FullMachine FullSsa
open Gvn
open Extracted.CoreToFullSsa (blockPc slot operand edge term)

structure ReusedPreheader {fi : Usize} {p q : ssa.SsaProgram} {fx fx' : opt.facts.Facts}
    (round : HoistRound fi p q fx fx') where
  original : ssa.SsaBlock
  predecessor : U32
  outside : alloc.vec.Vec U32
  onlyOutside : outside.val = [predecessor]
  scan : opt.licm.preheader_loop0 round.header round.body round.graph (alloc.vec.Vec.new _)
    0#usize = ok outside
  chosen : round.preheader = UScalar.cast .Usize predecessor
  atBlock : round.source.blocks.val[round.preheader.val]? = some original
  onlyJump : opt.licm.only_jump_to original round.header = ok true

theorem HoistRound.reused_details {fi : Usize} {p q : ssa.SsaProgram} {fx fx' : opt.facts.Facts}
    (round : HoistRound fi p q fx fx')
    (supported : ∀ row ∈ round.source.blocks.val, ReferenceTerm row.term)
    (reused : round.preheader.val < round.source.blocks.val.length) :
    Nonempty (ReusedPreheader round) := by
  obtain ⟨outside, scanned, prepared⟩ := round.preheader_origin
  cases prepared with
  | append evidence =>
    obtain ⟨created⟩ := evidence
    have sourceIs : created.source = round.source :=
      Result.ok_injective (created.sourceRead.symm.trans round.sourceRead)
    obtain ⟨shape⟩ := created.production_shape round.functionAt
      (fun row member => supported row (sourceIs ▸ member))
      (fun pred member => sourceIs.symm ▸ outside_predecessor_bounded round.built scanned member)
    have appended : round.preheader.val = round.source.blocks.val.length :=
      sourceIs ▸ shape.preheaderIndex
    exact (Nat.lt_irrefl _ (appended ▸ reused)).elim
  | reuse pred block fn singleton listed position found read direct same sameFacts =>
    have sourceIs : fn = round.source := Result.ok_injective (found.symm.trans round.sourceRead)
    subst fn
    have width : outside.val.length = 1 := by
      simpa only [alloc.vec.Vec.len_val, UScalar.ofNatCore_val_eq] using congrArg UScalar.val singleton
    have exactRow : outside.val = [pred] := by
      cases list : outside.val with
      | nil => simp [list] at width
      | cons head rest =>
        have sameHead : head = pred := by simpa only [list, List.getElem?_cons_zero, Option.some.injEq] using listed
        have emptyRest : rest = [] := by simpa [list] using width
        simp [sameHead, emptyRest]
    obtain ⟨inside, atRow⟩ := vidx_ok _ _ _ read
    exact ⟨⟨block, pred, outside, exactRow, scanned, position,
      List.getElem?_eq_some_iff.mpr ⟨inside, atRow.symm⟩, direct⟩⟩

theorem ReusedPreheader.crossing_is_jump {fi : Usize} {p q : ssa.SsaProgram}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    (reused : ReusedPreheader round)
    (fits : round.source.blocks.val.length < 2 ^ 32)
    (orderFits : round.graph.rpo.val.length < 2 ^ 32)
    {before after : SourcePoint round.source} {entry : List ssa.ValId} {writes : List Nat}
    (transfer : SourceTransfer entry before after writes)
    (reachable : Extracted.Reaches round.graph.succs before.row.val)
    (header : after.row.val = round.header.val)
    (outside : bmem round.body before.row.val = false)
    (inside : bmem round.body after.row.val = true) :
    before.row.val = round.preheader.val ∧ before.block = reused.original ∧
      before.column = reused.original.instrs.val.length := by
  have edge : CoreEdge before.block after.row := by
    rcases transfer.projects with same | connected
    · have both := inside
      rw [same, outside] at both
      cases both
    · exact connected
  have scanned := round.selected_incoming_edge fits orderFits reused.scan before.atRow
    (List.getElem?_eq_some_iff.mp after.atRow).1 edge reachable header outside
  have chosen := List.mem_singleton.mp (reused.onlyOutside ▸ scanned)
  have position : before.row.val = round.preheader.val := by
    rw [chosen, reused.chosen, cast_usize]
  have located := before.atRow
  rw [position] at located
  have sameBlock := Option.some.inj (located.symm.trans reused.atBlock)
  refine ⟨position, sameBlock, ?_⟩
  rcases transfer with ⟨same, _⟩ | ⟨_, _, op, found, failure, _⟩ | ⟨_, atTerm, _, _⟩
  · have both := inside
    rw [same, outside] at both
    cases both
  · have code := production_only_jump_to reused.onlyJump
    have actual : opt.ir.instr_side_exit op = ok (some after.row) := by
      have compiler : opt.ir.instr_side_exit op = ok (edgeOf op) := by cases op <;> rfl
      rw [compiler, failure]
    rw [sameBlock] at found
    have bad := code.2 _ _ _ found actual
    exact (bad (UScalar.eq_of_val_eq (by rw [cast_usize, header]))).elim
  · simpa only [sameBlock] using atTerm

theorem ReusedPreheader.source_jump {fi : Usize} {p q : ssa.SsaProgram}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    (reused : ReusedPreheader round)
    {program : Program} {base : Nat} (code : ReferenceFunctionCode program round.source base) :
    ∃ (header : U32) (destination : ssa.SsaBlock) (args : alloc.vec.Vec ssa.ValId) (exit : Edge),
      header.val = round.header.val ∧ round.source.blocks.val[header.val]? = some destination ∧
      reused.original.term = .Jump header args ∧
      (program.blocks round.source.mod_atom.val)[
        blockPc round.source base round.preheader.val + reused.original.instrs.val.length]? =
          some (.control (.condBr (.constant (.bool true)) exit exit)) ∧
      term round.source base code.entry.params.val code.resolve reused.original.term code.link =
        some (.condBr (.constant (.bool true)) exit exit) ∧
      exit.target = blockPc round.source base round.header.val := by
  obtain ⟨⟨header, args, jumps, atHeader⟩, _⟩ := production_only_jump_to reused.onlyJump
  obtain ⟨actual, read, lowered⟩ := code.terminator_at reused.atBlock
  have onJump : term round.source base code.entry.params.val code.resolve (.Jump header args) code.link =
      some actual := jumps ▸ lowered
  simp only [term] at onJump
  cases compiled : edge round.source base code.entry.params.val header args.val with
  | none =>
    rw [compiled] at onJump
    cases onJump
  | some exit =>
    rw [compiled] at onJump
    have same : .condBr (.constant (.bool true)) exit exit = actual := Option.some.inj onJump
    subst actual
    obtain ⟨destination, declared, _, address⟩ := reference_edge_exists compiled
    refine ⟨header, destination, args, exit, atHeader, declared, ?_, read, lowered, ?_⟩
    · exact jumps
    · simp only [address, atHeader]

theorem ReusedPreheader.bypassing_path {fi : Usize} {p q : ssa.SsaProgram}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    (reused : ReusedPreheader round)
    {program : Program} {base : Nat} (code : ReferenceFunctionCode program round.source base)
    (fits : round.source.blocks.val.length < 2 ^ 32) (orderFits : round.graph.rpo.val.length < 2 ^ 32)
    (nonempty : 0 < round.graph.succs.val.length)
    (blockFits : round.graph.succs.val.length ≤ opt.cfg.NONE.val)
    (path : Relation.ReflTransGen (CfgSuccessor code.cfg) base
      (blockPc round.source base round.preheader.val + reused.original.instrs.val.length))
    (writer : SourcePoint round.source) (inside : bmem round.body writer.row.val = true) :
    PathAvoids (CfgSuccessor code.cfg) (writer.pc base) base
      (blockPc round.source base round.preheader.val + reused.original.instrs.val.length) := by
  obtain ⟨header, row, _, exit, headerVal, atRow, _, jump, _, destination⟩ := reused.source_jump code
  let target : SourcePoint round.source := ⟨header, row, atRow, 0, Nat.zero_le _⟩
  have edge : CfgSuccessor code.cfg
      (blockPc round.source base round.preheader.val + reused.original.instrs.val.length) (target.pc base) := by
    refine ⟨exit.arguments.map Prod.fst, ?_⟩
    let pc := blockPc round.source base round.preheader.val + reused.original.instrs.val.length
    change (target.pc base, _) ∈ (match (program.blocks round.source.mod_atom.val)[pc]? with
      | none => []
      | some (.prim body) => primitiveSuccessors pc [] body
      | some (.control actual) => controlSuccessors pc [] actual
      | some (.ext body) => extSuccessors pc [] body)
    dsimp only [pc]
    rw [jump]
    have address : target.pc base = exit.target := by simp [target, SourcePoint.pc, headerVal, destination]
    simp [controlSuccessors, address]
  have bodyMember : bmem round.body target.row.val = true := by
    change bmem round.body header.val = true
    rw [headerVal]
    exact round.closedBody.headerMarked
  obtain ⟨entered⟩ := round.first_entrance code fits orderFits
    (round.entry_outside nonempty blockFits) (path.tail edge) bodyMember
  obtain ⟨atPreheader, _, column⟩ := reused.crossing_is_jump fits orderFits entered.transfer
    entered.sourceReachable entered.header entered.outside entered.inside
  have samePc : entered.before.pc base =
      blockPc round.source base round.preheader.val + reused.original.instrs.val.length := by
    simp only [SourcePoint.pc, atPreheader, column]
  exact samePc ▸ entered.bypass writer inside

/-- A reused preheader's actual jump reads no hoist destination. The
first path to that jump avoids the original definitions inside the loop. -/
theorem ReusedPreheader.jump_operand_unmoved {fi : Usize} {p q : ssa.SsaProgram}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    {source target : Program} {external : Exports}
    {linked : LinkedHoistRound round source target external} (reused : ReusedPreheader round)
    (insertion : LinkedInsertion linked)
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (instructionFits : instructionCount round.source.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments round.source = ok graph → graph.slist.val.length < 2 ^ 32)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32) (orderFits : round.graph.rpo.val.length < 2 ^ 32)
    (nonempty : 0 < round.graph.succs.val.length) (blockFits : round.graph.succs.val.length ≤ opt.cfg.NONE.val)
    (path : Relation.ReflTransGen (CfgSuccessor linked.original.cfg) linked.edit.referenceBase
      (blockPc round.source linked.edit.referenceBase round.preheader.val + reused.original.instrs.val.length))
    {actual : Term}
    (lowered : term round.source linked.edit.referenceBase linked.original.entry.params.val
      linked.original.resolve reused.original.term linked.original.link = some actual)
    {arg : Operand} (read : arg ∈ controlOperands actual) {physical : Nat}
    (observed : physical ∈ operandSlots arg) :
    physical ∉ insertion.bodies.flatMap PrimBlock.replacements := by
  intro moved
  have recognizes : ∀ slotNumber ∈ (controlOperands actual).flatMap operandSlots,
      ∃ id : ssa.ValId, slotNumber = slot linked.original.entry.params.val id := by
    intro slotNumber visible
    obtain ⟨id, _, readSlot⟩ := List.mem_map.mp (lowered_terminator_read_slots lowered visible)
    exact ⟨id, readSlot.symm⟩
  rcases operand_of_slot read recognizes with ⟨value, rfl⟩ | rfl | ⟨_, rfl⟩
  · have inScope := linked.original.terminator_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify checked) instructionFits edgesFit
      reused.atBlock lowered read
    obtain ⟨scopePc, scopeSite, available⟩ := inScope
    obtain ⟨body, listed, writes⟩ := List.mem_flatMap.mp moved
    obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp listed
    obtain ⟨pos, _, inside, _, ⟨chosen⟩⟩ := insertion.origin atIndex
    obtain ⟨writer, row, column, writerSite⟩ := chosen.writePoint
    have actualAt : physical = slot linked.original.entry.params.val value := by
      simpa [operand, operandSlots] using observed
    have writtenAt : physical = slot linked.original.entry.params.val chosen.id := by
      simpa only [chosen.replaced, chosen.slotAt, List.mem_singleton] using writes
    have sameId := Extracted.CoreToFullSsa.slot_injective _ (actualAt.symm.trans writtenAt)
    have samePc := scopeSite.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify checked) instructionFits)
      (sameId.symm ▸ writerSite)
    rw [samePc] at available
    have later : writer.pc linked.edit.referenceBase ≠ linked.edit.referenceBase := by
      unfold SourcePoint.pc
      rw [RowCompaction.blockPc_rowOffset]
      omega
    exact available.elim later
      (fun excludes => excludes (reused.bypassing_path linked.original rowsFit orderFits nonempty
        blockFits path writer (row.symm ▸ inside)))
  · simp [operandSlots] at observed
  · simp [operandSlots] at observed

/-- The original jump and the jump after the inserted prefix use the same
ordered bindings. Only the linked header address changes. -/
theorem ReusedPreheader.paired_jump {fi : Usize} {p q : ssa.SsaProgram}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    {source target : Program} {external : Exports}
    {linked : LinkedHoistRound round source target external} (reused : ReusedPreheader round)
    (insertion : LinkedInsertion linked) (rows : LinkedRetainedRows linked) :
    ∃ bindings : List (Nat × Operand),
      (source.blocks round.source.mod_atom.val)[blockPc round.source linked.edit.referenceBase
        round.preheader.val + reused.original.instrs.val.length]? =
          some (.control (.condBr (.constant (.bool true))
            ⟨blockPc round.source linked.edit.referenceBase round.header.val, bindings⟩
            ⟨blockPc round.source linked.edit.referenceBase round.header.val, bindings⟩)) ∧
      (target.blocks round.result.mod_atom.val)[insertion.start + insertion.bodies.length]? =
          some (.control (.condBr (.constant (.bool true))
            ⟨blockPc round.result linked.edit.referenceBase round.header.val, bindings⟩
            ⟨blockPc round.result linked.edit.referenceBase round.header.val, bindings⟩)) := by
  obtain ⟨header, originalHeader, args, oldJump, headerAt, atHeader, shape, sourceAt, oldLowered, endAt⟩ :=
    reused.source_jump linked.original
  obtain ⟨_, afterPrefix, _, targetRow, _, endOfPrefix⟩ := insertion.geometry
  obtain ⟨old, actual, row, atRow, sourceCode, targetCode, _, targetLowered⟩ :=
    rows.terminator reused.atBlock
  have same := Option.some.inj (atRow.symm.trans targetRow)
  subst row
  have oldWidth : originalHeader.params.val.length = args.val.length := by
    have lowered : term round.source linked.edit.referenceBase linked.original.entry.params.val
        linked.original.resolve (.Jump header args) linked.original.link =
          some (.condBr (.constant (.bool true)) oldJump oldJump) := shape ▸ oldLowered
    simp only [term] at lowered
    cases compiled : edge round.source linked.edit.referenceBase linked.original.entry.params.val header args.val with
    | none => rw [compiled] at lowered; cases lowered
    | some result =>
      obtain ⟨found, lookup, width, _⟩ := reference_edge_exists compiled
      have same := Option.some.inj (lookup.symm.trans atHeader)
      simpa only [same] using width
  have notAppended : round.preheader.val ≠ round.source.blocks.val.length :=
    Nat.ne_of_lt (List.getElem?_eq_some_iff.mp reused.atBlock).1
  have noRedirect : round.redirectFrom rows.outside.val round.preheader.val = id := by
    simp [HoistRound.redirectFrom, notAppended]
  obtain ⟨targetHeader, targetHeaderAt, targetParams, _, _⟩ :=
    rows.rows header.val originalHeader atHeader
  have loweredEdge := reference_edge_at (base := linked.edit.referenceBase)
    (entry := linked.original.entry.params.val) targetHeaderAt (by simpa only [targetParams] using oldWidth)
  have oldEdge := reference_edge_at (base := linked.edit.referenceBase)
    (entry := linked.original.entry.params.val) atHeader oldWidth
  let bindings := (originalHeader.params.val.map (slot linked.original.entry.params.val)).zip
    (args.val.map (operand linked.original.entry.params.val))
  have sourceTerm : term round.source linked.edit.referenceBase linked.original.entry.params.val
      linked.original.resolve (.Jump header args) linked.original.link =
      some (.condBr (.constant (.bool true))
        ⟨blockPc round.source linked.edit.referenceBase header.val, bindings⟩
        ⟨blockPc round.source linked.edit.referenceBase header.val, bindings⟩) := by
    simp only [term, oldEdge, bindings]
    rfl
  have loweredOld := oldLowered
  rw [shape, sourceTerm, headerAt] at loweredOld
  have oldEq := Option.some.inj loweredOld
  refine ⟨bindings, sourceAt.trans (congrArg (fun t => some (Block.control t)) oldEq.symm), ?_⟩
  rw [noRedirect, normal_exits_id, shape] at targetLowered
  have newTerm : term round.result linked.edit.referenceBase linked.original.entry.params.val
      (fun _ => none) (.Jump header args) linked.updated.link =
      some (.condBr (.constant (.bool true))
        ⟨blockPc round.result linked.edit.referenceBase header.val, bindings⟩
        ⟨blockPc round.result linked.edit.referenceBase header.val, bindings⟩) := by
    simp only [term, loweredEdge, targetParams, bindings]
    rfl
  rw [newTerm, headerAt] at targetLowered
  rw [endOfPrefix]
  exact targetCode.trans (congrArg (fun t => some (Block.control t)) (Option.some.inj targetLowered).symm)

end BeamcProofs.Opt.FullPassSound.Licm
