import BeamcProofs.Opt.FullPassSound.Licm.LoopEntry
import BeamcProofs.Opt.FullPassSound.Licm.LinkedInsertion
import BeamcProofs.Opt.FullPassSound.Licm.RegisterAgreement

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open Spec FullMachine FullSsa
open Gvn (instructionCount ReferenceWriteSite CfgSuccessor)
open Extracted.CoreToFullSsa (blockPc slot)

private theorem selected_at {positions : List (U32 × U32)} {position : U32 × U32}
    (included : position ∈ positions) :
    candidateAt positions position.1.val position.2.val = true := by
  exact List.any_eq_true.mpr ⟨position, included, by simp⟩

/-- A retained source transfer cannot end at an old moved instruction's
successful write point. Both normal and failure branches enter at column zero. -/
theorem SourceTransfer.avoids_moved_writer {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {before after writer : SourcePoint f} {writes : List Nat}
    {positions : List (U32 × U32)} {position : U32 × U32}
    (transfer : SourceTransfer entry before after writes)
    (retained : candidateAt positions before.row.val before.column = false)
    (included : position ∈ positions)
    (row : writer.row = position.1) (column : writer.column = position.2.val + 1) :
    after ≠ writer := by
  intro same
  subst after
  rcases transfer with ⟨afterRow, afterCol, _⟩ | ⟨atEntry, _⟩ | ⟨atEntry, _⟩
  · have sameRow : before.row = position.1 := afterRow.symm.trans row
    have sameColumn : before.column = position.2.val := by omega
    rw [sameRow, sameColumn, selected_at included] at retained
    cases retained
  · omega
  · omega

/-- Register differences caused by the insertion are legitimate at the
header because an actual entry path bypasses their old write continuations. -/
theorem LinkedInsertion.pending_at_header {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    {source target : Program} {external : Exports}
    {linked : LinkedHoistRound round source target external} (insertion : LinkedInsertion linked)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    (orderFits : round.graph.rpo.val.length < 2 ^ 32)
    (nonempty : 0 < round.graph.succs.val.length)
    (fits : round.graph.succs.val.length ≤ opt.cfg.NONE.val)
    {point : SourcePoint round.source}
    (walked : Relation.ReflTransGen (CfgSuccessor linked.original.cfg) linked.edit.referenceBase
      (point.pc linked.edit.referenceBase))
    (inside : bmem round.body point.row.val = true)
    {old current : RegFile}
    (unchanged : ∀ id : ssa.ValId, id.val < round.source.val_types.val.length →
      slot linked.original.entry.params.val id ∉
      insertion.bodies.flatMap PrimBlock.replacements →
      current (slot linked.original.entry.params.val id) = old (slot linked.original.entry.params.val id)) :
    PendingWrites linked.original (blockPc round.source linked.edit.referenceBase round.header.val)
      old current := by
  classical
  refine ⟨fun id inTypes unequal => ?_⟩
  have moved : slot linked.original.entry.params.val id ∈ insertion.bodies.flatMap PrimBlock.replacements := by
    by_contra notMoved
    exact unequal (unchanged id inTypes notMoved)
  obtain ⟨body, present, recorded⟩ := List.mem_flatMap.mp moved
  obtain ⟨index, atBody⟩ := List.mem_iff_getElem?.mp present
  obtain ⟨position, _, writerInside, _, ⟨chosen⟩⟩ := insertion.origin atBody
  obtain ⟨writer, row, column, site⟩ := chosen.writePoint
  have sameSlot : slot linked.original.entry.params.val id = chosen.physical := by
    simpa only [chosen.replaced, List.mem_singleton] using recorded
  have sameId := Extracted.CoreToFullSsa.slot_injective _ (sameSlot.trans chosen.slotAt)
  have positive : 0 < writer.column := by omega
  have later : writer.pc linked.edit.referenceBase ≠ linked.edit.referenceBase := by
    unfold SourcePoint.pc
    rw [RowCompaction.blockPc_rowOffset]
    omega
  have path := round.header_bypass linked.original rowsFit orderFits (round.entry_outside nonempty fits)
    walked inside (writer := writer) (row.symm ▸ writerInside) positive
  exact ⟨writer.pc linked.edit.referenceBase, sameId.symm ▸ site, later, path⟩

/-- Retained transfers preserve the cached hoist values as soon as they
have been computed. The old verifier identifies their only write sites. -/
theorem LinkedInsertion.retained_preserves_cache {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    {source target : Program} {external : Exports}
    {linked : LinkedHoistRound round source target external} (insertion : LinkedInsertion linked)
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    {before after : SourcePoint round.source} {writes : List Nat}
    (inside : linked.original.cfg.contains (before.pc linked.edit.referenceBase))
    (edge : linked.original.cfg.edge (before.pc linked.edit.referenceBase)
      (after.pc linked.edit.referenceBase) writes)
    (transfer : SourceTransfer linked.original.entry.params.val before after writes)
    (retained : candidateAt round.candidates.val before.row.val before.column = false)
    {old new : RegFile} (effects : RegisterEffect old new writes) {physical : Nat}
    (cached : physical ∈ insertion.bodies.flatMap PrimBlock.replacements) :
    new physical = old physical := by
  obtain ⟨body, member, written⟩ := List.mem_flatMap.mp cached
  obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨position, atPosition, _, _, ⟨chosen⟩⟩ := insertion.origin found
  obtain ⟨writer, row, column, site⟩ := chosen.writePoint
  have physicalSlot : physical = slot linked.original.entry.params.val chosen.id := by
    simpa only [chosen.replaced, chosen.slotAt, List.mem_singleton] using written
  apply effects.unchanged
  intro changed
  rw [physicalSlot] at changed
  have samePc := linked.original.write_only_at (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify checked) fits site inside edge changed
  exact (transfer.avoids_moved_writer retained (List.mem_of_getElem? atPosition) row column)
    (SourcePoint.pc_injective samePc)

end BeamcProofs.Opt.FullPassSound.Licm
