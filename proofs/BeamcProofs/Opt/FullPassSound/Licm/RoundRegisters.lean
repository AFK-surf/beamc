import BeamcProofs.Opt.FullPassSound.Licm.ReplayFlow

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open Spec FullMachine FullSsa
open Gvn (ReferenceWriteSite CfgSuccessor instructionCount RegistersAgree)
open Extracted.CoreToFullSsa (slot)

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external}

theorem slot_below_type_limit (entry : List ssa.ValId) {id : ssa.ValId} {count : Nat}
    (bounded : id.val < count) : slot entry id < entry.length + count := by
  unfold slot
  cases index : entry.idxOf? id with
  | none => exact Nat.add_lt_add_left bounded _
  | some index =>
    exact (List.idxOf?_eq_some_iff.mp ‹_›).1.trans_le (Nat.le_add_right _ _)

/-- Old typed slots and the ABI argument registers are compared except
for the productions' actual moved destinations. -/
def LinkedInsertion.mask (insertion : LinkedInsertion linked) (physical : Nat) : Bool :=
  (insertion.bodies.flatMap PrimBlock.replacements).contains physical ||
    decide (linked.original.entry.params.val.length + round.source.val_types.val.length ≤ physical)

theorem LinkedInsertion.typed_slot_kept (insertion : LinkedInsertion linked) {id : ssa.ValId}
    (bounded : id.val < round.source.val_types.val.length)
    (unmoved : slot linked.original.entry.params.val id ∉ insertion.bodies.flatMap PrimBlock.replacements) :
    insertion.mask (slot linked.original.entry.params.val id) = false := by
  simp [LinkedInsertion.mask, unmoved, Nat.not_le_of_gt (slot_below_type_limit _ bounded)]

theorem LinkedInsertion.retained_writes (insertion : LinkedInsertion linked)
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    {before after : SourcePoint round.source} {writes : List Nat}
    (inside : linked.original.cfg.contains (before.pc linked.edit.referenceBase))
    (edge : linked.original.cfg.edge (before.pc linked.edit.referenceBase) (after.pc linked.edit.referenceBase) writes)
    (transfer : SourceTransfer linked.original.entry.params.val before after writes)
    (retained : candidateAt round.candidates.val before.row.val before.column = false)
    {physical : Nat} (written : physical ∈ writes) :
    physical ∉ insertion.bodies.flatMap PrimBlock.replacements ∧ insertion.mask physical = false := by
  have unmoved : physical ∉ insertion.bodies.flatMap PrimBlock.replacements := by
    intro cached
    obtain ⟨body, member, slotMember⟩ := List.mem_flatMap.mp cached
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨position, listed, _, _, ⟨chosen⟩⟩ := insertion.origin found
    obtain ⟨writer, row, column, site⟩ := chosen.writePoint
    have physicalSlot : physical = slot linked.original.entry.params.val chosen.id := by
      simpa only [chosen.replaced, chosen.slotAt, List.mem_singleton] using slotMember
    have samePc := linked.original.write_only_at (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify checked) fits site inside edge (physicalSlot ▸ written)
    exact transfer.avoids_moved_writer retained (List.mem_of_getElem? listed) row column
      (SourcePoint.pc_injective samePc)
  obtain ⟨id, physicalSlot, site⟩ := linked.original.write_site inside edge written
  refine ⟨unmoved, ?_⟩
  rw [physicalSlot] at unmoved ⊢
  exact insertion.typed_slot_kept (reference_write_id_bound site checked fits) unmoved

/-- Register facts specific to the function edited in this round. A loop
cache is required exactly at original points currently inside the loop. -/
structure RoundRegisters (insertion : LinkedInsertion linked) (runtime : Runtime World)
    (sourceState : State World) (targetRegs : RegFile) : Prop where
  pending : PendingWrites linked.original sourceState.frame.point.pc sourceState.frame.regs targetRegs
  loop : ∀ point : SourcePoint round.source, point.pc linked.edit.referenceBase = sourceState.frame.point.pc →
    bmem round.body point.row.val = true → LoopCache insertion runtime sourceState targetRegs

/-- A synchronized ordinary transfer updates the agreement for the next
source instruction. A first entrance into the loop is handled separately. -/
theorem RoundRegisters.retained {insertion : LinkedInsertion linked} {runtime : Runtime World}
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    {prior following : State World} {old new : RegFile}
    {before after : SourcePoint round.source} {writes : List Nat}
    (fromPc : before.pc linked.edit.referenceBase = prior.frame.point.pc)
    (toPc : after.pc linked.edit.referenceBase = following.frame.point.pc)
    (contains : linked.original.cfg.contains prior.frame.point.pc)
    (edge : linked.original.cfg.edge prior.frame.point.pc following.frame.point.pc writes)
    (transfer : SourceTransfer linked.original.entry.params.val before after writes)
    (genuine : FunctionTransfer runtime source prior following writes)
    (retained : candidateAt round.candidates.val before.row.val before.column = false)
    (noEntrance : bmem round.body after.row.val = true → bmem round.body before.row.val = true)
    (facts : RoundRegisters insertion runtime prior old)
    (compared : RegistersAgree insertion.mask prior.frame.regs old)
    (installed : RegistersAgree insertion.mask following.frame.regs new)
    (writesTarget : RegisterEffect old new writes) :
    RoundRegisters insertion runtime following new := by
  have contained : linked.original.cfg.contains (before.pc linked.edit.referenceBase) := fromPc.symm ▸ contains
  have edgeAt : linked.original.cfg.edge (before.pc linked.edit.referenceBase)
      (after.pc linked.edit.referenceBase) writes := by rwa [fromPc, toPc]
  have writesKept := fun slot written => insertion.retained_writes checked fits
    contained edgeAt transfer retained (physical := slot) written
  refine ⟨?_, ?_⟩
  · rw [← toPc]
    apply insertion.pending_after_retained checked fits edgeAt transfer retained
      (fromPc.symm ▸ facts.pending) genuine.registers writesTarget ?_ ?_
    · intro id bounded unmoved
      exact (compared _ (insertion.typed_slot_kept bounded unmoved)).symm
    · intro physical written
      exact (installed _ (writesKept _ written).2).symm
  · intro point address inLoop
    have equal : point = after := SourcePoint.pc_injective (address.trans toPc.symm)
    subst point
    have follows : LoopTransfer linked.original runtime round.body prior following :=
      ⟨writes, after, contains, edge, genuine, toPc, inLoop⟩
    exact (facts.loop before fromPc (noEntrance inLoop)).transfer follows
      (fun physical cached => writesTarget.unchanged physical (fun written => (writesKept _ written).1 cached))

end BeamcProofs.Opt.FullPassSound.Licm
