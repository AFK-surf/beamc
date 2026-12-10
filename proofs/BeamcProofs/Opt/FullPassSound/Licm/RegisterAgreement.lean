import BeamcProofs.Opt.FullPassSound.Gvn.ScopedExecution

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Gvn
open Extracted.CoreToFullSsa (blockPc operand slot)
open Compaction (blockOperands)

/-- A real verifier definition uses an ID in the original type table. -/
theorem reference_write_id_bound {f : ssa.SsaFunction} {base pc : Nat} {id : ssa.ValId}
    (written : ReferenceWriteSite f base id pc)
    (checked : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32) :
    id.val < f.val_types.val.length := by
  obtain ⟨row, column, block, definitions, atRow, atDefinitions, member, _⟩ := written
  obtain ⟨_, _, _, _, _, _, numbered, collected, _⟩ := BeamcProofs.Ssa.verify_dom_checks f checked
  have bounded := (Gvn.collect_defs_layout (Gvn.verifier_definition_nodes_fit numbered fits) collected).2
  apply bounded
  apply List.mem_flatMap.mpr
  refine ⟨block, List.mem_of_getElem? atRow, ?_⟩
  change id ∈ block.params.val ++ block.instrs.val.flatMap verifierDestinations
  change (block.params.val :: block.instrs.val.map verifierDestinations)[column]? = some definitions at atDefinitions
  cases column with
  | zero =>
    have equal : block.params.val = definitions := Option.some.inj atDefinitions
    exact List.mem_append_left _ (equal.symm ▸ member)
  | succ column =>
    simp only [List.getElem?_cons_succ, List.getElem?_map] at atDefinitions
    obtain ⟨opcode, atOpcode, equal⟩ := Option.map_eq_some_iff.mp atDefinitions
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨opcode, List.mem_of_getElem? atOpcode, equal.symm ▸ member⟩)

/-- A register written early may differ only at a point where the original
execution can reach the current PC without passing its defining continuation. -/
structure PendingWrites {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (pc : Nat) (old new : RegFile) : Prop where
  bypass : ∀ id : ssa.ValId, id.val < f.val_types.val.length →
    new (slot code.entry.params.val id) ≠ old (slot code.entry.params.val id) →
    ∃ writer, ReferenceWriteSite f base id writer ∧ writer ≠ base ∧
      PathAvoids (CfgSuccessor code.cfg) writer base pc

theorem PendingWrites.equal {program : Program} {f : ssa.SsaFunction} {base pc : Nat}
    {code : ReferenceFunctionCode program f base} {old new : RegFile} (agrees : old = new) :
    PendingWrites code pc old new := by
  subst new
  exact ⟨fun _ _ different => False.elim (different rfl)⟩

theorem PendingWrites.read {program : Program} {f : ssa.SsaFunction} {base pc : Nat}
    {code : ReferenceFunctionCode program f base} {old new : RegFile} {id : ssa.ValId}
    (pending : PendingWrites code pc old new)
    (checked : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (scope : ReferenceValueInScope code id pc) :
    (operand code.entry.params.val id).read new = (operand code.entry.params.val id).read old := by
  classical
  change new (slot code.entry.params.val id) = old (slot code.entry.params.val id)
  by_contra unequal
  obtain ⟨atScope, source, dominates⟩ := scope
  obtain ⟨writer, writes, later, path⟩ := pending.bypass id (reference_write_id_bound source checked fits) unequal
  have same := writes.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify checked) fits) source
  subst atScope
  exact dominates.elim later (fun excludes => excludes path)

theorem PendingWrites.step {program : Program} {f : ssa.SsaFunction} {base pc next : Nat}
    {code : ReferenceFunctionCode program f base} {old new old' new' : RegFile}
    {writes : List Nat} (pending : PendingWrites code pc old new)
    (edge : code.cfg.edge pc next writes)
    (sourceEffect : RegisterEffect old old' writes)
    (targetEffect : RegisterEffect new new' writes)
    (common : ∀ id : ssa.ValId, slot code.entry.params.val id ∈ writes →
      new' (slot code.entry.params.val id) = old' (slot code.entry.params.val id))
    (advances : ∀ id writer, ReferenceWriteSite f base id writer → writer = next →
      slot code.entry.params.val id ∈ writes) :
    PendingWrites code next old' new' := by
  refine ⟨fun id inTypes unequal => ?_⟩
  have untouched : slot code.entry.params.val id ∉ writes := fun written => unequal (common id written)
  rw [sourceEffect.unchanged _ untouched, targetEffect.unchanged _ untouched] at unequal
  obtain ⟨writer, writesAt, later, path⟩ := pending.bypass id inTypes unequal
  exact ⟨writer, writesAt, later,
    path.tail ⟨⟨writes, edge⟩, fun equal => untouched (advances id writer writesAt equal.symm)⟩⟩

theorem PendingWrites.instruction_read {program : Program} {f : ssa.SsaFunction}
    {base row column : Nat} {code : ReferenceFunctionCode program f base}
    {block : ssa.SsaBlock} {instruction : ssa.SsaInstr} {actual : Block} {old new : RegFile}
    (pending : PendingWrites code (blockPc f base row + column) old new)
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (rowAt : f.blocks.val[row]? = some block)
    (columnAt : block.instrs.val[column]? = some instruction)
    (lowered : Extracted.CoreToFullSsa.instr f base code.entry.params.val instruction code.link = some actual)
    {arg : Operand} (member : arg ∈ blockOperands actual) : arg.read new = arg.read old := by
  have recognize index (found : index ∈ (blockOperands actual).flatMap operandSlots) :
      ∃ id : ssa.ValId, index = slot code.entry.params.val id := by
    rw [lowered_instruction_read_slots lowered] at found
    obtain ⟨id, _, equal⟩ := List.mem_map.mp found
    exact ⟨id, equal.symm⟩
  rcases operand_of_slot member recognize with ⟨id, rfl⟩ | rfl | ⟨_, rfl⟩
  · exact pending.read accepted fits
      (code.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits edgesFit rowAt columnAt lowered member)
  · rfl
  · rfl

theorem PendingWrites.terminator_read {program : Program} {f : ssa.SsaFunction}
    {base row : Nat} {code : ReferenceFunctionCode program f base}
    {block : ssa.SsaBlock} {actual : Term} {old new : RegFile}
    (pending : PendingWrites code (blockPc f base row + block.instrs.val.length) old new)
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (rowAt : f.blocks.val[row]? = some block)
    (lowered : Extracted.CoreToFullSsa.term f base code.entry.params.val code.resolve block.term code.link =
      some actual)
    {arg : Operand} (member : arg ∈ controlOperands actual) : arg.read new = arg.read old := by
  have recognize index (found : index ∈ (controlOperands actual).flatMap operandSlots) :
      ∃ id : ssa.ValId, index = slot code.entry.params.val id := by
    obtain ⟨id, _, equal⟩ := List.mem_map.mp (lowered_terminator_read_slots lowered found)
    exact ⟨id, equal.symm⟩
  rcases operand_of_slot member recognize with ⟨id, rfl⟩ | rfl | ⟨_, rfl⟩
  · exact pending.read accepted fits
      (code.terminator_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits edgesFit rowAt lowered member)
  · rfl
  · rfl

end BeamcProofs.Opt.FullPassSound.Licm
