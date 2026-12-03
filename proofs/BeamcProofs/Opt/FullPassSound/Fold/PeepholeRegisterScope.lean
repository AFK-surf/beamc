import BeamcProofs.Opt.FullPassSound.Gvn.ScopedExecution
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceValues
import BeamcProofs.Opt.FullPassSound.Gvn.OperandLayout
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeAliasScan

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open Extracted.CoreToFullSsa (blockPc slot operand)

/-- A source register that becomes in scope along a reference CFG edge
must be defined at the destination of that edge. -/
theorem scope_before_or_written {program : Program} {f : ssa.SsaFunction} {base before after : Nat}
    {code : ReferenceFunctionCode program f base} {id : ssa.ValId} {writes : List Nat}
    (edge : code.cfg.edge before after writes)
    (valid : ReferenceValueInScope code id after) :
    ReferenceValueInScope code id before ∨ ReferenceWriteSite f base id after := by
  obtain ⟨definition, site, dominates⟩ := valid
  by_cases arrival : after = definition
  · exact .inr (arrival.symm ▸ site)
  left
  refine ⟨definition, site, ?_⟩
  rcases dominates with entered | forced
  · exact .inl entered
  · exact .inr (fun bypass => forced (bypass.tail ⟨⟨writes, edge⟩, arrival⟩))

/-- Agreement is indexed by the original SSA values that can be read at
this source PC. A representative may occupy one of the newly allocated
target registers. -/
def ScopedRegisterAgreement {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (representative : ssa.ValId → ssa.ValId)
    (pc : Nat) (source target : RegFile) : Prop :=
  ∀ id, ReferenceValueInScope code id pc →
    target (slot code.entry.params.val (representative id)) = source (slot code.entry.params.val id)

theorem ScopedRegisterAgreement.transfer {program : Program} {f : ssa.SsaFunction} {base before after : Nat}
    {code : ReferenceFunctionCode program f base} {representative : ssa.ValId → ssa.ValId}
    {s s' t t' : RegFile} {writes targetWrites : List Nat}
    (edge : code.cfg.edge before after writes)
    (old : ScopedRegisterAgreement code representative before s t)
    (sourceKept : ∀ reg, reg ∉ writes → s' reg = s reg)
    (targetKept : ∀ reg, reg ∉ targetWrites → t' reg = t reg)
    (updated : ∀ id, ReferenceValueInScope code id after →
      (ReferenceWriteSite f base id after ∨ slot code.entry.params.val id ∈ writes ∨
        slot code.entry.params.val (representative id) ∈ targetWrites) →
      t' (slot code.entry.params.val (representative id)) = s' (slot code.entry.params.val id)) :
    ScopedRegisterAgreement code representative after s' t' := by
  intro id valid
  rcases scope_before_or_written edge valid with earlier | defined
  · by_cases recorded : slot code.entry.params.val id ∈ writes
    · exact updated id valid (.inr (.inl recorded))
    by_cases moved : slot code.entry.params.val (representative id) ∈ targetWrites
    · exact updated id valid (.inr (.inr moved))
    rw [targetKept _ moved, sourceKept _ recorded]
    exact old id earlier
  · exact updated id valid (.inl defined)

theorem ScopedRegisterAgreement.read {program : Program} {f : ssa.SsaFunction} {base pc : Nat}
    {code : ReferenceFunctionCode program f base} {aliases : Slice ssa.ValId}
    {s t : RegFile} (agreement : ScopedRegisterAgreement code (replacementId aliases) pc s t)
    {id : ssa.ValId} (scope : ReferenceValueInScope code id pc) :
    (rewriteReferenceOperand code.entry.params.val aliases (operand code.entry.params.val id)).read t =
      (operand code.entry.params.val id).read s := by
  rw [rewrite_reference_operand]
  exact agreement id scope

/-- A scan-time alias may name a slot introduced by Peephole. If final
resolution identifies the same target register, it needs no source slot. -/
theorem ScopedRegisterAgreement.read_resolved_alias
    {program : Program} {f : ssa.SsaFunction} {base pc : Nat}
    {code : ReferenceFunctionCode program f base} {resolved snapshot : Slice ssa.ValId}
    {s t : RegFile} {id : ssa.ValId}
    (agreement : ScopedRegisterAgreement code (replacementId resolved) pc s t)
    (scope : ReferenceValueInScope code id pc)
    (resolvedAlias : replacementId resolved (replacementId snapshot id) = replacementId resolved id) :
    (selectedOperandRewrite code.entry.params.val resolved (some snapshot)
      (operand code.entry.params.val id)).read t = (operand code.entry.params.val id).read s := by
  change (rewriteReferenceOperand code.entry.params.val resolved
    (rewriteReferenceOperand code.entry.params.val snapshot (operand code.entry.params.val id))).read t = _
  rw [rewrite_reference_operand, rewrite_reference_operand, resolvedAlias]
  exact agreement id scope

/-- An intermediate substitution and its completed table select the same
target slot for each original operand. -/
def SnapshotResolves (resolved : Slice ssa.ValId) (snapshot : Option (Slice ssa.ValId)) : Prop :=
  ∀ aliases, snapshot = some aliases → ∀ id,
    replacementId resolved (replacementId aliases id) = replacementId resolved id

/-- Type preservation for the completed table also gives preservation
at an earlier operand substitution with the same final representatives. -/
theorem SnapshotResolves.preserves_types {snapshot resolved : Slice ssa.ValId} {f : ssa.SsaFunction}
    (resolves : SnapshotResolves resolved (some snapshot))
    (typed : ∀ id : ssa.ValId, f.val_types.val[id.val]? = f.val_types.val[(replacementId resolved id).val]?)
    {a b : ssa.ValId} (read : opt.ir.r a snapshot = .ok b) :
    f.val_types.val[a.val]? = f.val_types.val[b.val]? := by
  have replaced := production_operand_replacement read
  subst b
  rw [typed a, typed (replacementId snapshot a), resolves snapshot rfl a]

theorem snapshot_resolves_of_preserved_aliases {snapshot resolved : Slice ssa.ValId}
    (preserved : ∀ (id representative : ssa.ValId), snapshot.val[id.val]? = some representative →
      id ≠ representative → resolved.val[id.val]? = some representative)
    (fixed : ∀ (id representative : ssa.ValId), resolved.val[id.val]? = some representative →
      replacementId resolved representative = representative) :
    SnapshotResolves resolved (some snapshot) := by
  intro aliases equal id
  cases Option.some.inj equal
  unfold replacementId at *
  cases found : snapshot.val[id.val]? with
  | none => simp only [Option.getD_none]
  | some representative =>
    simp only [Option.getD_some]
    by_cases same : id = representative
    · rw [← same]
    · have retained := preserved id representative found same
      simpa only [retained, Option.getD_some] using fixed id representative retained

theorem PeepholeExecution.snapshot_resolves {input output fi initial final}
    (run : PeepholeExecution input output fi initial final) {snapshot : Slice ssa.ValId}
    (fits : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (within : run.rawSubstitution.val.length ≤ run.scanned.val_types.val.length)
    (fixed : ∀ (index : Nat) (id : ssa.ValId), run.rawSubstitution.val[index]? = some id →
      replacementId run.rawSubstitution.slice id = id)
    (preserved : ∀ (id representative : ssa.ValId), snapshot.val[id.val]? = some representative →
      id ≠ representative → run.rawSubstitution.val[id.val]? = some representative) :
    SnapshotResolves run.resolved (some snapshot) := by
  have old := snapshot_resolves_of_preserved_aliases (resolved := run.rawSubstitution.slice) preserved
    (fun id representative found => fixed id.val representative found)
  rw [run.resolved_of_fixed_aliases fits within fixed]
  intro aliases equal id
  simp only [run.completed_replacement fits within]
  exact old aliases equal id

theorem PeepholeBlockStage.snapshot_resolves {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {state : PeepholeBlockState}
    (actual : PeepholeBlockStage run state) (verified : ssa.verify.verify_code run.original = .ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (fits : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (within : run.rawSubstitution.val.length ≤ run.scanned.val_types.val.length)
    (fixed : ∀ (index : Nat) (representative : ssa.ValId), run.rawSubstitution.val[index]? = some representative →
      replacementId run.rawSubstitution.slice representative = representative) :
    SnapshotResolves run.resolved (some state.origins.subst.deref) :=
  run.snapshot_resolves fits within fixed (fun id representative found different =>
    actual.keeps_alias (id := id) (representative := representative) verified codeFit
      (by simpa only [BeamcProofs.Ssa.deref_val] using found) different)

private theorem ScopedRegisterAgreement.rewritten_operands
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {state : State World} {target : RegFile} {resolved : Slice ssa.ValId}
    {snapshot : Option (Slice ssa.ValId)} {operands : List Operand}
    (agreement : ScopedRegisterAgreement code (replacementId resolved) state.frame.point.pc
      state.frame.regs target)
    (scanned : SnapshotResolves resolved snapshot)
    (recognized : ∀ index ∈ operands.flatMap operandSlots,
      ∃ id : ssa.ValId, index = slot code.entry.params.val id)
    (scope : ∀ id : ssa.ValId, operand code.entry.params.val id ∈ operands →
      ReferenceValueInScope code id state.frame.point.pc)
    {arg : Operand} (member : arg ∈ operands) :
    (selectedOperandRewrite code.entry.params.val resolved snapshot arg).read target =
      arg.read state.frame.regs := by
  rcases operand_of_slot member recognized with ⟨id, rfl⟩ | rfl | ⟨v, rfl⟩
  · cases snapshot with
    | none => exact agreement.read (scope id member)
    | some aliases => exact agreement.read_resolved_alias (scope id member) (scanned aliases rfl id)
  · cases snapshot <;> rfl
  · cases snapshot <;> rfl

/-- Every retained operation reads the same original values under both
substitutions and the actual original verifier's dominance check. -/
theorem ScopedRegisterAgreement.instruction_reads
    {program : Program} {f : ssa.SsaFunction} {base row col : Nat}
    {code : ReferenceFunctionCode program f base} {state : State World} {target : RegFile} {resolved : Slice ssa.ValId}
    {snapshot : Option (Slice ssa.ValId)} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {lowered : Block}
    (agreement : ScopedRegisterAgreement code (replacementId resolved) state.frame.point.pc
      state.frame.regs target)
    (scanned : SnapshotResolves resolved snapshot)
    (verified : ssa.verify.verify_code f = .ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = .ok g → g.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block) (atInstruction : block.instrs.val[col]? = some instruction)
    (pc : state.frame.point.pc = blockPc f base row + col)
    (compiled : CoreToFullSsa.instr f base code.entry.params.val instruction code.link = some lowered)
    {arg : Operand} (member : arg ∈ Compaction.blockOperands lowered) :
    (selectedOperandRewrite code.entry.params.val resolved snapshot arg).read target =
      arg.read state.frame.regs := by
  refine agreement.rewritten_operands scanned ?_ ?_ member
  · intro index found
    rw [lowered_instruction_read_slots compiled] at found
    obtain ⟨id, _, same⟩ := List.mem_map.mp found
    exact ⟨id, same.symm⟩
  · intro id found
    rw [pc]
    exact code.instruction_reads_scope verified fits edgesFit atRow atInstruction compiled found

/-- The retained control operations also keep all reads, including the
original operands of the selected edge and its parallel argument copies. -/
theorem ScopedRegisterAgreement.terminator_reads
    {program : Program} {f : ssa.SsaFunction} {base row : Nat}
    {code : ReferenceFunctionCode program f base} {state : State World} {target : RegFile} {resolved : Slice ssa.ValId}
    {snapshot : Option (Slice ssa.ValId)} {block : ssa.SsaBlock} {lowered : Term}
    (agreement : ScopedRegisterAgreement code (replacementId resolved) state.frame.point.pc
      state.frame.regs target)
    (scanned : SnapshotResolves resolved snapshot)
    (verified : ssa.verify.verify_code f = .ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = .ok g → g.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (pc : state.frame.point.pc = blockPc f base row + block.instrs.val.length)
    (compiled : CoreToFullSsa.term f base code.entry.params.val code.resolve block.term code.link = some lowered)
    {arg : Operand} (member : arg ∈ controlOperands lowered) :
    (selectedOperandRewrite code.entry.params.val resolved snapshot arg).read target =
      arg.read state.frame.regs := by
  refine agreement.rewritten_operands scanned ?_ ?_ member
  · intro index found
    obtain ⟨id, _, same⟩ := List.mem_map.mp (lowered_terminator_read_slots compiled found)
    exact ⟨id, same.symm⟩
  · intro id found
    rw [pc]
    exact code.terminator_reads_scope verified fits edgesFit atRow compiled found

end BeamcProofs.Opt.FullPassSound.Fold
