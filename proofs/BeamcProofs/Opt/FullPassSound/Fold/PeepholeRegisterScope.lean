import BeamcProofs.Opt.FullPassSound.Gvn.ScopedExecution
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceValues
import BeamcProofs.Opt.FullPassSound.Gvn.OperandLayout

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

/-- The two actual substitution tables agree with a scoped target frame:
the scan-time alias changes the SSA name, and the final alias identifies
the register in that frame. -/
theorem ScopedRegisterAgreement.rewritten_read
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World}
    {initial : Process World} {args : List FullVal} {callers : List Continuation}
    {state : State World} {target : RegFile} {resolved : Slice ssa.ValId}
    {snapshot : Option (Slice ssa.ValId)} {id : ssa.ValId}
    (agreement : ScopedRegisterAgreement code (replacementId resolved) state.frame.point.pc
      state.frame.regs target)
    (history : ReferenceRun code.cfg runtime program initial args callers state)
    (scanned : ∀ aliases, snapshot = some aliases → ScopedAliases code runtime aliases)
    (scope : ReferenceValueInScope code id state.frame.point.pc) :
    (selectedOperandRewrite code.entry.params.val resolved snapshot
      (operand code.entry.params.val id)).read target =
      (operand code.entry.params.val id).read state.frame.regs := by
  cases snapshot with
  | none => exact agreement.read scope
  | some aliases =>
    have actual := (scanned aliases rfl).replacement id
    change (rewriteReferenceOperand code.entry.params.val resolved
      (rewriteReferenceOperand code.entry.params.val aliases (operand code.entry.params.val id))).read
      target = _
    rw [rewrite_reference_operand code.entry.params.val aliases id]
    exact (agreement.read (actual.2.inScope _ scope)).trans (actual.2.sameValue history scope).symm

private theorem ScopedRegisterAgreement.rewritten_operands
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World}
    {initial : Process World} {args : List FullVal} {callers : List Continuation}
    {state : State World} {target : RegFile} {resolved : Slice ssa.ValId}
    {snapshot : Option (Slice ssa.ValId)} {operands : List Operand}
    (agreement : ScopedRegisterAgreement code (replacementId resolved) state.frame.point.pc
      state.frame.regs target)
    (history : ReferenceRun code.cfg runtime program initial args callers state)
    (scanned : ∀ aliases, snapshot = some aliases → ScopedAliases code runtime aliases)
    (recognized : ∀ index ∈ operands.flatMap operandSlots,
      ∃ id : ssa.ValId, index = slot code.entry.params.val id)
    (scope : ∀ id : ssa.ValId, operand code.entry.params.val id ∈ operands →
      ReferenceValueInScope code id state.frame.point.pc)
    {arg : Operand} (member : arg ∈ operands) :
    (selectedOperandRewrite code.entry.params.val resolved snapshot arg).read target =
      arg.read state.frame.regs := by
  rcases operand_of_slot member recognized with ⟨id, rfl⟩ | rfl | ⟨v, rfl⟩
  · exact agreement.rewritten_read history scanned (scope id member)
  · cases snapshot <;> rfl
  · cases snapshot <;> rfl

/-- Every retained operation reads the same original values under both
substitutions and the actual original verifier's dominance check. -/
theorem ScopedRegisterAgreement.instruction_reads
    {program : Program} {f : ssa.SsaFunction} {base row col : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World}
    {initial : Process World} {args : List FullVal} {callers : List Continuation}
    {state : State World} {target : RegFile} {resolved : Slice ssa.ValId}
    {snapshot : Option (Slice ssa.ValId)} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {lowered : Block}
    (agreement : ScopedRegisterAgreement code (replacementId resolved) state.frame.point.pc
      state.frame.regs target)
    (history : ReferenceRun code.cfg runtime program initial args callers state)
    (scanned : ∀ aliases, snapshot = some aliases → ScopedAliases code runtime aliases)
    (verified : ssa.verify.verify_code f = .ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = .ok g → g.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block) (atInstruction : block.instrs.val[col]? = some instruction)
    (pc : state.frame.point.pc = blockPc f base row + col)
    (compiled : CoreToFullSsa.instr f base code.entry.params.val instruction code.link = some lowered)
    {arg : Operand} (member : arg ∈ Compaction.blockOperands lowered) :
    (selectedOperandRewrite code.entry.params.val resolved snapshot arg).read target =
      arg.read state.frame.regs := by
  refine agreement.rewritten_operands history scanned ?_ ?_ member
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
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World}
    {initial : Process World} {args : List FullVal} {callers : List Continuation}
    {state : State World} {target : RegFile} {resolved : Slice ssa.ValId}
    {snapshot : Option (Slice ssa.ValId)} {block : ssa.SsaBlock} {lowered : Term}
    (agreement : ScopedRegisterAgreement code (replacementId resolved) state.frame.point.pc
      state.frame.regs target)
    (history : ReferenceRun code.cfg runtime program initial args callers state)
    (scanned : ∀ aliases, snapshot = some aliases → ScopedAliases code runtime aliases)
    (verified : ssa.verify.verify_code f = .ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = .ok g → g.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (pc : state.frame.point.pc = blockPc f base row + block.instrs.val.length)
    (compiled : CoreToFullSsa.term f base code.entry.params.val code.resolve block.term code.link = some lowered)
    {arg : Operand} (member : arg ∈ controlOperands lowered) :
    (selectedOperandRewrite code.entry.params.val resolved snapshot arg).read target =
      arg.read state.frame.regs := by
  refine agreement.rewritten_operands history scanned ?_ ?_ member
  · intro index found
    obtain ⟨id, _, same⟩ := List.mem_map.mp (lowered_terminator_read_slots compiled found)
    exact ⟨id, same.symm⟩
  · intro id found
    rw [pc]
    exact code.terminator_reads_scope verified fits edgesFit atRow compiled found

end BeamcProofs.Opt.FullPassSound.Fold
