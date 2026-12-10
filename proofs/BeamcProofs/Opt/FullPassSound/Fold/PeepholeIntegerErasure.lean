import BeamcProofs.Opt.FullPassSound.Fold.PeepholeCanonical
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeIntegerRules
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeOriginHistory
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeRoundtripOrigins
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeValues

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final} {source target : Program}
  {external : Exports} {coordinates : PeepholeCoordinates run} {runtime : Runtime World}

/-- A real boxed origin determines both register reads in a target
activation that has executed its defining instruction. -/
theorem LinkedPeephole.OriginInstruction.box_values
    {linked : LinkedPeephole run coordinates source target external}
    {row : U32} {prefixLength : Nat} {dst raw : ssa.ValId} {state : State World}
    {process : Process World} {args : List FullVal}
    (recorded : linked.OriginInstruction row prefixLength dst (.Boxed raw))
    (verified : ssa.verify.verify_code run.updated = ok 0#u8)
    (fits : instructionCount run.updated.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.updated = ok graph → graph.slist.val.length < 2 ^ 32)
    (history : ReferenceRun linked.updated.cfg runtime target process args state.stack state)
    (available : ReferenceValueInScope linked.updated dst state.frame.point.pc)
    (distinct : dst ≠ replacementId run.resolved raw) :
    ∃ value : Int64, (operand linked.original.entry.params.val dst).read state.frame.regs = some (.int value.toInt) ∧
      (operand linked.original.entry.params.val (replacementId run.resolved raw)).read state.frame.regs =
        some (.i64 value) ∧
      ReferenceValueInScope linked.updated (replacementId run.resolved raw) state.frame.point.pc := by
  obtain ⟨originRow, block, column, opcode, rewritten, compiled, established, substitute,
    atRow, atInstruction, atCode, lowers, _, _⟩ := recorded
  cases established
  simp only [opt.ir.instr_subst_uses, BeamcProofs.Ssa.bind_eq_ok] at substitute
  obtain ⟨newRaw, replaced, substituted⟩ := substitute
  cases Result.ok_injective substituted
  rw [production_operand_replacement replaced] at atInstruction
  have scope := linked.updated.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits edgesFit atRow atInstruction
    (show CoreToFullSsa.instr run.updated run.replacement.referenceBase linked.updated.entry.params.val
      (.BoxI64 dst (replacementId run.resolved raw)) linked.updated.link = some (.prim
      ⟨.boxI64, [operand linked.updated.entry.params.val (replacementId run.resolved raw)],
        [slot linked.updated.entry.params.val dst], none⟩) from rfl)
    List.mem_cons_self
  obtain ⟨value, boxedRead, rawRead⟩ :=
    reference_integer_box_origin verified fits atRow atInstruction distinct history available scope
  obtain ⟨writer, written, dominates⟩ := available
  have site := ReferenceWriteSite.instruction (base := run.replacement.referenceBase) atRow atInstruction
    (show dst ∈ verifierDestinations (.BoxI64 dst (replacementId run.resolved raw)) from List.mem_cons_self)
  rw [written.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits) site] at dominates
  exact ⟨value, by simpa only [linked.entryParams] using boxedRead,
    by simpa only [linked.entryParams] using rawRead,
    linked.updated.scope_through_continuation atRow (List.getElem?_eq_some_iff.mp atInstruction).1 scope dominates⟩

/-- Recover the original boxed term of a recorded target unbox. The
same value is still present in the operand's final representative. -/
theorem LinkedPeephole.OriginInstruction.unbox_values
    {linked : LinkedPeephole run coordinates source target external}
    {row : U32} {prefixLength : Nat} {dst term : ssa.ValId} {state : State World}
    {process : Process World} {args : List FullVal}
    (recorded : linked.OriginInstruction row prefixLength dst (.Unboxed term))
    (verified : ssa.verify.verify_code run.updated = ok 0#u8)
    (fits : instructionCount run.updated.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.updated = ok graph → graph.slist.val.length < 2 ^ 32)
    (history : ReferenceRun linked.updated.cfg runtime target process args state.stack state)
    (available : ReferenceValueInScope linked.updated dst state.frame.point.pc)
    (distinct : dst ≠ replacementId run.resolved term) :
    ∃ value : Int64, (operand linked.original.entry.params.val dst).read state.frame.regs = some (.i64 value) ∧
      (operand linked.original.entry.params.val (replacementId run.resolved term)).read state.frame.regs =
        some (.int value.toInt) := by
  obtain ⟨originRow, block, column, opcode, rewritten, compiled, established, substitute,
    atRow, atInstruction, atCode, lowers, _, _⟩ := recorded
  cases established
  simp only [opt.ir.instr_subst_uses, BeamcProofs.Ssa.bind_eq_ok] at substitute
  obtain ⟨newTerm, replaced, substituted⟩ := substitute
  cases Result.ok_injective substituted
  rw [production_operand_replacement replaced] at atInstruction lowers
  rw [← linked.entryParams, ← linked.updatedLink] at lowers
  obtain ⟨exit, exitAt, decoded⟩ := Option.bind_eq_some_iff.mp lowers
  cases Option.some.inj decoded
  have scope := linked.updated.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits edgesFit atRow atInstruction lowers
    List.mem_cons_self
  have values := reference_integer_unbox_origin verified fits atRow atInstruction lowers distinct history available scope
  simpa only [linked.entryParams] using values

end BeamcProofs.Opt.FullPassSound.Fold
