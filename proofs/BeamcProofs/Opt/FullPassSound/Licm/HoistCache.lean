import BeamcProofs.Opt.FullPassSound.Gvn.StepAgreement
import BeamcProofs.Opt.FullPassSound.Licm.CandidateOperands
import BeamcProofs.Opt.FullPassSound.Licm.HoistRun
import BeamcProofs.Opt.FullPassSound.Licm.LinkedInsertion

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Gvn (instructionCount)
open Extracted.CoreToFullSsa (blockPc operand slot)

private theorem drop_write_origin {bodies : List PrimBlock} {index physical : Nat}
    (written : physical ∈ (bodies.drop index).flatMap PrimBlock.replacements) :
    ∃ i body, index ≤ i ∧ bodies[i]? = some body ∧ physical ∈ body.replacements := by
  obtain ⟨body, member, recorded⟩ := List.mem_flatMap.mp written
  obtain ⟨position, read⟩ := List.mem_iff_getElem?.mp member
  rw [List.getElem?_drop] at read
  exact ⟨index + position, body, by omega, read, recorded⟩

private theorem take_write_origin {bodies : List PrimBlock} {index physical : Nat}
    (written : physical ∈ (bodies.take index).flatMap PrimBlock.replacements) :
    ∃ i body, i < index ∧ bodies[i]? = some body ∧ physical ∈ body.replacements := by
  obtain ⟨body, member, recorded⟩ := List.mem_flatMap.mp written
  obtain ⟨position, read⟩ := List.mem_iff_getElem?.mp member
  have earlier := (List.getElem?_eq_some_iff.mp read).1.trans_le (List.length_take_le _ _)
  rw [List.getElem?_take_of_lt earlier] at read
  exact ⟨position, body, earlier, read, recorded⟩

private theorem untouched_suffix {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    {source target : Program} {external : Exports}
    {linked : LinkedHoistRound round source target external} (insertion : LinkedInsertion linked)
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    {index : Nat} {body : PrimBlock} {dst : Nat} (recorded : insertion.bodies[index]? = some body)
    (writes : body.replacements = [dst]) :
    dst ∉ (insertion.bodies.drop (index + 1)).flatMap PrimBlock.replacements := by
  intro appears
  obtain ⟨later, after, order, located, also⟩ := drop_write_origin appears
  have same := insertion.unique_slot checked fits recorded located (by simp [writes]) also
  omega

/-- Every hoist result is retained in the registers at the end of the
actual insertion sequence. -/
theorem LinkedInsertion.cached_result {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    {source target : Program} {external : Exports}
    {linked : LinkedHoistRound round source target external} (insertion : LinkedInsertion linked)
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    {runtime : Runtime World} {first finish : State World}
    (evaluated : InsertedEvaluations runtime insertion.bodies first finish)
    {index : Nat} {body : PrimBlock} (recorded : insertion.bodies[index]? = some body) :
    ∃ (early : State World) (dst : Nat) (args : List FullVal) (value : FullVal),
      early.currentModule = first.currentModule ∧
      body.replacements = [dst] ∧
      body.args.mapM (Operand.read early.frame.regs) = some args ∧
      body.op.eval runtime early.currentModule early.process args = .values [value] early.process [] ∧
      finish.frame.regs dst = some value := by
  obtain ⟨early, dst, args, value, modEq, writes, read, ran, _, _, result⟩ := evaluated index body recorded
  exact ⟨early, dst, args, value, modEq, writes, read, ran,
    result (untouched_suffix insertion checked fits recorded writes)⟩

private theorem candidate_body_read {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    {source target : Program} {external : Exports}
    {linked : LinkedHoistRound round source target external} (insertion : LinkedInsertion linked)
    {index : Nat} {position : U32 × U32}
    (located : round.candidates.val[index]? = some position) :
    ∃ body, insertion.bodies[index]? = some body ∧
      Nonempty (SelectedPrimitive round.source linked.edit.referenceBase linked.original.entry.params.val
        linked.original.link position body) := by
  have bounded : index < insertion.bodies.length := by
    rw [insertion.length]
    exact (List.getElem?_eq_some_iff.mp located).1
  let body := insertion.bodies[index]
  have read : insertion.bodies[index]? = some body := List.getElem?_eq_getElem bounded
  obtain ⟨same, found, _, _, witness⟩ := insertion.origin read
  have equal := Option.some.inj (found.symm.trans located)
  exact ⟨body, read, equal ▸ witness⟩

private theorem candidate_body_definition {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    {source target : Program} {external : Exports}
    {linked : LinkedHoistRound round source target external} (insertion : LinkedInsertion linked)
    {index : Nat} {position : U32 × U32} {id : ssa.ValId}
    (located : round.candidates.val[index]? = some position)
    (defined : DefinesAt round.source position id) :
    ∃ body, insertion.bodies[index]? = some body ∧ body.replacements =
      [slot linked.original.entry.params.val id] := by
  obtain ⟨body, read, ⟨chosen⟩⟩ := candidate_body_read insertion located
  obtain ⟨opcode, destinations, same, recorded, member⟩ := defined
  have concrete : instructionAt round.source position = some chosen.operation := by
    simp only [instructionAt, chosen.rowAt, Option.bind_some, chosen.operationAt]
  have eq := Option.some.inj (same.symm.trans concrete)
  subst opcode
  rw [Dce.production_destinations recorded, chosen.destination, List.mem_singleton] at member
  exact ⟨body, read, by rw [chosen.replaced, chosen.slotAt, member]⟩

/-- Source operands at an original moved instruction are precisely the
values observed when that instruction was executed in the preheader. -/
theorem LinkedInsertion.replay_reads {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    {source target : Program} {external : Exports}
    {linked : LinkedHoistRound round source target external} (insertion : LinkedInsertion linked)
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    {runtime : Runtime World} {first finish initial current compared : State World}
    (evaluated : InsertedEvaluations runtime insertion.bodies first finish)
    (within : Relation.ReflTransGen (LoopTransfer linked.original runtime round.body) initial current)
    (initialValues : ∀ id : ssa.ValId, id.val < round.source.val_types.val.length →
      slot linked.original.entry.params.val id ∉
        insertion.bodies.flatMap PrimBlock.replacements →
      initial.frame.regs (slot linked.original.entry.params.val id) =
        first.frame.regs (slot linked.original.entry.params.val id))
    (kept : ∀ physical ∈ insertion.bodies.flatMap PrimBlock.replacements,
      compared.frame.regs physical = finish.frame.regs physical)
    {index : Nat} {body : PrimBlock} (bodyAt : insertion.bodies[index]? = some body)
    (reads : ∀ arg ∈ body.args, Operand.read current.frame.regs arg = Operand.read compared.frame.regs arg) :
    ∃ (early : State World) (dst : Nat) (args : List FullVal) (value : FullVal),
      early.currentModule = first.currentModule ∧
      body.replacements = [dst] ∧
      body.args.mapM (Operand.read early.frame.regs) = some args ∧
      body.op.eval runtime early.currentModule early.process args = .values [value] early.process [] ∧
      compared.frame.regs dst = some value ∧
      body.args.mapM (Operand.read current.frame.regs) = body.args.mapM (Operand.read early.frame.regs) := by
  obtain ⟨position, selected, _, _, ⟨opcode⟩⟩ := insertion.origin bodyAt
  obtain ⟨early, dst, args, value, sameModule, writes, earlyRead, eval, before, after, cached⟩ :=
    evaluated index body bodyAt
  have result := cached (untouched_suffix insertion checked fits bodyAt writes)
  have preserved := kept dst (List.mem_flatMap.mpr ⟨body, List.mem_of_getElem? bodyAt, by simp [writes]⟩)
  refine ⟨early, dst, args, value, sameModule, writes, earlyRead, eval, preserved.trans result, ?_⟩
  suffices agreement : (body.args.map id).mapM (Operand.read current.frame.regs) =
      body.args.mapM (Operand.read early.frame.regs) by simpa using agreement
  apply Gvn.mapM_read_agreement
  intro arg member
  change Operand.read current.frame.regs arg = Operand.read early.frame.regs arg
  rcases round.reference_operand_origin checked fits rowsFit selected opcode.rowAt opcode.operationAt
      opcode.lowered member with ⟨constVal, rfl⟩ | rfl | ⟨id, rfl, prior | exterior⟩
  · rfl
  · rfl
  · obtain ⟨coord, candidate, definition⟩ := prior
    obtain ⟨i, atI⟩ := List.mem_iff_getElem?.mp candidate
    have earlier := (List.getElem?_eq_some_iff.mp atI).1.trans_le (List.length_take_le _ _)
    rw [List.getElem?_take_of_lt earlier] at atI
    obtain ⟨previous, located, replaces⟩ := candidate_body_definition insertion atI definition
    have previousWrites : slot linked.original.entry.params.val id ∈ previous.replacements :=
      by simp [replaces]
    have inList : slot linked.original.entry.params.val id ∈ insertion.bodies.flatMap PrimBlock.replacements :=
      List.mem_flatMap.mpr ⟨previous, List.mem_of_getElem? located, previousWrites⟩
    rw [reads _ member]
    change compared.frame.regs (slot linked.original.entry.params.val id) =
      early.frame.regs (slot linked.original.entry.params.val id)
    rw [kept _ inList]
    apply after
    intro appears
    obtain ⟨j, later, withinDrop, laterAt, otherWrites⟩ := drop_write_origin appears
    have same := insertion.unique_slot checked fits located laterAt previousWrites otherWrites
    omega
  · obtain ⟨point, outside, writer⟩ := exterior
    have untouched : slot linked.original.entry.params.val id ∉
        insertion.bodies.flatMap PrimBlock.replacements := by
      intro seen
      obtain ⟨candidate, listed, written⟩ := List.mem_flatMap.mp seen
      obtain ⟨i, candidateAt⟩ := List.mem_iff_getElem?.mp listed
      obtain ⟨coordinate, _, inside, _, ⟨selectedOpcode⟩⟩ := insertion.origin candidateAt
      have equalSlot : slot linked.original.entry.params.val id = selectedOpcode.physical := by
        simpa only [selectedOpcode.replaced, List.mem_singleton] using written
      have equalId := Extracted.CoreToFullSsa.slot_injective _
        (equalSlot.trans selectedOpcode.slotAt)
      obtain ⟨writtenAt, row, _, known⟩ := selectedOpcode.writePoint
      have samePc := writer.unique (Gvn.verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify checked) fits) (equalId.symm ▸ known)
      have equality := SourcePoint.pc_injective samePc
      rw [equality, row, inside] at outside
      cases outside
    change current.frame.regs (slot linked.original.entry.params.val id) =
      early.frame.regs (slot linked.original.entry.params.val id)
    rw [outside_register_unchanged within checked fits writer outside, initialValues id (reference_write_id_bound writer checked fits) untouched, before]
    intro appears
    obtain ⟨i, prior, _, atPrior, writes⟩ := take_write_origin appears
    exact untouched (List.mem_flatMap.mpr ⟨prior, List.mem_of_getElem? atPrior, writes⟩)

theorem LinkedInsertion.replay_candidate_step {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    {source target : Program} {external : Exports}
    {linked : LinkedHoistRound round source target external} (insertion : LinkedInsertion linked)
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    {runtime : Runtime World} {first finish initial current compared : State World}
    (evaluated : InsertedEvaluations runtime insertion.bodies first finish)
    (within : Relation.ReflTransGen (LoopTransfer linked.original runtime round.body) initial current)
    (initialValues : ∀ id : ssa.ValId, id.val < round.source.val_types.val.length →
      slot linked.original.entry.params.val id ∉
        insertion.bodies.flatMap PrimBlock.replacements →
      initial.frame.regs (slot linked.original.entry.params.val id) =
        first.frame.regs (slot linked.original.entry.params.val id))
    (kept : ∀ physical ∈ insertion.bodies.flatMap PrimBlock.replacements,
      compared.frame.regs physical = finish.frame.regs physical)
    {index : Nat} {body : PrimBlock} {position : U32 × U32}
    (bodyAt : insertion.bodies[index]? = some body)
    (candidateAtIndex : round.candidates.val[index]? = some position)
    (currentModule : current.currentModule = round.source.mod_atom.val)
    (firstModule : first.currentModule = round.source.mod_atom.val)
    (currentPc : current.frame.point.pc =
      blockPc round.source linked.edit.referenceBase position.1.val + position.2.val)
    (reads : ∀ arg ∈ body.args, Operand.read current.frame.regs arg = Operand.read compared.frame.regs arg) :
    ∃ dst value, body.replacements = [dst] ∧ compared.frame.regs dst = some value ∧
      FullSsa.step runtime source current =
        .next [] (current.advance.withRegs (current.frame.regs.write dst value)) := by
  obtain ⟨actual, found, _, located, ⟨candidate⟩⟩ := insertion.origin bodyAt
  have same : actual = position := Option.some.inj (found.symm.trans candidateAtIndex)
  subst actual
  obtain ⟨early, dst, args, value, sameModule, writes, earlyRead, ran, cached, agreement⟩ :=
    insertion.replay_reads checked fits rowsFit evaluated within initialValues kept bodyAt reads
  have modEq : current.currentModule = early.currentModule :=
    currentModule.trans (sameModule.trans firstModule).symm
  have rerun : body.op.eval runtime current.currentModule current.process args =
      .values [value] current.process [] := by
    rw [modEq]
    exact replay_hoist_evaluation candidate.replayable ran
  refine ⟨dst, value, writes, cached, ?_⟩
  rw [FullSsa.step, currentModule, currentPc, located]
  change execPrim runtime current body = _
  simp only [execPrim, agreement.trans earlyRead, rerun, bindResults, writes]
  rfl

end BeamcProofs.Opt.FullPassSound.Licm
