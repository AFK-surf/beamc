import BeamcProofs.Opt.FullPassSound.Licm.ReadyPhase
import BeamcProofs.Opt.FullPassSound.Licm.CallCode

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Gvn

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external} {runtime : Runtime World}

/-- Nonlocal steps match the actual linked code in both the edited
function and every untouched function. -/
theorem RoundActivation.nonlocal_step {insertion : LinkedInsertion linked}
    (rows : LinkedRetainedRows linked) (conditions : RoundConditions insertion runtime)
    {old new : State World} {masks : List (Nat → Bool)} {term : Term}
    (active : RoundActivation linked runtime old)
    (callers : RoundCallers insertion runtime masks old.stack new.stack)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks old (withBudget new old.process.reds))
    (facts : active.registers insertion new.frame.regs)
    (retained : ¬ AtMovedInstruction active)
    (reached : ProgramReachable runtime source old)
    (read : (source.blocks old.currentModule)[old.frame.point.pc]? = some (.control term))
    (nonlocal : ssaLocalBlock (.control term) = false) :
    RoundStep insertion runtime old new := by
  apply RoundStep.of_matched
  suffices compiled :
      (target.blocks new.currentModule)[new.frame.point.pc]? =
        some (rewriteBlock (roundLayout linked.edit round.candidates.val old.currentModule) id (.control term)) ∧
      (∀ mode, controlCallMode term = some mode → mode ≠ .tail →
        roundLayout linked.edit round.candidates.val old.currentModule (old.frame.point.pc + 1) =
          new.frame.point.pc + 1) ∧
      (∀ arg ∈ Compaction.blockOperands (.control term), arg.read new.frame.regs = arg.read old.frame.regs) by
    exact active.match_nonlocal conditions.checked conditions.instructionsFit conditions.rowsFit
      conditions.graphNonempty conditions.graphFits conditions.externalEntries facts callers same
        (empty_reference_handlers linked.lowerSource reached) read nonlocal compiled.1 compiled.2.1 compiled.2.2
  by_cases selected : active.start = selectedEntry linked
  · obtain ⟨compiled, adjacent, operands⟩ :=
      active.selected_nonlocal_code rows conditions.checked conditions.instructionsFit conditions.rowsFit
        conditions.segmentsFit selected retained same facts read nonlocal
    exact ⟨compiled, adjacent, operands⟩
  · obtain ⟨body, located, position⟩ := active.location
    have equal := Option.some.inj (located.symm.trans read)
    subst body
    have atTarget := active.unchanged_code (linked.linked_closures conditions.instructionsFit conditions.rowsFit)
      selected position
    have targetPc := congrArg Point.pc same.point
    change new.frame.point.pc = roundLayout linked.edit round.candidates.val old.currentModule old.frame.point.pc
      at targetPc
    refine ⟨?_, ?_, ?_⟩
    · have moduleAt : new.currentModule = old.currentModule := same.moduleAtom
      rwa [moduleAt, targetPc]
    · intro mode modeAt keeps
      obtain ⟨writes, saved⟩ : ∃ writes, callDestinations mode = some writes := by
        cases mode with
        | tail => exact (keeps rfl).elim
        | keep dst => exact ⟨[dst], rfl⟩
        | keepMany dsts => exact ⟨dsts, rfl⟩
      rw [targetPc]
      exact active.unchanged_next selected (ReferenceInstructionAt.call_continuation_inside position modeAt saved)
    · intro arg _
      exact (same.frame.registers.read (operand := arg) (fun _ _ => by simp [LinkedInsertion.maskAt, selected])).symm

theorem RoundPhase.reused_step {insertion : LinkedInsertion linked}
    (rows : LinkedRetainedRows linked) (conditions : RoundConditions insertion runtime)
    {old first inserted : State World} {masks : List (Nat → Bool)}
    (active : RoundActivation linked runtime old) (selected : active.start = selectedEntry linked)
    (callers : RoundCallers insertion runtime masks old.stack first.stack)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks old (withBudget first old.process.reds))
    (facts : active.registers insertion first.frame.regs)
    (shape : ReusedPreheader round)
    (atTerm : old.frame.point.pc =
      Extracted.CoreToFullSsa.blockPc round.source linked.edit.referenceBase round.preheader.val +
        shape.original.instrs.val.length)
    (reached : ProgramReachable runtime source old)
    (evaluated : InsertedEvaluations runtime insertion.bodies first inserted)
    (preserves : ∀ physical, physical ∉ insertion.bodies.flatMap PrimBlock.replacements →
      inserted.frame.regs physical = first.frame.regs physical)
    (control : inserted = (first.withRegs inserted.frame.regs).atPc (insertion.start + insertion.bodies.length)) :
    RoundStep insertion runtime old inserted := by
  rcases shape.advance rows conditions.checked conditions.instructionsFit conditions.segmentsFit conditions.rowsFit
      conditions.orderFits conditions.graphNonempty conditions.graphFits active selected same callers facts
      (empty_reference_handlers linked.lowerSource reached).1 atTerm evaluated preserves control with
    ⟨left, right⟩ | ⟨_, _, _, _, left, right, oldQuiet, newQuiet, pair⟩
  · exact .stuck left right
  · exact .next left right (oldQuiet.trans newQuiet.symm) (.nil _) (Nat.zero_le _) rfl pair

end BeamcProofs.Opt.FullPassSound.Licm
