import BeamcProofs.Opt.FullPassSound.Licm.EntryRegisters
import BeamcProofs.Opt.FullPassSound.Licm.CallFlow
import BeamcProofs.Opt.FullPassSound.Licm.ObservedExecution

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open Spec FullMachine FullSsa Gvn
open Extracted.CoreToFullSsa (blockPc)

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external} {runtime : Runtime World}

theorem withBudget_same (state : State World) : withBudget state state.process.reds = state := by
  cases state with
  | mk frame stack process => cases process; rfl

theorem withBudget_set (state : State World) (first second : Nat) :
    withBudget (withBudget state first) second = withBudget state second := rfl

theorem StateAgreement.restore_source_budget {layout : PcLayout} {mask : Nat → Bool}
    {masks : List (Nat → Bool)} {old new : State World}
    (same : StateAgreement layout mask masks (withBudget old 0) (withBudget new 0)) :
    StateAgreement layout mask masks old (withBudget new old.process.reds) := by
  refine ⟨same.frame, same.callers, ?_⟩
  have process := (stateAgreement_withBudget same old.process.reds).process
  rw [withBudget_set, withBudget_set, withBudget_same] at process
  exact process

theorem PairedRound.change_target_budget {insertion : LinkedInsertion linked}
    {old before after : State World}
    (pair : PairedRound insertion runtime old before)
    (fits : withBudget after 0 = withBudget before 0) :
    PairedRound insertion runtime old (withBudget after old.process.reds) := by
  have aligned := congrArg (fun state => withBudget state old.process.reds) fits
  obtain ⟨frame, masks, callers, same, facts⟩ := pair
  rw [withBudget_set, withBudget_set] at aligned
  have adjust : withBudget before old.process.reds = before := by
    have budgets := congrArg Process.reds same.process
    rw [← budgets, withBudget_same]
  exact aligned.symm ▸ adjust.symm ▸ ⟨frame, masks, callers, same, facts⟩

/-- Apply the register invariant to an ordinary local transfer. The only
excluded case is entering a loop that needs its preheader to run first. -/
theorem RoundActivation.advance_local {insertion : LinkedInsertion linked}
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    {old new oldAfter newAfter : State World} {masks : List (Nat → Bool)} {trace : Trace}
    {writes : List Nat} (activation : RoundActivation linked runtime old)
    (before : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt activation.start)
      masks old new)
    (facts : activation.registers insertion new.frame.regs)
    (callers : RoundCallers insertion runtime masks old.stack new.stack)
    (empty : old.frame.handlers = [])
    (steps : ssaLocalStep runtime source old = .next trace oldAfter)
    (sameStack : newAfter.stack = new.stack)
    (sourceWrites : RegisterEffect old.frame.regs oldAfter.frame.regs writes)
    (targetWrites : RegisterEffect new.frame.regs newAfter.frame.regs writes)
    (after : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt activation.start)
      masks oldAfter (withBudget newAfter oldAfter.process.reds))
    (coordinates : activation.start = selectedEntry linked →
      ∃ left right : SourcePoint round.source,
        left.pc linked.edit.referenceBase = old.frame.point.pc ∧
        right.pc linked.edit.referenceBase = oldAfter.frame.point.pc ∧
        linked.original.cfg.edge old.frame.point.pc oldAfter.frame.point.pc writes ∧
        SourceTransfer linked.original.entry.params.val left right writes ∧
        candidateAt round.candidates.val left.row.val left.column = false ∧
        (bmem round.body right.row.val = true → bmem round.body left.row.val = true)) :
    PairedRound insertion runtime oldAfter (withBudget newAfter oldAfter.process.reds) := by
  have stack := (scopedStep_next.mp steps).2.2.1
  obtain ⟨active, starts⟩ := activation.localStep empty steps
  refine ⟨active, masks, stack ▸ sameStack.symm ▸ callers, ?_, ?_⟩
  · rwa [starts]
  · intro selected
    have sameEntry := starts.symm.trans selected
    obtain ⟨_, _, run⟩ := activation.selected_run sameEntry
    have inside := run.functionRun.inFunction linked.original.closed
    obtain ⟨left, right, atLeft, atRight, edge, transfer, kept, carries⟩ := coordinates sameEntry
    apply RoundRegisters.retained checked fits atLeft atRight inside edge transfer
      (FunctionTransfer.step steps sourceWrites) kept carries (facts sameEntry) ?_ ?_ targetWrites
    · simpa only [LinkedInsertion.maskAt, sameEntry, ite_true] using before.frame.registers
    · simpa only [LinkedInsertion.maskAt, sameEntry, ite_true] using (show RegistersAgree (insertion.maskAt activation.start) oldAfter.frame.regs newAfter.frame.regs from
        after.frame.registers)

end BeamcProofs.Opt.FullPassSound.Licm
