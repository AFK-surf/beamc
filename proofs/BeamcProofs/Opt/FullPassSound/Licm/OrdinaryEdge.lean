import BeamcProofs.Opt.FullPassSound.Licm.RoundStep

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open Spec FullMachine FullSsa Gvn

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external} {runtime : Runtime World}

theorem actual_next_of_sample {core : ssa.SsaProgram}
    (lowered : Extracted.CoreToFullSsa.program (funIndex := none) core external = some target)
    {old new sampleAfter : State World} {trace : Trace}
    (sample : FullSsa.step runtime target (withBudget new old.process.reds) = .next trace sampleAfter) :
    ∃ actualTrace actual,
      FullSsa.step runtime target new = .next actualTrace actual ∧
      eraseInternalEvents trace = eraseInternalEvents actualTrace ∧
      withBudget actual 0 = withBudget sampleAfter 0 := by
  have normalized := observed_step_budget lowered runtime new old.process.reds
  unfold observedStep at normalized
  rw [sample] at normalized
  generalize exactStep : FullSsa.step runtime target new = actualResult at normalized
  cases actualResult with
  | next actualTrace actual =>
    obtain ⟨traces, equal⟩ := TracedStep.next.inj normalized
    exact ⟨actualTrace, actual, rfl, traces, equal.symm⟩
  | stuck | done | blocked => cases normalized

theorem RoundStep.ordinary_next {insertion : LinkedInsertion linked}
    {old new oldAfter sampleAfter : State World} {sourceTrace targetTrace : Trace}
    (sourceStep : FullSsa.step runtime source old = .next sourceTrace oldAfter)
    (sample : FullSsa.step runtime target (withBudget new old.process.reds) = .next targetTrace sampleAfter)
    (visible : eraseInternalEvents sourceTrace = eraseInternalEvents targetTrace)
    (pair : PairedRound insertion runtime oldAfter (withBudget sampleAfter oldAfter.process.reds)) :
    RoundStep insertion runtime old new := by
  obtain ⟨actualTrace, actual, step, sameTrace, sameControl⟩ := actual_next_of_sample linked.lowerTarget sample
  have aligned : withBudget actual 0 = withBudget (withBudget sampleAfter oldAfter.process.reds) 0 :=
    sameControl
  exact .next sourceStep step (visible.trans sameTrace) (.nil _) (Nat.zero_le _) rfl
    (pair.change_target_budget aligned)

theorem RoundStep.stuck_of_sample {insertion : LinkedInsertion linked}
    {old new : State World}
    (sourceStep : FullSsa.step runtime source old = .stuck)
    (sample : FullSsa.step runtime target (withBudget new old.process.reds) = .stuck) :
    RoundStep insertion runtime old new :=
  RoundStep.of_matched (by rw [sourceStep, sample]; exact .stuck)

/-- A retained normal edge and a retained primitive failure edge use the
same process update and write the same destination slots. -/
theorem RoundActivation.take_ordinary_edge {insertion : LinkedInsertion linked}
    (conditions : RoundConditions insertion runtime)
    {old new : State World} {masks : List (Nat → Bool)}
    (active : RoundActivation linked runtime old)
    (callers : RoundCallers insertion runtime masks old.stack new.stack)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks old (withBudget new old.process.reds))
    (facts : active.registers insertion new.frame.regs)
    (empty : old.frame.handlers = []) (localPoint : ssaLocalPoint source old = true)
    (trace : Trace) (process : Process World) (dest : Nat)
    (params : List Nat) (args : List Operand) (width : params.length = args.length)
    (reads : ∀ arg ∈ args, arg.read new.frame.regs = arg.read old.frame.regs)
    (stepSource : FullSsa.step runtime source old =
      (execEdge runtime {old with process} ⟨dest, params.zip args⟩).prepend trace)
    (stepTarget : FullSsa.step runtime target (withBudget new old.process.reds) =
      (execEdge runtime {new with process}
        ⟨roundLayout linked.edit round.candidates.val old.currentModule dest, params.zip args⟩).prepend trace)
    (coordinates : active.start = selectedEntry linked →
      ∃ left right : SourcePoint round.source,
        left.pc linked.edit.referenceBase = old.frame.point.pc ∧
        right.pc linked.edit.referenceBase = dest ∧
        linked.original.cfg.edge old.frame.point.pc dest params ∧
        SourceTransfer linked.original.entry.params.val left right params ∧
        candidateAt round.candidates.val left.row.val left.column = false ∧
        (bmem round.body right.row.val = true → bmem round.body left.row.val = true)) :
    RoundStep insertion runtime old new := by
  let sourceBase : State World := {old with process}
  let targetBase : State World := {new with process}
  have operands : ∀ arg ∈ args, arg.read targetBase.frame.regs = arg.read sourceBase.frame.regs := reads
  have rebase : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks sourceBase targetBase := same.withProcess process
  rcases corresponding_branch runtime (sourcePc := dest)
      (targetPc := roundLayout linked.edit round.candidates.val old.currentModule dest)
      width width operands with ⟨_, noSource, noTarget⟩ |
      ⟨values, oldTrace, newTrace, oldAfter, newAfter, oldRegs, newRegs, _, _, written, writtenTarget,
        runs, runsTarget, quiet, quietTarget, oldFrame, newFrame, oldStack, newStack, oldControl, newControl⟩
  · apply RoundStep.stuck_of_sample
    · rw [stepSource, show execEdge runtime {old with process} ⟨dest, params.zip args⟩ = .stuck from noSource]
      rfl
    · rw [stepTarget, show execEdge runtime {new with process} _ = .stuck from noTarget]
      rfl
  · have oldStep : FullSsa.step runtime source old = .next (trace ++ oldTrace) oldAfter := by
      rw [stepSource, show execEdge runtime {old with process} _ = _ from runs]
      rfl
    have sampled : FullSsa.step runtime target (withBudget new old.process.reds) =
        .next (trace ++ newTrace) newAfter := by
      rw [stepTarget, show execEdge runtime {new with process} _ = _ from runsTarget]
      rfl
    have srcRegs : oldAfter.frame.regs = oldRegs := congrArg Frame.regs oldFrame
    have tgtRegs : newAfter.frame.regs = newRegs := congrArg Frame.regs newFrame
    have destPc : oldAfter.frame.point.pc = dest := congrArg (fun frame : Frame => frame.point.pc) oldFrame
    have stableModule : old.currentModule = oldAfter.currentModule :=
      (congrArg (fun frame : Frame => frame.point.modAtom) oldFrame).symm
    have takes : ssaLocalStep runtime source old = .next (trace ++ oldTrace) oldAfter :=
      scopedStep_next.mpr ⟨oldStep, localPoint, oldStack.symm, stableModule⟩
    obtain ⟨computed, installs, regs⟩ := same.frame.registers.writeMany written
    change targetBase.frame.regs.writeMany params values = some computed at installs
    rw [writtenTarget] at installs
    obtain rfl := Option.some.inj installs
    have afterAgreement : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
        masks oldAfter (withBudget newAfter oldAfter.process.reds) := by
      apply StateAgreement.after_edge (stateAgreement_withBudget rebase 0) dest
      · simpa only [srcRegs] using oldControl
      · simpa only [tgtRegs, sourceBase, State.currentModule] using newControl
      · rwa [srcRegs, tgtRegs]
    have sourceWrite := RegisterEffect.writeMany written
    have targetWrite := RegisterEffect.writeMany writtenTarget
    rw [← srcRegs] at sourceWrite
    rw [← tgtRegs] at targetWrite
    apply RoundStep.ordinary_next oldStep sampled (by simp [eraseInternalEvents_append, quiet, quietTarget])
    apply active.advance_local conditions.checked conditions.instructionsFit same facts callers empty takes newStack
      sourceWrite targetWrite afterAgreement
    simpa only [destPc] using coordinates

end BeamcProofs.Opt.FullPassSound.Licm
