import BeamcProofs.Opt.FullPassSound.Licm.OrdinaryEdge

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Gvn
open Extracted.CoreToFullSsa (slot blockPc)

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external} {runtime : Runtime World}

/-- A redirected branch, including a primitive side exit, matches the
source header entry after the appended row's actual quiet suffix. -/
theorem AppendedReference.take_redirected_edge {insertion : LinkedInsertion linked}
    (rows : LinkedRetainedRows linked) (details : AppendedReference insertion rows.outside.val)
    (conditions : RoundConditions insertion runtime)
    {old new : State World} {masks : List (Nat → Bool)}
    (active : RoundActivation linked runtime old)
    (selected : active.start = selectedEntry linked)
    (callers : RoundCallers insertion runtime masks old.stack new.stack)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks old (withBudget new old.process.reds))
    (reached : ProgramReachable runtime target new)
    (empty : old.frame.handlers = []) (localPoint : ssaLocalPoint source old = true)
    (trace : Trace) (process : Process World) (args : List Operand)
    (width : details.prepared.originalHeader.params.val.length = args.length)
    (reads : ∀ arg ∈ args, arg.read new.frame.regs = arg.read old.frame.regs)
    (stepSource : FullSsa.step runtime source old =
      (execEdge runtime {old with process} ⟨blockPc round.source linked.edit.referenceBase round.header.val,
        (details.prepared.originalHeader.params.val.map (slot linked.original.entry.params.val)).zip args⟩).prepend trace)
    (stepTarget : FullSsa.step runtime target (withBudget new old.process.reds) =
      (execEdge runtime {new with process} ⟨insertion.start,
        (details.prepared.fresh.val.map (slot linked.original.entry.params.val)).zip args⟩).prepend trace)
    {before after : SourcePoint round.source}
    (atBefore : before.pc linked.edit.referenceBase = old.frame.point.pc)
    (atAfter : after.pc linked.edit.referenceBase = blockPc round.source linked.edit.referenceBase round.header.val)
    (head : after.row.val = round.header.val) (entry : after.column = 0)
    (retained : candidateAt round.candidates.val before.row.val before.column = false)
    (edge : linked.original.cfg.edge old.frame.point.pc
      (blockPc round.source linked.edit.referenceBase round.header.val)
      (details.prepared.originalHeader.params.val.map (slot linked.original.entry.params.val)))
    (transfer : SourceTransfer linked.original.entry.params.val before after
      (details.prepared.originalHeader.params.val.map (slot linked.original.entry.params.val))) :
    RoundStep insertion runtime old new := by
  let sourceBase : State World := {old with process}
  let targetBase : State World := {new with process}
  let params := details.prepared.originalHeader.params.val.map (slot linked.original.entry.params.val)
  let fresh := details.prepared.fresh.val.map (slot linked.original.entry.params.val)
  let headPc := blockPc round.source linked.edit.referenceBase round.header.val
  have widthOld : params.length = args.length := by simpa only [params, List.length_map] using width
  have widthNew : fresh.length = args.length := by
    simpa only [fresh, List.length_map, details.prepared.slots.width] using width
  have operands : ∀ arg ∈ args, arg.read targetBase.frame.regs = arg.read sourceBase.frame.regs := reads
  rcases corresponding_branch runtime (sourcePc := headPc) (targetPc := insertion.start)
      widthOld widthNew operands with ⟨_, noSource, noTarget⟩ |
      ⟨values, oldTrace, newTrace, oldAfter, sampleAfter, oldRegs, newRegs, oldRead, _, written, writtenTarget,
        goes, goesTarget, quiet, quietTarget, sourceFrame, targetFrame, sourceStack, _, sourceControl, targetControl⟩
  · apply RoundStep.stuck_of_sample
    · rw [stepSource, show execEdge runtime {old with process} _ = .stuck from noSource]
      rfl
    · rw [stepTarget, show execEdge runtime {new with process} _ = .stuck from noTarget]
      rfl
  · have oldStep : FullSsa.step runtime source old = .next (trace ++ oldTrace) oldAfter := by
      rw [stepSource, show execEdge runtime {old with process} _ = _ from goes]
      rfl
    have sample : FullSsa.step runtime target (withBudget new old.process.reds) =
        .next (trace ++ newTrace) sampleAfter := by
      rw [stepTarget, show execEdge runtime {new with process} _ = _ from goesTarget]
      rfl
    have oldReg : oldAfter.frame.regs = oldRegs := congrArg Frame.regs sourceFrame
    have oldPc : oldAfter.frame.point.pc = headPc := congrArg (fun frame : Frame => frame.point.pc) sourceFrame
    have inModule : old.currentModule = oldAfter.currentModule :=
      (congrArg (fun f : Frame => f.point.modAtom) sourceFrame).symm
    have steps : ssaLocalStep runtime source old = .next (trace ++ oldTrace) oldAfter :=
      scopedStep_next.mpr ⟨oldStep, localPoint, sourceStack.symm, inModule⟩
    obtain ⟨observed, middle, actual, sameEvents, sameState⟩ :=
      actual_next_of_sample linked.lowerTarget sample
    have midReg := congrArg (fun state : State World => state.frame.regs) sameState
    change middle.frame.regs = sampleAfter.frame.regs at midReg
    have newReg : sampleAfter.frame.regs = newRegs := congrArg Frame.regs targetFrame
    rw [newReg] at midReg
    have notices : eraseInternalEvents (trace ++ oldTrace) = eraseInternalEvents observed := by
      rw [← sameEvents]
      simp [eraseInternalEvents_append, quiet, quietTarget]
    have freshUnique := (details.fresh_bounds conditions.checked conditions.instructionsFit conditions.typeFits).1
    have enoughValues := (List.mapM_eq_some_iff_forall₂.mp oldRead).length_eq
    obtain ⟨regs, installs, fetched, _⟩ := forwarded_arguments (regs := new.frame.regs)
      (widthNew.trans enoughValues) freshUnique
    change new.frame.regs.writeMany fresh values = some newRegs at writtenTarget
    rw [installs] at writtenTarget
    have freshRegs := Option.some.inj writtenTarget
    subst regs
    have initialControl : withBudget middle 0 = withBudget
        ((({new with process} : State World).withRegs middle.frame.regs).atPc insertion.start) 0 := by
      rw [midReg]
      exact sameState.trans targetControl
    have sourceInstalled : old.frame.regs.writeMany params values = some oldAfter.frame.regs := by
      rwa [oldReg]
    have targetInstalled : new.frame.regs.writeMany fresh values = some middle.frame.regs := by
      rwa [midReg]
    obtain ⟨finish, rest, suffix, erased, pair⟩ :=
      details.advance rows conditions.checked conditions.instructionsFit conditions.rowsFit conditions.orderFits
        conditions.graphNonempty conditions.graphFits conditions.typeFits active selected same callers empty steps
        atBefore (atAfter.trans oldPc.symm) head entry retained (oldPc.symm ▸ edge) transfer
        sourceInstalled targetInstalled (midReg.symm ▸ fetched) process
        (oldReg.symm ▸ sourceControl) initialControl (.next reached actual) conditions.quiet
    exact .next oldStep actual notices suffix (Nat.le_refl _) erased pair

end BeamcProofs.Opt.FullPassSound.Licm
