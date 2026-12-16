import BeamcProofs.Opt.FullPassSound.Licm.LoopTransition
import BeamcProofs.Opt.FullPassSound.Licm.Routes

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open Spec FullMachine FullSsa Gvn
open Extracted.CoreToFullSsa (slot operand blockPc)

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external} {runtime : Runtime World}

private theorem fresh_reads (ids : List ssa.ValId) (entry : List ssa.ValId) :
    ids.map (operand entry) = (ids.map (slot entry)).map (fun physical => .param (physical + 1)) := by
  simp [List.map_map, operand, Function.comp_def]

/-- A redirected target edge has already installed the same arguments in
the real appended row. Its remaining silent run installs the loop cache. -/
theorem AppendedReference.advance {insertion : LinkedInsertion linked} (rows : LinkedRetainedRows linked)
    (details : AppendedReference insertion rows.outside.val)
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    (orderFits : round.graph.rpo.val.length < 2 ^ 32)
    (nonempty : 0 < round.graph.succs.val.length)
    (graphFits : round.graph.succs.val.length ≤ opt.cfg.NONE.val)
    (typeFits : round.result.val_types.val.length ≤ 2 ^ 32)
    {old new oldAfter middle : State World} {masks : List (Nat → Bool)}
    {before after : SourcePoint round.source} {oldTrace : Trace} {values : List FullVal}
    (active : RoundActivation linked runtime old)
    (selected : active.start = selectedEntry linked)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks old new)
    (callers : RoundCallers insertion runtime masks old.stack new.stack)
    (empty : old.frame.handlers = [])
    (stepped : ssaLocalStep runtime source old = .next oldTrace oldAfter)
    (beforeAt : before.pc linked.edit.referenceBase = old.frame.point.pc)
    (afterAt : after.pc linked.edit.referenceBase = oldAfter.frame.point.pc)
    (row : after.row.val = round.header.val) (entry : after.column = 0)
    (retained : candidateAt round.candidates.val before.row.val before.column = false)
    (edge : linked.original.cfg.edge old.frame.point.pc oldAfter.frame.point.pc
      (details.prepared.originalHeader.params.val.map (slot linked.original.entry.params.val)))
    (transfer : SourceTransfer linked.original.entry.params.val before after
      (details.prepared.originalHeader.params.val.map (slot linked.original.entry.params.val)))
    (installed : old.frame.regs.writeMany
      (details.prepared.originalHeader.params.val.map (slot linked.original.entry.params.val)) values =
        some oldAfter.frame.regs)
    (redirected : new.frame.regs.writeMany (details.prepared.fresh.val.map (slot linked.original.entry.params.val))
      values = some middle.frame.regs)
    (fetched : (details.prepared.fresh.val.map (slot linked.original.entry.params.val)).mapM
      middle.frame.regs = some values)
    (process : Process World)
    (sourceControl : withBudget oldAfter 0 = withBudget
      ((({old with process} : State World).withRegs oldAfter.frame.regs).atPc
        (blockPc round.source linked.edit.referenceBase round.header.val)) 0)
    (middleControl : withBudget middle 0 = withBudget
      ((({new with process} : State World).withRegs middle.frame.regs).atPc insertion.start) 0)
    (reachable : ProgramReachable runtime target middle)
    (silent : SilentInsertion runtime target round.result.mod_atom.val insertion.start insertion.bodies) :
    ∃ finish trace,
      Segment (FullSsa.step runtime target) middle (insertion.bodies.length + 1) trace finish ∧
      eraseInternalEvents trace = [] ∧
      PairedRound insertion runtime oldAfter (withBudget finish oldAfter.process.reds) := by
  let params := details.prepared.originalHeader.params.val.map (slot linked.original.entry.params.val)
  let fresh := details.prepared.fresh.val.map (slot linked.original.entry.params.val)
  have width : params.length = fresh.length := by simp [params, fresh, details.prepared.slots.width]
  obtain ⟨_, disjoint, freshHigh⟩ := details.fresh_bounds checked fits typeFits
  obtain ⟨_, _, run⟩ := active.selected_run selected
  have moduleAt : old.currentModule = round.source.mod_atom.val := run.functionRun.inModule
  have targetModule : new.currentModule = round.result.mod_atom.val :=
    same.moduleAtom.trans (moduleAt.trans (congrArg UScalar.val linked.linkCode.moduleAtom).symm)
  have atStart := congrArg (fun state : State World => state.frame.point.pc) middleControl
  change middle.frame.point.pc = insertion.start at atStart
  have middleModule := congrArg (fun state : State World => state.currentModule) middleControl
  change middle.currentModule = new.currentModule at middleModule
  have middleResult : middle.currentModule = round.result.mod_atom.val := middleModule.trans targetModule
  have middleSource : middle.currentModule = round.source.mod_atom.val :=
    middleModule.trans (same.moduleAtom.trans moduleAt)
  have actual : ∀ i body, insertion.bodies[i]? = some body →
      (target.blocks middle.currentModule)[middle.frame.point.pc + i]? = some (.prim body) := by
    intro i body seen
    rw [middleResult, atStart]
    exact insertion.location seen
  have jumpCode : let jump : Edge := ⟨blockPc round.result linked.edit.referenceBase round.header.val,
      params.zip (fresh.map fun physical => .param (physical + 1))⟩
    (target.blocks middle.currentModule)[middle.frame.point.pc + insertion.bodies.length]? =
      some (.control (.condBr (.constant (.bool true)) jump jump)) := by
    dsimp only
    rw [middleResult, atStart]
    simpa only [fresh, params, fresh_reads] using details.jump
  obtain ⟨inserted, finish, trace, suffix, quiet, evaluated, preserves, committed, finalControl⟩ :=
    execute_forwarding_suffix runtime target insertion.bodies _ width fetched disjoint reachable actual
      (by rwa [middleResult, atStart]) jumpCode
  have middleEffect := RegisterEffect.writeMany redirected
  have agreement : RegistersAgree insertion.mask old.frame.regs new.frame.regs := by
    simpa only [LinkedInsertion.maskAt, selected, ite_true] using same.frame.registers
  have throughPrefix : RegistersAgree insertion.mask old.frame.regs inserted.frame.regs := by
    intro physical retained
    have kept := Bool.or_eq_false_iff.mp retained
    have notHoisted : physical ∉ insertion.bodies.flatMap PrimBlock.replacements := by
      intro moved
      have mark : (insertion.bodies.flatMap PrimBlock.replacements).contains physical = true := by simp [moved]
      rw [mark] at kept
      cases kept.1
    have notTemporary : physical ∉ fresh := by
      intro moved
      have high := freshHigh physical moved
      rw [decide_eq_true high] at kept
      cases kept.2
    rw [preserves physical notHoisted, middleEffect.unchanged physical notTemporary]
    exact agreement physical retained
  obtain ⟨result, resultWrite, agrees⟩ := throughPrefix.writeMany installed
  rw [committed] at resultWrite
  have sameRegs := Option.some.inj resultWrite
  subst result
  have mapped := rows.address details.prepared.headerAt (col := 0) (Nat.zero_le _)
  simp only [Nat.add_zero, retainedColumn, Compaction.position] at mapped
  have pairedEnd : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks oldAfter (withBudget finish oldAfter.process.reds) := by
    apply StateAgreement.after_edge (stateAgreement_withBudget (same.withProcess process) 0)
      (blockPc round.source linked.edit.referenceBase round.header.val) sourceControl
    · have sourceMod : ({old with process} : State World).currentModule = round.source.mod_atom.val := moduleAt
      rw [sourceMod, mapped, finalControl]
      have transported := congrArg (fun state : State World =>
        (state.withRegs finish.frame.regs).atPc (blockPc round.result linked.edit.referenceBase round.header.val))
        middleControl
      exact transported
    · simpa only [LinkedInsertion.maskAt, selected, ite_true] using agrees
  have sameStack := congrArg (fun state : State World => state.stack) (finalControl.trans
    (congrArg (fun state : State World =>
      (state.withRegs finish.frame.regs).atPc (blockPc round.result linked.edit.referenceBase round.header.val))
      middleControl))
  have codeContains := run.functionRun.inFunction linked.original.closed
  have atBefore : linked.original.cfg.contains (before.pc linked.edit.referenceBase) := beforeAt.symm ▸ codeContains
  have edgeAt : linked.original.cfg.edge (before.pc linked.edit.referenceBase) (after.pc linked.edit.referenceBase)
      params := by rwa [beforeAt, afterAt]
  refine ⟨finish, trace, suffix, quiet, ?_⟩
  apply active.finish_entrance rowsFit orderFits nonempty graphFits selected callers empty stepped
    sameStack afterAt row entry (row.symm ▸ round.closedBody.headerMarked) edge
    (RegisterEffect.writeMany installed) pairedEnd middleSource evaluated ?_ ?_
  · intro id bounded notHoisted
    have physical := slot_below_type_limit linked.original.entry.params.val bounded
    have untouched : slot linked.original.entry.params.val id ∉ fresh :=
      fun moved => Nat.not_lt_of_ge (freshHigh _ moved) physical
    rw [middleEffect.unchanged _ untouched]
    exact agreement _ (insertion.typed_slot_kept bounded notHoisted)
  · intro physical moved
    exact (RegisterEffect.writeMany committed).unchanged _ (fun written =>
      (insertion.retained_writes checked fits atBefore edgeAt transfer retained written).1 moved)

end BeamcProofs.Opt.FullPassSound.Licm
