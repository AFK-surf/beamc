import BeamcProofs.Opt.FullPassSound.Licm.OrdinaryEdge
import BeamcProofs.Opt.FullPassSound.Licm.PrimitiveMatch

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open Spec FullMachine FullSsa Gvn

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external} {runtime : Runtime World}

def LinearCoordinates {old : State World}
    (active : RoundActivation linked runtime old) (writes : List Nat) : Prop :=
  active.start = selectedEntry linked →
    ∃ before after : SourcePoint round.source,
      before.pc linked.edit.referenceBase = old.frame.point.pc ∧
      after.pc linked.edit.referenceBase = old.frame.point.pc + 1 ∧
      linked.original.cfg.edge old.frame.point.pc (old.frame.point.pc + 1) writes ∧
      SourceTransfer linked.original.entry.params.val before after writes ∧
      candidateAt round.candidates.val before.row.val before.column = false ∧ before.row = after.row

/-- The shared successful shape of a retained primitive and a reductions
check is a same-row advance, possibly with paired register writes. -/
theorem RoundActivation.take_linear {insertion : LinkedInsertion linked}
    (conditions : RoundConditions insertion runtime)
    {old new : State World} {masks : List (Nat → Bool)}
    (active : RoundActivation linked runtime old)
    (callers : RoundCallers insertion runtime masks old.stack new.stack)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks old (withBudget new old.process.reds))
    (facts : active.registers insertion new.frame.regs)
    (empty : old.frame.handlers = []) (localPoint : ssaLocalPoint source old = true)
    (adjacent : roundLayout linked.edit round.candidates.val old.currentModule (old.frame.point.pc + 1) =
      new.frame.point.pc + 1)
    (process : Process World) (trace : Trace)
    {left right : RegFile} {writes : List Nat}
    (leftWrites : RegisterEffect old.frame.regs left writes)
    (rightWrites : RegisterEffect new.frame.regs right writes)
    (regs : RegistersAgree (insertion.maskAt active.start) left right)
    (steps : FullSsa.step runtime source old = .next trace (({old with process} : State World).advance.withRegs left))
    (sample : FullSsa.step runtime target (withBudget new old.process.reds) =
      .next trace (({new with process} : State World).advance.withRegs right))
    (coordinates : LinearCoordinates active writes) :
    RoundStep insertion runtime old new := by
  let oldAfter := ({old with process} : State World).advance.withRegs left
  let sampleAfter := ({new with process} : State World).advance.withRegs right
  have takes : ssaLocalStep runtime source old = .next trace oldAfter :=
    scopedStep_next.mpr ⟨steps, localPoint, rfl, rfl⟩
  have processSame : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks ({old with process} : State World) ({new with process} : State World) := same.withProcess process
  have after : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks oldAfter sampleAfter :=
    (processSame.advance adjacent).withRegs regs
  have budgeted : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks oldAfter (withBudget sampleAfter oldAfter.process.reds) := by
    rw [← congrArg Process.reds after.process, withBudget_same]
    exact after
  apply RoundStep.ordinary_next steps sample rfl
  apply active.advance_local conditions.checked conditions.instructionsFit (newAfter := sampleAfter) same facts callers empty takes rfl
    leftWrites rightWrites budgeted
  intro selected
  obtain ⟨before, after, current, next, edge, transfer, retained, row⟩ := coordinates selected
  exact ⟨before, after, current, next, edge, transfer, retained, fun inside => row.symm ▸ inside⟩

theorem RoundActivation.take_reductions {insertion : LinkedInsertion linked}
    (conditions : RoundConditions insertion runtime)
    {old new : State World} {masks : List (Nat → Bool)} {cost : Nat}
    (active : RoundActivation linked runtime old)
    (callers : RoundCallers insertion runtime masks old.stack new.stack)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks old (withBudget new old.process.reds))
    (facts : active.registers insertion new.frame.regs)
    (empty : old.frame.handlers = [])
    (atSource : (source.blocks old.currentModule)[old.frame.point.pc]? = some (.control (.checkReductions cost)))
    (atTarget : (target.blocks new.currentModule)[new.frame.point.pc]? = some (.control (.checkReductions cost)))
    (adjacent : roundLayout linked.edit round.candidates.val old.currentModule (old.frame.point.pc + 1) =
      new.frame.point.pc + 1)
    (coordinates : LinearCoordinates active []) :
    RoundStep insertion runtime old new := by
  have localPoint : ssaLocalPoint source old = true := by simp [ssaLocalPoint, atSource, ssaLocalBlock, Spec.FullSsa.Block.isLocal]
  obtain ⟨costTrace, charged⟩ := same.charge runtime cost
  apply active.take_linear conditions callers same facts empty localPoint adjacent (old.charge runtime cost).2.process
    (old.charge runtime cost).1 (RegisterEffect.nil _) (RegisterEffect.nil _) same.frame.registers
  · rw [FullSsa.step, atSource]
    rfl
  · change (match (target.blocks new.currentModule)[new.frame.point.pc]? with
      | none => (TracedStep.stuck : TracedStep (State World))
      | some b => exec runtime target (withBudget new old.process.reds) b) = _
    rw [atTarget]
    change TracedStep.next ((withBudget new old.process.reds).charge runtime cost).1
      ((withBudget new old.process.reds).charge runtime cost).2.advance = _
    rw [costTrace]
    have process := charged.process
    simp only [State.charge] at process
    simp only [State.charge]
    rw [process]
    rfl
  · exact coordinates

end BeamcProofs.Opt.FullPassSound.Licm
