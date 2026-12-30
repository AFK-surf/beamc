import BeamcProofs.Opt.FullPassSound.Licm.RoundStep
import BeamcProofs.Opt.FullPassSound.Licm.PrefixSimulation

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Gvn
open Extracted.CoreToFullSsa (blockPc)

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external} {runtime : Runtime World}

def AtReusedJump {old : State World} (active : RoundActivation linked runtime old) : Prop :=
  active.start = selectedEntry linked ∧
    ∃ reused : ReusedPreheader round, old.frame.point.pc =
      blockPc round.source linked.edit.referenceBase round.preheader.val + reused.original.instrs.val.length

/-- At a synchronized step the target either has its standard relocated
PC, or has completed the quiet prefix of the reused preheader. -/
inductive RoundPhase (insertion : LinkedInsertion linked) (runtime : Runtime World) :
    State World → State World → Prop where
  | ordinary {old new : State World} {masks : List (Nat → Bool)}
      (active : RoundActivation linked runtime old)
      (callers : RoundCallers insertion runtime masks old.stack new.stack)
      (same : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
        masks old (withBudget new old.process.reds))
      (facts : active.registers insertion new.frame.regs)
      (retained : ¬ AtMovedInstruction active) (ordinary : ¬ AtReusedJump active) :
      RoundPhase insertion runtime old new
  | reused {old first inserted : State World} {masks : List (Nat → Bool)}
      (active : RoundActivation linked runtime old) (selected : active.start = selectedEntry linked)
      (callers : RoundCallers insertion runtime masks old.stack first.stack)
      (same : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
        masks old (withBudget first old.process.reds))
      (facts : active.registers insertion first.frame.regs)
      (shape : ReusedPreheader round)
      (atTerm : old.frame.point.pc =
        blockPc round.source linked.edit.referenceBase round.preheader.val + shape.original.instrs.val.length)
      (evaluated : InsertedEvaluations runtime insertion.bodies first inserted)
      (preserves : ∀ physical, physical ∉ insertion.bodies.flatMap PrimBlock.replacements →
        inserted.frame.regs physical = first.frame.regs physical)
      (control : inserted = (first.withRegs inserted.frame.regs).atPc (insertion.start + insertion.bodies.length)) :
      RoundPhase insertion runtime old inserted

def ReadyRound (insertion : LinkedInsertion linked) (runtime : Runtime World)
    (new old : State World) : Prop :=
  ∃ actualSource actualTarget,
    old = withBudget actualSource 0 ∧ new = withBudget actualTarget 0 ∧
    ProgramReachable runtime source actualSource ∧ ProgramReachable runtime target actualTarget ∧
    RoundPhase insertion runtime actualSource actualTarget

private theorem ReusedPreheader.relocated_start {insertion : LinkedInsertion linked}
    (shape : ReusedPreheader round) (rows : LinkedRetainedRows linked) :
    roundLayout linked.edit round.candidates.val round.source.mod_atom.val
      (blockPc round.source linked.edit.referenceBase round.preheader.val + shape.original.instrs.val.length) =
        insertion.start := by
  obtain ⟨_, _, reused | created⟩ := round.prepared_shape (reference_term_supported linked.original)
  · obtain ⟨before, _, atOriginal, _, begin, _⟩ := insertion.geometry
    have atSource : round.source.blocks.val[round.preheader.val]? = some before :=
      reused.1 ▸ atOriginal
    have origin : before = shape.original := Option.some.inj (atSource.symm.trans shape.atBlock)
    rw [rows.address shape.atBlock (Nat.le_refl _), begin, origin]
  · obtain ⟨created⟩ := created
    have inside := (List.getElem?_eq_some_iff.mp shape.atBlock).1
    rw [created.preheaderIndex] at inside
    exact (Nat.lt_irrefl _ inside).elim

/-- Prepare the next synchronized step. In the reused case the bounded
prefix is run directly from a reachable target state. -/
theorem ready_after_prefix {insertion : LinkedInsertion linked}
    (rows : LinkedRetainedRows linked) (conditions : RoundConditions insertion runtime)
    {old new : State World} {masks : List (Nat → Bool)}
    (active : RoundActivation linked runtime old)
    (callers : RoundCallers insertion runtime masks old.stack new.stack)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks old (withBudget new old.process.reds))
    (facts : active.registers insertion new.frame.regs)
    (retained : ¬ AtMovedInstruction active)
    (oldReached : ProgramReachable runtime source old)
    (newReached : ProgramReachable runtime target new) :
    ∃ n result, n ≤ insertion.bodies.length ∧
      Segment (observedStep runtime target) (withBudget new 0) n [] result ∧
      ReadyRound insertion runtime result (withBudget old 0) := by
  classical
  by_cases position : AtReusedJump active
  · obtain ⟨selected, shape, atTerm⟩ := position
    obtain ⟨_, _, history⟩ := active.selected_run selected
    have inModule : old.currentModule = round.source.mod_atom.val := history.functionRun.inModule
    have atom : new.currentModule = round.result.mod_atom.val :=
      same.moduleAtom.trans (inModule.trans (congrArg UScalar.val linked.linkCode.moduleAtom).symm)
    have atStart := congrArg Point.pc same.point
    change new.frame.point.pc =
      roundLayout linked.edit round.candidates.val old.currentModule old.frame.point.pc at atStart
    rw [inModule, atTerm, shape.relocated_start rows] at atStart
    have located : ∀ i body, insertion.bodies[i]? = some body →
        (target.blocks new.currentModule)[new.frame.point.pc + i]? = some (.prim body) := by
      intro i body present
      rw [atom, atStart]
      exact insertion.location present
    have quiet : SilentInsertion runtime target new.currentModule new.frame.point.pc insertion.bodies := by
      rw [atom, atStart]
      exact conditions.quiet
    obtain ⟨inserted, path, _, _, _, _, _, _, preserves, evaluated⟩ :=
      execute_inserted_prefix runtime target insertion.bodies new newReached located quiet
    have control := inserted_prefix_control runtime target insertion.bodies newReached located quiet path
    rw [atStart] at control
    have projected := observe_segment linked.lowerTarget path
    exact ⟨_, withBudget inserted 0, Nat.le_refl _, projected,
      old, inserted, rfl, rfl, oldReached, newReached.segment path,
      .reused active selected callers same facts shape atTerm evaluated preserves control⟩
  · exact ⟨0, _, Nat.zero_le _, .nil _, old, new, rfl, rfl, oldReached, newReached,
      .ordinary active callers same facts retained position⟩

/-- Complete the bounded source replay and prepare the next target
preheader without requiring an additional observable transition. -/
theorem ready_after_paired_step {insertion : LinkedInsertion linked}
    (rows : LinkedRetainedRows linked) (conditions : RoundConditions insertion runtime)
    {old new : State World} (same : PairedRound insertion runtime old (withBudget new old.process.reds))
    (oldReached : ProgramReachable runtime source old)
    (newReached : ProgramReachable runtime target new) :
    ∃ sourceCount sourceFinal targetCount targetFinal,
      Segment (observedStep runtime source) (withBudget old 0) sourceCount [] sourceFinal ∧
      targetCount ≤ insertion.bodies.length ∧
      Segment (observedStep runtime target) (withBudget new 0) targetCount [] targetFinal ∧
      ReadyRound insertion runtime targetFinal sourceFinal := by
  obtain ⟨count, retained, path, reached, active, masks, callers, agrees, regs, stays⟩ :=
    replay_until_retained rows conditions.checked conditions.instructionsFit conditions.rowsFit
      conditions.segmentsFit oldReached same
  have adjusted : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks retained (withBudget new retained.process.reds) := by
    apply StateAgreement.restore_source_budget
    simpa only [withBudget_set] using stateAgreement_withBudget agrees 0
  obtain ⟨pending, finish, limit, prefixSteps, ready⟩ :=
    ready_after_prefix (new := new) rows conditions active callers adjusted regs stays reached newReached
  exact ⟨count, withBudget retained 0, pending, finish, observe_segment linked.lowerSource path,
    limit, prefixSteps, ready⟩

end BeamcProofs.Opt.FullPassSound.Licm
