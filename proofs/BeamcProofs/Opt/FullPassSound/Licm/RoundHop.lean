/-
# LICM rounds are resumable hops

A production LICM round is proved by `roundMachineSimulation`: the round's simulation of the
observed reference machines (`roundObservedSimulation`), framed by `realize_observed` on the source
and `observe_actual` on the target. This file hands that simulation over as a resumable hop instead
of collapsing it into `ProgramPipelineSound`, and chains the rounds of a production invocation with
`ProductionOptStageR.trans`.

Stuck matching: a stuck target state is at a ready point (the silent preheader prefix only takes
`.next` steps), where `RoundPhase.step` pairs a stuck target step only with a stuck source step
(`RoundStep.stuck`). The `suspended` case of `roundObservedSimulation` is discharged by
`reference_step_unblocked` (`ReadyRound.unsuspended`), registered under `OPT-BLOCK`.
-/
import BeamcProofs.Opt.FullPassSound.Licm.ProgramPass
import BeamcProofs.Opt.FullPassSound.All12.ProductionStage

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Gvn
open Extracted.CoreToFullSsa (program)

theorem observed_stuck {World : Type} {core : ssa.SsaProgram} {externals : Exports} {code : Program}
    (lowered : Extracted.CoreToFullSsa.program (funIndex := none) core externals = some code) (runtime : Runtime World)
    (state : State World) (stuck : observedStep runtime code (withBudget state 0) = .stuck) :
    FullSsa.step runtime code state = .stuck := by
  rw [observed_step_budget lowered, observedStep] at stuck
  cases found : FullSsa.step runtime code state <;> rw [found] at stuck <;> first | rfl | cases stuck

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external}

/-- At a ready point a stuck observed target is matched by a stuck observed source. -/
theorem ReadyRound.stuck_matches {World : Type} {runtime : Runtime World} {insertion : LinkedInsertion linked}
    (rows : LinkedRetainedRows linked) (conditions : RoundConditions insertion runtime)
    {t s : State World} (ready : ReadyRound insertion runtime t s)
    (stuck : observedStep runtime target t = .stuck) : observedStep runtime source s = .stuck := by
  obtain ⟨old, new, rfl, rfl, reachedOld, reachedNew, phase⟩ := ready
  rw [observed_step_budget linked.lowerTarget, observedStep] at stuck
  rw [observed_step_budget linked.lowerSource, observedStep]
  cases phase.step rows conditions reachedOld reachedNew with
  | stuck sourceStep _ => rw [sourceStep]; rfl
  | done _ actual _ => rw [actual] at stuck; cases stuck
  | next _ actual _ _ _ _ _ => rw [actual] at stuck; cases stuck
  | blocked _ actual _ _ => rw [actual] at stuck; cases stuck

/-- One round's simulation as a resumable hop from any related pair. -/
noncomputable def roundMachineHop {World : Type} {runtime : Runtime World} {insertion : LinkedInsertion linked}
    (rows : LinkedRetainedRows linked) (conditions : RoundConditions insertion runtime)
    {t₀ s₀ : State World} (start : (roundMachineSimulation rows conditions).related t₀ s₀) :
    Top.ResumableHop (FullSsa.step runtime target) (FullSsa.step runtime source) t₀ s₀ :=
  Top.ResumableHop.ofStuttering (roundMachineSimulation rows conditions) start (fun {t s} related stuck => by
    obtain ⟨m, atM, m', observedAt, atS⟩ := related
    change m = withBudget t 0 at atM
    change m' = withBudget s 0 at atS
    subst atM
    subst atS
    have observedStuck : observedStep runtime target (withBudget t 0) = .stuck := by
      rw [observed_step_budget linked.lowerTarget, observedStep, stuck]
      rfl
    have ready := BeforePairedStep.stuck_ready observedAt observedStuck
    exact ⟨0, [], s, .nil _,
      observed_stuck linked.lowerSource runtime s (ReadyRound.stuck_matches rows conditions ready observedStuck)⟩)

/-- One linked round is a resumable production stage. -/
theorem LinkedHoistRound.resumableStage {contract : ProgramPassContract}
    (linked : LinkedHoistRound round source target external)
    (insertion : LinkedInsertion linked) (rows : LinkedRetainedRows linked) (domain : HoistRoundDomain round)
    (entries : ReferenceExternalEntries p external) (quiet : HoistRoundSilence round) :
    ProductionOptStageR contract source target := by
  refine ⟨?_, ?_⟩
  · rw [← linked.programPass_apply insertion rows domain entries quiet]
    exact ProductionOptStage.ofProgramPass contract _ source
  · intro World runtime _ compatible call process t s valid ht hs
    let conditions : RoundConditions insertion runtime :=
      ⟨domain.checked, domain.instructionsFit, domain.rowsFit, domain.orderFits, domain.segmentsFit,
        domain.graphNonempty, domain.graphFits, domain.typeFits, entries,
        quiet insertion entries runtime compatible⟩
    exact fun _ => ⟨roundMachineHop rows conditions
      (roundMachineSimulation_initial rows domain conditions call process valid hs ht)⟩

/-- Every round of an actual invocation, chained: a resumable production stage. -/
theorem CheckedHoistRounds.resumableStage {contract : ProgramPassContract} {rounds : HoistRounds fi p fx q fx'}
    (checked : CheckedHoistRounds fi p fx rounds)
    (before : program (funIndex := none) p external = some source)
    (entries : ReferenceExternalEntries p external) :
    ∃ (optimizedExternal : Exports) (target : Program),
      ReferenceExternalEntries q optimizedExternal ∧ program (funIndex := none) q optimizedExternal = some target ∧
      ProductionOptStageR contract source target := by
  induction checked with
  | start => exact ⟨external, source, entries, before, .ofIdentity contract rfl⟩
  | trivialPhis _ sourceAt step domain ih =>
    obtain ⟨middleExternal, middle, middleEntries, atMiddle, first⟩ := ih
    obtain ⟨layout, target, _, entriesOut, afterOut, _, _, stage⟩ :=
      step.full_step (contract := contract) sourceAt domain atMiddle middleEntries
    exact ⟨layout.exports middleExternal, target, entriesOut, afterOut, first.trans stage⟩
  | hoist _ round domain quiet ih =>
    obtain ⟨middleExternal, middle, middleEntries, atMiddle, first⟩ := ih
    obtain ⟨target, linked⟩ := round.reference_lowering atMiddle domain.checked domain.instructionsFit domain.rowsFit
    obtain ⟨linked⟩ := linked
    obtain ⟨rows⟩ := linked.retained domain.instructionsFit domain.rowsFit
    obtain ⟨insertion⟩ := linked.insertion domain.checked domain.instructionsFit domain.rowsFit
    exact ⟨(roundLayout linked.edit round.candidates.val).exports middleExternal, target,
      reference_external_relocation linked.edit linked.relocates middleEntries, linked.lowerTarget,
      first.trans (linked.resumableStage insertion rows domain middleEntries quiet)⟩

end BeamcProofs.Opt.FullPassSound.Licm
