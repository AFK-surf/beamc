import BeamcProofs.Opt.FullPassSound.Licm.RoundCertificate
import BeamcProofs.Opt.Extracted.TrivialPhis

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Gvn
open Extracted.CoreToFullSsa (program)

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}

private def identityLocalPass : CertifiedPass :=
  CertifiedPass.ofStepEquality id (fun _ _ _ => rfl)

private def identitySimulation (runtime : Runtime World) (program : Program) :
    StutteringSimulation (FullSsa.step runtime program) (FullSsa.step runtime program) :=
  identityLocalPass.simulation runtime program

private noncomputable def identityProgramPass : ProgramPass :=
  identityLocalPass.toProgramPass (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => QuietRunRefines.refl _) (by intro _ _ _ _ _ same; exact same)

private noncomputable def applyRound (source target input : Program) : Program := by
  classical
  exact if input = source then target else input

private theorem applyRound_at : applyRound source target source = target := by simp [applyRound]

private theorem applyRound_else {input : Program} (different : input ≠ source) :
    applyRound source target input = input := by simp [applyRound, different]

private def moveTarget {step step' : StepFn T} {source : StepFn S}
    (equal : step = step') (simulation : StutteringSimulation step source) :
    StutteringSimulation step' source :=
  equal ▸ simulation

private theorem moveTarget_related {step step' : StepFn T} {source : StepFn S}
    (equal : step = step') (simulation : StutteringSimulation step source) :
    (moveTarget equal simulation).related = simulation.related := by cases equal; rfl

private theorem moveTarget_rank {step step' : StepFn T} {source : StepFn S}
    (equal : step = step') (simulation : StutteringSimulation step source) :
    (moveTarget equal simulation).rank = simulation.rank := by cases equal; rfl

variable {linked : LinkedHoistRound round source target external}

private theorem roundConditions (domain : HoistRoundDomain round)
    (entries : ReferenceExternalEntries p external) (silence : HoistRoundSilence round)
    (insertion : LinkedInsertion linked) (runtime : Runtime World) (compatible : source.RuntimeLinked runtime) :
    RoundConditions insertion runtime :=
  ⟨domain.checked, domain.instructionsFit, domain.rowsFit, domain.orderFits, domain.segmentsFit,
    domain.graphNonempty, domain.graphFits, domain.typeFits, entries, silence insertion entries runtime compatible⟩

private noncomputable def compiledRoundSimulation (insertion : LinkedInsertion linked)
    (rows : LinkedRetainedRows linked) (domain : HoistRoundDomain round)
    (entries : ReferenceExternalEntries p external) (quiet : HoistRoundSilence round)
    (runtime : Runtime World) (input : Program) (compatible : input.RuntimeLinked runtime) :
    StutteringSimulation (FullSsa.step runtime (applyRound source target input)) (FullSsa.step runtime input) := by
  classical
  by_cases equal : input = source
  · subst input
    exact moveTarget (congrArg (FullSsa.step runtime) applyRound_at.symm)
      (roundMachineSimulation rows (roundConditions domain entries quiet insertion runtime compatible))
  · exact moveTarget (congrArg (FullSsa.step runtime) (applyRound_else equal).symm)
      (identitySimulation runtime input)

/-- A real extracted round supplies a whole-program pass with a finite
stuttering rank, relocated function entries and reference preemption. -/
noncomputable def LinkedHoistRound.programPass (linked : LinkedHoistRound round source target external)
    (insertion : LinkedInsertion linked) (rows : LinkedRetainedRows linked) (domain : HoistRoundDomain round)
    (entries : ReferenceExternalEntries p external) (quiet : HoistRoundSilence round) :
    ProgramPass where
  apply := applyRound source target
  simulation := fun runtime input compatible => compiledRoundSimulation insertion rows domain entries quiet runtime input compatible
  exports := by
    intro input call
    by_cases equal : input = source
    · subst input
      rw [applyRound_at, (roundLayout linked.edit round.candidates.val).exportedCall_entry call (linked.reference_tables domain).1]
      cases call.entry source <;> rfl
    · rw [applyRound_else equal]
  signatures := by
    intro input
    by_cases equal : input = source
    · subst input
      rw [applyRound_at, (linked.reference_tables domain).2.1]
      exact (roundLayout linked.edit round.candidates.val).closure_signatures _
    · rw [applyRound_else equal]
  atoms := by
    intro input
    by_cases equal : input = source
    · subst input
      rw [applyRound_at]
      exact (linked.reference_tables domain).2.2
    · rw [applyRound_else equal]
  initial := by
    intro World runtime input compatible call process t s valid targetAt sourceAt
    by_cases equal : input = source
    · subst input
      rw [applyRound_at] at targetAt
      unfold compiledRoundSimulation
      split
      · rw [moveTarget_related]
        exact roundMachineSimulation_initial rows domain (roundConditions domain entries quiet insertion runtime compatible)
          call process valid sourceAt targetAt
      · contradiction
    · rw [applyRound_else equal, sourceAt] at targetAt
      have same := (Option.some.inj targetAt).symm
      subst t
      unfold compiledRoundSimulation
      rw [dite_eq_right equal, moveTarget_related]
      exact identityLocalPass.initial runtime input _
  preemption := by
    intro World runtime input _ certificate
    by_cases equal : input = source
    · subst input
      rw [applyRound_at]
      exact reference_preemption linked.lowerTarget runtime
    · rwa [applyRound_else equal]

theorem LinkedHoistRound.programPass_apply (linked : LinkedHoistRound round source target external)
    (insertion : LinkedInsertion linked) (rows : LinkedRetainedRows linked) (domain : HoistRoundDomain round)
    (entries : ReferenceExternalEntries p external) (quiet : HoistRoundSilence round) :
    (linked.programPass insertion rows domain entries quiet).apply source = target :=
  applyRound_at

theorem LinkedHoistRound.programPass_bounded (linked : LinkedHoistRound round source target external)
    (insertion : LinkedInsertion linked) (rows : LinkedRetainedRows linked) (domain : HoistRoundDomain round)
    (entries : ReferenceExternalEntries p external) (quiet : HoistRoundSilence round)
    (runtime : Runtime World) (input : Program) (compatible : input.RuntimeLinked runtime) (t s : State World) :
    ((linked.programPass insertion rows domain entries quiet).simulation runtime input compatible).rank t s ≤
      roundPrefixBound insertion := by
  change (compiledRoundSimulation insertion rows domain entries quiet runtime input compatible).rank t s ≤ _
  by_cases equal : input = source
  · subst input
    unfold compiledRoundSimulation
    split
    · rw [moveTarget_rank]
      exact roundMachineSimulation_bounded rows (roundConditions domain entries quiet insertion runtime compatible) t s
    · contradiction
  · unfold compiledRoundSimulation
    rw [dite_eq_right equal, moveTarget_rank]
    exact Nat.zero_le _

/-- The verification and silence premises are indexed by the rounds of
the actual successful invocation. -/
inductive CheckedHoistRounds (fi : Usize) (p : ssa.SsaProgram) (fx : opt.facts.Facts) :
    ∀ {q fx'}, HoistRounds fi p fx q fx' → Prop where
  | start : CheckedHoistRounds fi p fx .start
  | trivialPhis {a aFacts} {f out : ssa.SsaFunction}
      {prior : HoistRounds fi p fx a aFacts}
      (earlier : CheckedHoistRounds fi p fx prior)
      (sourceAt : a.functions.val[fi.val]? = some f)
      (step : Extracted.TrivialPhis.Step f aFacts fi out)
      (domain : Extracted.TrivialPhis.StepDomain a fi step sourceAt) :
      CheckedHoistRounds fi p fx (.trivialPhis prior sourceAt step)
  | hoist {a b aFacts bFacts} {prior : HoistRounds fi p fx a aFacts}
      (earlier : CheckedHoistRounds fi p fx prior) (round : HoistRound fi a b aFacts bFacts)
      (domain : HoistRoundDomain round) (quiet : HoistRoundSilence round) :
      CheckedHoistRounds fi p fx (.hoist prior round)

theorem CheckedHoistRounds.program_pass {rounds : HoistRounds fi p fx q fx'}
    (checked : CheckedHoistRounds fi p fx rounds)
    (before : program (funIndex := none) p external = some source)
    (entries : ReferenceExternalEntries p external) :
    ∃ (optimizedExternal : Exports) (target : Program) (pass : ProgramPass),
      ReferenceExternalEntries q optimizedExternal ∧ program (funIndex := none) q optimizedExternal = some target ∧ pass.apply source = target := by
  induction checked with
  | start =>
    exact ⟨external, source, identityProgramPass, entries, before, rfl⟩
  | trivialPhis _ sourceAt step domain ih =>
    obtain ⟨middleExternal, middle, beforePass, middleEntries, atMiddle, first⟩ := ih
    obtain ⟨layout, target, afterPass, entriesOut, afterOut, afterApply, afterBounded, _⟩ :=
      step.full_step (contract := fun _ => True) sourceAt domain atMiddle middleEntries
    let combined := beforePass.thenBounded afterPass (fun _ _ _ => 0)
      (fun runtime _ _ t s => afterBounded runtime _ _ t s)
    refine ⟨layout.exports middleExternal, target, combined, entriesOut, afterOut, ?_⟩
    change afterPass.apply (beforePass.apply source) = target
    rw [first]
    exact afterApply
  | hoist _ round domain quiet ih =>
    obtain ⟨middleExternal, middle, beforePass, middleEntries, atMiddle, first⟩ := ih
    obtain ⟨target, linked⟩ := round.reference_lowering atMiddle domain.checked domain.instructionsFit domain.rowsFit
    obtain ⟨linked⟩ := linked
    obtain ⟨rows⟩ := linked.retained domain.instructionsFit domain.rowsFit
    obtain ⟨insertion⟩ := linked.insertion domain.checked domain.instructionsFit domain.rowsFit
    let afterPass := linked.programPass insertion rows domain middleEntries quiet
    let combined := beforePass.thenBounded afterPass (fun _ _ _ => roundPrefixBound insertion)
      (fun runtime _ compatible t s =>
        linked.programPass_bounded insertion rows domain middleEntries quiet runtime _ _ t s)
    refine ⟨(roundLayout linked.edit round.candidates.val).exports middleExternal, target, combined,
      reference_external_relocation linked.edit linked.relocates middleEntries, linked.lowerTarget, ?_⟩
    change afterPass.apply (beforePass.apply source) = target
    rw [first]
    exact linked.programPass_apply insertion rows domain middleEntries quiet

/-- The target is the reference lowering of the exact result returned by
the extracted production LICM invocation, through every successful round. -/
theorem production_licm_program_pass {count : U32}
    (executed : opt.licm.licm p fi fx = ok (count, q, fx'))
    (before : program (funIndex := none) p external = some source)
    (entries : ReferenceExternalEntries p external)
    (domain : CheckedHoistRounds fi p fx (production_licm_rounds executed)) :
    ∃ (optimizedExternal : Exports) (target : Program) (pass : ProgramPass),
      ReferenceExternalEntries q optimizedExternal ∧ program (funIndex := none) q optimizedExternal = some target ∧ pass.apply source = target :=
  domain.program_pass before entries

end BeamcProofs.Opt.FullPassSound.Licm
