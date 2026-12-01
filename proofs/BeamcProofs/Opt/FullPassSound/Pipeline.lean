import BeamcProofs.Opt.FullPassSound.Dce
import BeamcProofs.Opt.FullPassSound.Fold
import BeamcProofs.Opt.FullPassSound.ForwardBranch
import BeamcProofs.Opt.FullPassSound.Tco

namespace BeamcProofs.Opt.FullPassSound

open Spec FullMachine
open Sim.BeamToSsa.FullTrace (reductionMachine)
open Mach (QuietRun ReductionCertificate RedsContract mach_bounded_preemption)

def InfiniteTraceRefines (target source : StepFn S) (initial : S) : Prop :=
  ∀ states events, InfiniteRun target initial states events →
    ∃ originStates originEvents, InfiniteRun source initial originStates originEvents ∧
      ∀ visible, VisiblePrefix originEvents visible ↔ VisiblePrefix events visible

theorem InfiniteTraceRefines.refl (step : StepFn S) (initial : S) :
    InfiniteTraceRefines step step initial :=
  fun states events run => ⟨states, events, run, fun _ => Iff.rfl⟩

theorem InfiniteTraceRefines.trans {a b c : StepFn S} {initial : S}
    (ab : InfiniteTraceRefines a b initial) (bc : InfiniteTraceRefines b c initial) :
    InfiniteTraceRefines a c initial := by
  intro states events run
  obtain ⟨midStates, midEvents, midRun, midPrefixes⟩ := ab states events run
  obtain ⟨sourceStates, sourceEvents, sourceRun, sourcePrefixes⟩ := bc midStates midEvents midRun
  exact ⟨sourceStates, sourceEvents, sourceRun, fun visible =>
    (sourcePrefixes visible).trans (midPrefixes visible)⟩

def QuietRunRefines (target source : StepFn (State World)) : Prop :=
  ∀ (pointId : State World → Nat) (edges : Nat → Nat → Prop) (checks : Nat → Prop)
    {n : Nat} {before after : State World},
    QuietRun (reductionMachine target pointId edges checks) n before after →
    ∃ k, n ≤ k ∧ QuietRun (reductionMachine source pointId edges checks) k before after

theorem QuietRunRefines.refl (step : StepFn (State World)) : QuietRunRefines step step := by
  intro pointId edges checks n before after run
  exact ⟨n, Nat.le_refl _, run⟩

theorem QuietRunRefines.trans {a b c : StepFn (State World)}
    (ab : QuietRunRefines a b) (bc : QuietRunRefines b c) : QuietRunRefines a c := by
  intro pointId edges checks n before after run
  obtain ⟨middleSteps, bound, middle⟩ := ab pointId edges checks run
  obtain ⟨sourceSteps, bound', origin⟩ := bc pointId edges checks middle
  exact ⟨sourceSteps, Nat.le_trans bound bound', origin⟩

/-- A stage includes a local language simulation and a separate mapping of
uninterrupted scheduling runs. Its runtime program transformation is executable. -/
structure CertifiedPass where
  apply : FullSsa.Program → FullSsa.Program
  simulation : ∀ (runtime : Runtime World) (program : FullSsa.Program),
    StutteringSimulation (FullSsa.step runtime (apply program)) (FullSsa.step runtime program)
  initial : ∀ (runtime : Runtime World) (program : FullSsa.Program) (state : State World),
    (simulation runtime program).related state state
  quiet : ∀ (runtime : Runtime World) (program : FullSsa.Program),
    QuietRunRefines (FullSsa.step runtime (apply program)) (FullSsa.step runtime program)

private def exactSimulation (target source : StepFn S) (same : target = source) :
    StutteringSimulation target source where
  related := Eq
  rank := fun _ _ => 0
  continuing := by
    intro t s equal output after step
    subst t
    rw [same] at step
    exact ⟨1, output, after, by simpa using Segment.cons step (.nil after), rfl, rfl, by decide⟩
  finished := by
    intro t s equal output final step
    subst t
    rw [same] at step
    exact ⟨0, [], output, s, .nil s, step, rfl⟩
  suspended := by
    intro t s equal output after step
    subst t
    rw [same] at step
    exact ⟨0, [], output, s, after, .nil s, step, rfl, rfl⟩

def CertifiedPass.ofStepEquality (apply : FullSsa.Program → FullSsa.Program)
    (same : ∀ {World : Type} (runtime : Runtime World) (program : FullSsa.Program) (state : State World),
      FullSsa.step runtime (apply program) state = FullSsa.step runtime program state) :
    CertifiedPass where
  apply := apply
  simulation := fun runtime program =>
    exactSimulation _ _ (funext (same runtime program))
  initial := fun _ _ _ => rfl
  quiet := by
    intro World runtime program
    rw [funext (same runtime program)]
    exact QuietRunRefines.refl _

def foldPass : CertifiedPass :=
  CertifiedPass.ofStepEquality foldIntegers foldIntegers_step

def selfCopyPass : CertifiedPass :=
  CertifiedPass.ofStepEquality eliminateSelfCopies eliminateSelfCopies_step

def localTailCallPass : CertifiedPass :=
  CertifiedPass.ofStepEquality eliminateLocalTailCalls eliminateLocalTailCalls_step

def forwardBranchPass : CertifiedPass where
  apply := threadForwardBranches
  simulation := threadForwardBranches_simulation
  initial := fun _ _ _ => rfl
  quiet := threadForwardBranches_quietRun

def optimize (passes : List CertifiedPass) (source : FullSsa.Program) : FullSsa.Program :=
  passes.foldl (fun program pass => pass.apply program) source

theorem optimize_finite_refines (passes : List CertifiedPass) (runtime : Runtime World)
    (source : FullSsa.Program) (initial : State World) :
    ObservableTraceRefines (executionTraces runtime (optimize passes source) initial)
      (executionTraces runtime source initial) := by
  induction passes generalizing source with
  | nil => exact TraceRefines.refl _
  | cons pass rest ih =>
    exact TraceRefines.trans (ih (pass.apply source))
      ((pass.simulation runtime source).finite (pass.initial runtime source initial))

theorem optimize_infinite_refines (passes : List CertifiedPass) (runtime : Runtime World)
    (source : FullSsa.Program) (initial : State World) :
    InfiniteTraceRefines (FullSsa.step runtime (optimize passes source))
      (FullSsa.step runtime source) initial := by
  induction passes generalizing source with
  | nil => exact InfiniteTraceRefines.refl _ _
  | cons pass rest ih =>
    exact (ih (pass.apply source)).trans (fun _ _ run =>
      (pass.simulation runtime source).infinite (pass.initial runtime source initial) run)

theorem optimize_quiet_refines (passes : List CertifiedPass) (runtime : Runtime World)
    (source : FullSsa.Program) :
    QuietRunRefines (FullSsa.step runtime (optimize passes source)) (FullSsa.step runtime source) := by
  induction passes generalizing source with
  | nil => exact QuietRunRefines.refl _
  | cons pass rest ih =>
    exact (ih (pass.apply source)).trans (pass.quiet runtime source)

structure PipelineSound (runtime : Runtime World) (source target : FullSsa.Program) : Prop where
  finite : ∀ initial, ObservableTraceRefines
    (executionTraces runtime target initial) (executionTraces runtime source initial)
  infinite : ∀ initial, InfiniteTraceRefines
    (FullSsa.step runtime target) (FullSsa.step runtime source) initial
  preemption : ∀ (pointId : State World → Nat) (edges : Nat → Nat → Prop) (checks : Nat → Prop)
      (rankBound : Nat),
    ReductionCertificate (reductionMachine (FullSsa.step runtime source) pointId edges checks)
      rankBound →
    RedsContract (reductionMachine (FullSsa.step runtime source) pointId edges checks) →
    ∀ {steps : Nat} {before after : State World},
      QuietRun (reductionMachine (FullSsa.step runtime target) pointId edges checks)
        steps before after →
      steps ≤ before.process.reds * (rankBound + 1) + rankBound

theorem full_opt_pipeline_sound (passes : List CertifiedPass) (runtime : Runtime World)
    (source : FullSsa.Program) : PipelineSound runtime source (optimize passes source) := by
  refine ⟨optimize_finite_refines passes runtime source,
    optimize_infinite_refines passes runtime source, ?_⟩
  intro pointId edges checks rankBound cert contract steps before after run
  obtain ⟨k, bound, sourceRun⟩ :=
    optimize_quiet_refines passes runtime source pointId edges checks run
  exact Nat.le_trans bound
    (mach_bounded_preemption _ rankBound cert contract k before after sourceRun)

end BeamcProofs.Opt.FullPassSound
