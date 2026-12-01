import BeamcProofs.Opt.FullPassSound.Dce
import BeamcProofs.Opt.FullPassSound.Fold
import BeamcProofs.Opt.FullPassSound.Tco
import BeamcProofs.Sim.BeamToSsa.FullPreemption

namespace BeamcProofs.Opt.FullPassSound

open Spec FullMachine
open Sim.BeamToSsa.FullTrace (InfiniteExecution reductionMachine)
open Mach (QuietRun ReductionCertificate RedsContract mach_bounded_preemption)

/-- A transformation that preserves every reference step, including its full process
state and reduction charge. The pipeline may run certified stages in any order. -/
structure ExactPass where
  apply : FullSsa.Program → FullSsa.Program
  step_eq : ∀ (runtime : Runtime World) (source : FullSsa.Program) (state : State World),
    FullSsa.step runtime (apply source) state = FullSsa.step runtime source state

def foldPass : ExactPass :=
  ⟨foldIntegers, foldIntegers_step⟩

def selfCopyPass : ExactPass :=
  ⟨eliminateSelfCopies, eliminateSelfCopies_step⟩

def localTailCallPass : ExactPass :=
  ⟨eliminateLocalTailCalls, eliminateLocalTailCalls_step⟩

def optimize (passes : List ExactPass) (source : FullSsa.Program) : FullSsa.Program :=
  passes.foldl (fun program pass => pass.apply program) source

theorem optimize_step_eq (passes : List ExactPass) (runtime : Runtime World)
    (source : FullSsa.Program) :
    FullSsa.step runtime (optimize passes source) = FullSsa.step runtime source := by
  induction passes generalizing source with
  | nil => rfl
  | cons pass rest ih =>
    exact (ih (pass.apply source)).trans (funext (pass.step_eq runtime source))

structure PipelineSound (runtime : Runtime World) (source target : FullSsa.Program) : Prop where
  finite : ∀ initial, ObservableTraceRefines
    (executionTraces runtime target initial) (executionTraces runtime source initial)
  infinite : ∀ initial states events,
    InfiniteExecution (FullSsa.step runtime target) initial states events ↔
      InfiniteExecution (FullSsa.step runtime source) initial states events
  preemption : ∀ (pointId : State World → Nat) (edges : Nat → Nat → Prop) (checks : Nat → Prop)
      (rankBound : Nat),
    ReductionCertificate (reductionMachine (FullSsa.step runtime source) pointId edges checks)
      rankBound →
    RedsContract (reductionMachine (FullSsa.step runtime source) pointId edges checks) →
    ∀ {steps : Nat} {before after : State World},
      QuietRun (reductionMachine (FullSsa.step runtime target) pointId edges checks)
        steps before after →
      steps ≤ before.process.reds * (rankBound + 1) + rankBound

theorem full_opt_pipeline_sound (passes : List ExactPass) (runtime : Runtime World)
    (source : FullSsa.Program) : PipelineSound runtime source (optimize passes source) := by
  have same := optimize_step_eq passes runtime source
  constructor
  · intro initial
    apply ObservableTraceRefines.of_traceRefines
    rintro trace ⟨fuel, run⟩
    refine ⟨fuel, ?_⟩
    rw [same] at run
    exact run
  · intro initial states events
    rw [same]
  · intro pointId edges checks rankBound cert contract steps before after run
    rw [same] at run
    exact mach_bounded_preemption _ rankBound cert contract steps before after run

end BeamcProofs.Opt.FullPassSound
