/-
Satisfiability checks for the conclusion `NativeRefines`: whenever a clause is added to it, a
minimal instance shows the clauses can hold together for each kind of source run that
`SourceSafe` admits (terminating, diverging, blocking). Without such a check, clauses that
contradict each other on some kind of program would make the top-level theorem vacuous there.

`blocking_satisfiable`: a source that blocks at once (a receive with no message) and a native
machine that waits in a silent loop satisfy every clause, `diverges` through its blocking branch.
`failStop_satisfiable`: a native machine that stops at once at a runtime fail-stop state satisfies
every clause against any source.
-/
import BeamcProofs.Top.Resumable

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents VisiblePrefix accumulated InfiniteRun)

/-- A runtime ABI with no exits, returns, runtime calls or collections. -/
def silentAbi (World : Type) : EventABI Unit World where
  definingModule _ := 0
  bifAt _ := none
  resumeBif _ _ _ := False
  gcAt _ _ _ := False
  exitAt _ _ := False
  returnAt _ _ := False
  otherEvent _ _ _ _ _ := False
  failStopAt _ := False

/-- A native machine that waits: one silent step from its only state to itself. -/
def waitEdge (World : Type) : EventState Unit World → Trace → EventState Unit World → Prop :=
  fun s trace t => trace = [] ∧ t = s

private theorem wait_path_silent {World : Type} {s t : EventState Unit World} {trace : Trace}
    (path : EventPath (waitEdge World) s trace t) : trace = [] := by
  induction path with
  | refl => rfl
  | step edge _ ih => rw [edge.1, ih]; rfl

private theorem accumulated_silent {events : Nat → Trace} (silent : ∀ n, events n = []) :
    ∀ n, accumulated events n = []
  | 0 => rfl
  | n + 1 => by rw [accumulated, accumulated_silent silent n, silent n]; rfl

theorem blocking_satisfiable {World : Type} (start : State World) (native : EventState Unit World) :
    NativeRefines (waitEdge World) (silentAbi World) native (fun _ => .blocked [] start) start where
  prefixes trace _ path := ⟨0, by rw [wait_path_silent path]; simp [eraseInternalEvents]⟩
  terminal _ _ _ _ _ ended := by
    cases ended with
    | exited h => exact (h : False).elim
    | returned h => exact (h : False).elim
  progress _ reached _ := .inl ⟨[], reached, rfl, rfl⟩
  diverges states events run := by
    have silent : ∀ n, events n = [] := fun n => (run.2 n).1
    refine .inr ⟨[], ⟨0, [], start, [], start, rfl, rfl, rfl⟩, fun visible => ?_⟩
    constructor
    · rintro ⟨n, suffix, h⟩
      rw [accumulated_silent silent n] at h
      have : visible = [] := by
        cases visible with
        | nil => rfl
        | cons _ _ => simp [eraseInternalEvents] at h
      subst this
      exact List.nil_prefix
    · intro isPrefix
      have : visible = [] := by simpa [eraseInternalEvents] using isPrefix
      subst this
      exact ⟨0, [], by simp [accumulated, eraseInternalEvents]⟩

private theorem silent_visible {events : Nat → Trace} (silent : ∀ n, events n = []) (visible : Trace) :
    VisiblePrefix events visible ↔ visible = [] := by
  constructor
  · rintro ⟨n, suffix, h⟩
    rw [accumulated_silent silent n] at h
    cases visible with
    | nil => rfl
    | cons _ _ => simp [eraseInternalEvents] at h
  · rintro rfl
    exact ⟨0, [], by simp [accumulated, eraseInternalEvents]⟩

/-- The same blocking source under scheduler resumption (the form of the authoritative
conclusion): the source re-polls forever, silently, and the waiting native machine matches it
through `diverges`' infinite-run branch. -/
theorem blocking_satisfiable_resumed {World : Type} (start : State World) (native : EventState Unit World) :
    NativeRefines (waitEdge World) (silentAbi World) native (resumeStep (fun _ => .blocked [] start)) start where
  prefixes trace _ path := ⟨0, by rw [wait_path_silent path]; simp [eraseInternalEvents]⟩
  terminal _ _ _ _ _ ended := by
    cases ended with
    | exited h => exact (h : False).elim
    | returned h => exact (h : False).elim
  progress _ reached _ := .inl ⟨[], reached, rfl, rfl⟩
  diverges states events run := by
    have silent : ∀ n, events n = [] := fun n => (run.2 n).1
    refine .inl ⟨fun _ => start, fun _ => [], ⟨rfl, fun _ => rfl⟩, fun visible => ?_⟩
    rw [silent_visible (fun _ => rfl), silent_visible silent]

/-- The fail-stop case: a native machine that stops at once at a runtime fail-stop state, with no
events and no final state, satisfies the conclusion against any source. The prefix it emitted is
empty, so the statement allows the instance to end there. -/
def stopAbi (World : Type) : EventABI Unit World :=
  { silentAbi World with failStopAt := fun _ => True }

theorem failStop_satisfiable {World : Type} (step : State World → TracedStep (State World))
    (start : State World) (native : EventState Unit World) :
    NativeRefines (fun _ _ _ => False) (stopAbi World) native step start where
  prefixes trace _ path := by
    cases path with
    | refl => exact ⟨0, by simp [eraseInternalEvents]⟩
    | step edge _ => exact edge.elim
  terminal _ _ _ _ _ ended := by
    cases ended with
    | exited h => exact (h : False).elim
    | returned h => exact (h : False).elim
  progress _ _ _ := .inr (.inr (.inl trivial))
  diverges _ _ run := (run.2 0).elim

/-- The silent ABI is coherent with any runtime: it has no message events at all. -/
theorem silentAbi_coherent {World : Type} (runtime : Runtime World) (link : Frontend.Linkage)
    (boot : Image → BeamcProofs.Opt.FullPassSound.ExportedCall → Process World →
      EventState Unit World → Prop) :
    NativeModel.Coherent ⟨silentAbi World, runtime, link, boot⟩ :=
  ⟨fun _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩

/-- The blocking source is safe: every state it reaches blocks, none is stuck. -/
theorem blocking_safe {World : Type} (start : State World) :
    SafeFrom (fun _ => (.blocked [] start : TracedStep (State World))) start := by
  intro _ _ _ _ stuck
  cases stuck

/-- **Premise, conclusion and coherence hold together** on the blocking source: the resumed
safety premise `SafeFrom`, the resumed conclusion and `NativeModel.Coherent` are jointly
satisfiable, checked by the kernel. -/
theorem blocking_jointly_satisfiable {World : Type} (start : State World)
    (native : EventState Unit World) (runtime : Runtime World) (link : Frontend.Linkage)
    (boot : Image → BeamcProofs.Opt.FullPassSound.ExportedCall → Process World →
      EventState Unit World → Prop) :
    SafeFrom (fun _ => (.blocked [] start : TracedStep (State World))) start ∧
      NativeModel.Coherent ⟨silentAbi World, runtime, link, boot⟩ ∧
      NativeRefines (waitEdge World) (silentAbi World) native
        (resumeStep (fun _ => .blocked [] start)) start :=
  ⟨blocking_safe start, silentAbi_coherent runtime link boot, blocking_satisfiable_resumed start native⟩

end BeamcProofs.Top
