/-
Satisfiability checks for the conclusion `NativeRefines`: whenever a clause is added to it, a
minimal instance shows the clauses can hold together for each kind of source run that
`SourceSafe` admits (terminating, diverging, blocking). Without such a check, clauses that
contradict each other on some kind of program would make the top-level theorem vacuous there.

`blocking_satisfiable`: a source that blocks at once (a receive with no message) and a native
machine that waits in a silent loop satisfy every clause, `diverges` through its blocking branch.
-/
import BeamcProofs.Top.Pipeline

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents VisiblePrefix accumulated)

/-- A runtime ABI with no exits, returns, runtime calls or collections. -/
def silentAbi (World : Type) : EventABI Unit World where
  definingModule _ := 0
  bifAt _ := none
  resumeBif _ _ _ := False
  gcAt _ _ _ := False
  exitAt _ _ := False
  returnAt _ _ := False
  otherEvent _ _ _ _ _ := False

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
  prefixes trace _ path := ⟨0, by rw [wait_path_silent path]; simp [eraseRuntimeEvents]⟩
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
        | cons _ _ => simp [eraseRuntimeEvents] at h
      subst this
      exact List.nil_prefix
    · intro isPrefix
      have : visible = [] := by simpa [eraseRuntimeEvents] using isPrefix
      subst this
      exact ⟨0, [], by simp [accumulated, eraseRuntimeEvents]⟩

end BeamcProofs.Top
