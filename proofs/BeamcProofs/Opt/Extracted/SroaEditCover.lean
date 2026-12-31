import BeamcProofs.Opt.Extracted.SroaEditReturn
/-
  How the call edit's pairs progress.

  A pair of reached related states progresses when the source matches each
  target step by a non-empty segment into another such pair
  (`CallEdit.Progress`). A lockstep step progresses
  (`CallEdit.progress_of_lock`), so does a target step matched by a longer
  source segment (`CallEdit.progress_of_segment`), and a silent source step
  in front keeps progress (`CallEdit.progress_prepend`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Specret (Values Blocks Functions)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.ProgramSimulation (SameProcess MatchStep Steps)
open BeamcProofs.Opt.Extracted.ViewLock (Related LockStep Stack)

variable {World : Type}

/-- Reached related states. -/
def EditPaired (rel : Point → Point → Prop) (view : Point → RegFile → RegFile → Prop) (wrapC : Continuation → Prop)
    (editC : Continuation → Continuation → Prop) (flagged : Point → Prop) (runtime : Runtime World)
    (source : Program) (s t : State World) : Prop :=
  ProgramReachable runtime source s ∧ Related rel view wrapC editC flagged s t

/-- **A pair progresses**: the source matches the target's step, and a
continuing target step by a non-empty segment into another pair. -/
def EditProgress (paired : State World → State World → Prop) (runtime : Runtime World) (source target : Program)
    (s t : State World) : Prop :=
  MatchStep (step runtime source) paired s (step runtime target t) ∧
    ∀ {output t'}, step runtime target t = .next output t' →
      ∃ n trace s', Segment (step runtime source) s (n + 1) trace s' ∧ paired s' t' ∧
        eraseInternalEvents trace = eraseInternalEvents output

variable {rel : Point → Point → Prop} {view : Point → RegFile → RegFile → Prop} {wrapC : Continuation → Prop}
  {editC : Continuation → Continuation → Prop} {flagged : Point → Prop} {runtime : Runtime World}
  {source target : Program}

/-- Reachability along a segment. -/
theorem reached_segment {s s' : State World} {n : Nat} {trace : Trace} (reached : ProgramReachable runtime source s)
    (segment : Segment (step runtime source) s n trace s') : ProgramReachable runtime source s' := by
  induction segment with
  | nil => exact reached
  | cons first _ ih => exact ih (.next reached first)

/-- **A lockstep step progresses.** -/
theorem progress_of_lock {s t : State World} (reached : ProgramReachable runtime source s)
    (lock : LockStep rel view wrapC editC flagged (step runtime source s) (step runtime target t)) :
    EditProgress (EditPaired rel view wrapC editC flagged runtime source) runtime source target s t := by
  constructor
  · generalize sourceStep : step runtime source s = left at lock
    generalize targetStep : step runtime target t = right at lock
    cases left <;> cases right <;> simp only [ViewLock.LockStep] at lock <;> simp only [MatchStep]
    case next.next a s' b t' =>
      exact ⟨a, s', by simpa using Steps.next sourceStep (.refl s'), lock.1, .next reached sourceStep, lock.2⟩
    case done.done a f b g =>
      obtain ⟨events, rfl⟩ := lock
      exact ⟨[], a, s, .refl s, sourceStep, by simpa using events⟩
    case blocked.blocked a s' b t' =>
      exact ⟨[], a, s, s', .refl s, sourceStep, by simpa using lock.1, .blocked reached sourceStep, lock.2⟩
  · intro output t' next
    rw [next] at lock
    generalize sourceStep : step runtime source s = left at lock
    cases left <;> simp only [ViewLock.LockStep] at lock
    case next a s' =>
      exact ⟨0, a ++ [], s', .cons sourceStep (.nil s'), ⟨.next reached sourceStep, lock.2⟩,
        by simpa using lock.1⟩

/-- **A target step matched by a longer source segment progresses.** -/
theorem progress_of_segment {s t : State World} (reached : ProgramReachable runtime source s)
    (matched : step runtime target t = .stuck ∨ ∃ output t' trace s' k, step runtime target t = .next output t' ∧
      Segment (step runtime source) s (k + 1) trace s' ∧ Related rel view wrapC editC flagged s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents output) :
    EditProgress (EditPaired rel view wrapC editC flagged runtime source) runtime source target s t := by
  rcases matched with stuck | ⟨output, t', trace, s', k, stepT, segment, related, events⟩
  · refine ⟨by rw [stuck]; trivial, fun next => ?_⟩
    rw [stuck] at next
    cases next
  · refine ⟨?_, fun next => ?_⟩
    · rw [stepT]
      exact ⟨trace, s', BeamcProofs.Opt.FullPassSound.segment_to_steps segment, events,
        reached_segment reached segment, related⟩
    · rw [stepT] at next
      cases next
      exact ⟨k, trace, s', segment, ⟨reached_segment reached segment, related⟩, events⟩

/-- **A silent source step in front keeps progress.** -/
theorem progress_prepend {s s1 t : State World} (silent : step runtime source s = .next [] s1)
    (progress : EditProgress (EditPaired rel view wrapC editC flagged runtime source) runtime source target s1 t) :
    EditProgress (EditPaired rel view wrapC editC flagged runtime source) runtime source target s t := by
  obtain ⟨matched, continuing⟩ := progress
  refine ⟨MatchStep.prepend_silent (by simpa using Steps.next silent (.refl s1)) matched, fun next => ?_⟩
  obtain ⟨n, trace, s', segment, paired, events⟩ := continuing next
  exact ⟨n + 1, [] ++ trace, s', .cons silent segment, paired, by simpa using events⟩

end BeamcProofs.Opt.Extracted.Sroa
