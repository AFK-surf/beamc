import BeamcProofs.Opt.FullPassSound.Pipeline

namespace BeamcProofs.Opt.FullPassSound

open Spec FullMachine FullSsa

private theorem replay_segment {middle : StepFn M} {source : StepFn S}
    (simulation : StutteringSimulation middle source) {m m' : M} {s : S}
    {steps : Nat} {trace : Trace} (segment : Segment middle m steps trace m')
    (related : simulation.related m s) :
    ∃ n sourceTrace s', Segment source s n sourceTrace s' ∧
      simulation.related m' s' ∧ eraseInternalEvents sourceTrace = eraseInternalEvents trace ∧
      (n = 0 → simulation.rank m' s' ≤ simulation.rank m s) ∧
      (n = 0 → 0 < steps → simulation.rank m' s' < simulation.rank m s) := by
  induction segment generalizing s with
  | nil => exact ⟨0, [], s, .nil s, related, rfl, fun _ => Nat.le_refl _, by simp⟩
  | @cons start head mid length tail stop first rest ih =>
    obtain ⟨n, early, after, beforeSegment, next, earlyEvents, decreases⟩ :=
      simulation.continuing related first
    obtain ⟨k, late, finish, suffix, final, lateEvents, weak, _⟩ := ih next
    have projection : eraseInternalEvents (early ++ late) = eraseInternalEvents (head ++ tail) := by
      rw [eraseInternalEvents_append, eraseInternalEvents_append, earlyEvents, lateEvents]
    have rankDrops (zero : n + k = 0) : simulation.rank stop finish < simulation.rank start s :=
      Nat.lt_of_le_of_lt (weak (by omega)) (decreases (by omega))
    exact ⟨n + k, early ++ late, finish, beforeSegment.append suffix, final, projection,
      fun zero => Nat.le_of_lt (rankDrops zero), fun zero _ => rankDrops zero⟩

private def pairedRank {middle : StepFn M} {source : StepFn S} {target : StepFn T}
    (before : StutteringSimulation middle source) (after : StutteringSimulation target middle)
    (bound : Nat) (t : T) (m : M) (s : S) : Nat :=
  before.rank m s * (bound + 1) + after.rank t m

private noncomputable def minimumPairRank {middle : StepFn M} {source : StepFn S} {target : StepFn T}
    (before : StutteringSimulation middle source) (after : StutteringSimulation target middle)
    (bound : Nat) (t : T) (s : S) : Nat := by
  classical
  exact if witness : ∃ rank m, after.related t m ∧ before.related m s ∧
      pairedRank before after bound t m s = rank then Classical.choose (exists_least_nat witness) else 0

private theorem minimumPairRank_at {middle : StepFn M} {source : StepFn S} {target : StepFn T}
    (before : StutteringSimulation middle source) (after : StutteringSimulation target middle)
    (bound : Nat) {t : T} {s : S}
    (related : ∃ m, after.related t m ∧ before.related m s) :
    ∃ m, after.related t m ∧ before.related m s ∧
      pairedRank before after bound t m s = minimumPairRank before after bound t s := by
  classical
  obtain ⟨m, final, initial⟩ := related
  have inhabited : ∃ rank m, after.related t m ∧ before.related m s ∧
      pairedRank before after bound t m s = rank := ⟨_, m, final, initial, rfl⟩
  rw [minimumPairRank, dite_eq_left inhabited]
  exact (Classical.choose_spec (exists_least_nat inhabited)).1

private theorem minimumPairRank_le {middle : StepFn M} {source : StepFn S} {target : StepFn T}
    (before : StutteringSimulation middle source) (after : StutteringSimulation target middle)
    (bound : Nat) {t : T} {m : M} {s : S}
    (first : before.related m s) (last : after.related t m) :
    minimumPairRank before after bound t s ≤ pairedRank before after bound t m s := by
  classical
  have atRank : ∃ m', after.related t m' ∧ before.related m' s ∧
      pairedRank before after bound t m' s = pairedRank before after bound t m s :=
    ⟨m, last, first, rfl⟩
  rw [minimumPairRank, dite_eq_left ⟨_, atRank⟩]
  exact (Classical.choose_spec (exists_least_nat ⟨_, atRank⟩)).2 _ atRank

/-- Compose simulations when the last pass has a uniform bound on its
single-step stuttering rank. The bound gives the first pass's rank
priority when the intermediate program advances. -/
noncomputable def StutteringSimulation.thenBounded
    {middle : StepFn M} {source : StepFn S} {target : StepFn T}
    (before : StutteringSimulation middle source) (after : StutteringSimulation target middle)
    (bound : Nat) (bounded : ∀ t m, after.rank t m ≤ bound) :
    StutteringSimulation target source where
  related t s := ∃ m, after.related t m ∧ before.related m s
  rank := minimumPairRank before after bound
  continuing := by
    intro t s related output t' executed
    obtain ⟨m, lastAt, firstAt, minimal⟩ := minimumPairRank_at before after bound related
    obtain ⟨j, middleTrace, m', segment, lastAfter, observed, lastDrop⟩ :=
      after.continuing lastAt executed
    obtain ⟨n, trace, s', replay, firstAfter, projected, weak, firstDrop⟩ :=
      replay_segment before segment firstAt
    refine ⟨n, trace, s', replay, ⟨m', lastAfter, firstAfter⟩, projected.trans observed, ?_⟩
    intro zero
    apply Nat.lt_of_le_of_lt (minimumPairRank_le before after bound firstAfter lastAfter)
    rw [← minimal]
    unfold pairedRank
    cases segment with
    | nil =>
      have sameSource : s' = s := by
        cases replay with
        | nil => rfl
        | cons _ _ => omega
      subst s'
      exact Nat.add_lt_add_left (lastDrop rfl) _
    | cons _ _ =>
      have decreases := firstDrop zero (by omega)
      have scaled := Nat.mul_le_mul_right (bound + 1) (Nat.succ_le_of_lt decreases)
      rw [Nat.succ_mul] at scaled
      have ceiling := bounded t' m'
      omega
  finished := by
    intro t s related output final executed
    obtain ⟨m, lastAt, firstAt⟩ := related
    obtain ⟨j, middleTrace, middleLast, m', segment, middleDone, observation⟩ :=
      after.finished lastAt executed
    obtain ⟨n, trace, s', replay, firstAfter, projected, _, _⟩ :=
      replay_segment before segment firstAt
    obtain ⟨k, suffix, last, halt, replayLast, finish, observed⟩ :=
      before.finished firstAfter middleDone
    refine ⟨n + k, trace ++ suffix, last, halt, replay.append replayLast, finish, ?_⟩
    rw [List.append_assoc, eraseInternalEvents_append trace, projected, observed,
      ← eraseInternalEvents_append]
    exact observation
  suspended := by
    intro t s related output t' executed
    obtain ⟨m, lastAt, firstAt⟩ := related
    obtain ⟨j, middleTrace, middleLast, m', m'', segment, middleBlock, lastAfter, observation⟩ :=
      after.suspended lastAt executed
    obtain ⟨n, trace, s', replay, firstAfter, projected, _, _⟩ :=
      replay_segment before segment firstAt
    obtain ⟨k, suffix, last, stop, resume, replayLast, blocked, firstResume, observed⟩ :=
      before.suspended firstAfter middleBlock
    refine ⟨n + k, trace ++ suffix, last, stop, resume, replay.append replayLast,
      blocked, ⟨m'', lastAfter, firstResume⟩, ?_⟩
    rw [List.append_assoc, eraseInternalEvents_append trace, projected, observed,
      ← eraseInternalEvents_append]
    exact observation

theorem StutteringSimulation.thenBounded_rank_bound
    {middle : StepFn M} {source : StepFn S} {target : StepFn T}
    (before : StutteringSimulation middle source) (after : StutteringSimulation target middle)
    (firstBound lastBound : Nat) (firstFits : ∀ m s, before.rank m s ≤ firstBound)
    (lastFits : ∀ t m, after.rank t m ≤ lastBound) (t : T) (s : S) :
    (before.thenBounded after lastBound lastFits).rank t s ≤ firstBound * (lastBound + 1) + lastBound := by
  classical
  change minimumPairRank before after lastBound t s ≤ _
  by_cases related : ∃ m, after.related t m ∧ before.related m s
  · obtain ⟨m, _, _, rank⟩ := minimumPairRank_at before after lastBound related
    rw [← rank]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (firstFits m s)) (lastFits t m)
  · have empty : ¬ ∃ rank m, after.related t m ∧ before.related m s ∧
        pairedRank before after lastBound t m s = rank := by
      rintro ⟨_, m, finish, start, _⟩
      exact related ⟨m, finish, start⟩
    rw [minimumPairRank, dite_eq_right empty]
    exact Nat.zero_le _

private theorem linked_after (pass : ProgramPass) (runtime : Runtime World) {program : Program}
    (linked : program.RuntimeLinked runtime) : (pass.apply program).RuntimeLinked runtime :=
  Program.runtimeLinked_of_atoms (pass.atoms program) linked

/-- Combine two whole-program certificates into one, so the actual outer
optimization loop can compose its individual function edits. -/
noncomputable def ProgramPass.thenBounded (before after : ProgramPass)
    (bound : ∀ {World : Type} (runtime : Runtime World) (program : Program),
      program.RuntimeLinked runtime → Nat)
    (bounded : ∀ {World : Type} (runtime : Runtime World) (program : Program)
      (linked : program.RuntimeLinked runtime) (t m : State World),
      (after.simulation runtime (before.apply program) (linked_after before runtime linked)).rank t m ≤
        bound runtime program linked) :
    ProgramPass where
  apply program := after.apply (before.apply program)
  simulation runtime program linked :=
    (before.simulation runtime program linked).thenBounded
      (after.simulation runtime (before.apply program) (linked_after before runtime linked))
      (bound runtime program linked) (bounded runtime program linked)
  exports program call := (after.exports (before.apply program) call).trans (before.exports program call)
  signatures program := (after.signatures (before.apply program)).trans (before.signatures program)
  atoms program := (after.atoms (before.apply program)).trans (before.atoms program)
  initial := by
    intro World runtime program linked call process t s valid target source
    have there := after.exports (before.apply program) call
    have validMiddle : call.ValidFor (before.apply program) := by
      simpa only [ExportedCall.ValidFor, before.signatures] using valid
    cases middle : call.entry (before.apply program) with
    | none => simp [target, middle] at there
    | some m =>
      exact ⟨State.initial m process call.args,
        after.initial runtime (before.apply program) (linked_after before runtime linked)
          call process validMiddle target middle,
        before.initial runtime program linked call process valid middle source⟩
  preemption runtime program linked certificate :=
    after.preemption runtime (before.apply program) (linked_after before runtime linked)
      (before.preemption runtime program linked certificate)

end BeamcProofs.Opt.FullPassSound
