import BeamcProofs.Opt.FullPassSound.Pipeline

namespace BeamcProofs.Opt.FullPassSound.Licm

open Spec

/-- The target reaches a paired source point after a bounded, silent
preheader prefix. The source state is fixed throughout this prefix. -/
def BeforePairedStep (target : StepFn T) (ready : T → S → Prop) (bound : Nat)
    (current : T) (source : S) : Prop :=
  ∃ n next, n ≤ bound ∧ Segment target current n [] next ∧ ready next source

private def PairedAtLength (target : StepFn T) (ready : T → S → Prop) (bound : Nat)
    (current : T) (source : S) (length : Nat) : Prop :=
  ∃ next, length ≤ bound ∧ Segment target current length [] next ∧ ready next source

private noncomputable def prefixRank (target : StepFn T) (ready : T → S → Prop)
    (bound : Nat) (current : T) (source : S) : Nat := by
  classical
  exact if path : ∃ n, PairedAtLength target ready bound current source n
    then Classical.choose (exists_least_nat path) else 0

private theorem prefixRank_spec {target : StepFn T} {ready : T → S → Prop}
    {bound : Nat} {current : T} {source : S}
    (paired : BeforePairedStep target ready bound current source) :
    PairedAtLength target ready bound current source (prefixRank target ready bound current source) ∧
      ∀ n, PairedAtLength target ready bound current source n →
        prefixRank target ready bound current source ≤ n := by
  classical
  rw [prefixRank, dite_eq_left (show ∃ n, PairedAtLength target ready bound current source n from paired)]
  exact Classical.choose_spec (exists_least_nat paired)

private theorem quiet_first {target : StepFn T} {start finish : T} {n : Nat}
    (path : Segment target start (n + 1) [] finish) :
    ∃ next, target start = .next [] next ∧ Segment target next n [] finish := by
  generalize events : ([] : Trace) = output at path
  cases path with
  | cons first rest =>
    obtain ⟨silentHead, silentTail⟩ := List.append_eq_nil_iff.mp events.symm
    subst silentHead
    subst silentTail
    exact ⟨_, first, rest⟩

private theorem quiet_zero {target : StepFn T} {start finish : T} (path : Segment target start 0 [] finish) :
    finish = start := by cases path; rfl

/-- Turn the synchronized transitions and verified silent target prefixes
into a stuttering simulation. Starting a new prefix must follow at least
one source step. Inside a prefix, its remaining number of steps decreases. -/
noncomputable def simulateWithTargetPrefixes {target : StepFn T} {source : StepFn S}
    (ready : T → S → Prop) (bound : Nat)
    (advance : ∀ {t s t' output}, ready t s → target t = .next output t' →
      ∃ n trace s', 0 < n ∧ Segment source s n trace s' ∧
        BeforePairedStep target ready bound t' s' ∧ eraseInternalEvents trace = eraseInternalEvents output)
    (finish : ∀ {t s output final}, ready t s → target t = .done output final →
      ∃ n traceBefore last s', Segment source s n traceBefore s' ∧ source s' = .done last final ∧
        eraseInternalEvents (traceBefore ++ last) = eraseInternalEvents output)
    (suspend : ∀ {t s t' output}, ready t s → target t = .blocked output t' →
      ∃ n traceBefore last s' s'', Segment source s n traceBefore s' ∧ source s' = .blocked last s'' ∧
        BeforePairedStep target ready bound t' s'' ∧
        eraseInternalEvents (traceBefore ++ last) = eraseInternalEvents output) :
    StutteringSimulation target source where
  related := BeforePairedStep target ready bound
  rank := prefixRank target ready bound
  continuing := by
    intro t s paired output t' step
    obtain ⟨⟨next, boundAt, path, atNext⟩, _⟩ := prefixRank_spec paired
    generalize prefixRank target ready bound t s = length at boundAt path
    cases length with
    | zero =>
      have same : next = t := quiet_zero path
      subst next
      obtain ⟨n, trace, following, positive, sourcePath, related, events⟩ := advance atNext step
      exact ⟨n, trace, following, sourcePath, related, events, by omega⟩
    | succ n =>
      obtain ⟨first, runs, tail⟩ := quiet_first path
      obtain ⟨events, same⟩ := TracedStep.next.inj (step.symm.trans runs)
      subst output
      subst first
      have remainder : PairedAtLength target ready bound t' s n :=
        ⟨next, Nat.le_trans (Nat.le_succ _) boundAt, tail, atNext⟩
      have related : BeforePairedStep target ready bound t' s := ⟨n, remainder⟩
      exact ⟨0, [], s, .nil _, related, rfl,
        fun _ => Nat.lt_succ_of_le ((prefixRank_spec related).2 n remainder)⟩
  finished := by
    intro t s paired output final step
    obtain ⟨⟨next, _, path, atNext⟩, _⟩ := prefixRank_spec paired
    generalize prefixRank target ready bound t s = length at path
    cases length with
    | zero =>
      have same : next = t := quiet_zero path
      subst next
      exact finish atNext step
    | succ n =>
      obtain ⟨_, runs, _⟩ := quiet_first path
      cases step.symm.trans runs
  suspended := by
    intro t s paired output t' step
    obtain ⟨⟨next, _, path, atNext⟩, _⟩ := prefixRank_spec paired
    generalize prefixRank target ready bound t s = length at path
    cases length with
    | zero =>
      have same : next = t := quiet_zero path
      subst next
      exact suspend atNext step
    | succ n =>
      obtain ⟨_, runs, _⟩ := quiet_first path
      cases step.symm.trans runs

theorem target_prefix_rank_bound {target : StepFn T} {ready : T → S → Prop} (bound : Nat)
    (current : T) (source : S) :
    prefixRank target ready bound current source ≤ bound := by
  classical
  by_cases paired : BeforePairedStep target ready bound current source
  · obtain ⟨⟨_, bounded, _, _⟩, _⟩ := prefixRank_spec paired
    exact bounded
  · have absent : ¬ ∃ n, PairedAtLength target ready bound current source n := paired
    rw [prefixRank, dite_eq_right absent]
    exact Nat.zero_le _

/-- A segment from a stuck state is empty. -/
theorem Segment.of_stuck {T : Type} {next : StepFn T} {a b : T} {n : Nat} {trace : Trace}
    (path : Segment next a n trace b) (stuck : next a = .stuck) : a = b := by
  cases path with
  | nil => rfl
  | cons first _ =>
    rw [stuck] at first
    cases first

/-- A target state before a paired point that is stuck is itself the paired point: the prefix
only takes `.next` steps. -/
theorem BeforePairedStep.stuck_ready {T S : Type} {next : StepFn T} {ready : T → S → Prop} {bound : Nat}
    {t : T} {s : S} (paired : BeforePairedStep next ready bound t s) (stuck : next t = .stuck) : ready t s := by
  obtain ⟨_, _, _, path, atNext⟩ := paired
  have same := Segment.of_stuck path stuck
  subst same
  exact atNext

end BeamcProofs.Opt.FullPassSound.Licm
