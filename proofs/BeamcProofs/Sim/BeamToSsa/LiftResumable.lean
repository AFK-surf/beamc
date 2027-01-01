import BeamcProofs.Sim.BeamToSsa.LiftReverse
import BeamcProofs.Refine.Resumable
import BeamcProofs.Refine.SyncCommutes

/-!
# The lift hop from checked lifter sites

`LiftReverse.CoupledCoverage` describes the lifted program by the source: every source step is
matched by a span of target steps (`ContinuingSite`, with one group of visible events), and every
source stop is matched by a quiet target prelude and the same stop (`StopSite`). That gives
trace refinement from one entry (`LiftReverse.folded_refines_coupled`), not a hop of the chain.

This file turns such a coverage into a `ResumableHop` from the lifted program to the BEAM source.
It is the target-driven reading of the same spans: a target state inside a span is related to the
source state before the span until the span's visible group is emitted, and to the state after it
from then on. A target step that moves the source by no step either stays inside a span or inside a
stop prelude, and the rank (target steps to the next source step) decreases.

A suspension resumes from a fresh pair of entries, and the coverage of that pair is supplied by the
family (`ResumableCoverage.resumes`), because `Reachable` does not cross a suspension.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftResumable

open Spec FullMachine LiftMixed LiftReverse
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps Reachable)
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Top (ResumableHop ResumableHopSyncAt drainState resumeStep)
open Aeneas Aeneas.Std Result BeamcCore.Opt

/-- A family of coupled coverages, closed under resumption. `Entry e l` names the pairs of
entries the family covers. A suspension reached from a covered pair resumes at a covered pair. -/
structure ResumableCoverage (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (runtime : Runtime World)
    (source : LiftGuard.SourceProgram) (target : LiftSsaExt.Program) where
  Entry : State World → State World → Prop
  cover : ∀ {e l}, Entry e l → CoupledCoverage core runtime source target e l
  resumes : ∀ {e l} (entry : Entry e l) {s t : State World} {events : Trace} {sourceWait : State World}
      {setup raw : Trace} {atEnd resumed : State World},
    Reachable (LiftGuard.sourceStep runtime source) e s →
    Reachable (LiftSsaExt.step runtime target) l t →
    (cover entry).related s t →
    LiftGuard.sourceStep runtime source s = .blocked events sourceWait →
    Steps (LiftSsaExt.step runtime target) t setup atEnd →
    LiftSsaExt.step runtime target atEnd = .blocked raw resumed →
    Entry sourceWait resumed

section

variable {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {runtime : Runtime World} {source : LiftGuard.SourceProgram}
  {target : LiftSsaExt.Program}

set_option hygiene false in
local notation "src" => LiftGuard.sourceStep runtime source
set_option hygiene false in
local notation "tgt" => LiftSsaExt.step runtime target

/-! ## Segments of a deterministic step function -/

private theorem segment_of_steps {step : State World → TracedStep (State World)}
    {s t : State World} {trace : Trace} (steps : Steps step s trace t) :
    ∃ n, Segment step s n trace t := by
  induction steps with
  | refl => exact ⟨0, .nil _⟩
  | next first _ ih =>
    obtain ⟨n, rest⟩ := ih
    exact ⟨n + 1, .cons first rest⟩

private theorem steps_of_segment {step : State World → TracedStep (State World)}
    {s t : State World} {n : Nat} {trace : Trace} (segment : Segment step s n trace t) :
    Steps step s trace t := by
  induction segment with
  | nil => exact .refl _
  | cons first _ ih => exact .next first ih

/-- Determinism: two segments of the same length from one state agree. -/
private theorem segment_unique {step : State World → TracedStep (State World)}
    {a b c : State World} {n : Nat} {p q : Trace}
    (first : Segment step a n p b) (second : Segment step a n q c) : p = q ∧ b = c := by
  induction first generalizing q c with
  | nil =>
    cases second
    exact ⟨rfl, rfl⟩
  | cons ran _ ih =>
    cases second with
    | cons next rest =>
      obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic ran next
      obtain ⟨rfl, rfl⟩ := ih rest
      exact ⟨rfl, rfl⟩

/-- A segment splits at every intermediate length. -/
private theorem segment_split {step : State World → TracedStep (State World)}
    {a b : State World} {n k : Nat} {trace : Trace}
    (segment : Segment step a n trace b) (within : k ≤ n) :
    ∃ pre mid post, Segment step a k pre mid ∧ Segment step mid (n - k) post b ∧
      trace = pre ++ post := by
  induction segment generalizing k with
  | nil =>
    have : k = 0 := by omega
    subst k
    exact ⟨[], _, [], .nil _, .nil _, rfl⟩
  | @cons start head mid n tail stop first rest ih =>
    cases k with
    | zero => exact ⟨[], start, head ++ tail, .nil _, by simpa using Segment.cons first rest, rfl⟩
    | succ k =>
      obtain ⟨pre, middle, post, before, after, eq⟩ := ih (k := k) (by omega)
      refine ⟨head ++ pre, middle, post, .cons first before, ?_, ?_⟩
      · simpa [Nat.add_sub_add_right] using after
      · simp [eq]

/-- One more step after a prefix. -/
private theorem segment_next {step : State World → TracedStep (State World)}
    {a m m' : State World} {k : Nat} {pre output : Trace} (prefix_ : Segment step a k pre m)
    (moves : step m = .next output m') : Segment step a (k + 1) (pre ++ output) m' := by
  have extended : Segment step m 1 output m' := by
    simpa using Segment.cons moves (.nil m')
  simpa using prefix_.append extended

/-- A state reached by a prefix of a segment, with more steps left, takes a continuing step. -/
private theorem segment_continues {step : State World → TracedStep (State World)}
    {a b m : State World} {n k : Nat} {trace pre : Trace}
    (segment : Segment step a n trace b) (inside : k < n) (prefix_ : Segment step a k pre m) :
    ∃ output m', step m = .next output m' := by
  obtain ⟨pre', mid, post, before, after, _⟩ := segment_split segment (Nat.le_of_lt inside)
  obtain ⟨rfl, rfl⟩ := segment_unique prefix_ before
  have positive : n - k = (n - k - 1) + 1 := by omega
  rw [positive] at after
  cases after with
  | cons first _ => exact ⟨_, _, first⟩

private theorem segment_run_prefix {step : State World → TracedStep (State World)}
    {a b : State World} {n : Nat} {trace : Trace} (segment : Segment step a n trace b) :
    (TracedStep.run step n a).1 = trace := by
  simpa [TracedStep.run] using congrArg Prod.fst (segment.run 0)

private theorem erase_nil : eraseInternalEvents ([] : Trace) = [] := rfl

private theorem erase_suffix {pre output whole : Trace}
    (before : eraseInternalEvents pre = []) (total : eraseInternalEvents (pre ++ output) = whole) :
    eraseInternalEvents output = whole := by
  simpa [eraseInternalEvents_append, before] using total

private theorem erase_quiet_after {pre output : Trace}
    (same : eraseInternalEvents (pre ++ output) = eraseInternalEvents pre) :
    eraseInternalEvents output = [] := by
  rw [eraseInternalEvents_append] at same
  exact List.append_right_eq_self.mp same

/-! ## Pairs and spans -/

variable (rc : ResumableCoverage core runtime source target)

/-- Two states the family relates at a span boundary, both reached from a covered entry pair. -/
def Pair (s t : State World) : Prop :=
  ∃ e l, ∃ entry : rc.Entry e l,
    Reachable src e s ∧ Reachable tgt l t ∧ (rc.cover entry).related s t

/-- A nonempty span of target steps matching the source step `s0 → s'`. The source moves at the
target step `j` (the one that emits the visible group, or the last one if the group is quiet). -/
structure Span (s0 t0 s' t' : State World) (events raw : Trace) (n j : Nat) : Prop where
  sourceStep : src s0 = .next events s'
  segment : Segment tgt t0 n raw t'
  same : eraseInternalEvents events = eraseInternalEvents raw
  index : j < n
  before : ∀ {k pre tk}, k ≤ j → Segment tgt t0 k pre tk → eraseInternalEvents pre = []
  after : ∀ {k pre tk}, j < k → k ≤ n → Segment tgt t0 k pre tk →
    eraseInternalEvents pre = eraseInternalEvents raw

/-- The source outcome at a stop and the target's, after a quiet prelude. -/
def StopMatch (outcome final : TracedStep (State World)) : Prop :=
  match outcome, final with
  | .stuck, .stuck => True
  | .done events last, .done raw last' =>
      last = last' ∧ eraseInternalEvents raw = eraseInternalEvents events
  | .blocked events sourceWait, .blocked raw resumed =>
      eraseInternalEvents raw = eraseInternalEvents events ∧ Pair rc sourceWait resumed
  | _, _ => False

/-- The relation with its rank: target steps before the source must move again. -/
inductive RelR : Nat → State World → State World → Prop
  /-- Inside a span, before the source step: related to the state before the span. -/
  | pre {s0 t0 s' t' t : State World} {events raw pre : Trace} {n j k : Nat} :
      Pair rc s0 t0 → Pair rc s' t' → Span (runtime := runtime) (source := source) (target := target)
        s0 t0 s' t' events raw n j →
      k ≤ j → Segment tgt t0 k pre t → RelR (j - k) t s0
  /-- Inside a span, after the source step: related to the state after the span. -/
  | post {s0 t0 s' t' t : State World} {events raw pre : Trace} {n j k r : Nat} :
      Span (runtime := runtime) (source := source) (target := target) s0 t0 s' t' events raw n j →
      j < k → k < n → Segment tgt t0 k pre t → RelR r t' s' → RelR (n - k + r) t s'
  /-- A source stop, matched after a quiet target prelude of `r` steps. -/
  | stop {s t atEnd : State World} {setup : Trace} {r : Nat} :
      (∀ events s', src s ≠ .next events s') →
      Segment tgt t r setup atEnd → eraseInternalEvents setup = [] →
      StopMatch rc (src s) (tgt atEnd) → RelR r t s
  /-- A source step the target does not take (an erased span). -/
  | erased {s s' t : State World} {events : Trace} :
      Pair rc s t → src s = .next events s' → eraseInternalEvents events = [] → Pair rc s' t →
      sourceRank source s' < sourceRank source s → RelR 0 t s

/-! ## Reading a pair -/

/-- The source moves at one target step of a nonempty span. -/
private theorem span_index {s0 t0 s' t' : State World} {events raw : Trace} {n : Nat}
    (step : src s0 = .next events s') (segment : Segment tgt t0 n raw t')
    (same : eraseInternalEvents events = eraseInternalEvents raw) (positive : 0 < n)
    (cuts : ∀ k ≤ n, eraseInternalEvents (TracedStep.run tgt k t0).1 = [] ∨
      eraseInternalEvents (TracedStep.run tgt k t0).1 = eraseInternalEvents raw) :
    ∃ j, Span (runtime := runtime) (source := source) (target := target)
      s0 t0 s' t' events raw n j := by
  by_cases quiet : eraseInternalEvents raw = []
  · refine ⟨n - 1, step, segment, same, by omega, ?_, ?_⟩
    · intro k pre tk within prefix_
      obtain ⟨_, _, _, before, _, eq⟩ := segment_split segment (by omega : k ≤ n)
      obtain ⟨rfl, rfl⟩ := segment_unique prefix_ before
      have := congrArg eraseInternalEvents eq
      rw [eraseInternalEvents_append, quiet] at this
      exact List.append_eq_nil_iff.mp this.symm |>.1
    · intro k pre tk _ within prefix_
      obtain ⟨_, _, _, before, _, eq⟩ := segment_split segment within
      obtain ⟨rfl, rfl⟩ := segment_unique prefix_ before
      have := congrArg eraseInternalEvents eq
      rw [eraseInternalEvents_append, quiet] at this
      rw [quiet]
      exact List.append_eq_nil_iff.mp this.symm |>.1
  · have exists_full : ∃ k, k ≤ n ∧ eraseInternalEvents (TracedStep.run tgt k t0).1 =
        eraseInternalEvents raw := ⟨n, le_refl n, by rw [segment_run_prefix segment]⟩
    classical
    obtain ⟨firstLe, firstFull⟩ := Nat.find_spec exists_full
    have firstPos : 0 < Nat.find exists_full := by
      rcases Nat.eq_zero_or_pos (Nat.find exists_full) with zero | pos
      · rw [zero] at firstFull
        exact absurd firstFull.symm (by simpa [TracedStep.run, erase_nil] using quiet)
      · exact pos
    refine ⟨Nat.find exists_full - 1, step, segment, same, by omega, ?_, ?_⟩
    · intro k pre tk within prefix_
      have kn : k ≤ n := by omega
      have notFull : ¬ (k ≤ n ∧ eraseInternalEvents (TracedStep.run tgt k t0).1 =
          eraseInternalEvents raw) := Nat.find_min exists_full (by omega)
      rw [← segment_run_prefix prefix_]
      rcases cuts k kn with empty | full
      · exact empty
      · exact (notFull ⟨kn, full⟩).elim
    · intro k pre tk later within prefix_
      rw [← segment_run_prefix prefix_]
      rcases cuts k within with empty | full
      · -- The prefix up to the first full cut already shows the whole group.
        obtain ⟨p1, m1, p2, upto, _, eq⟩ := segment_split prefix_ (show Nat.find exists_full ≤ k by omega)
        rw [segment_run_prefix upto] at firstFull
        rw [segment_run_prefix prefix_, eq, eraseInternalEvents_append, firstFull] at empty
        exact (quiet (List.append_eq_nil_iff.mp empty).1).elim
      · exact full

/-- Every pair is related, with some rank. -/
private theorem pair_rel {s t : State World} (pair : Pair rc s t) : ∃ r, RelR rc r t s := by
  obtain ⟨e, l, entry, reached, targetReached, related⟩ := pair
  let coverage := rc.cover entry
  cases left : src s with
  | next events s' =>
    obtain ⟨raw, t', observed, span, related'⟩ :=
      coverage.continuing s t s' events reached targetReached related left
    have same := observed_eq observed
    have pair' : Pair rc s' t' := ⟨e, l, entry, reached.extend (Steps.next left (.refl _)),
      targetReached.extend observed.runs.2, related'⟩
    obtain ⟨n, segment, advance, cuts⟩ := Coverage.atomic span
    rcases Nat.eq_zero_or_pos n with zero | positive
    · subst n
      cases segment
      have quiet : eraseInternalEvents events = [] := by simpa [erase_nil] using same
      exact ⟨0, .erased ⟨e, l, entry, reached, targetReached, related⟩ left quiet pair'
        (Coverage.stutters (advance rfl))⟩
    · obtain ⟨j, spanJ⟩ := span_index left segment same positive cuts
      exact ⟨j - 0, .pre ⟨e, l, entry, reached, targetReached, related⟩ pair' spanJ
        (Nat.zero_le j) (.nil t)⟩
  | stuck =>
    have matched := coverage.stops s t reached targetReached related (by simp [left])
    rw [left] at matched
    cases matched with
    | stuck prelude quiet stops =>
      obtain ⟨r, segment⟩ := segment_of_steps prelude
      exact ⟨r, .stop (by simp [left]) segment quiet (by rw [left, stops]; simp only [StopMatch])⟩
  | done events final =>
    have matched := coverage.stops s t reached targetReached related (by simp [left])
    rw [left] at matched
    cases matched with
    | done prelude quiet last same =>
      obtain ⟨r, segment⟩ := segment_of_steps prelude
      exact ⟨r, .stop (by simp [left]) segment quiet (by rw [left, last]; simp only [StopMatch]; exact ⟨trivial, same⟩)⟩
  | blocked events sourceWait =>
    have matched := coverage.stops s t reached targetReached related (by simp [left])
    rw [left] at matched
    cases matched with
    | blocked prelude quiet last same =>
      obtain ⟨r, segment⟩ := segment_of_steps prelude
      have resumedEntry := rc.resumes entry reached targetReached related left prelude last
      have resumedPair : Pair rc sourceWait _ :=
        ⟨_, _, resumedEntry, ⟨[], .refl _⟩, ⟨[], .refl _⟩, (rc.cover resumedEntry).initial⟩
      exact ⟨r, .stop (by simp [left]) segment quiet (by rw [left, last]; simp only [StopMatch]; exact ⟨same, resumedPair⟩)⟩


/-! ## Steps of the related target -/

private theorem stopMatch_next {outcome : TracedStep (State World)} {output : Trace}
    {next : State World} : ¬ StopMatch rc outcome (.next output next) := by
  cases outcome <;> simp [StopMatch]

private theorem segment_prepend_one {step : State World → TracedStep (State World)}
    {s s' s1 : State World} {events trace : Trace} {m : Nat}
    (first : step s = .next events s') (rest : Segment step s' m trace s1) :
    Segment step s (m + 1) (events ++ trace) s1 := .cons first rest

/-- A continuing target step from related states. -/
private theorem rel_continuing : ∀ (rank : Nat) {r : Nat} {t s t1 : State World} {output : Trace},
    sourceRank source s = rank → RelR rc r t s → tgt t = .next output t1 →
    ∃ m trace s1 r1, Segment src s m trace s1 ∧ RelR rc r1 t1 s1 ∧
      eraseInternalEvents trace = eraseInternalEvents output ∧ (m = 0 → r1 < r) := by
  intro rank
  induction rank using Nat.strong_induction_on with
  | _ rank ih =>
  intro r t s t1 output ranked rel moves
  cases rel with
  | @pre s0 t0 s' t' _ events raw pre n j k pair pair' span within prefix_ =>
    have inside : k < n := Nat.lt_of_le_of_lt within span.index
    have extended := segment_next prefix_ moves
    have quietBefore := span.before within prefix_
    rcases Nat.lt_or_eq_of_le within with earlier | atStep
    · have quiet := span.before (Nat.succ_le_of_lt earlier) extended
      refine ⟨0, [], _, j - (k + 1), .nil _, .pre pair pair' span (Nat.succ_le_of_lt earlier) extended,
        ?_, fun _ => by omega⟩
      rw [eraseInternalEvents_append] at quiet
      exact (List.append_eq_nil_iff.mp quiet).2.symm
    · have later : j < k + 1 := by omega
      have shows := span.after later (Nat.succ_le_of_lt inside) extended
      have emitted : eraseInternalEvents events = eraseInternalEvents output := by
        rw [span.same, ← shows, eraseInternalEvents_append, quietBefore, List.nil_append]
      have sourceMoves : Segment src s 1 events s' := by
        simpa using Segment.cons span.sourceStep (.nil s')
      obtain ⟨r', rel'⟩ := pair_rel rc pair'
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt inside) with more | last
      · exact ⟨1, events, s', n - (k + 1) + r', sourceMoves,
          .post span later more extended rel', emitted, fun h => by omega⟩
      · subst last
        obtain ⟨-, rfl⟩ := segment_unique extended span.segment
        exact ⟨1, events, s', r', sourceMoves, rel', emitted, fun h => by omega⟩
  | @post s0 t0 _ t' _ events raw pre n j k r' span later inside prefix_ rel' =>
    have extended := segment_next prefix_ moves
    have shown := span.after later (Nat.le_of_lt inside) prefix_
    have still := span.after (Nat.lt_succ_of_lt later) (Nat.succ_le_of_lt inside) extended
    have quiet : eraseInternalEvents output = [] :=
      erase_quiet_after (still.trans shown.symm)
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt inside) with more | last
    · exact ⟨0, [], _, n - (k + 1) + r', .nil _, .post span (Nat.lt_succ_of_lt later) more extended rel',
        by rw [quiet, erase_nil], fun _ => by omega⟩
    · subst last
      obtain ⟨-, rfl⟩ := segment_unique extended span.segment
      exact ⟨0, [], _, r', .nil _, rel', by rw [quiet, erase_nil], fun _ => by omega⟩
  | @stop _ _ atEnd setup steps noNext prelude quiet matched =>
    cases prelude with
    | nil => exact (stopMatch_next rc (by rwa [moves] at matched)).elim
    | cons first rest =>
      obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic first moves
      rw [eraseInternalEvents_append] at quiet
      obtain ⟨quietHead, quietRest⟩ := List.append_eq_nil_iff.mp quiet
      exact ⟨0, [], s, _, .nil _, .stop noNext rest quietRest matched,
        by rw [quietHead, erase_nil], fun _ => by omega⟩
  | @erased _ s' _ events pair step quiet pair' smaller =>
    obtain ⟨r', rel'⟩ := pair_rel rc pair'
    obtain ⟨m, trace, s1, r1, path, rel1, same, _⟩ :=
      ih (sourceRank source s') (ranked ▸ smaller) rfl rel' moves
    refine ⟨m + 1, events ++ trace, s1, r1, segment_prepend_one step path, rel1, ?_, fun h => by omega⟩
    rw [eraseInternalEvents_append, quiet, List.nil_append, same]

/-- A finishing target step from related states. -/
private theorem rel_finished : ∀ (rank : Nat) {r : Nat} {t s : State World} {output : Trace}
    {final : Final}, sourceRank source s = rank → RelR rc r t s → tgt t = .done output final →
    ∃ n traceBefore last s', Segment src s n traceBefore s' ∧ src s' = .done last final ∧
      eraseInternalEvents (traceBefore ++ last) = eraseInternalEvents output := by
  intro rank
  induction rank using Nat.strong_induction_on with
  | _ rank ih =>
  intro r t s output final ranked rel ends
  cases rel with
  | pre _ _ span within prefix_ =>
    obtain ⟨_, _, moves⟩ := segment_continues span.segment (Nat.lt_of_le_of_lt within span.index) prefix_
    rw [moves] at ends; cases ends
  | post span _ inside prefix_ _ =>
    obtain ⟨_, _, moves⟩ := segment_continues span.segment inside prefix_
    rw [moves] at ends; cases ends
  | stop noNext prelude quiet matched =>
    cases prelude with
    | cons first _ => rw [first] at ends; cases ends
    | nil =>
      rw [ends] at matched
      cases outcome : src s with
      | done events last =>
        rw [outcome] at matched
        simp only [StopMatch] at matched
        obtain ⟨rfl, same⟩ := matched
        exact ⟨0, [], events, s, .nil _, outcome, by simpa using same.symm⟩
      | _ => rw [outcome] at matched; simp only [StopMatch] at matched
  | @erased _ s' _ events pair step quiet pair' smaller =>
    obtain ⟨r', rel'⟩ := pair_rel rc pair'
    obtain ⟨n, before, last, s1, path, ends1, same⟩ :=
      ih (sourceRank source s') (ranked ▸ smaller) rfl rel' ends
    refine ⟨n + 1, events ++ before, last, s1, segment_prepend_one step path, ends1, ?_⟩
    rw [List.append_assoc, eraseInternalEvents_append, quiet, List.nil_append, same]

/-- A suspending target step from related states. -/
private theorem rel_suspended : ∀ (rank : Nat) {r : Nat} {t s t' : State World} {output : Trace},
    sourceRank source s = rank → RelR rc r t s → tgt t = .blocked output t' →
    ∃ n traceBefore last s' s'', Segment src s n traceBefore s' ∧ src s' = .blocked last s'' ∧
      (∃ r', RelR rc r' t' s'') ∧
      eraseInternalEvents (traceBefore ++ last) = eraseInternalEvents output := by
  intro rank
  induction rank using Nat.strong_induction_on with
  | _ rank ih =>
  intro r t s t' output ranked rel waits
  cases rel with
  | pre _ _ span within prefix_ =>
    obtain ⟨_, _, moves⟩ := segment_continues span.segment (Nat.lt_of_le_of_lt within span.index) prefix_
    rw [moves] at waits; cases waits
  | post span _ inside prefix_ _ =>
    obtain ⟨_, _, moves⟩ := segment_continues span.segment inside prefix_
    rw [moves] at waits; cases waits
  | stop noNext prelude quiet matched =>
    cases prelude with
    | cons first _ => rw [first] at waits; cases waits
    | nil =>
      rw [waits] at matched
      cases outcome : src s with
      | blocked events sourceWait =>
        rw [outcome] at matched
        simp only [StopMatch] at matched
        obtain ⟨same, pair⟩ := matched
        exact ⟨0, [], events, s, sourceWait, .nil _, outcome, pair_rel rc pair, by simpa using same.symm⟩
      | _ => rw [outcome] at matched; simp only [StopMatch] at matched
  | @erased _ s' _ events pair step quiet pair' smaller =>
    obtain ⟨r', rel'⟩ := pair_rel rc pair'
    obtain ⟨n, before, last, s1, s2, path, waits1, rel2, same⟩ :=
      ih (sourceRank source s') (ranked ▸ smaller) rfl rel' waits
    refine ⟨n + 1, events ++ before, last, s1, s2, segment_prepend_one step path, waits1, rel2, ?_⟩
    rw [List.append_assoc, eraseInternalEvents_append, quiet, List.nil_append, same]

/-- The target is stuck only where the source gets stuck. -/
private theorem rel_stuck : ∀ (rank : Nat) {r : Nat} {t s : State World},
    sourceRank source s = rank → RelR rc r t s → tgt t = .stuck →
    ∃ n trace s', Segment (resumeStep src) s n trace s' ∧ src s' = .stuck := by
  intro rank
  induction rank using Nat.strong_induction_on with
  | _ rank ih =>
  intro r t s ranked rel stuck
  cases rel with
  | pre _ _ span within prefix_ =>
    obtain ⟨_, _, moves⟩ := segment_continues span.segment (Nat.lt_of_le_of_lt within span.index) prefix_
    rw [moves] at stuck; cases stuck
  | post span _ inside prefix_ _ =>
    obtain ⟨_, _, moves⟩ := segment_continues span.segment inside prefix_
    rw [moves] at stuck; cases stuck
  | stop noNext prelude quiet matched =>
    cases prelude with
    | cons first _ => rw [first] at stuck; cases stuck
    | nil =>
      rw [stuck] at matched
      cases outcome : src s with
      | stuck => exact ⟨0, [], s, .nil _, outcome⟩
      | _ => rw [outcome] at matched; simp only [StopMatch] at matched
  | @erased _ s' _ events pair step quiet pair' smaller =>
    obtain ⟨r', rel'⟩ := pair_rel rc pair'
    obtain ⟨n, trace, s1, path, stops⟩ := ih (sourceRank source s') (ranked ▸ smaller) rfl rel' stuck
    exact ⟨n + 1, events ++ trace, s1, .cons (BeamcProofs.Top.resumeStep_next step) path, stops⟩

/-! ## The hop -/

open Classical in
/-- The target-driven simulation of a resumable coverage. -/
noncomputable def ResumableCoverage.simulation :
    StutteringSimulation (LiftSsaExt.step runtime target) (LiftGuard.sourceStep runtime source) where
  related t s := ∃ r, RelR rc r t s
  rank t s := if h : ∃ r, RelR rc r t s then Nat.find h else 0
  continuing := by
    intro t s related output t1 moves
    have least := Nat.find_spec related
    obtain ⟨m, trace, s1, r1, path, rel1, same, decreases⟩ :=
      rel_continuing rc _ rfl least moves
    refine ⟨m, trace, s1, path, ⟨r1, rel1⟩, same, fun zero => ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true ⟨r1, rel1⟩), dite_eq_left_of_eq_true (eq_true related)]
    exact Nat.lt_of_le_of_lt (Nat.find_min' _ rel1) (decreases zero)
  finished := by
    intro t s related output final ends
    obtain ⟨r, rel⟩ := related
    exact rel_finished rc _ rfl rel ends
  suspended := by
    intro t s related output t' waits
    obtain ⟨r, rel⟩ := related
    exact rel_suspended rc _ rfl rel waits

/-- **The lift hop from a resumable coverage**: the lifted program refines the BEAM source from any
covered pair of entries, resumably. -/
noncomputable def ResumableCoverage.hop {e l : State World} (entry : rc.Entry e l) :
    ResumableHop (LiftSsaExt.step runtime target) (LiftGuard.sourceStep runtime source) l e :=
  ResumableHop.ofStuttering (rc.simulation)
    (pair_rel rc ⟨e, l, entry, ⟨[], .refl _⟩, ⟨[], .refl _⟩, (rc.cover entry).initial⟩)
    (fun related stuck => by
      obtain ⟨_, rel⟩ := related
      exact rel_stuck rc _ rfl rel stuck)

/-- Guarded `SyncStep`-commuting wrapper around `ResumableCoverage.hop` (leaves `rc.hop`
untouched). -/
noncomputable def ResumableCoverage.hopSyncAt {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {canSyncTgt canSyncSrc : State World → Prop}
    {e l : State World} (entry : rc.Entry e l)
    (hpid : ∀ {t s}, (rc.hop entry).sim.related t s → canSyncTgt t → t.process.pid = s.process.pid)
    (hworld : ∀ {t s}, (rc.hop entry).sim.related t s → canSyncTgt t → t.process.world = s.process.world)
    (hcs : ∀ {t s}, (rc.hop entry).sim.related t s → canSyncTgt t → canSyncSrc s)
    (hdrain : ∀ {t s pending w'}, (rc.hop entry).sim.related t s → canSyncTgt t →
      SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' →
      (rc.hop entry).sim.related (drainState t pending w') (drainState s pending w')) :
    ResumableHopSyncAt runtime commutes drainPrefix canSyncTgt canSyncSrc
      (LiftSsaExt.step runtime target) (LiftGuard.sourceStep runtime source) l e where
  hop := rc.hop entry
  sync := ⟨hpid, hworld, hcs, hdrain⟩

/-- A single coupled coverage with no suspension is a resumable coverage of its one entry pair. -/
def ResumableCoverage.ofNoSuspension {e l : State World}
    (coverage : CoupledCoverage core runtime source target e l)
    (neverBlocks : ∀ s, Reachable src e s → ∀ events s', src s ≠ .blocked events s') :
    ResumableCoverage core runtime source target where
  Entry a b := a = e ∧ b = l
  cover := fun ⟨ha, hb⟩ => ha ▸ hb ▸ coverage
  resumes := by
    rintro _ _ ⟨rfl, rfl⟩ s t events sourceWait setup raw atEnd resumed reached _ _ blocked
    exact (neverBlocks s reached events sourceWait blocked).elim

end

/-! ## Runs that end without suspension

A target run that reaches a final step after quiet steps, matched by a source run to the same
final outcome, is a hop. The relation is "the source is at its start, the target is on its quiet
path"; the rank is the number of quiet target steps left. This covers the straight-line functions
of F0, where neither side suspends and the source moves only at the end. -/

section QuietRun

variable {S T : Type} {target : StepFn T} {source : StepFn S}

/-- The target, from `t`, takes `r` quiet steps to `stop`. -/
def QuietTo (target : StepFn T) (stop : T) (r : Nat) (t : T) : Prop :=
  ∃ trace, Segment target t r trace stop ∧ eraseInternalEvents trace = []

private theorem quietTo_step {stop t t1 : T} {r : Nat} {output : Trace} {final : Final} {last : Trace}
    (ends : target stop = .done last final) (quiet : QuietTo target stop r t)
    (moves : target t = .next output t1) :
    ∃ r', r = r' + 1 ∧ QuietTo target stop r' t1 ∧ eraseInternalEvents output = [] := by
  obtain ⟨trace, path, silent⟩ := quiet
  cases path with
  | nil => rw [ends] at moves; cases moves
  | cons first rest =>
    obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic first moves
    rw [eraseInternalEvents_append] at silent
    obtain ⟨head, tail⟩ := List.append_eq_nil_iff.mp silent
    exact ⟨_, rfl, ⟨_, rest, tail⟩, head⟩

private theorem quietTo_final {stop t : T} {r : Nat} (quiet : QuietTo target stop r t) :
    (∀ output t', target t ≠ .next output t') → t = stop := by
  intro notNext
  obtain ⟨trace, path, _⟩ := quiet
  cases path with
  | nil => rfl
  | cons first _ => exact (notNext _ _ first).elim

open Classical in
/-- **A quiet target run to the source's final outcome is a hop.** The target takes quiet steps
from `start` to `stop`, whose step is final; the source goes from `sourceStart` to the same final
outcome with the same visible events. -/
noncomputable def ResumableHop.ofQuietRun {start stop : T} {sourceStart sourceEnd : S}
    {n m : Nat} {targetTrace sourceTrace last sourceLast : Trace} {final : Final}
    (targetPath : Segment target start n targetTrace stop)
    (targetQuiet : eraseInternalEvents targetTrace = [])
    (targetEnds : target stop = .done last final)
    (sourcePath : Segment source sourceStart m sourceTrace sourceEnd)
    (sourceEnds : source sourceEnd = .done sourceLast final)
    (same : eraseInternalEvents (sourceTrace ++ sourceLast) = eraseInternalEvents last) :
    ResumableHop target source start sourceStart :=
  ResumableHop.ofStuttering
    { related := fun t s => s = sourceStart ∧ ∃ r, QuietTo target stop r t
      rank := fun t _ => if h : ∃ r, QuietTo target stop r t then Nat.find h else 0
      continuing := by
        rintro t s ⟨rfl, related⟩ output t1 moves
        have least := Nat.find_spec related
        obtain ⟨r', eq, next, quiet⟩ := quietTo_step targetEnds least moves
        refine ⟨0, [], _, .nil _, ⟨rfl, r', next⟩, by rw [quiet]; rfl, fun _ => ?_⟩
        rw [dite_eq_left_of_eq_true (eq_true ⟨r', next⟩), dite_eq_left_of_eq_true (eq_true related)]
        exact Nat.lt_of_le_of_lt (Nat.find_min' _ next) (by omega)
      finished := by
        rintro t s ⟨rfl, r, quiet⟩ output final' ends
        obtain rfl := quietTo_final quiet (fun o t' h => by rw [ends] at h; cases h)
        rw [targetEnds] at ends
        cases ends
        exact ⟨m, sourceTrace, sourceLast, sourceEnd, sourcePath, sourceEnds, same⟩
      suspended := by
        rintro t s ⟨rfl, r, quiet⟩ output t' waits
        obtain rfl := quietTo_final quiet (fun o t'' h => by rw [waits] at h; cases h)
        rw [targetEnds] at waits
        cases waits }
    ⟨rfl, n, targetTrace, targetPath, targetQuiet⟩
    (by
      rintro t s ⟨rfl, r, quiet⟩ stuck
      obtain rfl := quietTo_final quiet (fun o t' h => by rw [stuck] at h; cases h)
      rw [targetEnds] at stuck
      cases stuck)

end QuietRun

end BeamcProofs.Sim.BeamToSsa.LiftResumable
