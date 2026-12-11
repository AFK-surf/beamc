/-
# Resumable refinement: one interface for every hop of the end-to-end chain

**The authoritative conclusion is the resumed one.** Since this interface, the top-level
theorems (`compile_program_sound_x86_64` / `_aarch64`) state `NativeRefines` against
`resumeStep` of the source under the resumed safety premise `SafeFrom`, proved by
`resumable_refines_safe`. The earlier statement (raw source, `SourceSafe` up to the first block,
`DivergeMatch` with a blocking branch) is neither implied by nor implies this one: its blocking
branch forbids native events after the source blocks, while here the source can be woken up.

The end-to-end conclusion (`NativeRefines`) used to observe a process only up to its first
blocking `receive`, because each hop exported an entry-based contract (`ProgramPipelineSound`,
`LiftReverse.Coverage`, `TraceSelection`) that forgets how the states of its two sides relate
after a block. This file gives the shared interface every hop provides instead. Its core (from
`resumeStep` to `SafeHop`) lives in `Refine/Resumable.lean`, outside the backend's dependency
cone, so stage proofs can import it alone; this file adds the native hop and the consequences.

* **Scheduler resumption.** `resumeStep step` resumes a blocked run at once: a
  `.blocked trace next` step becomes `.next trace next`. `next` is the suspended state; stepping it
  again re-polls the runtime (`runtime.wait` with the updated world, `Spec/FullMachine.lean:290`),
  which is what the scheduler does when it resumes the process. A run of `resumeStep` therefore
  covers a process's whole life: wait, wake up on a message, continue.
* **One shape for every hop: `RankedSimulation`.** A state relation such that every target step
  (`edge`) is matched by source steps with the same language-level events, the rank dropping in a
  well-founded order when the source does not move, and every target end by a source run ending
  the same way. The rank is well-founded, not bounded: loops inside one SSA step run a
  data-dependent number of times.
* **Hops between deterministic semantics** (lift, optimizer stages, `lower_rt`): a
  `ResumableHop` is a ranked simulation of the resumed target by the resumed source that relates
  the two entry states (`ResumableHop.ofStuttering` builds one from a `Nat`-ranked
  `StutteringSimulation` of the raw semantics, `Opt/FullPassSound/Stuttering.lean:38`);
  `ResumableHop.trans` composes hops (relational composition, lexicographic rank). A hop also
  maps a stuck target state to a stuck source state (`stuckMatches`), so the resumed source safety
  `SafeFrom` transfers down the chain (`ResumableHop.safe`). Hops are owed only from safe sources
  (`SafeHop`): where BEAM behavior is undefined the target may do anything.
* **The native hop** (final bytes + runtime events → lowered program): a `NativeSimulation`, a
  `RankedSimulationRel` of the nondeterministic native edge relation into the resumed source's
  edges. It may lag: the native code may emit events before the source step that emits them
  together with later ones (a tail BIF call), as long as the source emits them (`realize`). A
  native process waiting for a message is a sequence of native edges that the resumed source
  matches with its re-polls.
* **Consequences.** `RankedSimulationRel.refines` derives every clause of `NativeRefines` for the
  resumed source from one native simulation plus native progress: finite prefixes (what is owed
  is emitted by the source afterwards), terminal results, and divergence (always an infinite run
  of the resumed source, so a process blocked forever is a source that re-polls forever with only
  scheduler yields; the native run is re-timed to the matched source segments, and what it owes
  occurs later on the source's run, unique because the source is a step function).
  `RankedSimulationRel.compose` composes the native hop with a deterministic one (`toRel`), so the
  whole chain is one native simulation into the source.
-/
import BeamcProofs.Top.Pipeline
import BeamcProofs.Refine.Resumable
import BeamcProofs.Refine.Compose
import BeamcProofs.Opt.FullPassSound.Shared.PassComposition

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Opt.FullPassSound (StepFn StutteringSimulation Segment InfiniteRun VisiblePrefix
  accumulated eraseRuntimeEvents eraseRuntimeEvents_append)

/-! ## The native hop -/

/-- **The interface of the native hop**: a ranked simulation of the native edges (an
instruction, a reduction check, a runtime event, a step of waiting for a message) into the edges of
a resumed source semantics, whose re-polls match a native process waiting for a message. Its rank
is well-founded, not bounded (see `RankedSimulation`). It may lag (`RankedSimulationRel`): the
native code may emit events (a tail BIF call's BIF event) before the source step that emits them
together with later ones, as long as the source does emit them (`realize`). -/
abbrev NativeSimulation {St W : Type} (edge : EventState St W → Trace → EventState St W → Prop)
    (ends : EventState St W → Trace → Final → Prop) (source : StepFn (State W)) :=
  RankedSimulationRel edge ends (stepEdge source) (stepEnds source)

/-! ## From the interface to the conclusion -/

private theorem prefix_cat {a b c : Trace} (lower : b <+: c) : a ++ b <+: a ++ c :=
  (List.prefix_append_right_inj a).mpr lower

/-- An infinite run of a step function goes through every segment from a state on it: the source
is a `StepFn`, a function, so its run from a state is unique (`InfiniteRun` fixes each step's
result as `step (states n)`).

**The top-level source must be a `StepFn`.** `refines` uses this to find what is owed on the
source's infinite run: `realize` is existential (some path emits the lag), which is enough only
because the source has a single run. A relational source would need a universal `realize` (every
run from the state emits the lag) for `diverges`. -/
private theorem infiniteRun_segment {S : Type} {step : StepFn S} {start : S} {states : Nat → S}
    {events : Nat → Trace} (run : InfiniteRun step start states events)
    {a b : S} {k : Nat} {trace : Trace} (segment : Segment step a k trace b) :
    ∀ {i : Nat}, states i = a →
      states (i + k) = b ∧ accumulated events (i + k) = accumulated events i ++ trace := by
  induction segment with
  | nil => intro i here; exact ⟨here, by simp⟩
  | @cons a head mid n tail b first rest ih =>
    intro i here
    have stepped := run.2 i
    rw [here, first] at stepped
    obtain ⟨rfl, rfl⟩ := TracedStep.next.inj stepped
    obtain ⟨reached, acc⟩ := ih (i := i + 1) rfl
    rw [show i + (n + 1) = i + 1 + n by omega]
    exact ⟨reached, by rw [acc]; simp [accumulated, List.append_assoc]⟩

section Refines

variable {St W : Type} {edge : EventState St W → Trace → EventState St W → Prop}
  {ends : EventState St W → Trace → Final → Prop} {source : StepFn (State W)}

/-! ### Re-timing an infinite native run

Along an infinite native run, choose at each native step the source segment matching it; the
source position after `i` native steps is `chain i` (a source state and what the native run owes
it). Re-timed, native step `i` emits that segment's events instead of its own: the re-timed run is
matched step by step without lag, and the native run's events are the re-timed ones followed by
the current lag, which the source emits later (`realize`). -/

/-- One native step matched: from source position `p` related at index `i`, a source segment of
`x.1` steps emitting `x.2.1` to position `x.2.2`. -/
private def Matched (sim : NativeSimulation edge ends source) (states : Nat → EventState St W)
    (events : Nat → Trace) (i : Nat) (p : State W × Trace) (x : Nat × Trace × (State W × Trace)) :
    Prop :=
  Segment source p.1 x.1 x.2.1 x.2.2.1 ∧ sim.related (states (i + 1)) x.2.2.1 x.2.2.2 ∧
    eraseRuntimeEvents (p.2 ++ events i) = eraseRuntimeEvents (x.2.1 ++ x.2.2.2) ∧
    (x.1 = 0 → sim.lt (sim.rank (states (i + 1)) x.2.2.1 x.2.2.2) (sim.rank (states i) p.1 p.2))

private theorem matched_exists (sim : NativeSimulation edge ends source)
    {states : Nat → EventState St W} {events : Nat → Trace}
    (run : ∀ n, edge (states n) (events n) (states (n + 1))) {i : Nat} {p : State W × Trace}
    (related : sim.related (states i) p.1 p.2) : ∃ x, Matched sim states events i p x := by
  obtain ⟨k, trace, s', owed', path, after, projected, drop⟩ := sim.continuing related trivial (run i)
  exact ⟨(k, trace, (s', owed')), path.toSegment, after, projected, drop⟩

/-- The source positions along an infinite native run, chosen step by step. -/
private noncomputable def chain (sim : NativeSimulation edge ends source)
    {states : Nat → EventState St W} {events : Nat → Trace}
    (run : ∀ n, edge (states n) (events n) (states (n + 1))) (start : State W)
    (initial : sim.related (states 0) start []) :
    (i : Nat) → {p : State W × Trace // sim.related (states i) p.1 p.2}
  | 0 => ⟨(start, []), initial⟩
  | i + 1 =>
    let p := chain sim run start initial i
    ⟨(Classical.choose (matched_exists sim run p.2)).2.2,
      (Classical.choose_spec (matched_exists sim run p.2)).2.1⟩

/-- The segment chosen for native step `i`. -/
private noncomputable def chosen (sim : NativeSimulation edge ends source)
    {states : Nat → EventState St W} {events : Nat → Trace}
    (run : ∀ n, edge (states n) (events n) (states (n + 1))) (start : State W)
    (initial : sim.related (states 0) start []) (i : Nat) : Nat × Trace × (State W × Trace) :=
  Classical.choose (matched_exists sim run (chain sim run start initial i).2)

section Chain

variable (sim : NativeSimulation edge ends source) {states : Nat → EventState St W}
  {events : Nat → Trace} (run : ∀ n, edge (states n) (events n) (states (n + 1)))
  (start : State W) (initial : sim.related (states 0) start [])

private theorem chosen_spec (i : Nat) :
    Matched sim states events i (chain sim run start initial i).1 (chosen sim run start initial i) :=
  Classical.choose_spec (matched_exists sim run (chain sim run start initial i).2)

private theorem chain_succ (i : Nat) :
    (chain sim run start initial (i + 1)).1 = (chosen sim run start initial i).2.2 :=
  rfl

/-- The source moves within finitely many native steps: by well-founded induction on the rank. -/
private theorem moves_eventually (i : Nat) : ∃ t, 0 < (chosen sim run start initial (i + t)).1 := by
  suffices all : ∀ r i, sim.rank (states i) (chain sim run start initial i).1.1
      (chain sim run start initial i).1.2 = r → ∃ t, 0 < (chosen sim run start initial (i + t)).1 from
    all _ i rfl
  intro r
  refine sim.wf.induction (C := fun r => ∀ i, sim.rank (states i) (chain sim run start initial i).1.1
    (chain sim run start initial i).1.2 = r → ∃ t, 0 < (chosen sim run start initial (i + t)).1) r ?_
  intro r ih i ranked
  by_cases moved : 0 < (chosen sim run start initial i).1
  · exact ⟨0, moved⟩
  · have lower := (chosen_spec sim run start initial i).2.2.2 (by omega)
    rw [ranked] at lower
    obtain ⟨t, later⟩ := ih _ lower (i + 1) (by rw [chain_succ])
    exact ⟨t + 1, by rw [show i + (t + 1) = i + 1 + t by omega]; exact later⟩

/-- The number of native steps from `i` before the source next moves (the least one). -/
private noncomputable def stall (i : Nat) : Nat :=
  Classical.choose (BeamcProofs.Opt.FullPassSound.exists_least_nat (moves_eventually sim run start initial i))

private theorem stall_spec (i : Nat) :
    0 < (chosen sim run start initial (i + stall sim run start initial i)).1 ∧
      ∀ t, 0 < (chosen sim run start initial (i + t)).1 → stall sim run start initial i ≤ t :=
  Classical.choose_spec (BeamcProofs.Opt.FullPassSound.exists_least_nat (moves_eventually sim run start initial i))

/-- The re-timed native run, as a deterministic step function on the run's index, simulated
without lag by the source: what `StutteringSimulation.infinite` consumes. -/
private noncomputable def retimed :
    StutteringSimulation (fun i => .next (chosen sim run start initial i).2.1 (i + 1)) source where
  related i s := s = (chain sim run start initial i).1.1
  rank i _ := stall sim run start initial i
  continuing := by
    intro i s related output j executed
    obtain ⟨rfl, rfl⟩ := TracedStep.next.inj executed
    subst related
    obtain ⟨segment, _, _, _⟩ := chosen_spec sim run start initial i
    refine ⟨_, _, _, segment, by rw [chain_succ], rfl, fun zero => ?_⟩
    obtain ⟨moved, _⟩ := stall_spec sim run start initial i
    have positive : stall sim run start initial i ≠ 0 := by
      intro none_
      rw [none_, Nat.add_zero] at moved
      omega
    have least := (stall_spec sim run start initial (i + 1)).2 (stall sim run start initial i - 1)
      (by rw [show i + 1 + (stall sim run start initial i - 1) = i + stall sim run start initial i by omega]
          exact moved)
    show stall sim run start initial (i + 1) < stall sim run start initial i
    omega
  finished := by
    intro i s _ output final executed
    cases executed
  suspended := by
    intro i s _ output j executed
    cases executed

/-- The native run's events are the re-timed ones followed by the current lag. -/
private theorem lag_accumulated (n : Nat) :
    eraseRuntimeEvents (accumulated events n) =
      eraseRuntimeEvents (accumulated (fun i => (chosen sim run start initial i).2.1) n) ++
        eraseRuntimeEvents (chain sim run start initial n).1.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_, _, projected, _⟩ := chosen_spec sim run start initial n
    rw [chain_succ]
    simp only [accumulated, eraseRuntimeEvents_append, List.append_assoc] at ih projected ⊢
    rw [ih, List.append_assoc, projected]

/-- The source reaches the chosen position after `n` native steps, emitting the re-timed events. -/
private theorem chain_segment (n : Nat) :
    ∃ k, Segment source start k (accumulated (fun i => (chosen sim run start initial i).2.1) n)
      (chain sim run start initial n).1.1 := by
  induction n with
  | zero => exact ⟨0, .nil start⟩
  | succ n ih =>
    obtain ⟨k, segment⟩ := ih
    obtain ⟨step, _⟩ := chosen_spec sim run start initial n
    rw [chain_succ]
    exact ⟨k + _, segment.append step⟩

end Chain

/-- **The interface gives the conclusion.** A native simulation into a source semantics, related
at the entry with nothing owed, with native progress, gives every clause of `NativeRefines`;
divergence always lands in an infinite source run. What the native run owes when it stops is
emitted by the source afterwards (`realize`), so finite native prefixes stay prefixes.

The source is a `StepFn` (deterministic): `diverges` relies on it through `infiniteRun_segment`.
Over a relational source the existential `realize` would not suffice; a universal one would. -/
theorem RankedSimulationRel.refines (sim : NativeSimulation edge ends source)
    {abi : EventABI St W} (endsIsFinal : ∀ n trace final, EventFinal abi n trace final → ends n trace final)
    {native : EventState St W} {start : State W} (related : sim.related native start [])
    (progress : ∀ trace reached, EventPath edge native trace reached →
      (∃ events next, edge reached events next) ∨ (∃ last final, EventFinal abi reached last final) ∨
        abi.failStopAt reached.cpu) :
    NativeRefines edge abi native source start where
  prefixes trace reached path := by
    obtain ⟨k, sourceTrace, s, owed, segment, same, here⟩ := sim.path_segment related path
    obtain ⟨k', more, stop, extra, outcome⟩ := sim.realized here trivial
    rw [List.nil_append] at same
    rcases outcome with covered | ⟨last, final, done, covered⟩
    · refine ⟨(k + k') + 0, ?_⟩
      rw [(segment.append extra.toSegment).run 0]
      simp only [TracedStep.run, List.append_nil]
      rw [same]
      simp only [eraseRuntimeEvents_append] at covered ⊢
      exact prefix_cat covered
    · refine ⟨(k + k') + 1, ?_⟩
      have ending : TracedStep.run source 1 stop = (last, some (.inl final)) := by
        simp [TracedStep.run, show source stop = .done last final from done]
      rw [(segment.append extra.toSegment).run 1, ending]
      dsimp only
      rw [same]
      simp only [eraseRuntimeEvents_append, List.append_assoc] at covered ⊢
      exact prefix_cat covered
  terminal trace reached last final path ended := by
    obtain ⟨k, sourceTrace, s, owed, segment, same, here⟩ := sim.path_segment related path
    obtain ⟨k', before, s', lastSource, rest, done, projected⟩ :=
      sim.finished here trivial (endsIsFinal _ _ _ ended)
    refine ⟨k + k' + 1, sourceTrace ++ before ++ lastSource, ?_, ?_⟩
    · rw [(segment.append rest.toSegment).run 1]
      simp [TracedStep.run, show source s' = .done lastSource final from done]
    · rw [List.nil_append] at same
      simp only [eraseRuntimeEvents_append, List.append_assoc] at same projected ⊢
      rw [projected, ← List.append_assoc, ← same]
  progress := progress
  diverges states events run := by
    have initial : sim.related (states 0) start [] := by
      rw [run.1]
      exact related
    obtain ⟨sourceStates, sourceEvents, sourceRun, same⟩ :=
      (retimed sim run.2 start initial).infinite (t := 0) (s := start) rfl (states := fun i => i)
        ⟨rfl, fun _ => rfl⟩
    refine .inl ⟨sourceStates, sourceEvents, sourceRun, fun visible => ?_⟩
    rw [same]
    constructor
    · rintro ⟨n, suffix, eq⟩
      refine ⟨n, suffix ++ eraseRuntimeEvents (chain sim run.2 start initial n).1.2, ?_⟩
      rw [lag_accumulated sim run.2 start initial n, eq, List.append_assoc]
    · rintro ⟨n, suffix, eq⟩
      rw [← same]
      obtain ⟨k, toChain⟩ := chain_segment sim run.2 start initial n
      obtain ⟨k', more, stop, path, outcome⟩ :=
        sim.realized (chain sim run.2 start initial n).2 trivial
      obtain ⟨reached, acc⟩ :=
        infiniteRun_segment sourceRun (toChain.append path.toSegment) (i := 0) sourceRun.1
      rcases outcome with ⟨rest, covered⟩ | ⟨last, final, done, _⟩
      · refine ⟨0 + (k + k'), suffix ++ rest, ?_⟩
        rw [acc]
        simp only [accumulated, List.nil_append, eraseRuntimeEvents_append]
        rw [← covered, ← List.append_assoc, ← lag_accumulated sim run.2 start initial n, eq,
          List.append_assoc]
      · have stepped := sourceRun.2 (0 + (k + k'))
        rw [reached, show source stop = .done last final from done] at stepped
        cases stepped

/-- **The whole chain.** A native simulation into the resumed lowered program, related at the
booted native state and the lowered entry, followed by a resumable hop from the lowered program
to the source (the composite of `lower_rt`, the optimizer stages and the lift, by
`ResumableHop.trans`), gives `NativeRefines` against the **resumed** source: the process is
covered across every block and wake-up, not only up to its first block. -/
theorem resumable_refines {middle source : StepFn (State W)}
    (native : NativeSimulation edge ends (resumeStep middle))
    {middleStart start : State W} (hop : ResumableHop middle source middleStart start)
    {abi : EventABI St W} (endsIsFinal : ∀ n trace final, EventFinal abi n trace final → ends n trace final)
    {nativeStart : EventState St W} (related : native.related nativeStart middleStart [])
    (progress : ∀ trace reached, EventPath edge nativeStart trace reached →
      (∃ events next, edge reached events next) ∨ (∃ last final, EventFinal abi reached last final) ∨
        abi.failStopAt reached.cpu) :
    NativeRefines edge abi nativeStart (resumeStep source) start :=
  (RankedSimulationRel.compose hop.sim.toRel native middleStart fun _ => trivial).refines endsIsFinal
    ⟨(middleStart, [], []), related, ⟨rfl, hop.initial⟩, rfl⟩ progress

/-- **The whole chain, with source safety** (the form the obligations use). The native hop only
has to be given where the lowered program never gets stuck, which follows from the source's
safety through the hop (`ResumableHop.safe`). -/
theorem resumable_refines_safe {middle source : StepFn (State W)}
    {middleStart start : State W} (hop : ResumableHop middle source middleStart start)
    (safe : SafeFrom source start)
    {nativeStart : EventState St W}
    (native : SafeFrom middle middleStart →
      ∃ sim : NativeSimulation edge ends (resumeStep middle), sim.related nativeStart middleStart [])
    {abi : EventABI St W} (endsIsFinal : ∀ n trace final, EventFinal abi n trace final → ends n trace final)
    (progress : SafeFrom middle middleStart → ∀ trace reached, EventPath edge nativeStart trace reached →
      (∃ events next, edge reached events next) ∨ (∃ last final, EventFinal abi reached last final) ∨
        abi.failStopAt reached.cpu) :
    NativeRefines edge abi nativeStart (resumeStep source) start := by
  obtain ⟨sim, related⟩ := native (hop.safe safe)
  exact resumable_refines sim hop endsIsFinal related (progress (hop.safe safe))

end Refines

end BeamcProofs.Top
