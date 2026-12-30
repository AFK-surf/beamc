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
  again re-polls the runtime (`Runtime.waitIn` from the updated process: one more look),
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
import BeamcProofs.Refine.Strip
import BeamcProofs.Refine.Compose
import BeamcProofs.Opt.FullPassSound.Shared.PassComposition

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Opt.FullPassSound (StepFn StutteringSimulation Segment InfiniteRun VisiblePrefix
  accumulated eraseInternalEvents eraseInternalEvents_append)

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
    eraseInternalEvents (p.2 ++ events i) = eraseInternalEvents (x.2.1 ++ x.2.2.2) ∧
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
    eraseInternalEvents (accumulated events n) =
      eraseInternalEvents (accumulated (fun i => (chosen sim run start initial i).2.1) n) ++
        eraseInternalEvents (chain sim run start initial n).1.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_, _, projected, _⟩ := chosen_spec sim run start initial n
    rw [chain_succ]
    simp only [accumulated, eraseInternalEvents_append, List.append_assoc] at ih projected ⊢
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
        abi.failStopAt reached.cpu ∨ ∃ e, abi.envEndAt reached.cpu reached.world e) :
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
      simp only [eraseInternalEvents_append] at covered ⊢
      exact prefix_cat covered
    · refine ⟨(k + k') + 1, ?_⟩
      have ending : TracedStep.run source 1 stop = (last, some (.inl final)) := by
        simp [TracedStep.run, show source stop = .done last final from done]
      rw [(segment.append extra.toSegment).run 1, ending]
      dsimp only
      rw [same]
      simp only [eraseInternalEvents_append, List.append_assoc] at covered ⊢
      exact prefix_cat covered
  terminal trace reached last final path ended := by
    obtain ⟨k, sourceTrace, s, owed, segment, same, here⟩ := sim.path_segment related path
    obtain ⟨k', before, s', lastSource, rest, done, projected⟩ :=
      sim.finished here trivial (endsIsFinal _ _ _ ended)
    refine ⟨k + k' + 1, sourceTrace ++ before ++ lastSource, ?_, ?_⟩
    · rw [(segment.append rest.toSegment).run 1]
      simp [TracedStep.run, show source s' = .done lastSource final from done]
    · rw [List.nil_append] at same
      simp only [eraseInternalEvents_append, List.append_assoc] at same projected ⊢
      rw [projected, ← List.append_assoc, ← same]
  progress trace reached path := progress trace reached path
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
      refine ⟨n, suffix ++ eraseInternalEvents (chain sim run.2 start initial n).1.2, ?_⟩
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
        simp only [accumulated, List.nil_append, eraseInternalEvents_append]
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
        abi.failStopAt reached.cpu ∨ ∃ e, abi.envEndAt reached.cpu reached.world e) :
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
        abi.failStopAt reached.cpu ∨ ∃ e, abi.envEndAt reached.cpu reached.world e) :
    NativeRefines edge abi nativeStart (resumeStep source) start := by
  obtain ⟨sim, related⟩ := native (hop.safe safe)
  exact resumable_refines sim hop endsIsFinal related (progress (hop.safe safe))

end Refines


/-! ## The conclusion up to exit stack traces (`SCOPE-STACKTRACE`)

The native exit carries the stack trace beamrt captured; the source's is the raise operand
(`Refine/Strip.lean`). The top-level theorems therefore conclude `NativeRefinesObs`: `NativeRefines`
of the stripped native edges and ABI against the stripped resumed source, so both sides of every
clause are compared with exit stack traces dropped (and nothing else: `Exception.strip_ne_of_reason`).
The native hop owes a simulation between the stripped semantics; an exact one gives it
(`NativeSimulation.strip`). -/

/-- The ABI with the stack traces of exits dropped; the exact exit is kept as a witness. -/
def _root_.BeamcProofs.Sim.EventABI.strip {St W : Type} (abi : EventABI St W) : EventABI St W :=
  { abi with exitAt := fun s e => ∃ e', abi.exitAt s e' ∧ e = e'.strip }

theorem eventFinal_strip {St W : Type} (abi : EventABI St W) :
    EventFinal abi.strip = stripEnds (EventFinal abi) := by
  funext n trace final
  apply propext
  constructor
  · rintro (⟨⟨e', exits, rfl⟩, alive⟩ | ⟨returns, alive⟩)
    · exact ⟨_, _, .exited exits alive, rfl, rfl⟩
    · exact ⟨_, _, .returned returns alive, rfl, rfl⟩
  · rintro ⟨raw, f, (⟨exits, alive⟩ | ⟨returns, alive⟩), rfl, rfl⟩
    · exact .exited ⟨_, exits, rfl⟩ alive
    · exact .returned returns alive

theorem _root_.BeamcProofs.Sim.EventPath.strip {S : Type} {edge : S → Trace → S → Prop} {a b : S} {trace : Trace}
    (path : EventPath edge a trace b) : EventPath (stripEdge edge) a (trace.map Event.strip) b := by
  induction path with
  | refl => exact .refl _
  | step first _ ih =>
    rw [List.map_append]
    exact .step ⟨_, first, rfl⟩ ih

theorem _root_.BeamcProofs.Sim.EventPath.unstrip {S : Type} {edge : S → Trace → S → Prop} {a b : S} {trace : Trace}
    (path : EventPath (stripEdge edge) a trace b) :
    ∃ raw, EventPath edge a raw b ∧ trace = raw.map Event.strip := by
  induction path with
  | refl => exact ⟨[], .refl _, rfl⟩
  | step first _ ih =>
    obtain ⟨head, step, rfl⟩ := first
    obtain ⟨tail, rest, rfl⟩ := ih
    exact ⟨head ++ tail, .step step rest, by simp⟩

/-- **The conclusion, up to exit stack traces**: `NativeRefines` with every native and source
exit compared without its stack trace (`SCOPE-STACKTRACE`). -/
abbrev NativeRefinesObs {St W : Type} (edge : EventState St W → Trace → EventState St W → Prop)
    (abi : EventABI St W) (native : EventState St W) (source : StepFn (State W)) (start : State W) :
    Prop :=
  NativeRefines (stripEdge edge) abi.strip native (resumeStep (stripStep source)) start

/-- An exact native simulation gives one between the stripped semantics; the stripped lag is the
exact lag stripped (`NativeSimulation.strip_related`). -/
noncomputable def NativeSimulation.strip {St W : Type}
    {edge : EventState St W → Trace → EventState St W → Prop} {abi : EventABI St W}
    {middle : StepFn (State W)}
    (sim : NativeSimulation edge (EventFinal abi) (resumeStep middle)) :
    NativeSimulation (stripEdge edge) (EventFinal abi.strip) (resumeStep (stripStep middle)) :=
  (RankedSimulationRel.strip sim).mono id
    (fun ended => by rw [eventFinal_strip] at ended; exact ended)
    (fun step => by
      show resumeStep (stripStep middle) _ = _
      rw [resumeStep_stripStep]; exact stripStep_next.mpr step)
    (fun done => by
      show resumeStep (stripStep middle) _ = _
      rw [resumeStep_stripStep]
      obtain ⟨raw, f, ended, rfl, rfl⟩ := done
      exact stripStep_done.mpr ⟨raw, f, ended, rfl, rfl⟩)

theorem NativeSimulation.strip_related {St W : Type}
    {edge : EventState St W → Trace → EventState St W → Prop} {abi : EventABI St W}
    {middle : StepFn (State W)}
    (sim : NativeSimulation edge (EventFinal abi) (resumeStep middle)) {native : EventState St W}
    {s : State W} (related : sim.related native s []) : (NativeSimulation.strip sim).related native s [] :=
  ⟨[], related, rfl⟩

theorem SafeFrom.of_stripStep {S : Type} {step : StepFn S} {start : S}
    (safe : SafeFrom (BeamcProofs.Top.stripStep step) start) : SafeFrom step start := by
  intro n trace s segment stuck
  have stripped := segment.strip
  rw [← resumeStep_stripStep] at stripped
  exact safe n _ s stripped (stripStep_stuck.mpr stuck)

/-- **The whole chain, up to exit stack traces**: the deterministic hops are stripped
(`ResumableHop.strip`), the native hop is owed between the stripped semantics, and native progress
on the exact edges gives it on the stripped ones. -/
theorem resumable_refines_safe_obs {St W : Type}
    {edge : EventState St W → Trace → EventState St W → Prop} {abi : EventABI St W}
    {middle source : StepFn (State W)}
    {middleStart start : State W} (hop : ResumableHop middle source middleStart start)
    (safe : SafeFrom source start)
    {nativeStart : EventState St W}
    (native : SafeFrom middle middleStart →
      ∃ sim : NativeSimulation (stripEdge edge) (EventFinal abi.strip) (resumeStep (stripStep middle)),
        sim.related nativeStart middleStart [])
    (progress : SafeFrom middle middleStart → ∀ trace reached, EventPath edge nativeStart trace reached →
      (∃ events next, edge reached events next) ∨ (∃ last final, EventFinal abi reached last final) ∨
        abi.failStopAt reached.cpu ∨ ∃ e, abi.envEndAt reached.cpu reached.world e) :
    NativeRefinesObs edge abi nativeStart source start := by
  refine resumable_refines_safe hop.strip safe.stripStep
    (fun safeMid => native safeMid.of_stripStep) (fun _ _ _ ended => ended) ?_
  intro safeMid trace reached path
  obtain ⟨raw, rawPath, rfl⟩ := path.unstrip
  rcases progress safeMid.of_stripStep raw reached rawPath with ⟨events, next, step⟩ | ⟨last, final, ended⟩ | stop
  · exact .inl ⟨_, next, events, step, rfl⟩
  · refine .inr (.inl ⟨last.map Event.strip, final.strip, ?_⟩)
    rw [eventFinal_strip]
    exact ⟨last, final, ended, rfl, rfl⟩
  · exact .inr (.inr stop)


/-! ## The new conclusion is weaker than the old one -/

theorem run_stripStep {S : Type} (step : StepFn S) (fuel : Nat) (s : S) :
    TracedStep.run (stripStep step) fuel s =
      ((TracedStep.run step fuel s).1.map Event.strip,
        (TracedStep.run step fuel s).2.map (Sum.map Final.strip id)) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    simp only [TracedStep.run, stripStep]
    cases h : step s with
    | next tr t =>
      simp only [TracedStep.strip, ih]
      generalize TracedStep.run step fuel t = r
      rcases r with ⟨a, b⟩
      simp
    | done tr f => simp [TracedStep.strip]
    | blocked tr t => simp [TracedStep.strip]
    | stuck => simp [TracedStep.strip]

private theorem accumulated_map_strip (events : Nat → Trace) (n : Nat) :
    BeamcProofs.Opt.FullPassSound.accumulated (fun i => (events i).map Event.strip) n =
      (BeamcProofs.Opt.FullPassSound.accumulated events n).map Event.strip := by
  induction n with
  | zero => rfl
  | succ n ih => simp [BeamcProofs.Opt.FullPassSound.accumulated, ih, List.map_append]

private theorem visiblePrefix_strip_iff (events : Nat → Trace) (visible : Trace) :
    VisiblePrefix (fun i => (events i).map Event.strip) visible ↔
      ∃ n suffix, (eraseInternalEvents (BeamcProofs.Opt.FullPassSound.accumulated events n)).map
        Event.strip = visible ++ suffix := by
  unfold VisiblePrefix
  simp only [accumulated_map_strip, eraseInternalEvents_map_strip]

/-- Visible prefixes of the stripped events are the stripped visible prefixes. -/
private theorem visiblePrefix_strip_of {a : Nat → Trace} {P : Trace → Prop}
    (agree : ∀ visible, VisiblePrefix a visible ↔ P visible) (visible : Trace)
    (seen : VisiblePrefix (fun i => (a i).map Event.strip) visible) :
    ∃ w, P w ∧ visible <+: w.map Event.strip := by
  obtain ⟨n, suffix, eq⟩ := (visiblePrefix_strip_iff a visible).mp seen
  exact ⟨_, (agree _).mp ⟨n, [], by simp⟩, ⟨suffix, eq.symm⟩⟩

private theorem visiblePrefix_strip_to {a : Nat → Trace} {P : Trace → Prop}
    (agree : ∀ visible, VisiblePrefix a visible ↔ P visible) {visible w : Trace}
    (holds : P w) (le : visible <+: w.map Event.strip) :
    VisiblePrefix (fun i => (a i).map Event.strip) visible := by
  obtain ⟨n, suffix, eq⟩ := (agree w).mpr holds
  obtain ⟨rest, hrest⟩ := le
  refine (visiblePrefix_strip_iff a _).mpr ⟨n, rest ++ suffix.map Event.strip, ?_⟩
  rw [eq, List.map_append, ← hrest, List.append_assoc]

/-- **The stack-trace-free conclusion is implied by the exact one**: `NativeRefinesObs` (what the
top theorems conclude since `SCOPE-STACKTRACE`) is weaker than `NativeRefines` against the exact
semantics (what they concluded before). -/
theorem NativeRefines.obs {St W : Type} {edge : EventState St W → Trace → EventState St W → Prop}
    {abi : EventABI St W} {native : EventState St W} {source : StepFn (State W)} {start : State W}
    (exact : NativeRefines edge abi native (resumeStep source) start) :
    NativeRefinesObs edge abi native source start := by
  have runEq := fun fuel => run_stripStep (resumeStep source) fuel start
  rw [← resumeStep_stripStep] at runEq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro trace reached path
    obtain ⟨raw, rawPath, rfl⟩ := path.unstrip
    obtain ⟨fuel, le⟩ := exact.prefixes raw reached rawPath
    exact ⟨fuel, by rw [runEq]; exact erase_strip_prefix le⟩
  · intro trace reached last final path ended
    obtain ⟨raw, rawPath, rfl⟩ := path.unstrip
    rw [eventFinal_strip] at ended
    obtain ⟨rawLast, f, ended, rfl, rfl⟩ := ended
    obtain ⟨fuel, events, run, eq⟩ := exact.terminal raw reached rawLast f rawPath ended
    refine ⟨fuel, events.map Event.strip, by rw [runEq, run]; rfl, ?_⟩
    rw [← List.map_append]
    exact erase_strip_congr eq
  · intro trace reached path
    obtain ⟨raw, rawPath, rfl⟩ := path.unstrip
    rcases exact.progress raw reached rawPath with ⟨events, next, step⟩ | ⟨last, final, ended⟩ | stop
    · exact .inl ⟨_, next, events, step, rfl⟩
    · refine .inr (.inl ⟨last.map Event.strip, final.strip, ?_⟩)
      rw [eventFinal_strip]
      exact ⟨last, final, ended, rfl, rfl⟩
    · exact .inr (.inr stop)
  · intro states events run
    obtain ⟨run0, runSteps⟩ := run
    have edges : ∀ n, ∃ r, edge (states n) r (states (n + 1)) ∧ events n = r.map Event.strip :=
      fun n => runSteps n
    choose raw rawEdge rawEq using edges
    have eventsEq : events = fun n => (raw n).map Event.strip := funext rawEq
    subst eventsEq
    rcases exact.diverges states raw ⟨run0, rawEdge⟩ with
      ⟨originStates, originEvents, origin, agree⟩ | ⟨blocked, blocks, agree⟩
    · refine .inl ⟨originStates, fun n => (originEvents n).map Event.strip, ⟨origin.1, fun n => ?_⟩,
        fun visible => ⟨fun seen => ?_, fun seen => ?_⟩⟩
      · rw [resumeStep_stripStep]
        exact stripStep_next.mpr ⟨_, origin.2 n, rfl⟩
      · obtain ⟨w, holds, le⟩ := visiblePrefix_strip_of (fun v => Iff.rfl) visible seen
        exact visiblePrefix_strip_to (fun v => (agree v).symm) holds le
      · obtain ⟨w, holds, le⟩ := visiblePrefix_strip_of (fun v => Iff.rfl) visible seen
        exact visiblePrefix_strip_to agree holds le
    · obtain ⟨fuel, pre, s, tr, t, ran, stuck, rfl⟩ := blocks
      refine .inr ⟨pre.map Event.strip ++ tr.map Event.strip,
        ⟨fuel, pre.map Event.strip, s, tr.map Event.strip, t, by rw [runEq, ran]; rfl, ?_, rfl⟩,
        fun visible => ⟨fun seen => ?_, fun le => ?_⟩⟩
      · rw [resumeStep_stripStep]
        show (resumeStep source s).strip = _
        rw [stuck]; rfl
      · obtain ⟨w, holds, le⟩ := visiblePrefix_strip_of agree visible seen
        rw [← List.map_append, eraseInternalEvents_map_strip]
        exact le.trans (holds.map _)
      · rw [← List.map_append, eraseInternalEvents_map_strip] at le
        exact visiblePrefix_strip_to agree (List.prefix_refl _) le

end BeamcProofs.Top
