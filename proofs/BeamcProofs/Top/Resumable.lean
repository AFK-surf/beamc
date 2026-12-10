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
* **The native hop** (final bytes + runtime events → lowered program): a `NativeSimulation`, the
  same shape for the nondeterministic native edge relation. A native process waiting for a
  message is a sequence of native edges that the resumed source matches with its re-polls.
* **Consequences.** `RankedSimulation.refines` derives every clause of `NativeRefines` for the
  resumed source from one native simulation plus native progress: finite prefixes, terminal
  results, and divergence (always an infinite run of the resumed source, so a process blocked
  forever is a source that re-polls forever with only scheduler yields).
  `RankedSimulation.thenHop` composes the native hop with a deterministic one, so the whole chain
  is one native simulation into the source.
-/
import BeamcProofs.Top.Pipeline
import BeamcProofs.Refine.Resumable
import BeamcProofs.Opt.FullPassSound.Shared.PassComposition

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Opt.FullPassSound (StepFn StutteringSimulation Segment InfiniteRun VisiblePrefix
  eraseRuntimeEvents eraseRuntimeEvents_append)

/-! ## The native hop -/

/-- **The interface of the native hop**: a ranked simulation of the native edges (an
instruction, a reduction check, a runtime event, a step of waiting for a message) into a resumed
source semantics, whose re-polls match a native process waiting for a message. Its rank is
well-founded, not bounded (see `RankedSimulation`). -/
abbrev NativeSimulation {St W : Type} (edge : EventState St W → Trace → EventState St W → Prop)
    (ends : EventState St W → Trace → Final → Prop) (source : StepFn (State W)) :=
  RankedSimulation edge ends source

/-! ## From the interface to the conclusion -/

section Refines

variable {St W : Type} {edge : EventState St W → Trace → EventState St W → Prop}
  {ends : EventState St W → Trace → Final → Prop} {source : StepFn (State W)}

theorem RankedSimulation.segment (sim : NativeSimulation edge ends source)
    {native : EventState St W} {start : State W} (related : sim.related native start)
    {trace : Trace} {reached : EventState St W} (path : EventPath edge native trace reached) :
    ∃ k sourceTrace s, Segment source start k sourceTrace s ∧
      eraseRuntimeEvents sourceTrace = eraseRuntimeEvents trace ∧ sim.related reached s := by
  induction path generalizing start with
  | refl => exact ⟨0, [], start, .nil start, rfl, related⟩
  | step first _ ih =>
    obtain ⟨k, early, s', segment, after, projected, _⟩ := sim.continuing related first
    obtain ⟨k', late, s'', rest, same, final⟩ := ih after
    exact ⟨k + k', early ++ late, s'', segment.append rest,
      by rw [eraseRuntimeEvents_append, eraseRuntimeEvents_append, projected, same], final⟩

/-- Along a native execution, from index `i` related to source state `s`: the native run stutters
`t` times (the source stays at `s`), then a native step is matched by source steps. -/
private def Moves (sim : NativeSimulation edge ends source) (states : Nat → EventState St W)
    (events : Nat → Trace) : Nat → Nat → State W → Prop
  | 0, i, s => ∃ k trace s', 0 < k ∧ Segment source s k trace s' ∧ sim.related (states (i + 1)) s' ∧
      eraseRuntimeEvents trace = eraseRuntimeEvents (events i)
  | t + 1, i, s => sim.related (states (i + 1)) s ∧
      eraseRuntimeEvents [] = eraseRuntimeEvents (events i) ∧ Moves sim states events t (i + 1) s

/-- The native run cannot stutter forever: by well-founded induction on the rank. -/
private theorem moves_exists (sim : NativeSimulation edge ends source)
    {states : Nat → EventState St W} {events : Nat → Trace}
    (run : ∀ n, edge (states n) (events n) (states (n + 1))) (r : sim.Rank) :
    ∀ i s, sim.rank (states i) s = r → sim.related (states i) s →
      ∃ t, Moves sim states events t i s := by
  refine sim.wf.induction (C := fun r => ∀ i s, sim.rank (states i) s = r →
    sim.related (states i) s → ∃ t, Moves sim states events t i s) r ?_
  intro r ih i s ranked related
  obtain ⟨k, trace, s', segment, after, projected, drop⟩ := sim.continuing related (run i)
  rcases Nat.eq_zero_or_pos k with zero | positive
  · subst zero
    have lower := drop rfl
    cases segment with
    | nil =>
      obtain ⟨t, moves⟩ := ih (sim.rank (states (i + 1)) s) (ranked ▸ lower) (i + 1) s rfl after
      exact ⟨t + 1, after, projected, moves⟩
  · exact ⟨0, k, trace, s', positive, segment, after, projected⟩

/-- The number of native steps before the source next moves (the least one). -/
private noncomputable def stall (sim : NativeSimulation edge ends source)
    (states : Nat → EventState St W) (events : Nat → Trace) (i : Nat) (s : State W) : Nat := by
  classical
  exact if moves : ∃ t, Moves sim states events t i s then
    Classical.choose (BeamcProofs.Opt.FullPassSound.exists_least_nat moves) else 0

private theorem stall_spec (sim : NativeSimulation edge ends source)
    {states : Nat → EventState St W} {events : Nat → Trace}
    (run : ∀ n, edge (states n) (events n) (states (n + 1))) {i : Nat} {s : State W}
    (related : sim.related (states i) s) :
    Moves sim states events (stall sim states events i s) i s ∧
      ∀ t, Moves sim states events t i s → stall sim states events i s ≤ t := by
  classical
  have moves := moves_exists sim run _ i s rfl related
  rw [stall, dite_eq_left moves]
  exact Classical.choose_spec (BeamcProofs.Opt.FullPassSound.exists_least_nat moves)

/-- The run of `source` along a native infinite execution, as a deterministic step function on
the execution's index: what `StutteringSimulation.infinite` consumes. Its `Nat` rank is the
number of native steps before the source next moves, finite by the well-founded native rank. -/
private noncomputable def indexSimulation (sim : NativeSimulation edge ends source)
    {states : Nat → EventState St W} {events : Nat → Trace}
    (run : ∀ n, edge (states n) (events n) (states (n + 1))) :
    StutteringSimulation (fun i => .next (events i) (i + 1)) source where
  related i s := sim.related (states i) s
  rank := stall sim states events
  continuing := by
    intro i s related output j executed
    obtain ⟨rfl, rfl⟩ := TracedStep.next.inj executed
    obtain ⟨moves, _⟩ := stall_spec sim run related
    generalize stalled : stall sim states events i s = t at moves
    cases t with
    | zero =>
      obtain ⟨k, trace, s', positive, segment, after, projected⟩ := moves
      exact ⟨k, trace, s', segment, after, projected, fun zero => absurd zero (by omega)⟩
    | succ t =>
      obtain ⟨after, projected, rest⟩ := moves
      refine ⟨0, [], s, .nil s, after, projected, fun _ => ?_⟩
      have least := (stall_spec sim run after).2 t rest
      show stall sim states events (i + 1) s < t + 1
      omega
  finished := by
    intro i s _ output final executed
    cases executed
  suspended := by
    intro i s _ output j executed
    cases executed

/-- **The interface gives the conclusion.** A native simulation into a source semantics, related
at the entry, with native progress, gives every clause of `NativeRefines`; divergence always
lands in an infinite source run. -/
theorem RankedSimulation.refines (sim : NativeSimulation edge ends source)
    {abi : EventABI St W} (endsIsFinal : ∀ n trace final, EventFinal abi n trace final → ends n trace final)
    {native : EventState St W} {start : State W} (related : sim.related native start)
    (progress : ∀ trace reached, EventPath edge native trace reached →
      (∃ events next, edge reached events next) ∨ (∃ last final, EventFinal abi reached last final) ∨
        abi.failStopAt reached.cpu) :
    NativeRefines edge abi native source start where
  prefixes trace reached path := by
    obtain ⟨k, sourceTrace, s, segment, same, _⟩ := sim.segment related path
    refine ⟨k + 0, ?_⟩
    rw [segment.run 0]
    simp [TracedStep.run, same]
  terminal trace reached last final path ended := by
    obtain ⟨k, sourceTrace, s, segment, same, here⟩ := sim.segment related path
    obtain ⟨k', before, lastSource, s', rest, done, projected⟩ :=
      sim.finished here (endsIsFinal _ _ _ ended)
    refine ⟨k + k' + 1, sourceTrace ++ before ++ lastSource, ?_, ?_⟩
    · rw [(segment.append rest).run 1]
      simp [TracedStep.run, done]
    · simp only [eraseRuntimeEvents_append] at projected ⊢
      rw [same, List.append_assoc, projected]
  progress := progress
  diverges states events run := by
    let index := indexSimulation sim run.2
    have start' : index.related 0 start := by
      show sim.related (states 0) start
      rw [run.1]
      exact related
    obtain ⟨sourceStates, sourceEvents, sourceRun, same⟩ :=
      index.infinite start' (states := fun i => i) ⟨rfl, fun _ => rfl⟩
    exact .inl ⟨sourceStates, sourceEvents, sourceRun, same⟩

/-- **The whole chain.** A native simulation into the resumed lowered program, related at the
booted native state and the lowered entry, followed by a resumable hop from the lowered program
to the source (the composite of `lower_rt`, the optimizer stages and the lift, by
`ResumableHop.trans`), gives `NativeRefines` against the **resumed** source: the process is
covered across every block and wake-up, not only up to its first block. -/
theorem resumable_refines {middle source : StepFn (State W)}
    (native : NativeSimulation edge ends (resumeStep middle))
    {middleStart start : State W} (hop : ResumableHop middle source middleStart start)
    {abi : EventABI St W} (endsIsFinal : ∀ n trace final, EventFinal abi n trace final → ends n trace final)
    {nativeStart : EventState St W} (related : native.related nativeStart middleStart)
    (progress : ∀ trace reached, EventPath edge nativeStart trace reached →
      (∃ events next, edge reached events next) ∨ (∃ last final, EventFinal abi reached last final) ∨
        abi.failStopAt reached.cpu) :
    NativeRefines edge abi nativeStart (resumeStep source) start :=
  (native.thenHop hop.sim middleStart).refines endsIsFinal
    ⟨middleStart, related, hop.initial⟩ progress

/-- **The whole chain, with source safety** (the form the obligations use). The native hop only
has to be given where the lowered program never gets stuck, which follows from the source's
safety through the hop (`ResumableHop.safe`). -/
theorem resumable_refines_safe {middle source : StepFn (State W)}
    {middleStart start : State W} (hop : ResumableHop middle source middleStart start)
    (safe : SafeFrom source start)
    {nativeStart : EventState St W}
    (native : SafeFrom middle middleStart →
      ∃ sim : NativeSimulation edge ends (resumeStep middle), sim.related nativeStart middleStart)
    {abi : EventABI St W} (endsIsFinal : ∀ n trace final, EventFinal abi n trace final → ends n trace final)
    (progress : ∀ trace reached, EventPath edge nativeStart trace reached →
      (∃ events next, edge reached events next) ∨ (∃ last final, EventFinal abi reached last final) ∨
        abi.failStopAt reached.cpu) :
    NativeRefines edge abi nativeStart (resumeStep source) start := by
  obtain ⟨sim, related⟩ := native (hop.safe safe)
  exact resumable_refines sim hop endsIsFinal related progress

end Refines

end BeamcProofs.Top
