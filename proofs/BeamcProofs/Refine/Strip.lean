/-
# Comparing exits up to their stack traces (`SCOPE-STACKTRACE`)

The source semantics records as an exception's stack trace the operand of the raise (`NIL` for an
error the program's own operations raise), while beamrt captures the real frames
(`R-RT-Raise`: `beamrt_raise` clears `exc_trace` and walks the stack). So no hop that ends at an
uncaught exception can match the native exit exactly. The top-level conclusion therefore compares
exits **up to the stack trace**: `Exception.strip` replaces it with `NIL` and keeps the class and
the reason (`Exception.strip_ne_of_reason`, `Exception.strip_ne_of_cls`: exits that differ in
anything else still differ). This is a weakening of the conclusion, registered as the scope
statement `SCOPE-STACKTRACE`; a stack trace that reaches program data (a caught exception, a BIF
event, an exit signal to another process) is not covered by it (`SPEC-STACKTRACE`).

This file is the generic part, over any semantics:

* `Event.strip` / `Final.strip` / `TracedStep.strip`, and `stripStep step`, the step function that
  emits the same steps with every exit's stack trace dropped. `Event.strip` touches only `evExit`,
  so it commutes with `eraseRuntimeEvents` (`eraseRuntimeEvents_map_strip`).
* `stripEdge` / `stripEnds`: a relation's steps and ends with their events (and final) stripped.
  They keep the real step as a witness (`∃ o', edge t o' t' ∧ o = o'.map Event.strip`), so a next
  hop stated on the exact relation still applies to it.
* Lifting: an exact ranked simulation gives one between the stripped semantics
  (`RankedSimulation.strip`, `RankedSimulationRel.strip`, `ResumableHop.strip`), and stripping
  commutes with scheduler resumption (`resumeStep_stripStep`) and keeps safety
  (`SafeFrom.stripStep`). The whole chain is composed on the stripped semantics; only a hop that
  cannot match stack traces (the native hop's exits) is built on them directly.
* Paths: `Sim.EventPath.strip` / `unstrip` move a native event path to and from the stripped
  edge.
-/
import BeamcProofs.Refine.Resumable
import BeamcProofs.Sim.MachToIsa.EventTrace

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (StepFn Segment eraseRuntimeEvents eraseRuntimeEvents_append)

/-! ## Dropping stack traces -/

/-- The exception with its stack trace dropped (`NIL`); class and reason are kept. -/
def _root_.BeamcProofs.Spec.Exception.strip (e : Exception) : Exception :=
  { e with stacktrace := .nil }

/-- An event with the stack trace of an exit dropped. Only `evExit` changes: a `BifOutcome.raised`
carried by `evBif` is the runtime's own answer on both sides and is kept (`SPEC-STACKTRACE`). -/
def _root_.BeamcProofs.Spec.Event.strip : Event → Event
  | .evExit e => .evExit e.strip
  | ev => ev

/-- A final result with the stack trace of an exit dropped. -/
def _root_.BeamcProofs.Spec.Final.strip : Final → Final
  | .exited e => .exited e.strip
  | f => f

theorem _root_.BeamcProofs.Spec.Exception.strip_strip (e : Exception) : e.strip.strip = e.strip :=
  rfl

theorem _root_.BeamcProofs.Spec.Event.strip_strip (e : Event) : e.strip.strip = e.strip := by
  cases e <;> rfl

theorem _root_.BeamcProofs.Spec.Final.strip_strip (f : Final) : f.strip.strip = f.strip := by
  cases f <;> rfl

/-- **Only the stack trace is dropped**: exits with different reasons stay different. -/
theorem _root_.BeamcProofs.Spec.Exception.strip_ne_of_reason {e e' : Exception}
    (h : e.reason ≠ e'.reason) : e.strip ≠ e'.strip :=
  fun same => h (congrArg Exception.reason same : e.strip.reason = e'.strip.reason)

/-- **Only the stack trace is dropped**: exits with different classes stay different. -/
theorem _root_.BeamcProofs.Spec.Exception.strip_ne_of_cls {e e' : Exception}
    (h : e.cls ≠ e'.cls) : e.strip ≠ e'.strip :=
  fun same => h (congrArg Exception.cls same : e.strip.cls = e'.strip.cls)

/-- The same, on final results. -/
theorem _root_.BeamcProofs.Spec.Final.strip_exited_ne_of_reason {e e' : Exception}
    (h : e.reason ≠ e'.reason) : (Final.exited e).strip ≠ (Final.exited e').strip := by
  intro same
  exact Exception.strip_ne_of_reason h (Final.exited.inj same)

/-- Dropping stack traces commutes with erasing runtime events: `strip` touches only `evExit`. -/
theorem eraseRuntimeEvents_map_strip (trace : Trace) :
    eraseRuntimeEvents (trace.map Event.strip) = (eraseRuntimeEvents trace).map Event.strip := by
  induction trace with
  | nil => rfl
  | cons event rest ih =>
    cases event <;> simp [eraseRuntimeEvents, Event.strip] at ih ⊢ <;> exact ih

/-- Equal erased traces stay equal once stripped. -/
theorem erase_strip_congr {a b : Trace} (h : eraseRuntimeEvents a = eraseRuntimeEvents b) :
    eraseRuntimeEvents (a.map Event.strip) = eraseRuntimeEvents (b.map Event.strip) := by
  rw [eraseRuntimeEvents_map_strip, eraseRuntimeEvents_map_strip, h]

/-- An erased prefix stays a prefix once stripped. -/
theorem erase_strip_prefix {a b : Trace} (h : eraseRuntimeEvents a <+: eraseRuntimeEvents b) :
    eraseRuntimeEvents (a.map Event.strip) <+: eraseRuntimeEvents (b.map Event.strip) := by
  rw [eraseRuntimeEvents_map_strip, eraseRuntimeEvents_map_strip]
  exact h.map _

/-! ## Step functions -/

/-- A step with the stack traces of its exits dropped. -/
def _root_.BeamcProofs.Spec.TracedStep.strip {S : Type} : TracedStep S → TracedStep S
  | .next tr s => .next (tr.map Event.strip) s
  | .done tr f => .done (tr.map Event.strip) f.strip
  | .blocked tr s => .blocked (tr.map Event.strip) s
  | .stuck => .stuck

/-- The step function that takes the same steps with every exit's stack trace dropped. -/
def stripStep {S : Type} (step : StepFn S) : StepFn S := fun s => (step s).strip

theorem stripStep_next {S : Type} {step : StepFn S} {s t : S} {trace : Trace} :
    stripStep step s = .next trace t ↔ ∃ raw, step s = .next raw t ∧ trace = raw.map Event.strip := by
  unfold stripStep
  cases h : step s <;> simp [TracedStep.strip, eq_comm, and_comm]

theorem stripStep_done {S : Type} {step : StepFn S} {s : S} {trace : Trace} {final : Final} :
    stripStep step s = .done trace final ↔
      ∃ raw f, step s = .done raw f ∧ trace = raw.map Event.strip ∧ final = f.strip := by
  unfold stripStep
  cases h : step s <;> simp [TracedStep.strip, eq_comm]

theorem stripStep_stuck {S : Type} {step : StepFn S} {s : S} :
    stripStep step s = .stuck ↔ step s = .stuck := by
  unfold stripStep
  cases h : step s <;> simp [TracedStep.strip]

/-- Stripping commutes with scheduler resumption. -/
theorem resumeStep_stripStep {S : Type} (step : StepFn S) :
    resumeStep (stripStep step) = stripStep (resumeStep step) := by
  funext s
  unfold resumeStep stripStep
  cases h : step s <;> simp only [h, TracedStep.strip]

theorem _root_.BeamcProofs.Opt.FullPassSound.Segment.strip {S : Type} {step : StepFn S} {a b : S}
    {n : Nat} {trace : Trace} (segment : Segment step a n trace b) :
    Segment (stripStep step) a n (trace.map Event.strip) b := by
  induction segment with
  | nil => exact .nil _
  | cons first _ ih =>
    rw [List.map_append]
    exact .cons (stripStep_next.mpr ⟨_, first, rfl⟩) ih

theorem _root_.BeamcProofs.Opt.FullPassSound.Segment.unstrip {S : Type} {step : StepFn S} {a b : S}
    {n : Nat} {trace : Trace} (segment : Segment (stripStep step) a n trace b) :
    ∃ raw, Segment step a n raw b ∧ trace = raw.map Event.strip := by
  induction segment with
  | nil => exact ⟨[], .nil _, rfl⟩
  | cons first _ ih =>
    obtain ⟨head, raw, rfl⟩ := stripStep_next.mp first
    obtain ⟨tail, rest, rfl⟩ := ih
    exact ⟨head ++ tail, .cons raw rest, by simp⟩

/-- Stripping keeps safety: the stripped semantics gets stuck exactly where the exact one does. -/
theorem SafeFrom.stripStep {S : Type} {step : StepFn S} {start : S} (safe : SafeFrom step start) :
    SafeFrom (BeamcProofs.Top.stripStep step) start := by
  intro n trace s segment stuck
  rw [resumeStep_stripStep] at segment
  obtain ⟨_, raw, _⟩ := segment.unstrip
  exact safe n _ s raw (stripStep_stuck.mp stuck)

/-! ## Relations -/

/-- A relation's steps with their events stripped; the exact step is kept as a witness. -/
def stripEdge {T : Type} (edge : T → Trace → T → Prop) : T → Trace → T → Prop :=
  fun t output t' => ∃ raw, edge t raw t' ∧ output = raw.map Event.strip

/-- A relation's ends with their events and final stripped; the exact end is kept as a witness. -/
def stripEnds {T : Type} (ends : T → Trace → Final → Prop) : T → Trace → Final → Prop :=
  fun t output final => ∃ raw f, ends t raw f ∧ output = raw.map Event.strip ∧ final = f.strip

theorem stepEdge_stripStep {S : Type} (step : StepFn S) :
    stepEdge (stripStep step) = stripEdge (stepEdge step) := by
  funext s output s'
  exact propext stripStep_next

theorem stepEnds_stripStep {S : Type} (step : StepFn S) :
    stepEnds (stripStep step) = stripEnds (stepEnds step) := by
  funext s output final
  exact propext stripStep_done

theorem RelSeg.strip {M : Type} {edge : M → Trace → M → Prop} {a b : M} {n : Nat} {trace : Trace}
    (path : RelSeg edge a n trace b) : RelSeg (stripEdge edge) a n (trace.map Event.strip) b := by
  induction path with
  | nil => exact .nil _
  | cons first _ ih =>
    rw [List.map_append]
    exact .cons ⟨_, first, rfl⟩ ih

theorem Realized.strip {M : Type} {edge : M → Trace → M → Prop} {ends : M → Trace → Final → Prop}
    {m : M} {owed : Trace} (realized : Realized edge ends m owed) :
    Realized (stripEdge edge) (stripEnds ends) m (owed.map Event.strip) := by
  obtain ⟨k, trace, m', path, covered | ⟨last, final, done, covered⟩⟩ := realized
  · exact ⟨k, _, m', path.strip, .inl (erase_strip_prefix covered)⟩
  · refine ⟨k, _, m', path.strip, .inr ⟨last.map Event.strip, final.strip, ⟨last, final, done, rfl, rfl⟩, ?_⟩⟩
    rw [← List.map_append]
    exact erase_strip_prefix covered

/-! ## Lifting simulations -/

/-- An exact ranked simulation into a step function gives one of the stripped target into the
stripped source. -/
def RankedSimulation.strip {T S : Type} {edge : T → Trace → T → Prop}
    {ends : T → Trace → Final → Prop} {source : StepFn S} (sim : RankedSimulation edge ends source) :
    RankedSimulation (stripEdge edge) (stripEnds ends) (stripStep source) where
  related := sim.related
  Rank := sim.Rank
  lt := sim.lt
  wf := sim.wf
  trans := sim.trans
  total := sim.total
  rank := sim.rank
  continuing := by
    intro t s related output t' executed
    obtain ⟨raw, step, rfl⟩ := executed
    obtain ⟨k, trace, s', segment, after, projected, drop⟩ := sim.continuing related step
    exact ⟨k, _, s', segment.strip, after, erase_strip_congr projected, drop⟩
  finished := by
    intro t s related output final executed
    obtain ⟨raw, f, ended, rfl, rfl⟩ := executed
    obtain ⟨k, before, last, s', segment, done, projected⟩ := sim.finished related ended
    refine ⟨k, _, _, s', segment.strip, stripStep_done.mpr ⟨last, f, done, rfl, rfl⟩, ?_⟩
    rw [← List.map_append]
    exact erase_strip_congr projected

/-- The ranks of the exact lags that strip to `owed` at `t`, `m`. -/
private def LagRank {T M : Type} {edge : T → Trace → T → Prop}
    {ends : T → Trace → Final → Prop} {midEdge : M → Trace → M → Prop}
    {midEnds : M → Trace → Final → Prop} {guard : M → Prop}
    (sim : RankedSimulationRel edge ends midEdge midEnds guard) (t : T) (m : M) (owed : Trace)
    (r : sim.Rank) : Prop :=
  ∃ raw, sim.related t m raw ∧ owed = raw.map Event.strip ∧ sim.rank t m raw = r

/-- The rank the stripped relation uses: the least rank over the exact lags that strip to `owed`
(any rank when there is none). Least, so a step that lowers the rank of the lag it starts from
lowers it below this one too. -/
private noncomputable def leastLagRank {T M : Type} {edge : T → Trace → T → Prop}
    {ends : T → Trace → Final → Prop} {midEdge : M → Trace → M → Prop}
    {midEnds : M → Trace → Final → Prop} {guard : M → Prop}
    (sim : RankedSimulationRel edge ends midEdge midEnds guard) (t : T) (m : M) (owed : Trace) :
    sim.Rank := by
  classical
  exact if h : ∃ r, LagRank sim t m owed r then
    Classical.choose (exists_minimal sim.wf (Classical.choose_spec h))
  else sim.rank t m []

private theorem leastLagRank_spec {T M : Type} {edge : T → Trace → T → Prop}
    {ends : T → Trace → Final → Prop} {midEdge : M → Trace → M → Prop}
    {midEnds : M → Trace → Final → Prop} {guard : M → Prop}
    (sim : RankedSimulationRel edge ends midEdge midEnds guard) {t : T} {m : M} {owed : Trace}
    (h : ∃ raw, sim.related t m raw ∧ owed = raw.map Event.strip) :
    ∃ raw, (sim.related t m raw ∧ owed = raw.map Event.strip) ∧
      leastLagRank sim t m owed = sim.rank t m raw ∧
      ∀ raw', sim.related t m raw' → owed = raw'.map Event.strip →
        ¬ sim.lt (sim.rank t m raw') (sim.rank t m raw) := by
  classical
  obtain ⟨raw0, rel0, eq0⟩ := h
  have inhabited : ∃ r, LagRank sim t m owed r := ⟨_, raw0, rel0, eq0, rfl⟩
  have spec := Classical.choose_spec (exists_minimal sim.wf (Classical.choose_spec inhabited))
  obtain ⟨⟨raw, rel, same, ranked⟩, minimal⟩ := spec
  refine ⟨raw, ⟨rel, same⟩, ?_, ?_⟩
  · unfold leastLagRank
    rw [dif_pos inhabited]
    exact ranked.symm
  · intro raw' rel' same'
    rw [ranked]
    exact minimal _ ⟨raw', rel', same', rfl⟩

/-- An exact ranked simulation into a relation gives one of the stripped target into the stripped
relation. The stripped lag is the exact lag stripped. -/
noncomputable def RankedSimulationRel.strip {T M : Type} {edge : T → Trace → T → Prop}
    {ends : T → Trace → Final → Prop} {midEdge : M → Trace → M → Prop}
    {midEnds : M → Trace → Final → Prop} {guard : M → Prop}
    (sim : RankedSimulationRel edge ends midEdge midEnds guard) :
    RankedSimulationRel (stripEdge edge) (stripEnds ends) (stripEdge midEdge) (stripEnds midEnds) guard where
  related t m owed := ∃ raw, sim.related t m raw ∧ owed = raw.map Event.strip
  Rank := sim.Rank
  lt := sim.lt
  wf := sim.wf
  trans := sim.trans
  total := sim.total
  rank := leastLagRank sim
  continuing := by
    intro t m owed related guarded output t' executed
    obtain ⟨raw, ⟨valid, rfl⟩, least, _⟩ := leastLagRank_spec sim related
    obtain ⟨out, step, rfl⟩ := executed
    obtain ⟨k, trace, m', owed', path, after, projected, drop⟩ := sim.continuing valid guarded step
    refine ⟨k, _, m', owed'.map Event.strip, path.strip, ⟨owed', after, rfl⟩, ?_, ?_⟩
    · rw [← List.map_append, ← List.map_append]
      exact erase_strip_congr projected
    · intro stays
      rw [least]
      obtain ⟨raw', ⟨valid', same'⟩, least', minimal'⟩ :=
        leastLagRank_spec sim (t := t') (m := m') ⟨owed', after, rfl⟩
      rw [least']
      rcases sim.total (sim.rank t' m' raw') (sim.rank t' m' owed') with lower | equal | higher
      · exact sim.trans lower (drop stays)
      · rw [equal]; exact drop stays
      · exact absurd higher (minimal' owed' after rfl)
  finished := by
    intro t m owed related guarded output final executed
    obtain ⟨raw, valid, rfl⟩ := related
    obtain ⟨out, f, ended, rfl, rfl⟩ := executed
    obtain ⟨k, before, m', last, path, done, projected⟩ := sim.finished valid guarded ended
    refine ⟨k, _, m', last.map Event.strip, path.strip, ⟨last, f, done, rfl, rfl⟩, ?_⟩
    rw [← List.map_append, ← List.map_append]
    exact erase_strip_congr projected
  realize := by
    intro t m owed related guarded nonempty
    obtain ⟨raw, valid, rfl⟩ := related
    have : raw ≠ [] := by rintro rfl; exact nonempty rfl
    exact (sim.realize valid guarded this).strip

theorem RelSeg.mono {M : Type} {edge edge' : M → Trace → M → Prop} {a b : M} {n : Nat}
    {trace : Trace} (path : RelSeg edge a n trace b) (h : ∀ {m o m'}, edge m o m' → edge' m o m') :
    RelSeg edge' a n trace b := by
  induction path with
  | nil => exact .nil _
  | cons first _ ih => exact .cons (h first) ih

/-- A ranked simulation along implications: fewer target steps and ends, more middle steps and
ends. The relation, rank and lag are unchanged. -/
def RankedSimulationRel.mono {T M : Type} {edge edge' : T → Trace → T → Prop}
    {ends ends' : T → Trace → Final → Prop} {midEdge midEdge' : M → Trace → M → Prop}
    {midEnds midEnds' : M → Trace → Final → Prop} {guard : M → Prop}
    (sim : RankedSimulationRel edge ends midEdge midEnds guard)
    (hEdge : ∀ {t o t'}, edge' t o t' → edge t o t') (hEnds : ∀ {t o f}, ends' t o f → ends t o f)
    (hMid : ∀ {m o m'}, midEdge m o m' → midEdge' m o m')
    (hMidEnds : ∀ {m o f}, midEnds m o f → midEnds' m o f) :
    RankedSimulationRel edge' ends' midEdge' midEnds' guard where
  related := sim.related
  Rank := sim.Rank
  lt := sim.lt
  wf := sim.wf
  trans := sim.trans
  total := sim.total
  rank := sim.rank
  continuing := by
    intro t m owed related guarded output t' executed
    obtain ⟨k, trace, m', owed', path, after, projected, drop⟩ := sim.continuing related guarded (hEdge executed)
    exact ⟨k, trace, m', owed', path.mono hMid, after, projected, drop⟩
  finished := by
    intro t m owed related guarded output final executed
    obtain ⟨k, before, m', last, path, done, projected⟩ := sim.finished related guarded (hEnds executed)
    exact ⟨k, before, m', last, path.mono hMid, hMidEnds done, projected⟩
  realize := by
    intro t m owed related guarded nonempty
    obtain ⟨k, trace, m', path, covered | ⟨last, final, done, covered⟩⟩ := sim.realize related guarded nonempty
    · exact ⟨k, trace, m', path.mono hMid, .inl covered⟩
    · exact ⟨k, trace, m', path.mono hMid, .inr ⟨last, final, hMidEnds done, covered⟩⟩

/-- A ranked simulation of a resumed step function, stripped: the hop's relation is unchanged. -/
def HopSimulation.strip {S T : Type} {target : StepFn T} {source : StepFn S}
    (sim : HopSimulation target source) : HopSimulation (stripStep target) (stripStep source) where
  related := sim.related
  Rank := sim.Rank
  lt := sim.lt
  wf := sim.wf
  trans := sim.trans
  total := sim.total
  rank := sim.rank
  continuing := by
    intro t s related output t' executed
    have executed' : stripStep (resumeStep target) t = .next output t' := by
      rw [← resumeStep_stripStep]; exact executed
    obtain ⟨raw, step, rfl⟩ := stripStep_next.mp executed'
    obtain ⟨k, trace, s', segment, after, projected, drop⟩ := sim.continuing related step
    refine ⟨k, _, s', ?_, after, erase_strip_congr projected, drop⟩
    rw [resumeStep_stripStep]
    exact segment.strip
  finished := by
    intro t s related output final executed
    have executed' : stripStep (resumeStep target) t = .done output final := by
      rw [← resumeStep_stripStep]; exact executed
    obtain ⟨raw, f, ended, rfl, rfl⟩ := stripStep_done.mp executed'
    obtain ⟨k, before, last, s', segment, done, projected⟩ := sim.finished related ended
    refine ⟨k, before.map Event.strip, last.map Event.strip, s', ?_, ?_, ?_⟩
    · rw [resumeStep_stripStep]; exact segment.strip
    · rw [resumeStep_stripStep]; exact stripStep_done.mpr ⟨last, f, done, rfl, rfl⟩
    · rw [← List.map_append]; exact erase_strip_congr projected

/-- A deterministic hop between the stripped semantics. -/
def ResumableHop.strip {S T : Type} {target : StepFn T} {source : StepFn S} {targetStart : T}
    {sourceStart : S} (hop : ResumableHop target source targetStart sourceStart) :
    ResumableHop (stripStep target) (stripStep source) targetStart sourceStart where
  sim := HopSimulation.strip hop.sim
  initial := hop.initial
  stuckMatches := by
    intro t s related stuck
    obtain ⟨n, trace, s', segment, sourceStuck⟩ := hop.stuckMatches related (stripStep_stuck.mp stuck)
    refine ⟨n, trace.map Event.strip, s', ?_, stripStep_stuck.mpr sourceStuck⟩
    rw [resumeStep_stripStep]
    exact segment.strip

/-! ## Event paths -/

theorem _root_.BeamcProofs.Sim.EventPath.strip {S : Type} {edge : S → Trace → S → Prop} {a b : S} {trace : Trace}
    (path : Sim.EventPath edge a trace b) : Sim.EventPath (stripEdge edge) a (trace.map Event.strip) b := by
  induction path with
  | refl => exact .refl _
  | step first _ ih =>
    rw [List.map_append]
    exact .step ⟨_, first, rfl⟩ ih

theorem _root_.BeamcProofs.Sim.EventPath.unstrip {S : Type} {edge : S → Trace → S → Prop} {a b : S} {trace : Trace}
    (path : Sim.EventPath (stripEdge edge) a trace b) :
    ∃ raw, Sim.EventPath edge a raw b ∧ trace = raw.map Event.strip := by
  induction path with
  | refl => exact ⟨[], .refl _, rfl⟩
  | step first _ ih =>
    obtain ⟨head, step, rfl⟩ := first
    obtain ⟨tail, rest, rfl⟩ := ih
    exact ⟨head ++ tail, .step step rest, by simp⟩

end BeamcProofs.Top
