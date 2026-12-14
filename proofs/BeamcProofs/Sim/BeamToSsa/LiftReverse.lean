import BeamcProofs.Sim.BeamToSsa.LiftTrace
import BeamcProofs.Sim.BeamToSsa.LiftVerticalEndToEnd

namespace BeamcProofs.Sim.BeamToSsa.LiftReverse

open Spec FullMachine LiftMixed
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps Reachable)
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Spec.Mach (LTS)
open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Lift.ssa.program (LiftPlan lift_prepare lift_program lift_planned lift_finish)

private theorem steps_segment {step : State World → TracedStep (State World)}
    {s t : State World} {trace : Trace} (steps : Steps step s trace t) :
    ∃ n, Segment step s n trace t := by
  induction steps with
  | refl => exact ⟨0, .nil _⟩
  | next first _ ih =>
    obtain ⟨n, rest⟩ := ih
    exact ⟨n + 1, .cons first rest⟩

private theorem segment_prefix {step : State World → TracedStep (State World)}
    {s t : State World} {n k : Nat} {trace : Trace} (segment : Segment step s n trace t)
    (bounded : k ≤ n) :
    ∃ suffix, trace = (TracedStep.run step k s).1 ++ suffix := by
  induction segment generalizing k with
  | nil =>
    have : k = 0 := by omega
    subst k
    exact ⟨[], rfl⟩
  | cons first _ ih =>
    cases k with
    | zero => exact ⟨_, rfl⟩
    | succ k =>
      obtain ⟨suffix, rest⟩ := ih (show k ≤ _ by omega)
      exact ⟨suffix, by simp only [TracedStep.run, first, rest, List.append_assoc]⟩

private theorem quiet_prefix {n fuel : Nat} {step : State World → TracedStep (State World)}
    {start ready : State World} {setup : Trace} (segment : Segment step start n setup ready)
    (quiet : eraseRuntimeEvents setup = []) (inside : fuel ≤ n) :
    eraseRuntimeEvents (TracedStep.run step fuel start).1 = [] := by
  obtain ⟨rest, eq⟩ := segment_prefix segment inside
  rw [eq, eraseRuntimeEvents_append] at quiet
  exact (List.append_eq_nil_iff.mp quiet).1

/-- The actual target segment emits all visible events in one step, with
silent setup and cleanup. One instruction can emit several call events. -/
inductive AtomicSegment (step : State World → TracedStep (State World)) :
    State World → Nat → Trace → State World → Prop
  | silent {s mid finish : State World} {n : Nat} {head rest : Trace}
      (first : step s = .next head mid) (quiet : eraseRuntimeEvents head = [])
      (tail : AtomicSegment step mid n rest finish) :
      AtomicSegment step s (n + 1) (head ++ rest) finish
  | emit {s mid finish : State World} {n : Nat} {head rest : Trace}
      (first : step s = .next head mid) (tail : Segment step mid n rest finish)
      (quiet : eraseRuntimeEvents rest = []) :
      AtomicSegment step s (n + 1) (head ++ rest) finish

theorem AtomicSegment.single {step : State World → TracedStep (State World)}
    {s t : State World} {events : Trace} (first : step s = .next events t) :
    AtomicSegment step s 1 events t := by
  simpa only [List.append_nil] using AtomicSegment.emit first (.nil t) rfl

theorem AtomicSegment.cut {step : State World → TracedStep (State World)}
    {s t : State World} {events : Trace} {n k : Nat}
    (atomic : AtomicSegment step s n events t) (inside : k ≤ n) :
    eraseRuntimeEvents (TracedStep.run step k s).1 = [] ∨
      eraseRuntimeEvents (TracedStep.run step k s).1 = eraseRuntimeEvents events := by
  induction atomic generalizing k with
  | silent first quiet _ ih =>
    cases k with
    | zero => exact .inl rfl
    | succ k =>
      simpa only [TracedStep.run, first, eraseRuntimeEvents_append, quiet, List.nil_append] using
        ih (show k ≤ _ by omega)
  | emit first tail quiet =>
    cases k with
    | zero => exact .inl rfl
    | succ k =>
      have cutQuiet := quiet_prefix tail quiet (show k ≤ _ by omega)
      exact .inr (by simp only [TracedStep.run, first, eraseRuntimeEvents_append, cutQuiet, quiet])

private theorem AtomicSegment.prepend {step : State World → TracedStep (State World)}
    {s middle t : State World} {k n : Nat} {before events : Trace}
    (prelude : Segment step s k before middle) (quiet : eraseRuntimeEvents before = [])
    (atomic : AtomicSegment step middle n events t) :
    AtomicSegment step s (k + n) (before ++ events) t := by
  induction prelude with
  | nil => simpa only [Nat.zero_add, List.nil_append] using atomic
  | cons first _ ih =>
    rw [eraseRuntimeEvents_append] at quiet
    obtain ⟨head, tail⟩ := List.append_eq_nil_iff.mp quiet
    simpa only [Nat.succ_add, List.append_assoc] using AtomicSegment.silent first head (ih tail atomic)

private theorem AtomicSegment.segment {step : State World → TracedStep (State World)}
    {s t : State World} {n : Nat} {events : Trace} (atomic : AtomicSegment step s n events t) :
    Segment step s n events t := by
  induction atomic with
  | silent first _ _ ih => exact .cons first ih
  | emit first rest _ => exact .cons first rest

private theorem emitted_atomic {step : State World → TracedStep (State World)}
    {s t : State World} {events : Trace} (span : EmissionSpan step s events t) :
    ∃ n : Nat, AtomicSegment step s (n + 1) events t := by
  induction span with
  | emit fired rest quiet =>
    obtain ⟨n, tail⟩ := steps_segment rest
    exact ⟨n, .emit fired tail quiet⟩
  | before prelude quiet _ ih =>
    obtain ⟨k, head⟩ := steps_segment prelude
    obtain ⟨n, tail⟩ := ih
    exact ⟨k + n, AtomicSegment.prepend (k := k) (n := n + 1) head quiet tail⟩

/-- Fallback apply adds a language-level event. The exact-observation
bridge only uses runs for which no such source/target pair is reachable (the target's `apply`
row may follow a silent prefix from the paired state, the materialized callee atoms). -/
def FallbackFree (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (runtime : Runtime World)
    (source : LiftGuard.SourceProgram) (target : LiftSsaExt.Program) (entry : State World) : Prop :=
  ∀ s t0 t pre m f args mode modOperand funOperand operands targetMode,
    Reachable (LiftGuard.sourceStep runtime source) entry s →
    StatesAgree core target s t0 → LiftBranchTrace.Prefix runtime target t0 t pre →
    source.fetch s.frame.point = some (.reference (.callExt m f args mode)) →
    ¬ ApplyFetch target t.frame.point modOperand funOperand operands targetMode

theorem observed_eq {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {target : LiftSsaExt.Program} {entry s t s' t' : State World}
    {left right : Trace} (free : FallbackFree core runtime source target entry)
    (reached : Reachable (LiftGuard.sourceStep runtime source) entry s)
    (runs : ObservedSteps core runtime source target s t left right s' t') :
    eraseRuntimeEvents left = eraseRuntimeEvents right := by
  induction runs with
  | ordinary _ _ eq => exact eq
  | fallback agree pre fetch apply _ _ _ _ _ _ _ =>
    exact (free _ _ _ _ _ _ _ _ _ _ _ _ reached agree pre fetch apply).elim
  | append first _ ihFirst ihSecond =>
    simp only [eraseRuntimeEvents_append, ihFirst reached, ihSecond (reached.extend first.runs.1)]

/-- The source's last outcome is matched at the next standard SSA terminal
or suspension boundary. Any setup instructions on the way are silent. -/
inductive StopSite (runtime : Runtime World) (target : LiftSsaExt.Program) (t : State World) :
    TracedStep (State World) → Prop
  | stuck {setup : Trace} {atEnd : State World}
      (prelude : Steps (LiftSsaExt.step runtime target) t setup atEnd)
      (quiet : eraseRuntimeEvents setup = [])
      (stops : LiftSsaExt.step runtime target atEnd = .stuck) : StopSite runtime target t .stuck
  | done {events raw setup : Trace} {atEnd : State World} {final : Final}
      (prelude : Steps (LiftSsaExt.step runtime target) t setup atEnd)
      (quiet : eraseRuntimeEvents setup = [])
      (last : LiftSsaExt.step runtime target atEnd = .done raw final)
      (same : eraseRuntimeEvents raw = eraseRuntimeEvents events) :
      StopSite runtime target t (.done events final)
  | blocked {events raw setup : Trace} {atEnd resumed sourceWait : State World}
      (prelude : Steps (LiftSsaExt.step runtime target) t setup atEnd)
      (quiet : eraseRuntimeEvents setup = [])
      (last : LiftSsaExt.step runtime target atEnd = .blocked raw resumed)
      (same : eraseRuntimeEvents raw = eraseRuntimeEvents events) :
      StopSite runtime target t (.blocked events sourceWait)

theorem StopSite.raise_exit {runtime : Runtime World} {target : LiftSsaExt.Program}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    {exception : Exception} {trace : Trace} {final : Final}
    (beamSite : LiftBranchTrace.RaiseSource runtime source s exception)
    (ssaSite : LiftBranchTrace.RaiseTarget runtime target s t exception)
    (agreement : StatesAgree core target s t)
    (exits : LiftGuard.sourceStep runtime source s = .done trace final) :
    StopSite runtime target t (.done trace final) := by
  obtain ⟨setup, ready, steps, exit, eq⟩ := matched_raise_site_exit beamSite ssaSite agreement exits
  refine .done steps ?_ exit rfl
  rw [eraseRuntimeEvents_append] at eq
  exact List.append_left_eq_self.mp eq

/-- Scope coverage to target states reached from the chosen linked entry.
The unrestricted form remains available for simulations that cover every related state. -/
def CoverageTarget (runtime : Runtime World) (target : LiftSsaExt.Program)
    (targetOrigin : Option (State World)) (state : State World) : Prop :=
  targetOrigin.elim True (fun entry => Reachable (LiftSsaExt.step runtime target) entry state)

/-- Continue through checked production sites and match terminal outcomes.
The sites themselves determine event boundaries and source-only progress. -/
structure Coverage (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (runtime : Runtime World)
    (source : LiftGuard.SourceProgram) (target : LiftSsaExt.Program) (entry : State World)
    (targetOrigin : Option (State World) := none) : Prop where
  fallbackFree : FallbackFree core runtime source target entry
  continuing : ∀ s t s' events,
    Reachable (LiftGuard.sourceStep runtime source) entry s → CoverageTarget runtime target targetOrigin t →
    StatesAgree core target s t → LiftGuard.sourceStep runtime source s = .next events s' →
    ContinuingSite runtime source target core s t
  stops : ∀ s t,
    Reachable (LiftGuard.sourceStep runtime source) entry s → CoverageTarget runtime target targetOrigin t →
    StatesAgree core target s t → (∀ events s', LiftGuard.sourceStep runtime source s ≠ .next events s') →
    StopSite runtime target t (LiftGuard.sourceStep runtime source s)

theorem Coverage.restrict {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {target : LiftSsaExt.Program} {s t : State World}
    (coverage : Coverage core runtime source target s) :
    Coverage core runtime source target s (some t) :=
  ⟨coverage.fallbackFree,
    fun s t next events source _ => coverage.continuing s t next events source trivial,
    fun s t source _ => coverage.stops s t source trivial⟩

/-- A simulation can keep the two reached states synchronized by an
invariant over pairs of cursors. Each continuing span preserves that
invariant, including when a source label leaves the SSA cursor still. -/
structure CoupledCoverage (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (runtime : Runtime World)
    (source : LiftGuard.SourceProgram) (target : LiftSsaExt.Program)
    (entry linkedEntry : State World) where
  related : State World → State World → Prop
  initial : related entry linkedEntry
  fallbackFree : FallbackFree core runtime source target entry
  continuing : ∀ s t s' events,
    Reachable (LiftGuard.sourceStep runtime source) entry s →
    Reachable (LiftSsaExt.step runtime target) linkedEntry t →
    related s t → LiftGuard.sourceStep runtime source s = .next events s' →
    ∃ raw t', ObservedSteps core runtime source target s t events raw s' t' ∧
      LocalSpan source (LiftSsaExt.step runtime target) s s' t raw t' ∧ related s' t'
  stops : ∀ s t,
    Reachable (LiftGuard.sourceStep runtime source) entry s →
    Reachable (LiftSsaExt.step runtime target) linkedEntry t →
    related s t → (∀ events s', LiftGuard.sourceStep runtime source s ≠ .next events s') →
    StopSite runtime target t (LiftGuard.sourceStep runtime source s)

def Coverage.couple {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {target : LiftSsaExt.Program} {s t : State World}
    (coverage : Coverage core runtime source target s (some t))
    (agreement : StatesAgree core target s t) : CoupledCoverage core runtime source target s t where
  related := StatesAgree core target
  initial := agreement
  fallbackFree := coverage.fallbackFree
  continuing := by
    intro u v next events reached targetReached agrees step
    obtain ⟨raw, after, observed, span, related, _⟩ :=
      (coverage.continuing u v next events reached targetReached agrees step).simulate_span agrees step
    exact ⟨raw, after, observed, span, related⟩
  stops := coverage.stops

private theorem segment_endpoint {step : State World → TracedStep (State World)}
    {start left right : State World} {count : Nat} {a b : Trace}
    (first : Segment step start count a left) (second : Segment step start count b right) :
    left = right := by
  induction first generalizing right b with
  | nil =>
    cases second
    rfl
  | cons ran _ ih =>
    cases second with
    | cons next rest =>
      obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic ran next
      exact ih rest

/-- Couple the mixed-site simulation to a separately computed target path.
The certified width identifies the target endpoint by determinism. The
mixed site supplies the trace and the successor frame agreement. -/
def CoupledCoverage.ofContinuingSites {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {target : LiftSsaExt.Program} {entry linkedEntry : State World}
    (pairs : State World → State World → Prop) (start : pairs entry linkedEntry)
    (noFallback : FallbackFree core runtime source target entry)
    (agrees : ∀ s t, pairs s t → StatesAgree core target s t)
    (continues : ∀ s t s' events,
      Reachable (LiftGuard.sourceStep runtime source) entry s →
      Reachable (LiftSsaExt.step runtime target) linkedEntry t →
      pairs s t → LiftGuard.sourceStep runtime source s = .next events s' →
      ∃ count trace expected, ContinuingSite runtime source target core s t (some count) ∧
        Segment (LiftSsaExt.step runtime target) t count trace expected ∧
        (StatesAgree core target s' expected → pairs s' expected))
    (stopped : ∀ s t,
      Reachable (LiftGuard.sourceStep runtime source) entry s →
      Reachable (LiftSsaExt.step runtime target) linkedEntry t →
      pairs s t → (∀ events s', LiftGuard.sourceStep runtime source s ≠ .next events s') →
      StopSite runtime target t (LiftGuard.sourceStep runtime source s)) :
    CoupledCoverage core runtime source target entry linkedEntry where
  related := pairs
  initial := start
  fallbackFree := noFallback
  continuing := by
    intro s t s' events reached targetReached paired step
    obtain ⟨_, _, endpoint, atSite, expected, link⟩ := continues s t s' events reached targetReached paired step
    obtain ⟨raw, actual, observations, span, agreement, length⟩ :=
      atSite.simulate_span (agrees s t paired) step
    have same := segment_endpoint expected length
    subst actual
    exact ⟨raw, endpoint, observations, span, link agreement⟩
  stops := stopped

def sourceRank (source : LiftGuard.SourceProgram) (s : State World) : Nat :=
  let codeBound := match source with
    | .reference program => (program.code s.currentModule).size
    | .extended _ code => (code s.currentModule).size
  codeBound - s.frame.point.pc

/-- Labels, handler ends, and compiler-only register operations all consume
one source position when their target segment is empty. -/
theorem Coverage.stutters {source : LiftGuard.SourceProgram} {s next : State World}
    (advance : SourceAdvance source s next) : sourceRank source next < sourceRank source s := by
  obtain ⟨instruction, fetched⟩ := advance.fetched
  cases source with
  | reference program =>
    obtain ⟨actual, atCode, _⟩ := Option.map_eq_some_iff.mp fetched
    have inside := (Array.getElem?_eq_some_iff.mp atCode).1
    simp only [sourceRank, State.currentModule, advance.point, State.advance, State.atPc]
    omega
  | extended tables code =>
    have atCode : (code s.frame.point.modAtom)[s.frame.point.pc]? = some instruction := fetched
    have inside := (Array.getElem?_eq_some_iff.mp atCode).1
    simp only [sourceRank, State.currentModule, advance.point, State.advance, State.atPc]
    omega

/-- Use the concrete segment supplied by the site. At an interior fuel
cut it exposes an empty observation or the complete visible group. -/
theorem Coverage.atomic {source : LiftGuard.SourceProgram}
    {targetStep : State World → TracedStep (State World)} {s s' t t' : State World}
    {events : Trace} (span : LocalSpan source targetStep s s' t events t') :
    ∃ n, Segment targetStep t n events t' ∧ (n = 0 → SourceAdvance source s s') ∧
      ∀ k ≤ n, eraseRuntimeEvents (TracedStep.run targetStep k t).1 = [] ∨
        eraseRuntimeEvents (TracedStep.run targetStep k t).1 = eraseRuntimeEvents events := by
  cases span with
  | erased advance =>
    refine ⟨0, .nil _, fun _ => advance, fun k within => ?_⟩
    have : k = 0 := by omega
    subst k
    exact .inl rfl
  | emitted span =>
    obtain ⟨n, atomic⟩ := emitted_atomic span
    exact ⟨n + 1, atomic.segment, fun impossible => (Nat.succ_ne_zero n impossible).elim,
      fun _ within => atomic.cut within⟩

private theorem stopped_prefix {sourceStep targetStep : State World → TracedStep (State World)}
    {s t ready : State World} {n fuel : Nat} {setup left right : Trace}
    (segment : Segment targetStep t n setup ready) (quiet : eraseRuntimeEvents setup = [])
    (source : (TracedStep.run sourceStep 1 s).1 = left)
    (target : ∀ k, (TracedStep.run targetStep (k + 1) ready).1 = right)
    (same : eraseRuntimeEvents right = eraseRuntimeEvents left) :
    ∃ k, eraseRuntimeEvents (TracedStep.run sourceStep k s).1 =
      eraseRuntimeEvents (TracedStep.run targetStep fuel t).1 := by
  by_cases inside : fuel ≤ n
  · exact ⟨0, (quiet_prefix segment quiet inside).symm⟩
  · have eq : fuel = n + (fuel - n - 1 + 1) := by omega
    refine ⟨1, ?_⟩
    rw [eq, segment.run, eraseRuntimeEvents_append, quiet, List.nil_append, source, target, same]

private theorem reverse_run {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {target : LiftSsaExt.Program}
    {entry linkedEntry : State World} (coverage : CoupledCoverage core runtime source target entry linkedEntry)
    (fuel : Nat) (s t : State World)
    (reachable : Reachable (LiftGuard.sourceStep runtime source) entry s)
    (targetReached : Reachable (LiftSsaExt.step runtime target) linkedEntry t)
    (related : coverage.related s t) :
    ∃ total, eraseRuntimeEvents (TracedStep.run (LiftGuard.sourceStep runtime source) total s).1 =
      eraseRuntimeEvents (TracedStep.run (LiftSsaExt.step runtime target) fuel t).1 := by
  by_cases empty : fuel = 0
  · subst fuel
    exact ⟨0, rfl⟩
  cases left : LiftGuard.sourceStep runtime source s with
  | next events s' =>
    obtain ⟨raw, t', observed, span, related'⟩ :=
      coverage.continuing s t s' events reachable targetReached related left
    have same := observed_eq coverage.fallbackFree reachable observed
    obtain ⟨length, segment, advance, cuts⟩ := Coverage.atomic span
    by_cases inside : fuel ≤ length
    · rcases cuts fuel inside with quiet | complete
      · exact ⟨0, quiet.symm⟩
      · exact ⟨1, by
          simpa only [TracedStep.run, left, List.append_nil, same] using complete.symm⟩
    · have progress (zero : length = 0) : sourceRank source s' < sourceRank source s :=
        Coverage.stutters (advance zero)
      have continued : Reachable (LiftGuard.sourceStep runtime source) entry s' :=
        reachable.extend (Steps.next left (.refl _))
      obtain ⟨rest, suffix⟩ := reverse_run coverage (fuel - length) s' t' continued
        (targetReached.extend observed.runs.2) related'
      refine ⟨rest + 1, ?_⟩
      have fuelEq : fuel = length + (fuel - length) := by omega
      rw [fuelEq, segment.run, TracedStep.run, left, eraseRuntimeEvents_append,
        eraseRuntimeEvents_append, same, suffix]
  | stuck =>
    have matched := coverage.stops s t reachable targetReached related (by simp [left])
    rw [left] at matched
    cases matched with
    | stuck setup quiet stop =>
      obtain ⟨n, segment⟩ := steps_segment setup
      refine ⟨0, ?_⟩
      by_cases inside : fuel ≤ n
      · exact (quiet_prefix segment quiet inside).symm
      · have eq : fuel = n + (fuel - n - 1 + 1) := by omega
        rw [eq, segment.run, eraseRuntimeEvents_append, quiet, List.nil_append]
        simp only [TracedStep.run, stop]
  | done events final =>
    have matched := coverage.stops s t reachable targetReached related (by simp [left])
    rw [left] at matched
    cases matched with
    | done setup quiet exit same =>
      obtain ⟨_, segment⟩ := steps_segment setup
      exact stopped_prefix segment quiet (by simp only [TracedStep.run, left])
        (fun _ => by simp only [TracedStep.run, exit]) same
  | blocked events suspended =>
    have matched := coverage.stops s t reachable targetReached related (by simp [left])
    rw [left] at matched
    cases matched with
    | blocked setup quiet wait same =>
      obtain ⟨_, segment⟩ := steps_segment setup
      exact stopped_prefix segment quiet (by simp only [TracedStep.run, left])
        (fun _ => by simp only [TracedStep.run, wait]) same
termination_by (fuel, sourceRank source s)
decreasing_by
  by_cases zero : length = 0
  · simp only [zero, Nat.sub_zero]
    exact Prod.Lex.right _ (progress zero)
  · exact Prod.Lex.left _ _ (by omega)

theorem folded_refines_coupled {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {target : LiftSsaExt.Program} {s t : State World}
    (coverage : CoupledCoverage core runtime source target s t) :
    ObservableTraceRefines (LiftVertical.executionTraces runtime target t)
      (fun trace => ∃ fuel, (TracedStep.run (LiftGuard.sourceStep runtime source) fuel s).1 = trace) := by
  rintro visible ⟨trace, ⟨fuel, ran⟩, projected⟩
  obtain ⟨total, same⟩ := reverse_run coverage fuel s t ⟨[], .refl _⟩ ⟨[], .refl _⟩ coverage.initial
  exact ⟨_, ⟨total, rfl⟩, same.trans ((congrArg eraseRuntimeEvents ran).trans projected)⟩

theorem folded_refines_reachable {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {target : LiftSsaExt.Program} {s t : State World}
    (related : StatesAgree core target s t) (coverage : Coverage core runtime source target s (some t)) :
    ObservableTraceRefines (LiftVertical.executionTraces runtime target t)
      (fun trace => ∃ fuel, (TracedStep.run (LiftGuard.sourceStep runtime source) fuel s).1 = trace) :=
  folded_refines_coupled (coverage.couple related)

theorem folded_refines {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {target : LiftSsaExt.Program} {s t : State World}
    (related : StatesAgree core target s t) (coverage : Coverage core runtime source target s) :
    ObservableTraceRefines (LiftVertical.executionTraces runtime target t)
      (fun trace => ∃ fuel, (TracedStep.run (LiftGuard.sourceStep runtime source) fuel s).1 = trace) :=
  folded_refines_reachable related coverage.restrict

/-- Refine selected native traces to the canonical BEAM program obtained
from the production plan, through the linked SSA program and the folded source.
Coverage is over reachable folded states, and the vertical bridge requires
standard SSA rows. -/
theorem selected_native_refines_beam
    {I : LTS} {abi : EventABI I.St World} {runtime : Runtime World}
    {reds : RedsBackend I.St} {costs} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {target : LiftSsaExt.Program}
    {plan : LiftPlan} {link : Frontend.Linkage}
    {literals : Nat → List (Option FullVal)} {raw : LiftGuard.SourceProgram}
    {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool}
    {layout : SsaToMach.FullTrace.Placement} {s t : State World}
    (nativeSelection : EndToEnd.TraceSelection I abi runtime reds costs
      (SsaToMach.FullTrace.step runtime (LiftVertical.project target) layout))
    {native} (nativeInitial : nativeSelection.represents t native)
    (projected : LiftSourceNames.projectModules link plan literals = some (raw, names))
    (representable : LiftVertical.Representable target)
    (agreement : StatesAgree core target s t)
    (reverseCoverage :
      let folded := LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw)
      Coverage core runtime folded target s) :
    ObservableTraceRefines (EndToEnd.SelectedTrace nativeSelection.group nativeSelection.stops native)
      (fun trace => ∃ fuel, (TracedStep.run (LiftGuard.sourceStep runtime
        (LiftSourceNames.canonicalModules names raw)) fuel s).1 = trace) := by
  obtain ⟨source, sourceEq, tail⟩ := LiftTrace.production_source_tail_refines
    (runtime := runtime) (initial := s) (selected := foldSites) projected
  have sourceIsFolded : source = LiftIndirect.foldClosureTails foldSites
      (LiftSourceNames.canonicalModules names raw) := by
    simpa [LiftTrace.productionSource, projected] using sourceEq.symm
  subst source
  exact (ObservableTraceRefines.of_externalTraceRefines
    (LiftVertical.selected_backend_trace representable nativeSelection nativeInitial)).trans
    ((folded_refines agreement reverseCoverage).trans tail)

/-- The linked target comes from the actual sequential lift, and the
prepared, planned, and finished parallel lift gives the same target. -/
theorem production_selected_native_refines_beam
    {I : LTS} {abi : EventABI I.St World} {runtime : Runtime World}
    {reds : RedsBackend I.St} {costs} {target : LiftSsaExt.Program}
    {prog : BeamcCore.Lift.beam.BeamProgram} {plan : LiftPlan}
    {planned : alloc.vec.Vec ssa.SsaFunction} {locals : alloc.vec.Vec (alloc.vec.Vec ssa.LitNode)}
    {seq parallel : ssa.SsaProgram} {external : Exports}
    [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf seq]
    {link : Frontend.Linkage} {literals : Nat → List (Option FullVal)} {raw : LiftGuard.SourceProgram}
    {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool}
    {layout : SsaToMach.FullTrace.Placement} {s t : State World}
    (prepared : lift_prepare prog = ok (.Ok plan))
    (poolFits : plan.literals.val.length < 2 ^ 32)
    (sequential : lift_program prog = ok (.Ok seq))
    (finished : lift_finish plan planned locals = ok (.Ok parallel))
    (plannedLift : ∀ (i : Usize) f localLits,
      planned.val[i.val]? = some f → locals.val[i.val]? = some localLits →
        lift_planned plan i = ok (.Ok (f, localLits)))
    (projectedSSA : LiftSsaExt.program seq external = some target)
    (projectedSource : LiftSourceNames.projectModules link plan literals = some (raw, names))
    (nativeSelection : EndToEnd.TraceSelection I abi runtime reds costs
      (SsaToMach.FullTrace.step runtime (LiftVertical.project target) layout))
    {native} (nativeInitial : nativeSelection.represents t native)
    (representable : LiftVertical.Representable target)
    (agreement : StatesAgree seq target s t)
    (reverseCoverage :
      let folded := LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw)
      Coverage seq runtime folded target s) :
    seq = parallel ∧ LiftSsaExt.program parallel external = some target ∧
      ObservableTraceRefines (EndToEnd.SelectedTrace nativeSelection.group nativeSelection.stops native)
        (fun trace => ∃ fuel, (TracedStep.run (LiftGuard.sourceStep runtime
          (LiftSourceNames.canonicalModules names raw)) fuel s).1 = trace) := by
  have same := LiftProgram.sequential_parallel_of_related prepared poolFits sequential finished plannedLift
  subst parallel
  exact ⟨rfl, projectedSSA, selected_native_refines_beam nativeSelection nativeInitial
    projectedSource representable agreement reverseCoverage⟩

end BeamcProofs.Sim.BeamToSsa.LiftReverse
