import BeamcProofs.Sim.BeamToSsa.LiftTrace
import BeamcProofs.Sim.BeamToSsa.LiftVerticalEndToEnd

namespace BeamcProofs.Sim.BeamToSsa.LiftReverse

open Spec FullMachine LiftMixed
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps Reachable)
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Spec.Mach (LTS)
open BeamcCore.Opt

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

private theorem atomic_prefix {observed suffix : Trace}
    (single : (observed ++ suffix).length ≤ 1) :
    observed = [] ∨ suffix = [] := by
  cases observed <;> cases suffix <;> simp_all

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

/-- Fallback apply adds a language-level event. The exact-observation
bridge only uses runs for which no such source/target pair is reachable. -/
def FallbackFree (core : ssa.SsaProgram) (runtime : Runtime World)
    (source : LiftGuard.SourceProgram) (target : LiftSsaExt.Program) (entry : State World) : Prop :=
  ∀ s t m f args mode modOperand funOperand operands targetMode,
    Reachable (LiftGuard.sourceStep runtime source) entry s →
    StatesAgree core target s t →
    source.fetch s.frame.point = some (.reference (.callExt m f args mode)) →
    ¬ ApplyFetch target t.frame.point modOperand funOperand operands targetMode

theorem observed_eq {core : ssa.SsaProgram} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {target : LiftSsaExt.Program} {entry s t s' t' : State World}
    {left right : Trace} (free : FallbackFree core runtime source target entry)
    (reached : Reachable (LiftGuard.sourceStep runtime source) entry s)
    (runs : ObservedSteps core runtime source target s t left right s' t') :
    eraseRuntimeEvents left = eraseRuntimeEvents right := by
  induction runs with
  | ordinary _ _ eq => exact eq
  | fallback agree fetch apply _ _ _ _ _ _ _ =>
    exact (free _ _ _ _ _ _ _ _ _ _ reached agree fetch apply).elim
  | append first _ ihFirst ihSecond =>
    simp only [eraseRuntimeEvents_append, ihFirst reached, ihSecond (reached.extend first.runs.1)]

/-- The source's last outcome is matched at the next standard SSA terminal
or suspension boundary. Any setup instructions on the way are silent. -/
inductive StopSite (runtime : Runtime World) (target : LiftSsaExt.Program) (t : State World) :
    TracedStep (State World) → Prop
  | stuck (stops : LiftSsaExt.step runtime target t = .stuck) : StopSite runtime target t .stuck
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
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} {s t : State World}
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

/-- The additional reverse-simulation conditions are local. Atomic source
observations allow a fuel cut inside a matched SSA segment. The stutter
rank only decreases when the target takes zero steps, such as BEAM labels. -/
structure Coverage (core : ssa.SsaProgram) (runtime : Runtime World)
    (source : LiftGuard.SourceProgram) (target : LiftSsaExt.Program) (entry : State World) where
  rank : State World → Nat
  fallbackFree : FallbackFree core runtime source target entry
  continuing : ∀ s t s' events,
    Reachable (LiftGuard.sourceStep runtime source) entry s → StatesAgree core target s t →
    LiftGuard.sourceStep runtime source s = .next events s' →
    ContinuingSite runtime source target core s t
  atomic : ∀ s t s' t' events raw n,
    Reachable (LiftGuard.sourceStep runtime source) entry s → StatesAgree core target s t →
    ObservedSteps core runtime source target s t events raw s' t' →
    Segment (LiftSsaExt.step runtime target) t n raw t' →
    (eraseRuntimeEvents events).length ≤ 1 ∨ AtomicSegment (LiftSsaExt.step runtime target) t n raw t'
  stutters : ∀ s t s' events,
    Reachable (LiftGuard.sourceStep runtime source) entry s → StatesAgree core target s t →
    LiftGuard.sourceStep runtime source s = .next events s' →
    ObservedSteps core runtime source target s t events [] s' t →
    StatesAgree core target s' t → rank s' < rank s
  stops : ∀ s t,
    Reachable (LiftGuard.sourceStep runtime source) entry s → StatesAgree core target s t →
    (∀ events s', LiftGuard.sourceStep runtime source s ≠ .next events s') →
    StopSite runtime target t (LiftGuard.sourceStep runtime source s)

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

private theorem reverse_run {runtime : Runtime World} {core : ssa.SsaProgram}
    {source : LiftGuard.SourceProgram} {target : LiftSsaExt.Program}
    {entry : State World} (coverage : Coverage core runtime source target entry)
    (fuel : Nat) (s t : State World)
    (reachable : Reachable (LiftGuard.sourceStep runtime source) entry s)
    (related : StatesAgree core target s t) :
    ∃ total, eraseRuntimeEvents (TracedStep.run (LiftGuard.sourceStep runtime source) total s).1 =
      eraseRuntimeEvents (TracedStep.run (LiftSsaExt.step runtime target) fuel t).1 := by
  by_cases empty : fuel = 0
  · subst fuel
    exact ⟨0, rfl⟩
  cases left : LiftGuard.sourceStep runtime source s with
  | next events s' =>
    obtain ⟨raw, t', observed, related'⟩ :=
      (coverage.continuing s t s' events reachable related left).simulate related left
    have same := observed_eq coverage.fallbackFree reachable observed
    obtain ⟨length, segment⟩ := steps_segment observed.runs.2
    by_cases inside : fuel ≤ length
    · have cut : eraseRuntimeEvents (TracedStep.run (LiftSsaExt.step runtime target) fuel t).1 = [] ∨
          eraseRuntimeEvents (TracedStep.run (LiftSsaExt.step runtime target) fuel t).1 =
            eraseRuntimeEvents events := by
        rcases coverage.atomic s t s' t' events raw length reachable related observed segment with single | atomic
        · obtain ⟨rest, eq⟩ := segment_prefix segment inside
          rw [eq, eraseRuntimeEvents_append] at same
          rw [same] at single
          rcases atomic_prefix single with quiet | complete
          · exact .inl quiet
          · exact .inr (by simpa only [complete, List.append_nil] using same.symm)
        · simpa only [← same] using atomic.cut inside
      rcases cut with quiet | complete
      · exact ⟨0, quiet.symm⟩
      · exact ⟨1, by simpa only [TracedStep.run, left, List.append_nil] using complete.symm⟩
    · have progress := show length = 0 → coverage.rank s' < coverage.rank s by
        intro zero
        subst length
        cases segment
        exact coverage.stutters s t s' events reachable related left observed related'
      have continued : Reachable (LiftGuard.sourceStep runtime source) entry s' :=
        reachable.extend (Steps.next left (.refl _))
      obtain ⟨rest, suffix⟩ := reverse_run coverage (fuel - length) s' t' continued related'
      refine ⟨rest + 1, ?_⟩
      have fuelEq : fuel = length + (fuel - length) := by omega
      rw [fuelEq, segment.run, TracedStep.run, left, eraseRuntimeEvents_append,
        eraseRuntimeEvents_append, same, suffix]
  | stuck =>
    have matched := coverage.stops s t reachable related (by simp [left])
    rw [left] at matched
    cases matched with
    | stuck right =>
      cases fuel with
      | zero => exact ⟨0, rfl⟩
      | succ fuel => exact ⟨0, by simp only [TracedStep.run, right]⟩
  | done events final =>
    have matched := coverage.stops s t reachable related (by simp [left])
    rw [left] at matched
    cases matched with
    | done setup quiet exit same =>
      obtain ⟨_, segment⟩ := steps_segment setup
      exact stopped_prefix segment quiet (by simp only [TracedStep.run, left])
        (fun _ => by simp only [TracedStep.run, exit]) same
  | blocked events suspended =>
    have matched := coverage.stops s t reachable related (by simp [left])
    rw [left] at matched
    cases matched with
    | blocked setup quiet wait same =>
      obtain ⟨_, segment⟩ := steps_segment setup
      exact stopped_prefix segment quiet (by simp only [TracedStep.run, left])
        (fun _ => by simp only [TracedStep.run, wait]) same
termination_by (fuel, coverage.rank s)
decreasing_by
  by_cases zero : length = 0
  · simp only [zero, Nat.sub_zero]
    exact Prod.Lex.right _ (progress zero)
  · exact Prod.Lex.left _ _ (by omega)

theorem folded_refines {runtime : Runtime World} {core : ssa.SsaProgram}
    {source : LiftGuard.SourceProgram} {target : LiftSsaExt.Program} {s t : State World}
    (related : StatesAgree core target s t) (coverage : Coverage core runtime source target s) :
    ObservableTraceRefines (LiftVertical.executionTraces runtime target t)
      (fun trace => ∃ fuel, (TracedStep.run (LiftGuard.sourceStep runtime source) fuel s).1 = trace) := by
  rintro visible ⟨trace, ⟨fuel, ran⟩, projected⟩
  obtain ⟨total, same⟩ := reverse_run coverage fuel s t ⟨[], .refl _⟩ related
  exact ⟨_, ⟨total, rfl⟩, same.trans ((congrArg eraseRuntimeEvents ran).trans projected)⟩

/-- Refine selected native traces to the canonical BEAM program obtained
from the production plan, through the linked SSA program and the folded source.
Coverage is over reachable folded states, and the vertical bridge requires
standard SSA rows. -/
theorem selected_native_refines_beam
    {I : LTS} {abi : EventABI I.St World} {runtime : Runtime World}
    {reds : RedsBackend I.St} {costs} {core : ssa.SsaProgram} {target : LiftSsaExt.Program}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan} {link : Frontend.Linkage}
    {literals : Nat → List (Option FullVal)} {raw folded : LiftGuard.SourceProgram}
    {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool}
    {layout : SsaToMach.FullTrace.Placement} {s t : State World}
    (nativeSelection : EndToEnd.TraceSelection I abi runtime reds costs
      (SsaToMach.FullTrace.step runtime (LiftVertical.project target) layout))
    {native} (nativeInitial : nativeSelection.represents t native)
    (projected : LiftSourceNames.projectModules link plan literals = some (raw, names))
    (production : LiftTrace.productionSource link plan literals foldSites = some folded)
    (representable : LiftVertical.Representable target)
    (agreement : StatesAgree core target s t)
    (reverseCoverage : Coverage core runtime folded target s)
    (sourceCoverage : ∀ reached, Reachable (LiftGuard.sourceStep runtime folded) s reached →
      LiftTailSource.Covered (LiftSourceNames.canonicalModules names raw) foldSites reached) :
    ObservableTraceRefines (EndToEnd.SelectedTrace nativeSelection.group nativeSelection.stops native)
      (fun trace => ∃ fuel, (TracedStep.run (LiftGuard.sourceStep runtime
        (LiftSourceNames.canonicalModules names raw)) fuel s).1 = trace) := by
  have foldedEq : folded = LiftIndirect.foldClosureTails foldSites
      (LiftSourceNames.canonicalModules names raw) := by
    simpa [LiftTrace.productionSource, projected] using production.symm
  obtain ⟨source, sourceEq, tail⟩ := LiftTrace.production_source_tail_refines
    (runtime := runtime) (initial := s) (selected := foldSites) projected (foldedEq ▸ sourceCoverage)
  have sameSource := Option.some.inj (sourceEq.symm.trans production)
  subst source
  exact (ObservableTraceRefines.of_externalTraceRefines
    (LiftVertical.selected_backend_trace representable nativeSelection nativeInitial)).trans
    ((folded_refines agreement reverseCoverage).trans tail)

end BeamcProofs.Sim.BeamToSsa.LiftReverse
