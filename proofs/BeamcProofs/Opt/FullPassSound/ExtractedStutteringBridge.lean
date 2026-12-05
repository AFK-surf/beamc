import BeamcProofs.Opt.Extracted.SinkSimulation
import BeamcProofs.Opt.Extracted.SpecLoopRefinement
import BeamcProofs.Opt.FullPassSound.Stuttering

/-! # Extracted Pass → `StutteringSimulation` / `InfiniteRun` Bridge

Bridges the real Aeneas-extracted `opt.sink.sink_boxes`
(`Opt/Extracted/SinkSimulation.lean`) and `opt.spec.spec_loops`
(`Opt/Extracted/SpecLoopRefinement.lean`) refinement proofs directly into
`FullPassSound.StutteringSimulation`, lifting them from finite-only
`ForwardRewrite.Refines` to full **`FullTraceRefines`** (both finite
`ObservableTraceRefines` AND infinite-execution `InfiniteRun` + `VisiblePrefix`
preservation, including silent divergence) — with **zero `cbv`** and **zero
edits to `Opt/Extracted/**`**.

## Key Results
1. `FullTraceRefines`: bundles finite `ObservableTraceRefines` with infinite
   `InfiniteRun` + `VisiblePrefix` preservation, closed under reflexivity
   (`FullTraceRefines.refl`) and transitivity (`FullTraceRefines.trans`).
2. `stutteringSimulation_of_paired_matchStep` & `fullTraceRefines_of_paired_matchStep`:
   lifts any `PairedReachable`-guarded `MatchStep` relation equipped with a
   well-founded stuttering rank on zero-source-step transitions directly into
   `FullPassSound.StutteringSimulation` and `FullTraceRefines`.
3. `extracted_sink_sweep_fullTraceRefines` & `extracted_sink_boxes_fullTraceRefines`:
   lifts real Aeneas-extracted `opt.sink.sink_boxes before = ok (moves, after)`
   across all sweeps of the production fixpoint (`SinkSimulation.sweeps`).
4. `extracted_spec_loop_version_fullTraceRefines` &
   `extracted_spec_loops_fullTraceRefines`:
   lifts real Aeneas-extracted `opt.spec.spec_loops p fi facts excluded = ok (created, q, updated)`
   across the entire production loop-versioning sequence (`SpecLoop.production_sequence`).
-/

namespace BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open Spec FullMachine FullSsa Opt.Extracted
open Opt.Extracted.ProgramSimulation Opt.Extracted.SinkLayout

/-- Combined finite and infinite observable-trace refinement between `target`
(from `t₀`) and `source` (from `s₀`):
- `finite`: every finite observable trace prefix of `target` is an observable
  trace prefix of `source` (`ObservableTraceRefines`).
- `infinite`: every infinite execution of `target` (including silent divergence)
  corresponds to an infinite execution of `source` with the exact same set of
  finite `VisiblePrefix`es. -/
structure FullTraceRefines {World : Type} (runtime : Runtime World)
    (source target : Program) (s₀ t₀ : State World) : Prop where
  finite :
    ObservableTraceRefines (executionTraces runtime target t₀)
      (executionTraces runtime source s₀)
  infinite :
    ∀ {states : Nat → State World} {events : Nat → Trace},
      InfiniteRun (FullSsa.step runtime target) t₀ states events →
      ∃ sourceStates sourceEvents,
        InfiniteRun (FullSsa.step runtime source) s₀ sourceStates sourceEvents ∧
        ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix events visible

theorem FullTraceRefines.refl {World : Type} (runtime : Runtime World)
    (program : Program) (s₀ : State World) :
    FullTraceRefines runtime program program s₀ s₀ where
  finite := fun _ h => h
  infinite := fun hinf => ⟨_, _, hinf, fun _ => Iff.rfl⟩

theorem FullTraceRefines.trans {World : Type} {runtime : Runtime World}
    {p₁ p₂ p₃ : Program} {s₁ s₂ s₃ : State World}
    (first : FullTraceRefines runtime p₁ p₂ s₁ s₂)
    (second : FullTraceRefines runtime p₂ p₃ s₂ s₃) :
    FullTraceRefines runtime p₁ p₃ s₁ s₃ where
  finite := fun visible h => first.finite visible (second.finite visible h)
  infinite := by
    intro states events hinf
    obtain ⟨midStates, midEvents, hmid, hmidVis⟩ := second.infinite hinf
    obtain ⟨srcStates, srcEvents, hsrc, hsrcVis⟩ := first.infinite hmid
    exact ⟨srcStates, srcEvents, hsrc, fun v => (hsrcVis v).trans (hmidVis v)⟩

/-- Convert `Opt.Extracted.Steps` into a step-counted `FullPassSound.Segment`. -/
theorem steps_to_segment {World : Type} {stepFn : StepFn (State World)}
    {start finish : State World} {tr : Trace}
    (hsteps : Steps stepFn start tr finish) :
    ∃ n, Segment stepFn start n tr finish ∧ (n = 0 → finish = start ∧ tr = []) := by
  induction hsteps with
  | refl state => exact ⟨0, Segment.nil state, fun _ => ⟨rfl, rfl⟩⟩
  | next first _ ih =>
    obtain ⟨n, seg, _⟩ := ih
    exact ⟨n + 1, Segment.cons first seg, fun h => by cases h⟩

/-- Restrict a step function to continuing (`.next`) transitions only.
An `InfiniteRun` never takes `.done` or `.blocked` steps, so restricting to
`.next` preserves `InfiniteRun` identically while making `StutteringSimulation`
applicable to `PairedReachable`-guarded relations. -/
private def continuingOnly {S : Type} (stepFn : StepFn S) (s : S) : TracedStep S :=
  match stepFn s with
  | .next tr s' => .next tr s'
  | _ => .stuck

private theorem infiniteRun_continuingOnly_iff {S : Type} {stepFn : StepFn S}
    {s₀ : S} {states : Nat → S} {events : Nat → Trace} :
    InfiniteRun stepFn s₀ states events ↔
      InfiniteRun (continuingOnly stepFn) s₀ states events := by
  constructor
  · rintro ⟨h0, hstep⟩
    refine ⟨h0, fun n => ?_⟩
    simp only [continuingOnly, hstep n]
  · rintro ⟨h0, hstep⟩
    refine ⟨h0, fun n => ?_⟩
    have hn := hstep n
    unfold continuingOnly at hn
    cases h : stepFn (states n) <;> rw [h] at hn <;> cases hn
    rfl

/-- Ranked `MatchStep` obligation on continuing steps: whenever `target` takes
a continuing step `.next output t'`, `source` matches it with `Steps` preserving
`eraseRuntimeEvents`, and if `source` takes 0 steps (`s' = s` with `actual = []`),
a well-founded `rank` strictly decreases. -/
def RankedMatchStep {World : Type} (sourceStep : StepFn (State World))
    (related : State World → State World → Prop)
    (rank : State World → State World → Nat)
    (s t : State World) (targetStep : TracedStep (State World)) : Prop :=
  MatchStep sourceStep related s targetStep ∧
  ∀ output t', targetStep = .next output t' →
    ∃ n actual s',
      Segment sourceStep s n actual s' ∧
      eraseRuntimeEvents actual = eraseRuntimeEvents output ∧
      related s' t' ∧
      (n = 0 → rank t' s' < rank t s)

/-- Helper: any `MatchStep` automatically satisfies `RankedMatchStep` as soon
as zero-source-step matches (`s' = s`) strictly decrease `rank` (or whenever
non-zero source steps are taken). -/
theorem rankedMatchStep_of_matchStep {World : Type} {sourceStep : StepFn (State World)}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat}
    {s t : State World} {targetStep : TracedStep (State World)}
    (hmatch : MatchStep sourceStep related s targetStep)
    (hrank : ∀ output t', targetStep = .next output t' →
      ∀ actual s', Steps sourceStep s actual s' →
        eraseRuntimeEvents actual = eraseRuntimeEvents output →
        related s' t' →
        (s' = s ∧ actual = [] → rank t' s' < rank t s)) :
    RankedMatchStep sourceStep related rank s t targetStep := by
  refine ⟨hmatch, fun output t' hnext => ?_⟩
  rw [hnext] at hmatch
  obtain ⟨actual, s', hsteps, hobs, hrel⟩ := hmatch
  obtain ⟨n, hseg, hzero⟩ := steps_to_segment hsteps
  exact ⟨n, actual, s', hseg, hobs, hrel, fun hn0 => hrank output t' hnext actual s' hsteps hobs hrel (hzero hn0)⟩

/-- Convert a `Segment` back to `Opt.Extracted.Steps` (for extending `PairedReachable`). -/
private theorem segment_to_steps {World : Type} {stepFn : StepFn (State World)}
    {start finish : State World} {n : Nat} {tr : Trace}
    (hseg : Segment stepFn start n tr finish) :
    Steps stepFn start tr finish := by
  induction hseg with
  | nil state => exact Steps.refl state
  | cons first _ ih => exact Steps.next first ih

/-- Build a `FullPassSound.StutteringSimulation` on continuing executions directly
from any `PairedReachable`-guarded `RankedMatchStep` cover. -/
def stutteringSimulation_of_paired_rankedMatch {World : Type}
    (runtime : Runtime World) (source target : Program)
    (related : State World → State World → Prop)
    (rank : State World → State World → Nat)
    (s₀ t₀ : State World)
    (cover : ∀ s t,
      PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
      related s t →
      RankedMatchStep (FullSsa.step runtime source) related rank s t (FullSsa.step runtime target t)) :
    StutteringSimulation (continuingOnly (FullSsa.step runtime target))
      (FullSsa.step runtime source) where
  related t s :=
    PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t ∧
    related s t
  rank := rank
  continuing := by
    intro t s ⟨hreach, hrel⟩ out t' hcont
    unfold continuingOnly at hcont
    cases ht : FullSsa.step runtime target t <;> rw [ht] at hcont <;> cases hcont
    have ⟨_, hranked⟩ := cover s t hreach hrel
    obtain ⟨n, actual, s', hseg, hobs, hrel', hdec⟩ := hranked out t' ht
    have hstepsS : Steps (FullSsa.step runtime source) s actual s' := segment_to_steps hseg
    have hstepsT : Steps (FullSsa.step runtime target) t (out ++ []) t' :=
      Steps.next ht (Steps.refl t')
    have hreach' : PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
        s₀ t₀ s' t' :=
      hreach.extend hstepsS hstepsT (by simpa using hobs)
    exact ⟨n, actual, s', hseg, ⟨hreach', hrel'⟩, hobs, hdec⟩
  finished := by
    intro t s _ out final hcont
    unfold continuingOnly at hcont
    cases h : FullSsa.step runtime target t <;> rw [h] at hcont <;> cases hcont
  suspended := by
    intro t s _ out t' hcont
    unfold continuingOnly at hcont
    cases h : FullSsa.step runtime target t <;> rw [h] at hcont <;> cases hcont

/-- Lift any `PairedReachable`-guarded `RankedMatchStep` cover to `FullTraceRefines`
(both finite `ObservableTraceRefines` AND infinite `InfiniteRun` / `VisiblePrefix`). -/
theorem fullTraceRefines_of_paired_rankedMatch {World : Type}
    (runtime : Runtime World) (source target : Program)
    (related : State World → State World → Prop)
    (rank : State World → State World → Nat)
    (s₀ t₀ : State World)
    (entry : related s₀ t₀)
    (cover : ∀ s t,
      PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
      related s t →
      RankedMatchStep (FullSsa.step runtime source) related rank s t (FullSsa.step runtime target t)) :
    FullTraceRefines runtime source target s₀ t₀ where
  finite :=
    observable_trace_refines_paired runtime source target related s₀ t₀ entry
      (fun s t hreach hrel => (cover s t hreach hrel).1)
  infinite := by
    intro states events hinf
    let hsim := stutteringSimulation_of_paired_rankedMatch runtime source target related rank s₀ t₀ cover
    have hinitReach : PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
        s₀ t₀ s₀ t₀ := ⟨[], [], Steps.refl s₀, Steps.refl t₀, rfl⟩
    exact hsim.infinite ⟨hinitReach, entry⟩ (infiniteRun_continuingOnly_iff.mp hinf)

/-! ## Section 1: Bridge to Real Extracted `opt.sink.sink_boxes` (`Opt/Extracted/SinkSimulation.lean`) -/

/-- Lift a single real `SinkSimulation.Sweep` (`before → after`) to `FullTraceRefines`
(finite `ObservableTraceRefines` + infinite `InfiniteRun` / `VisiblePrefix`).

Every `SinkSimulation.Site.aligned` and `SinkSimulation.Site.removed` step takes
`≥ 1` source step; only `SinkSimulation.Site.inserted` (a sunk instruction at
the exit block entry) takes `0` source steps and strictly decreases `rank`. -/
theorem extracted_sink_sweep_fullTraceRefines {World : Type}
    {before after : ssa.SsaFunction} {moves : U32}
    (sweep : Sweep before after moves)
    (runtime : Runtime World) (source target : Program)
    (layout : Relocation) (rank : State World → State World → Nat)
    (s₀ t₀ : State World) (start : StateAgreement layout s₀ t₀)
    (cover : ∀ s t,
      PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
      StateAgreement layout s t →
      SinkSimulation.Site runtime source target layout sweep s t)
    (rankInserted : ∀ s t,
      PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
      StateAgreement layout s t →
      ∀ output t', FullSsa.step runtime target t = .next output t' →
        ∀ actual s', Steps (FullSsa.step runtime source) s actual s' →
          eraseRuntimeEvents actual = eraseRuntimeEvents output →
          StateAgreement layout s' t' →
          (s' = s ∧ actual = [] → rank t' s' < rank t s)) :
    FullTraceRefines runtime source target s₀ t₀ :=
  fullTraceRefines_of_paired_rankedMatch runtime source target
    (StateAgreement layout) rank s₀ t₀ start
    (fun s t hreach hrel =>
      rankedMatchStep_of_matchStep ((cover s t hreach hrel).match hrel)
        (rankInserted s t hreach hrel))

/-- Lift the **real Aeneas-extracted `opt.sink.sink_boxes before = ok (moves, after)`**
production fixpoint directly to `FullTraceRefines` (`ObservableTraceRefines` +
`InfiniteRun` + `VisiblePrefix`), composing across all sweeps in
`SinkLayout.sweeps run`. -/
theorem extracted_sink_boxes_fullTraceRefines {World : Type}
    {before after : ssa.SsaFunction} {moves : U32}
    (run : opt.sink.sink_boxes before = ok (moves, after))
    (runtime : Runtime World)
    (program : ssa.SsaFunction → Program)
    (root : ssa.SsaFunction → State World)
    (cover : ∀ {input output : ssa.SsaFunction} {count : U32}
      (sweep : Sweep input output count),
      ∃ (layout : Relocation) (rank : State World → State World → Nat),
        StateAgreement layout (root input) (root output) ∧
        (∀ s t, PairedReachable (FullSsa.step runtime (program input))
            (FullSsa.step runtime (program output)) (root input) (root output) s t →
          StateAgreement layout s t →
          SinkSimulation.Site runtime (program input) (program output) layout sweep s t) ∧
        (∀ s t, PairedReachable (FullSsa.step runtime (program input))
            (FullSsa.step runtime (program output)) (root input) (root output) s t →
          StateAgreement layout s t →
          ∀ outputEv t', FullSsa.step runtime (program output) t = .next outputEv t' →
            ∀ actual s', Steps (FullSsa.step runtime (program input)) s actual s' →
              eraseRuntimeEvents actual = eraseRuntimeEvents outputEv →
              StateAgreement layout s' t' →
              (s' = s ∧ actual = [] → rank t' s' < rank t s))) :
    FullTraceRefines runtime (program before) (program after) (root before) (root after) := by
  have along : ∀ {mid : ssa.SsaFunction} {count : U32},
      Sweeps before mid count →
      FullTraceRefines runtime (program before) (program mid) (root before) (root mid) := by
    intro mid count history
    induction history with
    | initial => exact FullTraceRefines.refl runtime (program before) (root before)
    | next _ sweep _ ih =>
      obtain ⟨layout, rank, start, hsite, hrank⟩ := cover sweep
      exact ih.trans (extracted_sink_sweep_fullTraceRefines sweep runtime _ _ layout rank _ _ start hsite hrank)
  exact along (sweeps run)

/-! ## Section 2: Bridge to Real Extracted `opt.spec.spec_loops` (`Opt/Extracted/SpecLoopRefinement.lean`) -/

/-- Lift a single real `SpecLoop.Linked` versioned loop to `FullTraceRefines`
(finite `ObservableTraceRefines` + infinite `InfiniteRun` / `VisiblePrefix`). -/
theorem extracted_spec_loop_version_fullTraceRefines {World : Type}
    {runtime : Runtime World} {source target : Program} {s₀ t₀ : State World}
    {prepared optimized : ssa.SsaProgram} {fi h worker : Usize}
    {body : opt.util.BitSet} {preheader : Option Usize} {known updated : opt.facts.Facts}
    {version : SpecLoop.Version prepared optimized fi h worker body preheader known updated}
    (linked : SpecLoop.Linked runtime source target s₀ t₀ version)
    (rank : State World → State World → Nat)
    (rankSilent : ∀ s t,
      PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
      linked.related s t →
      ∀ output t', FullSsa.step runtime target t = .next output t' →
        ∀ actual s', Steps (FullSsa.step runtime source) s actual s' →
          eraseRuntimeEvents actual = eraseRuntimeEvents output →
          linked.related s' t' →
          (s' = s ∧ actual = [] → rank t' s' < rank t s)) :
    FullTraceRefines runtime source target s₀ t₀ :=
  fullTraceRefines_of_paired_rankedMatch runtime source target
    linked.related rank s₀ t₀ linked.entry
    (fun s t hreach hrel =>
      rankedMatchStep_of_matchStep (linked.cover s t hreach hrel).matches
        (rankSilent s t hreach hrel))

/-- Lift the **real Aeneas-extracted `opt.spec.spec_loops p fi facts excluded = ok (created, q, updated)`**
production loop-specialization pass directly to `FullTraceRefines`
(`ObservableTraceRefines` + `InfiniteRun` + `VisiblePrefix`), composing across
every preparation and versioning step in `SpecLoop.production_sequence run`. -/
theorem extracted_spec_loops_fullTraceRefines {World : Type}
    (runtime : Runtime World) {p q : ssa.SsaProgram}
    {fi : Usize} {facts updated : opt.facts.Facts}
    {excluded : opt.util.BitSet} {created : alloc.vec.Vec Usize}
    (run : opt.spec.spec_loops p fi facts excluded = ok (created, q, updated))
    (program : ssa.SsaProgram → Program)
    (initial : ssa.SsaProgram → State World)
    (prepares : ∀ {before prepared h known next},
      SpecLoop.Preparation before prepared fi h known next →
      FullTraceRefines runtime (program before) (program prepared)
        (initial before) (initial prepared))
    (links : ∀ {prepared output h worker body preheader known next}
      (version : SpecLoop.Version prepared output fi h worker body preheader known next),
      ∃ (linked : SpecLoop.Linked runtime (program prepared) (program output)
          (initial prepared) (initial output) version)
        (rank : State World → State World → Nat),
        ∀ s t,
          PairedReachable (FullSsa.step runtime (program prepared))
            (FullSsa.step runtime (program output)) (initial prepared) (initial output) s t →
          linked.related s t →
          ∀ outputEv t', FullSsa.step runtime (program output) t = .next outputEv t' →
            ∀ actual s', Steps (FullSsa.step runtime (program prepared)) s actual s' →
              eraseRuntimeEvents actual = eraseRuntimeEvents outputEv →
              linked.related s' t' →
              (s' = s ∧ actual = [] → rank t' s' < rank t s)) :
    FullTraceRefines runtime (program p) (program q) (initial p) (initial q) := by
  have along {out : ssa.SsaProgram} {headers : alloc.vec.Vec U32} {i : Nat} {ids : List Usize}
      (sequence : SpecLoop.Sequence fi headers p i out ids) :
      FullTraceRefines runtime (program p) (program out) (initial p) (initial out) := by
    induction sequence with
    | initial => exact FullTraceRefines.refl runtime (program p) (initial p)
    | advance _ action prior =>
      obtain ⟨_, _, _, _, worker, rewritten, _⟩ := action
      cases SpecLoop.production_attempt (result := worker) rewritten with
      | unchanged => exact prior
      | prepared prep => exact prior.trans (prepares prep)
      | versioned prep version =>
        obtain ⟨linked, rank, hrank⟩ := links version
        exact (prior.trans (prepares prep)).trans
          (extracted_spec_loop_version_fullTraceRefines linked rank hrank)
  rcases SpecLoop.production_sequence run with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, sequence⟩
  · exact FullTraceRefines.refl runtime (program q) (initial q)
  · exact along sequence

end BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge
