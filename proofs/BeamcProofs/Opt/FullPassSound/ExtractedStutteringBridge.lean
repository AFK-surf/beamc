import BeamcProofs.Opt.Extracted.SinkSimulation
import BeamcProofs.Opt.Extracted.SpecLoopRefinement
import BeamcProofs.Opt.FullPassSound.All12.AutoBoundary
import BeamcProofs.Opt.FullPassSound.All12.ExtractedStages
import BeamcProofs.Opt.FullPassSound.Stuttering

/-! # Extracted Pass → `StutteringSimulation` / `InfiniteRun` / `StageProgress` Bridge

Bridges the real Aeneas-extracted `opt.sink.sink_boxes`
(`Opt/Extracted/SinkSimulation.lean`) and `opt.spec.spec_loops`
(`Opt/Extracted/SpecLoopRefinement.lean`) refinement proofs directly into
`FullPassSound.StutteringSimulation`, `FullTraceRefines`, and the `All12`
`StageProgress` / `ProductionOptStage` production pipeline — with **zero `cbv`**
and **zero edits to `Opt/Extracted/**` or `All12/*Cbv.lean`**.

## Key Results
1. `FullTraceRefines`: bundles finite `ObservableTraceRefines` with infinite
   `InfiniteTraceRefinesAt` (`InfiniteRun` + `VisiblePrefix`), closed under
   reflexivity (`FullTraceRefines.refl`) and transitivity (`FullTraceRefines.trans`),
   with direct projections to `InfiniteTraceRefinesAt` and `StageProgress`.
2. **Sink (`opt.sink.sink_boxes`)**:
   - Directly reuses `All12.SiteProgress.sinkSite_progress` and
     `All12.AutoBoundary.sink_infinite`: only `SinkSimulation.Site.inserted`
     requires a local `Nat` rank decrease (`aligned` and `removed` are
     discharged automatically with `n ≥ 1` source steps, with zero `s' = s`
     ambiguity).
   - `extracted_sink_sweep_fullTraceRefines`, `extracted_sink_boxes_fullTraceRefines`,
     and `ProductionOptStage.ofSinkFullTrace`.
3. **SpecLoop (`opt.spec.spec_loops`)**:
   - Constructor-dispatched `specLoopSite_progress`: automatically discharges
     `matchingCharge` (`n = 1`) and non-empty `commit` (`n ≥ 1`), requiring a
     local `stutterRank` decrease strictly on genuine `n = 0` constructors
     (`guard`, `guardFailure`, `arithmetic`, `overflow`, `box`, `resume`,
     `charge`, and `commit` with `.refl` segment) and delegating `retained`
     to `retainedProgress`.
   - `specLoop_version_infinite`, `specLoop_infinite`,
     `extracted_spec_loop_version_fullTraceRefines`,
     `extracted_spec_loops_fullTraceRefines`, and
     `ProductionOptStage.ofSpecLoopFullTrace`.
-/

namespace BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open Spec FullMachine FullSsa Opt.Extracted
open Opt.Extracted.ProgramSimulation Opt.Extracted.SinkLayout
open BeamcProofs.Opt.FullPassSound

/-- Combined finite and infinite observable-trace refinement between `target`
(from `t₀`) and `source` (from `s₀`):
- `finite`: every finite observable trace prefix of `target` is an observable
  trace prefix of `source` (`ObservableTraceRefines`).
- `infinite`: every infinite execution of `target` (including silent divergence)
  corresponds to an infinite execution of `source` with the exact same set of
  finite `VisiblePrefix`es (`InfiniteTraceRefinesAt`). -/
structure FullTraceRefines {World : Type} (runtime : Runtime World)
    (source target : Program) (s₀ t₀ : State World) : Prop where
  finite :
    ObservableTraceRefines (executionTraces runtime target t₀)
      (executionTraces runtime source s₀)
  infinite :
    InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source) t₀ s₀

theorem FullTraceRefines.refl {World : Type} (runtime : Runtime World)
    (program : Program) (s₀ : State World) :
    FullTraceRefines runtime program program s₀ s₀ where
  finite := fun _ h => h
  infinite := InfiniteTraceRefines.refl _ _

theorem FullTraceRefines.trans {World : Type} {runtime : Runtime World}
    {p₁ p₂ p₃ : Program} {s₁ s₂ s₃ : State World}
    (first : FullTraceRefines runtime p₁ p₂ s₁ s₂)
    (second : FullTraceRefines runtime p₂ p₃ s₂ s₃) :
    FullTraceRefines runtime p₁ p₃ s₁ s₃ where
  finite := fun visible h => first.finite visible (second.finite visible h)
  infinite := infinite_refines_trans second.infinite first.infinite

/-- Lift any `StutteringSimulation` directly to `FullTraceRefines`. -/
theorem FullTraceRefines.ofStutteringSimulation {World : Type} {runtime : Runtime World}
    {source target : Program}
    (sim : StutteringSimulation (FullSsa.step runtime target) (FullSsa.step runtime source))
    {s₀ t₀ : State World} (hinit : sim.related t₀ s₀) :
    FullTraceRefines runtime source target s₀ t₀ where
  finite := sim.finite hinit
  infinite := fun _ _ hinf => sim.infinite hinit hinf

/-- Direct projection from `FullTraceRefines` to `InfiniteTraceRefinesAt`. -/
theorem FullTraceRefines.infiniteTraceRefinesAt {World : Type} {runtime : Runtime World}
    {source target : Program} {s₀ t₀ : State World}
    (h : FullTraceRefines runtime source target s₀ t₀) :
    InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source) t₀ s₀ :=
  h.infinite

/-- Lift per-call `FullTraceRefines` together with a `CoreToFullSsa.program`
lowering directly into `All12` `StageProgress` (automatically discharging
preemption via `StageProgress.ofCoreLowering`). -/
theorem StageProgress.ofFullTraceRefines {contract : ProgramPassContract}
    {core : ssa.SsaProgram} {external : Exports} {source target : Program}
    (lowered : CoreToFullSsa.program core external = some target)
    (full : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        FullTraceRefines runtime source target
          (State.initial s process call.args) (State.initial t process call.args)) :
    StageProgress contract source target :=
  StageProgress.ofCoreLowering lowered
    (fun {_} runtime valid linked call process {_ _} validCall ht hs =>
      (full runtime valid linked call process validCall ht hs).infinite)

/-! ## Section 1: Bridge to Real Extracted `opt.sink.sink_boxes` (Reusing `sinkSite_progress`) -/

/-- Lift a single real `SinkSimulation.Sweep` (`before → after`) to
`FullTraceRefines` (`ObservableTraceRefines` + `InfiniteTraceRefinesAt`).

Directly reuses `All12.SiteProgress.sinkSite_progress`: `aligned` and `removed`
automatically take `≥ 1` source steps; callers only supply a local `Nat` rank
decrease `insertedRank` at `SinkSimulation.Site.inserted` sites. -/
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
    (insertedRank : ∀ {sCur tCur : State World}
      (atDest : SinkSimulation.ProjectedSite sweep after target tCur) (value : FullVal),
      rank (atDest.advance value) sCur < rank tCur sCur) :
    FullTraceRefines runtime source target s₀ t₀ where
  finite :=
    observable_trace_refines_paired runtime source target (StateAgreement layout) s₀ t₀ start
      (fun s t hreach hrel => (cover s t hreach hrel).match hrel)
  infinite :=
    infinite_refines_of_paired_stutter start (fun s t hreach hrel {_ _} hstep =>
      sinkSite_progress (cover s t hreach hrel) hrel insertedRank hstep)

/-- Lift the **real Aeneas-extracted `opt.sink.sink_boxes before = ok (moves, after)`**
production fixpoint directly to `FullTraceRefines`, reusing
`All12.AutoBoundary.sink_infinite` and `SinkSimulation.semantic_refinement`. -/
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
        (∀ {sCur tCur : State World}
            (atDest : SinkSimulation.ProjectedSite sweep output (program output) tCur)
            (value : FullVal),
          rank (atDest.advance value) sCur < rank tCur sCur)) :
    FullTraceRefines runtime (program before) (program after) (root before) (root after) where
  finite :=
    (SinkSimulation.semantic_refinement run runtime program root (fun sweep => by
      obtain ⟨layout, _, start, sites, _⟩ := cover sweep
      exact ⟨layout, start, sites⟩)).1
  infinite := sink_infinite runtime run program root cover

/-- Lift `opt.sink.sink_boxes` directly into `All12` `ProductionOptStage`
(combining `ProductionOptStage.ofSink`, `sink_infinite`, and
`StageProgress.ofCoreLowering` with zero manual `StageProgress` boilerplate). -/
theorem ProductionOptStage.ofSinkFullTrace {contract : ProgramPassContract}
    {before after : ssa.SsaFunction} {moves : U32}
    (run : opt.sink.sink_boxes before = ok (moves, after))
    (program : ssa.SsaFunction → Program)
    {coreAfter : ssa.SsaProgram} {external : Exports}
    (lowered : CoreToFullSsa.program coreAfter external = some (program after))
    (boundary : StageBoundary (program before) (program after))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program before).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program before) →
        call.entry (program after) = some t → call.entry (program before) = some s →
        ∃ root : ssa.SsaFunction → State World,
          root before = State.initial s process call.args ∧
          root after = State.initial t process call.args ∧
          ∀ {input output : ssa.SsaFunction} {count : U32} (sweep : Sweep input output count),
            ∃ (layout : Relocation) (rank : State World → State World → Nat),
              StateAgreement layout (root input) (root output) ∧
              (∀ u v, PairedReachable
                  (FullSsa.step runtime (program input)) (FullSsa.step runtime (program output))
                  (root input) (root output) u v →
                StateAgreement layout u v →
                SinkSimulation.Site runtime (program input) (program output) layout sweep u v) ∧
              (∀ {sCur tCur : State World}
                  (atDest : SinkSimulation.ProjectedSite sweep output (program output) tCur)
                  (value : FullVal),
                rank (atDest.advance value) sCur < rank tCur sCur)) :
    ProductionOptStage contract (program before) (program after) :=
  ProductionOptStage.ofSink run program boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨root, hB, hA, cover⟩ := links runtime valid linked call process validCall ht hs
      exact ⟨root, hB, hA, fun sweep => by
        obtain ⟨layout, _, start, sites, _⟩ := cover sweep
        exact ⟨layout, start, sites⟩⟩)
    (StageProgress.ofCoreLowering lowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨root, hB, hA, cover⟩ := links runtime valid linked call process validCall ht hs
      rw [← hB, ← hA]
      exact sink_infinite runtime run program root cover))

/-! ## Section 2: Constructor-Dispatched `specLoopSite_progress` & `opt.spec.spec_loops` Bridge -/

private theorem eraseRuntimeEvents_charge_fst (slice reds cost : Nat) :
    eraseRuntimeEvents (Spec.charge slice reds cost).1 = [] := by
  unfold Spec.charge
  split <;> rfl

private theorem unrollSegment_to_fullSegment {World : Type} {runtime : Runtime World}
    {source : Program} {s replayed : State World} {costs : List Nat}
    (path : UnrollSimulation.Segment runtime source s costs replayed) :
    ∃ n trace,
      Segment (FullSsa.step runtime source) s n trace replayed ∧
      eraseRuntimeEvents trace = [] ∧
      (n = 0 → replayed = s ∧ trace = []) := by
  induction path with
  | refl state =>
    exact ⟨0, [], Segment.nil state, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | pure first _ _ ih =>
    obtain ⟨n, trace, seg, hobs, _⟩ := ih
    exact ⟨n + 1, [] ++ trace, Segment.cons first seg, by simpa using hobs, fun h => by cases h⟩
  | charge first _ ih =>
    obtain ⟨n, trace, seg, hobs, _⟩ := ih
    refine ⟨n + 1, (Spec.charge runtime.sliceReds _ _).1 ++ trace,
      Segment.cons first.step_eq seg, ?_, fun h => by cases h⟩
    rw [eraseRuntimeEvents_append, eraseRuntimeEvents_charge_fst, List.nil_append, hobs]

private theorem progress_of_matchStep_stutter {World : Type} {runtime : Runtime World}
    {source target : Program} {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    {output : Trace} {t' : State World}
    (hmatch : MatchStep (FullSsa.step runtime source) related s (FullSsa.step runtime target t))
    (targetStep : FullSsa.step runtime target t = .next output t')
    (stutterRank : ∀ {output t'}, FullSsa.step runtime target t = .next output t' →
      related s t' → rank t' s < rank t s) :
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      related s' t' ∧
      eraseRuntimeEvents trace = eraseRuntimeEvents output ∧
      (n = 0 → rank t' s' < rank t s) := by
  rw [targetStep] at hmatch
  obtain ⟨actual, next, steps, hObs, hRel⟩ := hmatch
  obtain ⟨n, seg⟩ := steps_to_segment steps
  cases n with
  | zero =>
    cases seg
    exact ⟨0, [], s, .nil s, hRel, hObs, fun _ => stutterRank targetStep hRel⟩
  | succ m =>
    exact ⟨m + 1, actual, next, seg, hRel, hObs, fun h => by omega⟩

/-- Constructor-dispatched stuttering progress for real Aeneas-extracted
`SpecLoop.Site`:
- `matchingCharge` automatically produces `1` source step (zero rank premise).
- `commit` automatically produces `≥ 1` source steps whenever the source
  `UnrollSimulation.Segment` is non-empty (`.pure` / `.charge`); only `.refl`
  falls back to `stutterRank`.
- The 7 genuinely target-only stuttering constructors (`guard`, `guardFailure`,
  `arithmetic`, `overflow`, `box`, `resume`, `charge`) use `stutterRank`.
- `retained` delegates to `retainedProgress` (matching `inlineSite_progress` /
  `specretSite_progress` in `All12/SiteProgress.lean`). -/
theorem specLoopSite_progress {World : Type} {runtime : Runtime World}
    {source target : Program}
    {prepared optimized : ssa.SsaProgram} {fi h worker : Usize}
    {body : opt.util.BitSet} {preheader : Option Usize} {known updated : opt.facts.Facts}
    {version : SpecLoop.Version prepared optimized fi h worker body preheader known updated}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat}
    {s t : State World}
    (site : SpecLoop.Site runtime source target version related s t)
    (stutterRank : ∀ {output t'}, FullSsa.step runtime target t = .next output t' →
      related s t' → rank t' s < rank t s)
    (retainedProgress : MatchStep (FullSsa.step runtime source) related s (FullSsa.step runtime target t) →
      ∀ {output t'}, FullSsa.step runtime target t = .next output t' →
      ∃ n trace s',
        Segment (FullSsa.step runtime source) s n trace s' ∧
        related s' t' ∧
        eraseRuntimeEvents trace = eraseRuntimeEvents output ∧
        (n = 0 → rank t' s' < rank t s))
    {output : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next output t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      related s' t' ∧
      eraseRuntimeEvents trace = eraseRuntimeEvents output ∧
      (n = 0 → rank t' s' < rank t s) := by
  cases site with
  | guard hfail atCode read bounds joined =>
    exact progress_of_matchStep_stutter
      (SpecLoop.Site.guard hfail atCode read bounds joined).matches targetStep stutterRank
  | guardFailure hfail atCode read failed joined =>
    exact progress_of_matchStep_stutter
      (SpecLoop.Site.guardFailure hfail atCode read failed joined).matches targetStep stutterRank
  | arithmetic atCode left right bounds joined =>
    exact progress_of_matchStep_stutter
      (SpecLoop.Site.arithmetic atCode left right bounds joined).matches targetStep stutterRank
  | overflow atCode left right ovf joined =>
    exact progress_of_matchStep_stutter
      (SpecLoop.Site.overflow atCode left right ovf joined).matches targetStep stutterRank
  | box atCode read joined =>
    exact progress_of_matchStep_stutter
      (SpecLoop.Site.box atCode read joined).matches targetStep stutterRank
  | resume atTail joined =>
    exact progress_of_matchStep_stutter
      (SpecLoop.Site.resume atTail joined).matches targetStep stutterRank
  | charge atCode joined =>
    exact progress_of_matchStep_stutter
      (SpecLoop.Site.charge atCode joined).matches targetStep stutterRank
  | matchingCharge left right joined =>
    have sStep := (UnrollSimulation.check_step runtime source s _ left.placed).step_eq
    have tStep := (UnrollSimulation.check_step runtime target t _ right.placed).step_eq
    rw [tStep, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    refine ⟨1, (Spec.charge runtime.sliceReds s.process.reds _).1, _,
      by simpa only [List.append_nil] using Segment.cons sStep (.nil _), joined, ?_,
      fun h => by omega⟩
    rw [eraseRuntimeEvents_charge_fst, eraseRuntimeEvents_charge_fst]
  | commit path charged joined =>
    rw [charged.step_eq, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    obtain ⟨n, trace, seg, hobs, hzero⟩ := unrollSegment_to_fullSegment path
    refine ⟨n, trace, _, seg, joined, ?_, fun hn0 => ?_⟩
    · rw [hobs, eraseRuntimeEvents_charge_fst]
    · obtain ⟨rfl, _⟩ := hzero hn0
      exact stutterRank charged.step_eq joined
  | retained matched =>
    exact retainedProgress matched targetStep

/-- Derive `InfiniteTraceRefinesAt` for a single real `SpecLoop.Linked`
versioned loop using constructor-dispatched `specLoopSite_progress`. -/
theorem specLoop_version_infinite {World : Type}
    {runtime : Runtime World} {source target : Program} {s₀ t₀ : State World}
    {prepared optimized : ssa.SsaProgram} {fi h worker : Usize}
    {body : opt.util.BitSet} {preheader : Option Usize} {known updated : opt.facts.Facts}
    {version : SpecLoop.Version prepared optimized fi h worker body preheader known updated}
    (linked : SpecLoop.Linked runtime source target s₀ t₀ version)
    (rank : State World → State World → Nat)
    (stutterRank : ∀ {s t output t'},
      PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
      linked.related s t →
      FullSsa.step runtime target t = .next output t' →
      linked.related s t' →
      rank t' s < rank t s)
    (retainedProgress : ∀ {s t},
      PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
      linked.related s t →
      MatchStep (FullSsa.step runtime source) linked.related s (FullSsa.step runtime target t) →
      ∀ {output t'}, FullSsa.step runtime target t = .next output t' →
      ∃ n trace s',
        Segment (FullSsa.step runtime source) s n trace s' ∧
        linked.related s' t' ∧
        eraseRuntimeEvents trace = eraseRuntimeEvents output ∧
        (n = 0 → rank t' s' < rank t s)) :
    InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source) t₀ s₀ :=
  infinite_refines_of_paired_stutter linked.entry (fun s t hreach hrel {_ _} hstep =>
    specLoopSite_progress (rank := rank) (linked.cover s t hreach hrel)
      (fun {_ _} hT hRel' => stutterRank hreach hrel hT hRel')
      (fun hmatch {_ _} hT => retainedProgress hreach hrel hmatch hT)
      hstep)

/-- Lift a single real `SpecLoop.Linked` versioned loop to `FullTraceRefines`
(`ObservableTraceRefines` + `InfiniteTraceRefinesAt`). -/
theorem extracted_spec_loop_version_fullTraceRefines {World : Type}
    {runtime : Runtime World} {source target : Program} {s₀ t₀ : State World}
    {prepared optimized : ssa.SsaProgram} {fi h worker : Usize}
    {body : opt.util.BitSet} {preheader : Option Usize} {known updated : opt.facts.Facts}
    {version : SpecLoop.Version prepared optimized fi h worker body preheader known updated}
    (linked : SpecLoop.Linked runtime source target s₀ t₀ version)
    (rank : State World → State World → Nat)
    (stutterRank : ∀ {s t output t'},
      PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
      linked.related s t →
      FullSsa.step runtime target t = .next output t' →
      linked.related s t' →
      rank t' s < rank t s)
    (retainedProgress : ∀ {s t},
      PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
      linked.related s t →
      MatchStep (FullSsa.step runtime source) linked.related s (FullSsa.step runtime target t) →
      ∀ {output t'}, FullSsa.step runtime target t = .next output t' →
      ∃ n trace s',
        Segment (FullSsa.step runtime source) s n trace s' ∧
        linked.related s' t' ∧
        eraseRuntimeEvents trace = eraseRuntimeEvents output ∧
        (n = 0 → rank t' s' < rank t s)) :
    FullTraceRefines runtime source target s₀ t₀ where
  finite := linked.refines.1
  infinite := specLoop_version_infinite linked rank stutterRank retainedProgress

/-- Derive `InfiniteTraceRefinesAt` across the entire real Aeneas-extracted
`opt.spec.spec_loops p fi facts excluded = ok (created, q, updated)` sequence. -/
theorem specLoop_infinite {World : Type}
    (runtime : Runtime World) {p q : ssa.SsaProgram}
    {fi : Usize} {facts updated : opt.facts.Facts}
    {excluded : opt.util.BitSet} {created : alloc.vec.Vec Usize}
    (run : opt.spec.spec_loops p fi facts excluded = ok (created, q, updated))
    (program : ssa.SsaProgram → Program)
    (initial : ssa.SsaProgram → State World)
    (prepares : ∀ {before prepared h known next},
      SpecLoop.Preparation before prepared fi h known next →
      InfiniteTraceRefinesAt (FullSsa.step runtime (program prepared))
        (FullSsa.step runtime (program before)) (initial prepared) (initial before))
    (links : ∀ {prepared output h worker body preheader known next}
      (version : SpecLoop.Version prepared output fi h worker body preheader known next),
      ∃ (linked : SpecLoop.Linked runtime (program prepared) (program output)
          (initial prepared) (initial output) version)
        (rank : State World → State World → Nat),
        (∀ {s t outputEv t'},
          PairedReachable (FullSsa.step runtime (program prepared))
            (FullSsa.step runtime (program output)) (initial prepared) (initial output) s t →
          linked.related s t →
          FullSsa.step runtime (program output) t = .next outputEv t' →
          linked.related s t' →
          rank t' s < rank t s) ∧
        (∀ {s t},
          PairedReachable (FullSsa.step runtime (program prepared))
            (FullSsa.step runtime (program output)) (initial prepared) (initial output) s t →
          linked.related s t →
          MatchStep (FullSsa.step runtime (program prepared)) linked.related s
            (FullSsa.step runtime (program output) t) →
          ∀ {outputEv t'}, FullSsa.step runtime (program output) t = .next outputEv t' →
          ∃ n trace s',
            Segment (FullSsa.step runtime (program prepared)) s n trace s' ∧
            linked.related s' t' ∧
            eraseRuntimeEvents trace = eraseRuntimeEvents outputEv ∧
            (n = 0 → rank t' s' < rank t s))) :
    InfiniteTraceRefinesAt (FullSsa.step runtime (program q))
      (FullSsa.step runtime (program p)) (initial q) (initial p) := by
  have along {out : ssa.SsaProgram} {headers : alloc.vec.Vec U32} {i : Nat} {ids : List Usize}
      (sequence : SpecLoop.Sequence fi headers p i out ids) :
      InfiniteTraceRefinesAt (FullSsa.step runtime (program out))
        (FullSsa.step runtime (program p)) (initial out) (initial p) := by
    induction sequence with
    | initial => exact InfiniteTraceRefines.refl _ _
    | advance _ action prior =>
      obtain ⟨_, _, _, _, worker, rewritten, _⟩ := action
      cases SpecLoop.production_attempt (result := worker) rewritten with
      | unchanged => exact prior
      | prepared prep => exact infinite_refines_trans (prepares prep) prior
      | versioned prep version =>
        obtain ⟨linked, rank, hstutter, hret⟩ := links version
        exact infinite_refines_trans
          (specLoop_version_infinite linked rank hstutter hret)
          (infinite_refines_trans (prepares prep) prior)
  rcases SpecLoop.production_sequence run with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, sequence⟩
  · exact InfiniteTraceRefines.refl _ _
  · exact along sequence

/-- Lift the **real Aeneas-extracted `opt.spec.spec_loops p fi facts excluded = ok (created, q, updated)`**
production loop-specialization pass directly to `FullTraceRefines`
(`ObservableTraceRefines` + `InfiniteTraceRefinesAt`). -/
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
        (∀ {s t outputEv t'},
          PairedReachable (FullSsa.step runtime (program prepared))
            (FullSsa.step runtime (program output)) (initial prepared) (initial output) s t →
          linked.related s t →
          FullSsa.step runtime (program output) t = .next outputEv t' →
          linked.related s t' →
          rank t' s < rank t s) ∧
        (∀ {s t},
          PairedReachable (FullSsa.step runtime (program prepared))
            (FullSsa.step runtime (program output)) (initial prepared) (initial output) s t →
          linked.related s t →
          MatchStep (FullSsa.step runtime (program prepared)) linked.related s
            (FullSsa.step runtime (program output) t) →
          ∀ {outputEv t'}, FullSsa.step runtime (program output) t = .next outputEv t' →
          ∃ n trace s',
            Segment (FullSsa.step runtime (program prepared)) s n trace s' ∧
            linked.related s' t' ∧
            eraseRuntimeEvents trace = eraseRuntimeEvents outputEv ∧
            (n = 0 → rank t' s' < rank t s))) :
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
        obtain ⟨linked, rank, hstutter, hret⟩ := links version
        exact (prior.trans (prepares prep)).trans
          (extracted_spec_loop_version_fullTraceRefines linked rank hstutter hret)
  rcases SpecLoop.production_sequence run with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, sequence⟩
  · exact FullTraceRefines.refl runtime (program q) (initial q)
  · exact along sequence

/-- Lift `opt.spec.spec_loops` directly into `All12` `ProductionOptStage`
(combining `ProductionOptStage.ofSpecLoop`, `specLoop_infinite`, and
`StageProgress.ofCoreLowering` with zero manual `StageProgress` boilerplate). -/
theorem ProductionOptStage.ofSpecLoopFullTrace {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts updated : opt.facts.Facts}
    {excluded : opt.util.BitSet} {created : alloc.vec.Vec Usize}
    (run : opt.spec.spec_loops p fi facts excluded = ok (created, q, updated))
    (program : ssa.SsaProgram → Program)
    {external : Exports}
    (lowered : CoreToFullSsa.program q external = some (program q))
    (boundary : StageBoundary (program p) (program q))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          (∀ {before prepared h known next}, SpecLoop.Preparation before prepared fi h known next →
            ForwardRewrite.Refines runtime (program before) (program prepared)
              (initial before) (initial prepared) ∧
            InfiniteTraceRefinesAt (FullSsa.step runtime (program prepared))
              (FullSsa.step runtime (program before)) (initial prepared) (initial before)) ∧
          (∀ {prepared output h worker body preheader known next}
              (version : SpecLoop.Version prepared output fi h worker body preheader known next),
            ∃ (linked : SpecLoop.Linked runtime (program prepared) (program output)
                (initial prepared) (initial output) version)
              (rank : State World → State World → Nat),
              (∀ {u v outputEv v'},
                PairedReachable (FullSsa.step runtime (program prepared))
                  (FullSsa.step runtime (program output)) (initial prepared) (initial output) u v →
                linked.related u v →
                FullSsa.step runtime (program output) v = .next outputEv v' →
                linked.related u v' →
                rank v' u < rank v u) ∧
              (∀ {u v},
                PairedReachable (FullSsa.step runtime (program prepared))
                  (FullSsa.step runtime (program output)) (initial prepared) (initial output) u v →
                linked.related u v →
                MatchStep (FullSsa.step runtime (program prepared)) linked.related u
                  (FullSsa.step runtime (program output) v) →
                ∀ {outputEv v'}, FullSsa.step runtime (program output) v = .next outputEv v' →
                ∃ n trace u',
                  Segment (FullSsa.step runtime (program prepared)) u n trace u' ∧
                  linked.related u' v' ∧
                  eraseRuntimeEvents trace = eraseRuntimeEvents outputEv ∧
                  (n = 0 → rank v' u' < rank v u)))) :
    ProductionOptStage contract (program p) (program q) :=
  ProductionOptStage.ofSpecLoop run program boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hP, hQ, prepares, link⟩ := links runtime valid linked call process validCall ht hs
      exact ⟨initial, hP, hQ,
        fun prep => (prepares prep).1,
        fun version => by obtain ⟨lnk, _, _, _⟩ := link version; exact ⟨lnk⟩⟩)
    (StageProgress.ofCoreLowering lowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hP, hQ, prepares, link⟩ := links runtime valid linked call process validCall ht hs
      rw [← hP, ← hQ]
      exact specLoop_infinite runtime run program initial (fun prep => (prepares prep).2) link))

end BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge
