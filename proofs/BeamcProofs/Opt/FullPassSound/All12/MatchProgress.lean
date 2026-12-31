import BeamcProofs.Opt.FullPassSound.All12.ProductionStage

namespace BeamcProofs.Opt.FullPassSound

open Spec FullMachine
open Opt.Extracted
open Sim.BeamToSsa.FullTrace (reductionMachine schedulerObs)
open Mach (QuietRun)

/-- Convert a `ProgramSimulation.Steps` derivation into a counted `Segment`. -/
theorem steps_to_segment {World : Type} {step : StepFn (State World)}
    {start finish : State World} {trace : Trace}
    (steps : ProgramSimulation.Steps step start trace finish) :
    ∃ n, Segment step start n trace finish := by
  induction steps with
  | refl state => exact ⟨0, .nil state⟩
  | next first _ ih =>
    obtain ⟨n, seg⟩ := ih
    exact ⟨n + 1, .cons first seg⟩

/-- Convert a counted `Segment` into a `ProgramSimulation.Steps` derivation. -/
theorem segment_to_steps {World : Type} {step : StepFn (State World)}
    {start finish : State World} {n : Nat} {trace : Trace}
    (seg : Segment step start n trace finish) :
    ProgramSimulation.Steps step start trace finish := by
  induction seg with
  | nil state => exact .refl state
  | cons first _ ih => exact .next first ih

/-- Restrict a step function to continuing `.next` transitions, turning
terminal and suspended steps into `.stuck`. Infinite runs are unchanged. -/
def continuingOnly {S : Type} (step : StepFn S) : StepFn S := fun s =>
  match step s with
  | .next events after => .next events after
  | _ => .stuck

theorem continuingOnly_next {S : Type} {step : StepFn S} {before after : S} {events : Trace} :
    continuingOnly step before = .next events after ↔ step before = .next events after := by
  unfold continuingOnly
  cases h : step before <;> simp

theorem infiniteRun_to_continuingOnly {S : Type} {step : StepFn S} {start : S}
    {states : Nat → S} {events : Nat → Trace}
    (run : InfiniteRun step start states events) :
    InfiniteRun (continuingOnly step) start states events :=
  ⟨run.1, fun n => continuingOnly_next.mpr (run.2 n)⟩

/-- Per-step stuttering-progress obligation on `PairedReachable` state pairs:
every continuing target step matches a `Segment` of `n` source steps with
matching observable events, preserving `related`, and strictly decreasing a
well-founded `Nat` stutter measure whenever `n = 0`. -/
def PairedStepProgress {World : Type} (runtime : Runtime World)
    (source target : FullSsa.Program) (related : State World → State World → Prop)
    (rank : State World → State World → Nat) (s₀ t₀ : State World) : Prop :=
  ∀ s t,
    ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
      s₀ t₀ s t →
    related s t →
    ∀ {output t'}, FullSsa.step runtime target t = .next output t' →
      ∃ n trace s',
        Segment (FullSsa.step runtime source) s n trace s' ∧
        related s' t' ∧
        eraseInternalEvents trace = eraseInternalEvents output ∧
        (n = 0 → rank t' s' < rank t s)

/-- Non-empty (`1 → ≥ 1`) specialization of `PairedStepProgress`: every
continuing target step matches at least one continuing source step, so no
stutter measure is needed. -/
def PairedStepNonempty {World : Type} (runtime : Runtime World)
    (source target : FullSsa.Program) (related : State World → State World → Prop)
    (s₀ t₀ : State World) : Prop :=
  ∀ s t,
    ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
      s₀ t₀ s t →
    related s t →
    ∀ {output t'}, FullSsa.step runtime target t = .next output t' →
      ∃ n trace s',
        Segment (FullSsa.step runtime source) s (n + 1) trace s' ∧
        related s' t' ∧
        eraseInternalEvents trace = eraseInternalEvents output

theorem PairedStepNonempty.toProgress {World : Type} {runtime : Runtime World}
    {source target : FullSsa.Program} {related : State World → State World → Prop}
    {s₀ t₀ : State World}
    (nonempty : PairedStepNonempty runtime source target related s₀ t₀) :
    PairedStepProgress runtime source target related (fun _ _ => 0) s₀ t₀ := by
  intro s t reached rel output t' step
  obtain ⟨n, trace, s', seg, rel', obs⟩ := nonempty s t reached rel step
  exact ⟨n + 1, trace, s', seg, rel', obs, fun h => by omega⟩

/-- General `MatchStep` / `PairedReachable` → `InfiniteTraceRefinesAt` lifting
theorem: a stuttering-progress simulation on `PairedReachable` states lifts
directly into a `StutteringSimulation` on `continuingOnly`, proving that every
infinite target execution replays to an infinite source execution with identical
finite visible prefixes. -/
theorem infinite_refines_of_paired_stutter {World : Type} {runtime : Runtime World}
    {source target : FullSsa.Program} {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s₀ t₀ : State World}
    (entry : related s₀ t₀)
    (progress : PairedStepProgress runtime source target related rank s₀ t₀) :
    InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source) t₀ s₀ := by
  let sim : StutteringSimulation
      (continuingOnly (FullSsa.step runtime target)) (FullSsa.step runtime source) :=
    { related := fun t s =>
        ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
          s₀ t₀ s t ∧ related s t
      rank := rank
      continuing := by
        intro t s ⟨reached, rel⟩ output t' hstep
        have targetStep := continuingOnly_next.mp hstep
        obtain ⟨n, trace, s', seg, rel', obs, dec⟩ := progress s t reached rel targetStep
        have targetSteps : ProgramSimulation.Steps (FullSsa.step runtime target) t output t' := by
          simpa only [List.append_nil] using ProgramSimulation.Steps.next targetStep (.refl t')
        exact ⟨n, trace, s', seg,
          ⟨reached.extend (segment_to_steps seg) targetSteps obs, rel'⟩, obs, dec⟩
      finished := by
        intro t _ _ _ _ hstep
        unfold continuingOnly at hstep
        cases h : FullSsa.step runtime target t <;> simp [h] at hstep
      suspended := by
        intro t _ _ _ _ hstep
        unfold continuingOnly at hstep
        cases h : FullSsa.step runtime target t <;> simp [h] at hstep }
  intro states events run
  have startRel : sim.related t₀ s₀ := ⟨⟨[], [], .refl _, .refl _, rfl⟩, entry⟩
  exact sim.infinite startRel (infiniteRun_to_continuingOnly run)

/-- Lockstep / non-empty (`1 → ≥ 1`) corollary of `infinite_refines_of_paired_stutter`. -/
theorem infinite_refines_of_paired_nonempty {World : Type} {runtime : Runtime World}
    {source target : FullSsa.Program} {related : State World → State World → Prop}
    {s₀ t₀ : State World}
    (entry : related s₀ t₀)
    (nonempty : PairedStepNonempty runtime source target related s₀ t₀) :
    InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source) t₀ s₀ :=
  infinite_refines_of_paired_stutter entry nonempty.toProgress

private theorem quietRun_invariant {M : Mach.RedsMachine} (P : M.St → Prop)
    (preserve : ∀ {a b}, P a → M.step a none b → P b)
    {n : Nat} {before after : M.St} (run : QuietRun M n before after) (start : P before) :
    P after := by
  induction run with
  | zero => exact start
  | succ first _ ih => exact ih (preserve start first)

private theorem quietRun_ssaLocal_reachable {World : Type} {runtime : Runtime World}
    {program : FullSsa.Program} {pointId : State World → Nat} {edges : Nat → Nat → Prop}
    {checks : Nat → Prop} {n : Nat} {before after : State World}
    (run : QuietRun (reductionMachine (ssaLocalStep runtime program) pointId edges checks) n before after)
    (start : ProgramReachable runtime program before) :
    ProgramReachable runtime program after :=
  quietRun_invariant (ProgramReachable runtime program)
    (fun reached step => by
      obtain ⟨_, take, _⟩ := step
      exact .next reached (scopedStep_next.mp take).1)
    run start

/-- Relational quiet-replay obligation restricted to `ProgramReachable` target
states, matching a non-charging quiet local target step to a quiet local source
run (with a bounded local phase decreasing on zero-source-step stutters). -/
structure ReachablePreemptionReplay {World : Type} (runtime : Runtime World)
    (source target : FullSsa.Program) (related : State World → State World → Prop) where
  covered : ∀ t, ProgramReachable runtime target t →
    ∃ s, ProgramReachable runtime source s ∧ related t s
  sameReds : ∀ {t s}, related t s → s.process.reds = t.process.reds
  phase : State World → Nat
  limit : Nat
  phaseBound : ∀ state, phase state ≤ limit
  reductions : ∀ {before trace after},
    ProgramReachable runtime target before →
    ssaLocalStep runtime target before = .next trace after →
    schedulerObs trace = none →
    after.process.reds ≤ before.process.reds
  replay : ∀ (cert : PreemptionCertificate (reachableLocalStep runtime source))
      {before trace after sourceBefore},
    ProgramReachable runtime target before →
    ProgramReachable runtime source sourceBefore →
    ssaLocalStep runtime target before = .next trace after →
    schedulerObs trace = none →
    after.process.reds = before.process.reds →
    related before sourceBefore →
    ∃ steps sourceAfter,
      related after sourceAfter ∧
      QuietRun (reductionMachine (ssaLocalStep runtime source) cert.pointId cert.edges cert.checks)
        steps sourceBefore sourceAfter ∧
      (steps = 0 → phase after < phase before)

/-- General soft-realtime preemption certificate preservation theorem: any
`ReachablePreemptionReplay` lifts `PreemptionCertificate (reachableLocalStep runtime source)`
to `PreemptionCertificate (reachableLocalStep runtime target)`. -/
noncomputable def preemption_of_reachable_replay {World : Type} {runtime : Runtime World}
    {source target : FullSsa.Program} {related : State World → State World → Prop}
    (replay : ReachablePreemptionReplay runtime source target related)
    (cert : PreemptionCertificate (reachableLocalStep runtime source)) :
    PreemptionCertificate (reachableLocalStep runtime target) := by
  classical
  let rel : State World → State World → Prop := fun t s =>
    if ProgramReachable runtime target t then
      ProgramReachable runtime source s ∧ related t s
    else
      s = t
  refine PreemptionCertificate.ofRelationalNonChargingReplay cert rel ?_ ?_
    replay.phase replay.limit replay.phaseBound ?_ ?_
  · intro t
    by_cases hReach : ProgramReachable runtime target t
    · obtain ⟨s, hSrc, hRel⟩ := replay.covered t hReach
      exact ⟨s, by simp [rel, hReach, hSrc, hRel]⟩
    · exact ⟨t, by simp [rel, hReach]⟩
  · intro t s hRel
    by_cases hReach : ProgramReachable runtime target t
    · simp only [rel, hReach, ↓reduceIte] at hRel
      exact replay.sameReds hRel.2
    · simp only [rel, hReach, ↓reduceIte] at hRel
      rw [hRel]
  · intro before trace after take quiet
    obtain ⟨hReach, hLocal⟩ := reachableLocalStep_next.mp take
    exact replay.reductions hReach hLocal quiet
  · intro before trace after sourceBefore take quiet noCharge hRel
    obtain ⟨hReach, hLocal⟩ := reachableLocalStep_next.mp take
    simp only [rel, hReach, ↓reduceIte] at hRel
    obtain ⟨hSrcReach, hRelated⟩ := hRel
    obtain ⟨steps, sourceAfter, hAfterRel, hQuiet, hPhase⟩ :=
      replay.replay cert hReach hSrcReach hLocal quiet noCharge hRelated
    have hTargetAfter : ProgramReachable runtime target after :=
      .next hReach (scopedStep_next.mp hLocal).1
    have hSrcAfter : ProgramReachable runtime source sourceAfter :=
      quietRun_ssaLocal_reachable hQuiet hSrcReach
    exact ⟨steps, sourceAfter, by simp [rel, hTargetAfter, hSrcAfter, hAfterRel],
      hSrcReach.local_quiet_run hQuiet, hPhase⟩

/-- Lockstep / non-empty (`steps ≥ 1`) specialization of
`preemption_of_reachable_replay`: when every quiet non-charging local target
step replays to at least one quiet local source step, no phase bound is needed. -/
noncomputable def preemption_of_reachable_nonempty_replay {World : Type} {runtime : Runtime World}
    {source target : FullSsa.Program} {related : State World → State World → Prop}
    (covered : ∀ t, ProgramReachable runtime target t →
      ∃ s, ProgramReachable runtime source s ∧ related t s)
    (sameReds : ∀ {t s}, related t s → s.process.reds = t.process.reds)
    (reductions : ∀ {before trace after},
      ProgramReachable runtime target before →
      ssaLocalStep runtime target before = .next trace after →
      schedulerObs trace = none →
      after.process.reds ≤ before.process.reds)
    (replay : ∀ (cert : PreemptionCertificate (reachableLocalStep runtime source))
        {before trace after sourceBefore},
      ProgramReachable runtime target before →
      ProgramReachable runtime source sourceBefore →
      ssaLocalStep runtime target before = .next trace after →
      schedulerObs trace = none →
      after.process.reds = before.process.reds →
      related before sourceBefore →
      ∃ steps sourceAfter,
        related after sourceAfter ∧
        QuietRun (reductionMachine (ssaLocalStep runtime source) cert.pointId cert.edges cert.checks)
          (steps + 1) sourceBefore sourceAfter)
    (cert : PreemptionCertificate (reachableLocalStep runtime source)) :
    PreemptionCertificate (reachableLocalStep runtime target) :=
  preemption_of_reachable_replay
    { covered := covered
      sameReds := sameReds
      phase := fun _ => 0
      limit := 0
      phaseBound := fun _ => Nat.le_refl 0
      reductions := reductions
      replay := fun cert {_ _ _ _} hReach hSrcReach hLocal quiet noCharge hRel => by
        obtain ⟨steps, sourceAfter, hAfterRel, hQuiet⟩ :=
          replay cert hReach hSrcReach hLocal quiet noCharge hRel
        exact ⟨steps + 1, sourceAfter, hAfterRel, hQuiet, fun h => by omega⟩ }
    cert

/-- Assemble `StageProgress` from per-entry `PairedStepProgress` (discharging
`InfiniteTraceRefinesAt`) and `ReachablePreemptionReplay` (discharging
`PreemptionCertificate` preservation). -/
theorem StageProgress.ofPairedProgress {contract : ProgramPassContract}
    {source target : FullSsa.Program}
    (infinite : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime source target related rank
            (State.initial s process call.args) (State.initial t process call.args))
    (preemption : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∃ related : State World → State World → Prop,
        Nonempty (ReachablePreemptionReplay runtime source target related)) :
    StageProgress contract source target where
  infinite := fun {_} runtime valid linked call process {_ _} validCall ht hs => by
    obtain ⟨related, rank, entry, progress⟩ :=
      infinite runtime valid linked call process validCall ht hs
    exact infinite_refines_of_paired_stutter entry progress
  preemption := fun {_} runtime valid linked cert => by
    obtain ⟨_, ⟨replay⟩⟩ := preemption runtime valid linked
    exact ⟨preemption_of_reachable_replay replay cert⟩

/-- Construct a `ProductionOptStage` directly from `StageBoundary`,
`ForwardRewrite.Refines`, per-entry `PairedStepProgress` (discharging
`InfiniteTraceRefinesAt`), and `ReachablePreemptionReplay` (discharging
`PreemptionCertificate` preservation). -/
theorem ProductionOptStage.ofRefinesWithProgress {contract : ProgramPassContract}
    {source target : FullSsa.Program}
    (boundary : StageBoundary source target)
    (refines : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ForwardRewrite.Refines runtime source target
          (State.initial s process call.args) (State.initial t process call.args))
    (infinite : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime source target related rank
            (State.initial s process call.args) (State.initial t process call.args))
    (preemption : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∃ related : State World → State World → Prop,
        Nonempty (ReachablePreemptionReplay runtime source target related)) :
    ProductionOptStage contract source target :=
  .ofRefines boundary refines (.ofPairedProgress infinite preemption)

end BeamcProofs.Opt.FullPassSound
