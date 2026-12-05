import BeamcProofs.Opt.Extracted.PipelineDriverLinks
import BeamcProofs.Opt.FullPassSound.ExtractedPassFullTraceComplete
import BeamcProofs.Opt.FullPassSound.All12.AutoBoundary

/-! # Real Extracted Production Optimizer Driver → `FullTraceRefines` (Zero `cbv`, Zero `*Cbv`)

Connects the real Aeneas-extracted top-level production optimizer drivers
`BeamcCore.Opt.opt.optimize_program` and `BeamcCore.Opt.opt.optimize_program_with_stats`
(following the exact schedule of `crates/beamc-core/src/opt.rs:254-546`:
`escape::apply` → `opt_fold` → `opt_inline_tco` (`inline` + `tco` + `bsm`) →
`opt_sroa_dualabi` (`sroa` + `dual_abi`) → 3 rounds of `SCALAR_ROUNDS`
(`scalar_pre` (`canon_cmps`, `fold_function`, `sroa_phis`, `unbox`) → `scalar_spec`
(`spec_loops`) → `scalar_post` (`peephole`, `gvn`, `licm`, `sink_boxes`) →
`opt_end_round` (`redirect_all`, `spec_return`)) → `opt_finish` (`finish_one`
with `forward_single_pred_params`/`unroll_counted` + `escape::sanitize_flags`))
directly to **`FullTraceRefines`** (simultaneous finite `ObservableTraceRefines`
and infinite `InfiniteTraceRefinesAt`, including silent divergence) — with
**zero `cbv`**, **zero legacy `*Cbv` transitive dependencies**, and **zero
whole-driver `PairedStepProgress` external premise**.

## Key Exports
1. `DriverStageFullTraceRefinements` & `PassFullTraceRefinements` (isomorphic to
   `Pipeline.DriverStageRefinements` & `Pipeline.PassRefinements`, lifted to
   `FullTraceRefines` + constructor-dispatched `*RankedSite` bridges).
2. `ProductionDriverFullTraceInputs`: high-level constructor accepting the
   constructor-dispatched ranked site bridges directly (`BsmRankedLinked`,
   `SroaRankedLink`, `SroaPhisRankedLinked`, `DualAbiRankedLinked`,
   `UnboxScalarRankedIntegerLink` + `UnboxRankedLinked`, `SpecLoopRankedLinked`,
   `SinkSimulation` ranked sweeps, `UnrollRankedProjection`).
3. `extracted_optimize_program_with_stats_fullTraceRefines` &
   `extracted_optimize_program_fullTraceRefines` (and `*_ofInputs_*`).
4. `ProductionOptStage.ofRealOptimizeProgramWithStatsFullTrace` &
   `ProductionOptStage.ofRealOptimizeProgramFullTrace` (and `*_OfInputsFullTrace`),
   eliminating the whole-driver `PairedStepProgress` external premise of
   `All12/RealOptimizeProgram.lean`.
-/

namespace BeamcProofs.Opt.FullPassSound.RealOptimizeProgramFullTrace

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Spec FullMachine FullSsa Opt.Extracted Opt.Extracted.Pipeline
open Opt.Extracted.ProgramSimulation
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge
open BeamcProofs.Opt.FullPassSound.ExtractedPassFullTrace
open BeamcProofs.Opt.FullPassSound.ExtractedPassFullTraceComplete

/-- Full-trace refinement (`ObservableTraceRefines` + `InfiniteTraceRefinesAt`)
between two `CoreSSA` programs under a shared interpretation `(program, initial)`. -/
abbrev BetweenFullTrace {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (p q : ssa.SsaProgram) : Prop :=
  FullTraceRefines runtime (program p) (program q) (initial p) (initial q)

abbrev EscapeFullTraceLink {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World) : Prop :=
  ∀ {p q facts hints noescape stats}, opt.escape.apply p facts hints noescape = ok (stats, q) →
    BetweenFullTrace runtime program initial p q

abbrev CleanupFullTraceLink {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World) : Prop :=
  ∀ {p i f g}, p.functions.val[i.val]? = some f →
    opt.rewrite.cleanup f = ok g →
    BetweenFullTrace runtime program initial p (replaceFunction p i g)

/-- Named ranked link for `InlineRefinement.Site`, matching the `*Ranked*`
structures used by all other extracted passes (`BsmRankedLinked`, `SroaRankedLink`,
`SroaPhisRankedLinked`, `DualAbiRankedLinked`, `UnboxRankedLinked`,
`UnboxScalarRankedIntegerLink`, `SpecLoopRankedLinked`, `UnrollRankedProjection`). -/
structure InlineRankedLinked {World : Type} (runtime : Runtime World)
    (source target : Program) (s₀ t₀ : State World)
    {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {key : opt.inline.InlineKey}
    (_edit : InlineSite.Production p q facts next key) where
  related : State World → State World → Prop
  rank : State World → State World → Nat
  entry : related s₀ t₀
  sites : ∀ (actual : InlineSite.Production p q facts next key) s t,
    PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
    related s t → InlineRefinement.Site runtime source target actual related s t
  retained : ∀ s t,
    PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
    related s t →
    MatchStep (FullSsa.step runtime source) related s (FullSsa.step runtime target t) →
    ∀ {output t'}, FullSsa.step runtime target t = .next output t' →
      ∃ n trace s',
        Segment (FullSsa.step runtime source) s n trace s' ∧
        related s' t' ∧
        eraseRuntimeEvents trace = eraseRuntimeEvents output ∧
        (n = 0 → rank t' s' < rank t s)

/-- Constructor-dispatched ranked site for `Specret.Site`:
- `success` carries **zero** `rank` obligation (automatically takes `n ≥ 1` source
  steps via `specretSite_progress`).
- Only `attempt` and `fallback` require a local `Nat` rank decrease (eliminating
  the over-strong universal `stutterRank` premise on constant-state loops).
- `retained` carries step-progress directly. -/
inductive SpecretRankedSite {World : Type} (runtime : Runtime World)
    (source target : Program)
    {p q : ssa.SsaProgram} {wi si : Usize}
    (out : Specret.Production p q wi si)
    (related : State World → State World → Prop)
    (rank : State World → State World → Nat) (s t : State World) : Prop where
  | attempt {t' : State World} :
      Specret.ReplayStep runtime target t t' →
      related s t' →
      rank t' s < rank t s →
      SpecretRankedSite runtime source target out related rank s t
  | fallback (site : Specret.FallbackSite runtime target out related s t) :
      (let cost := if site.edge.target ≤ t.frame.point.pc then 1 else 0
       let next := (t.withRegs (InstDceFull.writeArguments t.frame.regs site.bindings)).atPc site.edge.target
       let reds := (Spec.charge runtime.sliceReds t.process.reds cost).2
       rank { next with process := { next.process with reds } } s < rank t s) →
      SpecretRankedSite runtime source target out related rank s t
  | success :
      Specret.SuccessSite runtime source target out related s t →
      SpecretRankedSite runtime source target out related rank s t
  | retained :
      MatchStep (FullSsa.step runtime source) related s (FullSsa.step runtime target t) →
      (∀ {obs t'}, FullSsa.step runtime target t = .next obs t' →
        ∃ n trace s',
          Segment (FullSsa.step runtime source) s n trace s' ∧
          related s' t' ∧
          eraseRuntimeEvents trace = eraseRuntimeEvents obs ∧
          (n = 0 → rank t' s' < rank t s)) →
      SpecretRankedSite runtime source target out related rank s t

theorem SpecretRankedSite.toSite {World : Type} {runtime : Runtime World}
    {source target : Program} {p q : ssa.SsaProgram} {wi si : Usize}
    {out : Specret.Production p q wi si}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : SpecretRankedSite runtime source target out related rank s t) :
    Specret.Site runtime source target out related s t := by
  cases site with
  | attempt step rel _ => exact .attempt step rel
  | fallback site _ => exact .fallback site
  | success site => exact .success site
  | retained m _ => exact .retained m

theorem specretRankedSite_progress {World : Type} {runtime : Runtime World}
    {source target : Program} {p q : ssa.SsaProgram} {wi si : Usize}
    {out : Specret.Production p q wi si}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : SpecretRankedSite runtime source target out related rank s t)
    {obs : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next obs t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      related s' t' ∧
      eraseRuntimeEvents trace = eraseRuntimeEvents obs ∧
      (n = 0 → rank t' s' < rank t s) := by
  cases site with
  | attempt hstep rel hrank =>
    exact replayStep_progress hstep rel hrank targetStep
  | fallback site hrank =>
    exact replayStep_progress
      (Specret.ReplayStep.branch site.code rfl (by simpa using site.read))
      site.joined hrank targetStep
  | success succSite =>
    obtain ⟨⟨events, path, hidden⟩, _⟩ := succSite.originalRun.run
    have sourceStep : FullSsa.step runtime source succSite.originalReturn =
        returnValues succSite.originalReturn [.int succSite.raw.toInt] := by
      change (match CoreToFullSsa.codeAt source succSite.originalReturn with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime source succSite.originalReturn block) = _
      simp only [succSite.sourceCode, FullSsa.exec, FullSsa.execTerm, succSite.sourceValue]
    have tStep : FullSsa.step runtime target t = returnValues t [.int succSite.raw.toInt] := by
      change (match CoreToFullSsa.codeAt target t with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime target t block) = _
      simp only [succSite.targetCode, FullSsa.exec, FullSsa.execTerm]
      have hRead : [CoreToFullSsa.operand succSite.parameters out.wrapper.boxed].mapM
          (Operand.read t.frame.regs) = some [.int succSite.raw.toInt] := by
        simp [succSite.targetValue]
      rw [hRead]
    cases succSite.frames with
    | root _ targetStack =>
      rw [tStep, returnValues, targetStack] at targetStep
      cases targetStep
    | @caller srcFrame _ srcRest _ srcRegs _ sourceStack targetStack sourceWrites targetWrites next =>
      rw [tStep] at targetStep
      simp only [returnValues, targetStack, targetWrites, TracedStep.next.injEq] at targetStep
      obtain ⟨rfl, rfl⟩ := targetStep
      let reached : State World := ⟨{ srcFrame.frame with regs := srcRegs }, srcRest, succSite.originalReturn.process⟩
      have takes : FullSsa.step runtime source succSite.originalReturn = .next [] reached :=
        sourceStep.trans (by simp only [returnValues, sourceStack, sourceWrites, reached])
      obtain ⟨n, seg⟩ := steps_to_segment path
      refine ⟨n + 1, events ++ ([] ++ []), reached,
        Segment.append seg (Segment.cons takes (.nil reached)), next, ?_, fun h => by omega⟩
      simpa only [List.append_nil, eraseRuntimeEvents, List.filter_nil] using hidden
  | retained _ progress =>
    exact progress targetStep

/-- Named ranked link for `SpecretRankedSite`, aligning with the `*Ranked*` family. -/
structure SpecretRankedLinked {World : Type} (runtime : Runtime World)
    (source target : Program) (s₀ t₀ : State World)
    {p q : ssa.SsaProgram} {worker result : Usize}
    (_edit : Specret.Production p q worker result) where
  related : State World → State World → Prop
  rank : State World → State World → Nat
  entry : related s₀ t₀
  sites : ∀ (actual : Specret.Production p q worker result) s t,
    PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
    related s t → SpecretRankedSite runtime source target actual related rank s t

/-- Named ranked sweep for `SinkSimulation.Site`, aligning with the `*Ranked*` family. -/
structure SinkRankedSweep {World : Type} (runtime : Runtime World)
    (source target : Program) (s₀ t₀ : State World)
    {input output : ssa.SsaFunction} {count : U32}
    (sweep : SinkLayout.Sweep input output count) where
  layout : Relocation
  rank : State World → State World → Nat
  start : StateAgreement layout s₀ t₀
  sites : ∀ u v,
    PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ u v →
    StateAgreement layout u v →
    SinkSimulation.Site runtime source target layout sweep u v
  insertedRank : ∀ {sCur tCur : State World}
      (atDest : SinkSimulation.ProjectedSite sweep output target tCur)
      (value : FullVal),
    rank (atDest.advance value) sCur < rank tCur sCur

/-! ## Section 1: Pure-Symbolic `FullTraceRefines` Lifting of Driver Control Flow

Note: `PipelineDriverBoundary.lean`, `PipelineSroa.lean`, and `PipelineDriverLinks.lean`
are transitive dependencies of legacy `*Cbv` modules, so the small structural preservation
helpers (`begin_loop_preserves_program_ft`, `sroa_origins_preserve_program_ft`,
`dualabi_origins_preserve_program_ft`, `selected_after_replacement_ft`,
`replace_same_slot_ft`) remain local here to strictly preserve **0 legacy `*Cbv` rebuilds**. -/

private theorem result_fullTraceRefines {World : Type} (runtime : Runtime World)
    {run : opt.OptRun} {original output : ssa.SsaProgram} {valid : Bool} {stats : opt.OptStats}
    (result : opt.opt_result run original valid = ok (output, stats))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (kept : run.empty = true ∨ (run.fell_back = false ∧ valid = true) →
      BetweenFullTrace runtime program initial original run.p) :
    BetweenFullTrace runtime program initial original output := by
  cases empty : run.empty
  · cases failed : run.fell_back
    · cases valid
      · rw [result_fallback run original false empty (.inr rfl)] at result
        cases ok_injective result
        exact FullTraceRefines.refl runtime _ _
      · rw [result_valid run original failed] at result
        cases ok_injective result
        exact kept (.inr ⟨failed, rfl⟩)
    · rw [result_fallback run original valid empty (.inl failed)] at result
      cases ok_injective result
      exact FullTraceRefines.refl runtime _ _
  · rw [result_empty run original valid empty] at result
    cases ok_injective result
    exact kept (.inl empty)

private theorem begin_loop_preserves_program_ft
    {plan : witness.ProgramWitness} {facts next : opt.facts.Facts} {stats nextStats : opt.OptStats}
    {p q : ssa.SsaProgram} {index : Usize} {sites hints noescape}
    (ran : opt.opt_begin_with_facts_loop plan facts stats p index =
      ok (sites, hints, noescape, next, nextStats, q)) : q = p := by
  unfold opt.opt_begin_with_facts_loop at ran
  refine loop_partial _ (fun _ => True) (fun (_, _, _, _, _, out) => out = p)
    ?_ _ trivial _ ran
  rintro ⟨_, _, _⟩ _
  constructor
  · intro out stop
    simp only [opt.opt_begin_with_facts_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop
      rfl
  · intro _ _
    trivial

private theorem begin_with_facts_fullTraceRefines {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (escape : EscapeFullTraceLink runtime program initial)
    {p : ssa.SsaProgram} {plan : witness.ProgramWitness} {facts : opt.facts.Facts}
    {run : opt.OptRun} (ran : opt.opt_begin_with_facts p plan facts = ok run) :
    BetweenFullTrace runtime program initial p run.p := by
  unfold opt.opt_begin_with_facts at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  split at ran
  · simp only [clone_program, bind_ok] at ran
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp ran
    cases ok_injective saved
    exact FullTraceRefines.refl runtime _ _
  · obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    simp only [clone_program, bind_ok] at ran
    obtain ⟨⟨_, _, _, _, _, fromLoop⟩, loopRun, ran⟩ := (bind_eq_ok _ _ _).mp ran
    have same := begin_loop_preserves_program_ft loopRun
    subst fromLoop
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨⟨_, _⟩, rewritten, saved⟩ := (bind_eq_ok _ _ _).mp ran
    cases ok_injective saved
    exact escape rewritten

private theorem begin_fullTraceRefines {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (escape : EscapeFullTraceLink runtime program initial)
    {p : ssa.SsaProgram} {plan : witness.ProgramWitness} {run : opt.OptRun}
    (ran : opt.opt_begin p plan = ok (core.result.Result.Ok run)) :
    BetweenFullTrace runtime program initial p run.p := by
  unfold opt.opt_begin at ran
  obtain ⟨checked, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases checked with
  | Ok accepted =>
    cases accepted
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at ran
    obtain ⟨_, started, saved⟩ := (bind_eq_ok _ _ _).mp ran
    cases ok_injective saved
    unfold opt.opt_begin_checked at started
    obtain ⟨_, _, inner⟩ := (bind_eq_ok _ _ _).mp started
    exact begin_with_facts_fullTraceRefines runtime program initial escape inner
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      bind_ok] at ran

/-- Full-trace contracts for the sequential scalar schedule (`SCALAR_ROUNDS`). -/
structure ScalarStageFullTraceRefinements {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World) : Prop where
  pre : ∀ {p q facts next i stats nextStats},
    opt.scalar_pre p facts i stats = ok (q, next, nextStats) →
    BetweenFullTrace runtime program initial p q
  speculate : ∀ {p q i}, opt.scalar_spec p i = ok q →
    BetweenFullTrace runtime program initial p.p q.p
  post : ∀ {p q facts next i stats nextStats},
    opt.scalar_post p facts i stats = ok (q, next, nextStats) →
    BetweenFullTrace runtime program initial p q
  endRound : ∀ {p q round}, opt.opt_end_round p round = ok q →
    BetweenFullTrace runtime program initial p.p q.p

/-- Full-trace contracts for the final per-function cleanup and flag sanitization. -/
structure FinishStageFullTraceRefinements {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World) : Prop where
  one : ∀ {p i f g}, p.functions.val[i.val]? = some f → opt.finish_one f = ok g →
    BetweenFullTrace runtime program initial p (replaceFunction p i g)
  flags : ∀ {before after plan}, opt.opt_finish_flags before plan = ok after →
    BetweenFullTrace runtime program initial before.p after.p

/-- Full-trace semantic contracts for the stages scheduled by the extracted Rust driver
(`crates/beamc-core/src/opt.rs:254-546`). -/
structure DriverStageFullTraceRefinements {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World) : Prop where
  escape : EscapeFullTraceLink runtime program initial
  fold : ∀ {run out}, opt.opt_fold run = ok out →
    BetweenFullTrace runtime program initial run.p out.p
  inlineTco : ∀ {run out}, opt.opt_inline_tco run = ok out →
    BetweenFullTrace runtime program initial run.p out.p
  sroaDualAbi : ∀ {run out plan}, opt.opt_sroa_dualabi run plan = ok out →
    BetweenFullTrace runtime program initial run.p out.p
  scalar : ScalarStageFullTraceRefinements runtime program initial
  finish : FinishStageFullTraceRefinements runtime program initial

private theorem scalar_loop_fullTraceRefines {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (stages : ScalarStageFullTraceRefinements runtime program initial)
    {run : opt.OptRun} {round : U32} {i : Usize} {rows : RunResult}
    (ran : opt.scalar_round_loop run round i = ok rows) :
    BetweenFullTrace runtime program initial run.p (resultProgram rows) := by
  unfold opt.scalar_round_loop at ran
  refine loop_partial _ (fun (current, _) => BetweenFullTrace runtime program initial run.p current.p)
    (fun out => BetweenFullTrace runtime program initial run.p (resultProgram out))
    ?_ _ (FullTraceRefines.refl runtime _ _) _ ran
  rintro ⟨current, index⟩ prior
  constructor
  · intro out stop
    simp only [opt.scalar_round_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop
      exact prior
  · rintro ⟨_, _⟩ advanced
    simp only [opt.scalar_round_loop.body] at advanced
    split at advanced
    · obtain ⟨⟨prepared, _, _⟩, pre, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨speculated, spec, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _, _⟩, post, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp advanced
      have middle : BetweenFullTrace runtime program initial prepared speculated.p := by
        split at spec
        · exact stages.speculate spec
        · cases ok_injective spec
          exact FullTraceRefines.refl runtime _ _
      cases ok_injective saved
      exact prior.trans ((stages.pre pre).trans (middle.trans (stages.post post)))
    · cases ok_injective advanced

private theorem scalar_round_fullTraceRefines {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (stages : ScalarStageFullTraceRefinements runtime program initial)
    {run out : opt.OptRun} {round : U32} (ran : opt.scalar_round run round = ok out) :
    BetweenFullTrace runtime program initial run.p out.p := by
  unfold opt.scalar_round at ran
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, loopRun, last⟩ :=
    (bind_eq_ok _ _ _).mp ran
  exact (scalar_loop_fullTraceRefines runtime program initial stages loopRun).trans
    (stages.endRound last)

private theorem scalar_rounds_fullTraceRefines {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (stages : ScalarStageFullTraceRefinements runtime program initial)
    {run out : opt.OptRun} {round : U32}
    (ran : opt.optimize_program_with_stats_loop run round = ok out) :
    BetweenFullTrace runtime program initial run.p out.p := by
  unfold opt.optimize_program_with_stats_loop at ran
  refine loop_partial _ (fun (current, _) => BetweenFullTrace runtime program initial run.p current.p)
    (fun out => BetweenFullTrace runtime program initial run.p out.p)
    ?_ _ (FullTraceRefines.refl runtime _ _) _ ran
  rintro ⟨current, index⟩ prior
  constructor
  · intro out stop
    simp only [opt.optimize_program_with_stats_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop
      exact prior
  · rintro ⟨_, _⟩ advanced
    simp only [opt.optimize_program_with_stats_loop.body] at advanced
    split at advanced
    · obtain ⟨_, step, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp advanced
      cases ok_injective saved
      exact prior.trans (scalar_round_fullTraceRefines runtime program initial stages step)
    · cases ok_injective advanced

private theorem finish_loop_fullTraceRefines {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (finish : FinishStageFullTraceRefinements runtime program initial)
    {run : opt.OptRun} {i : Usize} {rows : RunResult}
    (ran : opt.opt_finish_loop run i = ok rows) :
    BetweenFullTrace runtime program initial run.p (resultProgram rows) := by
  unfold opt.opt_finish_loop at ran
  refine loop_partial _ (fun (current, _) => BetweenFullTrace runtime program initial run.p current.p)
    (fun out => BetweenFullTrace runtime program initial run.p (resultProgram out))
    ?_ _ (FullTraceRefines.refl runtime _ _) _ ran
  rintro ⟨current, index⟩ prior
  constructor
  · intro out stop
    simp only [opt.opt_finish_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop
      exact prior
  · rintro ⟨_, _⟩ advanced
    simp only [opt.opt_finish_loop.body] at advanced
    split at advanced
    · obtain ⟨⟨_, put⟩, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, rewritten, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨selected, rfl⟩ := function_writeback read
      cases ok_injective saved
      exact prior.trans (finish.one selected rewritten)
    · cases ok_injective advanced

private theorem finish_fullTraceRefines {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (finish : FinishStageFullTraceRefinements runtime program initial)
    {run : opt.OptRun} {plan : witness.ProgramWitness} {original output : ssa.SsaProgram}
    {stats : opt.OptStats} (prior : BetweenFullTrace runtime program initial original run.p)
    (ran : opt.opt_finish run original plan = ok (output, stats)) :
    BetweenFullTrace runtime program initial original output := by
  unfold opt.opt_finish at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  split at ran
  · exact result_fullTraceRefines runtime ran program initial (fun _ => prior)
  · obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, loopRun, ran⟩ :=
      (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, flags, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, _, selected⟩ := (bind_eq_ok _ _ _).mp ran
    exact result_fullTraceRefines runtime selected program initial (fun _ =>
      prior.trans ((finish_loop_fullTraceRefines runtime program initial finish loopRun).trans
        (finish.flags flags)))

/-- End-to-end `FullTraceRefines` for the real extracted `opt.optimize_program_with_stats`
driver given stage-level `DriverStageFullTraceRefinements`. -/
theorem extracted_optimize_program_with_stats_driver_fullTraceRefines
    {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (stages : DriverStageFullTraceRefinements runtime program initial)
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (ran : opt.optimize_program_with_stats p plan = ok (core.result.Result.Ok (q, stats))) :
    BetweenFullTrace runtime program initial p q := by
  unfold opt.optimize_program_with_stats at ran
  obtain ⟨started, begin, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases started with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at ran
  | Ok run =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at ran
    obtain ⟨_, folded, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, firstCheck, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, inlined, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, secondCheck, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, replaced, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, finalCheck, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨ready, prepared, ran⟩ := (bind_eq_ok _ _ _).mp ran
    have beforeRounds : BetweenFullTrace runtime program initial p ready.p := by
      rw [prepare_rounds_preserves_program prepared,
        checkpoint_preserves_program finalCheck]
      apply (begin_fullTraceRefines runtime program initial stages.escape begin).trans
      apply (stages.fold folded).trans
      rw [← checkpoint_preserves_program firstCheck]
      apply (stages.inlineTco inlined).trans
      rw [← checkpoint_preserves_program secondCheck]
      exact stages.sroaDualAbi replaced
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    split at ran
    · obtain ⟨_, rounds, ran⟩ := (bind_eq_ok _ _ _).mp ran
      obtain ⟨⟨_, _⟩, finished, saved⟩ := (bind_eq_ok _ _ _).mp ran
      cases ok_injective saved
      exact finish_fullTraceRefines runtime program initial stages.finish
        (beforeRounds.trans (scalar_rounds_fullTraceRefines runtime program initial stages.scalar rounds))
        finished
    · obtain ⟨⟨_, _⟩, finished, saved⟩ := (bind_eq_ok _ _ _).mp ran
      cases ok_injective saved
      exact finish_fullTraceRefines runtime program initial stages.finish beforeRounds finished

/-- End-to-end `FullTraceRefines` for the real extracted `opt.optimize_program`
driver given stage-level `DriverStageFullTraceRefinements`. -/
theorem extracted_optimize_program_driver_fullTraceRefines
    {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (stages : DriverStageFullTraceRefinements runtime program initial)
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (core.result.Result.Ok q)) :
    BetweenFullTrace runtime program initial p q := by
  unfold opt.optimize_program at ran
  obtain ⟨checked, fromDriver, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases checked with
  | Err err => cases ok_injective ran
  | Ok pair =>
    obtain ⟨_, _⟩ := pair
    cases ok_injective ran
    exact extracted_optimize_program_with_stats_driver_fullTraceRefines
      runtime program initial stages fromDriver

/-! ## Section 2: Per-Stage Full-Trace Helpers (`fold`, `inline`, `tco`, `sroa+dualabi`, `scalar_*`, `end_round`, `finish_one`) -/

private theorem fold_one_fullTraceRefines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {i : Usize}
    (run : opt.fold_one p facts i = ok (q, next))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (fold : ∀ {p q facts next}, opt.fold.fold_function p i facts true = ok (q, next) →
      BetweenFullTrace runtime program initial p q)
    (clean : CleanupFullTraceLink runtime program initial) :
    BetweenFullTrace runtime program initial p q := by
  unfold opt.fold_one at run
  obtain ⟨⟨_, _⟩, folded, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, put⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, cleaned, saved⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨selected, rfl⟩ := function_writeback read
  cases ok_injective saved
  exact (fold folded).trans (clean selected cleaned)

private theorem fold_loop_fullTraceRefines {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    {run : opt.OptRun} {i : Usize} {rows : RunResult}
    (ran : opt.opt_fold_loop run i = ok rows)
    (fold : ∀ {p q facts next index}, opt.fold_one p facts index = ok (q, next) →
      BetweenFullTrace runtime program initial p q) :
    BetweenFullTrace runtime program initial run.p (resultProgram rows) := by
  unfold opt.opt_fold_loop at ran
  refine loop_partial _ (fun (current, _) => BetweenFullTrace runtime program initial run.p current.p)
    (fun out => BetweenFullTrace runtime program initial run.p (resultProgram out))
    ?_ _ (FullTraceRefines.refl runtime _ _) _ ran
  rintro ⟨current, index⟩ prior
  constructor
  · intro out stop
    simp only [opt.opt_fold_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop
      exact prior
  · rintro ⟨_, _⟩ advanced
    simp only [opt.opt_fold_loop.body] at advanced
    split at advanced
    · obtain ⟨⟨_, _⟩, folded, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp advanced
      cases ok_injective saved
      exact prior.trans (fold folded)
    · cases ok_injective advanced

private theorem fold_fullTraceRefines {World : Type} (runtime : Runtime World)
    {run out : opt.OptRun} (ran : opt.opt_fold run = ok out)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (fold : ∀ {p q facts next i}, opt.fold.fold_function p i facts true = ok (q, next) →
      BetweenFullTrace runtime program initial p q)
    (clean : CleanupFullTraceLink runtime program initial) :
    BetweenFullTrace runtime program initial run.p out.p := by
  unfold opt.opt_fold at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  split at ran
  · cases ok_injective ran
    exact FullTraceRefines.refl runtime _ _
  · obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, loopRun, done⟩ :=
      (bind_eq_ok _ _ _).mp ran
    rw [fold_done_preserves_program done]
    exact fold_loop_fullTraceRefines runtime program initial loopRun
      (fun pass => fold_one_fullTraceRefines runtime pass program initial fold clean)

private theorem inline_fullTraceRefines {World : Type} (runtime : Runtime World)
    {run out : opt.OptRun} (ran : opt.opt_inline run = ok out)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (covered : ∀ {p q facts next key} (edit : InlineSite.Production p q facts next key),
      Nonempty (InlineRankedLinked runtime (program p) (program q) (initial p) (initial q) edit)) :
    BetweenFullTrace runtime program initial run.p out.p := by
  unfold opt.opt_inline at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  split at ran
  · cases ok_injective ran
    exact FullTraceRefines.refl runtime _ _
  · obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, loopRun, saved⟩ := (bind_eq_ok _ _ _).mp ran
    cases ok_injective saved
    unfold opt.opt_inline_loop at loopRun
    refine loop_partial _ (fun (current, _) =>
      BetweenFullTrace runtime program initial run.p current.p)
      (fun (p, _, _, _, _, _, _, _, _, _) =>
        BetweenFullTrace runtime program initial run.p p)
      ?_ _ (FullTraceRefines.refl runtime _ _) _ loopRun
    rintro ⟨current, index⟩ prior
    constructor
    · intro rows stop
      simp only [opt.opt_inline_loop.body] at stop
      split at stop
      · simp [bind_eq_ok] at stop
      · cases ok_injective stop
        exact prior
    · rintro ⟨next, i⟩ advanced
      simp only [opt.opt_inline_loop.body] at advanced
      split at advanced
      · obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨⟨changed, q, facts⟩, edited, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp advanced
        cases ok_injective saved
        cases changed
        · obtain ⟨rfl, _⟩ := inline_declined edited
          exact prior
        · obtain ⟨edit⟩ := InlineSite.production edited
          obtain ⟨lnk⟩ := covered edit
          have hStep : FullTraceRefines runtime (program current.p) (program q)
              (initial current.p) (initial q) :=
            { finite := (InlineRefinement.semantic_refinement runtime edited _ _ _ _
                lnk.related lnk.entry lnk.sites).1
              infinite := infinite_refines_of_paired_stutter lnk.entry (fun u v reached rel {_ _} step =>
                inlineSite_progress (lnk.sites edit u v reached rel) (lnk.retained u v reached rel) step) }
          exact prior.trans hStep
      · cases ok_injective advanced

private theorem tco_one_fullTraceRefines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {i : Usize} {st stats : opt.OptStats}
    (run : opt.tco_one p facts i st = ok (q, next, stats))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (tco : ∀ {p q facts next n}, opt.tco.tco p i facts = ok (n, q, next) →
      BetweenFullTrace runtime program initial p q)
    (hoist : ∀ {p f g facts next n}, p.functions.val[i.val]? = some f →
      opt.bsm.hoist_starts f facts i = ok (n, g, next) →
      BetweenFullTrace runtime program initial p (replaceFunction p i g))
    (clean : CleanupFullTraceLink runtime program initial) :
    BetweenFullTrace runtime program initial p q := by
  unfold opt.tco_one at run
  obtain ⟨⟨_, middle, _⟩, tail, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, put⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨count, movedFunction, _⟩, moved, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨selected, rfl⟩ := function_writeback read
  have beforeCleanup := (tco tail).trans (hoist selected moved)
  change (if count > 0#u32 then _ else _) = ok (q, next, stats) at run
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, put⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, cleaned, saved⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨selected, rfl⟩ := function_writeback (p := replaceFunction middle i movedFunction) read
    cases ok_injective saved
    exact beforeCleanup.trans (clean selected cleaned)
  · cases ok_injective run
    exact beforeCleanup

private theorem tco_loop_fullTraceRefines {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    {run : opt.OptRun} {i : Usize} {rows : RunResult}
    (ran : opt.opt_inline_tco_loop run i = ok rows)
    (tco : ∀ {p q facts next index stats more},
      opt.tco_one p facts index stats = ok (q, next, more) →
      BetweenFullTrace runtime program initial p q) :
    BetweenFullTrace runtime program initial run.p (resultProgram rows) := by
  unfold opt.opt_inline_tco_loop at ran
  refine loop_partial _ (fun (current, _) => BetweenFullTrace runtime program initial run.p current.p)
    (fun out => BetweenFullTrace runtime program initial run.p (resultProgram out))
    ?_ _ (FullTraceRefines.refl runtime _ _) _ ran
  rintro ⟨current, index⟩ prior
  constructor
  · intro out stop
    simp only [opt.opt_inline_tco_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop
      exact prior
  · rintro ⟨_, _⟩ advanced
    simp only [opt.opt_inline_tco_loop.body] at advanced
    split at advanced
    · obtain ⟨⟨_, _, _⟩, rewritten, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp advanced
      cases ok_injective saved
      exact prior.trans (tco rewritten)
    · cases ok_injective advanced

private theorem inline_tco_fullTraceRefines {World : Type} (runtime : Runtime World)
    {run out : opt.OptRun} (ran : opt.opt_inline_tco run = ok out)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (inlined : ∀ {before after}, opt.opt_inline before = ok after →
      BetweenFullTrace runtime program initial before.p after.p)
    (tco : ∀ {p q facts next index n}, opt.tco.tco p index facts = ok (n, q, next) →
      BetweenFullTrace runtime program initial p q)
    (hoist : ∀ {p f g i facts next n}, p.functions.val[i.val]? = some f →
      opt.bsm.hoist_starts f facts i = ok (n, g, next) →
      BetweenFullTrace runtime program initial p (replaceFunction p i g))
    (clean : CleanupFullTraceLink runtime program initial) :
    BetweenFullTrace runtime program initial run.p out.p := by
  unfold opt.opt_inline_tco at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  split at ran
  · cases ok_injective ran
    exact FullTraceRefines.refl runtime _ _
  · obtain ⟨_, inlineRun, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, loopRun, done⟩ :=
      (bind_eq_ok _ _ _).mp ran
    rw [tco_done_preserves_program done]
    exact (inlined inlineRun).trans (tco_loop_fullTraceRefines runtime program initial loopRun
      (fun pass => tco_one_fullTraceRefines runtime pass program initial tco hoist clean))

private abbrev OriginResultFT :=
  alloc.vec.Vec String × alloc.vec.Vec ssa.SsaFunction ×
    alloc.vec.Vec (U32 × U32 × U32 × ssa.FuncId) × alloc.vec.Vec ssa.LitNode ×
    alloc.vec.Vec ssa.FuncId × alloc.vec.Vec ssa.SsaRecordDef × alloc.vec.Vec U32

private def originProgramFT : OriginResultFT → ssa.SsaProgram
  | (atoms, functions, exports, literals, onLoad, records, _) =>
    ⟨atoms, functions, exports, literals, onLoad, records⟩

private theorem sroa_origins_preserve_program_ft {p : ssa.SsaProgram} {rows : OriginResultFT}
    {origin wrappers : alloc.vec.Vec U32} {i w : Usize}
    (ran : opt.opt_sroa_dualabi_loop0 p origin wrappers i w = ok rows) :
    originProgramFT rows = p := by
  unfold opt.opt_sroa_dualabi_loop0 at ran
  refine loop_partial _ (fun _ => True) (fun rows => originProgramFT rows = p) ?_ _ trivial _ ran
  rintro ⟨_, _, _⟩ _
  refine ⟨?_, fun _ _ => trivial⟩
  intro out stop
  simp only [opt.opt_sroa_dualabi_loop0.body] at stop
  split at stop
  · split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop; cases p; rfl
  · cases ok_injective stop; cases p; rfl

private theorem dualabi_origins_preserve_program_ft {p : ssa.SsaProgram} {rows : OriginResultFT}
    {origin : alloc.vec.Vec U32} {specs : alloc.vec.Vec opt.dualabi.Spec} {i : Usize}
    (ran : opt.opt_sroa_dualabi_loop1 p origin i specs = ok rows) :
    originProgramFT rows = p := by
  unfold opt.opt_sroa_dualabi_loop1 at ran
  refine loop_partial _ (fun _ => True) (fun rows => originProgramFT rows = p) ?_ _ trivial _ ran
  rintro ⟨_, _⟩ _
  refine ⟨?_, fun _ _ => trivial⟩
  intro out stop
  simp only [opt.opt_sroa_dualabi_loop1.body] at stop
  split at stop
  · simp [bind_eq_ok] at stop
  · cases ok_injective stop; cases p; rfl

private theorem sroa_dualabi_fullTraceRefines {World : Type} (runtime : Runtime World)
    {run out : opt.OptRun} {plan : witness.ProgramWitness}
    (ran : opt.opt_sroa_dualabi run plan = ok out)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (sroa : ∀ {before after fi arity} (edit : Sroa.AppliedOne before after fi arity),
      Nonempty (SroaRankedLink runtime (program before) (program after)
        (initial before) (initial after) edit))
    (dual : ∀ {before after known w wid}, opt.dualabi.valid before known w = ok true →
      DualAbi.Specialized before after (UScalar.cast .Usize w.func) wid
        w.param_types.deref w.ret_types.deref →
      Nonempty (DualAbiRankedLinked runtime (program before) (program after)
        (initial before) (initial after))) :
    BetweenFullTrace runtime program initial run.p out.p := by
  unfold opt.opt_sroa_dualabi at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  split at ran
  · cases ok_injective ran
    exact FullTraceRefines.refl runtime _ _
  · obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨⟨_, _, _, _, _⟩, replace, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨⟨_, _, _, _, _, _, _⟩, sroaOrigin, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨⟨_, _, _, _⟩, specialize, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨⟨_, _, _, _, _, _, _⟩, dualOrigin, saved⟩ := (bind_eq_ok _ _ _).mp ran
    cases ok_injective saved
    have beforeDual := sroa_origins_preserve_program_ft sroaOrigin
    have afterDual := dualabi_origins_preserve_program_ft dualOrigin
    simp only [originProgramFT] at beforeDual afterDual
    rw [beforeDual] at specialize
    dsimp only
    rw [afterDual]
    exact (extracted_sroa_fullTraceRefines runtime replace program initial sroa).trans
      (extracted_dual_abi_fullTraceRefines runtime specialize program initial dual)

private theorem scalar_pre_fullTraceRefines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {i : Usize} {st stats : opt.OptStats}
    (run : opt.scalar_pre p facts i st = ok (q, next, stats))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (compare : ∀ {p q facts next n}, opt.fold.canon_cmps p i facts = ok (n, q, next) →
      BetweenFullTrace runtime program initial p q)
    (fold : ∀ {p q facts next}, opt.fold.fold_function p i facts false = ok (q, next) →
      BetweenFullTrace runtime program initial p q)
    (phis : ∀ {p q facts next n}, opt.sroa.sroa_phis p i facts = ok (n, q, next) →
      BetweenFullTrace runtime program initial p q)
    (unbox : ∀ {p q facts next n}, opt.unbox.unbox p i facts = ok (n, q, next) →
      BetweenFullTrace runtime program initial p q)
    (clean : CleanupFullTraceLink runtime program initial) :
    BetweenFullTrace runtime program initial p q := by
  unfold opt.scalar_pre at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _⟩, compared, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, folded, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨selected, rfl⟩ := function_writeback read
  obtain ⟨_, cleaned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _⟩, replaced, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _⟩, unboxed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨selected', rfl⟩ := function_writeback read
  obtain ⟨_, final, saved⟩ := (bind_eq_ok _ _ _).mp run
  cases ok_injective saved
  exact (compare compared).trans ((fold folded).trans ((clean selected cleaned).trans
    ((phis replaced).trans ((unbox unboxed).trans (clean selected' final)))))

private theorem scalar_spec_fullTraceRefines {World : Type} (runtime : Runtime World)
    {run out : opt.OptRun} {i : Usize} (ran : opt.scalar_spec run i = ok out)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (specLoops : ∀ {p q facts next excluded created},
      opt.spec.spec_loops p i facts excluded = ok (created, q, next) →
      BetweenFullTrace runtime program initial p q)
    (clean : CleanupFullTraceLink runtime program initial) :
    BetweenFullTrace runtime program initial run.p out.p := by
  unfold opt.scalar_spec at ran
  obtain ⟨⟨_, _, _⟩, speculated, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  have beforeCleanup := specLoops speculated
  dsimp only at ran
  split at ran
  · cases ok_injective ran
    exact beforeCleanup
  · obtain ⟨⟨_, _⟩, read, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨selected, rfl⟩ := function_writeback read
    obtain ⟨_, cleaned, saved⟩ := (bind_eq_ok _ _ _).mp ran
    cases ok_injective saved
    exact beforeCleanup.trans (clean selected cleaned)

private theorem scalar_post_fullTraceRefines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {i : Usize} {st stats : opt.OptStats}
    (run : opt.scalar_post p facts i st = ok (q, next, stats))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (peephole : ∀ {p q facts next}, opt.fold.peephole p i facts = ok (q, next) →
      BetweenFullTrace runtime program initial p q)
    (gvn : ∀ {p q n}, opt.gvn.gvn p i = ok (n, q) →
      BetweenFullTrace runtime program initial p q)
    (licm : ∀ {p q facts next n}, opt.licm.licm p i facts = ok (n, q, next) →
      BetweenFullTrace runtime program initial p q)
    (sink : ∀ {p f g n}, p.functions.val[i.val]? = some f →
      opt.sink.sink_boxes f = ok (n, g) →
      BetweenFullTrace runtime program initial p (replaceFunction p i g))
    (clean : CleanupFullTraceLink runtime program initial) :
    BetweenFullTrace runtime program initial p q := by
  unfold opt.scalar_post at run
  obtain ⟨⟨_, _⟩, reduced, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, numbered, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨selected, rfl⟩ := function_writeback read
  obtain ⟨_, cleaned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, movedProgram, _⟩, moved, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨selected', rfl⟩ := function_writeback read
  obtain ⟨cleanedFunction, cleaned', run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨selected'', rfl⟩ := function_writeback (p := replaceFunction movedProgram i cleanedFunction) read
  obtain ⟨⟨_, _⟩, sunk, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp run
  cases ok_injective saved
  exact (peephole reduced).trans ((gvn numbered).trans ((clean selected cleaned).trans
    ((licm moved).trans ((clean selected' cleaned').trans (sink selected'' sunk)))))

private theorem return_loop_fullTraceRefines {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {st stats : opt.OptStats}
    {origin outOrigin : alloc.vec.Vec U32} {specs : alloc.vec.Vec opt.dualabi.Spec}
    {noSpec outNoSpec keep : opt.util.BitSet} {selected outSelected : alloc.vec.Vec Usize} {i : Usize}
    (run : opt.opt_end_round_skipping_loop p facts st origin specs noSpec keep selected i =
      ok (q, next, stats, outOrigin, outNoSpec, outSelected))
    (specReturn : ∀ {p q facts next worker result},
      opt.specret.spec_return p facts worker = ok (result, q, next) →
      BetweenFullTrace runtime program initial p q) :
    BetweenFullTrace runtime program initial p q := by
  unfold opt.opt_end_round_skipping_loop at run
  refine loop_partial _ (fun (current, _, _, _, _, _, _) =>
      BetweenFullTrace runtime program initial p current)
    (fun (out, _, _, _, _, _) => BetweenFullTrace runtime program initial p out)
    ?_ _ (FullTraceRefines.refl runtime _ _) _ run
  rintro ⟨current, _, _, _, _, _, _⟩ prior
  constructor
  · intro rows stop
    simp only [opt.opt_end_round_skipping_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop
      exact prior
  · rintro ⟨after, _, _, _, _, _, _⟩ advanced
    simp only [opt.opt_end_round_skipping_loop.body] at advanced
    split at advanced
    · obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _, _, _, _, _⟩, chosen, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp advanced
      cases ok_injective saved
      split at chosen
      · cases ok_injective chosen
        exact prior
      · obtain ⟨⟨_, _, _⟩, applied, chosen⟩ := (bind_eq_ok _ _ _).mp chosen
        obtain ⟨⟨_, _, _, _⟩, _, saved⟩ := (bind_eq_ok _ _ _).mp chosen
        cases ok_injective saved
        exact prior.trans (specReturn applied)
    · cases ok_injective advanced

private theorem end_round_skipping_fullTraceRefines {World : Type} (runtime : Runtime World)
    {run out : opt.OptRun} {round : U32} {keep : opt.util.BitSet} {selected : alloc.vec.Vec Usize}
    (ran : opt.opt_end_round_skipping run round keep = ok (selected, out))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (redirect : ∀ {p q : ssa.SsaProgram} {caller spec boxed},
      DualAbi.CallerSequence caller spec boxed p.functions q.functions →
      Nonempty (DualAbiRankedLinked runtime (program p) (program q) (initial p) (initial q)))
    (specReturn : ∀ {p q worker result} (edit : Specret.Production p q worker result),
      Nonempty (SpecretRankedLinked runtime (program p) (program q) (initial p) (initial q) edit)) :
    BetweenFullTrace runtime program initial run.p out.p := by
  unfold opt.opt_end_round_skipping at ran
  obtain ⟨⟨middle, _⟩, redirected, ran⟩ := (bind_eq_ok _ _ _).mp ran
  have beforeReturns :=
    extracted_dual_abi_redirect_fullTraceRefines runtime redirected program initial redirect
  split at ran
  · obtain ⟨⟨_, _, _, _, _, _⟩, applied, saved⟩ := (bind_eq_ok _ _ _).mp ran
    cases ok_injective saved
    apply beforeReturns.trans (return_loop_fullTraceRefines runtime program initial applied ?_)
    intro p q facts next worker result checked
    cases result with
    | none =>
      obtain ⟨rfl, _⟩ := spec_return_declined checked
      exact FullTraceRefines.refl runtime _ _
    | some id =>
      obtain ⟨edit⟩ := Specret.production checked
      obtain ⟨lnk⟩ := specReturn edit
      exact
        { finite := (Specret.semantic_refinement runtime checked _ _ _ _ lnk.related lnk.entry
            (fun actual u v reached rel => (lnk.sites actual u v reached rel).toSite)).1
          infinite := infinite_refines_of_paired_stutter lnk.entry (fun u v reached rel {_ _} step =>
            specretRankedSite_progress (lnk.sites edit u v reached rel) step) }
  · cases ok_injective ran
    exact beforeReturns

private theorem end_round_fullTraceRefines {World : Type} (runtime : Runtime World)
    {run out : opt.OptRun} {round : U32} (ran : opt.opt_end_round run round = ok out)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (applyRound : ∀ {keep selected}, opt.util.BitSet.new 0#usize = ok keep →
      opt.opt_end_round_skipping run round keep = ok (selected, out) →
      BetweenFullTrace runtime program initial run.p out.p) :
    BetweenFullTrace runtime program initial run.p out.p := by
  unfold opt.opt_end_round at ran
  obtain ⟨_, empty, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, finished, saved⟩ := (bind_eq_ok _ _ _).mp ran
  cases ok_injective saved
  exact applyRound empty finished

/-! ## Section 3: Pass-Level `PassFullTraceRefinements` & Real Driver `FullTraceRefines` -/

/-- Pass-level full-trace semantic obligations isomorphic to `Pipeline.PassRefinements`,
upgrading finite-only `Between` to `BetweenFullTrace` (`FullTraceRefines`) and
connecting directly to the constructor-dispatched `*RankedSite` bridges. -/
structure PassFullTraceRefinements {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World) : Prop where
  projection : ∀ {p q}, EscapeFlags.RefinesOnProjection p q →
    BetweenFullTrace runtime program initial p q
  cleanup : CleanupFullTraceLink runtime program initial
  fold : ∀ {p q facts next i aggressive},
    opt.fold.fold_function p i facts aggressive = ok (q, next) →
    BetweenFullTrace runtime program initial p q
  inlineSite : ∀ {p q facts next key} (edit : InlineSite.Production p q facts next key),
    Nonempty (InlineRankedLinked runtime (program p) (program q) (initial p) (initial q) edit)
  tco : ∀ {p q facts next i n}, opt.tco.tco p i facts = ok (n, q, next) →
    BetweenFullTrace runtime program initial p q
  hoist : ∀ {p f g i facts next n}, p.functions.val[i.val]? = some f →
    opt.bsm.hoist_starts f facts i = ok (n, g, next) →
    BetweenFullTrace runtime program initial p (replaceFunction p i g)
  sroa : ∀ {p q i arity} (edit : Sroa.AppliedOne p q i arity),
    Nonempty (SroaRankedLink runtime (program p) (program q) (initial p) (initial q) edit)
  dualAbi : ∀ {p q known w wid}, opt.dualabi.valid p known w = ok true →
    DualAbi.Specialized p q (UScalar.cast .Usize w.func) wid w.param_types.deref w.ret_types.deref →
    Nonempty (DualAbiRankedLinked runtime (program p) (program q) (initial p) (initial q))
  compare : ∀ {p q facts next i n}, opt.fold.canon_cmps p i facts = ok (n, q, next) →
    BetweenFullTrace runtime program initial p q
  phis : ∀ {p q facts next i n}, opt.sroa.sroa_phis p i facts = ok (n, q, next) →
    BetweenFullTrace runtime program initial p q
  unbox : ∀ {p q facts next i n}, opt.unbox.unbox p i facts = ok (n, q, next) →
    BetweenFullTrace runtime program initial p q
  specLoops : ∀ {p q i facts next excluded created},
    opt.spec.spec_loops p i facts excluded = ok (created, q, next) →
    BetweenFullTrace runtime program initial p q
  peephole : ∀ {p q facts next i}, opt.fold.peephole p i facts = ok (q, next) →
    BetweenFullTrace runtime program initial p q
  gvn : ∀ {p q i n}, opt.gvn.gvn p i = ok (n, q) →
    BetweenFullTrace runtime program initial p q
  licm : ∀ {p q facts next i n}, opt.licm.licm p i facts = ok (n, q, next) →
    BetweenFullTrace runtime program initial p q
  sink : ∀ {p f g i n}, p.functions.val[i.val]? = some f →
    opt.sink.sink_boxes f = ok (n, g) →
    BetweenFullTrace runtime program initial p (replaceFunction p i g)
  redirect : ∀ {p q : ssa.SsaProgram} {caller spec boxed},
    DualAbi.CallerSequence caller spec boxed p.functions q.functions →
    Nonempty (DualAbiRankedLinked runtime (program p) (program q) (initial p) (initial q))
  specReturn : ∀ {p q worker result} (edit : Specret.Production p q worker result),
    Nonempty (SpecretRankedLinked runtime (program p) (program q) (initial p) (initial q) edit)
  forward : ∀ {p f g i n}, p.functions.val[i.val]? = some f →
    opt.rewrite.forward_single_pred_params f = ok (n, g) →
    BetweenFullTrace runtime program initial p (replaceFunction p i g)

private theorem selected_after_replacement_ft {p : ssa.SsaProgram} {f : ssa.SsaFunction} {i : Usize}
    (selected : p.functions.val[i.val]? = some f) (g : ssa.SsaFunction) :
    (replaceFunction p i g).functions.val[i.val]? = some g := by
  simp only [replaceFunction, alloc.vec.Vec.set_val_eq,
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1]

private theorem replace_same_slot_ft (p : ssa.SsaProgram) (i : Usize) (f g : ssa.SsaFunction) :
    replaceFunction (replaceFunction p i f) i g = replaceFunction p i g := by
  unfold replaceFunction
  congr 1
  apply alloc.vec.Vec.ext
  simp [alloc.vec.Vec.set_val_eq, List.set_set]

private theorem replaceFunction_self {p : ssa.SsaProgram} {i : Usize} {f : ssa.SsaFunction}
    (selected : p.functions.val[i.val]? = some f) :
    replaceFunction p i f = p := by
  unfold replaceFunction
  cases p
  congr 1
  apply alloc.vec.Vec.ext
  rw [alloc.vec.Vec.set_val_eq]
  apply List.ext_getElem?
  intro j
  by_cases hj : i.val = j
  · subst hj
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1]
    exact selected.symm
  · exact List.getElem?_set_ne hj

private theorem finish_one_at_fullTraceRefines {World : Type} (runtime : Runtime World)
    {program : ssa.SsaProgram → Program} {initial : ssa.SsaProgram → State World}
    (links : PassFullTraceRefinements runtime program initial)
    {p : ssa.SsaProgram} {i : Usize} {f g : ssa.SsaFunction}
    (selected : p.functions.val[i.val]? = some f) (ran : opt.finish_one f = ok g) :
    BetweenFullTrace runtime program initial p (replaceFunction p i g) := by
  obtain ⟨cleaned, forwarded, _, first, middle, last⟩ := finish_one_stages ran
  have forward := links.forward (selected_after_replacement_ft selected cleaned) middle
  rw [replace_same_slot_ft] at forward
  have cleanup := links.cleanup (selected_after_replacement_ft selected forwarded) last
  rw [replace_same_slot_ft] at cleanup
  exact (links.cleanup selected first).trans (forward.trans cleanup)

/-- Assemble the full-trace driver stage contract from pass-level `PassFullTraceRefinements`. -/
theorem PassFullTraceRefinements.driver {World : Type} {runtime : Runtime World}
    {program : ssa.SsaProgram → Program} {initial : ssa.SsaProgram → State World}
    (links : PassFullTraceRefinements runtime program initial) :
    DriverStageFullTraceRefinements runtime program initial where
  escape ran := links.projection (EscapeFlags.apply_refines ran)
  fold ran := fold_fullTraceRefines runtime ran program initial links.fold links.cleanup
  inlineTco ran := inline_tco_fullTraceRefines runtime ran program initial
    (fun run => inline_fullTraceRefines runtime run program initial links.inlineSite)
    links.tco links.hoist links.cleanup
  sroaDualAbi ran := sroa_dualabi_fullTraceRefines runtime ran program initial
    links.sroa links.dualAbi
  scalar := {
    pre := fun ran => scalar_pre_fullTraceRefines runtime ran program initial
      links.compare links.fold links.phis links.unbox links.cleanup
    speculate := fun ran => scalar_spec_fullTraceRefines runtime ran program initial
      links.specLoops links.cleanup
    post := fun ran => scalar_post_fullTraceRefines runtime ran program initial
      links.peephole links.gvn links.licm links.sink links.cleanup
    endRound := fun ran => end_round_fullTraceRefines runtime ran program initial
      (fun _ stepRun => end_round_skipping_fullTraceRefines runtime stepRun program initial
        links.redirect links.specReturn)
  }
  finish := {
    one := finish_one_at_fullTraceRefines runtime links
    flags := fun ran => links.projection (finish_flags_refines ran)
  }

/-- End-to-end **`FullTraceRefines`** (finite `ObservableTraceRefines` + infinite
`InfiniteTraceRefinesAt`, including silent divergence) for the real Aeneas-extracted
production driver `BeamcCore.Opt.opt.optimize_program_with_stats`. -/
theorem extracted_optimize_program_with_stats_fullTraceRefines
    {World : Type} (runtime : Runtime World)
    {program : ssa.SsaProgram → Program} {initial : ssa.SsaProgram → State World}
    (passes : PassFullTraceRefinements runtime program initial)
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (ran : opt.optimize_program_with_stats p plan = ok (core.result.Result.Ok (q, stats))) :
    FullTraceRefines runtime (program p) (program q) (initial p) (initial q) :=
  extracted_optimize_program_with_stats_driver_fullTraceRefines
    runtime program initial passes.driver ran

/-- End-to-end **`FullTraceRefines`** (finite `ObservableTraceRefines` + infinite
`InfiniteTraceRefinesAt`, including silent divergence) for the real Aeneas-extracted
production driver `BeamcCore.Opt.opt.optimize_program`. -/
theorem extracted_optimize_program_fullTraceRefines
    {World : Type} (runtime : Runtime World)
    {program : ssa.SsaProgram → Program} {initial : ssa.SsaProgram → State World}
    (passes : PassFullTraceRefinements runtime program initial)
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (core.result.Result.Ok q)) :
    FullTraceRefines runtime (program p) (program q) (initial p) (initial q) :=
  extracted_optimize_program_driver_fullTraceRefines
    runtime program initial passes.driver ran

/-! ## Section 4: High-Level Constructor-Dispatched `ProductionDriverFullTraceInputs` -/

/-- High-level driver inputs assembled directly from the constructor-dispatched
`*RankedSite` bridges (`BsmRankedLinked`, `SroaRankedLink`, `SroaPhisRankedLinked`,
`DualAbiRankedLinked`, `UnboxScalarRankedIntegerLink` + `UnboxRankedLinked`,
`SpecLoopRankedLinked`, `SinkSimulation` ranked sweeps, `UnrollRankedProjection`)
plus pass-level `FullTraceRefines` for the remaining scalar/cleanup passes. -/
structure ProductionDriverFullTraceInputs {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World) : Prop where
  projection : ∀ {p q}, EscapeFlags.RefinesOnProjection p q →
    BetweenFullTrace runtime program initial p q
  cleanup : CleanupFullTraceLink runtime program initial
  fold : ∀ {p q facts next i aggressive},
    opt.fold.fold_function p i facts aggressive = ok (q, next) →
    BetweenFullTrace runtime program initial p q
  inlineSite : ∀ {p q facts next key} (edit : InlineSite.Production p q facts next key),
    Nonempty (InlineRankedLinked runtime (program p) (program q) (initial p) (initial q) edit)
  tco : ∀ {p q facts next i n}, opt.tco.tco p i facts = ok (n, q, next) →
    BetweenFullTrace runtime program initial p q
  hoist : ∀ {p i before after facts next h} (edit : Bsm.Hoist before after facts next i h),
    i.val < p.functions.val.length →
    Nonempty (BsmRankedLinked runtime
      (program (replaceFunction p i before)) (program (replaceFunction p i after))
      (initial (replaceFunction p i before)) (initial (replaceFunction p i after)) edit)
  sroa : ∀ {p q i arity} (edit : Sroa.AppliedOne p q i arity),
    Nonempty (SroaRankedLink runtime (program p) (program q) (initial p) (initial q) edit)
  dualAbi : ∀ {p q known w wid}, opt.dualabi.valid p known w = ok true →
    DualAbi.Specialized p q (UScalar.cast .Usize w.func) wid w.param_types.deref w.ret_types.deref →
    Nonempty (DualAbiRankedLinked runtime (program p) (program q) (initial p) (initial q))
  compare : ∀ {p q facts next i n}, opt.fold.canon_cmps p i facts = ok (n, q, next) →
    BetweenFullTrace runtime program initial p q
  phis : ∀ {fi before after known updated} (edit : SroaPhis.Round fi before after known updated),
    Nonempty (SroaPhisRankedLinked runtime (program before) (program after)
      (initial before) (initial after) edit)
  unboxSupported : ∀ {p q fi facts next count} (stages : UnboxScalar.Sequence p q fi facts next count),
    UnboxScalar.SupportedScalar p q fi facts next count stages
  unboxInt : ∀ {p q fi facts next count} (edit : UnboxScalar.IntRewrite p q fi facts next count),
    Nonempty (UnboxScalarRankedIntegerLink runtime (program p) (program q)
      (initial p) (initial q) edit)
  unboxFloat : ∀ {p q fi facts next count} (edit : Unbox.Rewrite p q fi facts next count),
    Nonempty (UnboxRankedLinked runtime (program p) (program q)
      (initial p) (initial q) edit)
  prepareLoop : ∀ {p q i header facts next}, SpecLoop.Preparation p q i header facts next →
    BetweenFullTrace runtime program initial p q
  versionLoop : ∀ {p q i header worker body preheader facts next}
    (edit : SpecLoop.Version p q i header worker body preheader facts next),
    Nonempty (SpecLoopRankedLinked runtime (program p) (program q) (initial p) (initial q) edit)
  peephole : ∀ {p q facts next i}, opt.fold.peephole p i facts = ok (q, next) →
    BetweenFullTrace runtime program initial p q
  gvn : ∀ {p q i n}, opt.gvn.gvn p i = ok (n, q) →
    BetweenFullTrace runtime program initial p q
  licm : ∀ {p q facts next i n}, opt.licm.licm p i facts = ok (n, q, next) →
    BetweenFullTrace runtime program initial p q
  sink : ∀ {p i input output count} (sweep : SinkLayout.Sweep input output count),
    i.val < p.functions.val.length →
    Nonempty (SinkRankedSweep runtime
      (program (replaceFunction p i input)) (program (replaceFunction p i output))
      (initial (replaceFunction p i input)) (initial (replaceFunction p i output)) sweep)
  redirect : ∀ {p q : ssa.SsaProgram} {caller spec boxed},
    DualAbi.CallerSequence caller spec boxed p.functions q.functions →
    Nonempty (DualAbiRankedLinked runtime (program p) (program q) (initial p) (initial q))
  specReturn : ∀ {p q worker result} (edit : Specret.Production p q worker result),
    Nonempty (SpecretRankedLinked runtime (program p) (program q) (initial p) (initial q) edit)
  forwardPhase : ∀ {p i f g n}, i.val < p.functions.val.length →
    ForwardRewrite.Forwarding f g n →
    BetweenFullTrace runtime program initial (replaceFunction p i f) (replaceFunction p i g)
  rematPhase : ∀ {p i f g n}, i.val < p.functions.val.length →
    opt.rewrite.remat_consts f = ok (n, g) →
    BetweenFullTrace runtime program initial (replaceFunction p i f) (replaceFunction p i g)
  unrollInteger : ∀ {f g u} (p : UnrollCounted.Production f g u),
    ∀ c ∈ p.found.val, c.bs_ctx = core.num.Usize.MAX
  unrollGroup : ∀ {p i current updated c} (group : UnrollCounted.IntegerGroup current updated c),
    i.val < p.functions.val.length →
    Nonempty (UnrollRankedProjection runtime
      (program (replaceFunction p i current)) (program (replaceFunction p i updated)) group
      (initial (replaceFunction p i current)) (initial (replaceFunction p i updated)))

/-- Lower `ProductionDriverFullTraceInputs` directly into `PassFullTraceRefinements`,
automatically invoking the constructor-dispatched `*FullTraceRefines` theorems for
`bsm.hoist_starts`, `sroa.sroa_phis`, `unbox.unbox`, `sink.sink_boxes`, and
`forward_single_pred_params` / `unroll_counted`. -/
theorem ProductionDriverFullTraceInputs.toPassFullTraceRefinements
    {World : Type} {runtime : Runtime World}
    {program : ssa.SsaProgram → Program} {initial : ssa.SsaProgram → State World}
    (inputs : ProductionDriverFullTraceInputs runtime program initial) :
    PassFullTraceRefinements runtime program initial where
  projection := inputs.projection
  cleanup := inputs.cleanup
  fold := inputs.fold
  inlineSite := inputs.inlineSite
  tco := inputs.tco
  hoist {p f g i facts next n} selected ran := by
    have hlt := (List.getElem?_eq_some_iff.mp selected).1
    have h := extracted_bsm_fullTraceRefines runtime ran
      (fun fn => program (replaceFunction p i fn))
      (fun fn => initial (replaceFunction p i fn))
      (fun edit => inputs.hoist edit hlt)
    simpa only [replaceFunction_self selected] using h
  sroa := inputs.sroa
  dualAbi := inputs.dualAbi
  compare := inputs.compare
  phis ran := extracted_sroa_phis_fullTraceRefines runtime ran program initial inputs.phis
  unbox ran := extracted_unbox_scalar_fullTraceRefines runtime ran program initial
    inputs.unboxSupported (fun _ edit => inputs.unboxInt edit) (fun _ edit => inputs.unboxFloat edit)
  specLoops ran := extracted_spec_loops_fullTraceRefines runtime ran program initial
    inputs.prepareLoop inputs.versionLoop
  peephole := inputs.peephole
  gvn := inputs.gvn
  licm := inputs.licm
  sink {p f g i n} selected ran := by
    have hlt := (List.getElem?_eq_some_iff.mp selected).1
    have h := extracted_sink_boxes_fullTraceRefines ran runtime
      (fun fn => program (replaceFunction p i fn))
      (fun fn => initial (replaceFunction p i fn))
      (fun sweep => by
        obtain ⟨sw⟩ := inputs.sink sweep hlt
        exact ⟨sw.layout, sw.rank, sw.start, sw.sites, sw.insertedRank⟩)
    simpa only [replaceFunction_self selected] using h
  redirect := inputs.redirect
  specReturn := inputs.specReturn
  forward {p f g i n} selected ran := by
    have hlt := (List.getElem?_eq_some_iff.mp selected).1
    have h := extracted_forward_rewrite_unroll_fullTraceRefines runtime ran
      (fun fn => program (replaceFunction p i fn))
      (fun fn => initial (replaceFunction p i fn))
      (fun hfwd => inputs.forwardPhase hlt hfwd)
      (fun hrem => inputs.rematPhase hlt hrem)
      (fun {_ _ _} _ {_} _ prod => inputs.unrollInteger prod)
      (fun {_ _ _} _ {_} _ _ {_ _ _ _} _ _ group => inputs.unrollGroup group hlt)
    simpa only [replaceFunction_self selected] using h

theorem extracted_optimize_program_with_stats_ofInputs_fullTraceRefines
    {World : Type} (runtime : Runtime World)
    {program : ssa.SsaProgram → Program} {initial : ssa.SsaProgram → State World}
    (inputs : ProductionDriverFullTraceInputs runtime program initial)
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (ran : opt.optimize_program_with_stats p plan = ok (core.result.Result.Ok (q, stats))) :
    FullTraceRefines runtime (program p) (program q) (initial p) (initial q) :=
  extracted_optimize_program_with_stats_fullTraceRefines runtime
    inputs.toPassFullTraceRefinements ran

theorem extracted_optimize_program_ofInputs_fullTraceRefines
    {World : Type} (runtime : Runtime World)
    {program : ssa.SsaProgram → Program} {initial : ssa.SsaProgram → State World}
    (inputs : ProductionDriverFullTraceInputs runtime program initial)
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (core.result.Result.Ok q)) :
    FullTraceRefines runtime (program p) (program q) (initial p) (initial q) :=
  extracted_optimize_program_fullTraceRefines runtime
    inputs.toPassFullTraceRefinements ran

/-! ## Section 5: Single-Premise `ProductionOptStage` Constructors (Zero Whole-Driver `PairedStepProgress`) -/

/-- Single-premise `ProductionOptStage` constructor for the real extracted
`opt.optimize_program_with_stats` driver: derives finite traces, infinite traces
(including silent divergence), and `PreemptionCertificate` directly from
`PassFullTraceRefinements` + `CoreToFullSsa.program` lowering, with **zero
whole-driver `PairedStepProgress` external premise**. -/
theorem _root_.BeamcProofs.Opt.FullPassSound.ProductionOptStage.ofRealOptimizeProgramWithStatsFullTrace
    {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (ran : opt.optimize_program_with_stats p plan = ok (core.result.Result.Ok (q, stats)))
    (program : ssa.SsaProgram → Program)
    {external : Exports}
    (sourceLowered : CoreToFullSsa.program p external = some (program p))
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (hAtoms : q.atom_table = p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink q).funs =
      funSignatures (CoreToFullSsa.programLink p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program q)).isSome = (call.entry (program p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          PassFullTraceRefinements runtime program initial) :
    ProductionOptStage contract (program p) (program q) :=
  ProductionOptStage.ofFullTraceRefines targetLowered
    (StageBoundary.ofCorePrograms sourceLowered targetLowered hAtoms hSigs hExports)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hSrc, hTgt, hPasses⟩ :=
        links runtime valid linked call process validCall ht hs
      rw [← hSrc, ← hTgt]
      exact extracted_optimize_program_with_stats_fullTraceRefines runtime hPasses ran)

/-- Single-premise `ProductionOptStage` constructor for the real extracted
`opt.optimize_program` driver, with **zero whole-driver `PairedStepProgress`
external premise**. -/
theorem _root_.BeamcProofs.Opt.FullPassSound.ProductionOptStage.ofRealOptimizeProgramFullTrace
    {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (core.result.Result.Ok q))
    (program : ssa.SsaProgram → Program)
    {external : Exports}
    (sourceLowered : CoreToFullSsa.program p external = some (program p))
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (hAtoms : q.atom_table = p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink q).funs =
      funSignatures (CoreToFullSsa.programLink p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program q)).isSome = (call.entry (program p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          PassFullTraceRefinements runtime program initial) :
    ProductionOptStage contract (program p) (program q) :=
  ProductionOptStage.ofFullTraceRefines targetLowered
    (StageBoundary.ofCorePrograms sourceLowered targetLowered hAtoms hSigs hExports)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hSrc, hTgt, hPasses⟩ :=
        links runtime valid linked call process validCall ht hs
      rw [← hSrc, ← hTgt]
      exact extracted_optimize_program_fullTraceRefines runtime hPasses ran)

/-- Single-premise `ProductionOptStage` constructor for `opt.optimize_program_with_stats`
directly from constructor-dispatched `ProductionDriverFullTraceInputs`. -/
theorem _root_.BeamcProofs.Opt.FullPassSound.ProductionOptStage.ofRealOptimizeProgramWithStatsOfInputsFullTrace
    {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (ran : opt.optimize_program_with_stats p plan = ok (core.result.Result.Ok (q, stats)))
    (program : ssa.SsaProgram → Program)
    {external : Exports}
    (sourceLowered : CoreToFullSsa.program p external = some (program p))
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (hAtoms : q.atom_table = p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink q).funs =
      funSignatures (CoreToFullSsa.programLink p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program q)).isSome = (call.entry (program p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          ProductionDriverFullTraceInputs runtime program initial) :
    ProductionOptStage contract (program p) (program q) :=
  ProductionOptStage.ofRealOptimizeProgramWithStatsFullTrace ran program
    sourceLowered targetLowered hAtoms hSigs hExports
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hSrc, hTgt, inputs⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨initial, hSrc, hTgt, inputs.toPassFullTraceRefinements⟩)

/-- Single-premise `ProductionOptStage` constructor for `opt.optimize_program`
directly from constructor-dispatched `ProductionDriverFullTraceInputs`. -/
theorem _root_.BeamcProofs.Opt.FullPassSound.ProductionOptStage.ofRealOptimizeProgramOfInputsFullTrace
    {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (core.result.Result.Ok q))
    (program : ssa.SsaProgram → Program)
    {external : Exports}
    (sourceLowered : CoreToFullSsa.program p external = some (program p))
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (hAtoms : q.atom_table = p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink q).funs =
      funSignatures (CoreToFullSsa.programLink p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program q)).isSome = (call.entry (program p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          ProductionDriverFullTraceInputs runtime program initial) :
    ProductionOptStage contract (program p) (program q) :=
  ProductionOptStage.ofRealOptimizeProgramFullTrace ran program
    sourceLowered targetLowered hAtoms hSigs hExports
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hSrc, hTgt, inputs⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨initial, hSrc, hTgt, inputs.toPassFullTraceRefinements⟩)

/-! ## Section 6: `CoreToFullSsa`-Projected Driver Entry (Auto-Discharging `Escape`, `CanonCmps`, & `UnboxScalar.NoComparison`) -/

/-- Canonical `CoreToFullSsa`-backed program interpretation for the driver:
maps every `CoreSSA` program `p` to its exact `CoreToFullSsa.program p external`
image (with `fallback` only outside the supported projection fragment). -/
def coreProgram (external : Exports) (fallback : Program) (p : ssa.SsaProgram) : Program :=
  (CoreToFullSsa.program p external).getD fallback

/-- Pure functional initial-state interpretation determined solely by the
projected `FullSsa.Program` (`coreProgram external fallback p`). -/
def coreInitial {World : Type} (external : Exports) (fallback : Program)
    (entry : Program → State World) (p : ssa.SsaProgram) : State World :=
  entry (coreProgram external fallback p)

/-- Under `coreProgram` + `coreInitial`, `opt.escape.apply` preserves the projected
`FullSsa.Program` identically (`EscapeFlags.program_projection`), automatically
discharging `EscapeFullTraceLink` with **zero caller obligation**. -/
theorem escape_apply_core_fullTraceRefines {World : Type} (runtime : Runtime World)
    (external : Exports) (fallback : Program) (entry : Program → State World) :
    EscapeFullTraceLink runtime (coreProgram external fallback)
      (coreInitial external fallback entry) := by
  intro p q facts hints noescape stats ran
  have hproj := EscapeFlags.program_projection (EscapeFlags.apply_rows ran).1 external
  have hprog : coreProgram external fallback p = coreProgram external fallback q := by
    simp only [coreProgram, hproj]
  have hinit : coreInitial external fallback entry p = coreInitial external fallback entry q := by
    simp only [coreInitial, hprog]
  unfold BetweenFullTrace
  rw [hprog, hinit]
  exact FullTraceRefines.refl runtime _ _

/-- Under `coreProgram` + `coreInitial`, `opt.opt_finish_flags` preserves the
projected `FullSsa.Program` identically (`EscapeFlags.program_projection`),
automatically discharging `finish.flags` with **zero caller obligation**. -/
theorem finish_flags_core_fullTraceRefines {World : Type} (runtime : Runtime World)
    (external : Exports) (fallback : Program) (entry : Program → State World)
    {before after : opt.OptRun} {plan : witness.ProgramWitness}
    (ran : opt.opt_finish_flags before plan = ok after) :
    BetweenFullTrace runtime (coreProgram external fallback)
      (coreInitial external fallback entry) before.p after.p := by
  unfold opt.opt_finish_flags at ran
  obtain ⟨_, _, next⟩ := (bind_eq_ok _ _ _).mp ran
  split at next
  · cases ok_injective next
    exact FullTraceRefines.refl runtime _ _
  · obtain ⟨⟨_, outProg⟩, sanitized, saved⟩ := (bind_eq_ok _ _ _).mp next
    cases ok_injective saved
    have hproj := EscapeFlags.program_projection
      ((EscapeFlags.sanitize_flags_rows sanitized).1.weaken (fun _ _ h => h.1)) external
    have hprog : coreProgram external fallback before.p = coreProgram external fallback outProg := by
      simp only [coreProgram, hproj]
    have hinit : coreInitial external fallback entry before.p =
        coreInitial external fallback entry outProg := by
      simp only [coreInitial, hprog]
    unfold BetweenFullTrace
    dsimp only
    rw [hprog, hinit]
    exact FullTraceRefines.refl runtime _ _

/-- Under `coreProgram` + `coreInitial`, `opt.fold.canon_cmps` is a no-op on every
projected `CoreSSA` program (`CanonCmps.unchanged_on_projection`), automatically
discharging `compare` with **zero caller obligation** whenever `p` projects. -/
theorem canon_cmps_core_fullTraceRefines {World : Type} (runtime : Runtime World)
    (external : Exports) (fallback : Program) (entry : Program → State World)
    {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {i : Usize} {n : U32}
    (projected : ∃ prog, CoreToFullSsa.program p external = some prog)
    (ran : opt.fold.canon_cmps p i facts = ok (n, q, next)) :
    BetweenFullTrace runtime (coreProgram external fallback)
      (coreInitial external fallback entry) p q := by
  obtain ⟨prog, hproj⟩ := projected
  have hsame := (CanonCmps.unchanged_on_projection ran hproj).1
  rw [hsame]
  exact FullTraceRefines.refl runtime _ _

/-- Compact `CoreToFullSsa`-specialized driver inputs for `coreProgram` + `coreInitial`:
automatically discharges:
1. `escape::apply` (`escape_apply_core_fullTraceRefines` — **zero** `projection` field);
2. `opt_finish_flags` (`finish_flags_core_fullTraceRefines` — **zero** `projection` field);
3. `opt.fold.canon_cmps` on projected programs (`canon_cmps_core_fullTraceRefines` — **zero** `compare` field);
4. `UnboxScalar.NoComparison` (`UnboxScalar.no_comparison_of_projection` — only `NoConversion`/`NoSqrt`/`NoTrunc`). -/
structure CoreProjectionDriverInputs {World : Type} (runtime : Runtime World)
    (external : Exports) (fallback : Program) (entry : Program → State World) : Prop where
  projected : ∀ p : ssa.SsaProgram, ∃ prog, CoreToFullSsa.program p external = some prog
  cleanup : CleanupFullTraceLink runtime (coreProgram external fallback)
    (coreInitial external fallback entry)
  fold : ∀ {p q facts next i aggressive},
    opt.fold.fold_function p i facts aggressive = ok (q, next) →
    BetweenFullTrace runtime (coreProgram external fallback)
      (coreInitial external fallback entry) p q
  inlineSite : ∀ {p q facts next key} (edit : InlineSite.Production p q facts next key),
    Nonempty (InlineRankedLinked runtime
      (coreProgram external fallback p) (coreProgram external fallback q)
      (coreInitial external fallback entry p) (coreInitial external fallback entry q) edit)
  tco : ∀ {p q facts next i n}, opt.tco.tco p i facts = ok (n, q, next) →
    BetweenFullTrace runtime (coreProgram external fallback)
      (coreInitial external fallback entry) p q
  hoist : ∀ {p i before after facts next h} (edit : Bsm.Hoist before after facts next i h),
    i.val < p.functions.val.length →
    Nonempty (BsmRankedLinked runtime
      (coreProgram external fallback (replaceFunction p i before))
      (coreProgram external fallback (replaceFunction p i after))
      (coreInitial external fallback entry (replaceFunction p i before))
      (coreInitial external fallback entry (replaceFunction p i after)) edit)
  sroa : ∀ {p q i arity} (edit : Sroa.AppliedOne p q i arity),
    Nonempty (SroaRankedLink runtime
      (coreProgram external fallback p) (coreProgram external fallback q)
      (coreInitial external fallback entry p) (coreInitial external fallback entry q) edit)
  dualAbi : ∀ {p q known w wid}, opt.dualabi.valid p known w = ok true →
    DualAbi.Specialized p q (UScalar.cast .Usize w.func) wid w.param_types.deref w.ret_types.deref →
    Nonempty (DualAbiRankedLinked runtime
      (coreProgram external fallback p) (coreProgram external fallback q)
      (coreInitial external fallback entry p) (coreInitial external fallback entry q))
  phis : ∀ {fi before after known updated} (edit : SroaPhis.Round fi before after known updated),
    Nonempty (SroaPhisRankedLinked runtime
      (coreProgram external fallback before) (coreProgram external fallback after)
      (coreInitial external fallback entry before) (coreInitial external fallback entry after) edit)
  unboxConversion : ∀ {p q fi facts next count} (stages : UnboxScalar.Sequence p q fi facts next count),
    UnboxScalar.NoConversion stages.ints fi stages.intFacts
  unboxSqrt : ∀ {p q fi facts next count} (stages : UnboxScalar.Sequence p q fi facts next count),
    UnboxScalar.NoSqrt stages.converted fi stages.conversionFacts
  unboxTrunc : ∀ {p q fi facts next count} (stages : UnboxScalar.Sequence p q fi facts next count),
    UnboxScalar.NoTrunc stages.squareRoot fi stages.squareRootFacts
  unboxInt : ∀ {p q fi facts next count} (edit : UnboxScalar.IntRewrite p q fi facts next count),
    Nonempty (UnboxScalarRankedIntegerLink runtime
      (coreProgram external fallback p) (coreProgram external fallback q)
      (coreInitial external fallback entry p) (coreInitial external fallback entry q) edit)
  unboxFloat : ∀ {p q fi facts next count} (edit : Unbox.Rewrite p q fi facts next count),
    Nonempty (UnboxRankedLinked runtime
      (coreProgram external fallback p) (coreProgram external fallback q)
      (coreInitial external fallback entry p) (coreInitial external fallback entry q) edit)
  prepareLoop : ∀ {p q i header facts next}, SpecLoop.Preparation p q i header facts next →
    BetweenFullTrace runtime (coreProgram external fallback)
      (coreInitial external fallback entry) p q
  versionLoop : ∀ {p q i header worker body preheader facts next}
    (edit : SpecLoop.Version p q i header worker body preheader facts next),
    Nonempty (SpecLoopRankedLinked runtime
      (coreProgram external fallback p) (coreProgram external fallback q)
      (coreInitial external fallback entry p) (coreInitial external fallback entry q) edit)
  peephole : ∀ {p q facts next i}, opt.fold.peephole p i facts = ok (q, next) →
    BetweenFullTrace runtime (coreProgram external fallback)
      (coreInitial external fallback entry) p q
  gvn : ∀ {p q i n}, opt.gvn.gvn p i = ok (n, q) →
    BetweenFullTrace runtime (coreProgram external fallback)
      (coreInitial external fallback entry) p q
  licm : ∀ {p q facts next i n}, opt.licm.licm p i facts = ok (n, q, next) →
    BetweenFullTrace runtime (coreProgram external fallback)
      (coreInitial external fallback entry) p q
  sink : ∀ {p i input output count} (sweep : SinkLayout.Sweep input output count),
    i.val < p.functions.val.length →
    Nonempty (SinkRankedSweep runtime
      (coreProgram external fallback (replaceFunction p i input))
      (coreProgram external fallback (replaceFunction p i output))
      (coreInitial external fallback entry (replaceFunction p i input))
      (coreInitial external fallback entry (replaceFunction p i output)) sweep)
  redirect : ∀ {p q : ssa.SsaProgram} {caller spec boxed},
    DualAbi.CallerSequence caller spec boxed p.functions q.functions →
    Nonempty (DualAbiRankedLinked runtime
      (coreProgram external fallback p) (coreProgram external fallback q)
      (coreInitial external fallback entry p) (coreInitial external fallback entry q))
  specReturn : ∀ {p q worker result} (edit : Specret.Production p q worker result),
    Nonempty (SpecretRankedLinked runtime
      (coreProgram external fallback p) (coreProgram external fallback q)
      (coreInitial external fallback entry p) (coreInitial external fallback entry q) edit)
  forwardPhase : ∀ {p i f g n}, i.val < p.functions.val.length →
    ForwardRewrite.Forwarding f g n →
    BetweenFullTrace runtime (coreProgram external fallback)
      (coreInitial external fallback entry)
      (replaceFunction p i f) (replaceFunction p i g)
  rematPhase : ∀ {p i f g n}, i.val < p.functions.val.length →
    opt.rewrite.remat_consts f = ok (n, g) →
    BetweenFullTrace runtime (coreProgram external fallback)
      (coreInitial external fallback entry)
      (replaceFunction p i f) (replaceFunction p i g)
  unrollInteger : ∀ {f g u} (p : UnrollCounted.Production f g u),
    ∀ c ∈ p.found.val, c.bs_ctx = core.num.Usize.MAX
  unrollGroup : ∀ {p i current updated c} (group : UnrollCounted.IntegerGroup current updated c),
    i.val < p.functions.val.length →
    Nonempty (UnrollRankedProjection runtime
      (coreProgram external fallback (replaceFunction p i current))
      (coreProgram external fallback (replaceFunction p i updated)) group
      (coreInitial external fallback entry (replaceFunction p i current))
      (coreInitial external fallback entry (replaceFunction p i updated)))

private theorem coreProgram_eq_of_some {external : Exports} {fallback : Program}
    {p : ssa.SsaProgram} {prog : Program}
    (h : CoreToFullSsa.program p external = some prog) :
    CoreToFullSsa.program p external = some (coreProgram external fallback p) := by
  simp only [coreProgram, h, Option.getD_some]

theorem CoreProjectionDriverInputs.driver {World : Type} {runtime : Runtime World}
    {external : Exports} {fallback : Program} {entry : Program → State World}
    (inputs : CoreProjectionDriverInputs runtime external fallback entry) :
    DriverStageFullTraceRefinements runtime (coreProgram external fallback)
      (coreInitial external fallback entry) where
  escape := escape_apply_core_fullTraceRefines runtime external fallback entry
  fold ran := fold_fullTraceRefines runtime ran (coreProgram external fallback)
    (coreInitial external fallback entry) inputs.fold inputs.cleanup
  inlineTco ran := inline_tco_fullTraceRefines runtime ran (coreProgram external fallback)
    (coreInitial external fallback entry)
    (fun r => inline_fullTraceRefines runtime r (coreProgram external fallback)
      (coreInitial external fallback entry) inputs.inlineSite)
    inputs.tco
    (fun {p f g i facts next n} selected r => by
      have hlt := (List.getElem?_eq_some_iff.mp selected).1
      have h := extracted_bsm_fullTraceRefines runtime r
        (fun fn => coreProgram external fallback (replaceFunction p i fn))
        (fun fn => coreInitial external fallback entry (replaceFunction p i fn))
        (fun edit => inputs.hoist edit hlt)
      simpa only [replaceFunction_self selected] using h)
    inputs.cleanup
  sroaDualAbi ran := sroa_dualabi_fullTraceRefines runtime ran (coreProgram external fallback)
    (coreInitial external fallback entry) inputs.sroa inputs.dualAbi
  scalar := {
    pre := fun ran => scalar_pre_fullTraceRefines runtime ran (coreProgram external fallback)
      (coreInitial external fallback entry)
      (fun {p _ _ _ _} r => canon_cmps_core_fullTraceRefines runtime external fallback entry
        (inputs.projected p) r)
      inputs.fold
      (fun r => extracted_sroa_phis_fullTraceRefines runtime r (coreProgram external fallback)
        (coreInitial external fallback entry) inputs.phis)
      (fun r => extracted_unbox_scalar_on_projection_fullTraceRefines runtime r
        (coreProgram external fallback) (coreInitial external fallback entry) external
        (fun stages => by
          obtain ⟨prog, hprog⟩ := inputs.projected stages.ints
          exact coreProgram_eq_of_some hprog)
        inputs.unboxConversion inputs.unboxSqrt inputs.unboxTrunc
        (fun _ edit => inputs.unboxInt edit)
        (fun _ edit => inputs.unboxFloat edit))
      inputs.cleanup
    speculate := fun ran => scalar_spec_fullTraceRefines runtime ran (coreProgram external fallback)
      (coreInitial external fallback entry)
      (fun r => extracted_spec_loops_fullTraceRefines runtime r (coreProgram external fallback)
        (coreInitial external fallback entry) inputs.prepareLoop inputs.versionLoop)
      inputs.cleanup
    post := fun ran => scalar_post_fullTraceRefines runtime ran (coreProgram external fallback)
      (coreInitial external fallback entry) inputs.peephole inputs.gvn inputs.licm
      (fun {p f g n} selected r => by
        have hlt := (List.getElem?_eq_some_iff.mp selected).1
        have h := extracted_sink_boxes_fullTraceRefines r runtime
          (fun fn => coreProgram external fallback (replaceFunction p _ fn))
          (fun fn => coreInitial external fallback entry (replaceFunction p _ fn))
          (fun sweep => by
            obtain ⟨sw⟩ := inputs.sink sweep hlt
            exact ⟨sw.layout, sw.rank, sw.start, sw.sites, sw.insertedRank⟩)
        simpa only [replaceFunction_self selected] using h)
      inputs.cleanup
    endRound := fun ran => end_round_fullTraceRefines runtime ran (coreProgram external fallback)
      (coreInitial external fallback entry)
      (fun _ stepRun => end_round_skipping_fullTraceRefines runtime stepRun
        (coreProgram external fallback) (coreInitial external fallback entry)
        inputs.redirect inputs.specReturn)
  }
  finish := {
    one := fun {p i f g} selected ran => by
      obtain ⟨cleaned, forwarded, _, first, middle, last⟩ := finish_one_stages ran
      have hlt := (List.getElem?_eq_some_iff.mp selected).1
      have hfwd := extracted_forward_rewrite_unroll_fullTraceRefines runtime middle
        (fun fn => coreProgram external fallback (replaceFunction p i fn))
        (fun fn => coreInitial external fallback entry (replaceFunction p i fn))
        (fun h => inputs.forwardPhase hlt h)
        (fun h => inputs.rematPhase hlt h)
        (fun {_ _ _} _ {_} _ prod => inputs.unrollInteger prod)
        (fun {_ _ _} _ {_} _ _ {_ _ _ _} _ _ group => inputs.unrollGroup group hlt)
      have hclean := inputs.cleanup (selected_after_replacement_ft selected forwarded) last
      rw [replace_same_slot_ft] at hclean
      exact (inputs.cleanup selected first).trans (hfwd.trans hclean)
    flags := fun ran => finish_flags_core_fullTraceRefines runtime external fallback entry ran
  }

/-- End-to-end `FullTraceRefines` for `opt.optimize_program_with_stats` directly from
`CoreProjectionDriverInputs` (with `Escape`, `CanonCmps`, and `UnboxScalar.NoComparison`
discharged automatically). -/
theorem extracted_optimize_program_with_stats_coreProjection_fullTraceRefines
    {World : Type} (runtime : Runtime World)
    {external : Exports} {fallback : Program} {entry : Program → State World}
    (inputs : CoreProjectionDriverInputs runtime external fallback entry)
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (ran : opt.optimize_program_with_stats p plan = ok (core.result.Result.Ok (q, stats))) :
    FullTraceRefines runtime (coreProgram external fallback p) (coreProgram external fallback q)
      (coreInitial external fallback entry p) (coreInitial external fallback entry q) :=
  extracted_optimize_program_with_stats_driver_fullTraceRefines
    runtime (coreProgram external fallback) (coreInitial external fallback entry) inputs.driver ran

/-- End-to-end `FullTraceRefines` for `opt.optimize_program` directly from
`CoreProjectionDriverInputs`. -/
theorem extracted_optimize_program_coreProjection_fullTraceRefines
    {World : Type} (runtime : Runtime World)
    {external : Exports} {fallback : Program} {entry : Program → State World}
    (inputs : CoreProjectionDriverInputs runtime external fallback entry)
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (core.result.Result.Ok q)) :
    FullTraceRefines runtime (coreProgram external fallback p) (coreProgram external fallback q)
      (coreInitial external fallback entry p) (coreInitial external fallback entry q) :=
  extracted_optimize_program_driver_fullTraceRefines
    runtime (coreProgram external fallback) (coreInitial external fallback entry) inputs.driver ran

end BeamcProofs.Opt.FullPassSound.RealOptimizeProgramFullTrace
