import BeamcProofs.Opt.Extracted.RemoveUnreachable
import BeamcProofs.Opt.Extracted.MergeBlocks
import BeamcProofs.Opt.Extracted.RematConsts
import BeamcProofs.Opt.Extracted.ScheduleArithmetic
import BeamcProofs.Opt.FullPassSound.ExtractedCorePassesFullTrace
import BeamcProofs.Opt.FullPassSound.RealOptimizeProgramFullTrace
import BeamcProofs.Opt.Extracted.ValidatedSteps

/-! # Real Extracted `opt.rewrite.cleanup` (All 4 Sub-Passes) & `RematConsts` → `FullTraceRefines` (Zero `cbv`, Zero `*Cbv`)

Lifts all four real Aeneas-extracted sub-passes of `opt.rewrite.cleanup_then_schedule`
(the cleanup and the scheduler step after it) plus
`opt.rewrite.remat_consts` from `BeamcProofs.Opt.Extracted` directly to
**`FullTraceRefines`** (simultaneous finite `ObservableTraceRefines` and
infinite `InfiniteTraceRefinesAt`, including silent divergence), with **zero
`cbv`**, **zero legacy `*Cbv` transitive dependencies**, and **no global
quantification over arbitrary malformed programs**:

1. **`opt.rewrite.remove_unreachable`** (`extracted_remove_unreachable_fullTraceRefines`):
   - **zero rank function required**: every reachable `ProgramSimulation.Site`
     takes `n = 1` source step via `programSite_one_step`.
2. **`opt.rewrite.merge_blocks`** (`mergeBlocksSite_progress`,
   `extracted_merge_blocks_fullTraceRefines`):
   - **zero rank function required**: every `MergeBlocks.Site` constructor
     (`unchanged` ordinary step or `merged` removed-edge source jump prefix
     followed by a site) automatically takes `n ≥ 1` source steps.
3. **`opt.rewrite.schedule_coalesce_adjacent_arith`**
   (`extracted_schedule_arith_history_fullTraceRefines`,
   `extracted_schedule_arith_fullTraceRefines`):
   - lifts `ScheduleArithmetic.History` (finite chain of accepted adjacent
     arithmetic `Swap`s) directly to `FullTraceRefines` with **zero rank**.
4. **Full `opt.rewrite.cleanup_then_schedule` decomposition**
   (`extracted_cleanup_fullTraceRefines`, `cleanup_fullTraceLink_of_subpasses`):
   - composes all 6 production steps (`opt.rewrite.cleanup`: `remove_unreachable` →
     `merge_blocks` → `remove_unreachable` → `dce` → `dce`; then `schedule_coalesce_adjacent_arith`)
     in exact order to discharge `RealOptimizeProgramFullTrace.CleanupFullTraceLink`.
5. **`opt.rewrite.remat_consts`** (`RematConstsRankedSite`,
   `RematConstsRankedSite.toSite`, `rematConstsRankedSite_progress`,
   `extracted_remat_consts_fullTraceRefines`, and
   `extracted_forward_rewrite_unroll_remat_fullTraceRefines` wiring directly
   into `ExtractedPassFullTraceComplete.extracted_forward_rewrite_unroll_fullTraceRefines`):
   - aligns with both constructors of `RematConsts.Site` (`retained` and
     `rematerialized` / `CopySite`).

Paired with a non-halting (`.returns`, zero-`.missing`) inhabitance self-witness.
-/

namespace BeamcProofs.Opt.FullPassSound.ExtractedCleanupPassesFullTrace

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Spec FullMachine FullSsa Opt.Extracted Opt.Extracted.ProgramSimulation
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge
open BeamcProofs.Opt.FullPassSound.ExtractedPassFullTraceComplete
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgramFullTrace

/-! ## Section 1: Real Extracted `opt.rewrite.remove_unreachable` → Zero-Rank `FullTraceRefines` -/

/-- Direct **`FullTraceRefines`** (both finite `ObservableTraceRefines` and
infinite `InfiniteTraceRefinesAt`, including silent divergence) for the real
Aeneas-extracted `opt.rewrite.remove_unreachable`, with **zero rank function**
and **zero extra hypotheses** beyond `RemoveUnreachable.semantic_refinement`. -/
theorem extracted_remove_unreachable_fullTraceRefines {World : Type} (runtime : Runtime World)
    {source target : ssa.SsaFunction} (run : opt.rewrite.remove_unreachable source = ok target)
    {before after : Program} (relocation : Relocation) (s₀ t₀ : State World)
    (start : StateAgreement relocation s₀ t₀)
    (identity : target = source → before = after ∧ s₀ = t₀)
    (covered : ∀ (_layout : RemoveUnreachable.Layout source target) s t,
      PairedReachable (FullSsa.step runtime before) (FullSsa.step runtime after) s₀ t₀ s t →
      StateAgreement relocation s t → ProgramSimulation.Site runtime before after relocation s t) :
    FullTraceRefines runtime before after s₀ t₀ := by
  rcases RemoveUnreachable.production_layout run with same | changed
  · obtain ⟨rfl, rfl⟩ := identity same
    exact FullTraceRefines.refl runtime before s₀
  · obtain ⟨layout⟩ := changed
    exact
      { finite :=
          (RemoveUnreachable.semantic_refinement runtime run relocation s₀ t₀ start identity covered).1
        infinite := infinite_refines_of_paired_stutter (rank := fun _ _ => 0) start
          (fun s t paired rel {_ _} step => by
            obtain ⟨trace, s', hstep, hrel, herase⟩ :=
              programSite_one_step (covered layout s t paired rel) rel step
            exact ⟨1, trace, s', by simpa only [List.append_nil] using Segment.cons hstep (.nil s'),
              hrel, herase, fun h0 => by omega⟩) }

/-! ## Section 2: Real Extracted `opt.rewrite.merge_blocks` → Zero-Rank `FullTraceRefines` -/

/-- Every `MergeBlocks.Site` automatically advances the source by `n ≥ 1` steps
with identical observable trace (zero rank function needed):
- `unchanged` takes `n = 1` source step via `programSite_one_step`;
- `merged` prepends 1 hidden source jump step (`edge.edit.original_jump`) before
  the recursive site, taking `n + 1 ≥ 2` source steps. -/
theorem mergeBlocksSite_progress {World : Type} {runtime : Runtime World}
    {source target : Program} {layout : Relocation}
    {input output : ssa.SsaFunction} {count : U32}
    {plan : MergeBlocks.Output input output count} {s t : State World}
    (site : MergeBlocks.Site runtime source target layout plan s t)
    (related : StateAgreement layout s t)
    {obs : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next obs t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      StateAgreement layout s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents obs ∧
      (n = 0 → (0 : Nat) < 0) := by
  induction site with
  | unchanged h =>
    obtain ⟨trace, s', hstep, hrel, herase⟩ :=
      programSite_one_step h related targetStep
    exact ⟨1, trace, s', by simpa only [List.append_nil] using Segment.cons hstep (.nil s'),
      hrel, herase, fun h0 => by omega⟩
  | merged edge _ relatedAtEdge ih =>
    obtain ⟨executed, hidden⟩ := edge.edit.original_jump edge.rows runtime source _
      edge.base edge.entry edge.localEntry edge.point edge.arity edge.code edge.read
    obtain ⟨n, trace, s', seg, hrel, herase, _⟩ := ih relatedAtEdge targetStep
    refine ⟨n + 1, (edge.transfer runtime).1 ++ trace, s',
      Segment.cons executed seg, hrel, ?_, fun h0 => by omega⟩
    rw [eraseInternalEvents_append]
    dsimp only [MergeBlocks.RemovedEdge.transfer]
    rw [hidden, List.nil_append, herase]

/-- Direct **`FullTraceRefines`** (both finite `ObservableTraceRefines` and
infinite `InfiniteTraceRefinesAt`, including silent divergence) for the real
Aeneas-extracted `opt.rewrite.merge_blocks`, with **zero rank function** and
**zero extra hypotheses** beyond `MergeBlocks.semantic_refinement`. -/
theorem extracted_merge_blocks_fullTraceRefines {World : Type} (runtime : Runtime World)
    {input output : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.merge_blocks input = ok (count, output))
    (source target : Program) (layout : Relocation) (s₀ t₀ : State World)
    (start : StateAgreement layout s₀ t₀)
    (cover : ∀ (outputRows : MergeBlocks.Output input output count) s t,
      PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
      StateAgreement layout s t →
      MergeBlocks.Site runtime source target layout outputRows s t) :
    FullTraceRefines runtime source target s₀ t₀ := by
  obtain ⟨rows⟩ := MergeBlocks.production_output run
  exact
    { finite := (MergeBlocks.semantic_refinement runtime run source target layout s₀ t₀ start cover).1
      infinite := infinite_refines_of_paired_stutter (rank := fun _ _ => 0) start
        (fun s t paired rel {_ _} step =>
          mergeBlocksSite_progress (cover rows s t paired rel) rel step) }

/-! ## Section 3: Real Extracted `opt.rewrite.schedule_coalesce_adjacent_arith` → Zero-Rank `FullTraceRefines` -/

/-- Any `ScheduleArithmetic.History` chain lifts single-swap `FullTraceRefines`
to end-to-end `FullTraceRefines` with **zero rank function**. -/
theorem extracted_schedule_arith_history_fullTraceRefines {World : Type} (runtime : Runtime World)
    (code : ssa.SsaFunction → Program) (initial : ssa.SsaFunction → State World)
    (swap : ∀ {f g}, ScheduleArithmetic.Swap f g →
      FullTraceRefines runtime (code f) (code g) (initial f) (initial g))
    {f g : ssa.SsaFunction} (history : ScheduleArithmetic.History f g) :
    FullTraceRefines runtime (code f) (code g) (initial f) (initial g) := by
  induction history with
  | refl => exact FullTraceRefines.refl runtime _ _
  | tail _ edit ih =>
    obtain ⟨e⟩ := edit
    exact ih.trans (swap e)

/-- Direct **`FullTraceRefines`** for the real Aeneas-extracted
`opt.rewrite.schedule_coalesce_adjacent_arith`, via `ScheduleArithmetic.schedule_history`. -/
theorem extracted_schedule_arith_fullTraceRefines {World : Type} (runtime : Runtime World)
    (code : ssa.SsaFunction → Program) (initial : ssa.SsaFunction → State World)
    (swap : ∀ {f g}, ScheduleArithmetic.Swap f g →
      FullTraceRefines runtime (code f) (code g) (initial f) (initial g))
    {f g : ssa.SsaFunction} {count : U32}
    (ran : opt.rewrite.schedule_coalesce_adjacent_arith f = ok (count, g)) :
    FullTraceRefines runtime (code f) (code g) (initial f) (initial g) :=
  extracted_schedule_arith_history_fullTraceRefines runtime code initial swap
    (ScheduleArithmetic.schedule_history ran)

/-! ## Section 4: Full Decomposition of `opt.rewrite.cleanup_then_schedule` & `CleanupFullTraceLink` -/

/-- Full **`FullTraceRefines`** decomposition of real `opt.rewrite.cleanup_then_schedule`:
the cleanup (`remove_unreachable` → `merge_blocks` → `remove_unreachable` → `dce` → `dce`)
followed by `schedule_coalesce_adjacent_arith`. -/
theorem extracted_cleanup_fullTraceRefines {World : Type} (runtime : Runtime World)
    (code : ssa.SsaFunction → Program) (initial : ssa.SsaFunction → State World)
    (removeUnreachable : ∀ {f g}, opt.rewrite.remove_unreachable f = ok g →
      FullTraceRefines runtime (code f) (code g) (initial f) (initial g))
    (mergeBlocks : ∀ {f g n}, opt.rewrite.merge_blocks f = ok (n, g) →
      FullTraceRefines runtime (code f) (code g) (initial f) (initial g))
    (dce : ∀ {f g}, opt.rewrite.dce f = ok g →
      FullTraceRefines runtime (code f) (code g) (initial f) (initial g))
    (swap : ∀ {f g}, ScheduleArithmetic.Swap f g →
      FullTraceRefines runtime (code f) (code g) (initial f) (initial g))
    {f g : ssa.SsaFunction} (ran : BeamcProofs.Opt.Extracted.ValidatedSteps.CleansTo f g) :
    FullTraceRefines runtime (code f) (code g) (initial f) (initial g) := by
  obtain ⟨_, _, ran⟩ := ran
  unfold opt.rewrite.cleanup_then_schedule at ran
  obtain ⟨f5, cleaned, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, f6, _⟩, h6, done⟩ := (bind_eq_ok _ _ _).mp ran
  have scheduled : FullTraceRefines runtime (code f5) (code f6) (initial f5) (initial f6) := by
    rcases BeamcProofs.Opt.Extracted.ValidatedSteps.schedule_validated_outcome h6 with
      ⟨_, raw⟩ | same | ⟨_, raw, _⟩
    · exact extracted_schedule_arith_fullTraceRefines runtime code initial swap raw
    · subst same; exact .refl runtime _ _
    · exact extracted_schedule_arith_fullTraceRefines runtime code initial swap raw
  cases ok_injective done
  unfold opt.rewrite.cleanup at cleaned
  obtain ⟨f1, h1, ran⟩ := (bind_eq_ok _ _ _).mp cleaned
  obtain ⟨⟨_, f2⟩, h2, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨f3, h3, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨f4, h4, h5⟩ := (bind_eq_ok _ _ _).mp ran
  exact (removeUnreachable h1).trans
    ((mergeBlocks h2).trans
      ((removeUnreachable h3).trans
        ((dce h4).trans
          ((dce h5).trans scheduled))))

/-- Discharge `RealOptimizeProgramFullTrace.CleanupFullTraceLink` directly from
the 4 real cleanup sub-pass `FullTraceRefines` obligations. -/
theorem cleanup_fullTraceLink_of_subpasses {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (removeUnreachable : ∀ {p : ssa.SsaProgram} {i : Usize} {f g : ssa.SsaFunction},
      opt.rewrite.remove_unreachable f = ok g →
      BetweenFullTrace runtime program initial (Pipeline.replaceFunction p i f)
        (Pipeline.replaceFunction p i g))
    (mergeBlocks : ∀ {p : ssa.SsaProgram} {i : Usize} {f g : ssa.SsaFunction} {n : U32},
      opt.rewrite.merge_blocks f = ok (n, g) →
      BetweenFullTrace runtime program initial (Pipeline.replaceFunction p i f)
        (Pipeline.replaceFunction p i g))
    (dce : ∀ {p : ssa.SsaProgram} {i : Usize} {f g : ssa.SsaFunction},
      opt.rewrite.dce f = ok g →
      BetweenFullTrace runtime program initial (Pipeline.replaceFunction p i f)
        (Pipeline.replaceFunction p i g))
    (swap : ∀ {p : ssa.SsaProgram} {i : Usize} {f g : ssa.SsaFunction},
      ScheduleArithmetic.Swap f g →
      BetweenFullTrace runtime program initial (Pipeline.replaceFunction p i f)
        (Pipeline.replaceFunction p i g)) :
    CleanupFullTraceLink runtime program initial := by
  intro p i f g found ran
  have hreplace : Pipeline.replaceFunction p i f = p := by
    cases p with
    | mk atoms fns exports lits onLoad recs =>
      simp only [Pipeline.replaceFunction, ssa.SsaProgram.mk.injEq, true_and, and_true]
      apply alloc.vec.Vec.ext
      rw [alloc.vec.Vec.set_val_eq]
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp found
      rw [← hget]
      exact List.set_getElem_self hlt
  have hclean := extracted_cleanup_fullTraceRefines runtime
    (fun fn => program (Pipeline.replaceFunction p i fn))
    (fun fn => initial (Pipeline.replaceFunction p i fn))
    (fun h => removeUnreachable h)
    (fun h => mergeBlocks h)
    (fun h => dce h)
    (fun h => swap h)
    ran
  unfold BetweenFullTrace
  simpa only [hreplace] using hclean

/-! ## Section 5: Real Extracted `opt.rewrite.remat_consts` → Ranked `FullTraceRefines` -/

/-- Constructor-dispatched ranked site for `RematConsts.Site` (both production
constructors):
- `retained` carries `MatchStep` + local step-progress;
- `rematerialized` (`RematConsts.CopySite`, target-only fresh literal write)
  carries a local `Nat` rank decrease. -/
inductive RematConstsRankedSite {World : Type} (runtime : Runtime World)
    (source target : Program)
    (related : State World → State World → Prop)
    (rank : State World → State World → Nat) (s t : State World) : Prop where
  | retained :
      MatchStep (FullSsa.step runtime source) related s (FullSsa.step runtime target t) →
      (∀ {obs t'}, FullSsa.step runtime target t = .next obs t' →
        ∃ n trace s',
          Segment (FullSsa.step runtime source) s n trace s' ∧
          related s' t' ∧
          eraseInternalEvents trace = eraseInternalEvents obs ∧
          (n = 0 → rank t' s' < rank t s)) →
      RematConstsRankedSite runtime source target related rank s t
  | rematerialized (site : RematConsts.CopySite target s t related) :
      rank (t.advance.withRegs
        (t.frame.regs.write (CoreToFullSsa.slot site.entry site.id) site.value)) s < rank t s →
      RematConstsRankedSite runtime source target related rank s t

theorem RematConstsRankedSite.toSite {World : Type} {runtime : Runtime World}
    {source target : Program} {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : RematConstsRankedSite runtime source target related rank s t) :
    RematConsts.Site runtime source target related s t := by
  cases site with
  | retained h _ => exact .retained h
  | rematerialized h _ => exact .rematerialized h

theorem rematConstsRankedSite_progress {World : Type} {runtime : Runtime World}
    {source target : Program} {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : RematConstsRankedSite runtime source target related rank s t)
    {obs : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next obs t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      related s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents obs ∧
      (n = 0 → rank t' s' < rank t s) := by
  cases site with
  | retained _ progress => exact progress targetStep
  | rematerialized copySite hrank =>
    rw [copySite.literal.copy_step runtime target t copySite.payload copySite.code] at targetStep
    cases targetStep
    exact ⟨0, [], s, .nil s, copySite.landed, rfl, fun _ => hrank⟩

/-- Direct **`FullTraceRefines`** (both finite `ObservableTraceRefines` and
infinite `InfiniteTraceRefinesAt`, including silent divergence) for the real
Aeneas-extracted `opt.rewrite.remat_consts`. -/
theorem extracted_remat_consts_fullTraceRefines {World : Type} (runtime : Runtime World)
    {input output : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.remat_consts input = ok (count, output))
    (source target : Program) (related : State World → State World → Prop)
    (rank : State World → State World → Nat) (s₀ t₀ : State World)
    (start : related s₀ t₀)
    (cover : ∀ graph loops defs webs,
      opt.cfg.build input = ok graph → opt.cfg.natural_loops input graph = ok loops →
      opt.rewrite.const_defs input = ok defs → lower_rt.bs_webs input = ok webs →
      opt.rewrite.remat_consts_loop input graph loops defs webs 0#u32 0#usize =
        ok (output.id, output.mod_atom, output.fun_atom, output.arity, output.conv,
          output.param_types, output.ret_types, output.blocks, output.val_types, count) →
      ∀ s t, PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
        related s t → RematConstsRankedSite runtime source target related rank s t) :
    FullTraceRefines runtime source target s₀ t₀ := by
  obtain ⟨graph, loops, defs, webs, built, nested, known, classified, scan⟩ :=
    RematConsts.production_scan run
  exact
    { finite := (RematConsts.semantic_refinement runtime run source target related s₀ t₀ start
        (fun g l d w hg hl hd hw hscan s t paired rel =>
          (cover g l d w hg hl hd hw hscan s t paired rel).toSite)).1
      infinite := infinite_refines_of_paired_stutter start (fun s t paired rel {_ _} step =>
        rematConstsRankedSite_progress
          (cover graph loops defs webs built nested known classified scan s t paired rel) step) }

/-- Specialization of `extracted_forward_rewrite_unroll_fullTraceRefines` that
discharges the trailing `opt.rewrite.remat_consts` phase directly via
`extracted_remat_consts_fullTraceRefines` + `RematConstsRankedSite`. -/
theorem extracted_forward_rewrite_unroll_remat_fullTraceRefines {World : Type}
    (runtime : Runtime World)
    {before after : ssa.SsaFunction} {count : U32}
    (run : BeamcProofs.Opt.Extracted.ValidatedSteps.ForwardsTo before count after)
    (code : ssa.SsaFunction → Program) (initial : ssa.SsaFunction → State World)
    (forward : ∀ {f n}, ForwardRewrite.Forwarding before f n →
      FullTraceRefines runtime (code before) (code f) (initial before) (initial f))
    (remat : ∀ {f n}, opt.rewrite.remat_consts f = ok (n, after) →
      ∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
        related (initial f) (initial after) ∧
        ∀ graph loops defs webs,
          opt.cfg.build f = ok graph → opt.cfg.natural_loops f graph = ok loops →
          opt.rewrite.const_defs f = ok defs → lower_rt.bs_webs f = ok webs →
          opt.rewrite.remat_consts_loop f graph loops defs webs 0#u32 0#usize =
            ok (after.id, after.mod_atom, after.fun_atom, after.arity, after.conv,
              after.param_types, after.ret_types, after.blocks, after.val_types, n) →
          ∀ s t,
            PairedReachable (FullSsa.step runtime (code f)) (FullSsa.step runtime (code after))
              (initial f) (initial after) s t →
            related s t → RematConstsRankedSite runtime (code f) (code after) related rank s t)
    (integer : ∀ {f g n}, ForwardRewrite.Forwarding before f n →
      ∀ {u}, opt.spec.unroll_counted f = ok (u, g) →
        ∀ p : UnrollCounted.Production f g u, ∀ c ∈ p.found.val, c.bs_ctx = core.num.Usize.MAX)
    (cover : ∀ {f g n}, ForwardRewrite.Forwarding before f n →
      ∀ {u}, opt.spec.unroll_counted f = ok (u, g) →
        ∀ p : UnrollCounted.Production f g u,
          ∀ {current updated : ssa.SsaFunction} {k : Usize} {c : opt.spec.Counted},
            UnrollCounted.Applied p.found f k current → p.found.val[k.val]? = some c →
            ∀ group : UnrollCounted.IntegerGroup current updated c,
              Nonempty (UnrollRankedProjection runtime (code current) (code updated) group
                (initial current) (initial updated))) :
    FullTraceRefines runtime (code before) (code after) (initial before) (initial after) :=
  extracted_forward_rewrite_unroll_fullTraceRefines runtime run code initial forward
    (fun rematRun => by
      obtain ⟨related, rank, hstart, hcov⟩ := remat rematRun
      exact extracted_remat_consts_fullTraceRefines runtime rematRun
        (code _) (code after) related rank (initial _) (initial after) hstart hcov)
    integer cover

/-! ## Section 6: Non-Halting (Zero-`.missing`) Inhabitance Self-Witness -/

/-- Explicit non-vacuous, **zero-`.missing`** inhabitance witness showing that
`MergeBlocks.Site` and `RematConstsRankedSite` are inhabited on a real returning
instruction (`.control (.retMany [.constant (.int 42)])`) under identity
agreement. -/
theorem witness_cleanup_sites_inhabited {World : Type} (runtime : Runtime World)
    (prog : Program) (s : State World)
    {input output : ssa.SsaFunction} {count : U32}
    (plan : MergeBlocks.Output input output count)
    (hRet : CoreToFullSsa.codeAt prog s = some (.control (.retMany [.constant (.int 42)])))
    (hStack : s.stack = []) :
    let idLayout : Relocation :=
      { points := Eq
        slots := fun _ _ r => some r
        injective := fun _ _ _ _ _ h1 h2 => by cases h1; cases h2; rfl }
    MergeBlocks.Site runtime prog prog idLayout plan s s ∧
    RematConstsRankedSite runtime prog prog Eq (fun _ _ => 0) s s := by
  have hStep : FullSsa.step runtime prog s =
      .done [Event.evReturn (.int 42)] (.returned (.int 42)) := by
    change (match CoreToFullSsa.codeAt prog s with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime prog s block) = _
    simp only [hRet, FullSsa.exec, FullSsa.execTerm, Operand.read, List.mapM_cons,
      List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      returnValues, hStack]
  refine ⟨.unchanged (.returns hRet hRet (.cons (.constant (.int 42)) .nil)), .retained ?_ ?_⟩
  · rw [hStep]
    exact ⟨[], [Event.evReturn (.int 42)], s, .refl s, hStep, rfl⟩
  · intro obs t' hNext
    rw [hStep] at hNext
    cases hNext

end BeamcProofs.Opt.FullPassSound.ExtractedCleanupPassesFullTrace
