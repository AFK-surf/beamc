import BeamcProofs.Opt.Extracted.BsmRefinement
import BeamcProofs.Opt.Extracted.DualAbiRefinement
import BeamcProofs.Opt.Extracted.UnboxRefinement
import BeamcProofs.Opt.Extracted.SroaRefinement
import BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge

/-! # Pure-Symbolic `FullTraceRefines` & `ProductionOptStage` Bridges for 4 Real Extracted Passes

Extends `ExtractedStutteringBridge` (which bridges `sink_boxes` and `spec_loops`)
with constructor-dispatched ranked stuttering progress (`*RankedSite`),
`FullTraceRefines`, and `ProductionOptStage.of*FullTrace` for 4 additional real
Aeneas-extracted production optimization passes (5 entrypoints) — with **zero
`cbv`**, **zero edits to `Opt/Extracted/**`**, and **zero legacy `*Cbv` rebuilds**:

1. **BSM (`opt.bsm.hoist_starts`)**:
   - `failed` (`prefixRun` + `start_failure` → `n ≥ 1`) and `removed`
     (`start_success` + `MatchStep` → `n ≥ 1`) require **zero** rank premise.
   - Only `inserted` requires a local `Nat` rank decrease.
2. **DualAbi (`opt.dualabi.dual_abi` & `opt.dualabi.redirect_all`)**:
   - `workerCall` (`n = 1`) and `workerReturn` (`n = 1`) require **zero** rank premise.
   - Only `wrapper` (`Specret.ReplayStep`) requires a local `Nat` rank decrease.
3. **Unbox Floats (`opt.unbox.unbox_floats`)**:
   - `edge` (`n = 1`) requires **zero** rank premise.
   - Only `box` and `literal` require a local `Nat` rank decrease.
4. **SROA (`opt.sroa.sroa`)**:
   - `projection` (`projection_step` + `afterProjection` → `n ≥ 1`), `returns`
     (`n = 1`), and `installedReturn` (`n = 1`) require **zero** rank premise.
   - Only `reconstruct` and `internal` require a local `Nat` rank decrease.
-/

namespace BeamcProofs.Opt.FullPassSound.ExtractedPassFullTrace

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Spec FullMachine FullSsa Opt.Extracted
open Opt.Extracted.ProgramSimulation Opt.Extracted.LiftCfgSimulation
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge

private theorem eraseRuntimeEvents_charge_fst (slice reds cost : Nat) :
    eraseRuntimeEvents (Spec.charge slice reds cost).1 = [] := by
  unfold Spec.charge
  split <;> rfl

private theorem replayStep_exact {World : Type} {runtime : Runtime World}
    {target : Program} {t next : State World}
    (h : Specret.ReplayStep runtime target t next) :
    ∃ ev, FullSsa.step runtime target t = .next ev next ∧ eraseRuntimeEvents ev = [] := by
  obtain ⟨ev, hstep, hobs⟩ := h.transition
  exact ⟨ev, hstep, hobs⟩

/-! ## Section 1: Real Extracted `opt.bsm.hoist_starts` -/

/-- Constructor-dispatched ranked site for real Aeneas-extracted `Bsm.Site`:
- `failed` (`prefixRun` + `start_failure` → `n ≥ 1`) and `removed`
  (`start_success` + `MatchStep` → `n ≥ 1`) carry **zero** `rank` obligation.
- Only `inserted` requires a local `Nat` rank decrease.
- `retained` carries step-progress directly. -/
inductive BsmRankedSite {World : Type} (runtime : Runtime World) (source target : Program)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Bsm.Hoist before after facts next fi h)
    (related : State World → State World → Prop)
    (rank : State World → State World → Nat) (s t : State World) : Prop where
  | inserted {input address process} (row : Bsm.InsertedAt target t edit) :
      row.start.input.read t.frame.regs = some input →
      Bsm.Started t.process input address process →
      related s (Bsm.startState t row.start.dstSlot address process) →
      rank (Bsm.startState t row.start.dstSlot address process) s < rank t s →
      BsmRankedSite runtime source target edit related rank s t
  | failed {atHeader costs input}
      (old : Bsm.StartAt source before atHeader h.val edit.index.val edit.result edit.parameter edit.fail)
      (row : Bsm.InsertedAt target t edit) :
      UnrollSimulation.Segment runtime source s costs atHeader →
      old.input.read atHeader.frame.regs = some input →
      row.start.input.read t.frame.regs = some input →
      Bsm.RejectsStart atHeader.process input →
      atHeader.process.heap = t.process.heap →
      related (Bsm.startFailureState runtime atHeader old.failPC)
        (Bsm.startFailureState runtime t row.start.failPC) →
      BsmRankedSite runtime source target edit related rank s t
  | removed {input address process}
      (row : Bsm.StartAt source before s h.val edit.index.val edit.result edit.parameter edit.fail) :
      row.input.read s.frame.regs = some input →
      Bsm.Started s.process input address process →
      MatchStep (FullSsa.step runtime source) related
        (Bsm.startState s row.dstSlot address process) (FullSsa.step runtime target t) →
      BsmRankedSite runtime source target edit related rank s t
  | retained :
      MatchStep (FullSsa.step runtime source) related s (FullSsa.step runtime target t) →
      (∀ {output t'}, FullSsa.step runtime target t = .next output t' →
        ∃ n trace s',
          Segment (FullSsa.step runtime source) s n trace s' ∧
          related s' t' ∧
          eraseRuntimeEvents trace = eraseRuntimeEvents output ∧
          (n = 0 → rank t' s' < rank t s)) →
      BsmRankedSite runtime source target edit related rank s t

theorem BsmRankedSite.toSite {World : Type} {runtime : Runtime World}
    {source target : Program} {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Bsm.Hoist before after facts next fi h}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : BsmRankedSite runtime source target edit related rank s t) :
    Bsm.Site runtime source target edit related s t := by
  cases site with
  | inserted row rd st j _ => exact .inserted row rd st j
  | failed old row seg sr tr rej sh j => exact .failed old row seg sr tr rej sh j
  | removed row rd st m => exact .removed row rd st m
  | retained m _ => exact .retained m

private theorem segment_append {World : Type} {Step : State World → TracedStep (State World)}
    {s₁ s₂ s₃ : State World} {n₁ n₂ : Nat} {tr₁ tr₂ : Trace}
    (h₁ : Segment Step s₁ n₁ tr₁ s₂) (h₂ : Segment Step s₂ n₂ tr₂ s₃) :
    Segment Step s₁ (n₁ + n₂) (tr₁ ++ tr₂) s₃ := by
  induction h₁ with
  | nil _ => simpa [Nat.zero_add] using h₂
  | @cons a b c n e tr hstep _ ih =>
    simpa [Nat.succ_add, List.append_assoc] using Segment.cons hstep (ih h₂)

theorem bsmSite_progress {World : Type} {runtime : Runtime World}
    {source target : Program} {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Bsm.Hoist before after facts next fi h}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : BsmRankedSite runtime source target edit related rank s t)
    {output : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next output t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      related s' t' ∧
      eraseRuntimeEvents trace = eraseRuntimeEvents output ∧
      (n = 0 → rank t' s' < rank t s) := by
  cases site with
  | inserted row read started joined hrank =>
    have hT := Bsm.start_success (runtime := runtime) row.start.code read started
    rw [hT, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    exact ⟨0, [], s, .nil s, joined, rfl, fun _ => hrank⟩
  | @failed atHeader _ _ old row prefixRun sourceRead targetRead rejects sameHeap joined =>
    have hLate := Bsm.start_failure (runtime := runtime) old.code sourceRead
      (Bsm.rejects_start (runtime := runtime) rejects)
    have hEarly := Bsm.start_failure (runtime := runtime) row.start.code targetRead
      (Bsm.rejects_start (runtime := runtime) (rejects.same_heap sameHeap))
    rw [hEarly.step_eq, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    obtain ⟨n, preSeg⟩ := steps_to_segment prefixRun.execution.1
    have lateSeg : Segment (FullSsa.step runtime source) atHeader 1
        ((Spec.charge runtime.sliceReds atHeader.process.reds
          (if old.failPC ≤ atHeader.frame.point.pc then 1 else 0)).1 ++ [])
        (Bsm.startFailureState runtime atHeader old.failPC) :=
      Segment.cons hLate.step_eq (.nil _)
    refine ⟨n + 1, _, _, segment_append preSeg lateSeg, joined, ?_, fun h => by omega⟩
    rw [List.append_nil, eraseRuntimeEvents_append, UnrollSimulation.erase_charges,
      eraseRuntimeEvents_charge_fst, eraseRuntimeEvents_charge_fst, List.nil_append]
  | removed row read started matched =>
    have hS := Bsm.start_success (runtime := runtime) row.code read started
    rw [targetStep] at matched
    obtain ⟨actual, nextS, steps, hobs, hrel⟩ := matched
    obtain ⟨n, seg⟩ := steps_to_segment steps
    refine ⟨n + 1, [] ++ actual, nextS, Segment.cons hS seg, hrel, ?_, fun h => by omega⟩
    simpa only [List.nil_append] using hobs
  | retained _ progress =>
    exact progress targetStep

structure BsmRankedLinked {World : Type} (runtime : Runtime World)
    (source target : Program) (s₀ t₀ : State World)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Bsm.Hoist before after facts next fi h) where
  sourceCore : ssa.SsaProgram
  targetCore : ssa.SsaProgram
  sourceFunction : sourceCore.functions.val[fi.val]? = some before
  targetFunction : targetCore.functions.val[fi.val]? = some after
  external : Exports
  sourceProjection : CoreToFullSsa.program sourceCore external = some source
  targetProjection : CoreToFullSsa.program targetCore external = some target
  related : State World → State World → Prop
  rank : State World → State World → Nat
  entry : related s₀ t₀
  sites : ∀ s t, PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
    related s t → BsmRankedSite runtime source target edit related rank s t

def BsmRankedLinked.toLinked {World : Type} {runtime : Runtime World}
    {source target : Program} {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Bsm.Hoist before after facts next fi h}
    (linked : BsmRankedLinked runtime source target s₀ t₀ edit) :
    Bsm.Linked runtime source target s₀ t₀ edit where
  sourceCore := linked.sourceCore
  targetCore := linked.targetCore
  sourceFunction := linked.sourceFunction
  targetFunction := linked.targetFunction
  external := linked.external
  sourceProjection := linked.sourceProjection
  targetProjection := linked.targetProjection
  related := linked.related
  entry := linked.entry
  sites s t hreach hrel := (linked.sites s t hreach hrel).toSite

theorem bsm_hoist_infinite {World : Type} {runtime : Runtime World}
    {source target : Program} {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Bsm.Hoist before after facts next fi h}
    (linked : BsmRankedLinked runtime source target s₀ t₀ edit) :
    InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source) t₀ s₀ :=
  infinite_refines_of_paired_stutter linked.entry (fun s t hreach hrel {_ _} hstep =>
    bsmSite_progress (linked.sites s t hreach hrel) hstep)

theorem extracted_bsm_hoist_fullTraceRefines {World : Type} {runtime : Runtime World}
    {source target : Program} {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Bsm.Hoist before after facts next fi h}
    (linked : BsmRankedLinked runtime source target s₀ t₀ edit) :
    FullTraceRefines runtime source target s₀ t₀ where
  finite := linked.toLinked.refines.1
  infinite := bsm_hoist_infinite linked

theorem bsm_infinite {World : Type} (runtime : Runtime World)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi : Usize} {n : U32}
    (run : opt.bsm.hoist_starts before facts fi = ok (n, after, next))
    (program : ssa.SsaFunction → Program) (entry : ssa.SsaFunction → State World)
    (link : ∀ {f g fx gx h} (edit : Bsm.Hoist f g fx gx fi h),
      Nonempty (BsmRankedLinked runtime (program f) (program g) (entry f) (entry g) edit)) :
    InfiniteTraceRefinesAt (FullSsa.step runtime (program after))
      (FullSsa.step runtime (program before)) (entry after) (entry before) := by
  unfold opt.bsm.hoist_starts at run
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, pass, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  unfold opt.bsm.hoist_starts_loop at pass
  refine loop_partial _ (fun (f, _, _, _) =>
      InfiniteTraceRefinesAt (FullSsa.step runtime (program f))
        (FullSsa.step runtime (program before)) (entry f) (entry before))
    (fun (id, modAtom, funAtom, arity, conv, pt, rt, blocks, vt, _, _) =>
      let f : ssa.SsaFunction := ⟨id, modAtom, funAtom, arity, conv, pt, rt, blocks, vt⟩
      InfiniteTraceRefinesAt (FullSsa.step runtime (program f))
        (FullSsa.step runtime (program before)) (entry f) (entry before))
    ?_ _ (InfiniteTraceRefines.refl _ _) _ pass
  rintro ⟨f, fx, n, h⟩ prior
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _⟩ stop
    simp only [opt.bsm.hoist_starts_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact prior
  · rintro ⟨g, gx, count, j⟩ step
    simp only [opt.bsm.hoist_starts_loop.body] at step
    split at step
    · obtain ⟨⟨changed, _, _⟩, edit, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      rcases Bsm.hoist_one edit with ⟨_, rfl, _⟩ | ⟨_, ⟨out⟩⟩
      · exact prior
      · obtain ⟨linked⟩ := link out
        exact infinite_refines_trans (bsm_hoist_infinite linked) prior
    · cases Result.ok_injective step

theorem extracted_bsm_fullTraceRefines {World : Type} (runtime : Runtime World)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi : Usize} {n : U32}
    (run : opt.bsm.hoist_starts before facts fi = ok (n, after, next))
    (program : ssa.SsaFunction → Program) (entry : ssa.SsaFunction → State World)
    (link : ∀ {f g fx gx h} (edit : Bsm.Hoist f g fx gx fi h),
      Nonempty (BsmRankedLinked runtime (program f) (program g) (entry f) (entry g) edit)) :
    FullTraceRefines runtime (program before) (program after) (entry before) (entry after) where
  finite := (Bsm.semantic_refinement runtime run program entry (fun edit => by
    obtain ⟨lnk⟩ := link edit; exact ⟨lnk.toLinked⟩)).1
  infinite := bsm_infinite runtime run program entry link

theorem _root_.BeamcProofs.Opt.FullPassSound.ProductionOptStage.ofBsmFullTrace
    {contract : ProgramPassContract}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi : Usize} {n : U32}
    (run : opt.bsm.hoist_starts before facts fi = ok (n, after, next))
    (program : ssa.SsaFunction → Program)
    {targetCore : ssa.SsaProgram} {external : Exports}
    (lowered : CoreToFullSsa.program targetCore external = some (program after))
    (boundary : StageBoundary (program before) (program after))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program before).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program before) →
        call.entry (program after) = some t → call.entry (program before) = some s →
        ∃ entry : ssa.SsaFunction → State World,
          entry before = State.initial s process call.args ∧
          entry after = State.initial t process call.args ∧
          ∀ {f g fx gx h} (edit : Bsm.Hoist f g fx gx fi h),
            Nonempty (BsmRankedLinked runtime (program f) (program g) (entry f) (entry g) edit)) :
    ProductionOptStage contract (program before) (program after) :=
  ProductionOptStage.ofBsm run program boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨entry, hB, hA, link⟩ := links runtime valid linked call process validCall ht hs
      exact ⟨entry, hB, hA, fun edit => by obtain ⟨lnk⟩ := link edit; exact ⟨lnk.toLinked⟩⟩)
    (StageProgress.ofCoreLowering lowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨entry, hB, hA, link⟩ := links runtime valid linked call process validCall ht hs
      rw [← hB, ← hA]
      exact bsm_infinite runtime run program entry link))

/-! ## Section 2: Real Extracted `opt.dualabi.dual_abi` & `opt.dualabi.redirect_all` -/

/-- Constructor-dispatched ranked site for real Aeneas-extracted `DualAbi.Site`:
- `workerCall` (`n = 1`) and `workerReturn` (`n = 1`) carry **zero** `rank` obligation.
- Only `wrapper` (`Specret.ReplayStep`) requires a local `Nat` rank decrease.
- `retained` carries step-progress directly. -/
inductive DualAbiRankedSite {World : Type} (runtime : Runtime World) (source target : Program)
    (related : State World → State World → Prop)
    (rank : State World → State World → Nat) (s t : State World) : Prop where
  | workerCall :
      DualAbi.CallSite runtime source target related s t →
      DualAbiRankedSite runtime source target related rank s t
  | workerReturn :
      DualAbi.ReturnSite source target related s t →
      DualAbiRankedSite runtime source target related rank s t
  | wrapper {next : State World} :
      Specret.ReplayStep runtime target t next →
      related s next →
      rank next s < rank t s →
      DualAbiRankedSite runtime source target related rank s t
  | retained :
      MatchStep (FullSsa.step runtime source) related s (FullSsa.step runtime target t) →
      (∀ {output t'}, FullSsa.step runtime target t = .next output t' →
        ∃ n trace s',
          Segment (FullSsa.step runtime source) s n trace s' ∧
          related s' t' ∧
          eraseRuntimeEvents trace = eraseRuntimeEvents output ∧
          (n = 0 → rank t' s' < rank t s)) →
      DualAbiRankedSite runtime source target related rank s t

theorem DualAbiRankedSite.toSite {World : Type} {runtime : Runtime World}
    {source target : Program} {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : DualAbiRankedSite runtime source target related rank s t) :
    DualAbi.Site runtime source target related s t := by
  cases site with
  | workerCall c => exact .workerCall c
  | workerReturn r => exact .workerReturn r
  | wrapper step rel _ => exact .wrapper step rel
  | retained m _ => exact .retained m

theorem dualAbiSite_progress {World : Type} {runtime : Runtime World}
    {source target : Program} {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : DualAbiRankedSite runtime source target related rank s t)
    {output : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next output t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      related s' t' ∧
      eraseRuntimeEvents trace = eraseRuntimeEvents output ∧
      (n = 0 → rank t' s' < rank t s) := by
  cases site with
  | workerCall c =>
    have hS := (DualAbi.boxed_call runtime source s c.sourceCode c.sourceRead).step_eq
    have hT := (DualAbi.worker_call runtime target t c.workerCode c.workerRead c.representations).step_eq
    rw [hT, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    refine ⟨1, (Spec.charge runtime.sliceReds s.process.reds 1).1, _,
      by simpa only [List.append_nil] using Segment.cons hS (.nil _), c.continuations, ?_,
      fun h => by omega⟩
    rw [eraseRuntimeEvents_charge_fst, eraseRuntimeEvents_charge_fst]
  | workerReturn r =>
    have hS := (control_return_step runtime source s r.sourceCode r.sourceRead r.sourceStack r.sourceWrite).step_eq
    have hT := (control_return_step runtime target t r.workerCode r.workerRead r.workerStack r.workerWrite).step_eq
    rw [hT, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    refine ⟨1, (Spec.charge runtime.sliceReds s.process.reds 0).1, _,
      by simpa only [List.append_nil] using Segment.cons hS (.nil _), r.continuations, ?_,
      fun h => by omega⟩
    rw [eraseRuntimeEvents_charge_fst, eraseRuntimeEvents_charge_fst]
  | wrapper hstep joined hrank =>
    obtain ⟨ev, hT, hobs⟩ := replayStep_exact hstep
    rw [hT, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    exact ⟨0, [], s, .nil s, joined, hobs.symm, fun _ => hrank⟩
  | retained _ progress =>
    exact progress targetStep

structure DualAbiRankedLinked {World : Type} (runtime : Runtime World)
    (source target : Program) (s₀ t₀ : State World) where
  related : State World → State World → Prop
  rank : State World → State World → Nat
  entry : related s₀ t₀
  cover : ∀ s t, PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
    related s t → DualAbiRankedSite runtime source target related rank s t

def DualAbiRankedLinked.toLinked {World : Type} {runtime : Runtime World}
    {source target : Program} {s₀ t₀ : State World}
    (linked : DualAbiRankedLinked runtime source target s₀ t₀) :
    DualAbi.Linked runtime source target s₀ t₀ where
  related := linked.related
  entry := linked.entry
  cover s t hreach hrel := (linked.cover s t hreach hrel).toSite

theorem dualAbi_linked_infinite {World : Type} {runtime : Runtime World}
    {source target : Program} {s₀ t₀ : State World}
    (linked : DualAbiRankedLinked runtime source target s₀ t₀) :
    InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source) t₀ s₀ :=
  infinite_refines_of_paired_stutter linked.entry (fun s t hreach hrel {_ _} hstep =>
    dualAbiSite_progress (linked.cover s t hreach hrel) hstep)

theorem extracted_dual_abi_linked_fullTraceRefines {World : Type} {runtime : Runtime World}
    {source target : Program} {s₀ t₀ : State World}
    (linked : DualAbiRankedLinked runtime source target s₀ t₀) :
    FullTraceRefines runtime source target s₀ t₀ where
  finite := linked.toLinked.refines.1
  infinite := dualAbi_linked_infinite linked

theorem dualAbi_infinite {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {marked finalMarks : opt.util.BitSet} {ws : Slice witness.FuncTypeWitness}
    {specs : alloc.vec.Vec opt.dualabi.Spec}
    (run : opt.dualabi.dual_abi p facts ws marked = ok (specs, q, updated, finalMarks))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (link : ∀ {before after known w wid}, opt.dualabi.valid before known w = ok true →
      DualAbi.Specialized before after (UScalar.cast .Usize w.func) wid
        w.param_types.deref w.ret_types.deref →
      Nonempty (DualAbiRankedLinked runtime (program before) (program after)
        (initial before) (initial after))) :
    InfiniteTraceRefinesAt (FullSsa.step runtime (program q))
      (FullSsa.step runtime (program p)) (initial q) (initial p) := by
  have along {finished : ssa.SsaProgram} {i : Nat} {recorded : List opt.dualabi.Spec}
      (sequence : DualAbi.WitnessSequence ws p i finished recorded) :
      InfiniteTraceRefinesAt (FullSsa.step runtime (program finished))
        (FullSsa.step runtime (program p)) (initial finished) (initial p) := by
    induction sequence with
    | initial => exact InfiniteTraceRefines.refl _ _
    | advance _ action prior =>
      cases action with
      | skip => exact prior
      | apply _ _ accepted applied =>
        obtain ⟨edit⟩ := DualAbi.apply_witness_production applied
        obtain ⟨linked⟩ := link accepted edit
        exact infinite_refines_trans (dualAbi_linked_infinite linked) prior
  exact along (DualAbi.production_sequence run)

theorem extracted_dual_abi_fullTraceRefines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {marked finalMarks : opt.util.BitSet} {ws : Slice witness.FuncTypeWitness}
    {specs : alloc.vec.Vec opt.dualabi.Spec}
    (run : opt.dualabi.dual_abi p facts ws marked = ok (specs, q, updated, finalMarks))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (link : ∀ {before after known w wid}, opt.dualabi.valid before known w = ok true →
      DualAbi.Specialized before after (UScalar.cast .Usize w.func) wid
        w.param_types.deref w.ret_types.deref →
      Nonempty (DualAbiRankedLinked runtime (program before) (program after)
        (initial before) (initial after))) :
    FullTraceRefines runtime (program p) (program q) (initial p) (initial q) where
  finite := (DualAbi.semantic_refinement runtime run program initial (fun hval hed => by
    obtain ⟨lnk⟩ := link hval hed; exact ⟨lnk.toLinked⟩)).1
  infinite := dualAbi_infinite runtime run program initial link

theorem _root_.BeamcProofs.Opt.FullPassSound.ProductionOptStage.ofDualAbiFullTrace
    {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {marked finalMarks : opt.util.BitSet} {ws : Slice witness.FuncTypeWitness}
    {specs : alloc.vec.Vec opt.dualabi.Spec}
    (run : opt.dualabi.dual_abi p facts ws marked = ok (specs, q, updated, finalMarks))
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
          ∀ {before after known w wid}, opt.dualabi.valid before known w = ok true →
            DualAbi.Specialized before after (UScalar.cast .Usize w.func) wid
              w.param_types.deref w.ret_types.deref →
            Nonempty (DualAbiRankedLinked runtime (program before) (program after)
              (initial before) (initial after))) :
    ProductionOptStage contract (program p) (program q) :=
  ProductionOptStage.ofDualAbi run program boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hP, hQ, link⟩ := links runtime valid linked call process validCall ht hs
      exact ⟨initial, hP, hQ, fun hval hed => by obtain ⟨lnk⟩ := link hval hed; exact ⟨lnk.toLinked⟩⟩)
    (StageProgress.ofCoreLowering lowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hP, hQ, link⟩ := links runtime valid linked call process validCall ht hs
      rw [← hP, ← hQ]
      exact dualAbi_infinite runtime run program initial link))

theorem dualAbiRedirect_infinite {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {specs : Slice opt.dualabi.Spec}
    (run : opt.dualabi.redirect_all p facts specs = ok (q, updated))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (link : ∀ {before after : ssa.SsaProgram} {caller spec boxed},
      DualAbi.CallerSequence caller spec boxed before.functions after.functions →
      Nonempty (DualAbiRankedLinked runtime (program before) (program after)
        (initial before) (initial after))) :
    InfiniteTraceRefinesAt (FullSsa.step runtime (program q))
      (FullSsa.step runtime (program p)) (initial q) (initial p) := by
  obtain ⟨_, _, _, _, sequence⟩ := DualAbi.redirect_production_sequence run
  clear run
  induction sequence with
  | initial => exact InfiniteTraceRefines.refl _ _
  | @apply before after _ _ _ _ _ _ _ _ _ edit prior =>
    obtain ⟨_, _, _, _, _, rewritten⟩ := DualAbi.redirect_caller_production edit
    obtain ⟨linked⟩ := link (before := before) (after := after) rewritten
    exact infinite_refines_trans (dualAbi_linked_infinite linked) prior

theorem extracted_dual_abi_redirect_fullTraceRefines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {specs : Slice opt.dualabi.Spec}
    (run : opt.dualabi.redirect_all p facts specs = ok (q, updated))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (link : ∀ {before after : ssa.SsaProgram} {caller spec boxed},
      DualAbi.CallerSequence caller spec boxed before.functions after.functions →
      Nonempty (DualAbiRankedLinked runtime (program before) (program after)
        (initial before) (initial after))) :
    FullTraceRefines runtime (program p) (program q) (initial p) (initial q) where
  finite := (DualAbi.redirect_semantic_refinement runtime run program initial (fun seq => by
    obtain ⟨lnk⟩ := link seq; exact ⟨lnk.toLinked⟩)).1
  infinite := dualAbiRedirect_infinite runtime run program initial link

theorem _root_.BeamcProofs.Opt.FullPassSound.ProductionOptStage.ofDualAbiRedirectFullTrace
    {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {specs : Slice opt.dualabi.Spec}
    (run : opt.dualabi.redirect_all p facts specs = ok (q, updated))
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
          ∀ {before after : ssa.SsaProgram} {caller spec boxed},
            DualAbi.CallerSequence caller spec boxed before.functions after.functions →
            Nonempty (DualAbiRankedLinked runtime (program before) (program after)
              (initial before) (initial after))) :
    ProductionOptStage contract (program p) (program q) :=
  ProductionOptStage.ofDualAbiRedirect run program boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hP, hQ, link⟩ := links runtime valid linked call process validCall ht hs
      exact ⟨initial, hP, hQ, fun seq => by obtain ⟨lnk⟩ := link seq; exact ⟨lnk.toLinked⟩⟩)
    (StageProgress.ofCoreLowering lowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hP, hQ, link⟩ := links runtime valid linked call process validCall ht hs
      rw [← hP, ← hQ]
      exact dualAbiRedirect_infinite runtime run program initial link))

/-! ## Section 3: Real Extracted `opt.unbox.unbox_floats` -/

/-- Constructor-dispatched ranked site for real Aeneas-extracted `Unbox.Site`:
- `edge` (`n = 1`) carries **zero** `rank` obligation.
- Only `box` and `literal` require a local `Nat` rank decrease.
- `retained` carries step-progress directly. -/
inductive UnboxRankedSite {World : Type} (runtime : Runtime World) (source target : Program)
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (edit : Unbox.Rewrite p q fi facts next count)
    (related : State World → State World → Prop)
    (rank : State World → State World → Nat) (s t : State World) : Prop where
  | box {dsts args : Specret.Values} {boxed raw : ssa.ValId} {bits : UInt64}
      (placed : Unbox.InstructionAt q { edit.grown with blocks := edit.remapped } target t
        (.Prim dsts .FloatBox args none)) :
      dsts.val = [boxed] → args.val = [raw] →
      (CoreToFullSsa.operand placed.entry raw).read t.frame.regs = some (.f64 bits) →
      related s (t.advance.withRegs
        (t.frame.regs.write (CoreToFullSsa.slot placed.entry boxed) (.floatBits bits))) →
      rank (t.advance.withRegs
        (t.frame.regs.write (CoreToFullSsa.slot placed.entry boxed) (.floatBits bits))) s < rank t s →
      UnboxRankedSite runtime source target edit related rank s t
  | literal {raw : ssa.ValId} {bits : U64}
      (placed : Unbox.InstructionAt q { edit.grown with blocks := edit.remapped } target t
        (.ConstFloatBits raw bits)) :
      edit.grown.val_types.val[raw.val]? = some .F64 →
      related s (t.advance.withRegs
        (t.frame.regs.write (CoreToFullSsa.slot placed.entry raw) (.f64 (UInt64.ofNat bits.val)))) →
      rank (t.advance.withRegs
        (t.frame.regs.write (CoreToFullSsa.slot placed.entry raw) (.f64 (UInt64.ofNat bits.val)))) s <
        rank t s →
      UnboxRankedSite runtime source target edit related rank s t
  | edge :
      Unbox.EdgeSite runtime source target edit.original { edit.grown with blocks := edit.remapped }
        edit.masks edit.shadow related s t →
      UnboxRankedSite runtime source target edit related rank s t
  | retained :
      MatchStep (FullSsa.step runtime source) related s (FullSsa.step runtime target t) →
      (∀ {output t'}, FullSsa.step runtime target t = .next output t' →
        ∃ n trace s',
          Segment (FullSsa.step runtime source) s n trace s' ∧
          related s' t' ∧
          eraseRuntimeEvents trace = eraseRuntimeEvents output ∧
          (n = 0 → rank t' s' < rank t s)) →
      UnboxRankedSite runtime source target edit related rank s t

theorem UnboxRankedSite.toSite {World : Type} {runtime : Runtime World}
    {source target : Program} {p q : ssa.SsaProgram} {fi : Usize}
    {facts next : opt.facts.Facts} {count : U32}
    {edit : Unbox.Rewrite p q fi facts next count}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : UnboxRankedSite runtime source target edit related rank s t) :
    Unbox.Site runtime source target edit related s t := by
  cases site with
  | box pl d a rd j _ => exact .box pl d a rd j
  | literal pl ty j _ => exact .literal pl ty j
  | edge e => exact .edge e
  | retained m _ => exact .retained m

theorem unboxSite_progress {World : Type} {runtime : Runtime World}
    {source target : Program} {p q : ssa.SsaProgram} {fi : Usize}
    {facts next : opt.facts.Facts} {count : U32}
    {edit : Unbox.Rewrite p q fi facts next count}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : UnboxRankedSite runtime source target edit related rank s t)
    {output : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next output t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      related s' t' ∧
      eraseRuntimeEvents trace = eraseRuntimeEvents output ∧
      (n = 0 → rank t' s' < rank t s) := by
  cases site with
  | box placed dst arg read joined hrank =>
    have code := placed.projection.trans (Unbox.box_projection _ placed.base placed.entry _ dst arg)
    obtain ⟨ev, hT, hobs⟩ := replayStep_exact (Unbox.float_box_step (runtime := runtime) code read)
    rw [hT, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    exact ⟨0, [], s, .nil s, joined, hobs.symm, fun _ => hrank⟩
  | literal placed typed joined hrank =>
    have code := placed.projection.trans (Unbox.raw_literal_projection placed.base placed.entry _ _ typed)
    obtain ⟨ev, hT, hobs⟩ := replayStep_exact (Unbox.float_literal_step (runtime := runtime) _ code)
    rw [hT, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    exact ⟨0, [], s, .nil s, joined, hobs.symm, fun _ => hrank⟩
  | edge e =>
    have hS : FullSsa.step runtime source s =
        .next (Spec.charge runtime.sliceReds s.process.reds
          (if (if e.choose then e.sourceYes else e.sourceNo).target ≤ s.frame.point.pc then 1 else 0)).1
          (Unbox.edgeState runtime s (if e.choose then e.sourceYes else e.sourceNo) e.sourceBindings) :=
      (control_edge_step runtime source s e.sourceCode e.sourceChoice e.sourceRead).step_eq
    have hT : FullSsa.step runtime target t =
        .next (Spec.charge runtime.sliceReds t.process.reds
          (if (if e.choose then e.targetYes else e.targetNo).target ≤ t.frame.point.pc then 1 else 0)).1
          (Unbox.edgeState runtime t (if e.choose then e.targetYes else e.targetNo) e.targetBindings) :=
      (control_edge_step runtime target t e.targetCode e.targetChoice e.targetRead).step_eq
    rw [hT, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    refine ⟨1,
      (Spec.charge runtime.sliceReds s.process.reds
        (if (if e.choose then e.sourceYes else e.sourceNo).target ≤ s.frame.point.pc then 1 else 0)).1 ++ [],
      Unbox.edgeState runtime s (if e.choose then e.sourceYes else e.sourceNo) e.sourceBindings,
      Segment.cons hS (.nil _), e.continuation, ?_, fun h => by omega⟩
    rw [List.append_nil, eraseRuntimeEvents_charge_fst, eraseRuntimeEvents_charge_fst]
  | retained _ progress =>
    exact progress targetStep

structure UnboxRankedLinked {World : Type} (runtime : Runtime World)
    (source target : Program) (s₀ t₀ : State World)
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (edit : Unbox.Rewrite p q fi facts next count) where
  external : Exports
  sourceProjection : CoreToFullSsa.program p external = some source
  targetProjection : CoreToFullSsa.program q external = some target
  related : State World → State World → Prop
  rank : State World → State World → Nat
  initial : related s₀ t₀
  sites : ∀ s t, PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
    related s t → UnboxRankedSite runtime source target edit related rank s t

def UnboxRankedLinked.toLinked {World : Type} {runtime : Runtime World}
    {source target : Program} {s₀ t₀ : State World}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    {edit : Unbox.Rewrite p q fi facts next count}
    (linked : UnboxRankedLinked runtime source target s₀ t₀ edit) :
    Unbox.Linked runtime source target s₀ t₀ edit where
  external := linked.external
  sourceProjection := linked.sourceProjection
  targetProjection := linked.targetProjection
  related := linked.related
  initial := linked.initial
  sites s t hreach hrel := (linked.sites s t hreach hrel).toSite

theorem unbox_linked_infinite {World : Type} {runtime : Runtime World}
    {source target : Program} {s₀ t₀ : State World}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    {edit : Unbox.Rewrite p q fi facts next count}
    (linked : UnboxRankedLinked runtime source target s₀ t₀ edit) :
    InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source) t₀ s₀ :=
  infinite_refines_of_paired_stutter linked.initial (fun s t hreach hrel {_ _} hstep =>
    unboxSite_progress (linked.sites s t hreach hrel) hstep)

theorem unboxFloats_infinite {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox_floats p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (link : ∀ edit : Unbox.Rewrite p q fi facts next count,
      Nonempty (UnboxRankedLinked runtime (program p) (program q) (initial p) (initial q) edit)) :
    InfiniteTraceRefinesAt (FullSsa.step runtime (program q))
      (FullSsa.step runtime (program p)) (initial q) (initial p) := by
  rcases Unbox.production run with ⟨_, rfl, _⟩ | hchanged
  · exact InfiniteTraceRefines.refl _ _
  · obtain ⟨changed⟩ := hchanged
    obtain ⟨linked⟩ := link changed
    exact unbox_linked_infinite linked

theorem extracted_unbox_floats_fullTraceRefines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox_floats p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (link : ∀ edit : Unbox.Rewrite p q fi facts next count,
      Nonempty (UnboxRankedLinked runtime (program p) (program q) (initial p) (initial q) edit)) :
    FullTraceRefines runtime (program p) (program q) (initial p) (initial q) where
  finite := (Unbox.semantic_refinement runtime run program initial (fun edit => by
    obtain ⟨lnk⟩ := link edit; exact ⟨lnk.toLinked⟩)).1
  infinite := unboxFloats_infinite runtime run program initial link

theorem _root_.BeamcProofs.Opt.FullPassSound.ProductionOptStage.ofUnboxFloatsFullTrace
    {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox_floats p fi facts = ok (count, q, next))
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
          ∀ edit : Unbox.Rewrite p q fi facts next count,
            Nonempty (UnboxRankedLinked runtime (program p) (program q)
              (initial p) (initial q) edit)) :
    ProductionOptStage contract (program p) (program q) :=
  ProductionOptStage.ofUnboxFloats run program boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hP, hQ, link⟩ := links runtime valid linked call process validCall ht hs
      exact ⟨initial, hP, hQ, fun edit => by obtain ⟨lnk⟩ := link edit; exact ⟨lnk.toLinked⟩⟩)
    (StageProgress.ofCoreLowering lowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hP, hQ, link⟩ := links runtime valid linked call process validCall ht hs
      rw [← hP, ← hQ]
      exact unboxFloats_infinite runtime run program initial link))

/-! ## Section 4: Real Extracted `opt.sroa.sroa` -/

/-- Constructor-dispatched ranked site for real Aeneas-extracted `Sroa.Site`:
- `projection` (`projection_step` + `afterProjection` → `n ≥ 1`), `returns`
  (`n = 1`), and `installedReturn` (`n = 1`) carry **zero** `rank` obligation.
- Only `reconstruct` and `internal` require a local `Nat` rank decrease.
- `retained` carries step-progress directly. -/
inductive SroaRankedSite {World : Type} (runtime : Runtime World) (source target : Program)
    {p q : ssa.SsaProgram} {fi : Usize} {arity : U32}
    (out : Sroa.AppliedOne p q fi arity)
    (related : State World → State World → Prop)
    (rank : State World → State World → Nat) (s t : State World) : Prop where
  | projection :
      Sroa.ProjectionSite runtime source target out related s t →
      SroaRankedSite runtime source target out related rank s t
  | returns :
      Sroa.MultiReturnSite runtime source target out related s t →
      SroaRankedSite runtime source target out related rank s t
  | installedReturn :
      Sroa.InstalledReturnSite runtime source target out related s t →
      SroaRankedSite runtime source target out related rank s t
  | reconstruct (site : Sroa.ReconstructionSite runtime target out related s t) :
      rank (t.advance.withRegs
        (t.frame.regs.write (CoreToFullSsa.slot site.parameters out.wrapperCode.boxedId)
          (.tuple site.elements))) s < rank t s →
      SroaRankedSite runtime source target out related rank s t
  | internal {t' : State World} :
      Specret.ReplayStep runtime target t t' →
      related s t' →
      rank t' s < rank t s →
      SroaRankedSite runtime source target out related rank s t
  | retained :
      MatchStep (FullSsa.step runtime source) related s (FullSsa.step runtime target t) →
      (∀ {output t'}, FullSsa.step runtime target t = .next output t' →
        ∃ n trace s',
          Segment (FullSsa.step runtime source) s n trace s' ∧
          related s' t' ∧
          eraseRuntimeEvents trace = eraseRuntimeEvents output ∧
          (n = 0 → rank t' s' < rank t s)) →
      SroaRankedSite runtime source target out related rank s t

theorem SroaRankedSite.toSite {World : Type} {runtime : Runtime World}
    {source target : Program} {p q : ssa.SsaProgram} {fi : Usize} {arity : U32}
    {out : Sroa.AppliedOne p q fi arity}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : SroaRankedSite runtime source target out related rank s t) :
    Sroa.Site runtime source target out related s t := by
  cases site with
  | projection site => exact .projection site
  | returns site => exact .returns site
  | installedReturn site => exact .installedReturn site
  | reconstruct site _ => exact .reconstruct site
  | internal step rel _ => exact .internal step rel
  | retained m _ => exact .retained m

private theorem sroa_multiReturn_progress {World : Type} {runtime : Runtime World}
    {source target : Program} {p q : ssa.SsaProgram} {fi : Usize} {arity : U32}
    {out : Sroa.AppliedOne p q fi arity}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : Sroa.MultiReturnSite runtime source target out related s t)
    {output : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next output t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      related s' t' ∧
      eraseRuntimeEvents trace = eraseRuntimeEvents output ∧
      (n = 0 → rank t' s' < rank t s) := by
  have hS := (control_return_step runtime source s site.sourceCode site.values.sourceRead
    site.values.sourceStack site.values.originalReturn).step_eq
  have hT := (control_return_step runtime target t site.targetCode site.values.targetRead
    site.values.targetStack site.values.workerReturn).step_eq
  rw [hT, TracedStep.next.injEq] at targetStep
  obtain ⟨rfl, rfl⟩ := targetStep
  refine ⟨1, (Spec.charge runtime.sliceReds s.process.reds 0).1, _,
    by simpa only [List.append_nil] using Segment.cons hS (.nil _), site.values.joined, ?_,
    fun h => by omega⟩
  rw [eraseRuntimeEvents_charge_fst, eraseRuntimeEvents_charge_fst]

theorem sroaSite_progress {World : Type} {runtime : Runtime World}
    {source target : Program} {p q : ssa.SsaProgram} {fi : Usize} {arity : U32}
    {out : Sroa.AppliedOne p q fi arity}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : SroaRankedSite runtime source target out related rank s t)
    {output : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next output t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      related s' t' ∧
      eraseRuntimeEvents trace = eraseRuntimeEvents output ∧
      (n = 0 → rank t' s' < rank t s) := by
  cases site with
  | projection site =>
    have selected := Sroa.returned_slot site.writes site.unique site.selectedSlot site.selectedValue
    have projected := Sroa.projection_step (runtime := runtime) (t := t)
      site.sourceCode site.tupleRead site.selectedValue selected
    have matched := site.afterProjection
    rw [targetStep] at matched
    obtain ⟨actual, nextS, steps, hobs, hrel⟩ := matched
    obtain ⟨n, seg⟩ := steps_to_segment steps
    refine ⟨n + 1, [] ++ actual, nextS, Segment.cons projected.1 seg, hrel, ?_, fun h => by omega⟩
    simpa only [List.nil_append] using hobs
  | returns site =>
    exact sroa_multiReturn_progress site targetStep
  | installedReturn site =>
    have hmatch := site.matches
    -- Reuse `InstalledReturnSite.matches` structure: target is a `retMany`, source takes 1 `retMany` step.
    obtain ⟨originalCode, _, _⟩ := FullPassSound.Gvn.linked_reference_function_at site.sourceLowered
      (List.mem_of_getElem? out.originalAt) site.sourceLayout
    obtain ⟨workerCode, _, _⟩ := FullPassSound.Gvn.linked_reference_function_at site.targetLowered
      (List.mem_of_getElem? site.installed) site.targetLayout
    have sourceParams : originalCode.entry.params.val =
        (out.original.blocks.val.head?.map (·.params.val)).getD [] := by
      simp [originalCode.entryRead]
    have targetParams : workerCode.entry.params.val =
        (out.worker.blocks.val.head?.map (·.params.val)).getD [] := by
      simp [workerCode.entryRead]
    obtain ⟨row, stored, rewritten⟩ := Sroa.MultiReturnSite.worker_rewrite out site.original
    obtain ⟨_, originalOperands, originalTerm, singleton⟩ := Sroa.return_value_sound site.returnsTuple
    obtain ⟨original, originalAt, loweredOriginal⟩ := originalCode.terminator_at site.original
    rw [originalTerm] at loweredOriginal
    have decodedSource : original = .retMany [CoreToFullSsa.operand
        ((out.original.blocks.val.head?.map (·.params.val)).getD []) site.tuple] := by
      simpa only [CoreToFullSsa.term, singleton, List.map_cons, List.map_nil, Option.some.injEq,
        sourceParams] using loweredOriginal.symm
    have sourceCode : CoreToFullSsa.codeAt source s =
        some (.control (.retMany [CoreToFullSsa.operand
          ((out.original.blocks.val.head?.map (·.params.val)).getD []) site.tuple])) := by
      simpa only [CoreToFullSsa.codeAt, site.sourceModule, site.sourcePc, decodedSource] using originalAt
    cases rewritten with
    | retained skipped =>
      simp [site.returnsTuple] at skipped
    | @elements tuple values operands term single found _ =>
      have sameValues := ssa.SsaTerm.Return.inj (originalTerm.symm.trans term)
      have same : originalOperands.val = [tuple] := by rw [sameValues, single]
      have sameTuple : site.tuple = tuple := (List.cons.inj (singleton.symm.trans same)).1
      have reads := site.values operands (sameTuple.symm ▸ found)
      obtain ⟨worker, workerAt, loweredWorker⟩ := workerCode.terminator_at stored
      have decodedWorker : worker = .retMany (operands.val.map (CoreToFullSsa.operand
          ((out.worker.blocks.val.head?.map (·.params.val)).getD []))) := by
        exact (Option.some.inj loweredWorker.symm).trans (by rw [targetParams])
      have targetCode : CoreToFullSsa.codeAt target t =
          some (.control (.retMany (operands.val.map (CoreToFullSsa.operand
            ((out.worker.blocks.val.head?.map (·.params.val)).getD []))))) := by
        simpa only [CoreToFullSsa.codeAt, site.targetModule, site.targetPc, decodedWorker] using workerAt
      exact sroa_multiReturn_progress
        ⟨site.blockIndex, site.oldRow, site.original, _, _, sourceCode, targetCode, reads⟩ targetStep
  | reconstruct site hrank =>
    have built := Sroa.reconstruction_step (runtime := runtime) site.targetLayout site.targetValues
    obtain ⟨ev, hT, hobs⟩ := replayStep_exact built.1
    rw [hT, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    exact ⟨0, [], s, .nil s, site.joined, hobs.symm, fun _ => hrank⟩
  | internal hstep joined hrank =>
    obtain ⟨ev, hT, hobs⟩ := replayStep_exact hstep
    rw [hT, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    exact ⟨0, [], s, .nil s, joined, hobs.symm, fun _ => hrank⟩
  | retained _ progress =>
    exact progress targetStep

structure SroaRankedLink {World : Type} (runtime : Runtime World)
    (source target : Program) (s₀ t₀ : State World)
    {p q : ssa.SsaProgram} {fi : Usize} {arity : U32}
    (out : Sroa.AppliedOne p q fi arity) where
  related : State World → State World → Prop
  rank : State World → State World → Nat
  entry : related s₀ t₀
  cover : ∀ s t, PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
    related s t → SroaRankedSite runtime source target out related rank s t

def SroaRankedLink.toApplicationLink {World : Type} {runtime : Runtime World}
    {source target : Program} {s₀ t₀ : State World}
    {p q : ssa.SsaProgram} {fi : Usize} {arity : U32}
    {out : Sroa.AppliedOne p q fi arity}
    (linked : SroaRankedLink runtime source target s₀ t₀ out) :
    Sroa.ApplicationLink runtime source target s₀ t₀ out where
  related := linked.related
  entry := linked.entry
  cover s t hreach hrel := (linked.cover s t hreach hrel).toSite

theorem sroa_app_infinite {World : Type} {runtime : Runtime World}
    {source target : Program} {s₀ t₀ : State World}
    {p q : ssa.SsaProgram} {fi : Usize} {arity : U32}
    {out : Sroa.AppliedOne p q fi arity}
    (linked : SroaRankedLink runtime source target s₀ t₀ out) :
    InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source) t₀ s₀ :=
  infinite_refines_of_paired_stutter linked.entry (fun s t hreach hrel {_ _} hstep =>
    sroaSite_progress (linked.cover s t hreach hrel) hstep)

theorem extracted_sroa_app_fullTraceRefines {World : Type} {runtime : Runtime World}
    {source target : Program} {s₀ t₀ : State World}
    {p q : ssa.SsaProgram} {fi : Usize} {arity : U32}
    {out : Sroa.AppliedOne p q fi arity}
    (linked : SroaRankedLink runtime source target s₀ t₀ out) :
    FullTraceRefines runtime source target s₀ t₀ where
  finite := linked.toApplicationLink.refines.1
  infinite := sroa_app_infinite linked

theorem sroa_infinite {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa p facts plans visited wrappers = ok (count, q, updated, marked, more))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (link : ∀ {before after fi arity} (out : Sroa.AppliedOne before after fi arity),
      Nonempty (SroaRankedLink runtime (program before) (program after)
        (initial before) (initial after) out)) :
    InfiniteTraceRefinesAt (FullSsa.step runtime (program q))
      (FullSsa.step runtime (program p)) (initial q) (initial p) := by
  obtain ⟨_, callers, _, executed⟩ := Sroa.production_sequence run
  have along {finish : ssa.SsaProgram} {i : Usize}
      (sequence : Sroa.PlanSequence plans callers p i finish) :
      InfiniteTraceRefinesAt (FullSsa.step runtime (program finish))
        (FullSsa.step runtime (program p)) (initial finish) (initial p) := by
    induction sequence with
    | initial => exact InfiniteTraceRefines.refl _ _
    | advance _ action _ previous =>
      cases action with
      | skip same => simpa only [same] using previous
      | @apply plan fi worker _ _ _ _ _ read _ accepted actual =>
        obtain ⟨candidate⟩ := Sroa.candidate_sound accepted
        obtain ⟨out⟩ := Sroa.apply_one_production read candidate actual
        obtain ⟨linked⟩ := link out
        exact infinite_refines_trans (sroa_app_infinite linked) previous
  exact along executed

theorem extracted_sroa_fullTraceRefines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa p facts plans visited wrappers = ok (count, q, updated, marked, more))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (link : ∀ {before after fi arity} (out : Sroa.AppliedOne before after fi arity),
      Nonempty (SroaRankedLink runtime (program before) (program after)
        (initial before) (initial after) out)) :
    FullTraceRefines runtime (program p) (program q) (initial p) (initial q) where
  finite := (Sroa.semantic_refinement runtime run program initial (fun out => by
    obtain ⟨lnk⟩ := link out; exact ⟨lnk.toApplicationLink⟩)).1
  infinite := sroa_infinite runtime run program initial link

theorem _root_.BeamcProofs.Opt.FullPassSound.ProductionOptStage.ofSroaFullTrace
    {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa p facts plans visited wrappers = ok (count, q, updated, marked, more))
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
          ∀ {before after fi arity} (out : Sroa.AppliedOne before after fi arity),
            Nonempty (SroaRankedLink runtime (program before) (program after)
              (initial before) (initial after) out)) :
    ProductionOptStage contract (program p) (program q) :=
  ProductionOptStage.ofSroa run program boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hP, hQ, link⟩ := links runtime valid linked call process validCall ht hs
      exact ⟨initial, hP, hQ, fun out => by obtain ⟨lnk⟩ := link out; exact ⟨lnk.toApplicationLink⟩⟩)
    (StageProgress.ofCoreLowering lowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hP, hQ, link⟩ := links runtime valid linked call process validCall ht hs
      rw [← hP, ← hQ]
      exact sroa_infinite runtime run program initial link))

end BeamcProofs.Opt.FullPassSound.ExtractedPassFullTrace
