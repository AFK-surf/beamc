import BeamcProofs.Opt.Extracted.EscapeRefinement
import BeamcProofs.Opt.Extracted.SroaPhisRefinement
import BeamcProofs.Opt.Extracted.BsmRefinement
import BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge

/-! # Real Extracted `Escape`, `SroaPhis`, & `Bsm` → `FullTraceRefines` (Zero `cbv`, Zero `*Cbv`)

Lifts three more real Aeneas-extracted passes from `BeamcProofs.Opt.Extracted`
directly to **`FullTraceRefines`** (simultaneous finite `ObservableTraceRefines`
and infinite `InfiniteTraceRefinesAt`, including silent divergence), with
**zero `cbv`**, **zero legacy `*Cbv` transitive dependencies**, and **no global
quantification over arbitrary malformed programs**:

1. **`opt.escape.*`** (`EscapeFlags`: `apply`, `apply_with_live`, `sanitize_flags`,
   `sanitize_function_flags`):
   - **unconditional `FullTraceRefines`** (zero rank, zero site hypotheses):
     `EscapeFlags.program_projection` proves `CoreToFullSsa.program p external =
     CoreToFullSsa.program q external`, so `source = target` directly.
2. **`opt.sroa.sroa_phis`** (`SroaPhisRankedSite`, `SroaPhisRankedLinked`,
   `extracted_sroa_phis_fullTraceRefines`):
   - covers all 3 production constructors (`edge`, `projection`, `retained`);
   - `edge` (`PhiEdge`) takes **exactly 1** source step automatically (zero rank);
   - `projection` (`RemovedRead`) takes **`≥ 1`** source steps automatically
     (zero rank);
   - only `retained` carries local step-progress.
3. **`opt.bsm.hoist_starts`** (`BsmRankedSite`, `BsmRankedLinked`,
   `extracted_bsm_hoist_starts_fullTraceRefines`):
   - covers all 4 production constructors (`inserted`, `failed`, `removed`, `retained`);
   - `failed` and `removed` take **`≥ 1`** source steps automatically (zero rank);
   - target-only `inserted` (`InsertedAt`, hoisted `bsStartMatch`) carries a local
     `Nat` rank decrease `rank t' s < rank t s`;
   - `retained` carries local step-progress.
-/

namespace BeamcProofs.Opt.FullPassSound.ExtractedEscapeSroaBsmFullTrace

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open Spec FullMachine FullSsa Opt.Extracted Opt.Extracted.ProgramSimulation
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge

/-! ## Section 1: Real Extracted `opt.escape.*` → Unconditional `FullTraceRefines` -/

/-- Any `EscapeFlags.ProgramRows SameOperands` preserves `CoreToFullSsa.program`
identically, yielding unconditional **`FullTraceRefines`** (both finite traces
and infinite runs, zero rank, zero site hypotheses). -/
theorem extracted_escape_program_rows_fullTraceRefines {p q : ssa.SsaProgram}
    (rows : EscapeFlags.ProgramRows EscapeFlags.SameOperands p q)
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program q external = some target)
    {World : Type} (runtime : Runtime World) (initial : State World) :
    FullTraceRefines runtime source target initial initial := by
  rw [EscapeFlags.program_projection rows external, after] at before
  cases Option.some.inj before
  exact FullTraceRefines.refl runtime source initial

theorem extracted_escape_apply_with_live_fullTraceRefines
    {p q : ssa.SsaProgram} {fx : opt.facts.Facts}
    {hints : Slice witness.EscapeWitness} {claims : Slice witness.NoEscapeParam}
    {live : Slice Bool} {stats : opt.escape.EscapeStats}
    (run : opt.escape.apply_with_live p fx hints claims live = ok (stats, q))
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program q external = some target)
    {World : Type} (runtime : Runtime World) (initial : State World) :
    FullTraceRefines runtime source target initial initial :=
  extracted_escape_program_rows_fullTraceRefines (EscapeFlags.apply_with_live_rows run).1
    before after runtime initial

theorem extracted_escape_apply_fullTraceRefines
    {p q : ssa.SsaProgram} {fx : opt.facts.Facts}
    {hints : Slice witness.EscapeWitness} {claims : Slice witness.NoEscapeParam}
    {stats : opt.escape.EscapeStats}
    (run : opt.escape.apply p fx hints claims = ok (stats, q))
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program q external = some target)
    {World : Type} (runtime : Runtime World) (initial : State World) :
    FullTraceRefines runtime source target initial initial :=
  extracted_escape_program_rows_fullTraceRefines (EscapeFlags.apply_rows run).1
    before after runtime initial

theorem extracted_escape_sanitize_flags_fullTraceRefines
    {p q : ssa.SsaProgram} {fx : opt.facts.Facts}
    {claims : Slice witness.NoEscapeParam} {count : U32}
    (run : opt.escape.sanitize_flags p fx claims = ok (count, q))
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program q external = some target)
    {World : Type} (runtime : Runtime World) (initial : State World) :
    FullTraceRefines runtime source target initial initial :=
  extracted_escape_program_rows_fullTraceRefines
    ((EscapeFlags.sanitize_flags_rows run).1.weaken (fun _ _ h => h.1))
    before after runtime initial

theorem extracted_escape_sanitize_function_flags_fullTraceRefines
    {p : ssa.SsaProgram} {f out : ssa.SsaFunction}
    {fi : Usize} {fx : opt.facts.Facts} {index : EscapeFlags.ClaimIndex}
    {live : Slice Bool} {count : U32}
    (found : p.functions.val[fi.val]? = some f)
    (run : opt.escape.sanitize_function_flags f fi fx index live = ok (count, out))
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program { p with functions := p.functions.set fi out } external = some target)
    {World : Type} (runtime : Runtime World) (initial : State World) :
    FullTraceRefines runtime source target initial initial := by
  obtain ⟨_, _, rows, _⟩ := EscapeFlags.sanitize_function_rows run
  apply extracted_escape_program_rows_fullTraceRefines _ before after runtime initial
  refine ⟨rfl, ?_⟩
  rw [alloc.vec.Vec.set_val_eq]
  exact EscapeFlags.edit_list
    (EscapeFlags.FunctionRows.refl (r := EscapeFlags.SameOperands) (fun _ => rfl))
    found (rows.weaken (fun _ _ h => h.1))

/-! ## Section 2: Real Extracted `opt.sroa.sroa_phis` → `FullTraceRefines` -/

/-- Constructor-dispatched ranked site for `SroaPhis.Site` (all 3 production
constructors):
- `edge` (`SroaPhis.PhiEdge`) takes `n = 1` source step (zero rank).
- `projection` (`SroaPhis.RemovedRead`) takes `n ≥ 1` source steps (zero rank).
- `retained` carries local step-progress. -/
inductive SroaPhisRankedSite {World : Type} (runtime : Runtime World)
    (source target : Program)
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    (edit : SroaPhis.Round fi p q facts next)
    (related : State World → State World → Prop)
    (rank : State World → State World → Nat) (s t : State World) : Prop where
  | edge :
      SroaPhis.PhiEdge runtime source target edit related s t →
      SroaPhisRankedSite runtime source target edit related rank s t
  | projection :
      SroaPhis.RemovedRead runtime source target edit related s t →
      SroaPhisRankedSite runtime source target edit related rank s t
  | retained :
      MatchStep (FullSsa.step runtime source) related s (FullSsa.step runtime target t) →
      (∀ {obs t'}, FullSsa.step runtime target t = .next obs t' →
        ∃ n trace s',
          Segment (FullSsa.step runtime source) s n trace s' ∧
          related s' t' ∧
          eraseRuntimeEvents trace = eraseRuntimeEvents obs ∧
          (n = 0 → rank t' s' < rank t s)) →
      SroaPhisRankedSite runtime source target edit related rank s t

private theorem erase_charge_ft (slice reds cost : Nat) :
    eraseRuntimeEvents (Spec.charge slice reds cost).1 = [] := by
  unfold Spec.charge
  split <;> simp [Spec.yieldTrace, eraseRuntimeEvents]

private theorem erase_chargePath_ft (slice reds : Nat) (costs : List Nat) :
    eraseRuntimeEvents (LiftCfgSimulation.chargePath slice reds costs).1 = [] := by
  induction costs generalizing reds with
  | nil => rfl
  | cons c rest ih =>
    simp [LiftCfgSimulation.chargePath, eraseRuntimeEvents_append, erase_charge_ft, ih]

private theorem condBr_edge_step_ft {World : Type} (runtime : Runtime World) (prog : Program)
    (s : State World) {cond : Operand} {yes no : Edge} {choose : Bool}
    {bindings : List (Nat × FullVal)}
    (code : CoreToFullSsa.codeAt prog s = some (.control (.condBr cond yes no)))
    (choice : cond.read s.frame.regs = some (.bool choose))
    (read : InstDceFull.readArguments s.frame.regs (if choose then yes else no).arguments = some bindings) :
    let edge := if choose then yes else no
    let cost := if edge.target ≤ s.frame.point.pc then 1 else 0
    FullSsa.step runtime prog s =
      .next (Spec.charge runtime.sliceReds s.process.reds cost).1 (Unbox.edgeState runtime s edge bindings) := by
  dsimp only
  change (match CoreToFullSsa.codeAt prog s with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime prog s b) = _
  rw [code]
  unfold InstDceFull.readArguments at read
  simp only [FullSsa.exec, FullSsa.execTerm, choice, execEdge, read]
  by_cases hback : (if choose then yes else no).target ≤ s.frame.point.pc
  · simp [jump, State.charge, State.withRegs, State.atPc, Unbox.edgeState,
      InstDceFull.writeArguments, hback]
  · simp [jump, State.withRegs, State.atPc, Unbox.edgeState,
      InstDceFull.writeArguments, hback, Spec.charge]

theorem sroaPhisRankedSite_progress {World : Type} {runtime : Runtime World}
    {source target : Program}
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    {edit : SroaPhis.Round fi p q facts next}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : SroaPhisRankedSite runtime source target edit related rank s t)
    {obs : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next obs t') :
    ∃ k trace s',
      Segment (FullSsa.step runtime source) s k trace s' ∧
      related s' t' ∧
      eraseRuntimeEvents trace = eraseRuntimeEvents obs ∧
      (k = 0 → rank t' s' < rank t s) := by
  cases site with
  | edge site =>
    have sStep := condBr_edge_step_ft runtime source s site.sourceCode site.sourceChoice
      site.sourceRead
    have tStep := condBr_edge_step_ft runtime target t site.targetCode site.targetChoice
      site.targetRead
    rw [tStep, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    have hLand := site.landed (fun i phi value found selected => by
      apply site.bindings.scalar_read _ ?_ selected
      rw [site.scalarSlots, List.getElem?_map, found]
      rfl)
    refine ⟨1, _, _, by simpa only [List.append_nil] using Segment.cons sStep (.nil _),
      hLand, ?_, fun h0 => by omega⟩
    simp [erase_charge_ft]
  | projection site =>
    have code : CoreToFullSsa.codeAt source s =
        some (.prim ⟨.tupleGet site.index.val, [CoreToFullSsa.operand site.placement.entry edit.tuple],
          [CoreToFullSsa.slot site.placement.entry site.dst], none⟩) := site.placement.projection
    have projected := Sroa.projection_step (runtime := runtime) (t := t)
      code site.original site.selectedValue site.forwarded
    have hcont := site.continuation
    rw [targetStep] at hcont
    obtain ⟨actual, s', rest, herase, hrel⟩ := hcont
    obtain ⟨k, seg⟩ := steps_to_segment rest
    exact ⟨k + 1, [] ++ actual, s', Segment.cons projected.1 seg, hrel,
      by simpa only [List.nil_append] using herase, fun h0 => by omega⟩
  | retained _ progress => exact progress targetStep

/-- Named constructor-dispatched ranked link for one `SroaPhis.Round`. -/
structure SroaPhisRankedLinked {World : Type} (runtime : Runtime World)
    (source target : Program) (s₀ t₀ : State World)
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    (edit : SroaPhis.Round fi p q facts next) where
  external : Exports
  sourceProjection : CoreToFullSsa.program p external = some source
  targetProjection : CoreToFullSsa.program q external = some target
  related : State World → State World → Prop
  rank : State World → State World → Nat
  start : related s₀ t₀
  sites : ∀ s t,
    PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
    related s t → SroaPhisRankedSite runtime source target edit related rank s t

theorem SroaPhisRankedLinked.fullTraceRefines {World : Type} {runtime : Runtime World}
    {source target : Program} {s₀ t₀ : State World}
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    {edit : SroaPhis.Round fi p q facts next}
    (link : SroaPhisRankedLinked runtime source target s₀ t₀ edit) :
    FullTraceRefines runtime source target s₀ t₀ where
  finite :=
    (SroaPhis.Linked.refines
      { external := link.external
        sourceProjection := link.sourceProjection
        targetProjection := link.targetProjection
        related := link.related
        start := link.start
        sites := fun s t reached rel => by
          cases link.sites s t reached rel with
          | edge e => exact .edge e
          | projection p => exact .projection p
          | retained m _ => exact .retained m }).1
  infinite :=
    infinite_refines_of_paired_stutter link.start (fun s t reached rel {_ _} step =>
      sroaPhisRankedSite_progress (link.sites s t reached rel) step)

/-- End-to-end **`FullTraceRefines`** (finite + infinite traces) for the real
Aeneas-extracted `BeamcCore.Opt.opt.sroa.sroa_phis` pass. -/
theorem extracted_sroa_phis_fullTraceRefines {World : Type} (runtime : Runtime World)
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.sroa.sroa_phis p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (links : ∀ {before after : ssa.SsaProgram} {known updated : opt.facts.Facts}
      (edit : SroaPhis.Round fi before after known updated),
      Nonempty (SroaPhisRankedLinked runtime (program before) (program after)
        (initial before) (initial after) edit)) :
    FullTraceRefines runtime (program p) (program q) (initial p) (initial q) := by
  have history := SroaPhis.production run
  clear run
  induction history with
  | start => exact FullTraceRefines.refl runtime _ _
  | append _ edit _ prior =>
    obtain ⟨link⟩ := links edit
    exact prior.trans link.fullTraceRefines

/-! ## Section 3: Real Extracted `opt.bsm.hoist_starts` → `FullTraceRefines` -/

/-- Constructor-dispatched ranked site for `Bsm.Site` (all 4 production
constructors):
- `failed` and `removed` take `n ≥ 1` source steps automatically (zero rank).
- Target-only `inserted` (`Bsm.InsertedAt`) carries a local `Nat` rank decrease.
- `retained` carries local step-progress. -/
inductive BsmRankedSite {World : Type} (runtime : Runtime World)
    (source target : Program)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Bsm.Hoist before after facts next fi h)
    (related : State World → State World → Prop)
    (rank : State World → State World → Nat) (s t : State World) : Prop where
  | inserted {input address process} (row : Bsm.InsertedAt target t edit) :
      row.start.input.read t.frame.regs = some input →
      Bsm.Started t.process input address process →
      related s (Bsm.startState t row.start.dstSlot address process) →
      (∀ {obs t'}, FullSsa.step runtime target t = .next obs t' →
        rank t' s < rank t s) →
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
      (∀ {obs t'}, FullSsa.step runtime target t = .next obs t' →
        ∃ n trace s',
          Segment (FullSsa.step runtime source) s n trace s' ∧
          related s' t' ∧
          eraseRuntimeEvents trace = eraseRuntimeEvents obs ∧
          (n = 0 → rank t' s' < rank t s)) →
      BsmRankedSite runtime source target edit related rank s t

theorem BsmRankedSite.toSite {World : Type} {runtime : Runtime World}
    {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Bsm.Hoist before after facts next fi h}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : BsmRankedSite runtime source target edit related rank s t) :
    Bsm.Site runtime source target edit related s t := by
  cases site with
  | inserted row read started cont _ => exact .inserted row read started cont
  | failed old row seg sRead tRead rej heap cont =>
    exact .failed old row seg sRead tRead rej heap cont
  | removed row read started cont => exact .removed row read started cont
  | retained m _ => exact .retained m

theorem bsmRankedSite_progress {World : Type} {runtime : Runtime World}
    {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Bsm.Hoist before after facts next fi h}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : BsmRankedSite runtime source target edit related rank s t)
    {obs : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next obs t') :
    ∃ k trace s',
      Segment (FullSsa.step runtime source) s k trace s' ∧
      related s' t' ∧
      eraseRuntimeEvents trace = eraseRuntimeEvents obs ∧
      (k = 0 → rank t' s' < rank t s) := by
  cases site with
  | inserted row read started cont hrank =>
    have hstep := Bsm.start_success (runtime := runtime) row.start.code read started
    rw [hstep, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    exact ⟨0, [], s, .nil s, cont, rfl, fun _ => hrank hstep⟩
  | failed old row prefixRun sRead tRead rejects sameHeap cont =>
    have sFail := Bsm.start_failure (runtime := runtime) old.code sRead (Bsm.rejects_start rejects)
    have tFail := Bsm.start_failure (runtime := runtime) row.start.code tRead
      (Bsm.rejects_start (rejects.same_heap sameHeap))
    rw [tFail.1, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    have hPre := prefixRun.execution
    obtain ⟨k, segPre⟩ := steps_to_segment hPre.1
    have segAll : Segment (FullSsa.step runtime source) s (k + 1) _ _ :=
      Segment.append segPre (Segment.cons sFail.1 (.nil _))
    refine ⟨k + 1, _, _, segAll, cont, ?_, fun h0 => by omega⟩
    simp [eraseRuntimeEvents_append, erase_chargePath_ft, erase_charge_ft]
  | removed row read started cont =>
    have hfirst := Bsm.start_success (runtime := runtime) row.code read started
    rw [targetStep] at cont
    obtain ⟨actual, s', rest, herase, hrel⟩ := cont
    obtain ⟨k, seg⟩ := steps_to_segment rest
    exact ⟨k + 1, [] ++ actual, s', Segment.cons hfirst seg, hrel,
      by simpa only [List.nil_append] using herase, fun h0 => by omega⟩
  | retained _ progress => exact progress targetStep

/-- Named constructor-dispatched ranked link for one `Bsm.Hoist` edit. -/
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
  sites : ∀ s t,
    PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
    related s t → BsmRankedSite runtime source target edit related rank s t

theorem BsmRankedLinked.fullTraceRefines {World : Type} {runtime : Runtime World}
    {source target : Program} {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Bsm.Hoist before after facts next fi h}
    (link : BsmRankedLinked runtime source target s₀ t₀ edit) :
    FullTraceRefines runtime source target s₀ t₀ where
  finite :=
    (Bsm.Linked.refines
      { sourceCore := link.sourceCore
        targetCore := link.targetCore
        sourceFunction := link.sourceFunction
        targetFunction := link.targetFunction
        external := link.external
        sourceProjection := link.sourceProjection
        targetProjection := link.targetProjection
        related := link.related
        entry := link.entry
        sites := fun s t reached rel => (link.sites s t reached rel).toSite }).1
  infinite :=
    infinite_refines_of_paired_stutter link.entry (fun s t reached rel {_ _} step =>
      bsmRankedSite_progress (link.sites s t reached rel) step)

/-- End-to-end **`FullTraceRefines`** (finite + infinite traces) for the real
Aeneas-extracted `BeamcCore.Opt.opt.bsm.hoist_starts` pass. -/
theorem extracted_bsm_hoist_starts_fullTraceRefines {World : Type} (runtime : Runtime World)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi : Usize} {n : U32}
    (run : opt.bsm.hoist_starts before facts fi = ok (n, after, next))
    (program : ssa.SsaFunction → Program) (entry : ssa.SsaFunction → State World)
    (link : ∀ {f g fx gx h} (edit : Bsm.Hoist f g fx gx fi h),
      Nonempty (BsmRankedLinked runtime (program f) (program g) (entry f) (entry g) edit)) :
    FullTraceRefines runtime (program before) (program after) (entry before) (entry after) := by
  unfold opt.bsm.hoist_starts at run
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, pass, run⟩ := (Ssa.bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  unfold opt.bsm.hoist_starts_loop at pass
  refine loop_partial _ (fun (f, _, _, _) =>
      FullTraceRefines runtime (program before) (program f) (entry before) (entry f))
    (fun (id, modAtom, funAtom, arity, conv, pt, rt, blocks, vt, _, _) =>
      let f : ssa.SsaFunction := ⟨id, modAtom, funAtom, arity, conv, pt, rt, blocks, vt⟩
      FullTraceRefines runtime (program before) (program f) (entry before) (entry f))
    ?_ _ (FullTraceRefines.refl runtime _ _) _ pass
  rintro ⟨f, fx, n, h⟩ prior
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _⟩ stop
    simp only [opt.bsm.hoist_starts_loop.body] at stop
    split at stop
    · simp [Ssa.bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact prior
  · rintro ⟨g, gx, count, j⟩ step
    simp only [opt.bsm.hoist_starts_loop.body] at step
    split at step
    · obtain ⟨⟨changed, _, _⟩, edit, step⟩ := (Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      rcases Bsm.hoist_one edit with ⟨_, rfl, _⟩ | ⟨_, ⟨out⟩⟩
      · exact prior
      · obtain ⟨linked⟩ := link out
        exact prior.trans linked.fullTraceRefines
    · cases Result.ok_injective step

/-! ## Section 4: Inhabitance Self-Witnesses -/

private theorem eq_matchStep_esb {World : Type} (runtime : Runtime World) (prog : Program)
    (s : State World) :
    MatchStep (FullSsa.step runtime prog) Eq s (FullSsa.step runtime prog s) := by
  cases hstep : FullSsa.step runtime prog s with
  | next obs s' =>
    exact ⟨obs, s', by simpa only [List.append_nil] using Steps.next hstep (.refl s'), rfl, rfl⟩
  | done obs res =>
    exact ⟨[], obs, s, .refl s, hstep, by simp⟩
  | blocked obs s' =>
    exact ⟨[], obs, s, s', .refl s, hstep, by simp, rfl⟩
  | stuck => trivial

private theorem eq_progress_esb {World : Type} (runtime : Runtime World) (prog : Program)
    (s : State World) {obs : Trace} {t' : State World}
    (hstep : FullSsa.step runtime prog s = .next obs t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime prog) s n trace s' ∧
      s' = t' ∧ eraseRuntimeEvents trace = eraseRuntimeEvents obs ∧
      (n = 0 → (0 : Nat) < 0) :=
  ⟨1, obs ++ [], t', Segment.cons hstep (.nil t'), rfl, by rw [List.append_nil],
    fun h0 => by omega⟩

/-- Inhabitance witness for `SroaPhisRankedLinked` on any common projected
`(prog, init)` pair via the `.retained` constructor. -/
theorem witness_sroaPhisRankedLinked_inhabited {World : Type} (runtime : Runtime World)
    (prog : Program) (init : State World) (external : Exports)
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    (edit : SroaPhis.Round fi p q facts next)
    (hp : CoreToFullSsa.program p external = some prog)
    (hq : CoreToFullSsa.program q external = some prog) :
    Nonempty (SroaPhisRankedLinked runtime prog prog init init edit) :=
  ⟨{ external := external
     sourceProjection := hp
     targetProjection := hq
     related := Eq
     rank := fun _ _ => 0
     start := rfl
     sites := fun s t _ h => by
       subst h
       exact .retained (eq_matchStep_esb runtime prog s) (eq_progress_esb runtime prog s) }⟩

/-- Inhabitance witness for `BsmRankedLinked` on any common projected
`(prog, init)` pair via the `.retained` constructor. -/
theorem witness_bsmRankedLinked_inhabited {World : Type} (runtime : Runtime World)
    (prog : Program) (init : State World) (external : Exports)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Bsm.Hoist before after facts next fi h)
    (sourceCore targetCore : ssa.SsaProgram)
    (hsf : sourceCore.functions.val[fi.val]? = some before)
    (htf : targetCore.functions.val[fi.val]? = some after)
    (hp : CoreToFullSsa.program sourceCore external = some prog)
    (hq : CoreToFullSsa.program targetCore external = some prog) :
    Nonempty (BsmRankedLinked runtime prog prog init init edit) :=
  ⟨{ sourceCore := sourceCore
     targetCore := targetCore
     sourceFunction := hsf
     targetFunction := htf
     external := external
     sourceProjection := hp
     targetProjection := hq
     related := Eq
     rank := fun _ _ => 0
     entry := rfl
     sites := fun s t _ h => by
       subst h
       exact .retained (eq_matchStep_esb runtime prog s) (eq_progress_esb runtime prog s) }⟩

end BeamcProofs.Opt.FullPassSound.ExtractedEscapeSroaBsmFullTrace
