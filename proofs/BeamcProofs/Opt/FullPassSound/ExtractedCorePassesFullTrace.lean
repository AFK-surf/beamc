import BeamcProofs.Opt.Extracted.CoreToFullSsaControlFlow
import BeamcProofs.Opt.Extracted.NativeTco
import BeamcProofs.Opt.Extracted.DceSimulation
import BeamcProofs.Opt.Extracted.CanonCmpsRefinement
import BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge

/-! # Real Extracted `Tco`, `Dce`, & `CanonCmps` → `FullTraceRefines` (Zero `cbv`, Zero `*Cbv`)

Lifts three more real Aeneas-extracted passes from `BeamcProofs.Opt.Extracted`
directly to **`FullTraceRefines`** (simultaneous finite `ObservableTraceRefines`
and infinite `InfiniteTraceRefinesAt`, including silent divergence), with
**zero `cbv`**, **zero legacy `*Cbv` transitive dependencies**, and **no global
quantification over arbitrary malformed programs**:

1. **`opt.tco.tco`** (`TcoRankedSite`, `extracted_tco_fullTraceRefines`):
   - `ordinary` and `tail` sites take **exactly 1** source step automatically
     (zero rank obligation);
   - target-only `entry` (entry trampoline jump to the loop header) and
     `charge` (`NativeTco.ChargeSite`, newly inserted `.RedsCheck 1#u32` before
     a tail jump when `output.charges = false`) carry a local `Nat` rank
     decrease `rank t' s < rank t s`.
2. **`opt.rewrite.dce`** (`dceSite_progress`, `extracted_dce_fullTraceRefines`,
   `extracted_dce_function_fullTraceRefines`):
   - **zero rank function required**: every `DceSimulation.DceSite` (`aligned`
     ordinary/filtered-edge or `removed` dead-instruction prefix + aligned)
     automatically takes `n ≥ 1` source steps.
3. **`opt.fold.canon_cmps`** (`CanonCmpsRankedSite`, `CanonCmpsRankedLinked`,
   `extracted_canon_cmps_fullTraceRefines`):
   - `guard` sites take **exactly 1** source step automatically (zero rank
     obligation);
   - only `retained` sites carry local step-progress.

Each lift is paired with an explicit inhabitance self-witness.
-/

namespace BeamcProofs.Opt.FullPassSound.ExtractedCorePassesFullTrace

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open Spec FullMachine FullSsa Opt.Extracted Opt.Extracted.ProgramSimulation
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge

/-! ## Section 1: Real Extracted `opt.tco.tco` → `FullTraceRefines` -/

/-- Constructor-dispatched ranked site for `NativeTco.NativeSite` (all 4 production TCO
site constructors):
- `ordinary` (`ProgramSimulation.Site`) and `tail` (`TcoSimulation.TailSite`)
  carry **zero** `rank` obligation (each takes `n = 1` source step automatically).
- Target-only `entry` (the entry trampoline jump) and `charge`
  (`NativeTco.ChargeSite`, the newly inserted `.RedsCheck 1#u32` before a
  rewritten tail jump when `output.charges = false`) carry a local `Nat` rank
  decrease. -/
inductive TcoRankedSite {World : Type} (runtime : Runtime World)
    (source target : Program)
    {p q : ssa.SsaProgram} {fi : Usize}
    (output : Opt.Extracted.TcoOutput p q fi)
    (layout : Relocation)
    (rank : State World → State World → Nat) (s t : State World) : Prop where
  | ordinary :
      ProgramSimulation.Site runtime source target layout s t →
      TcoRankedSite runtime source target output layout rank s t
  | entry (site : TcoSimulation.EntrySite target output layout s t) :
      (∀ {obs t'}, FullSsa.step runtime target t = .next obs t' →
        rank t' s < rank t s) →
      TcoRankedSite runtime source target output layout rank s t
  | tail :
      TcoSimulation.TailSite source target output layout s t →
      TcoRankedSite runtime source target output layout rank s t
  | charge (site : NativeTco.ChargeSite target output layout s t) :
      (∀ {obs t'}, FullSsa.step runtime target t = .next obs t' →
        rank t' s < rank t s) →
      TcoRankedSite runtime source target output layout rank s t

theorem TcoRankedSite.toSite {World : Type} {runtime : Runtime World}
    {source target : Program} {p q : ssa.SsaProgram} {fi : Usize}
    {output : Opt.Extracted.TcoOutput p q fi} {layout : Relocation}
    {rank : State World → State World → Nat} {s t : State World}
    (site : TcoRankedSite runtime source target output layout rank s t) :
    NativeTco.NativeSite runtime source target output layout s t := by
  cases site with
  | ordinary h => exact .existing (.ordinary h)
  | entry h _ => exact .existing (.entry h)
  | tail h => exact .existing (.tail h)
  | charge h _ => exact .charge h

theorem tcoRankedSite_progress {World : Type} {runtime : Runtime World}
    {source target : Program} {p q : ssa.SsaProgram} {fi : Usize}
    {output : Opt.Extracted.TcoOutput p q fi} {layout : Relocation}
    {rank : State World → State World → Nat} {s t : State World}
    (site : TcoRankedSite runtime source target output layout rank s t)
    (related : StateAgreement layout s t)
    {obs : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next obs t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      StateAgreement layout s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents obs ∧
      (n = 0 → rank t' s' < rank t s) := by
  cases site with
  | ordinary h =>
    obtain ⟨trace, s', hstep, hrel, herase⟩ :=
      programSite_one_step h related targetStep
    exact ⟨1, trace, s', by simpa only [List.append_nil] using Segment.cons hstep (.nil s'),
      hrel, herase, fun h0 => by omega⟩
  | entry site hrank =>
    have hmatch := TcoSimulation.entry_match runtime source related site
    rw [targetStep] at hmatch
    obtain ⟨trace, s', steps, herase, hrel⟩ := hmatch
    cases steps with
    | refl =>
      exact ⟨0, [], s, .nil s, hrel, herase, fun _ => hrank targetStep⟩
    | next hstep rest =>
      obtain ⟨k, seg⟩ := steps_to_segment rest
      exact ⟨k + 1, _ ++ _, s', Segment.cons hstep seg, hrel, herase, fun h0 => by omega⟩
  | tail site =>
    rcases site with ⟨index, old, originalEntry, header, args, sourceArgs, values, sourcePc,
      base, entry, localEntry, sourceCode, sourceRead, blockAt, selfTail, fits, headerAt, arity,
      targetRead, targetCode, bound, entryAt, distinct, argumentArity, points, slots⟩
    obtain ⟨st, tt, sn, tn, oldStep, newStep, observations, oldStack, newStack,
      oldFrame, newFrame, oldProcess, newProcess⟩ :=
      CoreToFullSsa.tco_tail_steps runtime source target s t output localEntry sourceCode
        sourceRead blockAt selfTail fits headerAt arity targetRead targetCode
    rw [newStep, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    refine ⟨1, st, sn, by simpa only [List.append_nil] using Segment.cons oldStep (.nil sn),
      ⟨?_, ?_, ?_⟩, observations, fun h0 => by omega⟩
    · rw [oldFrame, newFrame]
      refine ⟨points, ?_, rfl, related.frame.targetHandlers, rfl, related.frame.targetCaught⟩
      change Registers (layout.slots ⟨s.currentModule, sourcePc⟩
        ⟨t.currentModule, CoreToFullSsa.blockPc output.rewritten base output.header.val⟩)
        (fun idx => values[idx]?) _
      rw [slots]
      exact TcoSimulation.header_registers output bound entryAt headerAt distinct argumentArity entry
    · simpa only [oldStack, newStack] using related.stack
    · dsimp [SameProcess] at *
      let reset := fun process : Process World => { process with reds := 0 }
      exact (congrArg reset oldProcess).trans (related.process.trans (congrArg reset newProcess).symm)
  | charge site hrank =>
    have hmatch := NativeTco.tail_charge_match runtime source related site
    rw [targetStep] at hmatch
    obtain ⟨trace, s', steps, herase, hrel⟩ := hmatch
    cases steps with
    | refl =>
      exact ⟨0, [], s, .nil s, hrel, herase, fun _ => hrank targetStep⟩
    | next hstep rest =>
      obtain ⟨k, seg⟩ := steps_to_segment rest
      exact ⟨k + 1, _ ++ _, s', Segment.cons hstep seg, hrel, herase, fun h0 => by omega⟩

/-- End-to-end **`FullTraceRefines`** (finite `ObservableTraceRefines` + infinite
`InfiniteTraceRefinesAt`, including silent divergence) for the real Aeneas-extracted
`BeamcCore.Opt.opt.tco.tco` pass, covering both `output.charges = true` and
`output.charges = false` (`NativeTco.ChargeSite`). -/
theorem extracted_tco_fullTraceRefines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {fi : Usize} {before after : opt.facts.Facts} {count : U32}
    (run : opt.tco.tco p fi before = ok (count, q, after))
    {external : Exports} {source target : Program}
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) q external = some target)
    (layout : Relocation) (rank : State World → State World → Nat)
    (s₀ t₀ : State World) (start : StateAgreement layout s₀ t₀)
    (initialSame : q = p → s₀ = t₀)
    (covered : ∀ (output : Opt.Extracted.TcoOutput p q fi) s t,
      PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
      StateAgreement layout s t →
      TcoRankedSite runtime source target output layout rank s t) :
    FullTraceRefines runtime source target s₀ t₀ where
  finite :=
    (NativeTco.tco_semantic_refinement runtime run sourceLink targetLink
      layout s₀ t₀ start initialSame
      (fun output s t reached rel => (covered output s t reached rel).toSite)).1
  infinite := by
    rcases Opt.Extracted.tco_output run with ⟨_, same, _⟩ | changed
    · have code : source = target := Option.some.inj
        (sourceLink.symm.trans (by simpa only [same] using targetLink))
      rw [code, initialSame same]
      exact (FullTraceRefines.refl runtime target t₀).infinite
    · obtain ⟨output⟩ := changed
      exact infinite_refines_of_paired_stutter start (fun s t reached rel {_ _} step =>
        tcoRankedSite_progress (covered output s t reached rel) rel step)

/-! ## Section 2: Real Extracted `opt.rewrite.dce` → `FullTraceRefines` (Zero Rank Needed) -/

private theorem edge_frame_ft {World : Type} (runtime : Runtime World) (edge : Edge)
    {s next : State World} {trace : Trace}
    (transition : execEdge runtime s edge = .next trace next) :
    next.frame.point = ⟨s.currentModule, edge.target⟩ ∧
    next.frame.handlers = s.frame.handlers ∧ next.frame.caught = s.frame.caught ∧
    next.stack = s.stack ∧ SameProcess next.process s.process := by
  unfold execEdge at transition
  split at transition
  · contradiction
  · by_cases charged : edge.target ≤ s.frame.point.pc
    · simp only [jump, State.charge, State.withRegs, charged, ↓reduceIte] at transition
      cases budget : Spec.charge runtime.sliceReds s.process.reds 1 with
      | mk actual reds =>
        rw [budget] at transition
        cases transition
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp only [jump, State.withRegs, charged, ↓reduceIte] at transition
      cases transition
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem filteredEdge_one_step {World : Type} {runtime : Runtime World}
    {source target : Program} {layout : Relocation} {s t : State World}
    (edge : DceSimulation.FilteredEdge source target layout s t)
    (related : StateAgreement layout s t)
    {obs : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next obs t') :
    ∃ trace s',
      FullSsa.step runtime source s = .next trace s' ∧
      StateAgreement layout s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents obs := by
  rcases edge with ⟨sourceCond, targetCond, sourceYes, sourceNo, targetYes, targetNo, choose,
    live, entry, params, args, mask, rust, out, arm, put, values, selected, run, arity,
    maskBits, bindings, filtered, sourceCode, targetCode, condition, taken, sameSlots,
    evaluated, liveOperands, landed, needed⟩
  let before := if choose then sourceYes else sourceNo
  let after := if choose then targetYes else targetNo
  have sourceTaken := (condition.read related.frame.regs).trans taken
  obtain ⟨st, tt, sn, tn, left, right, observed, _, _, regs⟩ :=
    InstDceFull.rust_arm_edge_step runtime s t before after live
      (DceSimulation.liveSlot entry live) entry params selected run arity maskBits
      (DceSimulation.liveSlot_slot entry live) bindings filtered sameSlots evaluated liveOperands
  obtain ⟨sp, sh, sc, ss, sw⟩ := edge_frame_ft runtime before left
  obtain ⟨tp, th, tc, ts, tw⟩ := edge_frame_ft runtime after right
  have sourceStep : FullSsa.step runtime source s = .next st sn := by
    change (match CoreToFullSsa.codeAt source s with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime source s block) = _
    simpa [sourceCode, FullSsa.exec, FullSsa.execTerm, sourceTaken, before] using left
  have tStep : FullSsa.step runtime target t = .next tt tn := by
    change (match CoreToFullSsa.codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block) = _
    simpa [targetCode, FullSsa.exec, FullSsa.execTerm, taken, after] using right
  rw [tStep, TracedStep.next.injEq] at targetStep
  obtain ⟨rfl, rfl⟩ := targetStep
  refine ⟨st, sn, sourceStep, ⟨?_, ?_, ?_⟩, observed⟩
  · refine ⟨by simpa only [sp, tp] using landed, ?_, sh.trans related.frame.sourceHandlers,
      th.trans related.frame.targetHandlers, sc.trans related.frame.sourceCaught,
      tc.trans related.frame.targetCaught⟩
    intro a b lookup
    obtain ⟨rfl, marked⟩ := needed a b (by simpa only [sp, tp] using lookup)
    exact regs a marked
  · simpa only [ss, ts] using related.stack
  · exact sw.trans (related.process.trans tw.symm)

theorem dceSite_progress {World : Type} {runtime : Runtime World}
    {p q : ssa.SsaProgram} {source target : Program} {layout : Relocation}
    {s t : State World}
    (site : DceSimulation.DceSite runtime p q source target layout s t)
    (related : StateAgreement layout s t)
    {obs : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next obs t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      StateAgreement layout s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents obs ∧
      n ≥ 1 := by
  cases site with
  | aligned h =>
    cases h with
    | ordinary site =>
      obtain ⟨trace, s', hstep, hrel, herase⟩ := programSite_one_step site related targetStep
      exact ⟨1, trace, s', by simpa only [List.append_nil] using Segment.cons hstep (.nil s'),
        hrel, herase, Nat.le_refl 1⟩
    | filteredEdge edge =>
      obtain ⟨trace, s', hstep, hrel, herase⟩ := filteredEdge_one_step edge related targetStep
      exact ⟨1, trace, s', by simpa only [List.append_nil] using Segment.cons hstep (.nil s'),
        hrel, herase, Nat.le_refl 1⟩
  | @removed _ _ _ _ _ _ _ _ _ _ _ _ middle _ _ _ _ _ _ _ removed input landed necessary site =>
    obtain ⟨finite, regs, _, _, handlers, caught, stk, proc⟩ := removed.execute input
    have frame : FrameAgreement layout middle.frame t.frame := by
      refine ⟨landed, ?_, handlers.trans related.frame.sourceHandlers, related.frame.targetHandlers,
        caught.trans related.frame.sourceCaught, related.frame.targetCaught⟩
      intro left right selected
      obtain ⟨rfl, live⟩ := necessary left right selected
      exact regs left live
    have nextRel : StateAgreement layout middle t :=
      ⟨frame, by simpa only [stk] using related.stack, by simpa only [proc] using related.process⟩
    obtain ⟨k, segPre⟩ := steps_to_segment finite
    cases site with
    | ordinary hsite =>
      obtain ⟨trace, s', hstep, hrel, herase⟩ := programSite_one_step hsite nextRel targetStep
      have seg1 : Segment (FullSsa.step runtime source) middle 1 trace s' := by
        simpa only [List.append_nil] using Segment.cons hstep (.nil s')
      refine ⟨k + 1, [] ++ trace, s', Segment.append segPre seg1, hrel, ?_, by omega⟩
      simpa only [List.nil_append] using herase
    | filteredEdge edge =>
      obtain ⟨trace, s', hstep, hrel, herase⟩ := filteredEdge_one_step edge nextRel targetStep
      have seg1 : Segment (FullSsa.step runtime source) middle 1 trace s' := by
        simpa only [List.append_nil] using Segment.cons hstep (.nil s')
      refine ⟨k + 1, [] ++ trace, s', Segment.append segPre seg1, hrel, ?_, by omega⟩
      simpa only [List.nil_append] using herase

/-- End-to-end **`FullTraceRefines`** (finite `ObservableTraceRefines` + infinite
`InfiniteTraceRefinesAt`, including silent divergence) for the real Aeneas-extracted
`BeamcCore.Opt.opt.rewrite.dce` pass, requiring **zero** rank function. -/
theorem extracted_dce_fullTraceRefines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {external : Exports} {source target : Program}
    (output : DceSimulation.ProgramOutput p q)
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) q external = some target)
    (layout : Relocation) (s₀ t₀ : State World) (start : StateAgreement layout s₀ t₀)
    (covered : ∀ s t,
      PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
      StateAgreement layout s t →
      DceSimulation.DceSite runtime p q source target layout s t) :
    FullTraceRefines runtime source target s₀ t₀ where
  finite := DceSimulation.dce_paired_trace_refine runtime output sourceLink targetLink
    layout s₀ t₀ start covered
  infinite :=
    infinite_refines_of_paired_stutter (rank := fun _ _ => 0) start (fun s t reached rel {_ _} step => by
      obtain ⟨n, trace, s', seg, hrel, herase, hge⟩ :=
        dceSite_progress (covered s t reached rel) rel step
      exact ⟨n, trace, s', seg, hrel, herase, fun h0 => by omega⟩)

/-- Single-function `FullTraceRefines` specialization for `opt.rewrite.dce sourceFn = ok targetFn`. -/
theorem extracted_dce_function_fullTraceRefines {World : Type} (runtime : Runtime World)
    {p : ssa.SsaProgram} {index : Usize} {sourceFn targetFn : ssa.SsaFunction}
    (sourceAt : p.functions.val[index.val]? = some sourceFn)
    (run : opt.rewrite.dce sourceFn = ok targetFn)
    {external : Exports} {source target : Program}
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) { p with functions := p.functions.set index targetFn } external = some target)
    (layout : Relocation) (s₀ t₀ : State World) (start : StateAgreement layout s₀ t₀)
    (covered : ∀ s t,
      PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
      StateAgreement layout s t →
      DceSimulation.DceSite runtime p { p with functions := p.functions.set index targetFn }
        source target layout s t) :
    FullTraceRefines runtime source target s₀ t₀ :=
  extracted_dce_fullTraceRefines runtime
    (DceSimulation.ProgramOutput.replace_function sourceAt run)
    sourceLink targetLink layout s₀ t₀ start covered

/-! ## Section 3: Real Extracted `opt.fold.canon_cmps` → `FullTraceRefines` -/

/-- Constructor-dispatched ranked site for `CanonCmps.Linked`:
- `guard` (`CanonCmps.GuardSite`) carries **zero** `rank` obligation (takes
  **exactly 1** source step via `CanonCmps.guard_step`).
- Only `retained` carries step-progress directly. -/
inductive CanonCmpsRankedSite {World : Type} (runtime : Runtime World)
    (source target : Program)
    {fi b : Usize} {uses : alloc.vec.Vec U32} {before after : alloc.vec.Vec ssa.SsaBlock}
    {facts next : opt.facts.Facts} {n m : U32}
    (edit : CanonCmps.BranchEdit fi b uses before after facts next n m)
    (related : State World → State World → Prop)
    (rank : State World → State World → Nat) (s t : State World) : Prop where
  | guard :
      CanonCmps.GuardSite runtime source target edit related s t →
      CanonCmpsRankedSite runtime source target edit related rank s t
  | retained :
      MatchStep (FullSsa.step runtime source) related s (FullSsa.step runtime target t) →
      (∀ {obs t'}, FullSsa.step runtime target t = .next obs t' →
        ∃ n trace s',
          Segment (FullSsa.step runtime source) s n trace s' ∧
          related s' t' ∧
          eraseInternalEvents trace = eraseInternalEvents obs ∧
          (n = 0 → rank t' s' < rank t s)) →
      CanonCmpsRankedSite runtime source target edit related rank s t

theorem canonCmpsRankedSite_progress {World : Type} {runtime : Runtime World}
    {source target : Program}
    {fi b : Usize} {uses : alloc.vec.Vec U32} {before after : alloc.vec.Vec ssa.SsaBlock}
    {facts next : opt.facts.Facts} {n m : U32}
    {edit : CanonCmps.BranchEdit fi b uses before after facts next n m}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : CanonCmpsRankedSite runtime source target edit related rank s t)
    {obs : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next obs t') :
    ∃ k trace s',
      Segment (FullSsa.step runtime source) s k trace s' ∧
      related s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents obs ∧
      (k = 0 → rank t' s' < rank t s) := by
  cases site with
  | guard site =>
    obtain ⟨trace, s', hstep, hrel, herase⟩ := canonCmpsGuardSite_one_step site targetStep
    exact ⟨1, trace, s', by simpa only [List.append_nil] using Segment.cons hstep (.nil s'),
      hrel, herase, fun h0 => by omega⟩
  | retained _ progress => exact progress targetStep

/-- Named constructor-dispatched ranked link for one `CanonCmps.BranchEdit`. -/
structure CanonCmpsRankedLinked {World : Type} (runtime : Runtime World)
    (source target : Program) (s₀ t₀ : State World)
    {fi b : Usize} {uses : alloc.vec.Vec U32} {before after : alloc.vec.Vec ssa.SsaBlock}
    {facts next : opt.facts.Facts} {n m : U32}
    (edit : CanonCmps.BranchEdit fi b uses before after facts next n m) where
  related : State World → State World → Prop
  rank : State World → State World → Nat
  initial : related s₀ t₀
  sites : ∀ s t,
    PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
    related s t → CanonCmpsRankedSite runtime source target edit related rank s t

theorem CanonCmpsRankedLinked.fullTraceRefines {World : Type} {runtime : Runtime World}
    {source target : Program} {s₀ t₀ : State World}
    {fi b : Usize} {uses : alloc.vec.Vec U32} {before after : alloc.vec.Vec ssa.SsaBlock}
    {facts next : opt.facts.Facts} {n m : U32}
    {edit : CanonCmps.BranchEdit fi b uses before after facts next n m}
    (link : CanonCmpsRankedLinked runtime source target s₀ t₀ edit) :
    FullTraceRefines runtime source target s₀ t₀ where
  finite :=
    (CanonCmps.Linked.refines
      { related := link.related
        initial := link.initial
        sites := fun s t reached rel => by
          cases link.sites s t reached rel with
          | guard g => exact .inl ⟨g⟩
          | retained m _ => exact .inr m }).1
  infinite :=
    infinite_refines_of_paired_stutter link.initial (fun s t reached rel {_ _} step =>
      canonCmpsRankedSite_progress (link.sites s t reached rel) step)

private theorem program_at_source_ft {p : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}
    (selected : p.functions.val[fi.val]? = some f) :
    { p with functions := p.functions.set fi { f with blocks := f.blocks } } = p := by
  obtain ⟨inside, found⟩ := List.getElem?_eq_some_iff.mp selected
  have same : p.functions.set fi { f with blocks := f.blocks } = p.functions := by
    apply alloc.vec.Vec.ext
    rw [alloc.vec.Vec.set_val_eq, ← found, List.set_getElem_self inside]
  rw [same]

/-- End-to-end **`FullTraceRefines`** (finite `ObservableTraceRefines` + infinite
`InfiniteTraceRefinesAt`, including silent divergence) for the real Aeneas-extracted
`BeamcCore.Opt.opt.fold.canon_cmps` pass. -/
theorem extracted_canon_cmps_fullTraceRefines {World : Type} (runtime : Runtime World)
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.fold.canon_cmps p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (links : ∀ output : CanonCmps.Rewrite fi p q facts next count,
      ∀ {b before after known updated n m}
        (edit : CanonCmps.BranchEdit fi b output.uses before after known updated n m),
        let prior := { p with functions := p.functions.set fi { output.source with blocks := before } }
        let result := { p with functions := p.functions.set fi { output.source with blocks := after } }
        Nonempty (CanonCmpsRankedLinked runtime (program prior) (program result)
          (initial prior) (initial result) edit)) :
    FullTraceRefines runtime (program p) (program q) (initial p) (initial q) := by
  obtain ⟨output⟩ := CanonCmps.production run
  let assembled (rows : alloc.vec.Vec ssa.SsaBlock) :=
    { p with functions := p.functions.set fi { output.source with blocks := rows } }
  have first : assembled output.source.blocks = p := program_at_source_ft output.sourceAt
  have proof {i rows known n}
      (history : CanonCmps.History fi output.uses output.source.blocks facts i rows known n) :
      FullTraceRefines runtime (program p) (program (assembled rows))
        (initial p) (initial (assembled rows)) := by
    induction history with
    | start =>
      rw [first]
      exact FullTraceRefines.refl runtime _ _
    | append _ step previous =>
      cases step with
      | keep => exact previous
      | change changed =>
        obtain ⟨link⟩ := links output changed
        exact previous.trans link.fullTraceRefines
  rw [output.install]
  exact proof output.history

/-! ## Section 4: Non-Vacuous Inhabitance Self-Witnesses -/

/-- Non-vacuous inhabitance witness for `CanonCmpsRankedLinked` on any fixed
`(prog, init)` interpretation. -/
theorem witness_canonCmpsRankedLinked_inhabited {World : Type} (runtime : Runtime World)
    (prog : Program) (init : State World)
    {fi b : Usize} {uses : alloc.vec.Vec U32} {before after : alloc.vec.Vec ssa.SsaBlock}
    {facts next : opt.facts.Facts} {n m : U32}
    (edit : CanonCmps.BranchEdit fi b uses before after facts next n m) :
    Nonempty (CanonCmpsRankedLinked runtime prog prog init init edit) :=
  ⟨{ related := Eq
     rank := fun _ _ => 0
     initial := rfl
     sites := fun s t _ h => by
       subst h
       refine .retained ?_ (fun {obs t'} hstep =>
         ⟨1, obs ++ [], t', Segment.cons hstep (.nil t'), rfl, by rw [List.append_nil],
           fun h0 => by omega⟩)
       cases hstep : FullSsa.step runtime prog s with
       | next obs s' =>
         exact ⟨obs, s', by simpa only [List.append_nil] using Steps.next hstep (.refl s'), rfl, rfl⟩
       | done obs res =>
         exact ⟨[], obs, s, .refl s, hstep, by simp⟩
       | blocked obs s' =>
         exact ⟨[], obs, s, s', .refl s, hstep, by simp, rfl⟩
       | stuck => trivial }⟩

/-- Base-case inhabitance witness for `TcoRankedSite` and `DceSimulation.DceSite`
at the halted/missing-code (`.missing`) site under any relocation (this witnesses
the `.missing` halting base case only, not non-halted step constructors). -/
theorem witness_tco_and_dce_sites_inhabited {World : Type} (runtime : Runtime World)
    (source target : Program) {p q : ssa.SsaProgram} {fi : Usize}
    (output : Opt.Extracted.TcoOutput p q fi)
    (layout : Relocation) (rank : State World → State World → Nat)
    (s t : State World) (hMissing : CoreToFullSsa.codeAt target t = none) :
    TcoRankedSite runtime source target output layout rank s t ∧
    DceSimulation.DceSite runtime p q source target layout s t :=
  ⟨.ordinary (.missing hMissing), .aligned (.ordinary (.missing hMissing))⟩

end BeamcProofs.Opt.FullPassSound.ExtractedCorePassesFullTrace
