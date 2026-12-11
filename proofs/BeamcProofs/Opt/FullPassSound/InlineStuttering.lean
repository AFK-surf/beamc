import BeamcProofs.Opt.FullPassSound.Inline
import BeamcProofs.Opt.FullPassSound.Stuttering

/-! # General Symbolic `StutteringSimulation` & `InfiniteRun` Soundness for Function Inlining

Extends `FullPassSound/Inline.lean` (`canCopyPrimitive_eval`) with a universal
`StutteringSimulation` framework (`InlinePlan`) proving BOTH finite
`ObservableTraceRefines` AND infinite `InfiniteRun` / `VisiblePrefix`
preservation (including silent divergence inside an inlined callee or caller
loop) — with **zero `cbv`**.

## Key Results
1. **`InlinePlan` (`InlinePlan.stutteringSimulation` → `observableTraceRefines`
   + `infiniteRun_refines`)**:
   - Mode-indexed relation (`outside` / `inlined`) with bounded local `stepRank`
     for finite silent setup/teardown steps:
     - `outside`: caller outside the inlined region steps in lockstep with
       `source`, or enters the inlined body (`source` takes the `callDirect`
       step pushing a continuation frame and entering the callee, while `target`
       enters the inlined body directly in the caller's frame with renamed
       registers and relocated PCs).
     - `inlined`: inside the inlined callee body, `target` steps in the caller's
       frame while `source` steps in the callee's frame with the caller frame on
       `s.stack`; on the callee's `ret`, `source` pops the caller frame and
       writes `dst` while `target` writes `dst` directly and resumes `outside`
       (eliminating frame push/pop!).
2. **Zero-`cbv` non-vacuity witness (`inlineExamplePlan`)**:
   - Instantiates `InlinePlan` on a concrete caller+callee `FullSsa` program
     pair (`inlineExampleSource` with `callDirect 2 [.param 1] (.keep 1); ret (.param 2)`
     calling callee `add r0 1 → r1; ret r1` at PC 2..3 vs `inlineExampleTarget`
     which inlines the callee directly into PC 0..1 with zero `callDirect` /
     frame push/pop), proving both finite `ObservableTraceRefines` and
     `InfiniteRun` / `VisiblePrefix` for arbitrary `World`, `Runtime World`,
     and all `FullVal` inputs.
-/

namespace BeamcProofs.Opt.FullPassSound.InlineStuttering

open Spec FullMachine FullSsa

/-- Mode tag for `InlinePlan`:
- `outside` (tier 0): caller executing outside the inlined callee body.
- `inlined` (tier 1): caller executing the inlined callee body while `source`
  executes inside the callee frame with the caller continuation on `s.stack`. -/
inductive InlineMode where
  | outside
  | inlined
  deriving DecidableEq, Repr

/-- General structural contract for function inlining on arbitrary
`(source target : FullSsa.Program)` and `Runtime World`. -/
structure InlinePlan {World : Type} (runtime : Runtime World)
    (source target : Program) where
  rel : InlineMode → State World → State World → Prop
  stepRank : State World → State World → Nat
  stepBound : Nat
  stepRank_le : ∀ {m t s}, rel m t s → stepRank t s ≤ stepBound
  /-- Disjointness between `outside` and `inlined` states (e.g. disjoint PCs). -/
  disjoint : ∀ {t s}, rel .inlined t s → ¬rel .outside t s
  /-- Continuing step from `outside`:
  - Normal caller step (`1 ≤ n`, staying in `outside`), OR
  - Call-site entry (`source` executes `callDirect` + optional first callee step
    via `Segment` of length `≥ 1`, or `n = 0` setup step with `stepRank`
    decreasing, transitioning into `inlined` or staying in `outside`). -/
  outside_step : ∀ {t s out t'}, rel .outside t s →
    FullSsa.step runtime target t = .next out t' →
    ∃ n tr s', Segment (FullSsa.step runtime source) s n tr s' ∧
      eraseRuntimeEvents tr = eraseRuntimeEvents out ∧
      ((1 ≤ n ∧ (rel .outside t' s' ∨ rel .inlined t' s')) ∨
       (n = 0 ∧ rel .outside t' s' ∧ stepRank t' s' < stepRank t s))
  outside_done : ∀ {t s out final}, rel .outside t s →
    FullSsa.step runtime target t = .done out final →
    ∃ n tr last s', Segment (FullSsa.step runtime source) s n tr s' ∧
      FullSsa.step runtime source s' = .done last final ∧
      eraseRuntimeEvents (tr ++ last) = eraseRuntimeEvents out
  outside_blocked : ∀ {t s out t'}, rel .outside t s →
    FullSsa.step runtime target t = .blocked out t' →
    ∃ n tr last s' s'', Segment (FullSsa.step runtime source) s n tr s' ∧
      FullSsa.step runtime source s' = .blocked last s'' ∧
      (rel .outside t' s'' ∨ rel .inlined t' s'') ∧
      eraseRuntimeEvents (tr ++ last) = eraseRuntimeEvents out
  /-- Continuing step inside the inlined callee body:
  - Normal inlined instruction (`1 ≤ n`, staying in `inlined` or exiting to `outside`), OR
  - Silent register copy / jump (`n = 0` staying in `inlined` with `stepRank`
    decreasing, or exiting to `outside` where tier drops `1 → 0`). -/
  inlined_step : ∀ {t s out t'}, rel .inlined t s →
    FullSsa.step runtime target t = .next out t' →
    ∃ n tr s', Segment (FullSsa.step runtime source) s n tr s' ∧
      eraseRuntimeEvents tr = eraseRuntimeEvents out ∧
      ((1 ≤ n ∧ (rel .inlined t' s' ∨ rel .outside t' s')) ∨
       (n = 0 ∧ rel .inlined t' s' ∧ stepRank t' s' < stepRank t s) ∨
       (n = 0 ∧ rel .outside t' s'))
  inlined_done : ∀ {t s out final}, rel .inlined t s →
    FullSsa.step runtime target t = .done out final →
    ∃ n tr last s', Segment (FullSsa.step runtime source) s n tr s' ∧
      FullSsa.step runtime source s' = .done last final ∧
      eraseRuntimeEvents (tr ++ last) = eraseRuntimeEvents out
  inlined_blocked : ∀ {t s out t'}, rel .inlined t s →
    FullSsa.step runtime target t = .blocked out t' →
    ∃ n tr last s' s'', Segment (FullSsa.step runtime source) s n tr s' ∧
      FullSsa.step runtime source s' = .blocked last s'' ∧
      rel .inlined t' s'' ∧
      eraseRuntimeEvents (tr ++ last) = eraseRuntimeEvents out

private noncomputable def inlineTierOf {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : InlinePlan runtime source target)
    (t s : State World) : Nat :=
  open Classical in
  if plan.rel .outside t s then 0 else 1

private noncomputable def inlineRankOf {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : InlinePlan runtime source target)
    (t s : State World) : Nat :=
  inlineTierOf plan t s * (plan.stepBound + 1) + plan.stepRank t s

/-- Universal backwards `StutteringSimulation` for any `InlinePlan`. -/
noncomputable def InlinePlan.stutteringSimulation {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : InlinePlan runtime source target) :
    StutteringSimulation (FullSsa.step runtime target) (FullSsa.step runtime source) where
  related t s := ∃ m, plan.rel m t s
  rank := inlineRankOf plan
  continuing := by
    intro t s ⟨m, hrel⟩ out t' hstep
    cases m with
    | outside =>
      obtain ⟨n, tr, s', hseg, hobs, hpost⟩ := plan.outside_step hrel hstep
      rcases hpost with ⟨hn, ho' | hi'⟩ | ⟨rfl, ho', hlt⟩
      · exact ⟨n, tr, s', hseg, ⟨.outside, ho'⟩, hobs, fun h0 => by omega⟩
      · exact ⟨n, tr, s', hseg, ⟨.inlined, hi'⟩, hobs, fun h0 => by omega⟩
      · refine ⟨0, tr, s', hseg, ⟨.outside, ho'⟩, hobs, fun _ => ?_⟩
        simp only [inlineRankOf, inlineTierOf, hrel, ho', ↓reduceIte]
        omega
    | inlined =>
      obtain ⟨n, tr, s', hseg, hobs, hpost⟩ := plan.inlined_step hrel hstep
      rcases hpost with ⟨hn, hi' | ho'⟩ | ⟨rfl, hi', hlt⟩ | ⟨rfl, ho'⟩
      · exact ⟨n, tr, s', hseg, ⟨.inlined, hi'⟩, hobs, fun h0 => by omega⟩
      · exact ⟨n, tr, s', hseg, ⟨.outside, ho'⟩, hobs, fun h0 => by omega⟩
      · have hno := plan.disjoint hrel
        have hno' := plan.disjoint hi'
        refine ⟨0, tr, s', hseg, ⟨.inlined, hi'⟩, hobs, fun _ => ?_⟩
        simp only [inlineRankOf, inlineTierOf, hno, hno', ↓reduceIte]
        omega
      · have hno := plan.disjoint hrel
        have hle' := plan.stepRank_le ho'
        refine ⟨0, tr, s', hseg, ⟨.outside, ho'⟩, hobs, fun _ => ?_⟩
        simp only [inlineRankOf, inlineTierOf, hno, ho', ↓reduceIte, Nat.zero_mul, Nat.one_mul, Nat.zero_add]
        omega
  finished := by
    intro t s ⟨m, hrel⟩ out final hstep
    cases m with
    | outside => exact plan.outside_done hrel hstep
    | inlined => exact plan.inlined_done hrel hstep
  suspended := by
    intro t s ⟨m, hrel⟩ out t' hstep
    cases m with
    | outside =>
      obtain ⟨n, tr, last, s', s'', hseg, hblk, hpost, hobs⟩ := plan.outside_blocked hrel hstep
      rcases hpost with ho' | hi'
      · exact ⟨n, tr, last, s', s'', hseg, hblk, ⟨.outside, ho'⟩, hobs⟩
      · exact ⟨n, tr, last, s', s'', hseg, hblk, ⟨.inlined, hi'⟩, hobs⟩
    | inlined =>
      obtain ⟨n, tr, last, s', s'', hseg, hblk, hi', hobs⟩ := plan.inlined_blocked hrel hstep
      exact ⟨n, tr, last, s', s'', hseg, hblk, ⟨.inlined, hi'⟩, hobs⟩

theorem InlinePlan.observableTraceRefines {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : InlinePlan runtime source target)
    {t₀ s₀ : State World} {m₀ : InlineMode} (hinit : plan.rel m₀ t₀ s₀) :
    ObservableTraceRefines (executionTraces runtime target t₀)
      (executionTraces runtime source s₀) :=
  plan.stutteringSimulation.finite ⟨m₀, hinit⟩

theorem InlinePlan.infiniteRun_refines {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : InlinePlan runtime source target)
    {t₀ s₀ : State World} {m₀ : InlineMode} (hinit : plan.rel m₀ t₀ s₀)
    {states : Nat → State World} {events : Nat → Trace}
    (hinf : InfiniteRun (FullSsa.step runtime target) t₀ states events) :
    ∃ sourceStates sourceEvents,
      InfiniteRun (FullSsa.step runtime source) s₀ sourceStates sourceEvents ∧
      ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix events visible :=
  plan.stutteringSimulation.infinite ⟨m₀, hinit⟩ hinf

/-! ## Section 2: Zero-`cbv` Non-Vacuity Witness (Call-Site Inlining Eliminating Frame Push/Pop) -/

/-- Source program with caller (PC 0..1) calling callee `inc` (PC 2..3):
- PC 0 (caller): `callDirect 2 [.param 1] (.keep 1)` (pushes frame at PC 1, `dst = 1`)
- PC 1 (caller): `ret (.param 2)` (returns `r1`)
- PC 2 (callee): `add [.param 1, .constant (.int 1)] → [1]`
- PC 3 (callee): `ret (.param 2)` (pops frame, writes caller `r1`) -/
def inlineExampleSource : Program where
  blocks m :=
    if m = 0 then
      #[ .control (.callDirect 2 [.param 1] (.keep 1)),
         .control (.ret (.param 2)),
         .prim ⟨.add, [.param 1, .constant (.int 1)], [1], none⟩,
         .control (.ret (.param 2)) ]
    else #[]
  exports _ _ _ := .undefined

/-- Target program after inlining callee `inc` into caller (PC 0..1, zero
`callDirect`, zero frame push/pop, real PC shift):
- PC 0: `add [.param 1, .constant (.int 1)] → [1]`
- PC 1: `ret (.param 2)` -/
def inlineExampleTarget : Program where
  blocks m :=
    if m = 0 then
      #[ .prim ⟨.add, [.param 1, .constant (.int 1)], [1], none⟩,
         .control (.ret (.param 2)) ]
    else #[]
  exports _ _ _ := .undefined

/-- Note: `callDirect 2` in `inlineExampleSource` charges 1 reduction (emitting
`[.evYield]` or `[]`), and `eraseRuntimeEvents` erases `.evYield` so the
language-visible trace is identically `[]`! -/
private theorem eraseRuntimeEvents_charge_fst (slice reds cost : Nat) :
    eraseRuntimeEvents (Spec.charge slice reds cost).1 = [] := by
  unfold Spec.charge
  split <;> rfl

/-- Non-vacuity witness: `inlineExampleSource → inlineExampleTarget` instantiates
`InlinePlan` for every `World`, `Runtime World`, and all `FullVal` inputs
(integers, floats, and exception-raising non-numbers) with zero `cbv`. -/
def inlineExamplePlan {World : Type} (runtime : Runtime World) :
    InlinePlan runtime inlineExampleSource inlineExampleTarget where
  rel m t s :=
    t.currentModule = 0 ∧ s.currentModule = 0 ∧
    t.stack = [] ∧ s.stack = [] ∧
    t.frame.handlers = [] ∧ s.frame.handlers = [] ∧
    t.process.world = s.process.world ∧ t.process.heap = s.process.heap ∧
    match m with
    | .outside =>
      (t.frame.point.pc = 0 ∧ s.frame.point.pc = 0 ∧ t.process = s.process ∧
        ∃ v, t.frame.regs 0 = some v ∧ s.frame.regs 0 = some v) ∨
      (t.frame.point.pc = 1 ∧ s.frame.point.pc = 1 ∧
        ∃ v, t.frame.regs 1 = some v ∧ s.frame.regs 1 = some v)
    | .inlined => False
  stepRank _ _ := 0
  stepBound := 0
  stepRank_le _ := Nat.le_refl 0
  disjoint h := h.2.2.2.2.2.2.2.2.elim
  outside_step := by
    rintro t s out t' ⟨hmt, hms, hst, hss, hht, hhs, hpw, hph, hcase⟩ hstep
    rcases hcase with ⟨hpct, hpcs, hproc, v, hvt, hvs⟩ | ⟨hpct, hpcs, v, hvt, hvs⟩
    · -- PC 0: target runs inlined `add` (1 step); source runs `callDirect 2` + `add` + callee `ret` (3-step `Segment`!)
      have hblkT : (inlineExampleTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.prim ⟨.add, [.param 1, .constant (.int 1)], [1], none⟩) := by
        simp [inlineExampleTarget, hmt, hpct]
      have hreadsT : [Operand.param 1, .constant (.int 1)].mapM (Operand.read t.frame.regs) =
          some [v, .int 1] := by simp [Operand.read, hvt]
      simp only [FullSsa.step, hblkT, exec, execPrim, hreadsT] at hstep
      rcases Prim.eval_add_cases v (.int 1) with ⟨r, hr⟩ | hfail
      · have hevalT : Prim.eval runtime t.currentModule t.process .add [v, .int 1] =
            .values [r] t.process [] := hr runtime _ _
        rw [hevalT] at hstep
        simp only [bindResults, List.length_cons, List.length_nil, ↓reduceIte,
          List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil,
          TracedStep.next.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        have hblkS0 : (inlineExampleSource.blocks s.currentModule)[s.frame.point.pc]? =
            some (.control (.callDirect 2 [.param 1] (.keep 1))) := by
          simp [inlineExampleSource, hms, hpcs]
        have hargsS : [Operand.param 1].mapM (Operand.read s.frame.regs) = some [v] := by
          simp [Operand.read, hvs]
        let s1 : State World :=
          ⟨⟨⟨s.frame.point.modAtom, 2⟩, fun reg => ([v])[reg]?, [], none⟩,
           [⟨s.advance.frame, 1, none, none⟩],
           { s.process with reds := (Spec.charge runtime.sliceReds s.process.reds 1).2 }⟩
        have hs1 : FullSsa.step runtime inlineExampleSource s =
            .next (Spec.charge runtime.sliceReds s.process.reds 1).1 s1 := by
          rw [FullSsa.step, hblkS0]
          simp [exec, execTerm, hargsS, callLocal, enterCall, State.charge, State.currentModule,
            State.advance, State.atPc, TracedStep.prepend, hss, s1]
        have hblkS1 : (inlineExampleSource.blocks s1.currentModule)[s1.frame.point.pc]? =
            some (.prim ⟨.add, [.param 1, .constant (.int 1)], [1], none⟩) := by
          have hmod1 : s1.currentModule = 0 := hms
          simp [inlineExampleSource, hmod1, s1]
        have hreadsS1 : [Operand.param 1, .constant (.int 1)].mapM (Operand.read s1.frame.regs) =
            some [v, .int 1] := by simp [Operand.read, s1]
        have hevalS1 : Prim.eval runtime s1.currentModule s1.process .add [v, .int 1] =
            .values [r] s1.process [] := hr runtime _ _
        let s2 : State World := s1.advance.withRegs (s1.frame.regs.write 1 (r))
        have hs2 : FullSsa.step runtime inlineExampleSource s1 = .next [] s2 := by
          rw [FullSsa.step, hblkS1]
          simp [exec, execPrim, hreadsS1, hevalS1, bindResults, s2]
        have hblkS2 : (inlineExampleSource.blocks s2.currentModule)[s2.frame.point.pc]? =
            some (.control (.ret (.param 2))) := by
          have hmod2 : s2.currentModule = 0 := hms
          have hpc2 : s2.frame.point.pc = 3 := rfl
          simp [inlineExampleSource, hmod2, hpc2]
        have hretS2 : (Operand.param 2).read s2.frame.regs = some (r) := by
          simp [Operand.read, s2, State.advance, State.withRegs, RegFile.write]
        let s3 : State World :=
          ⟨{ s.advance.frame with regs := s.advance.frame.regs.write 1 (r) }, [],
           s1.process⟩
        have hs3 : FullSsa.step runtime inlineExampleSource s2 = .next [] s3 := by
          rw [FullSsa.step, hblkS2]
          simp only [exec, execTerm, hretS2, returnValue, returnValues]
          rfl
        have hseg : Segment (FullSsa.step runtime inlineExampleSource) s 3
            ((Spec.charge runtime.sliceReds s.process.reds 1).1 ++ ([] ++ ([] ++ []))) s3 :=
          Segment.cons hs1 (Segment.cons hs2 (Segment.cons hs3 (Segment.nil _)))
        have hobs : eraseRuntimeEvents
            ((Spec.charge runtime.sliceReds s.process.reds 1).1 ++ ([] ++ ([] ++ []))) =
            eraseRuntimeEvents [] := by
          simp only [List.append_nil]
          exact eraseRuntimeEvents_charge_fst _ _ _
        refine ⟨3, _, s3, hseg, hobs, Or.inl ⟨by omega, Or.inl
          ⟨hmt, hms, hst, rfl, hht, hhs, hpw, hph, Or.inr ⟨?_, ?_, r, ?_, ?_⟩⟩⟩⟩
        · change t.frame.point.pc + 1 = 1; omega
        · change s.frame.point.pc + 1 = 1; omega
        · simp [State.advance, State.withRegs, RegFile.write]
        · simp [s3, RegFile.write]
      · rw [hfail runtime t.currentModule t.process] at hstep
        simp [State.raise, unwind, hht, hst, TracedStep.prepend] at hstep
    · -- PC 1: `ret` with `t.stack = []` never produces `.next`
      have hblkT : (inlineExampleTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.ret (.param 2))) := by simp [inlineExampleTarget, hmt, hpct]
      simp only [FullSsa.step, hblkT, exec, execTerm, Operand.read, hvt,
        returnValue, returnValues, hst] at hstep
      cases hstep
  outside_done := by
    rintro t s out final ⟨hmt, hms, hst, hss, hht, hhs, hpw, hph, hcase⟩ hstep
    rcases hcase with ⟨hpct, hpcs, hproc, v, hvt, hvs⟩ | ⟨hpct, hpcs, v, hvt, hvs⟩
    · -- PC 0: target `add` raises `badarith` (`.done`); source runs `callDirect 2` then callee `add` raises & unwinds both empty-handler frames to `.done`!
      have hblkT : (inlineExampleTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.prim ⟨.add, [.param 1, .constant (.int 1)], [1], none⟩) := by
        simp [inlineExampleTarget, hmt, hpct]
      have hreadsT : [Operand.param 1, .constant (.int 1)].mapM (Operand.read t.frame.regs) =
          some [v, .int 1] := by simp [Operand.read, hvt]
      simp only [FullSsa.step, hblkT, exec, execPrim, hreadsT] at hstep
      rcases Prim.eval_add_cases v (.int 1) with ⟨r, hr⟩ | hfail
      · rw [hr runtime t.currentModule t.process] at hstep; simp [bindResults] at hstep
      · rw [hfail runtime t.currentModule t.process] at hstep
        simp only [State.raise, unwind, hht, hst, TracedStep.prepend, List.nil_append,
          TracedStep.done.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        have hblkS0 : (inlineExampleSource.blocks s.currentModule)[s.frame.point.pc]? =
            some (.control (.callDirect 2 [.param 1] (.keep 1))) := by
          simp [inlineExampleSource, hms, hpcs]
        have hargsS : [Operand.param 1].mapM (Operand.read s.frame.regs) = some [v] := by
          simp [Operand.read, hvs]
        let s1 : State World :=
          ⟨⟨⟨s.frame.point.modAtom, 2⟩, fun reg => ([v])[reg]?, [], none⟩,
           [⟨s.advance.frame, 1, none, none⟩],
           { s.process with reds := (Spec.charge runtime.sliceReds s.process.reds 1).2 }⟩
        have hs1 : FullSsa.step runtime inlineExampleSource s =
            .next (Spec.charge runtime.sliceReds s.process.reds 1).1 s1 := by
          rw [FullSsa.step, hblkS0]
          simp [exec, execTerm, hargsS, callLocal, enterCall, State.charge, State.currentModule,
            State.advance, State.atPc, TracedStep.prepend, hss, s1]
        have hblkS1 : (inlineExampleSource.blocks s1.currentModule)[s1.frame.point.pc]? =
            some (.prim ⟨.add, [.param 1, .constant (.int 1)], [1], none⟩) := by
          have hmod1 : s1.currentModule = 0 := hms
          simp [inlineExampleSource, hmod1, s1]
        have hreadsS1 : [Operand.param 1, .constant (.int 1)].mapM (Operand.read s1.frame.regs) =
            some [v, .int 1] := by simp [Operand.read, s1]
        have hevalS1 := hfail runtime s1.currentModule s1.process
        have hsDone : FullSsa.step runtime inlineExampleSource s1 =
            .done [.evExit ⟨.error, .atom atomBadarith, .nil⟩]
              (.exited ⟨.error, .atom atomBadarith, .nil⟩) := by
          rw [FullSsa.step, hblkS1]
          simp only [exec, execPrim, hreadsS1]
          rw [hevalS1]
          simp [State.raise, unwind, s1, State.advance, State.atPc, hhs, TracedStep.prepend]
        refine ⟨1, (Spec.charge runtime.sliceReds s.process.reds 1).1 ++ [],
          [.evExit ⟨.error, .atom atomBadarith, .nil⟩], s1, Segment.cons hs1 (Segment.nil _), hsDone, ?_⟩
        simp [eraseRuntimeEvents_append, eraseRuntimeEvents_charge_fst]
    · -- PC 1: `ret (.param 2)` matches directly
      have hblkT : (inlineExampleTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.ret (.param 2))) := by simp [inlineExampleTarget, hmt, hpct]
      have hblkS : (inlineExampleSource.blocks s.currentModule)[s.frame.point.pc]? =
          some (.control (.ret (.param 2))) := by simp [inlineExampleSource, hms, hpcs]
      simp only [FullSsa.step, hblkT, exec, execTerm, Operand.read, hvt,
        returnValue, returnValues, hst] at hstep
      exact ⟨0, [], out, s, Segment.nil _, by
        simp only [FullSsa.step, hblkS, exec, execTerm, Operand.read, hvs,
          returnValue, returnValues, hss]
        exact hstep, rfl⟩
  outside_blocked := by
    rintro t s out t' ⟨hmt, _, hst, _, hht, _, _, _, hcase⟩ hstep
    rcases hcase with ⟨hpct, _, _, v, hvt, _⟩ | ⟨hpct, _, v, hvt, _⟩
    · have hblkT : (inlineExampleTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.prim ⟨.add, [.param 1, .constant (.int 1)], [1], none⟩) := by
        simp [inlineExampleTarget, hmt, hpct]
      have hreadsT : [Operand.param 1, .constant (.int 1)].mapM (Operand.read t.frame.regs) =
          some [v, .int 1] := by simp [Operand.read, hvt]
      simp only [FullSsa.step, hblkT, exec, execPrim, hreadsT] at hstep
      cases heval : Prim.eval runtime t.currentModule t.process .add [v, .int 1] with
      | malformed => simp [heval] at hstep
      | values defs proc tr =>
        rw [heval] at hstep
        cases defs with
        | nil => simp [bindResults] at hstep
        | cons res rest => cases rest <;> simp [bindResults] at hstep
      | failed exc proc tr =>
        rw [heval] at hstep
        simp [State.raise, unwind, hht, hst, TracedStep.prepend] at hstep
    · have hblkT : (inlineExampleTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.ret (.param 2))) := by simp [inlineExampleTarget, hmt, hpct]
      simp [FullSsa.step, hblkT, exec, execTerm, Operand.read, hvt,
        returnValue, returnValues, hst] at hstep
  inlined_step := fun h => h.2.2.2.2.2.2.2.2.elim
  inlined_done := fun h => h.2.2.2.2.2.2.2.2.elim
  inlined_blocked := fun h => h.2.2.2.2.2.2.2.2.elim

/-- Concrete finite `ObservableTraceRefines` witness instantiated from
`inlineExamplePlan` for **all** `FullVal` inputs (integers, floats, and
non-numbers raising `badarith`). -/
theorem inlineExample_observableTraceRefines {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal) :
    let s₀ := State.initial ⟨0, 0⟩ process [arg]
    ObservableTraceRefines (executionTraces runtime inlineExampleTarget s₀)
      (executionTraces runtime inlineExampleSource s₀) :=
  (inlineExamplePlan runtime).observableTraceRefines (m₀ := .outside)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, arg, rfl, rfl⟩⟩

/-- Concrete infinite-run (`VisiblePrefix`) witness instantiated from
`inlineExamplePlan` for **all** `FullVal` inputs. -/
theorem inlineExample_infiniteRun_refines {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal)
    {states : Nat → State World} {events : Nat → Trace}
    (hinf : InfiniteRun (FullSsa.step runtime inlineExampleTarget)
      (State.initial ⟨0, 0⟩ process [arg]) states events) :
    ∃ sourceStates sourceEvents,
      InfiniteRun (FullSsa.step runtime inlineExampleSource)
        (State.initial ⟨0, 0⟩ process [arg]) sourceStates sourceEvents ∧
      ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix events visible :=
  (inlineExamplePlan runtime).infiniteRun_refines (m₀ := .outside)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, arg, rfl, rfl⟩⟩ hinf

/-! ## Section 3: Zero-`cbv` Bimodal Non-Vacuity Witness (`outside → inlined → inlined → outside`)

Exercises EVERY mode transition of `InlinePlan` — including entering `.inlined`
from `.outside` (`n = 2`), stepping inside `.inlined` (`n = 2`), and exiting
`.inlined → .outside` on a silent CFG continuation jump (`n = 0`, triggering
the `inlineTierOf` `1 → 0` rank decrease!). -/

/-- Source program with caller (PC 0..1) calling a 2-instruction callee `inc2` (PC 2..4):
- PC 0 (caller): `callDirect 2 [.param 1] (.keep 2)` (pushes frame at PC 1, `dst = 2`)
- PC 1 (caller): `ret (.param 3)` (returns `r2`)
- PC 2 (callee): `add [.param 1, .constant (.int 1)] → [1]` (`r1 := r0 + 1`)
- PC 3 (callee): `add [.param 2, .constant (.int 1)] → [2]` (`r2 := r1 + 1`)
- PC 4 (callee): `ret (.param 3)` (pops frame, writes caller `r2`) -/
def inlineBimodalSource : Program where
  blocks m :=
    if m = 0 then
      #[ .control (.callDirect 2 [.param 1] (.keep 2)),
         .control (.ret (.param 3)),
         .prim ⟨.add, [.param 1, .constant (.int 1)], [1], none⟩,
         .prim ⟨.add, [.param 2, .constant (.int 1)], [2], none⟩,
         .control (.ret (.param 3)) ]
    else #[]
  exports _ _ _ := .undefined

/-- Target program after CFG inlining of `inc2` into caller (PC 0..3):
- PC 0 (inlined body 1): `add [.param 1, .constant (.int 1)] → [1]`
- PC 1 (inlined body 2): `add [.param 2, .constant (.int 1)] → [2]`
- PC 2 (inlined exit jump): `branch 3` (silent `n = 0` jump to caller continuation, `.inlined → .outside`)
- PC 3 (caller continuation): `ret (.param 3)` -/
def inlineBimodalTarget : Program where
  blocks m :=
    if m = 0 then
      #[ .prim ⟨.add, [.param 1, .constant (.int 1)], [1], none⟩,
         .prim ⟨.add, [.param 2, .constant (.int 1)], [2], none⟩,
         .control (.branch 3),
         .control (.ret (.param 3)) ]
    else #[]
  exports _ _ _ := .undefined

/-- Bimodal non-vacuity witness exercising `.outside → .inlined`,
`.inlined → .inlined`, AND `.inlined → .outside` (`n = 0`, `inlineTierOf`
`1 → 0`), plus normal returns and cross-frame `badarith` exception unwinding,
for every `World`, `Runtime World`, and `FullVal` input with zero `cbv`. -/
def inlineBimodalPlan {World : Type} (runtime : Runtime World) :
    InlinePlan runtime inlineBimodalSource inlineBimodalTarget where
  rel m t s :=
    t.currentModule = 0 ∧ s.currentModule = 0 ∧
    t.stack = [] ∧ t.frame.handlers = [] ∧
    t.process.world = s.process.world ∧ t.process.heap = s.process.heap ∧
    match m with
    | .outside =>
      s.stack = [] ∧ s.frame.handlers = [] ∧
      ((t.frame.point.pc = 0 ∧ s.frame.point.pc = 0 ∧ t.process = s.process ∧
          ∃ v, t.frame.regs 0 = some v ∧ s.frame.regs 0 = some v) ∨
       (t.frame.point.pc = 3 ∧ s.frame.point.pc = 1 ∧
          ∃ v, t.frame.regs 2 = some v ∧ s.frame.regs 2 = some v))
    | .inlined =>
      (t.frame.point.pc = 1 ∧ s.frame.point.pc = 3 ∧
        (∃ c : Continuation, s.stack = [c] ∧ c.frame.point = ⟨0, 1⟩ ∧
          c.dst = 2 ∧ c.workerDsts = none ∧ c.frame.handlers = [] ∧ c.callHandler = none) ∧
        s.frame.handlers = [] ∧
        ∃ w, t.frame.regs 1 = some w ∧ s.frame.regs 1 = some w) ∨
      (t.frame.point.pc = 2 ∧ s.frame.point.pc = 1 ∧
        s.stack = [] ∧ s.frame.handlers = [] ∧
        ∃ v, t.frame.regs 2 = some v ∧ s.frame.regs 2 = some v)
  stepRank _ _ := 0
  stepBound := 0
  stepRank_le _ := Nat.le_refl 0
  disjoint := by
    rintro t s ⟨_, _, _, _, _, _, hin⟩ ⟨_, _, _, _, _, _, _, _, hout⟩
    rcases hin with ⟨hpct, _, _, _, _, _, _⟩ | ⟨hpct, _, _, _, _, _, _⟩ <;>
      rcases hout with ⟨hpct', _, _, _, _, _⟩ | ⟨hpct', _, _, _, _⟩ <;>
      omega
  outside_step := by
    rintro t s out t' ⟨hmt, hms, hst, hht, hpw, hph, hss, hhs, hcase⟩ hstep
    rcases hcase with ⟨hpct, hpcs, hproc, v, hvt, hvs⟩ | ⟨hpct, hpcs, v, hvt, hvs⟩
    · -- PC 0: target runs inlined `add r0 1 → r1` (1 step); source runs `callDirect 2` + callee `add` (2-step `Segment`), transitioning `.outside → .inlined`!
      have hblkT : (inlineBimodalTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.prim ⟨.add, [.param 1, .constant (.int 1)], [1], none⟩) := by
        simp [inlineBimodalTarget, hmt, hpct]
      have hreadsT : [Operand.param 1, .constant (.int 1)].mapM (Operand.read t.frame.regs) =
          some [v, .int 1] := by simp [Operand.read, hvt]
      simp only [FullSsa.step, hblkT, exec, execPrim, hreadsT] at hstep
      rcases Prim.eval_add_cases v (.int 1) with ⟨r, hr⟩ | hfail
      · have hevalT : Prim.eval runtime t.currentModule t.process .add [v, .int 1] =
            .values [r] t.process [] := hr runtime _ _
        rw [hevalT] at hstep
        simp only [bindResults, List.length_cons, List.length_nil, ↓reduceIte,
          List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil,
          TracedStep.next.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        have hblkS0 : (inlineBimodalSource.blocks s.currentModule)[s.frame.point.pc]? =
            some (.control (.callDirect 2 [.param 1] (.keep 2))) := by
          simp [inlineBimodalSource, hms, hpcs]
        have hargsS : [Operand.param 1].mapM (Operand.read s.frame.regs) = some [v] := by
          simp [Operand.read, hvs]
        let s1 : State World :=
          ⟨⟨⟨s.frame.point.modAtom, 2⟩, fun reg => ([v])[reg]?, [], none⟩,
           [⟨s.advance.frame, 2, none, none⟩],
           { s.process with reds := (Spec.charge runtime.sliceReds s.process.reds 1).2 }⟩
        have hs1 : FullSsa.step runtime inlineBimodalSource s =
            .next (Spec.charge runtime.sliceReds s.process.reds 1).1 s1 := by
          rw [FullSsa.step, hblkS0]
          simp [exec, execTerm, hargsS, callLocal, enterCall, State.charge, State.currentModule,
            State.advance, State.atPc, TracedStep.prepend, hss, s1]
        have hblkS1 : (inlineBimodalSource.blocks s1.currentModule)[s1.frame.point.pc]? =
            some (.prim ⟨.add, [.param 1, .constant (.int 1)], [1], none⟩) := by
          have hmod1 : s1.currentModule = 0 := hms
          simp [inlineBimodalSource, hmod1, s1]
        have hreadsS1 : [Operand.param 1, .constant (.int 1)].mapM (Operand.read s1.frame.regs) =
            some [v, .int 1] := by simp [Operand.read, s1]
        have hevalS1 : Prim.eval runtime s1.currentModule s1.process .add [v, .int 1] =
            .values [r] s1.process [] := hr runtime _ _
        let s2 : State World := s1.advance.withRegs (s1.frame.regs.write 1 (r))
        have hs2 : FullSsa.step runtime inlineBimodalSource s1 = .next [] s2 := by
          rw [FullSsa.step, hblkS1]
          simp [exec, execPrim, hreadsS1, hevalS1, bindResults, s2]
        have hseg : Segment (FullSsa.step runtime inlineBimodalSource) s 2
            ((Spec.charge runtime.sliceReds s.process.reds 1).1 ++ ([] ++ [])) s2 :=
          Segment.cons hs1 (Segment.cons hs2 (Segment.nil _))
        have hobs : eraseRuntimeEvents
            ((Spec.charge runtime.sliceReds s.process.reds 1).1 ++ ([] ++ [])) =
            eraseRuntimeEvents [] := by
          simp only [List.append_nil]
          exact eraseRuntimeEvents_charge_fst _ _ _
        refine ⟨2, _, s2, hseg, hobs, Or.inl ⟨by omega, Or.inr
          ⟨hmt, hms, hst, hht, hpw, hph, Or.inl ⟨?_, rfl, ⟨⟨s.advance.frame, 2, none, none⟩, rfl, ?_, rfl, rfl, hhs, rfl⟩, rfl, r, ?_, ?_⟩⟩⟩⟩
        · change t.frame.point.pc + 1 = 1; omega
        · change Point.mk s.frame.point.modAtom (s.frame.point.pc + 1) = ⟨0, 1⟩
          have hmod' : s.frame.point.modAtom = 0 := hms
          rw [hmod', hpcs]
        · simp [State.advance, State.withRegs, RegFile.write]
        · simp [s2, State.advance, State.withRegs, RegFile.write]
      · rw [hfail runtime t.currentModule t.process] at hstep
        simp [State.raise, unwind, hht, hst, TracedStep.prepend] at hstep
    · -- PC 3: `ret` with `t.stack = []` never produces `.next`
      have hblkT : (inlineBimodalTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.ret (.param 3))) := by simp [inlineBimodalTarget, hmt, hpct]
      simp only [FullSsa.step, hblkT, exec, execTerm, Operand.read, hvt,
        returnValue, returnValues, hst] at hstep
      cases hstep
  outside_done := by
    rintro t s out final ⟨hmt, hms, hst, hht, _, _, hss, hhs, hcase⟩ hstep
    rcases hcase with ⟨hpct, hpcs, _, v, hvt, hvs⟩ | ⟨hpct, hpcs, v, hvt, hvs⟩
    · -- PC 0: non-int raises `badarith` across caller+callee frames
      have hblkT : (inlineBimodalTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.prim ⟨.add, [.param 1, .constant (.int 1)], [1], none⟩) := by
        simp [inlineBimodalTarget, hmt, hpct]
      have hreadsT : [Operand.param 1, .constant (.int 1)].mapM (Operand.read t.frame.regs) =
          some [v, .int 1] := by simp [Operand.read, hvt]
      simp only [FullSsa.step, hblkT, exec, execPrim, hreadsT] at hstep
      rcases Prim.eval_add_cases v (.int 1) with ⟨r, hr⟩ | hfail
      · rw [hr runtime t.currentModule t.process] at hstep; simp [bindResults] at hstep
      · rw [hfail runtime t.currentModule t.process] at hstep
        simp only [State.raise, unwind, hht, hst, TracedStep.prepend, List.nil_append,
          TracedStep.done.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        have hblkS0 : (inlineBimodalSource.blocks s.currentModule)[s.frame.point.pc]? =
            some (.control (.callDirect 2 [.param 1] (.keep 2))) := by
          simp [inlineBimodalSource, hms, hpcs]
        have hargsS : [Operand.param 1].mapM (Operand.read s.frame.regs) = some [v] := by
          simp [Operand.read, hvs]
        let s1 : State World :=
          ⟨⟨⟨s.frame.point.modAtom, 2⟩, fun reg => ([v])[reg]?, [], none⟩,
           [⟨s.advance.frame, 2, none, none⟩],
           { s.process with reds := (Spec.charge runtime.sliceReds s.process.reds 1).2 }⟩
        have hs1 : FullSsa.step runtime inlineBimodalSource s =
            .next (Spec.charge runtime.sliceReds s.process.reds 1).1 s1 := by
          rw [FullSsa.step, hblkS0]
          simp [exec, execTerm, hargsS, callLocal, enterCall, State.charge, State.currentModule,
            State.advance, State.atPc, TracedStep.prepend, hss, s1]
        have hblkS1 : (inlineBimodalSource.blocks s1.currentModule)[s1.frame.point.pc]? =
            some (.prim ⟨.add, [.param 1, .constant (.int 1)], [1], none⟩) := by
          have hmod1 : s1.currentModule = 0 := hms
          simp [inlineBimodalSource, hmod1, s1]
        have hreadsS1 : [Operand.param 1, .constant (.int 1)].mapM (Operand.read s1.frame.regs) =
            some [v, .int 1] := by simp [Operand.read, s1]
        have hevalS1 := hfail runtime s1.currentModule s1.process
        have hsDone : FullSsa.step runtime inlineBimodalSource s1 =
            .done [.evExit ⟨.error, .atom atomBadarith, .nil⟩]
              (.exited ⟨.error, .atom atomBadarith, .nil⟩) := by
          rw [FullSsa.step, hblkS1]
          simp only [exec, execPrim, hreadsS1]
          rw [hevalS1]
          simp [State.raise, unwind, s1, State.advance, State.atPc, hhs, TracedStep.prepend]
        refine ⟨1, (Spec.charge runtime.sliceReds s.process.reds 1).1 ++ [],
          [.evExit ⟨.error, .atom atomBadarith, .nil⟩], s1, Segment.cons hs1 (Segment.nil _), hsDone, ?_⟩
        simp [eraseRuntimeEvents_append, eraseRuntimeEvents_charge_fst]
    · -- PC 3: `ret (.param 3)` matches source PC 1 directly
      have hblkT : (inlineBimodalTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.ret (.param 3))) := by simp [inlineBimodalTarget, hmt, hpct]
      have hblkS : (inlineBimodalSource.blocks s.currentModule)[s.frame.point.pc]? =
          some (.control (.ret (.param 3))) := by simp [inlineBimodalSource, hms, hpcs]
      simp only [FullSsa.step, hblkT, exec, execTerm, Operand.read, hvt,
        returnValue, returnValues, hst] at hstep
      exact ⟨0, [], out, s, Segment.nil _, by
        simp only [FullSsa.step, hblkS, exec, execTerm, Operand.read, hvs,
          returnValue, returnValues, hss]
        exact hstep, rfl⟩
  outside_blocked := by
    rintro t s out t' ⟨hmt, _, hst, hht, _, _, _, _, hcase⟩ hstep
    rcases hcase with ⟨hpct, _, _, v, hvt, _⟩ | ⟨hpct, _, v, hvt, _⟩
    · have hblkT : (inlineBimodalTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.prim ⟨.add, [.param 1, .constant (.int 1)], [1], none⟩) := by
        simp [inlineBimodalTarget, hmt, hpct]
      have hreadsT : [Operand.param 1, .constant (.int 1)].mapM (Operand.read t.frame.regs) =
          some [v, .int 1] := by simp [Operand.read, hvt]
      simp only [FullSsa.step, hblkT, exec, execPrim, hreadsT] at hstep
      cases heval : Prim.eval runtime t.currentModule t.process .add [v, .int 1] with
      | malformed => simp [heval] at hstep
      | values defs proc tr =>
        rw [heval] at hstep
        cases defs with
        | nil => simp [bindResults] at hstep
        | cons res rest => cases rest <;> simp [bindResults] at hstep
      | failed exc proc tr =>
        rw [heval] at hstep
        simp [State.raise, unwind, hht, hst, TracedStep.prepend] at hstep
    · have hblkT : (inlineBimodalTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.ret (.param 3))) := by simp [inlineBimodalTarget, hmt, hpct]
      simp [FullSsa.step, hblkT, exec, execTerm, Operand.read, hvt,
        returnValue, returnValues, hst] at hstep
  inlined_step := by
    rintro t s out t' ⟨hmt, hms, hst, hht, hpw, hph, hcase⟩ hstep
    rcases hcase with ⟨hpct, hpcs, ⟨c, hss, hcpt, hcdst, hcwd, hch, hccall⟩, hhs, w, hkt, hks⟩ |
      ⟨hpct, hpcs, hss, hhs, v, hvt, hvs⟩
    · -- Target PC 1 (`add r1 1 → r2`): source runs callee PC 3 (`add`) + PC 4 (`ret`, popping caller frame) in 2 steps, staying in `.inlined` at `(t.pc = 2, s.pc = 1)`!
      have hblkT : (inlineBimodalTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.prim ⟨.add, [.param 2, .constant (.int 1)], [2], none⟩) := by
        simp [inlineBimodalTarget, hmt, hpct]
      have hreadsT : [Operand.param 2, .constant (.int 1)].mapM (Operand.read t.frame.regs) =
          some [w, .int 1] := by simp [Operand.read, hkt]
      simp only [FullSsa.step, hblkT, exec, execPrim, hreadsT] at hstep
      rcases Prim.eval_add_cases w (.int 1) with ⟨r, hr⟩ | hfail
      swap
      · rw [hfail runtime t.currentModule t.process] at hstep
        simp [State.raise, unwind, hht, hst, TracedStep.prepend] at hstep
      have hevalT : Prim.eval runtime t.currentModule t.process .add [w, .int 1] =
          .values [r] t.process [] := hr runtime _ _
      simp only [hevalT, bindResults,
        List.length_cons, List.length_nil, ↓reduceIte, List.zip_cons_cons, List.zip_nil_right,
        List.foldl_cons, List.foldl_nil, TracedStep.next.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      have hblkS0 : (inlineBimodalSource.blocks s.currentModule)[s.frame.point.pc]? =
          some (.prim ⟨.add, [.param 2, .constant (.int 1)], [2], none⟩) := by
        simp [inlineBimodalSource, hms, hpcs]
      have hreadsS0 : [Operand.param 2, .constant (.int 1)].mapM (Operand.read s.frame.regs) =
          some [w, .int 1] := by simp [Operand.read, hks]
      have hevalS0 : Prim.eval runtime s.currentModule s.process .add [w, .int 1] =
          .values [r] s.process [] := hr runtime _ _
      let s1 : State World := s.advance.withRegs (s.frame.regs.write 2 r)
      have hs1 : FullSsa.step runtime inlineBimodalSource s = .next [] s1 := by
        rw [FullSsa.step, hblkS0]
        simp [exec, execPrim, hreadsS0, hevalS0, bindResults, s1]
      have hblkS1 : (inlineBimodalSource.blocks s1.currentModule)[s1.frame.point.pc]? =
          some (.control (.ret (.param 3))) := by
        have hmod1 : s1.currentModule = 0 := hms
        have hpc1 : s1.frame.point.pc = 4 := by change s.frame.point.pc + 1 = 4; omega
        simp [inlineBimodalSource, hmod1, hpc1]
      have hretS1 : (Operand.param 3).read s1.frame.regs = some r := by
        simp [Operand.read, s1, State.advance, State.withRegs, RegFile.write]
      let s2 : State World := ⟨{ c.frame with regs := c.frame.regs.write 2 r }, [], s.process⟩
      have hs2 : FullSsa.step runtime inlineBimodalSource s1 = .next [] s2 := by
        rw [FullSsa.step, hblkS1]
        have hst1 : s1.stack = [c] := hss
        simp only [exec, execTerm, hretS1, returnValue, returnValues, hst1, hcwd, hcdst]
        rfl
      have hseg : Segment (FullSsa.step runtime inlineBimodalSource) s 2 ([] ++ ([] ++ [])) s2 :=
        Segment.cons hs1 (Segment.cons hs2 (Segment.nil _))
      have hmod2 : s2.currentModule = 0 := by change c.frame.point.modAtom = 0; rw [hcpt]
      have hpc2 : s2.frame.point.pc = 1 := by change c.frame.point.pc = 1; rw [hcpt]
      refine ⟨2, _, s2, hseg, rfl, Or.inl ⟨by omega, Or.inl
        ⟨hmt, hmod2, hst, hht, hpw, hph, Or.inr ⟨?_, hpc2, rfl, hch, r, ?_, ?_⟩⟩⟩⟩
      · change t.frame.point.pc + 1 = 2; omega
      · simp [State.advance, State.withRegs, RegFile.write]
      · simp [s2, RegFile.write]
    · -- Target PC 2 (`branch 3`): silent `n = 0` CFG exit jump transitioning `.inlined → .outside` (triggers `inlineTierOf` `1 → 0`!)
      have hblkT : (inlineBimodalTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.branch 3)) := by simp [inlineBimodalTarget, hmt, hpct]
      have hnotleT : ¬(3 ≤ t.frame.point.pc) := by omega
      simp only [FullSsa.step, hblkT, exec, execTerm, jump, hnotleT, ↓reduceIte,
        TracedStep.next.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      exact ⟨0, [], s, Segment.nil s, rfl, Or.inr (Or.inr ⟨rfl,
        ⟨hmt, hms, hst, hht, hpw, hph, hss, hhs, Or.inr ⟨rfl, hpcs, v, hvt, hvs⟩⟩⟩)⟩
  inlined_done := by
    rintro t s out final ⟨hmt, hms, hst, hht, _, _, hcase⟩ hstep
    rcases hcase with ⟨hpct, hpcs, ⟨c, hss, _, _, _, hch, hccall⟩, hhs, w, hkt, hks⟩ |
      ⟨hpct, _, _, _, _, _, _⟩
    · -- A failing `add` raises `badarith` out of the callee and its caller in both programs.
      have hblkT : (inlineBimodalTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.prim ⟨.add, [.param 2, .constant (.int 1)], [2], none⟩) := by
        simp [inlineBimodalTarget, hmt, hpct]
      have hreadsT : [Operand.param 2, .constant (.int 1)].mapM (Operand.read t.frame.regs) =
          some [w, .int 1] := by simp [Operand.read, hkt]
      simp only [FullSsa.step, hblkT, exec, execPrim, hreadsT] at hstep
      rcases Prim.eval_add_cases w (.int 1) with ⟨r, hr⟩ | hfail
      · rw [hr runtime t.currentModule t.process] at hstep; simp [bindResults] at hstep
      · rw [hfail runtime t.currentModule t.process] at hstep
        simp only [State.raise, unwind, hht, hst, TracedStep.prepend, List.nil_append,
          TracedStep.done.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        have hblkS : (inlineBimodalSource.blocks s.currentModule)[s.frame.point.pc]? =
            some (.prim ⟨.add, [.param 2, .constant (.int 1)], [2], none⟩) := by
          simp [inlineBimodalSource, hms, hpcs]
        have hreadsS : [Operand.param 2, .constant (.int 1)].mapM (Operand.read s.frame.regs) =
            some [w, .int 1] := by simp [Operand.read, hks]
        have hsDone : FullSsa.step runtime inlineBimodalSource s =
            .done [.evExit ⟨.error, .atom atomBadarith, .nil⟩]
              (.exited ⟨.error, .atom atomBadarith, .nil⟩) := by
          rw [FullSsa.step, hblkS]
          simp only [exec, execPrim, hreadsS]
          rw [hfail runtime s.currentModule s.process]
          simp [State.raise, unwind, hhs, hss, hch, hccall, TracedStep.prepend]
        exact ⟨0, [], [.evExit ⟨.error, .atom atomBadarith, .nil⟩], s, Segment.nil _, hsDone, rfl⟩
    · have hblkT : (inlineBimodalTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.branch 3)) := by simp [inlineBimodalTarget, hmt, hpct]
      have hnotleT : ¬(3 ≤ t.frame.point.pc) := by omega
      simp [FullSsa.step, hblkT, exec, execTerm, jump, hnotleT] at hstep
  inlined_blocked := by
    rintro t s out t' ⟨hmt, _, hst, hht, _, _, hcase⟩ hstep
    rcases hcase with ⟨hpct, _, _, _, w, hkt, _⟩ | ⟨hpct, _, _, _, _, _, _⟩
    · have hblkT : (inlineBimodalTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.prim ⟨.add, [.param 2, .constant (.int 1)], [2], none⟩) := by
        simp [inlineBimodalTarget, hmt, hpct]
      have hreadsT : [Operand.param 2, .constant (.int 1)].mapM (Operand.read t.frame.regs) =
          some [w, .int 1] := by simp [Operand.read, hkt]
      simp only [FullSsa.step, hblkT, exec, execPrim, hreadsT] at hstep
      rcases Prim.eval_add_cases w (.int 1) with ⟨r, hr⟩ | hfail
      · rw [hr runtime t.currentModule t.process] at hstep; simp [bindResults] at hstep
      · rw [hfail runtime t.currentModule t.process] at hstep
        simp [State.raise, unwind, hht, hst, TracedStep.prepend] at hstep
    · have hblkT : (inlineBimodalTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.branch 3)) := by simp [inlineBimodalTarget, hmt, hpct]
      have hnotleT : ¬(3 ≤ t.frame.point.pc) := by omega
      simp [FullSsa.step, hblkT, exec, execTerm, jump, hnotleT] at hstep

/-- Concrete finite `ObservableTraceRefines` witness instantiated from
`inlineBimodalPlan` (full `outside → inlined → inlined → outside` trajectory). -/
theorem inlineBimodal_observableTraceRefines {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal) :
    let s₀ := State.initial ⟨0, 0⟩ process [arg]
    ObservableTraceRefines (executionTraces runtime inlineBimodalTarget s₀)
      (executionTraces runtime inlineBimodalSource s₀) :=
  (inlineBimodalPlan runtime).observableTraceRefines (m₀ := .outside)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, arg, rfl, rfl⟩⟩

/-- Concrete infinite-run (`VisiblePrefix`) witness instantiated from
`inlineBimodalPlan`. -/
theorem inlineBimodal_infiniteRun_refines {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal)
    {states : Nat → State World} {events : Nat → Trace}
    (hinf : InfiniteRun (FullSsa.step runtime inlineBimodalTarget)
      (State.initial ⟨0, 0⟩ process [arg]) states events) :
    ∃ sourceStates sourceEvents,
      InfiniteRun (FullSsa.step runtime inlineBimodalSource)
        (State.initial ⟨0, 0⟩ process [arg]) sourceStates sourceEvents ∧
      ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix events visible :=
  (inlineBimodalPlan runtime).infiniteRun_refines (m₀ := .outside)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, arg, rfl, rfl⟩⟩ hinf

/-! ## Section 4: Bimodal Looping Non-Vacuity Witness (Genuine Inhabited `InfiniteRun`)

Extends Section 3 with a conditional back-edge so that `hinf` is **genuinely
non-vacuously inhabited**: when `arg = .bool true`, `inlineBimodalLoopTarget`
loops forever through `.outside (PC 0) → .inlined (PC 1) → .outside (PC 2) → .outside (PC 0)`
(exercising `n = 3` call-inlining, `n = 0` silent CFG exit jump with `inlineTierOf`
`1 → 0`, and `n = 1` backward-edge reduction charging on every iteration). -/

/-- Source program with caller loop calling a 2-instruction callee `id` (PC 2..3):
- PC 0 (caller): `callDirect 2 [.param 1] (.keep 1)` (calls `id(r0)`, saves return at PC 1 in `r1`)
- PC 1 (caller): `condBr (.param 2) ⟨0, []⟩ ⟨4, []⟩` (if `r1 = true` loop back to PC 0; else PC 4)
- PC 2 (callee): `move [.param 1] → [1]` (`r1 := r0`)
- PC 3 (callee): `ret (.param 2)` (returns `r1` into caller `r1` at PC 1)
- PC 4 (caller): `ret (.param 2)` (returns `r1`) -/
def inlineBimodalLoopSource : Program where
  blocks m :=
    if m = 0 then
      #[ .control (.callDirect 2 [.param 1] (.keep 1)),
         .control (.condBr (.param 2) ⟨0, []⟩ ⟨4, []⟩),
         .prim ⟨.move, [.param 1], [1], none⟩,
         .control (.ret (.param 2)),
         .control (.ret (.param 2)) ]
    else #[]
  exports _ _ _ := .undefined

/-- Target program after CFG inlining of `id` into the caller loop (PC 0..3):
- PC 0 (inlined body): `move [.param 1] → [1]` (`.outside → .inlined`, `n = 3` source steps)
- PC 1 (inlined exit jump): `branch 2` (`.inlined → .outside`, `n = 0`, `inlineTierOf` `1 → 0`)
- PC 2 (caller loop header): `condBr (.param 2) ⟨0, []⟩ ⟨3, []⟩` (conditional back-edge!)
- PC 3 (caller exit): `ret (.param 2)` -/
def inlineBimodalLoopTarget : Program where
  blocks m :=
    if m = 0 then
      #[ .prim ⟨.move, [.param 1], [1], none⟩,
         .control (.branch 2),
         .control (.condBr (.param 2) ⟨0, []⟩ ⟨3, []⟩),
         .control (.ret (.param 2)) ]
    else #[]
  exports _ _ _ := .undefined

/-- Bimodal looping `InlinePlan` witness: exercises `.outside → .inlined` (`n = 3`),
`.inlined → .outside` (`n = 0`, `inlineTierOf` `1 → 0`), and `.outside → .outside`
conditional back-edge (`n = 1` with reduction charge) on an actually diverging loop. -/
def inlineBimodalLoopPlan {World : Type} (runtime : Runtime World) :
    InlinePlan runtime inlineBimodalLoopSource inlineBimodalLoopTarget where
  rel m t s :=
    t.currentModule = 0 ∧ s.currentModule = 0 ∧
    t.stack = [] ∧ s.stack = [] ∧
    t.frame.handlers = [] ∧ s.frame.handlers = [] ∧
    t.process.world = s.process.world ∧ t.process.heap = s.process.heap ∧
    match m with
    | .outside =>
      (t.frame.point.pc = 0 ∧ s.frame.point.pc = 0 ∧
        ∃ v, t.frame.regs 0 = some v ∧ s.frame.regs 0 = some v) ∨
      (t.frame.point.pc = 2 ∧ s.frame.point.pc = 1 ∧
        ∃ v, t.frame.regs 0 = some v ∧ s.frame.regs 0 = some v ∧
             t.frame.regs 1 = some v ∧ s.frame.regs 1 = some v) ∨
      (t.frame.point.pc = 3 ∧ s.frame.point.pc = 4 ∧
        ∃ v, t.frame.regs 1 = some v ∧ s.frame.regs 1 = some v)
    | .inlined =>
      t.frame.point.pc = 1 ∧ s.frame.point.pc = 1 ∧
      ∃ v, t.frame.regs 0 = some v ∧ s.frame.regs 0 = some v ∧
           t.frame.regs 1 = some v ∧ s.frame.regs 1 = some v
  stepRank _ _ := 0
  stepBound := 1
  stepRank_le _ := by omega
  disjoint := by
    rintro t s ⟨_, _, _, _, _, _, _, _, hin, _⟩ ⟨_, _, _, _, _, _, _, _, hout⟩
    rcases hout with ⟨hpct, _⟩ | ⟨hpct, _⟩ | ⟨hpct, _⟩ <;> omega
  outside_step := by
    rintro t s out t' ⟨hmt, hms, hst, hss, hht, hhs, hpw, hph, hcase⟩ hstep
    rcases hcase with ⟨hpct, hpcs, v, hvt, hvs⟩ | ⟨hpct, hpcs, v, hvt0, hvs0, hvt1, hvs1⟩ |
      ⟨hpct, hpcs, v, hvt1, hvs1⟩
    · -- PC 0 (`.outside → .inlined`): target `move`; source `callDirect 2` + `move` + `ret` (`n = 3`)
      have hblkT : (inlineBimodalLoopTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.prim ⟨.move, [.param 1], [1], none⟩) := by
        simp [inlineBimodalLoopTarget, hmt, hpct]
      have hreadsT : [Operand.param 1].mapM (Operand.read t.frame.regs) = some [v] := by
        simp [Operand.read, hvt]
      simp only [FullSsa.step, hblkT, exec, execPrim, hreadsT, Prim.eval,
        bindResults, List.length_cons, List.length_nil] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      have hblkS0 : (inlineBimodalLoopSource.blocks s.currentModule)[s.frame.point.pc]? =
          some (.control (.callDirect 2 [.param 1] (.keep 1))) := by
        simp [inlineBimodalLoopSource, hms, hpcs]
      have hargsS : [Operand.param 1].mapM (Operand.read s.frame.regs) = some [v] := by
        simp [Operand.read, hvs]
      let s1 : State World :=
        ⟨⟨⟨s.frame.point.modAtom, 2⟩, fun reg => ([v])[reg]?, [], none⟩,
         [⟨s.advance.frame, 1, none, none⟩],
         { s.process with reds := (Spec.charge runtime.sliceReds s.process.reds 1).2 }⟩
      have hs1 : FullSsa.step runtime inlineBimodalLoopSource s =
          .next (Spec.charge runtime.sliceReds s.process.reds 1).1 s1 := by
        rw [FullSsa.step, hblkS0]
        simp [exec, execTerm, hargsS, callLocal, enterCall, State.charge, State.currentModule,
          State.advance, State.atPc, TracedStep.prepend, hss, s1]
      have hblkS1 : (inlineBimodalLoopSource.blocks s1.currentModule)[s1.frame.point.pc]? =
          some (.prim ⟨.move, [.param 1], [1], none⟩) := by
        have hmod1 : s1.currentModule = 0 := hms
        simp [inlineBimodalLoopSource, hmod1, s1]
      have hreadsS1 : [Operand.param 1].mapM (Operand.read s1.frame.regs) = some [v] := by
        simp [Operand.read, s1]
      let s2 : State World := s1.advance.withRegs (s1.frame.regs.write 1 v)
      have hs2 : FullSsa.step runtime inlineBimodalLoopSource s1 = .next [] s2 := by
        rw [FullSsa.step, hblkS1]
        simp [exec, execPrim, hreadsS1, Prim.eval, bindResults, s2]
      have hblkS2 : (inlineBimodalLoopSource.blocks s2.currentModule)[s2.frame.point.pc]? =
          some (.control (.ret (.param 2))) := by
        have hmod2 : s2.currentModule = 0 := hms
        have hpc2 : s2.frame.point.pc = 3 := rfl
        simp [inlineBimodalLoopSource, hmod2, hpc2]
      have hretS2 : (Operand.param 2).read s2.frame.regs = some v := by
        simp [Operand.read, s2, State.advance, State.withRegs, RegFile.write]
      let s3 : State World :=
        ⟨{ s.advance.frame with regs := s.advance.frame.regs.write 1 v }, [], s1.process⟩
      have hs3 : FullSsa.step runtime inlineBimodalLoopSource s2 = .next [] s3 := by
        rw [FullSsa.step, hblkS2]
        simp only [exec, execTerm, hretS2, returnValue, returnValues]
        rfl
      have hseg : Segment (FullSsa.step runtime inlineBimodalLoopSource) s 3
          ((Spec.charge runtime.sliceReds s.process.reds 1).1 ++ ([] ++ ([] ++ []))) s3 :=
        Segment.cons hs1 (Segment.cons hs2 (Segment.cons hs3 (Segment.nil _)))
      have hobs : eraseRuntimeEvents
          ((Spec.charge runtime.sliceReds s.process.reds 1).1 ++ ([] ++ ([] ++ []))) =
          eraseRuntimeEvents [] := by
        simp only [List.append_nil]
        exact eraseRuntimeEvents_charge_fst _ _ _
      refine ⟨3, _, s3, hseg, hobs, Or.inl ⟨by omega, Or.inr
        ⟨hmt, hms, hst, rfl, hht, hhs, hpw, hph, ?_, ?_, v, ?_, ?_, ?_, ?_⟩⟩⟩
      · change t.frame.point.pc + 1 = 1; omega
      · change s.frame.point.pc + 1 = 1; omega
      · simp [State.advance, State.withRegs, RegFile.write, hvt]
      · simp [s3, State.advance, State.atPc, RegFile.write, hvs]
      · simp [State.advance, State.withRegs, RegFile.write]
      · simp [s3, RegFile.write]
    · -- Target PC 2 / Source PC 1: `condBr (.param 2)` (conditional back-edge when `v = .bool true`!)
      have hblkT : (inlineBimodalLoopTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.condBr (.param 2) ⟨0, []⟩ ⟨3, []⟩)) := by
        simp [inlineBimodalLoopTarget, hmt, hpct]
      have hblkS : (inlineBimodalLoopSource.blocks s.currentModule)[s.frame.point.pc]? =
          some (.control (.condBr (.param 2) ⟨0, []⟩ ⟨4, []⟩)) := by
        simp [inlineBimodalLoopSource, hms, hpcs]
      have hreadT : (Operand.param 2).read t.frame.regs = some v := by simp [Operand.read, hvt1]
      have hreadS : (Operand.param 2).read s.frame.regs = some v := by simp [Operand.read, hvs1]
      simp only [FullSsa.step, hblkT, exec, execTerm, hreadT] at hstep
      cases v <;> simp only [reduceCtorEq] at hstep
      case bool b =>
        cases b with
        | true =>
          have hleT : 0 ≤ t.frame.point.pc := Nat.zero_le _
          have hleS : 0 ≤ s.frame.point.pc := Nat.zero_le _
          simp only [↓reduceIte, execEdge, List.mapM_nil, Option.pure_def, List.foldl_nil,
            jump, hleT, State.withRegs, State.charge, TracedStep.next.injEq] at hstep
          obtain ⟨rfl, rfl⟩ := hstep
          have hsstep : FullSsa.step runtime inlineBimodalLoopSource s =
              .next (Spec.charge runtime.sliceReds s.process.reds 1).1
                ((s.charge runtime 1).2.atPc 0) := by
            simp [FullSsa.step, hblkS, exec, execTerm, hreadS, execEdge, jump, hleS,
              State.withRegs, State.charge]
          refine ⟨1, _ ++ [], _, Segment.cons hsstep (Segment.nil _), ?_,
            Or.inl ⟨by omega, Or.inl ⟨hmt, hms, hst, hss, hht, hhs, hpw, hph,
              Or.inl ⟨rfl, rfl, .bool true, hvt0, hvs0⟩⟩⟩⟩
          simp only [List.append_nil]
          exact (eraseRuntimeEvents_charge_fst _ _ _).trans (eraseRuntimeEvents_charge_fst _ _ _).symm
        | false =>
          have hnotleT : ¬(3 ≤ t.frame.point.pc) := by omega
          have hnotleS : ¬(4 ≤ s.frame.point.pc) := by omega
          simp only [Bool.false_eq_true, ↓reduceIte, execEdge, List.mapM_nil, Option.pure_def,
            List.foldl_nil, jump, hnotleT, State.withRegs, TracedStep.next.injEq] at hstep
          obtain ⟨rfl, rfl⟩ := hstep
          have hsstep : FullSsa.step runtime inlineBimodalLoopSource s = .next [] (s.atPc 4) := by
            simp [FullSsa.step, hblkS, exec, execTerm, hreadS, execEdge, jump, hnotleS, State.withRegs]
          exact ⟨1, [] ++ [], _, Segment.cons hsstep (Segment.nil _), rfl,
            Or.inl ⟨by omega, Or.inl ⟨hmt, hms, hst, hss, hht, hhs, hpw, hph,
              Or.inr (Or.inr ⟨rfl, rfl, .bool false, hvt1, hvs1⟩)⟩⟩⟩
    · -- Target PC 3: `ret (.param 2)` with `t.stack = []` never produces `.next`
      have hblkT : (inlineBimodalLoopTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.ret (.param 2))) := by simp [inlineBimodalLoopTarget, hmt, hpct]
      simp only [FullSsa.step, hblkT, exec, execTerm, Operand.read, hvt1,
        returnValue, returnValues, hst] at hstep
      cases hstep
  outside_done := by
    rintro t s out final ⟨hmt, hms, hst, hss, hht, hhs, hpw, hph, hcase⟩ hstep
    rcases hcase with ⟨hpct, _, v, hvt, _⟩ | ⟨hpct, _, v, _, _, hvt1, _⟩ |
      ⟨hpct, hpcs, v, hvt1, hvs1⟩
    · have hblkT : (inlineBimodalLoopTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.prim ⟨.move, [.param 1], [1], none⟩) := by
        simp [inlineBimodalLoopTarget, hmt, hpct]
      have hreadsT : [Operand.param 1].mapM (Operand.read t.frame.regs) = some [v] := by
        simp [Operand.read, hvt]
      simp [FullSsa.step, hblkT, exec, execPrim, hreadsT, Prim.eval, bindResults] at hstep
    · have hblkT : (inlineBimodalLoopTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.condBr (.param 2) ⟨0, []⟩ ⟨3, []⟩)) := by
        simp [inlineBimodalLoopTarget, hmt, hpct]
      have hreadT : (Operand.param 2).read t.frame.regs = some v := by simp [Operand.read, hvt1]
      simp only [FullSsa.step, hblkT, exec, execTerm, hreadT] at hstep
      cases hv : v <;> simp only [hv, reduceCtorEq] at hstep
      case bool b =>
        cases b <;> simp [execEdge, jump, State.withRegs, hpct] at hstep
    · have hblkT : (inlineBimodalLoopTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.ret (.param 2))) := by simp [inlineBimodalLoopTarget, hmt, hpct]
      have hblkS : (inlineBimodalLoopSource.blocks s.currentModule)[s.frame.point.pc]? =
          some (.control (.ret (.param 2))) := by simp [inlineBimodalLoopSource, hms, hpcs]
      simp only [FullSsa.step, hblkT, exec, execTerm, Operand.read, hvt1,
        returnValue, returnValues, hst] at hstep
      exact ⟨0, [], out, s, Segment.nil _, by
        simp only [FullSsa.step, hblkS, exec, execTerm, Operand.read, hvs1,
          returnValue, returnValues, hss]
        exact hstep, rfl⟩
  outside_blocked := by
    rintro t s out t' ⟨hmt, _, hst, _, _, _, _, _, hcase⟩ hstep
    rcases hcase with ⟨hpct, _, v, hvt, _⟩ | ⟨hpct, _, v, _, _, hvt1, _⟩ | ⟨hpct, _, v, hvt1, _⟩
    · have hblkT : (inlineBimodalLoopTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.prim ⟨.move, [.param 1], [1], none⟩) := by
        simp [inlineBimodalLoopTarget, hmt, hpct]
      have hreadsT : [Operand.param 1].mapM (Operand.read t.frame.regs) = some [v] := by
        simp [Operand.read, hvt]
      simp [FullSsa.step, hblkT, exec, execPrim, hreadsT, Prim.eval, bindResults] at hstep
    · have hblkT : (inlineBimodalLoopTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.condBr (.param 2) ⟨0, []⟩ ⟨3, []⟩)) := by
        simp [inlineBimodalLoopTarget, hmt, hpct]
      have hreadT : (Operand.param 2).read t.frame.regs = some v := by simp [Operand.read, hvt1]
      simp only [FullSsa.step, hblkT, exec, execTerm, hreadT] at hstep
      cases hv : v <;> simp only [hv, reduceCtorEq] at hstep
      case bool b =>
        cases b <;> simp [execEdge, jump, State.withRegs, hpct] at hstep
    · have hblkT : (inlineBimodalLoopTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.ret (.param 2))) := by simp [inlineBimodalLoopTarget, hmt, hpct]
      simp [FullSsa.step, hblkT, exec, execTerm, Operand.read, hvt1,
        returnValue, returnValues, hst] at hstep
  inlined_step := by
    rintro t s out t' ⟨hmt, hms, hst, hss, hht, hhs, hpw, hph, hpct, hpcs, v, hvt0, hvs0, hvt1, hvs1⟩ hstep
    -- Target PC 1 (`branch 2`): silent `n = 0` CFG exit jump transitioning `.inlined → .outside` (`inlineTierOf` `1 → 0`)
    have hblkT : (inlineBimodalLoopTarget.blocks t.currentModule)[t.frame.point.pc]? =
        some (.control (.branch 2)) := by simp [inlineBimodalLoopTarget, hmt, hpct]
    have hnotleT : ¬(2 ≤ t.frame.point.pc) := by omega
    simp only [FullSsa.step, hblkT, exec, execTerm, jump, hnotleT, ↓reduceIte,
      TracedStep.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    exact ⟨0, [], s, Segment.nil s, rfl, Or.inr (Or.inr ⟨rfl,
      ⟨hmt, hms, hst, hss, hht, hhs, hpw, hph, Or.inr (Or.inl ⟨rfl, hpcs, v, hvt0, hvs0, hvt1, hvs1⟩)⟩⟩)⟩
  inlined_done := by
    rintro t s out final ⟨hmt, _, _, _, _, _, _, _, hpct, _⟩ hstep
    have hblkT : (inlineBimodalLoopTarget.blocks t.currentModule)[t.frame.point.pc]? =
        some (.control (.branch 2)) := by simp [inlineBimodalLoopTarget, hmt, hpct]
    have hnotleT : ¬(2 ≤ t.frame.point.pc) := by omega
    simp [FullSsa.step, hblkT, exec, execTerm, jump, hnotleT] at hstep
  inlined_blocked := by
    rintro t s out t' ⟨hmt, _, _, _, _, _, _, _, hpct, _⟩ hstep
    have hblkT : (inlineBimodalLoopTarget.blocks t.currentModule)[t.frame.point.pc]? =
        some (.control (.branch 2)) := by simp [inlineBimodalLoopTarget, hmt, hpct]
    have hnotleT : ¬(2 ≤ t.frame.point.pc) := by omega
    simp [FullSsa.step, hblkT, exec, execTerm, jump, hnotleT] at hstep

private def loopRedsAt (slice init : Nat) : Nat → Nat
  | 0 => init
  | k + 1 => (Spec.charge slice (loopRedsAt slice init k) 1).2

/-- Explicit construction of a genuine `InfiniteRun` of `inlineBimodalLoopTarget`
from `State.initial ⟨0, 0⟩ process [.bool true]`, proving that the `InfiniteRun`
premise of `inlineBimodalLoop_infiniteRun_refines` is non-vacuously inhabited! -/
theorem inlineBimodalLoop_target_infiniteRun_exists {World : Type} (runtime : Runtime World)
    (process : Process World) :
    ∃ states events,
      InfiniteRun (FullSsa.step runtime inlineBimodalLoopTarget)
        (State.initial ⟨0, 0⟩ process [.bool true]) states events := by
  let procAt (k : Nat) : Process World := { process with reds := loopRedsAt runtime.sliceReds process.reds k }
  let regs0 : RegFile := fun i => ([FullVal.bool true])[i]?
  let regs1 : RegFile := regs0.write 1 (.bool true)
  let stateAt : Nat → State World := fun n =>
    match n % 3 with
    | 0 =>
      let r := if n = 0 then regs0 else regs1
      ⟨⟨⟨0, 0⟩, r, [], none⟩, [], procAt (n / 3)⟩
    | 1 =>
      ⟨⟨⟨0, 1⟩, regs1, [], none⟩, [], procAt (n / 3)⟩
    | _ =>
      ⟨⟨⟨0, 2⟩, regs1, [], none⟩, [], procAt (n / 3)⟩
  let eventAt : Nat → Trace := fun n =>
    match n % 3 with
    | 2 => (Spec.charge runtime.sliceReds (loopRedsAt runtime.sliceReds process.reds (n / 3)) 1).1
    | _ => []
  refine ⟨stateAt, eventAt, rfl, fun n => ?_⟩
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hmod1 : (n + 1) % 3 = 1 := by omega
    have hdiv1 : (n + 1) / 3 = n / 3 := by omega
    have hreg0 : (if n = 0 then regs0 else regs1) 0 = some (.bool true) := by
      split <;> simp [regs0, regs1, RegFile.write]
    have hwrite : (if n = 0 then regs0 else regs1).write 1 (.bool true) = regs1 := by
      funext i
      split
      · rfl
      · by_cases hi : i = 1
        · subst hi; simp [regs1, RegFile.write]
        · simp [regs1, RegFile.write, hi]
    simp only [stateAt, eventAt, h0, hmod1, hdiv1]
    have hblk : (inlineBimodalLoopTarget.blocks 0)[0]? =
        some (.prim ⟨.move, [.param 1], [1], none⟩) := rfl
    have hreads : [Operand.param 1].mapM (Operand.read (if n = 0 then regs0 else regs1)) =
        some [.bool true] := by simp [Operand.read, hreg0]
    simp only [FullSsa.step, State.currentModule, hblk, exec, execPrim, hreads, Prim.eval,
      bindResults, List.length_cons, List.length_nil, State.advance, State.atPc, State.withRegs]
    simp [hwrite]
  · have hmod1 : (n + 1) % 3 = 2 := by omega
    have hdiv1 : (n + 1) / 3 = n / 3 := by omega
    simp only [stateAt, eventAt, h1, hmod1, hdiv1]
    have hblk : (inlineBimodalLoopTarget.blocks 0)[1]? = some (.control (.branch 2)) := rfl
    simp [FullSsa.step, State.currentModule, hblk, exec, execTerm, jump, State.atPc]
  · have hmod1 : (n + 1) % 3 = 0 := by omega
    have hdiv1 : (n + 1) / 3 = n / 3 + 1 := by omega
    have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
    simp only [stateAt, eventAt, h2, hmod1, hdiv1, hne, ↓reduceIte]
    have hblk : (inlineBimodalLoopTarget.blocks 0)[2]? =
        some (.control (.condBr (.param 2) ⟨0, []⟩ ⟨3, []⟩)) := rfl
    have hread : (Operand.param 2).read regs1 = some (.bool true) := by
      simp [Operand.read, regs1, RegFile.write]
    simp [FullSsa.step, State.currentModule, hblk, exec, execTerm, hread,
      execEdge, jump, State.withRegs, State.charge, State.atPc, procAt, loopRedsAt]

/-- Concrete finite `ObservableTraceRefines` witness for the bimodal looping program. -/
theorem inlineBimodalLoop_observableTraceRefines {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal) :
    let s₀ := State.initial ⟨0, 0⟩ process [arg]
    ObservableTraceRefines (executionTraces runtime inlineBimodalLoopTarget s₀)
      (executionTraces runtime inlineBimodalLoopSource s₀) :=
  (inlineBimodalLoopPlan runtime).observableTraceRefines (m₀ := .outside)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, arg, rfl, rfl⟩⟩

/-- Concrete non-vacuous infinite-run refinement witness: starting from
`arg = .bool true`, `inlineBimodalLoopTarget` genuinely has an infinite run
(via `inlineBimodalLoop_target_infiniteRun_exists`), and `inlineBimodalLoopSource`
has a matching infinite run with the exact same `VisiblePrefix` set. -/
theorem inlineBimodalLoop_nonvacuous_infiniteRun_refines {World : Type} (runtime : Runtime World)
    (process : Process World) :
    ∃ targetStates targetEvents sourceStates sourceEvents,
      InfiniteRun (FullSsa.step runtime inlineBimodalLoopTarget)
        (State.initial ⟨0, 0⟩ process [.bool true]) targetStates targetEvents ∧
      InfiniteRun (FullSsa.step runtime inlineBimodalLoopSource)
        (State.initial ⟨0, 0⟩ process [.bool true]) sourceStates sourceEvents ∧
      ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix targetEvents visible := by
  obtain ⟨targetStates, targetEvents, hinf⟩ :=
    inlineBimodalLoop_target_infiniteRun_exists runtime process
  obtain ⟨sourceStates, sourceEvents, hsrc, hvis⟩ :=
    (inlineBimodalLoopPlan runtime).infiniteRun_refines (m₀ := .outside)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, .bool true, rfl, rfl⟩⟩ hinf
  exact ⟨targetStates, targetEvents, sourceStates, sourceEvents, hinf, hsrc, hvis⟩

end BeamcProofs.Opt.FullPassSound.InlineStuttering
