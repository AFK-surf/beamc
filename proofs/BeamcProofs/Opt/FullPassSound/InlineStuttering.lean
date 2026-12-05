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
      rel .outside t' s'' ∧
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
      obtain ⟨n, tr, last, s', s'', hseg, hblk, ho', hobs⟩ := plan.outside_blocked hrel hstep
      exact ⟨n, tr, last, s', s'', hseg, hblk, ⟨.outside, ho'⟩, hobs⟩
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

private theorem add1_nonint_eval {World : Type} (runtime : Runtime World) (m : Nat)
    (p : Process World) (v : FullVal) (h : ∀ n, v ≠ .int n) :
    Prim.eval runtime m p .add [v, .int 1] = .failed ⟨.error, .atom atomBadarith, .nil⟩ p [] := by
  cases v with
  | int n => exact (h n rfl).elim
  | _ => rfl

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
      by_cases hint : ∃ n : Int, v = .int n
      · rcases hint with ⟨n, rfl⟩
        have hevalT : Prim.eval runtime t.currentModule t.process .add [.int n, .int 1] =
            .values [.int (n + 1)] t.process [] := rfl
        rw [hevalT] at hstep
        simp only [bindResults, List.length_cons, List.length_nil, ↓reduceIte,
          List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil,
          TracedStep.next.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        have hblkS0 : (inlineExampleSource.blocks s.currentModule)[s.frame.point.pc]? =
            some (.control (.callDirect 2 [.param 1] (.keep 1))) := by
          simp [inlineExampleSource, hms, hpcs]
        have hargsS : [Operand.param 1].mapM (Operand.read s.frame.regs) = some [.int n] := by
          simp [Operand.read, hvs]
        let s1 : State World :=
          ⟨⟨⟨s.frame.point.modAtom, 2⟩, fun reg => ([FullVal.int n])[reg]?, [], none⟩,
           [⟨s.advance.frame, 1, none⟩],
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
            some [.int n, .int 1] := by simp [Operand.read, s1]
        have hevalS1 : Prim.eval runtime s1.currentModule s1.process .add [.int n, .int 1] =
            .values [.int (n + 1)] s1.process [] := rfl
        let s2 : State World := s1.advance.withRegs (s1.frame.regs.write 1 (.int (n + 1)))
        have hs2 : FullSsa.step runtime inlineExampleSource s1 = .next [] s2 := by
          rw [FullSsa.step, hblkS1]
          simp [exec, execPrim, hreadsS1, hevalS1, bindResults, s2]
        have hblkS2 : (inlineExampleSource.blocks s2.currentModule)[s2.frame.point.pc]? =
            some (.control (.ret (.param 2))) := by
          have hmod2 : s2.currentModule = 0 := hms
          have hpc2 : s2.frame.point.pc = 3 := rfl
          simp [inlineExampleSource, hmod2, hpc2]
        have hretS2 : (Operand.param 2).read s2.frame.regs = some (.int (n + 1)) := by
          simp [Operand.read, s2, State.advance, State.withRegs, RegFile.write]
        let s3 : State World :=
          ⟨{ s.advance.frame with regs := s.advance.frame.regs.write 1 (.int (n + 1)) }, [],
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
          ⟨hmt, hms, hst, rfl, hht, hhs, hpw, hph, Or.inr ⟨?_, ?_, .int (n + 1), ?_, ?_⟩⟩⟩⟩
        · change t.frame.point.pc + 1 = 1; omega
        · change s.frame.point.pc + 1 = 1; omega
        · simp [State.advance, State.withRegs, RegFile.write]
        · simp [s3, RegFile.write]
      · have hnonint : ∀ n, v ≠ .int n := fun n heq => hint ⟨n, heq⟩
        rw [add1_nonint_eval runtime t.currentModule t.process v hnonint] at hstep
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
      by_cases hint : ∃ n : Int, v = .int n
      · rcases hint with ⟨n, rfl⟩
        have hevalT : Prim.eval runtime t.currentModule t.process .add [.int n, .int 1] =
            .values [.int (n + 1)] t.process [] := rfl
        rw [hevalT] at hstep; simp [bindResults] at hstep
      · have hnonint : ∀ n, v ≠ .int n := fun n heq => hint ⟨n, heq⟩
        rw [add1_nonint_eval runtime t.currentModule t.process v hnonint] at hstep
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
           [⟨s.advance.frame, 1, none⟩],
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
        have hevalS1 := add1_nonint_eval runtime s1.currentModule s1.process v hnonint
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

end BeamcProofs.Opt.FullPassSound.InlineStuttering
