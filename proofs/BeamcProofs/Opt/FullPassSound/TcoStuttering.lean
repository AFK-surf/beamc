import BeamcProofs.Opt.FullPassSound.Tco
import BeamcProofs.Opt.FullPassSound.Stuttering

/-! # General Symbolic `StutteringSimulation` & `InfiniteRun` Soundness for TCO

Extends `FullPassSound/Tco.lean` from finite-only `ExternalTraceRefines` to
universal finite `ObservableTraceRefines` AND infinite `InfiniteRun` /
`VisiblePrefix` preservation (including infinite tail recursion with constant
stack space) — with **zero `cbv`**.

## Key Results
1. **`eliminateLocalTailCalls_stutteringSimulation`** /
   **`eliminateLocalTailCalls_infiniteRun_refines`**:
   unconditional 1-to-1 `StutteringSimulation` for `eliminateLocalTailCalls`
   over arbitrary `Program`, `Runtime World`, and `State World`.
2. **`TailReturnStack` & `TcoPlan` (`TcoPlan.unwind_tailStack` →
   `TcoPlan.stutteringSimulation` → `observableTraceRefines` +
   `infiniteRun_refines`)**:
   general symbolic stuttering simulation for tail-call conversion
   (`callDirect target args (.keep dst)` + `ret (.param (dst + 1))` →
   `callDirect target args .tail` / `reenterLocal target args`), where `target`
   reuses the current frame and `source` carries an arbitrary `k`-deep
   `TailReturnStack` of pending tail-return continuation frames that
   `TcoPlan.unwind_tailStack` unwinds generically in `k` silent steps before
   emitting the final `.done` return event.
3. **Zero-`cbv` non-vacuity witness (`tcoExamplePlan`)**:
   instantiates `TcoPlan` on a concrete self-recursive tail-call `FullSsa`
   program pair (`tcoExampleSource` with `callDirect 0 ... (.keep 0); ret (.param 1)`
   vs `tcoExampleTarget` with `reenterLocal 0 ...`, real PC deletion/shift
   and zero frame growth), proving both finite `ObservableTraceRefines` and
   infinite tail-recursion `InfiniteRun` / `VisiblePrefix` preservation for
   arbitrary `World` and `Runtime World` without any manual stack-unwinding
   induction.
-/

namespace BeamcProofs.Opt.FullPassSound.TcoStuttering

open Spec FullMachine FullSsa

/-! ## Section 1: Unconditional `StutteringSimulation` for `eliminateLocalTailCalls` -/

/-- Exact 1-to-1 `StutteringSimulation` for `eliminateLocalTailCalls` over
arbitrary `Program` and `Runtime World`. -/
def eliminateLocalTailCalls_stutteringSimulation {World : Type}
    (runtime : Runtime World) (program : Program) :
    StutteringSimulation (FullSsa.step runtime (eliminateLocalTailCalls program))
      (FullSsa.step runtime program) where
  related t s := t = s
  rank _ _ := 0
  continuing := by
    rintro t s rfl out t' hstep
    rw [eliminateLocalTailCalls_step] at hstep
    exact ⟨1, out ++ [], t', Segment.cons hstep (Segment.nil _), rfl, by simp, fun h => by cases h⟩
  finished := by
    rintro t s rfl out final hstep
    rw [eliminateLocalTailCalls_step] at hstep
    exact ⟨0, [], out, t, Segment.nil _, hstep, rfl⟩
  suspended := by
    rintro t s rfl out t' hstep
    rw [eliminateLocalTailCalls_step] at hstep
    exact ⟨0, [], out, t, t', Segment.nil _, hstep, rfl, rfl⟩

theorem eliminateLocalTailCalls_observableTraceRefines {World : Type}
    (runtime : Runtime World) (program : Program) (s₀ : State World) :
    ObservableTraceRefines (executionTraces runtime (eliminateLocalTailCalls program) s₀)
      (executionTraces runtime program s₀) :=
  (eliminateLocalTailCalls_stutteringSimulation runtime program).finite rfl

theorem eliminateLocalTailCalls_infiniteRun_refines {World : Type}
    (runtime : Runtime World) (program : Program) (s₀ : State World)
    {states : Nat → State World} {events : Nat → Trace}
    (hinf : InfiniteRun (FullSsa.step runtime (eliminateLocalTailCalls program)) s₀ states events) :
    ∃ sourceStates sourceEvents,
      InfiniteRun (FullSsa.step runtime program) s₀ sourceStates sourceEvents ∧
      ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix events visible :=
  (eliminateLocalTailCalls_stutteringSimulation runtime program).infinite rfl hinf

/-! ## Section 2: General `TailReturnStack` & `TcoPlan` (`call + ret → tailCall`) -/

/-- Generic predicate characterizing a stack of `k ≥ 0` pending tail-return
continuation frames, each satisfying `isTailFrame`. -/
def TailReturnStack (isTailFrame : Continuation → Prop) : List Continuation → Prop
  | [] => True
  | c :: rest => isTailFrame c ∧ TailReturnStack isTailFrame rest

/-- General structural contract for converting non-tail `callDirect ... (.keep dst)`
followed by `ret (.param (dst + 1))` into a tail call (`reenterLocal` /
`callDirect ... .tail`) on arbitrary `(source target : FullSsa.Program)`.

Unlike a bare `StutteringSimulation`, `TcoPlan` explicitly factors out the
tail-return stack unwinding discipline:
- `isTailFrame` characterizes a single pending tail-return continuation frame on
  `source`'s stack (`TailReturnStack isTailFrame s.stack`).
- `returningFrame frame v` characterizes a `source` frame poised to return `v`.
- `tailFrame_unwind` specifies that a `returningFrame` with a top `isTailFrame`
  continuation silently pops it in 1 step into another `returningFrame` for `v`.
- `baseFrame_return` specifies that a `returningFrame` with empty stack emits
  `.done [.evReturn v] (.returned v)`.
- `TcoPlan.unwind_tailStack` derives the `k`-step silent unwinding `Segment`
  ONCE generically for every `TcoPlan` instance! -/
structure TcoPlan {World : Type} (runtime : Runtime World)
    (source target : Program) where
  isTailFrame : Continuation → Prop
  returningFrame : Frame → FullVal → Prop
  rel : State World → State World → Prop
  rank : State World → State World → Nat
  rel_tailStack : ∀ {t s}, rel t s → TailReturnStack isTailFrame s.stack
  tailFrame_unwind : ∀ {frame : Frame} {c : Continuation} {rest : List Continuation}
    {proc : Process World} {v : FullVal},
    returningFrame frame v → isTailFrame c →
    ∃ nextFrame,
      FullSsa.step runtime source ⟨frame, c :: rest, proc⟩ = .next [] ⟨nextFrame, rest, proc⟩ ∧
      returningFrame nextFrame v
  baseFrame_return : ∀ {frame : Frame} {proc : Process World} {v : FullVal},
    returningFrame frame v →
    FullSsa.step runtime source ⟨frame, [], proc⟩ = .done [.evReturn v] (.returned v)
  step_sim : ∀ {t s out t'}, rel t s →
    FullSsa.step runtime target t = .next out t' →
    ∃ n tr s', Segment (FullSsa.step runtime source) s n tr s' ∧
      rel t' s' ∧
      eraseInternalEvents tr = eraseInternalEvents out ∧
      (n = 0 → rank t' s' < rank t s)
  done_classify : ∀ {t s out final}, rel t s →
    FullSsa.step runtime target t = .done out final →
    (∃ v, out = [.evReturn v] ∧ final = .returned v ∧ returningFrame s.frame v) ∨
    (∃ n tr last s', Segment (FullSsa.step runtime source) s n tr s' ∧
      FullSsa.step runtime source s' = .done last final ∧
      eraseInternalEvents (tr ++ last) = eraseInternalEvents out)
  blocked_sim : ∀ {t s out t'}, rel t s →
    FullSsa.step runtime target t = .blocked out t' →
    ∃ n tr last s' s'', Segment (FullSsa.step runtime source) s n tr s' ∧
      FullSsa.step runtime source s' = .blocked last s'' ∧
      rel t' s'' ∧
      eraseInternalEvents (tr ++ last) = eraseInternalEvents out

/-- Generic `k`-step silent tail-return stack unwinding theorem for any `TcoPlan`:
unwinds all `k` pending `isTailFrame` frames in `k` silent (`[]`) steps and
terminates with `.done [.evReturn v] (.returned v)`. -/
theorem TcoPlan.unwind_tailStack {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : TcoPlan runtime source target)
    (proc : Process World) (v : FullVal) (stack : List Continuation)
    (hstk : TailReturnStack plan.isTailFrame stack)
    (frame : Frame) (hret : plan.returningFrame frame v) :
    ∃ n tr s',
      Segment (FullSsa.step runtime source) ⟨frame, stack, proc⟩ n tr s' ∧
      FullSsa.step runtime source s' = .done [.evReturn v] (.returned v) ∧
      eraseInternalEvents (tr ++ [.evReturn v]) = eraseInternalEvents [.evReturn v] := by
  induction stack generalizing frame with
  | nil =>
    exact ⟨0, [], ⟨frame, [], proc⟩, Segment.nil _, plan.baseFrame_return hret, rfl⟩
  | cons c rest ih =>
    rcases hstk with ⟨hc, hrest⟩
    obtain ⟨nextFrame, hstep1, hnext⟩ := plan.tailFrame_unwind hret hc
    obtain ⟨n, tr, s', hseg, hdone, hobs⟩ := ih hrest nextFrame hnext
    exact ⟨n + 1, [] ++ tr, s', Segment.cons hstep1 hseg, hdone, by simpa using hobs⟩

def TcoPlan.stutteringSimulation {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : TcoPlan runtime source target) :
    StutteringSimulation (FullSsa.step runtime target) (FullSsa.step runtime source) where
  related := plan.rel
  rank := plan.rank
  continuing := fun {_ _} hrel {_ _} hstep => plan.step_sim hrel hstep
  finished := by
    intro t s hrel out final hstep
    rcases plan.done_classify hrel hstep with ⟨v, rfl, rfl, hret⟩ | hdirect
    · obtain ⟨n, tr, s', hseg, hdone, hobs⟩ :=
        plan.unwind_tailStack s.process v s.stack (plan.rel_tailStack hrel) s.frame hret
      exact ⟨n, tr, [.evReturn v], s', hseg, hdone, hobs⟩
    · exact hdirect
  suspended := fun {_ _} hrel {_ _} hstep => plan.blocked_sim hrel hstep

theorem TcoPlan.observableTraceRefines {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : TcoPlan runtime source target)
    {t₀ s₀ : State World} (hinit : plan.rel t₀ s₀) :
    ObservableTraceRefines (executionTraces runtime target t₀)
      (executionTraces runtime source s₀) :=
  plan.stutteringSimulation.finite hinit

theorem TcoPlan.infiniteRun_refines {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : TcoPlan runtime source target)
    {t₀ s₀ : State World} (hinit : plan.rel t₀ s₀)
    {states : Nat → State World} {events : Nat → Trace}
    (hinf : InfiniteRun (FullSsa.step runtime target) t₀ states events) :
    ∃ sourceStates sourceEvents,
      InfiniteRun (FullSsa.step runtime source) s₀ sourceStates sourceEvents ∧
      ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix events visible :=
  plan.stutteringSimulation.infinite hinit hinf

/-! ## Section 3: Zero-`cbv` Non-Vacuity Witness (Self-Recursive Tail-Call Conversion + Stack Unwind) -/

/-- Source program with non-tail self-recursion:
- PC 0: `condBr (.param 2) ⟨1, []⟩ ⟨3, []⟩` (if `r1 = true`, recurse; else return `r0`)
- PC 1: `callDirect 0 [.param 1, .param 2] (.keep 0)` (pushes return frame at PC 2!)
- PC 2: `ret (.param 1)` (returns `r0` from the recursive call)
- PC 3: `ret (.param 1)` (base-case return of `r0`) -/
def tcoExampleSource : Program where
  blocks m :=
    if m = 0 then
      #[ .control (.condBr (.param 2) ⟨1, []⟩ ⟨3, []⟩),
         .control (.callDirect 0 [.param 1, .param 2] (.keep 0)),
         .control (.ret (.param 1)),
         .control (.ret (.param 1)) ]
    else #[]
  exports _ _ _ := .undefined

/-- Target program after real TCO (deleting PC 2 `ret` and shifting PC 3 → PC 2):
- PC 0: `condBr (.param 2) ⟨1, []⟩ ⟨2, []⟩`
- PC 1: `reenterLocal 0 [.param 1, .param 2]` (tail call: constant stack!)
- PC 2: `ret (.param 1)` -/
def tcoExampleTarget : Program where
  blocks m :=
    if m = 0 then
      #[ .control (.condBr (.param 2) ⟨1, []⟩ ⟨2, []⟩),
         .control (.reenterLocal 0 [.param 1, .param 2]),
         .control (.ret (.param 1)) ]
    else #[]
  exports _ _ _ := .undefined

/-- Tail continuation predicate shared across `tcoExamplePlan`. -/
abbrev tcoExampleTailFrame (c : Continuation) : Prop :=
  c.frame.point = ⟨0, 2⟩ ∧ c.dst = 0 ∧ c.workerDsts = none

/-- Non-vacuity witness: `tcoExampleSource → tcoExampleTarget` instantiates
`TcoPlan` for every `World` and `Runtime World` with zero `cbv`, reusing
`TcoPlan.unwind_tailStack` for arbitrary `k`-deep continuation stacks and
covering infinite tail recursion (`r1 = true`, constant stack vs growing stack). -/
def tcoExamplePlan {World : Type} (runtime : Runtime World) :
    TcoPlan runtime tcoExampleSource tcoExampleTarget where
  isTailFrame := tcoExampleTailFrame
  returningFrame frame v :=
    frame.point.modAtom = 0 ∧ (frame.point.pc = 2 ∨ frame.point.pc = 3) ∧ frame.regs 0 = some v
  rel t s :=
    t.currentModule = 0 ∧ s.currentModule = 0 ∧
    t.stack = [] ∧ TailReturnStack tcoExampleTailFrame s.stack ∧
    t.process = s.process ∧ t.frame.regs = s.frame.regs ∧
    ((t.frame.point.pc = 0 ∧ s.frame.point.pc = 0) ∨
     (t.frame.point.pc = 1 ∧ s.frame.point.pc = 1) ∨
     (t.frame.point.pc = 2 ∧ s.frame.point.pc = 3))
  rank _ _ := 0
  rel_tailStack h := h.2.2.2.1
  tailFrame_unwind := by
    rintro frame c rest proc v ⟨hmod, hpc, hreg⟩ ⟨hpt, hdst, hwd⟩
    refine ⟨{ c.frame with regs := c.frame.regs.write 0 v }, ?_, ?_⟩
    · rcases hpc with h2 | h3
      · have hblk : (tcoExampleSource.blocks frame.point.modAtom)[frame.point.pc]? =
            some (.control (.ret (.param 1))) := by simp [tcoExampleSource, hmod, h2]
        simp [FullSsa.step, State.currentModule, hblk, exec, execTerm, Operand.read, hreg,
          returnValue, returnValues, hwd, hdst, RegFile.writeMany]
      · have hblk : (tcoExampleSource.blocks frame.point.modAtom)[frame.point.pc]? =
            some (.control (.ret (.param 1))) := by simp [tcoExampleSource, hmod, h3]
        simp [FullSsa.step, State.currentModule, hblk, exec, execTerm, Operand.read, hreg,
          returnValue, returnValues, hwd, hdst, RegFile.writeMany]
    · refine ⟨?_, Or.inl ?_, ?_⟩
      · change c.frame.point.modAtom = 0; rw [hpt]
      · change c.frame.point.pc = 2; rw [hpt]
      · simp [RegFile.write]
  baseFrame_return := by
    rintro frame proc v ⟨hmod, hpc, hreg⟩
    rcases hpc with h2 | h3
    · have hblk : (tcoExampleSource.blocks frame.point.modAtom)[frame.point.pc]? =
          some (.control (.ret (.param 1))) := by simp [tcoExampleSource, hmod, h2]
      simp [FullSsa.step, State.currentModule, hblk, exec, execTerm, Operand.read, hreg,
        returnValue, returnValues]
    · have hblk : (tcoExampleSource.blocks frame.point.modAtom)[frame.point.pc]? =
          some (.control (.ret (.param 1))) := by simp [tcoExampleSource, hmod, h3]
      simp [FullSsa.step, State.currentModule, hblk, exec, execTerm, Operand.read, hreg,
        returnValue, returnValues]
  step_sim := by
    rintro t s out t' ⟨hmt, hms, hst, hss, hproc, hregs, hpc⟩ hstep
    rcases hpc with ⟨hpct, hpcs⟩ | ⟨hpct, hpcs⟩ | ⟨hpct, hpcs⟩
    · -- PC 0: `condBr (.param 2)` (`true` → PC 1; `false` → target PC 2 / source PC 3)
      have hblkT : (tcoExampleTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.condBr (.param 2) ⟨1, []⟩ ⟨2, []⟩)) := by
        simp [tcoExampleTarget, hmt, hpct]
      have hblkS : (tcoExampleSource.blocks s.currentModule)[s.frame.point.pc]? =
          some (.control (.condBr (.param 2) ⟨1, []⟩ ⟨3, []⟩)) := by
        simp [tcoExampleSource, hms, hpcs]
      simp only [FullSsa.step, hblkT, exec, execTerm] at hstep
      cases hc : (Operand.param 2).read t.frame.regs with
      | none => simp [hc] at hstep
      | some v =>
        cases v <;> simp only [hc, reduceCtorEq] at hstep
        case bool b =>
          have hcS : (Operand.param 2).read s.frame.regs = some (.bool b) := by
            rw [← hregs]; exact hc
          cases b with
          | true =>
            have hnotleT : ¬(1 ≤ t.frame.point.pc) := by omega
            have hnotleS : ¬(1 ≤ s.frame.point.pc) := by omega
            simp only [↓reduceIte, execEdge, List.mapM_nil, Option.pure_def, List.foldl_nil,
              jump, hnotleT, State.withRegs, TracedStep.next.injEq] at hstep
            obtain ⟨rfl, rfl⟩ := hstep
            have hsstep : FullSsa.step runtime tcoExampleSource s = .next [] (s.atPc 1) := by
              simp [FullSsa.step, hblkS, exec, execTerm, hcS, execEdge, jump, hnotleS, State.withRegs]
            exact ⟨1, [] ++ [], s.atPc 1, Segment.cons hsstep (Segment.nil _),
              ⟨hmt, hms, hst, hss, hproc, hregs, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, rfl, fun h => by cases h⟩
          | false =>
            have hnotleT : ¬(2 ≤ t.frame.point.pc) := by omega
            have hnotleS : ¬(3 ≤ s.frame.point.pc) := by omega
            simp only [Bool.false_eq_true, ↓reduceIte, execEdge, List.mapM_nil, Option.pure_def,
              List.foldl_nil, jump, hnotleT, State.withRegs, TracedStep.next.injEq] at hstep
            obtain ⟨rfl, rfl⟩ := hstep
            have hsstep : FullSsa.step runtime tcoExampleSource s = .next [] (s.atPc 3) := by
              simp [FullSsa.step, hblkS, exec, execTerm, hcS, execEdge, jump, hnotleS, State.withRegs]
            exact ⟨1, [] ++ [], s.atPc 3, Segment.cons hsstep (Segment.nil _),
              ⟨hmt, hms, hst, hss, hproc, hregs, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, rfl, fun h => by cases h⟩
    · -- PC 1: target `reenterLocal 0` vs source `callDirect 0 (.keep 0)` (pushes PC 2 continuation!)
      have hblkT : (tcoExampleTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.reenterLocal 0 [.param 1, .param 2])) := by
        simp [tcoExampleTarget, hmt, hpct]
      have hblkS : (tcoExampleSource.blocks s.currentModule)[s.frame.point.pc]? =
          some (.control (.callDirect 0 [.param 1, .param 2] (.keep 0))) := by
        simp [tcoExampleSource, hms, hpcs]
      simp only [FullSsa.step, hblkT, exec, execTerm] at hstep
      cases hargs : [Operand.param 1, Operand.param 2].mapM (Operand.read t.frame.regs) with
      | none => simp [hargs] at hstep
      | some vals =>
        have hargsS : [Operand.param 1, Operand.param 2].mapM (Operand.read s.frame.regs) = some vals := by
          rw [← hregs]; exact hargs
        simp only [hargs, State.charge, State.currentModule,
          TracedStep.next.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        have hsstep : FullSsa.step runtime tcoExampleSource s =
            .next (Spec.charge runtime.sliceReds s.process.reds 1).1
              ⟨⟨⟨s.frame.point.modAtom, 0⟩, fun reg => vals[reg]?, [], none⟩,
               ⟨s.advance.frame, 0, none, none⟩ :: s.stack,
               { s.process with reds := (Spec.charge runtime.sliceReds s.process.reds 1).2 }⟩ := by
          rw [FullSsa.step, hblkS]
          simp [exec, execTerm, hargsS, callLocal, enterCall,
            State.charge, State.currentModule, State.advance, State.atPc, TracedStep.prepend]
        have hss' : TailReturnStack tcoExampleTailFrame
            (⟨s.advance.frame, 0, none, none⟩ :: s.stack) := by
          refine ⟨⟨?_, rfl, rfl⟩, hss⟩
          change Point.mk s.frame.point.modAtom (s.frame.point.pc + 1) = ⟨0, 2⟩
          have hmod' : s.frame.point.modAtom = 0 := hms
          rw [hmod', hpcs]
        refine ⟨1, _ ++ [], _, Segment.cons hsstep (Segment.nil _),
          ⟨hmt, hms, hst, hss', ?_, rfl, Or.inl ⟨rfl, rfl⟩⟩, ?_, fun h => by cases h⟩
        · simp [hproc]
        · simp [hproc]
    · -- PC 2: `ret` with `t.stack = []` never produces `.next`
      have hblkT : (tcoExampleTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.ret (.param 1))) := by simp [tcoExampleTarget, hmt, hpct]
      simp only [FullSsa.step, hblkT, exec, execTerm] at hstep
      cases hr : (Operand.param 1).read t.frame.regs with
      | none => simp [hr] at hstep
      | some v => simp [hr, returnValue, returnValues, hst] at hstep
  done_classify := by
    rintro t s out final ⟨hmt, hms, hst, _, _, hregs, hpc⟩ hstep
    rcases hpc with ⟨hpct, _⟩ | ⟨hpct, _⟩ | ⟨hpct, hpcs⟩
    · have hblkT : (tcoExampleTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.condBr (.param 2) ⟨1, []⟩ ⟨2, []⟩)) := by
        simp [tcoExampleTarget, hmt, hpct]
      simp only [FullSsa.step, hblkT, exec, execTerm] at hstep
      cases hc : (Operand.param 2).read t.frame.regs with
      | none => simp [hc] at hstep
      | some v =>
        cases v <;> simp only [hc, reduceCtorEq] at hstep
        case bool b =>
          cases b <;> simp [execEdge, jump, State.withRegs, hpct] at hstep
    · have hblkT : (tcoExampleTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.reenterLocal 0 [.param 1, .param 2])) := by
        simp [tcoExampleTarget, hmt, hpct]
      simp only [FullSsa.step, hblkT, exec, execTerm] at hstep
      cases hargs : [Operand.param 1, Operand.param 2].mapM (Operand.read t.frame.regs) with
      | none => simp [hargs] at hstep
      | some vals => simp [hargs, State.charge] at hstep
    · have hblkT : (tcoExampleTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.ret (.param 1))) := by simp [tcoExampleTarget, hmt, hpct]
      simp only [FullSsa.step, hblkT, exec, execTerm] at hstep
      cases hr : (Operand.param 1).read t.frame.regs with
      | none => simp [hr] at hstep
      | some v =>
        simp only [hr, returnValue, returnValues, hst, TracedStep.done.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        have hrS : s.frame.regs 0 = some v := by rw [← hregs]; exact hr
        exact Or.inl ⟨v, rfl, rfl, hms, Or.inr hpcs, hrS⟩
  blocked_sim := by
    rintro t s out t' ⟨hmt, _, hst, _, _, _, hpc⟩ hstep
    rcases hpc with ⟨hpct, _⟩ | ⟨hpct, _⟩ | ⟨hpct, _⟩
    · have hblkT : (tcoExampleTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.condBr (.param 2) ⟨1, []⟩ ⟨2, []⟩)) := by
        simp [tcoExampleTarget, hmt, hpct]
      simp only [FullSsa.step, hblkT, exec, execTerm] at hstep
      cases hc : (Operand.param 2).read t.frame.regs with
      | none => simp [hc] at hstep
      | some v =>
        cases v <;> simp only [hc, reduceCtorEq] at hstep
        case bool b =>
          cases b <;> simp [execEdge, jump, State.withRegs, hpct] at hstep
    · have hblkT : (tcoExampleTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.reenterLocal 0 [.param 1, .param 2])) := by
        simp [tcoExampleTarget, hmt, hpct]
      simp only [FullSsa.step, hblkT, exec, execTerm] at hstep
      cases hargs : [Operand.param 1, Operand.param 2].mapM (Operand.read t.frame.regs) with
      | none => simp [hargs] at hstep
      | some vals => simp [hargs, State.charge] at hstep
    · have hblkT : (tcoExampleTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.ret (.param 1))) := by simp [tcoExampleTarget, hmt, hpct]
      simp only [FullSsa.step, hblkT, exec, execTerm] at hstep
      cases hr : (Operand.param 1).read t.frame.regs with
      | none => simp [hr] at hstep
      | some v => simp [hr, returnValue, returnValues, hst] at hstep

/-- Concrete finite `ObservableTraceRefines` witness instantiated from `tcoExamplePlan`. -/
theorem tcoExample_observableTraceRefines {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal) (recurse : Bool) :
    let s₀ := State.initial ⟨0, 0⟩ process [arg, .bool recurse]
    ObservableTraceRefines (executionTraces runtime tcoExampleTarget s₀)
      (executionTraces runtime tcoExampleSource s₀) :=
  (tcoExamplePlan runtime).observableTraceRefines
    ⟨rfl, rfl, rfl, trivial, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- Concrete infinite-run (`VisiblePrefix`) witness instantiated from `tcoExamplePlan`
(directly covers infinite tail recursion `recurse = true`!). -/
theorem tcoExample_infiniteRun_refines {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal) (recurse : Bool)
    {states : Nat → State World} {events : Nat → Trace}
    (hinf : InfiniteRun (FullSsa.step runtime tcoExampleTarget)
      (State.initial ⟨0, 0⟩ process [arg, .bool recurse]) states events) :
    ∃ sourceStates sourceEvents,
      InfiniteRun (FullSsa.step runtime tcoExampleSource)
        (State.initial ⟨0, 0⟩ process [arg, .bool recurse]) sourceStates sourceEvents ∧
      ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix events visible :=
  (tcoExamplePlan runtime).infiniteRun_refines
    (s₀ := State.initial ⟨0, 0⟩ process [arg, .bool recurse])
    ⟨rfl, rfl, rfl, trivial, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩ hinf

end BeamcProofs.Opt.FullPassSound.TcoStuttering
