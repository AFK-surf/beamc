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
theorem _root_.BeamcProofs.Opt.FullPassSound.StageProgress.ofFullTraceRefines
    {contract : ProgramPassContract}
    {core : ssa.SsaProgram} {external : Exports} {source target : Program}
    (lowered : CoreToFullSsa.program (funIndex := none) core external = some target)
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

/-- Lift per-call `FullTraceRefines` together with `StageBoundary` and target
`CoreToFullSsa.program` lowering directly into a `ProductionOptStage`
(automatically discharging `PreemptionCertificate` via `preemption_of_core_lowering`). -/
theorem _root_.BeamcProofs.Opt.FullPassSound.ProductionOptStage.ofFullTraceRefines
    {contract : ProgramPassContract}
    {core : ssa.SsaProgram} {external : Exports} {source target : Program}
    (lowered : CoreToFullSsa.program (funIndex := none) core external = some target)
    (boundary : StageBoundary source target)
    (full : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        FullTraceRefines runtime source target
          (State.initial s process call.args) (State.initial t process call.args)) :
    ProductionOptStage contract source target where
  sound := fun runtime valid =>
    { exports := boundary.exports
      signatures := boundary.signatures
      atoms := boundary.atoms
      finite := fun linked call process {_ _} validCall ht hs =>
        (full runtime valid linked call process validCall ht hs).finite
      infinite := fun linked call process {_ _} validCall ht hs =>
        (full runtime valid linked call process validCall ht hs).infinite
      preemption := fun _ _ => ⟨preemption_of_core_lowering lowered runtime⟩ }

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

/-- SSOT alias for `All12.ExtractedStages.ProductionOptStage.ofSinkClosed`,
lifting `opt.sink.sink_boxes` directly into `ProductionOptStage`. -/
abbrev _root_.BeamcProofs.Opt.FullPassSound.ProductionOptStage.ofSinkFullTrace :=
  @ProductionOptStage.ofSinkClosed

/-! ## Section 2: Constructor-Dispatched `specLoopSite_progress` & `opt.spec.spec_loops` Bridge -/

theorem eraseInternalEvents_charge_fst (slice reds cost : Nat) :
    eraseInternalEvents (Spec.charge slice reds cost).1 = [] := by
  unfold Spec.charge
  split <;> rfl

theorem unrollSegment_to_fullSegment {World : Type} {runtime : Runtime World}
    {source : Program} {s replayed : State World} {costs : List Nat}
    (path : UnrollSimulation.Segment runtime source s costs replayed) :
    ∃ n trace,
      Segment (FullSsa.step runtime source) s n trace replayed ∧
      eraseInternalEvents trace = [] ∧
      (n = 0 → costs = [] ∧ replayed = s ∧ trace = []) := by
  induction path with
  | refl state =>
    exact ⟨0, [], Segment.nil state, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | pure first _ _ ih =>
    obtain ⟨n, trace, seg, hobs, _⟩ := ih
    exact ⟨n + 1, [] ++ trace, Segment.cons first seg, by simpa using hobs, fun h => by cases h⟩
  | charge first _ ih =>
    obtain ⟨n, trace, seg, hobs, _⟩ := ih
    refine ⟨n + 1, (Spec.charge runtime.sliceReds _ _).1 ++ trace,
      Segment.cons first.step_eq seg, ?_, fun h => by cases h⟩
    rw [eraseInternalEvents_append, eraseInternalEvents_charge_fst, List.nil_append, hobs]

theorem replayStep_progress {World : Type} {runtime : Runtime World}
    {source target : Program} {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t next : State World}
    {output : Trace} {t' : State World}
    (h : Specret.ReplayStep runtime target t next)
    (joined : related s next) (hrank : rank next s < rank t s)
    (targetStep : FullSsa.step runtime target t = .next output t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      related s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents output ∧
      (n = 0 → rank t' s' < rank t s) := by
  obtain ⟨ev, hT, hobs⟩ := h.transition
  rw [hT, TracedStep.next.injEq] at targetStep
  obtain ⟨rfl, rfl⟩ := targetStep
  exact ⟨0, [], s, .nil s, joined, hobs.symm, fun _ => hrank⟩

/-- Constructor-dispatched ranked site for real Aeneas-extracted `SpecLoop.Site`:
- `matchingCharge`, `commitPure`, and `commitCharge` carry **zero** `rank`
  obligation (they automatically take `n ≥ 1` source steps, completely
  eliminating over-strong rank premises on constant-state loop back-edges where
  `runtime.sliceReds ≤ cost ∧ reds = 0`).
- Only the 7 genuinely target-only stuttering constructors (`guard`,
  `guardFailure`, `arithmetic`, `overflow`, `box`, `resume`, `charge`) and
  `commitEmpty` (`.refl` source segment) require a local `Nat` rank decrease
  `rank t' s < rank t s`.
- `retained` carries step-progress directly. -/
inductive SpecLoopRankedSite {World : Type} (runtime : Runtime World) (source target : Program)
    {prepared optimized : ssa.SsaProgram} {fi h worker : Usize}
    {body : opt.util.BitSet} {preheader : Option Usize} {known updated : opt.facts.Facts}
    (version : SpecLoop.Version prepared optimized fi h worker body preheader known updated)
    (related : State World → State World → Prop)
    (rank : State World → State World → Nat) (s t : State World) : Prop where
  | guard {raw input : ssa.ValId} {failure : ssa.BlockId} {operand : Operand} {dst slow : Nat} {n : Int} :
      (failure = version.failure ∨ failure = version.deopt) →
      SpecLoop.InstructionAt optimized target t version.recovered.function (.UnboxI64 raw input failure)
        (.prim ⟨.unboxI64, [operand], [dst], some slow⟩) →
      operand.read t.frame.regs = some (.int n) → (fixMin ≤ n ∧ n ≤ fixMax) →
      related s (t.advance.withRegs (t.frame.regs.write dst (.i64 (Int64.ofInt n)))) →
      rank (t.advance.withRegs (t.frame.regs.write dst (.i64 (Int64.ofInt n)))) s < rank t s →
      SpecLoopRankedSite runtime source target version related rank s t
  | guardFailure {raw input : ssa.ValId} {failure : ssa.BlockId} {operand : Operand}
      {dst slow : Nat} {value : FullVal} :
      (failure = version.failure ∨ failure = version.deopt) →
      SpecLoop.InstructionAt optimized target t version.recovered.function (.UnboxI64 raw input failure)
        (.prim ⟨.unboxI64, [operand], [dst], some slow⟩) →
      operand.read t.frame.regs = some value → DualAbi.failsIntegerGuard value →
      related s (SpecLoop.recoveryState runtime t slow) →
      rank (SpecLoop.recoveryState runtime t slow) s < rank t s →
      SpecLoopRankedSite runtime source target version related rank s t
  | arithmetic {tag : U8} {raw left right : ssa.ValId} {operands : Operand × Operand} {dst : Nat}
      {failLabel : Option ssa.BlockId} {failPC : Option Nat} {a b : Int64} :
      SpecLoop.InstructionAt optimized target t version.recovered.function
        (SpecLoop.arithmeticRow tag raw left right failLabel)
        (.prim ⟨.checkedI64 (SpecLoop.arithmeticOp tag), [operands.1, operands.2], [dst], failPC⟩) →
      operands.1.read t.frame.regs = some (.i64 a) → operands.2.read t.frame.regs = some (.i64 b) →
      (Int64.minValue.toInt ≤ (SpecLoop.arithmeticOp tag).eval a.toInt b.toInt ∧
        (SpecLoop.arithmeticOp tag).eval a.toInt b.toInt ≤ Int64.maxValue.toInt) →
      related s (t.advance.withRegs (t.frame.regs.write dst
        (.i64 (Int64.ofInt ((SpecLoop.arithmeticOp tag).eval a.toInt b.toInt))))) →
      rank (t.advance.withRegs (t.frame.regs.write dst
        (.i64 (Int64.ofInt ((SpecLoop.arithmeticOp tag).eval a.toInt b.toInt))))) s < rank t s →
      SpecLoopRankedSite runtime source target version related rank s t
  | overflow {tag : U8} {raw left right : ssa.ValId} {operands : Operand × Operand}
      {dst deopt : Nat} {a b : Int64} :
      SpecLoop.InstructionAt optimized target t version.recovered.function
        (SpecLoop.arithmeticRow tag raw left right (some version.deopt))
        (.prim ⟨.checkedI64 (SpecLoop.arithmeticOp tag), [operands.1, operands.2], [dst], some deopt⟩) →
      operands.1.read t.frame.regs = some (.i64 a) → operands.2.read t.frame.regs = some (.i64 b) →
      ¬ (Int64.minValue.toInt ≤ (SpecLoop.arithmeticOp tag).eval a.toInt b.toInt ∧
        (SpecLoop.arithmeticOp tag).eval a.toInt b.toInt ≤ Int64.maxValue.toInt) →
      related s (SpecLoop.recoveryState runtime t deopt) →
      rank (SpecLoop.recoveryState runtime t deopt) s < rank t s →
      SpecLoopRankedSite runtime source target version related rank s t
  | box {raw boxed : ssa.ValId} {operand : Operand} {dst : Nat} {value : Int64} :
      SpecLoop.InstructionAt optimized target t version.recovered.function (.BoxI64 boxed raw)
        (.prim ⟨.boxI64, [operand], [dst], none⟩) →
      operand.read t.frame.regs = some (.i64 value) →
      related s (t.advance.withRegs (t.frame.regs.write dst (.int value.toInt))) →
      rank (t.advance.withRegs (t.frame.regs.write dst (.int value.toInt))) s < rank t s →
      SpecLoopRankedSite runtime source target version related rank s t
  | resume (atTail : SpecLoop.RecoveryAt version target t) :
      related s (DualAbi.entered runtime t atTail.resumePC atTail.values .tail) →
      rank (DualAbi.entered runtime t atTail.resumePC atTail.values .tail) s < rank t s →
      SpecLoopRankedSite runtime source target version related rank s t
  | charge {cost : U32} :
      SpecLoop.InstructionAt optimized target t version.recovered.function (.RedsCheck cost)
        (.control (.checkReductions cost.val)) →
      related s (t.charge runtime cost.val).2.advance →
      rank (t.charge runtime cost.val).2.advance s < rank t s →
      SpecLoopRankedSite runtime source target version related rank s t
  | matchingCharge {cost : U32} :
      SpecLoop.InstructionAt prepared source s version.source (.RedsCheck cost)
        (.control (.checkReductions cost.val)) →
      SpecLoop.InstructionAt optimized target t version.recovered.function (.RedsCheck cost)
        (.control (.checkReductions cost.val)) →
      related (s.charge runtime cost.val).2.advance (t.charge runtime cost.val).2.advance →
      SpecLoopRankedSite runtime source target version related rank s t
  | commitPure {mid replayed next : State World} {cost : Nat} {costs : List Nat} :
      FullSsa.step runtime source s = .next [] mid →
      s.process.reds = mid.process.reds →
      UnrollSimulation.Segment runtime source mid costs replayed →
      LiftCfgSimulation.ControlStep runtime target t cost next →
      related replayed next →
      SpecLoopRankedSite runtime source target version related rank s t
  | commitCharge {mid replayed next : State World} {head cost : Nat} {tail : List Nat} :
      LiftCfgSimulation.ControlStep runtime source s head mid →
      UnrollSimulation.Segment runtime source mid tail replayed →
      LiftCfgSimulation.ControlStep runtime target t cost next →
      related replayed next →
      SpecLoopRankedSite runtime source target version related rank s t
  | commitEmpty {next : State World} {cost : Nat} :
      LiftCfgSimulation.ControlStep runtime target t cost next →
      related s next →
      rank next s < rank t s →
      SpecLoopRankedSite runtime source target version related rank s t
  | retained :
      MatchStep (FullSsa.step runtime source) related s (FullSsa.step runtime target t) →
      (∀ {output t'}, FullSsa.step runtime target t = .next output t' →
        ∃ n trace s',
          Segment (FullSsa.step runtime source) s n trace s' ∧
          related s' t' ∧
          eraseInternalEvents trace = eraseInternalEvents output ∧
          (n = 0 → rank t' s' < rank t s)) →
      SpecLoopRankedSite runtime source target version related rank s t

/-- Project any `SpecLoopRankedSite` directly to the extracted `SpecLoop.Site`. -/
theorem SpecLoopRankedSite.toSite {World : Type} {runtime : Runtime World}
    {source target : Program}
    {prepared optimized : ssa.SsaProgram} {fi h worker : Usize}
    {body : opt.util.BitSet} {preheader : Option Usize} {known updated : opt.facts.Facts}
    {version : SpecLoop.Version prepared optimized fi h worker body preheader known updated}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : SpecLoopRankedSite runtime source target version related rank s t) :
    SpecLoop.Site runtime source target version related s t := by
  cases site with
  | guard hf ac rd bd j _ => exact .guard hf ac rd bd j
  | guardFailure hf ac rd fl j _ => exact .guardFailure hf ac rd fl j
  | arithmetic ac l r bd j _ => exact .arithmetic ac l r bd j
  | overflow ac l r ov j _ => exact .overflow ac l r ov j
  | box ac rd j _ => exact .box ac rd j
  | resume atTail j _ => exact .resume atTail j
  | charge ac j _ => exact .charge ac j
  | matchingCharge l r j => exact .matchingCharge l r j
  | commitPure first hred rest ch j => exact .commit (.pure first hred rest) ch j
  | commitCharge first rest ch j => exact .commit (.charge first rest) ch j
  | commitEmpty ch j _ => exact .commit (.refl s) ch j
  | retained m _ => exact .retained m

/-- Constructor-dispatched stuttering progress for `SpecLoopRankedSite`:
zero rank obligation on `matchingCharge`, `commitPure`, and `commitCharge`. -/
theorem specLoopSite_progress {World : Type} {runtime : Runtime World}
    {source target : Program}
    {prepared optimized : ssa.SsaProgram} {fi h worker : Usize}
    {body : opt.util.BitSet} {preheader : Option Usize} {known updated : opt.facts.Facts}
    {version : SpecLoop.Version prepared optimized fi h worker body preheader known updated}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat}
    {s t : State World}
    (site : SpecLoopRankedSite runtime source target version related rank s t)
    {output : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next output t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      related s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents output ∧
      (n = 0 → rank t' s' < rank t s) := by
  cases site with
  | guard _ atCode read bounds joined hrank =>
    exact replayStep_progress (SpecLoop.entry_step atCode.placed read bounds).1 joined hrank targetStep
  | guardFailure _ atCode read failed joined hrank =>
    exact replayStep_progress (DualAbi.slow_integer_edge atCode.placed read failed) joined hrank targetStep
  | arithmetic atCode left right bounds joined hrank =>
    exact replayStep_progress (SpecLoop.checked_step atCode.placed left right bounds) joined hrank targetStep
  | overflow atCode left right ovf joined hrank =>
    exact replayStep_progress (SpecLoop.overflow_step atCode.placed left right ovf) joined hrank targetStep
  | box atCode read joined hrank =>
    exact replayStep_progress (SpecLoop.box_step atCode.placed read) joined hrank targetStep
  | resume atTail joined hrank =>
    exact replayStep_progress (SpecLoop.resume_tail_step atTail.placed atTail.read atTail.accepted) joined hrank targetStep
  | charge atCode joined hrank =>
    exact replayStep_progress
      (Specret.ReplayStep.control (UnrollSimulation.check_step runtime target t _ atCode.placed) rfl)
      joined hrank targetStep
  | matchingCharge left right joined =>
    have sStep := (UnrollSimulation.check_step runtime source s _ left.placed).step_eq
    have tStep := (UnrollSimulation.check_step runtime target t _ right.placed).step_eq
    rw [tStep, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    refine ⟨1, (Spec.charge runtime.sliceReds s.process.reds _).1, _,
      by simpa only [List.append_nil] using Segment.cons sStep (.nil _), joined, ?_,
      fun h => by omega⟩
    rw [eraseInternalEvents_charge_fst, eraseInternalEvents_charge_fst]
  | commitPure first _ rest charged joined =>
    rw [charged.step_eq, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    obtain ⟨n, trace, seg, hobs, _⟩ := unrollSegment_to_fullSegment rest
    refine ⟨n + 1, [] ++ trace, _, Segment.cons first seg, joined, ?_, fun h => by omega⟩
    rw [List.nil_append, hobs, eraseInternalEvents_charge_fst]
  | commitCharge first rest charged joined =>
    rw [charged.step_eq, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    obtain ⟨n, trace, seg, hobs, _⟩ := unrollSegment_to_fullSegment rest
    refine ⟨n + 1, (Spec.charge runtime.sliceReds _ _).1 ++ trace, _,
      Segment.cons first.step_eq seg, joined, ?_, fun h => by omega⟩
    rw [eraseInternalEvents_append, eraseInternalEvents_charge_fst, List.nil_append, hobs,
      eraseInternalEvents_charge_fst]
  | commitEmpty charged joined hrank =>
    rw [charged.step_eq, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    exact ⟨0, [], s, .nil s, joined, (eraseInternalEvents_charge_fst _ _ _).symm, fun _ => hrank⟩
  | retained _ progress =>
    exact progress targetStep

/-- Ranked version of `SpecLoop.Linked`: bundles `related`, `entry`, `rank`,
and constructor-dispatched `SpecLoopRankedSite` coverage (zero rank obligation
on `matchingCharge`, `commitPure`, and `commitCharge`). -/
structure SpecLoopRankedLinked {World : Type} (runtime : Runtime World)
    (source target : Program) (s₀ t₀ : State World)
    {prepared optimized : ssa.SsaProgram} {fi h worker : Usize}
    {body : opt.util.BitSet} {preheader : Option Usize} {known updated : opt.facts.Facts}
    (version : SpecLoop.Version prepared optimized fi h worker body preheader known updated) where
  external : Exports
  sourceProjection : CoreToFullSsa.program (funIndex := none) prepared external = some source
  targetProjection : CoreToFullSsa.program (funIndex := none) optimized external = some target
  related : State World → State World → Prop
  rank : State World → State World → Nat
  entry : related s₀ t₀
  cover : ∀ s t,
    PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
    related s t →
    SpecLoopRankedSite runtime source target version related rank s t

/-- Project `SpecLoopRankedLinked` to the real extracted `SpecLoop.Linked`. -/
def SpecLoopRankedLinked.toLinked {World : Type} {runtime : Runtime World}
    {source target : Program} {s₀ t₀ : State World}
    {prepared optimized : ssa.SsaProgram} {fi h worker : Usize}
    {body : opt.util.BitSet} {preheader : Option Usize} {known updated : opt.facts.Facts}
    {version : SpecLoop.Version prepared optimized fi h worker body preheader known updated}
    (linked : SpecLoopRankedLinked runtime source target s₀ t₀ version) :
    SpecLoop.Linked runtime source target s₀ t₀ version where
  external := linked.external
  sourceProjection := linked.sourceProjection
  targetProjection := linked.targetProjection
  related := linked.related
  entry := linked.entry
  cover s t hreach hrel := (linked.cover s t hreach hrel).toSite

/-- Derive `InfiniteTraceRefinesAt` for a single real `SpecLoopRankedLinked`
versioned loop using constructor-dispatched `specLoopSite_progress`. -/
theorem specLoop_version_infinite {World : Type}
    {runtime : Runtime World} {source target : Program} {s₀ t₀ : State World}
    {prepared optimized : ssa.SsaProgram} {fi h worker : Usize}
    {body : opt.util.BitSet} {preheader : Option Usize} {known updated : opt.facts.Facts}
    {version : SpecLoop.Version prepared optimized fi h worker body preheader known updated}
    (linked : SpecLoopRankedLinked runtime source target s₀ t₀ version) :
    InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source) t₀ s₀ :=
  infinite_refines_of_paired_stutter linked.entry (fun s t hreach hrel {_ _} hstep =>
    specLoopSite_progress (linked.cover s t hreach hrel) hstep)

/-- Lift a single real `SpecLoopRankedLinked` versioned loop to `FullTraceRefines`
(`ObservableTraceRefines` + `InfiniteTraceRefinesAt`). -/
theorem extracted_spec_loop_version_fullTraceRefines {World : Type}
    {runtime : Runtime World} {source target : Program} {s₀ t₀ : State World}
    {prepared optimized : ssa.SsaProgram} {fi h worker : Usize}
    {body : opt.util.BitSet} {preheader : Option Usize} {known updated : opt.facts.Facts}
    {version : SpecLoop.Version prepared optimized fi h worker body preheader known updated}
    (linked : SpecLoopRankedLinked runtime source target s₀ t₀ version) :
    FullTraceRefines runtime source target s₀ t₀ where
  finite := linked.toLinked.refines.1
  infinite := specLoop_version_infinite linked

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
      Nonempty (SpecLoopRankedLinked runtime (program prepared) (program output)
        (initial prepared) (initial output) version)) :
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
        obtain ⟨linked⟩ := links version
        exact infinite_refines_trans
          (specLoop_version_infinite linked)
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
      Nonempty (SpecLoopRankedLinked runtime (program prepared) (program output)
        (initial prepared) (initial output) version)) :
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
        obtain ⟨linked⟩ := links version
        exact (prior.trans (prepares prep)).trans
          (extracted_spec_loop_version_fullTraceRefines linked)
  rcases SpecLoop.production_sequence run with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, sequence⟩
  · exact FullTraceRefines.refl runtime (program q) (initial q)
  · exact along sequence

/-- Lift `opt.spec.spec_loops` directly into `All12` `ProductionOptStage`
(combining `ProductionOptStage.ofSpecLoop`, `specLoop_infinite` with
`SpecLoopRankedSite`, and `StageProgress.ofCoreLowering`). -/
theorem _root_.BeamcProofs.Opt.FullPassSound.ProductionOptStage.ofSpecLoopFullTrace
    {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts updated : opt.facts.Facts}
    {excluded : opt.util.BitSet} {created : alloc.vec.Vec Usize}
    (run : opt.spec.spec_loops p fi facts excluded = ok (created, q, updated))
    (program : ssa.SsaProgram → Program)
    {external : Exports}
    (lowered : CoreToFullSsa.program (funIndex := none) q external = some (program q))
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
            Nonempty (SpecLoopRankedLinked runtime (program prepared) (program output)
              (initial prepared) (initial output) version))) :
    ProductionOptStage contract (program p) (program q) :=
  ProductionOptStage.ofSpecLoop run program boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hP, hQ, prepares, link⟩ := links runtime valid linked call process validCall ht hs
      exact ⟨initial, hP, hQ,
        fun prep => (prepares prep).1,
        fun version => by obtain ⟨lnk⟩ := link version; exact ⟨lnk.toLinked⟩⟩)
    (StageProgress.ofCoreLowering lowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hP, hQ, prepares, link⟩ := links runtime valid linked call process validCall ht hs
      rw [← hP, ← hQ]
      exact specLoop_infinite runtime run program initial (fun prep => (prepares prep).2) link))

end BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge
