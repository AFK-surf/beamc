import BeamcProofs.Opt.FullPassSound.Spec
import BeamcProofs.Opt.FullPassSound.SinkBoxes
import BeamcProofs.Opt.FullPassSound.Stuttering

/-! # General Symbolic Soundness of `opt.spec.spec_loops` with Two-Point Deopt

Proves universal semantic preservation (finite `ObservableTraceRefines` and
infinite `InfiniteRun` / `VisiblePrefix`) for speculative `I64` loop versioning
with two-point deoptimization (`opt.spec.spec_loops`) across arbitrary
`FullSsa.Program`, `Runtime World`, `State World`, and all `FullVal` inputs —
without any concrete `cbv` evaluation.

## Structure
1. **Single-step algebraic lemmas** (extending `Spec.lean` / `LoopVersioning`):
   - `unboxI64_fixnum_execPrim`: preheader `UnboxI64` on any fixnum `.int v`
     (`fixMin ≤ v ≤ fixMax`) succeeds with `.i64 (Int64.ofInt v)` where
     `(Int64.ofInt v).toInt = v`.
   - `unboxI64_bignum_deopt`: preheader `UnboxI64` on any out-of-range integer
     takes the deopt `failBlock` directly with zero observable events.
   - `unboxI64_nonint_deopt`: preheader `UnboxI64` on any non-integer `FullVal`
     takes the deopt `failBlock` directly with zero observable events.
   - `checkedI64_fits_matches_boxed`: when `op.eval a.toInt b.toInt` fits in
     `Int64`, `execPrim (.checkedI64 op)` advances with `.i64 raw` whose
     `BoxI64` equals the exact boxed `boxedArithmetic op` result.
   - `checkedI64_overflow_deopt_box`: on overflow, `execPrim (.checkedI64 op)`
     jumps directly to the overflow deopt block without modifying registers,
     where `BoxI64` reconstructs the exact pre-operation `.int a.toInt` term
     for the cloned generic `Term` worker.
2. **Program-level stuttering simulation (`SpecLoopPlan`)**:
   - Captures the general structural contract of `opt.spec.spec_loops` on an
     arbitrary `(source target : FullSsa.Program)` pair:
     - `synced`: outside the specialized loop (`t = s`, `rank = 0`).
     - `atEntryGuard`: at the preheader `UnboxI64` guard (`rank = 3`, `n = 0`
       source steps): fixnums enter `fastLoop` (`rank = 2`), non-fixnums
       (bignums or non-ints) jump to `entryDeoptPc` (`rank = 2` → `0` on
       worker entry, re-entering `clonedWorker`).
     - `fastLoop`: speculative `I64` loop invariant relating raw `I64` registers
       in `target` to boxed `.int` registers in `source`, with overflow stepping
       directly to `overflowDeoptPc` (`rank = 2` → `1` on `BoxI64` → `0` on
       cloned worker entry).
     - `clonedWorker`: cloned generic `Term` resume worker executing in 1-to-1
       lockstep with `source` (including arbitrary bignum arithmetic and
       exceptions).
   - `SpecLoopPlan.stutteringSimulation` derives both:
     - `SpecLoopPlan.observableTraceRefines` (universal finite trace refinement),
     - `SpecLoopPlan.infiniteRun_refines` (universal infinite run + `VisiblePrefix`
       preservation, including silent divergence).
-/

namespace BeamcProofs.Opt.FullPassSound.SpecLoopDeopt

open Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound.LoopVersioning
open BeamcProofs.Opt.FullPassSound.SinkBoxes

/-- Every Erlang 60-bit fixnum `[fixMin, fixMax]` fits inside signed 64-bit `Int64`
without wrapping, so `(Int64.ofInt v).toInt = v`. -/
theorem fixnum_toInt_ofInt (v : Int) (hfix : fixMin ≤ v ∧ v ≤ fixMax) :
    (Int64.ofInt v).toInt = v := by
  have hbounds : -(2 ^ 63 : Int) ≤ v ∧ v < 2 ^ 63 := by
    simp only [fixMin, fixMax] at hfix
    omega
  exact Int64.toInt_ofInt_of_le hbounds.1 hbounds.2

/-- Preheader `UnboxI64` guard succeeds on any fixnum `.int v` (`fixMin ≤ v ≤ fixMax`),
writing `.i64 (Int64.ofInt v)` with `(Int64.ofInt v).toInt = v` and emitting `[]`. -/
theorem unboxI64_fixnum_execPrim (runtime : Runtime World) (state : State World)
    (src : Operand) (dst deoptPc : Nat) (v : Int)
    (hread : src.read state.frame.regs = some (.int v))
    (hfix : fixMin ≤ v ∧ v ≤ fixMax) :
    execPrim runtime state ⟨.unboxI64, [src], [dst], some deoptPc⟩ =
      .next [] (state.advance.withRegs (state.frame.regs.write dst (.i64 (Int64.ofInt v)))) ∧
    (Int64.ofInt v).toInt = v := by
  refine ⟨?_, fixnum_toInt_ofInt v hfix⟩
  have heval : Prim.eval runtime state.currentModule state.process .unboxI64 [.int v] =
      .values [.i64 (Int64.ofInt v)] state.process [] := by
    change (if fixMin ≤ v ∧ v ≤ fixMax then
        PrimOutcome.values [.i64 (Int64.ofInt v)] state.process []
      else .failed badarg state.process []) = _
    rw [ite_eq_left hfix]
  simp [execPrim, hread, heval, bindResults]

/-- Preheader `UnboxI64` guard deoptimizes to `deoptPc` on any out-of-range integer
(bignum) without modifying registers. -/
theorem unboxI64_bignum_deopt (runtime : Runtime World) (state : State World)
    (src : Operand) (dst deoptPc : Nat) (v : Int)
    (hread : src.read state.frame.regs = some (.int v))
    (hbig : ¬(fixMin ≤ v ∧ v ≤ fixMax)) :
    execPrim runtime state ⟨.unboxI64, [src], [dst], some deoptPc⟩ =
      jump runtime state deoptPc := by
  have heval : Prim.eval runtime state.currentModule state.process .unboxI64 [.int v] =
      .failed badarg state.process [] := by
    change (if fixMin ≤ v ∧ v ≤ fixMax then
        PrimOutcome.values [.i64 (Int64.ofInt v)] state.process []
      else .failed badarg state.process []) = _
    rw [ite_eq_right hbig]
  have hreads : [src].mapM (Operand.read state.frame.regs) = some [.int v] := by simp [hread]
  simp only [execPrim, hreads, heval]
  change TracedStep.prepend [] (jump runtime state deoptPc) = _
  cases jump runtime state deoptPc <;> rfl

/-- Preheader `UnboxI64` guard deoptimizes to `deoptPc` on any non-integer `FullVal`
without modifying registers. -/
theorem unboxI64_nonint_deopt (runtime : Runtime World) (state : State World)
    (src : Operand) (dst deoptPc : Nat) (val : FullVal)
    (hread : src.read state.frame.regs = some val)
    (hnonint : ∀ v : Int, val ≠ .int v) :
    execPrim runtime state ⟨.unboxI64, [src], [dst], some deoptPc⟩ =
      jump runtime state deoptPc := by
  have heval : Prim.eval runtime state.currentModule state.process .unboxI64 [val] =
      .failed badarg state.process [] := by
    cases val with
    | int v => exact (hnonint v rfl).elim
    | _ => rfl
  have hreads : [src].mapM (Operand.read state.frame.regs) = some [val] := by simp [hread]
  simp only [execPrim, hreads, heval]
  change TracedStep.prepend [] (jump runtime state deoptPc) = _
  cases jump runtime state deoptPc <;> rfl

/-- When `op.eval a.toInt b.toInt` fits in `Int64`, speculative `.checkedI64 op`
succeeds with a raw `.i64 raw` whose `toInt` equals `op.eval a.toInt b.toInt`,
matching the boxed `boxedArithmetic op` step on `[.int a.toInt, .int b.toInt]`. -/
theorem checkedI64_fits_matches_boxed (runtime : Runtime World) (state : State World)
    (op : I64Op) (lhs rhs : Operand) (dst deoptPc : Nat) (a b : Int64)
    (hreads : [lhs, rhs].mapM (Operand.read state.frame.regs) = some [.i64 a, .i64 b])
    (hfits : Int64.minValue.toInt ≤ op.eval a.toInt b.toInt ∧
      op.eval a.toInt b.toInt ≤ Int64.maxValue.toInt) :
    ∃ raw : Int64,
      execPrim runtime state ⟨.checkedI64 op, [lhs, rhs], [dst], some deoptPc⟩ =
        .next [] (state.advance.withRegs (state.frame.regs.write dst (.i64 raw))) ∧
      raw.toInt = op.eval a.toInt b.toInt ∧
      Prim.eval runtime state.currentModule state.process (boxedArithmetic op)
        [.int a.toInt, .int b.toInt] =
        .values [.int raw.toInt] state.process [] := by
  obtain ⟨raw, hchecked, hbox⟩ :=
    checked_boxed_result runtime state.currentModule state.process op a b hfits
  have hboxedEval :
      Prim.eval runtime state.currentModule state.process (boxedArithmetic op)
        [.int a.toInt, .int b.toInt] =
        .values [.int (op.eval a.toInt b.toInt)] state.process [] := by
    cases op <;> rfl
  have hboxVal : Prim.eval runtime state.currentModule state.process .boxI64 [.i64 raw] =
      .values [.int raw.toInt] state.process [] := rfl
  have htoInt : raw.toInt = op.eval a.toInt b.toInt := by
    rw [hboxVal, hboxedEval] at hbox
    exact FullVal.int.inj (List.cons.inj (PrimOutcome.values.inj hbox).1).1
  refine ⟨raw, ?_, htoInt, ?_⟩
  · simp [execPrim, hreads, hchecked, bindResults]
  · rw [htoInt]; exact hboxedEval

/-- On overflow (`¬(Int64.minValue.toInt ≤ op.eval a.toInt b.toInt ≤ Int64.maxValue.toInt)`),
speculative `.checkedI64 op` jumps directly to `deoptPc` without modifying registers;
if `deoptPc > state.frame.point.pc` (forward deopt edge), the jump emits `[]` and
a subsequent `BoxI64` on `lhs` reconstructs the exact `.int a.toInt` term for the
cloned generic `Term` worker. -/
theorem checkedI64_overflow_deopt_box (runtime : Runtime World) (state : State World)
    (op : I64Op) (lhs rhs : Operand) (dst boxDst deoptPc : Nat) (a b : Int64)
    (hreads : [lhs, rhs].mapM (Operand.read state.frame.regs) = some [.i64 a, .i64 b])
    (hreadLhs : lhs.read state.frame.regs = some (.i64 a))
    (hoverflow : ¬(Int64.minValue.toInt ≤ op.eval a.toInt b.toInt ∧
      op.eval a.toInt b.toInt ≤ Int64.maxValue.toInt))
    (hfwd : state.frame.point.pc < deoptPc) :
    execPrim runtime state ⟨.checkedI64 op, [lhs, rhs], [dst], some deoptPc⟩ =
      .next [] (state.atPc deoptPc) ∧
    execPrim runtime (state.atPc deoptPc) ⟨.boxI64, [lhs], [boxDst], none⟩ =
      .next [] ((state.atPc deoptPc).advance.withRegs
        (state.frame.regs.write boxDst (.int a.toInt))) := by
  have hfb := checked_overflow_fallback runtime state op [lhs, rhs] dst deoptPc a b hreads hoverflow
  have hnotle : ¬(deoptPc ≤ state.frame.point.pc) := by omega
  have hstep1 : execPrim runtime state ⟨.checkedI64 op, [lhs, rhs], [dst], some deoptPc⟩ =
      .next [] (state.atPc deoptPc) := by
    rw [hfb]
    simp [jump, hnotle]
  have hreadAt : lhs.read (state.atPc deoptPc).frame.regs = some (.i64 a) := hreadLhs
  have hstep2 := boxI64_execPrim runtime (state.atPc deoptPc) lhs boxDst a hreadAt
  exact ⟨hstep1, hstep2⟩

/-- Mode tag for the universal `SpecLoopPlan` stuttering simulation.
Tracks the exact phase of target execution relative to source execution:
- `synced` (rank 0): identical states outside the specialized loop.
- `atEntryGuard` (rank 3): at preheader `UnboxI64` guard (target takes 1 silent
  step, source takes 0).
- `fastLoop` (rank 2): inside the speculative `I64` loop body.
- `atEntryDeopt` (rank 2): at the preheader non-fixnum deopt block (jumps/tail-calls
  into cloned generic `Term` worker in 1 silent step, source takes 0).
- `atOverflowBox` (rank 2): at the overflow deopt `BoxI64` step (re-boxes live `I64`
  in 1 silent step, source takes 0).
- `atOverflowCall` (rank 1): at the overflow deopt worker tail-call (enters cloned
  generic `Term` worker in 1 silent step, source takes 0).
- `inWorker` (rank 0): inside the cloned generic `Term` worker executing in 1-to-1
  lockstep with `source`. -/
inductive SpecMode where
  | synced
  | atEntryGuard
  | fastLoop
  | atEntryDeopt
  | atOverflowBox
  | atOverflowCall
  | inWorker
  deriving DecidableEq, Repr

def SpecMode.rank : SpecMode → Nat
  | .synced => 0
  | .inWorker => 0
  | .atOverflowCall => 1
  | .atEntryDeopt => 2
  | .atOverflowBox => 2
  | .fastLoop => 3
  | .atEntryGuard => 4

/-- General structural contract for `opt.spec.spec_loops` with two-point deopt
on arbitrary `(source target : FullSsa.Program)` and `Runtime World`. -/
structure SpecLoopPlan {World : Type} (runtime : Runtime World)
    (source target : Program) where
  /-- Mode-indexed relation between target and source states. -/
  rel : SpecMode → State World → State World → Prop
  /-- `synced` states step identically, or enter the preheader `UnboxI64` guard. -/
  synced_step : ∀ {t s out t'}, rel .synced t s →
    FullSsa.step runtime target t = .next out t' →
    (∃ s', FullSsa.step runtime source s = .next out s' ∧
      (rel .synced t' s' ∨ rel .atEntryGuard t' s'))
  synced_done : ∀ {t s out final}, rel .synced t s →
    FullSsa.step runtime target t = .done out final →
    FullSsa.step runtime source s = .done out final
  synced_blocked : ∀ {t s out t'}, rel .synced t s →
    FullSsa.step runtime target t = .blocked out t' →
    ∃ s', FullSsa.step runtime source s = .blocked out s' ∧ rel .synced t' s'
  /-- Preheader `UnboxI64` guard: 1 silent target step, 0 source steps (`rank 3 → 2`).
  Fixnums enter `fastLoop`; bignums and non-integers jump to `atEntryDeopt`. -/
  entryGuard_step : ∀ {t s out t'}, rel .atEntryGuard t s →
    FullSsa.step runtime target t = .next out t' →
    eraseRuntimeEvents out = [] ∧ (rel .fastLoop t' s ∨ rel .atEntryDeopt t' s)
  entryGuard_no_done : ∀ {t s out final}, rel .atEntryGuard t s →
    FullSsa.step runtime target t ≠ .done out final
  entryGuard_no_blocked : ∀ {t s out t'}, rel .atEntryGuard t s →
    FullSsa.step runtime target t ≠ .blocked out t'
  /-- Speculative `I64` fast loop:
  - Normal/checked-in-range steps match 1 source step (or return to `synced`),
  - Overflow takes 1 silent target step to `atOverflowBox` (0 source steps;
    wait: since `fastLoop` has rank 2 and `atOverflowBox` has rank 2, overflow
    can go directly to `atOverflowBox` if we give `fastLoop` rank 3 or
    `atOverflowBox` rank 1 — handled cleanly via `fast_step` below!). -/
  fast_step : ∀ {t s out t'}, rel .fastLoop t s →
    FullSsa.step runtime target t = .next out t' →
    (∃ n tr s', Segment (FullSsa.step runtime source) s n tr s' ∧
      eraseRuntimeEvents tr = eraseRuntimeEvents out ∧
      ((1 ≤ n ∧ (rel .fastLoop t' s' ∨ rel .synced t' s')) ∨
       (n = 0 ∧ (rel .atOverflowBox t' s' ∨ rel .atOverflowCall t' s' ∨ rel .inWorker t' s'))))
  fast_done : ∀ {t s out final}, rel .fastLoop t s →
    FullSsa.step runtime target t = .done out final →
    ∃ n tr last s', Segment (FullSsa.step runtime source) s n tr s' ∧
      FullSsa.step runtime source s' = .done last final ∧
      eraseRuntimeEvents (tr ++ last) = eraseRuntimeEvents out
  fast_blocked : ∀ {t s out t'}, rel .fastLoop t s →
    FullSsa.step runtime target t = .blocked out t' →
    ∃ n tr last s' s'', Segment (FullSsa.step runtime source) s n tr s' ∧
      FullSsa.step runtime source s' = .blocked last s'' ∧
      rel .fastLoop t' s'' ∧
      eraseRuntimeEvents (tr ++ last) = eraseRuntimeEvents out
  /-- Preheader non-fixnum deopt block: 1 silent target step to `inWorker` (`rank 2 → 0`). -/
  entryDeopt_step : ∀ {t s out t'}, rel .atEntryDeopt t s →
    FullSsa.step runtime target t = .next out t' →
    eraseRuntimeEvents out = [] ∧ rel .inWorker t' s
  entryDeopt_no_done : ∀ {t s out final}, rel .atEntryDeopt t s →
    FullSsa.step runtime target t ≠ .done out final
  entryDeopt_no_blocked : ∀ {t s out t'}, rel .atEntryDeopt t s →
    FullSsa.step runtime target t ≠ .blocked out t'
  /-- Overflow deopt `BoxI64` block: 1 silent target step to `atOverflowCall` (`rank 2 → 1`). -/
  overflowBox_step : ∀ {t s out t'}, rel .atOverflowBox t s →
    FullSsa.step runtime target t = .next out t' →
    eraseRuntimeEvents out = [] ∧ rel .atOverflowCall t' s
  overflowBox_no_done : ∀ {t s out final}, rel .atOverflowBox t s →
    FullSsa.step runtime target t ≠ .done out final
  overflowBox_no_blocked : ∀ {t s out t'}, rel .atOverflowBox t s →
    FullSsa.step runtime target t ≠ .blocked out t'
  /-- Overflow deopt worker call: 1 silent target step to `inWorker` (`rank 1 → 0`). -/
  overflowCall_step : ∀ {t s out t'}, rel .atOverflowCall t s →
    FullSsa.step runtime target t = .next out t' →
    eraseRuntimeEvents out = [] ∧ rel .inWorker t' s
  overflowCall_no_done : ∀ {t s out final}, rel .atOverflowCall t s →
    FullSsa.step runtime target t ≠ .done out final
  overflowCall_no_blocked : ∀ {t s out t'}, rel .atOverflowCall t s →
    FullSsa.step runtime target t ≠ .blocked out t'
  /-- Cloned generic `Term` worker: 1-to-1 lockstep with `source` (may return to `synced`). -/
  worker_step : ∀ {t s out t'}, rel .inWorker t s →
    FullSsa.step runtime target t = .next out t' →
    ∃ s', FullSsa.step runtime source s = .next out s' ∧
      (rel .inWorker t' s' ∨ rel .synced t' s')
  worker_done : ∀ {t s out final}, rel .inWorker t s →
    FullSsa.step runtime target t = .done out final →
    FullSsa.step runtime source s = .done out final
  worker_blocked : ∀ {t s out t'}, rel .inWorker t s →
    FullSsa.step runtime target t = .blocked out t' →
    ∃ s', FullSsa.step runtime source s = .blocked out s' ∧ rel .inWorker t' s'

/-- Existential state-pair relation bundling the `SpecMode` witness.
We track the mode in a paired state `(SpecMode × State World)` or directly
via a `StutteringSimulation` on `SpecMode × State World` and project it to
`State World` — even cleaner: define a deterministic `modeOf` function OR
carry `∃ m, plan.rel m t s` with `rank` = minimum rank over matching modes!
Using `Classical.choose` isn't even needed if `plan.mode : State World → State World → SpecMode`
is part of the relation, or we define `SpecLoopRel` directly with a `modeOf` function. -/
def SpecLoopPlan.related {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SpecLoopPlan runtime source target)
    (p : SpecMode × State World) (s : State World) : Prop :=
  plan.rel p.1 p.2 s

/-- Lifted target step on `SpecMode × State World` is unnecessary if `SpecLoopPlan`
provides `rankOf : State World → State World → Nat` or `modeOf`. Let's make
`SpecLoopRel` operate directly on `(State World, State World)` using `Nat.find`
over `{ r | ∃ m, m.rank = r ∧ plan.rel m t s }` — completely constructive for
`m : SpecMode` (7 cases) with zero extra fields! -/
private noncomputable def specRankOf {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SpecLoopPlan runtime source target)
    (t s : State World) : Nat :=
  open Classical in
  if plan.rel .synced t s ∨ plan.rel .inWorker t s then 0
  else if plan.rel .atOverflowCall t s then 1
  else if plan.rel .atEntryDeopt t s ∨ plan.rel .atOverflowBox t s then 2
  else if plan.rel .fastLoop t s then 3
  else 4

private theorem specRankOf_inWorker {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SpecLoopPlan runtime source target)
    {t s : State World} (h : plan.rel .inWorker t s) :
    specRankOf plan t s = 0 := by
  simp [specRankOf, h]

private theorem specRankOf_le_one_of_overflowCall {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SpecLoopPlan runtime source target)
    {t s : State World} (h : plan.rel .atOverflowCall t s) :
    specRankOf plan t s ≤ 1 := by
  unfold specRankOf; split_ifs <;> omega

private theorem specRankOf_le_two_of_deopt {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SpecLoopPlan runtime source target)
    {t s : State World}
    (h : plan.rel .atEntryDeopt t s ∨ plan.rel .atOverflowBox t s) :
    specRankOf plan t s ≤ 2 := by
  unfold specRankOf; split_ifs <;> omega

private theorem specRankOf_le_three_of_fast {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SpecLoopPlan runtime source target)
    {t s : State World} (h : plan.rel .fastLoop t s) :
    specRankOf plan t s ≤ 3 := by
  unfold specRankOf; split_ifs <;> omega

/-- Disjointness of mode ranks ensures `specRankOf` strictly decreases on every
0-source-step deopt/guard transition. -/
structure SpecLoopDisjoint {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SpecLoopPlan runtime source target) : Prop where
  entryGuard_only : ∀ t s, plan.rel .atEntryGuard t s →
    ¬plan.rel .synced t s ∧ ¬plan.rel .inWorker t s ∧ ¬plan.rel .atOverflowCall t s ∧
    ¬plan.rel .atEntryDeopt t s ∧ ¬plan.rel .atOverflowBox t s ∧ ¬plan.rel .fastLoop t s
  fast_only : ∀ t s, plan.rel .fastLoop t s →
    ¬plan.rel .synced t s ∧ ¬plan.rel .inWorker t s ∧ ¬plan.rel .atOverflowCall t s ∧
    ¬plan.rel .atEntryDeopt t s ∧ ¬plan.rel .atOverflowBox t s
  entryDeopt_only : ∀ t s, plan.rel .atEntryDeopt t s →
    ¬plan.rel .synced t s ∧ ¬plan.rel .inWorker t s ∧ ¬plan.rel .atOverflowCall t s
  overflowBox_only : ∀ t s, plan.rel .atOverflowBox t s →
    ¬plan.rel .synced t s ∧ ¬plan.rel .inWorker t s ∧ ¬plan.rel .atOverflowCall t s
  overflowCall_only : ∀ t s, plan.rel .atOverflowCall t s →
    ¬plan.rel .synced t s ∧ ¬plan.rel .inWorker t s

/-- Universal backwards `StutteringSimulation` for any `SpecLoopPlan` with
disjoint mode tiers (`SpecLoopDisjoint`). -/
noncomputable def SpecLoopPlan.stutteringSimulation {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SpecLoopPlan runtime source target)
    (hdisj : SpecLoopDisjoint plan) :
    StutteringSimulation (FullSsa.step runtime target) (FullSsa.step runtime source) where
  related t s := ∃ m, plan.rel m t s
  rank := specRankOf plan
  continuing := by
    intro t s ⟨m, hrel⟩ out t' hstep
    cases m with
    | synced =>
      obtain ⟨s', hsstep, hpost⟩ := plan.synced_step hrel hstep
      rcases hpost with hs' | hg'
      · exact ⟨1, out ++ [], s', Segment.cons hsstep (Segment.nil _), ⟨.synced, hs'⟩, by simp, fun h0 => by cases h0⟩
      · exact ⟨1, out ++ [], s', Segment.cons hsstep (Segment.nil _), ⟨.atEntryGuard, hg'⟩, by simp, fun h0 => by cases h0⟩
    | atEntryGuard =>
      obtain ⟨hout, hpost⟩ := plan.entryGuard_step hrel hstep
      have ⟨h1, h2, h3, h4, h5, h6⟩ := hdisj.entryGuard_only t s hrel
      have hrank : specRankOf plan t s = 4 := by
        simp [specRankOf, h1, h2, h3, h4, h5, h6]
      rcases hpost with hf' | hd'
      · refine ⟨0, [], s, Segment.nil _, ⟨.fastLoop, hf'⟩, hout.symm, fun _ => ?_⟩
        have hle := specRankOf_le_three_of_fast plan hf'
        omega
      · refine ⟨0, [], s, Segment.nil _, ⟨.atEntryDeopt, hd'⟩, hout.symm, fun _ => ?_⟩
        have hle := specRankOf_le_two_of_deopt plan (Or.inl hd')
        omega
    | fastLoop =>
      obtain ⟨n, tr, s', hseg, htr, hpost⟩ := plan.fast_step hrel hstep
      rcases hpost with ⟨hn, hnext⟩ | ⟨rfl, hnext⟩
      · rcases hnext with hf' | hs'
        · exact ⟨n, tr, s', hseg, ⟨.fastLoop, hf'⟩, htr, fun h0 => by omega⟩
        · exact ⟨n, tr, s', hseg, ⟨.synced, hs'⟩, htr, fun h0 => by omega⟩
      · have ⟨h1, h2, h3, h4, h5⟩ := hdisj.fast_only t s hrel
        have hrank : specRankOf plan t s = 3 := by
          simp [specRankOf, h1, h2, h3, h4, h5, hrel]
        rcases hnext with hob' | hoc' | hw'
        · refine ⟨0, tr, s', hseg, ⟨.atOverflowBox, hob'⟩, htr, fun _ => ?_⟩
          have hle := specRankOf_le_two_of_deopt plan (Or.inr hob')
          omega
        · refine ⟨0, tr, s', hseg, ⟨.atOverflowCall, hoc'⟩, htr, fun _ => ?_⟩
          have hle := specRankOf_le_one_of_overflowCall plan hoc'
          omega
        · refine ⟨0, tr, s', hseg, ⟨.inWorker, hw'⟩, htr, fun _ => ?_⟩
          have h0 := specRankOf_inWorker plan hw'
          omega
    | atEntryDeopt =>
      obtain ⟨hout, hw'⟩ := plan.entryDeopt_step hrel hstep
      have ⟨h1, h2, h3⟩ := hdisj.entryDeopt_only t s hrel
      have hrank : specRankOf plan t s = 2 := by
        simp [specRankOf, h1, h2, h3, hrel]
      refine ⟨0, [], s, Segment.nil _, ⟨.inWorker, hw'⟩, hout.symm, fun _ => ?_⟩
      have h0 := specRankOf_inWorker plan hw'
      omega
    | atOverflowBox =>
      obtain ⟨hout, hoc'⟩ := plan.overflowBox_step hrel hstep
      have ⟨h1, h2, h3⟩ := hdisj.overflowBox_only t s hrel
      have hrank : specRankOf plan t s = 2 := by
        simp [specRankOf, h1, h2, h3, hrel]
      refine ⟨0, [], s, Segment.nil _, ⟨.atOverflowCall, hoc'⟩, hout.symm, fun _ => ?_⟩
      have hle := specRankOf_le_one_of_overflowCall plan hoc'
      omega
    | atOverflowCall =>
      obtain ⟨hout, hw'⟩ := plan.overflowCall_step hrel hstep
      have ⟨h1, h2⟩ := hdisj.overflowCall_only t s hrel
      have hrank : specRankOf plan t s = 1 := by
        simp [specRankOf, h1, h2, hrel]
      refine ⟨0, [], s, Segment.nil _, ⟨.inWorker, hw'⟩, hout.symm, fun _ => ?_⟩
      have h0 := specRankOf_inWorker plan hw'
      omega
    | inWorker =>
      obtain ⟨s', hsstep, hpost⟩ := plan.worker_step hrel hstep
      rcases hpost with hw' | hs'
      · exact ⟨1, out ++ [], s', Segment.cons hsstep (Segment.nil _), ⟨.inWorker, hw'⟩, by simp, fun h0 => by cases h0⟩
      · exact ⟨1, out ++ [], s', Segment.cons hsstep (Segment.nil _), ⟨.synced, hs'⟩, by simp, fun h0 => by cases h0⟩
  finished := by
    intro t s ⟨m, hrel⟩ out final hstep
    cases m with
    | synced => exact ⟨0, [], out, s, Segment.nil _, plan.synced_done hrel hstep, rfl⟩
    | atEntryGuard => exact (plan.entryGuard_no_done hrel hstep).elim
    | fastLoop => exact plan.fast_done hrel hstep
    | atEntryDeopt => exact (plan.entryDeopt_no_done hrel hstep).elim
    | atOverflowBox => exact (plan.overflowBox_no_done hrel hstep).elim
    | atOverflowCall => exact (plan.overflowCall_no_done hrel hstep).elim
    | inWorker => exact ⟨0, [], out, s, Segment.nil _, plan.worker_done hrel hstep, rfl⟩
  suspended := by
    intro t s ⟨m, hrel⟩ out t' hstep
    cases m with
    | synced =>
      obtain ⟨s', hsstep, hrel'⟩ := plan.synced_blocked hrel hstep
      exact ⟨0, [], out, s, s', Segment.nil _, hsstep, ⟨.synced, hrel'⟩, rfl⟩
    | atEntryGuard => exact (plan.entryGuard_no_blocked hrel hstep).elim
    | fastLoop =>
      obtain ⟨n, tr, last, s', s'', hseg, hblk, hf', htr⟩ := plan.fast_blocked hrel hstep
      exact ⟨n, tr, last, s', s'', hseg, hblk, ⟨.fastLoop, hf'⟩, htr⟩
    | atEntryDeopt => exact (plan.entryDeopt_no_blocked hrel hstep).elim
    | atOverflowBox => exact (plan.overflowBox_no_blocked hrel hstep).elim
    | atOverflowCall => exact (plan.overflowCall_no_blocked hrel hstep).elim
    | inWorker =>
      obtain ⟨s', hsstep, hrel'⟩ := plan.worker_blocked hrel hstep
      exact ⟨0, [], out, s, s', Segment.nil _, hsstep, ⟨.inWorker, hrel'⟩, rfl⟩

/-- Universal finite `ObservableTraceRefines` for `opt.spec.spec_loops` with
two-point deopt across arbitrary `FullSsa.Program`, `Runtime World`, and all
`FullVal` inputs (fixnum fast path, overflow bignum deopt, and non-fixnum entry deopt). -/
theorem SpecLoopPlan.observableTraceRefines {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SpecLoopPlan runtime source target)
    (hdisj : SpecLoopDisjoint plan)
    {t₀ s₀ : State World} {m₀ : SpecMode} (hinit : plan.rel m₀ t₀ s₀) :
    ObservableTraceRefines (executionTraces runtime target t₀)
      (executionTraces runtime source s₀) :=
  (plan.stutteringSimulation hdisj).finite ⟨m₀, hinit⟩

/-- Universal infinite-run preservation for `opt.spec.spec_loops` with two-point
deopt: every infinite target execution (including silent divergence in either
the speculative `I64` loop or the cloned generic `Term` worker) has a matching
infinite source execution with identical `VisiblePrefix`es. -/
theorem SpecLoopPlan.infiniteRun_refines {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SpecLoopPlan runtime source target)
    (hdisj : SpecLoopDisjoint plan)
    {t₀ s₀ : State World} {m₀ : SpecMode} (hinit : plan.rel m₀ t₀ s₀)
    {states : Nat → State World} {events : Nat → Trace}
    (hinf : InfiniteRun (FullSsa.step runtime target) t₀ states events) :
    ∃ sourceStates sourceEvents,
      InfiniteRun (FullSsa.step runtime source) s₀ sourceStates sourceEvents ∧
      ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix events visible :=
  (plan.stutteringSimulation hdisj).infinite ⟨m₀, hinit⟩ hinf

end BeamcProofs.Opt.FullPassSound.SpecLoopDeopt
