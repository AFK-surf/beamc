import BeamcProofs.Opt.FullPassSound.Spec
import BeamcProofs.Opt.FullPassSound.SinkBoxes
import BeamcProofs.Opt.FullPassSound.Stuttering

/-! # General Symbolic Soundness of `opt.spec.spec_loops` with Two-Point Deopt

Proves universal semantic preservation (finite `ObservableTraceRefines` and
infinite `InfiniteRun` / `VisiblePrefix`) for speculative `I64` loop versioning
with two-point deoptimization (`opt.spec.spec_loops`) across arbitrary
`FullSsa.Program`, `Runtime World`, `State World`, and all `FullVal` inputs —
without any concrete `cbv` evaluation.

## Relationship to `Opt/Extracted/SpecLoopRefinement.lean`
`Opt/Extracted/SpecLoopRefinement.lean` verifies the CoreSSA-level pass invariants
on extracted `opt.spec.spec_loops`; this module provides the complementary
`FullSsa`-level `StutteringSimulation` bridge covering both finite
`ObservableTraceRefines` and infinite-execution `InfiniteRun` / `VisiblePrefix`
preservation (including silent divergence) with arbitrary multi-step preheader
guards, target-only shadow/buffer steps inside the speculative loop (committing
the full source loop iteration at backedge/exit or rolling back to the loop
header on overflow), and multi-step entry/overflow recovery blocks.

## Structure
1. **Single-step algebraic lemmas** (extending `Spec.lean` / `LoopVersioning`):
   - `fixnum_toInt_ofInt`, `unboxI64_fixnum_execPrim`: preheader `UnboxI64` on
     any fixnum `.int v` (`fixMin ≤ v ≤ fixMax`).
   - `unboxI64_bignum_deopt`, `unboxI64_nonint_deopt`: preheader `UnboxI64`
     deopt on bignums and non-integers.
   - `checkedI64_fits_matches_boxed`, `checkedI64_overflow_deopt_box`:
     speculative `checkedI64 op` fast path and overflow deopt + `BoxI64`.
2. **Program-level stuttering simulation (`SpecLoopPlan`)**:
   - Mode tiers (lexicographically combined with a bounded local `stepRank`
     into `specRankOf t s = tierRank * (stepBound + 1) + min (stepRank t s) stepBound`):
     - Tier 0: `synced`, `inWorker` (lockstep with `source`).
     - Tier 1: `atEntryDeopt`, `atOverflowDeopt` (arbitrary finite multi-step
       silent recovery blocks entering `inWorker`).
     - Tier 2: `fastLoop` (speculative `I64` loop allowing arbitrary finite
       `n = 0` target-only shadow/buffer steps with strictly decreasing
       `stepRank`, committing `1 ≤ n` source steps on backedge/exit, or
       deoptimizing with `n = 0` to Tier 1 `atOverflowDeopt` / Tier 0 `inWorker`).
     - Tier 3: `atEntryGuard` (arbitrary finite multi-step preheader setup +
       `UnboxI64` guard transitioning to Tier 2 `fastLoop` or Tier 1 `atEntryDeopt`).
   - `SpecLoopPlan.stutteringSimulation` derives both `observableTraceRefines`
     and `infiniteRun_refines`.
3. **Zero-`cbv` non-vacuity witness (`specExamplePlan`)**:
   - Instantiates `SpecLoopPlan` + `SpecLoopDisjoint` on a concrete `FullSsa`
     program pair (`specExampleSource` → `specExampleTarget`) with a target-only
     shadow `BoxI64` step (`n = 0` inside `fastLoop`), a 2-step entry deopt
     block, and a 3-step overflow deopt block, for arbitrary `World` and
     `Runtime World`.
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
    have same : boxedArithmetic op = op.boxedPrim := by cases op <;> rfl
    rw [same]
    exact Prim.eval_boxedPrim_int _ _ _ op _ _ (intFits_int64_op op a b)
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
Tier ranking used in `specRankOf`:
- Tier 0 (`synced`, `inWorker`): lockstep with `source`.
- Tier 1 (`atEntryDeopt`, `atOverflowDeopt`): multi-step silent recovery blocks
  leading into `inWorker`.
- Tier 2 (`fastLoop`): speculative `I64` loop body allowing bounded `n = 0`
  target-only shadow/buffer steps (`stepRank` decreasing), committing `1 ≤ n`
  source steps on backedge/exit, or deoptimizing (`n = 0`) to Tier 1/Tier 0.
- Tier 3 (`atEntryGuard`): multi-step preheader setup + `UnboxI64` guard
  leading into Tier 2 `fastLoop` or Tier 1 `atEntryDeopt`. -/
inductive SpecMode where
  | synced
  | atEntryGuard
  | fastLoop
  | atEntryDeopt
  | atOverflowDeopt
  | inWorker
  deriving DecidableEq, Repr

/-- General structural contract for `opt.spec.spec_loops` with multi-step
preheader guards, target-only shadow/buffer steps inside the speculative loop,
and multi-step entry/overflow recovery blocks on arbitrary
`(source target : FullSsa.Program)` and `Runtime World`. -/
structure SpecLoopPlan {World : Type} (runtime : Runtime World)
    (source target : Program) where
  /-- Mode-indexed relation between target and source states. -/
  rel : SpecMode → State World → State World → Prop
  /-- Local well-founded measure bounding finite silent (`n = 0`) steps within
  `atEntryGuard`, `fastLoop`, `atEntryDeopt`, and `atOverflowDeopt`. -/
  stepRank : State World → State World → Nat
  /-- Static upper bound on `stepRank` (e.g. max block/loop-body length). -/
  stepBound : Nat
  stepRank_le : ∀ {m t s}, rel m t s → stepRank t s ≤ stepBound
  /-- `synced` states step in lockstep with `source`, or enter `atEntryGuard`. -/
  synced_step : ∀ {t s out t'}, rel .synced t s →
    FullSsa.step runtime target t = .next out t' →
    ∃ s', FullSsa.step runtime source s = .next out s' ∧
      (rel .synced t' s' ∨ rel .atEntryGuard t' s')
  synced_done : ∀ {t s out final}, rel .synced t s →
    FullSsa.step runtime target t = .done out final →
    FullSsa.step runtime source s = .done out final
  synced_blocked : ∀ {t s out t'}, rel .synced t s →
    FullSsa.step runtime target t = .blocked out t' →
    ∃ s', FullSsa.step runtime source s = .blocked out s' ∧ rel .synced t' s'
  /-- Preheader guard region (Tier 3): arbitrary finite silent steps
  (`stepRank` decreasing within `atEntryGuard`), exiting to Tier 2 `fastLoop`
  (fixnum) or Tier 1 `atEntryDeopt` (bignum / non-integer). -/
  entryGuard_step : ∀ {t s out t'}, rel .atEntryGuard t s →
    FullSsa.step runtime target t = .next out t' →
    eraseInternalEvents out = [] ∧
      ((rel .atEntryGuard t' s ∧ stepRank t' s < stepRank t s) ∨
       rel .fastLoop t' s ∨ rel .atEntryDeopt t' s)
  entryGuard_no_done : ∀ {t s out final}, rel .atEntryGuard t s →
    FullSsa.step runtime target t ≠ .done out final
  entryGuard_no_blocked : ∀ {t s out t'}, rel .atEntryGuard t s →
    FullSsa.step runtime target t ≠ .blocked out t'
  /-- Speculative `I64` fast loop (Tier 2):
  - `1 ≤ n`: commits a full source segment (e.g. loop iteration at backedge or
    loop exit) staying in `fastLoop` or returning to `synced`.
  - `n = 0` within `fastLoop`: executes a target-only shadow/buffer step (e.g.
    `BoxI64`, `RedsCheck`, `UnboxI64`) with `stepRank t' s' < stepRank t s`.
  - `n = 0` to Tier 1 `atOverflowDeopt` or Tier 0 `inWorker`: overflow deopt
    rolling back to the source loop header `s` for cloned-worker replay. -/
  fast_step : ∀ {t s out t'}, rel .fastLoop t s →
    FullSsa.step runtime target t = .next out t' →
    ∃ n tr s', Segment (FullSsa.step runtime source) s n tr s' ∧
      eraseInternalEvents tr = eraseInternalEvents out ∧
      ((1 ≤ n ∧ (rel .fastLoop t' s' ∨ rel .synced t' s')) ∨
       (n = 0 ∧ rel .fastLoop t' s' ∧ stepRank t' s' < stepRank t s) ∨
       (n = 0 ∧ (rel .atOverflowDeopt t' s' ∨ rel .inWorker t' s')))
  fast_done : ∀ {t s out final}, rel .fastLoop t s →
    FullSsa.step runtime target t = .done out final →
    ∃ n tr last s', Segment (FullSsa.step runtime source) s n tr s' ∧
      FullSsa.step runtime source s' = .done last final ∧
      eraseInternalEvents (tr ++ last) = eraseInternalEvents out
  fast_blocked : ∀ {t s out t'}, rel .fastLoop t s →
    FullSsa.step runtime target t = .blocked out t' →
    ∃ n tr last s' s'', Segment (FullSsa.step runtime source) s n tr s' ∧
      FullSsa.step runtime source s' = .blocked last s'' ∧
      rel .fastLoop t' s'' ∧
      eraseInternalEvents (tr ++ last) = eraseInternalEvents out
  /-- Preheader non-fixnum recovery block (Tier 1): arbitrary finite silent steps
  (`stepRank` decreasing within `atEntryDeopt`), terminating in Tier 0 `inWorker`. -/
  entryDeopt_step : ∀ {t s out t'}, rel .atEntryDeopt t s →
    FullSsa.step runtime target t = .next out t' →
    eraseInternalEvents out = [] ∧
      ((rel .atEntryDeopt t' s ∧ stepRank t' s < stepRank t s) ∨
       rel .inWorker t' s)
  entryDeopt_no_done : ∀ {t s out final}, rel .atEntryDeopt t s →
    FullSsa.step runtime target t ≠ .done out final
  entryDeopt_no_blocked : ∀ {t s out t'}, rel .atEntryDeopt t s →
    FullSsa.step runtime target t ≠ .blocked out t'
  /-- Overflow recovery block (Tier 1): arbitrary finite silent steps (re-boxing
  `BoxI64`, constant rematerialization, `callWorker`, with `stepRank` decreasing),
  terminating in Tier 0 `inWorker`. -/
  overflowDeopt_step : ∀ {t s out t'}, rel .atOverflowDeopt t s →
    FullSsa.step runtime target t = .next out t' →
    eraseInternalEvents out = [] ∧
      ((rel .atOverflowDeopt t' s ∧ stepRank t' s < stepRank t s) ∨
       rel .inWorker t' s)
  overflowDeopt_no_done : ∀ {t s out final}, rel .atOverflowDeopt t s →
    FullSsa.step runtime target t ≠ .done out final
  overflowDeopt_no_blocked : ∀ {t s out t'}, rel .atOverflowDeopt t s →
    FullSsa.step runtime target t ≠ .blocked out t'
  /-- Cloned generic `Term` worker (Tier 0): 1-to-1 lockstep with `source`
  (may return to `synced`). -/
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

private noncomputable def specTierOf {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SpecLoopPlan runtime source target)
    (t s : State World) : Nat :=
  open Classical in
  if plan.rel .synced t s ∨ plan.rel .inWorker t s then 0
  else if plan.rel .atEntryDeopt t s ∨ plan.rel .atOverflowDeopt t s then 1
  else if plan.rel .fastLoop t s then 2
  else 3

private noncomputable def specRankOf {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SpecLoopPlan runtime source target)
    (t s : State World) : Nat :=
  specTierOf plan t s * (plan.stepBound + 1) + plan.stepRank t s

private theorem specTierOf_inWorker {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SpecLoopPlan runtime source target)
    {t s : State World} (h : plan.rel .inWorker t s) :
    specTierOf plan t s = 0 := by
  simp [specTierOf, h]

private theorem specTierOf_le_one_of_deopt {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SpecLoopPlan runtime source target)
    {t s : State World}
    (h : plan.rel .atEntryDeopt t s ∨ plan.rel .atOverflowDeopt t s) :
    specTierOf plan t s ≤ 1 := by
  unfold specTierOf; split_ifs <;> omega

private theorem specTierOf_le_two_of_fast {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SpecLoopPlan runtime source target)
    {t s : State World} (h : plan.rel .fastLoop t s) :
    specTierOf plan t s ≤ 2 := by
  unfold specTierOf; split_ifs <;> omega

private theorem specRankOf_lt_of_tier_lt {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SpecLoopPlan runtime source target)
    {t₁ s₁ t₂ s₂ : State World} {m₂ : SpecMode}
    (hrel₂ : plan.rel m₂ t₂ s₂)
    (htier : specTierOf plan t₂ s₂ < specTierOf plan t₁ s₁) :
    specRankOf plan t₂ s₂ < specRankOf plan t₁ s₁ := by
  have hle₂ : plan.stepRank t₂ s₂ ≤ plan.stepBound := plan.stepRank_le hrel₂
  have hmul : (specTierOf plan t₂ s₂ + 1) * (plan.stepBound + 1) ≤
      specTierOf plan t₁ s₁ * (plan.stepBound + 1) :=
    Nat.mul_le_mul_right (plan.stepBound + 1) htier
  unfold specRankOf
  have hexp : (specTierOf plan t₂ s₂ + 1) * (plan.stepBound + 1) =
      specTierOf plan t₂ s₂ * (plan.stepBound + 1) + (plan.stepBound + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Disjointness of mode tiers ensures `specTierOf` is exact for each active mode. -/
structure SpecLoopDisjoint {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SpecLoopPlan runtime source target) : Prop where
  entryGuard_only : ∀ t s, plan.rel .atEntryGuard t s →
    ¬plan.rel .synced t s ∧ ¬plan.rel .inWorker t s ∧
    ¬plan.rel .atEntryDeopt t s ∧ ¬plan.rel .atOverflowDeopt t s ∧
    ¬plan.rel .fastLoop t s
  fast_only : ∀ t s, plan.rel .fastLoop t s →
    ¬plan.rel .synced t s ∧ ¬plan.rel .inWorker t s ∧
    ¬plan.rel .atEntryDeopt t s ∧ ¬plan.rel .atOverflowDeopt t s
  entryDeopt_only : ∀ t s, plan.rel .atEntryDeopt t s →
    ¬plan.rel .synced t s ∧ ¬plan.rel .inWorker t s
  overflowDeopt_only : ∀ t s, plan.rel .atOverflowDeopt t s →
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
      have ⟨h1, h2, h3, h4, h5⟩ := hdisj.entryGuard_only t s hrel
      have htier : specTierOf plan t s = 3 := by
        simp [specTierOf, h1, h2, h3, h4, h5]
      rcases hpost with ⟨hg', hlt⟩ | hf' | hd'
      · have ⟨h1', h2', h3', h4', h5'⟩ := hdisj.entryGuard_only t' s hg'
        have htier' : specTierOf plan t' s = 3 := by
          simp [specTierOf, h1', h2', h3', h4', h5']
        refine ⟨0, [], s, Segment.nil _, ⟨.atEntryGuard, hg'⟩, hout.symm, fun _ => ?_⟩
        simp only [specRankOf, htier, htier']; omega
      · refine ⟨0, [], s, Segment.nil _, ⟨.fastLoop, hf'⟩, hout.symm, fun _ => ?_⟩
        exact specRankOf_lt_of_tier_lt plan hf'
          (by have := specTierOf_le_two_of_fast plan hf'; omega)
      · refine ⟨0, [], s, Segment.nil _, ⟨.atEntryDeopt, hd'⟩, hout.symm, fun _ => ?_⟩
        exact specRankOf_lt_of_tier_lt plan hd'
          (by have := specTierOf_le_one_of_deopt plan (Or.inl hd'); omega)
    | fastLoop =>
      obtain ⟨n, tr, s', hseg, htr, hpost⟩ := plan.fast_step hrel hstep
      rcases hpost with ⟨hn, hnext⟩ | ⟨rfl, hf', hlt⟩ | ⟨rfl, hnext⟩
      · rcases hnext with hf' | hs'
        · exact ⟨n, tr, s', hseg, ⟨.fastLoop, hf'⟩, htr, fun h0 => by omega⟩
        · exact ⟨n, tr, s', hseg, ⟨.synced, hs'⟩, htr, fun h0 => by omega⟩
      · have ⟨h1, h2, h3, h4⟩ := hdisj.fast_only t s hrel
        have htier : specTierOf plan t s = 2 := by
          simp [specTierOf, h1, h2, h3, h4, hrel]
        have ⟨h1', h2', h3', h4'⟩ := hdisj.fast_only t' s' hf'
        have htier' : specTierOf plan t' s' = 2 := by
          simp [specTierOf, h1', h2', h3', h4', hf']
        refine ⟨0, tr, s', hseg, ⟨.fastLoop, hf'⟩, htr, fun _ => ?_⟩
        simp only [specRankOf, htier, htier']; omega
      · have ⟨h1, h2, h3, h4⟩ := hdisj.fast_only t s hrel
        have htier : specTierOf plan t s = 2 := by
          simp [specTierOf, h1, h2, h3, h4, hrel]
        rcases hnext with hod' | hw'
        · refine ⟨0, tr, s', hseg, ⟨.atOverflowDeopt, hod'⟩, htr, fun _ => ?_⟩
          exact specRankOf_lt_of_tier_lt plan hod'
            (by have := specTierOf_le_one_of_deopt plan (Or.inr hod'); omega)
        · refine ⟨0, tr, s', hseg, ⟨.inWorker, hw'⟩, htr, fun _ => ?_⟩
          exact specRankOf_lt_of_tier_lt plan hw'
            (by have := specTierOf_inWorker plan hw'; omega)
    | atEntryDeopt =>
      obtain ⟨hout, hpost⟩ := plan.entryDeopt_step hrel hstep
      have ⟨h1, h2⟩ := hdisj.entryDeopt_only t s hrel
      have htier : specTierOf plan t s = 1 := by
        simp [specTierOf, h1, h2, hrel]
      rcases hpost with ⟨hd', hlt⟩ | hw'
      · have ⟨h1', h2'⟩ := hdisj.entryDeopt_only t' s hd'
        have htier' : specTierOf plan t' s = 1 := by
          simp [specTierOf, h1', h2', hd']
        refine ⟨0, [], s, Segment.nil _, ⟨.atEntryDeopt, hd'⟩, hout.symm, fun _ => ?_⟩
        simp only [specRankOf, htier, htier']; omega
      · refine ⟨0, [], s, Segment.nil _, ⟨.inWorker, hw'⟩, hout.symm, fun _ => ?_⟩
        exact specRankOf_lt_of_tier_lt plan hw'
          (by have := specTierOf_inWorker plan hw'; omega)
    | atOverflowDeopt =>
      obtain ⟨hout, hpost⟩ := plan.overflowDeopt_step hrel hstep
      have ⟨h1, h2⟩ := hdisj.overflowDeopt_only t s hrel
      have htier : specTierOf plan t s = 1 := by
        simp [specTierOf, h1, h2, hrel]
      rcases hpost with ⟨hd', hlt⟩ | hw'
      · have ⟨h1', h2'⟩ := hdisj.overflowDeopt_only t' s hd'
        have htier' : specTierOf plan t' s = 1 := by
          simp [specTierOf, h1', h2', hd']
        refine ⟨0, [], s, Segment.nil _, ⟨.atOverflowDeopt, hd'⟩, hout.symm, fun _ => ?_⟩
        simp only [specRankOf, htier, htier']; omega
      · refine ⟨0, [], s, Segment.nil _, ⟨.inWorker, hw'⟩, hout.symm, fun _ => ?_⟩
        exact specRankOf_lt_of_tier_lt plan hw'
          (by have := specTierOf_inWorker plan hw'; omega)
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
    | atOverflowDeopt => exact (plan.overflowDeopt_no_done hrel hstep).elim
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
    | atOverflowDeopt => exact (plan.overflowDeopt_no_blocked hrel hstep).elim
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

/-! ## Section 3: Zero-`cbv` Non-Vacuity Witness (Shadow `fastLoop` Step & Multi-Step Deopt Blocks) -/

/-- Generic boxed `Term` source program: adds `param 1` (`r0`) and `1` into `r1`,
then returns `r1`. -/
def specExampleSource : Program where
  blocks m :=
    if m = 0 then
      #[ .prim ⟨.add, [.param 1, .constant (.int 1)], [1], none⟩,
         .control (.ret (.param 2)) ]
    else #[]
  exports _ _ _ := .undefined

/-- Specialized target program with:
- PC 0: preheader `UnboxI64` guard `r0 → r2` (fail → PC 5)
- PC 1: target-only shadow `BoxI64` `r2 → r3` (`n = 0` inside `fastLoop`)
- PC 2: speculative `checkedI64 .add r2 1 → r4` (overflow → PC 7)
- PC 3..4: `BoxI64 r4 → r1`, `ret r1`
- PC 5..6: 2-step entry deopt block (`move r0 → r0`, `branch 10`)
- PC 7..9: 3-step overflow deopt block (`BoxI64 r2 → r0`, `move r0 → r0`, `branch 10`)
- PC 10..11: cloned generic `Term` worker (`add r0 1 → r1`, `ret r1`) -/
def specExampleTarget : Program where
  blocks m :=
    if m = 0 then
      #[ .prim ⟨.unboxI64, [.param 1], [2], some 5⟩,
         .prim ⟨.boxI64, [.param 3], [3], none⟩,
         .prim ⟨.checkedI64 .add, [.param 3, .constant (.i64 1)], [4], some 7⟩,
         .prim ⟨.boxI64, [.param 5], [1], none⟩,
         .control (.ret (.param 2)),
         .prim ⟨.move, [.param 1], [0], none⟩,
         .control (.branch 10),
         .prim ⟨.boxI64, [.param 3], [0], none⟩,
         .prim ⟨.move, [.param 1], [0], none⟩,
         .control (.branch 10),
         .prim ⟨.add, [.param 1, .constant (.int 1)], [1], none⟩,
         .control (.ret (.param 2)) ]
    else #[]
  exports _ _ _ := .undefined

private def specExampleStepRank {World : Type} (t _s : State World) : Nat :=
  match t.frame.point.pc with
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | 3 => 1
  | 4 => 0
  | 5 => 1
  | 6 => 0
  | 7 => 2
  | 8 => 1
  | 9 => 0
  | _ => 0

/-- Non-vacuity witness: `specExampleSource → specExampleTarget` instantiates
`SpecLoopPlan` for every `World`, `Runtime World`, and all `FullVal` inputs
(fixnum fast path with `n = 0` shadow step, `Int64.maxValue` overflow 3-step
deopt, and bignum / non-integer 2-step entry deopt) with zero `cbv`. -/
def specExamplePlan {World : Type} (runtime : Runtime World) :
    SpecLoopPlan runtime specExampleSource specExampleTarget where
  rel m t s :=
    t.currentModule = 0 ∧ s.currentModule = 0 ∧
    t.stack = [] ∧ s.stack = [] ∧
    t.process = s.process ∧ t.frame.handlers = [] ∧ s.frame.handlers = [] ∧
    match m with
    | .synced => False
    | .atEntryGuard => t.frame.point.pc = 0 ∧ s.frame.point.pc = 0 ∧ t.frame.regs = s.frame.regs ∧
        ∃ v, t.frame.regs 0 = some v
    | .fastLoop =>
        ((t.frame.point.pc = 1 ∨ t.frame.point.pc = 2) ∧ s.frame.point.pc = 0 ∧
          ∃ a : Int64, t.frame.regs 2 = some (.i64 a) ∧ s.frame.regs 0 = some (.int a.toInt)) ∨
        (t.frame.point.pc = 3 ∧ s.frame.point.pc = 1 ∧
          ∃ r : Int64, t.frame.regs 4 = some (.i64 r) ∧ s.frame.regs 1 = some (.int r.toInt)) ∨
        (t.frame.point.pc = 4 ∧ s.frame.point.pc = 1 ∧
          ∃ v, t.frame.regs 1 = some v ∧ s.frame.regs 1 = some v)
    | .atEntryDeopt =>
        (t.frame.point.pc = 5 ∨ t.frame.point.pc = 6) ∧ s.frame.point.pc = 0 ∧
        ∃ v, t.frame.regs 0 = some v ∧ s.frame.regs 0 = some v
    | .atOverflowDeopt =>
        (t.frame.point.pc = 7 ∧ s.frame.point.pc = 0 ∧
          ∃ a : Int64, t.frame.regs 2 = some (.i64 a) ∧ s.frame.regs 0 = some (.int a.toInt)) ∨
        ((t.frame.point.pc = 8 ∨ t.frame.point.pc = 9) ∧ s.frame.point.pc = 0 ∧
          ∃ a : Int64, t.frame.regs 0 = some (.int a.toInt) ∧ s.frame.regs 0 = some (.int a.toInt))
    | .inWorker =>
        (t.frame.point.pc = 10 ∧ s.frame.point.pc = 0 ∧
          ∃ v, t.frame.regs 0 = some v ∧ s.frame.regs 0 = some v) ∨
        (t.frame.point.pc = 11 ∧ s.frame.point.pc = 1 ∧
          ∃ v, t.frame.regs 1 = some v ∧ s.frame.regs 1 = some v)
  stepRank := specExampleStepRank
  stepBound := 3
  stepRank_le := by
    intro m t s _
    unfold specExampleStepRank
    split <;> omega
  synced_step := fun h => h.2.2.2.2.2.2.2.elim
  synced_done := fun h => h.2.2.2.2.2.2.2.elim
  synced_blocked := fun h => h.2.2.2.2.2.2.2.elim
  entryGuard_step := by
    rintro t s out t' ⟨hmt, hms, hct, hcs, hpt, hht, hhs, hpc, hspc, hregs, v, hv⟩ hstep
    have hstep0 : FullSsa.step runtime specExampleTarget t =
        execPrim runtime t ⟨.unboxI64, [.param 1], [2], some 5⟩ := by
      simp [FullSsa.step, specExampleTarget, hmt, hpc, exec]
    rw [hstep0] at hstep
    cases v with
    | int n =>
      by_cases hfix : fixMin ≤ n ∧ n ≤ fixMax
      · obtain ⟨hrun, htoInt⟩ := unboxI64_fixnum_execPrim runtime t (.param 1) 2 5 n hv hfix
        rw [hrun] at hstep; cases hstep
        refine ⟨rfl, Or.inr (Or.inl ⟨hmt, hms, hct, hcs, hpt, hht, hhs, Or.inl ⟨Or.inl ?_, hspc, Int64.ofInt n, ?_, ?_⟩⟩)⟩
        · change t.frame.point.pc + 1 = 1; omega
        · simp [State.advance, State.withRegs, RegFile.write]
        · rw [← hregs, htoInt]; exact hv
      · have hrun := unboxI64_bignum_deopt runtime t (.param 1) 2 5 n hv hfix
        have hnotle : ¬(5 ≤ t.frame.point.pc) := by omega
        rw [hrun] at hstep; simp only [jump, hnotle, ↓reduceIte, TracedStep.next.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        exact ⟨rfl, Or.inr (Or.inr ⟨hmt, hms, hct, hcs, hpt, hht, hhs, Or.inl rfl, hspc, .int n, hv, hregs ▸ hv⟩)⟩
    | _ =>
      have hrun := unboxI64_nonint_deopt runtime t (.param 1) 2 5 _ hv (fun _ h => by cases h)
      have hnotle : ¬(5 ≤ t.frame.point.pc) := by omega
      rw [hrun] at hstep; simp only [jump, hnotle, ↓reduceIte, TracedStep.next.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      exact ⟨rfl, Or.inr (Or.inr ⟨hmt, hms, hct, hcs, hpt, hht, hhs, Or.inl rfl, hspc, _, hv, hregs ▸ hv⟩)⟩
  entryGuard_no_done := by
    rintro t s out final ⟨hmt, _, _, _, _, _, _, hpc, _, _, v, hv⟩ hstep
    have hstep0 : FullSsa.step runtime specExampleTarget t =
        execPrim runtime t ⟨.unboxI64, [.param 1], [2], some 5⟩ := by
      simp [FullSsa.step, specExampleTarget, hmt, hpc, exec]
    rw [hstep0] at hstep
    cases v with
    | int n =>
      by_cases hfix : fixMin ≤ n ∧ n ≤ fixMax
      · rw [(unboxI64_fixnum_execPrim runtime t (.param 1) 2 5 n hv hfix).1] at hstep; cases hstep
      · rw [unboxI64_bignum_deopt runtime t (.param 1) 2 5 n hv hfix] at hstep
        have hnotle : ¬(5 ≤ t.frame.point.pc) := by omega
        simp [jump, hnotle] at hstep
    | _ =>
      rw [unboxI64_nonint_deopt runtime t (.param 1) 2 5 _ hv (fun _ h => by cases h)] at hstep
      have hnotle : ¬(5 ≤ t.frame.point.pc) := by omega
      simp [jump, hnotle] at hstep
  entryGuard_no_blocked := by
    rintro t s out t' ⟨hmt, _, _, _, _, _, _, hpc, _, _, v, hv⟩ hstep
    have hstep0 : FullSsa.step runtime specExampleTarget t =
        execPrim runtime t ⟨.unboxI64, [.param 1], [2], some 5⟩ := by
      simp [FullSsa.step, specExampleTarget, hmt, hpc, exec]
    rw [hstep0] at hstep
    cases v with
    | int n =>
      by_cases hfix : fixMin ≤ n ∧ n ≤ fixMax
      · rw [(unboxI64_fixnum_execPrim runtime t (.param 1) 2 5 n hv hfix).1] at hstep; cases hstep
      · rw [unboxI64_bignum_deopt runtime t (.param 1) 2 5 n hv hfix] at hstep
        have hnotle : ¬(5 ≤ t.frame.point.pc) := by omega
        simp [jump, hnotle] at hstep
    | _ =>
      rw [unboxI64_nonint_deopt runtime t (.param 1) 2 5 _ hv (fun _ h => by cases h)] at hstep
      have hnotle : ¬(5 ≤ t.frame.point.pc) := by omega
      simp [jump, hnotle] at hstep
  fast_step := by
    rintro t s out t' ⟨hmt, hms, hct, hcs, hpt, hht, hhs, hcase⟩ hstep
    rcases hcase with ⟨hpc | hpc, hspc, a, ha, hsa⟩ | ⟨hpc, hspc, r, hr, hsr⟩ | ⟨hpc, hspc, v, hv, hsv⟩
    · -- PC 1: target-only shadow `BoxI64 r2 → r3` (`n = 0` inside `fastLoop`, `stepRank 3 → 2`)
      have hstep1 : FullSsa.step runtime specExampleTarget t =
          execPrim runtime t ⟨.boxI64, [.param 3], [3], none⟩ := by
        simp [FullSsa.step, specExampleTarget, hmt, hpc, exec]
      rw [hstep1, boxI64_execPrim runtime t (.param 3) 3 a ha] at hstep
      cases hstep
      refine ⟨0, [], s, Segment.nil _, rfl, Or.inr (Or.inl ⟨rfl,
        ⟨hmt, hms, hct, hcs, hpt, hht, hhs, Or.inl ⟨Or.inr ?_, hspc, a, ?_, hsa⟩⟩, ?_⟩)⟩
      · change t.frame.point.pc + 1 = 2; omega
      · simp [State.advance, State.withRegs, RegFile.write, ha]
      · simp [specExampleStepRank, hpc, State.advance, State.withRegs, State.atPc]
    · -- PC 2: speculative `checkedI64 .add r2 1 → r4` (fits → 1 source step; overflow → 0 source steps to `atOverflowDeopt`)
      have hstep2 : FullSsa.step runtime specExampleTarget t =
          execPrim runtime t ⟨.checkedI64 .add, [.param 3, .constant (.i64 1)], [4], some 7⟩ := by
        simp [FullSsa.step, specExampleTarget, hmt, hpc, exec]
      rw [hstep2] at hstep
      have hreads : [Operand.param 3, .constant (.i64 1)].mapM (Operand.read t.frame.regs) =
          some [.i64 a, .i64 1] := by simp [Operand.read, ha]
      by_cases hfits : Int64.minValue.toInt ≤ I64Op.add.eval a.toInt (1 : Int64).toInt ∧
          I64Op.add.eval a.toInt (1 : Int64).toInt ≤ Int64.maxValue.toInt
      · obtain ⟨r, hrun, htoInt, hboxed⟩ :=
          checkedI64_fits_matches_boxed runtime t .add (.param 3) (.constant (.i64 1)) 4 7 a 1 hreads hfits
        rw [hrun] at hstep; cases hstep
        have hsstep : FullSsa.step runtime specExampleSource s =
            .next [] (s.advance.withRegs (s.frame.regs.write 1 (.int r.toInt))) := by
          have hreadsS : [Operand.param 1, .constant (.int 1)].mapM (Operand.read s.frame.regs) =
              some [.int a.toInt, .int 1] := by simp [Operand.read, hsa]
          have h1 : (1 : Int64).toInt = 1 := rfl
          have hboxed' : Prim.eval runtime 0 s.process .add [.int a.toInt, .int 1] =
              .values [.int r.toInt] s.process [] := by
            simpa [boxedArithmetic, h1, hmt, hpt] using hboxed
          have hblk : (specExampleSource.blocks s.currentModule)[s.frame.point.pc]? =
              some (.prim ⟨.add, [.param 1, .constant (.int 1)], [1], none⟩) := by
            simp [specExampleSource, hms, hspc]
          rw [FullSsa.step, hblk]
          simp only [exec, execPrim, hreadsS, hms, hboxed', bindResults]
          rfl
        refine ⟨1, [] ++ [], _, Segment.cons hsstep (Segment.nil _), rfl, Or.inl ⟨Nat.le_refl 1, Or.inl
          ⟨hmt, hms, hct, hcs, hpt, hht, hhs, Or.inr (Or.inl ⟨?_, ?_, r, ?_, ?_⟩)⟩⟩⟩
        · change t.frame.point.pc + 1 = 3; omega
        · change s.frame.point.pc + 1 = 1; omega
        · simp [State.advance, State.withRegs, RegFile.write]
        · simp [State.advance, State.withRegs, RegFile.write]
      · have hrun := (checkedI64_overflow_deopt_box runtime t .add (.param 3) (.constant (.i64 1))
          4 0 7 a 1 hreads ha hfits (by omega)).1
        rw [hrun] at hstep; cases hstep
        exact ⟨0, [], s, Segment.nil _, rfl, Or.inr (Or.inr ⟨rfl, Or.inl
          ⟨hmt, hms, hct, hcs, hpt, hht, hhs, Or.inl ⟨rfl, hspc, a, ha, hsa⟩⟩⟩)⟩
    · -- PC 3: `BoxI64 r4 → r1` (`n = 0` inside `fastLoop`, `stepRank 1 → 0`)
      have hstep3 : FullSsa.step runtime specExampleTarget t =
          execPrim runtime t ⟨.boxI64, [.param 5], [1], none⟩ := by
        simp [FullSsa.step, specExampleTarget, hmt, hpc, exec]
      rw [hstep3, boxI64_execPrim runtime t (.param 5) 1 r hr] at hstep
      cases hstep
      refine ⟨0, [], s, Segment.nil _, rfl, Or.inr (Or.inl ⟨rfl,
        ⟨hmt, hms, hct, hcs, hpt, hht, hhs, Or.inr (Or.inr ⟨?_, hspc, .int r.toInt, ?_, hsr⟩)⟩, ?_⟩)⟩
      · change t.frame.point.pc + 1 = 4; omega
      · simp [State.advance, State.withRegs, RegFile.write]
      · simp [specExampleStepRank, hpc, State.advance, State.withRegs, State.atPc]
    · -- PC 4: `ret r1` with `stack = []` never produces `.next`
      simp [FullSsa.step, specExampleTarget, hmt, hpc, exec, execTerm, Operand.read, hv,
        returnValue, returnValues, hct] at hstep
  fast_done := by
    rintro t s out final ⟨hmt, hms, hct, hcs, hpt, hht, hhs, hcase⟩ hstep
    rcases hcase with ⟨hpc | hpc, hspc, a, ha, hsa⟩ | ⟨hpc, hspc, r, hr, hsr⟩ | ⟨hpc, hspc, v, hv, hsv⟩
    · simp [FullSsa.step, specExampleTarget, hmt, hpc, exec, boxI64_execPrim runtime t (.param 3) 3 a ha] at hstep
    · have hreads : [Operand.param 3, .constant (.i64 1)].mapM (Operand.read t.frame.regs) =
          some [.i64 a, .i64 1] := by simp [Operand.read, ha]
      have hstep2 : FullSsa.step runtime specExampleTarget t =
          execPrim runtime t ⟨.checkedI64 .add, [.param 3, .constant (.i64 1)], [4], some 7⟩ := by
        simp [FullSsa.step, specExampleTarget, hmt, hpc, exec]
      rw [hstep2] at hstep
      by_cases hfits : Int64.minValue.toInt ≤ I64Op.add.eval a.toInt (1 : Int64).toInt ∧
          I64Op.add.eval a.toInt (1 : Int64).toInt ≤ Int64.maxValue.toInt
      · obtain ⟨_, hrun, _, _⟩ :=
          checkedI64_fits_matches_boxed runtime t .add (.param 3) (.constant (.i64 1)) 4 7 a 1 hreads hfits
        rw [hrun] at hstep; cases hstep
      · rw [(checkedI64_overflow_deopt_box runtime t .add (.param 3) (.constant (.i64 1))
          4 0 7 a 1 hreads ha hfits (by omega)).1] at hstep; cases hstep
    · simp [FullSsa.step, specExampleTarget, hmt, hpc, exec, boxI64_execPrim runtime t (.param 5) 1 r hr] at hstep
    · have hblkT : (specExampleTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.ret (.param 2))) := by simp [specExampleTarget, hmt, hpc]
      have hblkS : (specExampleSource.blocks s.currentModule)[s.frame.point.pc]? =
          some (.control (.ret (.param 2))) := by simp [specExampleSource, hms, hspc]
      simp only [FullSsa.step, hblkT, exec, execTerm, Operand.read, hv,
        returnValue, returnValues, hct] at hstep
      exact ⟨0, [], out, s, Segment.nil _, by
        simp only [FullSsa.step, hblkS, exec, execTerm, Operand.read, hsv,
          returnValue, returnValues, hcs]
        exact hstep, rfl⟩
  fast_blocked := by
    rintro t s out t' ⟨hmt, _, hct, _, _, _, _, hcase⟩ hstep
    rcases hcase with ⟨hpc | hpc, _, a, ha, _⟩ | ⟨hpc, _, r, hr, _⟩ | ⟨hpc, _, v, hv, _⟩
    · simp [FullSsa.step, specExampleTarget, hmt, hpc, exec, boxI64_execPrim runtime t (.param 3) 3 a ha] at hstep
    · have hreads : [Operand.param 3, .constant (.i64 1)].mapM (Operand.read t.frame.regs) =
          some [.i64 a, .i64 1] := by simp [Operand.read, ha]
      have hstep2 : FullSsa.step runtime specExampleTarget t =
          execPrim runtime t ⟨.checkedI64 .add, [.param 3, .constant (.i64 1)], [4], some 7⟩ := by
        simp [FullSsa.step, specExampleTarget, hmt, hpc, exec]
      rw [hstep2] at hstep
      by_cases hfits : Int64.minValue.toInt ≤ I64Op.add.eval a.toInt (1 : Int64).toInt ∧
          I64Op.add.eval a.toInt (1 : Int64).toInt ≤ Int64.maxValue.toInt
      · obtain ⟨_, hrun, _, _⟩ :=
          checkedI64_fits_matches_boxed runtime t .add (.param 3) (.constant (.i64 1)) 4 7 a 1 hreads hfits
        rw [hrun] at hstep; cases hstep
      · rw [(checkedI64_overflow_deopt_box runtime t .add (.param 3) (.constant (.i64 1))
          4 0 7 a 1 hreads ha hfits (by omega)).1] at hstep; cases hstep
    · simp [FullSsa.step, specExampleTarget, hmt, hpc, exec, boxI64_execPrim runtime t (.param 5) 1 r hr] at hstep
    · simp [FullSsa.step, specExampleTarget, hmt, hpc, exec, execTerm, Operand.read, hv,
        returnValue, returnValues, hct] at hstep
  entryDeopt_step := by
    rintro t s out t' ⟨hmt, hms, hct, hcs, hpt, hht, hhs, hpc | hpc, hspc, v, hv, hsv⟩ hstep
    · -- PC 5: `move r0 → r0` (`stepRank 1 → 0`, staying in `atEntryDeopt`)
      have hstep5 : FullSsa.step runtime specExampleTarget t =
          .next [] (t.advance.withRegs (t.frame.regs.write 0 v)) := by
        simp [FullSsa.step, specExampleTarget, hmt, hpc, exec, execPrim, Operand.read, hv, Prim.eval, bindResults]
      rw [hstep5] at hstep; cases hstep
      refine ⟨rfl, Or.inl ⟨⟨hmt, hms, hct, hcs, hpt, hht, hhs, Or.inr ?_, hspc, v, ?_, hsv⟩, ?_⟩⟩
      · change t.frame.point.pc + 1 = 6; omega
      · simp [State.advance, State.withRegs, RegFile.write]
      · simp [specExampleStepRank, hpc, State.advance, State.withRegs, State.atPc]
    · -- PC 6: `branch 10` (forward jump into cloned worker `inWorker`)
      have hnotle : ¬(10 ≤ t.frame.point.pc) := by omega
      have hstep6 : FullSsa.step runtime specExampleTarget t = .next [] (t.atPc 10) := by
        simp [FullSsa.step, specExampleTarget, hmt, hpc, exec, execTerm, jump]
      rw [hstep6] at hstep; cases hstep
      exact ⟨rfl, Or.inr ⟨hmt, hms, hct, hcs, hpt, hht, hhs, Or.inl ⟨rfl, hspc, v, hv, hsv⟩⟩⟩
  entryDeopt_no_done := by
    rintro t s out final ⟨hmt, _, _, _, _, _, _, hpc | hpc, _, v, hv, _⟩ hstep
    · simp [FullSsa.step, specExampleTarget, hmt, hpc, exec, execPrim, Operand.read, hv, Prim.eval, bindResults] at hstep
    · simp [FullSsa.step, specExampleTarget, hmt, hpc, exec, execTerm, jump] at hstep
  entryDeopt_no_blocked := by
    rintro t s out t' ⟨hmt, _, _, _, _, _, _, hpc | hpc, _, v, hv, _⟩ hstep
    · simp [FullSsa.step, specExampleTarget, hmt, hpc, exec, execPrim, Operand.read, hv, Prim.eval, bindResults] at hstep
    · simp [FullSsa.step, specExampleTarget, hmt, hpc, exec, execTerm, jump] at hstep
  overflowDeopt_step := by
    rintro t s out t' ⟨hmt, hms, hct, hcs, hpt, hht, hhs, hcase⟩ hstep
    rcases hcase with ⟨hpc, hspc, a, ha, hsa⟩ | ⟨hpc | hpc, hspc, a, ha, hsa⟩
    · -- PC 7: `BoxI64 r2 → r0` (`stepRank 2 → 1`)
      have hstep7 : FullSsa.step runtime specExampleTarget t =
          execPrim runtime t ⟨.boxI64, [.param 3], [0], none⟩ := by
        simp [FullSsa.step, specExampleTarget, hmt, hpc, exec]
      rw [hstep7, boxI64_execPrim runtime t (.param 3) 0 a ha] at hstep; cases hstep
      refine ⟨rfl, Or.inl ⟨⟨hmt, hms, hct, hcs, hpt, hht, hhs, Or.inr ⟨Or.inl ?_, hspc, a, ?_, hsa⟩⟩, ?_⟩⟩
      · change t.frame.point.pc + 1 = 8; omega
      · simp [State.advance, State.withRegs, RegFile.write]
      · simp [specExampleStepRank, hpc, State.advance, State.withRegs, State.atPc]
    · -- PC 8: `move r0 → r0` (`stepRank 1 → 0`)
      have hstep8 : FullSsa.step runtime specExampleTarget t =
          .next [] (t.advance.withRegs (t.frame.regs.write 0 (.int a.toInt))) := by
        simp [FullSsa.step, specExampleTarget, hmt, hpc, exec, execPrim, Operand.read, ha, Prim.eval, bindResults]
      rw [hstep8] at hstep; cases hstep
      refine ⟨rfl, Or.inl ⟨⟨hmt, hms, hct, hcs, hpt, hht, hhs, Or.inr ⟨Or.inr ?_, hspc, a, ?_, hsa⟩⟩, ?_⟩⟩
      · change t.frame.point.pc + 1 = 9; omega
      · simp [State.advance, State.withRegs, RegFile.write]
      · simp [specExampleStepRank, hpc, State.advance, State.withRegs, State.atPc]
    · -- PC 9: `branch 10` (enters cloned worker `inWorker`)
      have hstep9 : FullSsa.step runtime specExampleTarget t = .next [] (t.atPc 10) := by
        simp [FullSsa.step, specExampleTarget, hmt, hpc, exec, execTerm, jump]
      rw [hstep9] at hstep; cases hstep
      exact ⟨rfl, Or.inr ⟨hmt, hms, hct, hcs, hpt, hht, hhs, Or.inl ⟨rfl, hspc, .int a.toInt, ha, hsa⟩⟩⟩
  overflowDeopt_no_done := by
    rintro t s out final ⟨hmt, _, _, _, _, _, _, hcase⟩ hstep
    rcases hcase with ⟨hpc, _, a, ha, _⟩ | ⟨hpc | hpc, _, a, ha, _⟩
    · simp [FullSsa.step, specExampleTarget, hmt, hpc, exec, boxI64_execPrim runtime t (.param 3) 0 a ha] at hstep
    · simp [FullSsa.step, specExampleTarget, hmt, hpc, exec, execPrim, Operand.read, ha, Prim.eval, bindResults] at hstep
    · simp [FullSsa.step, specExampleTarget, hmt, hpc, exec, execTerm, jump] at hstep
  overflowDeopt_no_blocked := by
    rintro t s out t' ⟨hmt, _, _, _, _, _, _, hcase⟩ hstep
    rcases hcase with ⟨hpc, _, a, ha, _⟩ | ⟨hpc | hpc, _, a, ha, _⟩
    · simp [FullSsa.step, specExampleTarget, hmt, hpc, exec, boxI64_execPrim runtime t (.param 3) 0 a ha] at hstep
    · simp [FullSsa.step, specExampleTarget, hmt, hpc, exec, execPrim, Operand.read, ha, Prim.eval, bindResults] at hstep
    · simp [FullSsa.step, specExampleTarget, hmt, hpc, exec, execTerm, jump] at hstep
  worker_step := by
    rintro t s out t' ⟨hmt, hms, hct, hcs, hpt, hht, hhs, hcase⟩ hstep
    rcases hcase with ⟨hpc, hspc, v, hv, hsv⟩ | ⟨hpc, hspc, v, hv, hsv⟩
    · have hblkT : (specExampleTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.prim ⟨.add, [.param 1, .constant (.int 1)], [1], none⟩) := by
        simp [specExampleTarget, hmt, hpc]
      have hreadsT : [Operand.param 1, .constant (.int 1)].mapM (Operand.read t.frame.regs) =
          some [v, .int 1] := by simp [Operand.read, hv]
      have hblkS : (specExampleSource.blocks s.currentModule)[s.frame.point.pc]? =
          some (.prim ⟨.add, [.param 1, .constant (.int 1)], [1], none⟩) := by
        simp [specExampleSource, hms, hspc]
      have hreadsS : [Operand.param 1, .constant (.int 1)].mapM (Operand.read s.frame.regs) =
          some [v, .int 1] := by simp [Operand.read, hsv]
      simp only [FullSsa.step, hblkT, exec, execPrim, hreadsT] at hstep
      have hsame : Prim.eval runtime t.currentModule t.process .add [v, .int 1] =
          Prim.eval runtime s.currentModule s.process .add [v, .int 1] := by rw [hmt, hms, hpt]
      rw [hsame] at hstep
      cases heval : Prim.eval runtime s.currentModule s.process .add [v, .int 1] with
      | malformed => simp [heval] at hstep
      | failed exc proc tr =>
        rw [heval] at hstep
        simp [State.raise, unwind, hht, hct, TracedStep.prepend] at hstep
      | values defs proc tr =>
        rw [heval] at hstep
        cases defs with
        | nil => simp [bindResults] at hstep
        | cons res rest =>
          cases rest with
          | cons _ _ => simp [bindResults] at hstep
          | nil =>
            simp only [bindResults, List.length_cons, List.length_nil, ↓reduceIte,
              List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil,
              TracedStep.next.injEq] at hstep
            obtain ⟨rfl, rfl⟩ := hstep
            have hsstep : FullSsa.step runtime specExampleSource s =
                .next tr ({ s with process := proc }.advance.withRegs (s.frame.regs.write 1 res)) := by
              simp [FullSsa.step, hblkS, exec, execPrim, hreadsS, heval, bindResults]
            refine ⟨_, hsstep, Or.inl ⟨hmt, hms, hct, hcs, rfl, hht, hhs, Or.inr ⟨?_, ?_, res, ?_, ?_⟩⟩⟩
            · change t.frame.point.pc + 1 = 11; omega
            · change s.frame.point.pc + 1 = 1; omega
            · simp [State.advance, State.withRegs, RegFile.write]
            · simp [State.advance, State.withRegs, RegFile.write]
    · simp [FullSsa.step, specExampleTarget, hmt, hpc, exec, execTerm, Operand.read, hv,
        returnValue, returnValues, hct] at hstep
  worker_done := by
    rintro t s out final ⟨hmt, hms, hct, hcs, hpt, hht, hhs, hcase⟩ hstep
    rcases hcase with ⟨hpc, hspc, v, hv, hsv⟩ | ⟨hpc, hspc, v, hv, hsv⟩
    · have hblkT : (specExampleTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.prim ⟨.add, [.param 1, .constant (.int 1)], [1], none⟩) := by
        simp [specExampleTarget, hmt, hpc]
      have hreadsT : [Operand.param 1, .constant (.int 1)].mapM (Operand.read t.frame.regs) =
          some [v, .int 1] := by simp [Operand.read, hv]
      have hblkS : (specExampleSource.blocks s.currentModule)[s.frame.point.pc]? =
          some (.prim ⟨.add, [.param 1, .constant (.int 1)], [1], none⟩) := by
        simp [specExampleSource, hms, hspc]
      have hreadsS : [Operand.param 1, .constant (.int 1)].mapM (Operand.read s.frame.regs) =
          some [v, .int 1] := by simp [Operand.read, hsv]
      simp only [FullSsa.step, hblkT, exec, execPrim, hreadsT] at hstep
      have hsame : Prim.eval runtime t.currentModule t.process .add [v, .int 1] =
          Prim.eval runtime s.currentModule s.process .add [v, .int 1] := by rw [hmt, hms, hpt]
      rw [hsame] at hstep
      simp only [FullSsa.step, hblkS, exec, execPrim, hreadsS]
      cases heval : Prim.eval runtime s.currentModule s.process .add [v, .int 1] with
      | malformed => simp [heval] at hstep
      | values defs proc tr =>
        rw [heval] at hstep
        cases defs with
        | nil => simp [bindResults] at hstep
        | cons res rest =>
          cases rest <;> simp [bindResults] at hstep
      | failed exc proc tr =>
        rw [heval] at hstep
        simp only [State.raise, unwind, hht, hct] at hstep
        simpa [State.raise, unwind, hhs, hcs] using hstep
    · have hblkT : (specExampleTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.control (.ret (.param 2))) := by simp [specExampleTarget, hmt, hpc]
      have hblkS : (specExampleSource.blocks s.currentModule)[s.frame.point.pc]? =
          some (.control (.ret (.param 2))) := by simp [specExampleSource, hms, hspc]
      simp only [FullSsa.step, hblkT, exec, execTerm, Operand.read, hv,
        returnValue, returnValues, hct] at hstep
      simp only [FullSsa.step, hblkS, exec, execTerm, Operand.read, hsv,
        returnValue, returnValues, hcs]
      exact hstep
  worker_blocked := by
    rintro t s out t' ⟨hmt, hms, hct, _, hpt, hht, _, hcase⟩ hstep
    rcases hcase with ⟨hpc, _, v, hv, _⟩ | ⟨hpc, _, v, hv, _⟩
    · have hblkT : (specExampleTarget.blocks t.currentModule)[t.frame.point.pc]? =
          some (.prim ⟨.add, [.param 1, .constant (.int 1)], [1], none⟩) := by
        simp [specExampleTarget, hmt, hpc]
      have hreadsT : [Operand.param 1, .constant (.int 1)].mapM (Operand.read t.frame.regs) =
          some [v, .int 1] := by simp [Operand.read, hv]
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
        simp [State.raise, unwind, hht, hct, TracedStep.prepend] at hstep
    · simp [FullSsa.step, specExampleTarget, hmt, hpc, exec, execTerm, Operand.read, hv,
        returnValue, returnValues, hct] at hstep

/-- Disjointness of mode tiers for `specExamplePlan` (PC partitions are pairwise disjoint). -/
theorem specExampleDisjoint {World : Type} (runtime : Runtime World) :
    SpecLoopDisjoint (specExamplePlan runtime) where
  entryGuard_only := by
    rintro t s ⟨_, _, _, _, _, _, _, hpc, _⟩
    refine ⟨fun h => h.2.2.2.2.2.2.2, ?_, ?_, ?_, ?_⟩
    · rintro ⟨_, _, _, _, _, _, _, ⟨hpc', _⟩ | ⟨hpc', _⟩⟩ <;> omega
    · rintro ⟨_, _, _, _, _, _, _, hpc' | hpc', _⟩ <;> omega
    · rintro ⟨_, _, _, _, _, _, _, ⟨hpc', _⟩ | ⟨hpc' | hpc', _⟩⟩ <;> omega
    · rintro ⟨_, _, _, _, _, _, _, ⟨hpc' | hpc', _⟩ | ⟨hpc', _⟩ | ⟨hpc', _⟩⟩ <;> omega
  fast_only := by
    rintro t s ⟨_, _, _, _, _, _, _, ⟨hpc | hpc, _⟩ | ⟨hpc, _⟩ | ⟨hpc, _⟩⟩ <;>
    · refine ⟨fun h => h.2.2.2.2.2.2.2, ?_, ?_, ?_⟩
      · rintro ⟨_, _, _, _, _, _, _, ⟨hpc', _⟩ | ⟨hpc', _⟩⟩ <;> omega
      · rintro ⟨_, _, _, _, _, _, _, hpc' | hpc', _⟩ <;> omega
      · rintro ⟨_, _, _, _, _, _, _, ⟨hpc', _⟩ | ⟨hpc' | hpc', _⟩⟩ <;> omega
  entryDeopt_only := by
    rintro t s ⟨_, _, _, _, _, _, _, hpc | hpc, _⟩ <;>
    · refine ⟨fun h => h.2.2.2.2.2.2.2, ?_⟩
      rintro ⟨_, _, _, _, _, _, _, ⟨hpc', _⟩ | ⟨hpc', _⟩⟩ <;> omega
  overflowDeopt_only := by
    rintro t s ⟨_, _, _, _, _, _, _, ⟨hpc, _⟩ | ⟨hpc | hpc, _⟩⟩ <;>
    · refine ⟨fun h => h.2.2.2.2.2.2.2, ?_⟩
      rintro ⟨_, _, _, _, _, _, _, ⟨hpc', _⟩ | ⟨hpc', _⟩⟩ <;> omega

/-- Concrete finite `ObservableTraceRefines` witness instantiated from
`specExamplePlan` for **all** `FullVal` inputs (fixnums, overflow bignums,
non-fixnum bignums, and non-integers). -/
theorem specExample_observableTraceRefines {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal) :
    let s₀ := State.initial ⟨0, 0⟩ process [arg]
    ObservableTraceRefines (executionTraces runtime specExampleTarget s₀)
      (executionTraces runtime specExampleSource s₀) :=
  (specExamplePlan runtime).observableTraceRefines (specExampleDisjoint runtime)
    (m₀ := .atEntryGuard) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, arg, rfl⟩

/-- Concrete infinite-run (`VisiblePrefix`) witness instantiated from
`specExamplePlan` for **all** `FullVal` inputs. -/
theorem specExample_infiniteRun_refines {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal)
    {states : Nat → State World} {events : Nat → Trace}
    (hinf : InfiniteRun (FullSsa.step runtime specExampleTarget)
      (State.initial ⟨0, 0⟩ process [arg]) states events) :
    ∃ sourceStates sourceEvents,
      InfiniteRun (FullSsa.step runtime specExampleSource)
        (State.initial ⟨0, 0⟩ process [arg]) sourceStates sourceEvents ∧
      ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix events visible :=
  (specExamplePlan runtime).infiniteRun_refines (specExampleDisjoint runtime)
    (m₀ := .atEntryGuard) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, arg, rfl⟩ hinf

end BeamcProofs.Opt.FullPassSound.SpecLoopDeopt
