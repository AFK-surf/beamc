import BeamcProofs.Opt.FullPassSound.Motion
import BeamcProofs.Opt.FullPassSound.Stuttering

/-! # General Symbolic Soundness of `opt.sink.sink_boxes`

Proves universal semantic preservation (finite `ObservableTraceRefines` and
infinite `InfiniteRun` / `VisiblePrefix`) for sinking a `BoxI64` instruction
(`Prim.boxI64 [raw] [dst] none`) out of a hot region / loop body into an exit
block across arbitrary `FullSsa.Program`, `Runtime World`, `State World`, and
inputs — without any concrete `cbv` evaluation.

## Structure
1. **Single-step algebraic commutation lemmas** (building on `Motion.lean`):
   - `boxI64_step`: exact `execPrim` semantics for `BoxI64`.
   - `boxI64_sinks_across_edge`: sinking `BoxI64` across an arbitrary `Edge`
     (including reduction-charging backedges).
   - `boxI64_sinks_across_condBr`: sinking `BoxI64` across a conditional
     branch `.condBr`.
2. **Program-level stuttering simulation (`SinkBoxPlan`)**:
   - Captures the general structural contract of `opt.sink.sink_boxes` on an
     arbitrary `(source target : FullSsa.Program)` pair:
     - Outside the deferred region (`boxPc`, `deferred`, `sunkPc`), `target`
       and `source` execute identically (`synced` mode, `rank = 0`).
     - At `boxPc`, `source` executes `.prim ⟨.boxI64, [raw], [dst], none⟩`
       while `target` skips boxing via a forward jump to `boxPc + 1`, entering
       the deferred mode (`rank = 1`) where `source` holds `dst := .int n.toInt`
       and `target` preserves `raw = .i64 n`.
     - Inside `deferred`, every target step preserves `raw = .i64 n` and
       commutes with the deferred `write dst (.int n.toInt)`.
     - At `sunkPc` (the exit block entry), `target` materializes the sunk
       `.prim ⟨.boxI64, [raw], [dst], none⟩` (`n = 0` source steps, `rank`
       drops `1 → 0`), re-establishing exact register & PC equality at
       `sunkPc + 1`.
   - `SinkBoxPlan.stutteringSimulation` derives both:
     - `SinkBoxPlan.observableTraceRefines` (universal finite trace refinement),
     - `SinkBoxPlan.infiniteRun_refines` (universal infinite run + `VisiblePrefix`
       preservation, including silent divergence).
-/

namespace BeamcProofs.Opt.FullPassSound.SinkBoxes

open Spec FullMachine FullSsa

/-- Exact `Prim.eval` result for `BoxI64` on a raw `Int64`. -/
theorem boxI64_eval (runtime : Runtime World) (caller : Nat) (process : Process World)
    (n : Int64) :
    Prim.eval runtime caller process .boxI64 [.i64 n] =
      .values [.int n.toInt] process [] := rfl

/-- Exact single-step `execPrim` semantics for `BoxI64 dst raw` when `raw` holds `.i64 n`. -/
theorem boxI64_execPrim (runtime : Runtime World) (state : State World)
    (raw : Operand) (dst : Nat) (n : Int64)
    (hread : raw.read state.frame.regs = some (.i64 n)) :
    execPrim runtime state ⟨.boxI64, [raw], [dst], none⟩ =
      .next [] (state.advance.withRegs (state.frame.regs.write dst (.int n.toInt))) := by
  simp [execPrim, hread, boxI64_eval, bindResults]

/-- Sinking `BoxI64 dst raw` across an arbitrary `Edge` (including a backward
reduction-charging edge) commutes with the edge transition and preserves the
raw operand so `BoxI64` can be replayed identically after the edge. -/
theorem boxI64_sinks_across_edge (runtime : Runtime World) (state : State World)
    (edge : Edge) (raw : Operand) (dst : Nat) (n : Int64)
    (hread : raw.read state.frame.regs = some (.i64 n))
    (hnotRead : ∀ arg ∈ edge.arguments, dst ∉ operandSlots arg.2)
    (hnotWritten : dst ∉ edge.arguments.map Prod.fst)
    (hkeepsRaw : ∀ slot ∈ operandSlots raw, slot ∉ edge.arguments.map Prod.fst)
    (htakes : execEdge runtime state edge = .next trace after) :
    execEdge runtime (state.withRegs (state.frame.regs.write dst (.int n.toInt))) edge =
      .next trace (after.withRegs (after.frame.regs.write dst (.int n.toInt))) ∧
    execPrim runtime after ⟨.boxI64, [raw], [dst], none⟩ =
      .next [] (after.advance.withRegs (after.frame.regs.write dst (.int n.toInt))) := by
  have hcomm := execEdge_commute_write runtime state edge dst (.int n.toInt)
    hnotRead hnotWritten htakes
  have hreplay := replay_pure_after_edge runtime state edge .boxI64 [raw]
    (by simp [hread]) (fun proc => boxI64_eval runtime state.currentModule proc n)
    (by simpa using hkeepsRaw) htakes
  have hreadAfter : raw.read after.frame.regs = some (.i64 n) := by
    have h := hreplay.1
    simp only [List.mapM_cons, List.mapM_nil] at h
    cases hr : raw.read after.frame.regs with
    | none => simp [hr] at h
    | some v =>
      simp [hr] at h
      subst h
      rfl
  exact ⟨hcomm, boxI64_execPrim runtime after raw dst n hreadAfter⟩

/-- Sinking `BoxI64 dst raw` across a conditional branch `.condBr cond yes no`
commutes with the branch and preserves `raw` on the taken edge. -/
theorem boxI64_sinks_across_condBr (runtime : Runtime World) (program : Program)
    (state : State World) (cond : Operand) (yes no : Edge)
    (raw : Operand) (dst : Nat) (n : Int64)
    (hread : raw.read state.frame.regs = some (.i64 n))
    (hnotCond : dst ∉ operandSlots cond)
    (hnotRead : ∀ edge ∈ [yes, no], ∀ arg ∈ edge.arguments, dst ∉ operandSlots arg.2)
    (hnotWritten : ∀ edge ∈ [yes, no], dst ∉ edge.arguments.map Prod.fst)
    (hkeepsRaw : ∀ edge ∈ [yes, no], ∀ slot ∈ operandSlots raw, slot ∉ edge.arguments.map Prod.fst)
    (htakes : execTerm runtime program state (.condBr cond yes no) = .next trace after) :
    execTerm runtime program (state.withRegs (state.frame.regs.write dst (.int n.toInt)))
      (.condBr cond yes no) =
      .next trace (after.withRegs (after.frame.regs.write dst (.int n.toInt))) ∧
    execPrim runtime after ⟨.boxI64, [raw], [dst], none⟩ =
      .next [] (after.advance.withRegs (after.frame.regs.write dst (.int n.toInt))) := by
  have hcomm := condBr_commute_write runtime program state cond yes no dst (.int n.toInt)
    hnotCond hnotRead hnotWritten htakes
  refine ⟨hcomm, ?_⟩
  cases hcond : cond.read state.frame.regs with
  | none => simp [execTerm, hcond] at htakes
  | some v =>
    cases v <;> simp only [execTerm, hcond, reduceCtorEq] at htakes
    case bool b =>
      let edge := if b then yes else no
      have hmem : edge ∈ [yes, no] := by cases b <;> simp [edge]
      exact (boxI64_sinks_across_edge runtime state edge raw dst n hread
        (hnotRead edge hmem) (hnotWritten edge hmem) (hkeepsRaw edge hmem) htakes).2

/-- Helper: `State.advance` commutes with `State.withRegs`. -/
theorem advance_withRegs (s : State World) (regs : RegFile) :
    (s.withRegs regs).advance = s.advance.withRegs regs := rfl

/-- Helper: `State.withRegs` followed by `State.withRegs` overwrites cleanly. -/
theorem withRegs_withRegs (s : State World) (r₁ r₂ : RegFile) :
    (s.withRegs r₁).withRegs r₂ = s.withRegs r₂ := rfl

/-- Structural specification of a general `opt.sink.sink_boxes` transformation
between arbitrary `FullSsa.Program`s `source` and `target`.

- `modId` is the module containing the sunk `BoxI64`.
- `boxPc` is the PC where `source` executes `.prim ⟨.boxI64, [raw], [dst], none⟩`
  and `target` replaces it with a forward skip `.control (.branch (boxPc + 1))`.
- `sunkPc` is the exit-trampoline PC where `target` executes the sunk
  `.prim ⟨.boxI64, [raw], [dst], none⟩` and falls through to `sunkPc + 1`
  (where `source` is already positioned with `dst` boxed).
- `deferred` characterizes the states between `boxPc + 1` and `sunkPc` where
  `dst`'s write is deferred in `target`. -/
structure SinkBoxPlan {World : Type} (runtime : Runtime World)
    (source target : Program) where
  modId : Nat
  boxPc : Nat
  sunkPc : Nat
  raw : Operand
  dst : Nat
  /-- Region of target states where the `BoxI64 dst raw` write is currently deferred. -/
  deferred : State World → Int64 → Prop
  /-- `boxPc` and `sunkPc` are distinct PCs. -/
  box_ne_sunk : boxPc ≠ sunkPc
  /-- In `source`, `boxPc` executes `BoxI64 dst raw`. -/
  source_at_box :
    (source.blocks modId)[boxPc]? = some (.prim ⟨.boxI64, [raw], [dst], none⟩)
  /-- In `target`, `boxPc` is replaced by a forward jump to `boxPc + 1` (0 events). -/
  target_at_box :
    (target.blocks modId)[boxPc]? = some (.control (.branch (boxPc + 1)))
  /-- In `target`, `sunkPc` executes the sunk `BoxI64 dst raw`. -/
  target_at_sunk :
    (target.blocks modId)[sunkPc]? = some (.prim ⟨.boxI64, [raw], [dst], none⟩)
  /-- Every state reaching `boxPc` in `modId` has `raw` holding a raw `.i64`. -/
  raw_at_box : ∀ t : State World,
    t.currentModule = modId → t.frame.point.pc = boxPc →
    ∃ n : Int64, raw.read t.frame.regs = some (.i64 n) ∧ deferred t.advance n
  /-- Outside `boxPc` and `sunkPc`, synced states execute identical steps in `target` and `source`. -/
  synced_step : ∀ t : State World,
    ¬(t.currentModule = modId ∧ t.frame.point.pc = boxPc) →
    ¬(t.currentModule = modId ∧ t.frame.point.pc = sunkPc) →
    FullSsa.step runtime target t = FullSsa.step runtime source t
  /-- Every deferred state holds `raw = some (.i64 n)`. -/
  deferred_raw : ∀ t n, deferred t n → raw.read t.frame.regs = some (.i64 n)
  /-- Deferred interior states are distinct from the exit trampoline `sunkPc`
  (single-predecessor separation). -/
  deferred_not_sunk : ∀ t n, deferred t n →
    ¬(t.currentModule = modId ∧ t.frame.point.pc = sunkPc)
  /-- Single-predecessor property: synced states outside the deferred region
  never jump directly into the exit trampoline `sunkPc`. -/
  synced_never_enters_sunk : ∀ t out t',
    ¬(t.currentModule = modId ∧ t.frame.point.pc = boxPc) →
    ¬(t.currentModule = modId ∧ t.frame.point.pc = sunkPc) →
    (FullSsa.step runtime target t = .next out t' ∨
     FullSsa.step runtime target t = .blocked out t') →
    ¬(t'.currentModule = modId ∧ t'.frame.point.pc = sunkPc)
  /-- Deferred states either exit to `sunkPc`, stay in `deferred`, or resynchronize. -/
  deferred_step : ∀ t n out t',
    deferred t n →
    ¬(t.currentModule = modId ∧ t.frame.point.pc = sunkPc) →
    FullSsa.step runtime target t = .next out t' →
    ∃ s',
      FullSsa.step runtime source (t.withRegs (t.frame.regs.write dst (.int n.toInt))) = .next out s' ∧
      ((t'.currentModule = modId ∧ t'.frame.point.pc = sunkPc ∧
          s' = t'.advance.withRegs (t'.frame.regs.write dst (.int n.toInt)) ∧
          raw.read t'.frame.regs = some (.i64 n)) ∨
       (∃ n', deferred t' n' ∧
          s' = t'.withRegs (t'.frame.regs.write dst (.int n'.toInt))) ∨
       (t' = s' ∧ ¬(t'.currentModule = modId ∧ t'.frame.point.pc = sunkPc)))
  /-- Terminal steps inside `deferred` do not depend on `dst`. -/
  deferred_done : ∀ t n out final,
    deferred t n →
    ¬(t.currentModule = modId ∧ t.frame.point.pc = sunkPc) →
    FullSsa.step runtime target t = .done out final →
    FullSsa.step runtime source (t.withRegs (t.frame.regs.write dst (.int n.toInt))) = .done out final
  /-- Blocked steps inside `deferred` preserve the deferred invariant. -/
  deferred_blocked : ∀ t n out t',
    deferred t n →
    ¬(t.currentModule = modId ∧ t.frame.point.pc = sunkPc) →
    FullSsa.step runtime target t = .blocked out t' →
    FullSsa.step runtime source (t.withRegs (t.frame.regs.write dst (.int n.toInt))) =
      .blocked out (t'.withRegs (t'.frame.regs.write dst (.int n.toInt))) ∧
    deferred t' n

/-- Simulation relation for `SinkBoxPlan`:
- `synced`: `t = s` (not at `sunkPc`).
- `pending`: inside `deferred t n` with `s = t.withRegs (t.frame.regs.write dst (.int n.toInt))`.
- `atSunk`: `t` is at `(modId, sunkPc)` with `raw = some (.i64 n)` and
  `s = t.advance.withRegs (t.frame.regs.write dst (.int n.toInt))`. -/
inductive SinkBoxRel {World : Type} {runtime : Runtime World} {source target : Program}
    (plan : SinkBoxPlan runtime source target) : State World → State World → Prop where
  | synced (t : State World)
      (hNotSunk : ¬(t.currentModule = plan.modId ∧ t.frame.point.pc = plan.sunkPc)) :
      SinkBoxRel plan t t
  | pending (t : State World) (n : Int64)
      (hdef : plan.deferred t n)
      (hNotSunk : ¬(t.currentModule = plan.modId ∧ t.frame.point.pc = plan.sunkPc)) :
      SinkBoxRel plan t (t.withRegs (t.frame.regs.write plan.dst (.int n.toInt)))
  | atSunk (t : State World) (n : Int64)
      (hmod : t.currentModule = plan.modId)
      (hpc : t.frame.point.pc = plan.sunkPc)
      (hraw : plan.raw.read t.frame.regs = some (.i64 n)) :
      SinkBoxRel plan t (t.advance.withRegs (t.frame.regs.write plan.dst (.int n.toInt)))

/-- Stuttering rank: `1` at `sunkPc` (target takes 1 silent `BoxI64` step while
source takes 0 steps, dropping rank to `0`), `0` everywhere else. -/
def SinkBoxPlan.rank {World : Type} {runtime : Runtime World} {source target : Program}
    (plan : SinkBoxPlan runtime source target) (t _s : State World) : Nat :=
  if t.currentModule = plan.modId ∧ t.frame.point.pc = plan.sunkPc then 1 else 0

/-- Forward jump `jump runtime s (pc + 1)` never charges a reduction and equals `.next [] s.advance`. -/
theorem jump_advance (runtime : Runtime World) (s : State World) :
    jump runtime s (s.frame.point.pc + 1) = .next [] s.advance := by
  have hnot : ¬(s.frame.point.pc + 1 ≤ s.frame.point.pc) := by omega
  simp [jump, hnot, State.advance, State.atPc]

/-- Universal backwards `StutteringSimulation` for any `SinkBoxPlan`. -/
def SinkBoxPlan.stutteringSimulation {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SinkBoxPlan runtime source target) :
    StutteringSimulation (FullSsa.step runtime target) (FullSsa.step runtime source) where
  related := SinkBoxRel plan
  rank := plan.rank
  continuing := by
    intro t s hrel out t' hstep
    cases hrel with
    | synced hNotSunk =>
      by_cases hbox : t.currentModule = plan.modId ∧ t.frame.point.pc = plan.boxPc
      · rcases hbox with ⟨hmod, hpc⟩
        obtain ⟨n, hraw, hdef⟩ := plan.raw_at_box t hmod hpc
        have htstep : FullSsa.step runtime target t = .next [] t.advance := by
          simp only [FullSsa.step, hmod, hpc, plan.target_at_box, exec, execTerm]
          rw [← hpc, jump_advance]
        rw [htstep] at hstep
        cases hstep
        have hsstep : FullSsa.step runtime source t =
            .next [] (t.advance.withRegs (t.frame.regs.write plan.dst (.int n.toInt))) := by
          simp only [FullSsa.step, hmod, hpc, plan.source_at_box, exec]
          exact boxI64_execPrim runtime t plan.raw plan.dst n hraw
        exact ⟨1, [], t.advance.withRegs (t.frame.regs.write plan.dst (.int n.toInt)),
          Segment.cons hsstep (Segment.nil _),
          SinkBoxRel.pending t.advance n hdef (plan.deferred_not_sunk t.advance n hdef),
          rfl, fun h0 => by cases h0⟩
      · have hNotSunk' := plan.synced_never_enters_sunk t out t' hbox hNotSunk (Or.inl hstep)
        have heq := plan.synced_step t hbox hNotSunk
        rw [heq] at hstep
        exact ⟨1, out ++ [], t', Segment.cons hstep (Segment.nil _),
          SinkBoxRel.synced t' hNotSunk', by simp, fun h0 => by cases h0⟩
    | pending n hdef hNotSunk =>
      obtain ⟨s', hsstep, hpost⟩ := plan.deferred_step t n out t' hdef hNotSunk hstep
      rcases hpost with ⟨hmod', hpc', rfl, hraw'⟩ | ⟨n', hdef', rfl⟩ | ⟨rfl, hNotSunk'⟩
      · exact ⟨1, out ++ [], _, Segment.cons hsstep (Segment.nil _),
          SinkBoxRel.atSunk t' n hmod' hpc' hraw', by simp, fun h0 => by cases h0⟩
      · exact ⟨1, out ++ [], _, Segment.cons hsstep (Segment.nil _),
          SinkBoxRel.pending t' n' hdef' (plan.deferred_not_sunk t' n' hdef'),
          by simp, fun h0 => by cases h0⟩
      · exact ⟨1, out ++ [], _, Segment.cons hsstep (Segment.nil _),
          SinkBoxRel.synced t' hNotSunk', by simp, fun h0 => by cases h0⟩
    | atSunk n hmod hpc hraw =>
      have htstep : FullSsa.step runtime target t =
          .next [] (t.advance.withRegs (t.frame.regs.write plan.dst (.int n.toInt))) := by
        simp only [FullSsa.step, hmod, hpc, plan.target_at_sunk, exec]
        exact boxI64_execPrim runtime t plan.raw plan.dst n hraw
      rw [htstep] at hstep
      cases hstep
      have hNotSunk' : ¬((t.advance.withRegs (t.frame.regs.write plan.dst (.int n.toInt))).currentModule = plan.modId ∧
          (t.advance.withRegs (t.frame.regs.write plan.dst (.int n.toInt))).frame.point.pc = plan.sunkPc) := by
        intro ⟨_, hpc'⟩
        change t.frame.point.pc + 1 = plan.sunkPc at hpc'
        omega
      refine ⟨0, [], _, Segment.nil _, SinkBoxRel.synced _ hNotSunk', rfl, fun _ => ?_⟩
      simp only [SinkBoxPlan.rank, hmod, hpc, and_self, ↓reduceIte]
      rw [ite_eq_right hNotSunk']
      omega
  finished := by
    intro t s hrel out final hstep
    cases hrel with
    | synced hNotSunk =>
      by_cases hbox : t.currentModule = plan.modId ∧ t.frame.point.pc = plan.boxPc
      · rcases hbox with ⟨hmod, hpc⟩
        have htstep : FullSsa.step runtime target t = .next [] t.advance := by
          simp only [FullSsa.step, hmod, hpc, plan.target_at_box, exec, execTerm]
          rw [← hpc, jump_advance]
        rw [htstep] at hstep; cases hstep
      · have heq := plan.synced_step t hbox hNotSunk
        rw [heq] at hstep
        exact ⟨0, [], out, t, Segment.nil _, hstep, rfl⟩
    | pending n hdef hNotSunk =>
      exact ⟨0, [], out, _, Segment.nil _, plan.deferred_done t n out final hdef hNotSunk hstep, rfl⟩
    | atSunk n hmod hpc hraw =>
      have htstep : FullSsa.step runtime target t =
          .next [] (t.advance.withRegs (t.frame.regs.write plan.dst (.int n.toInt))) := by
        simp only [FullSsa.step, hmod, hpc, plan.target_at_sunk, exec]
        exact boxI64_execPrim runtime t plan.raw plan.dst n hraw
      rw [htstep] at hstep; cases hstep
  suspended := by
    intro t s hrel out t' hstep
    cases hrel with
    | synced hNotSunk =>
      by_cases hbox : t.currentModule = plan.modId ∧ t.frame.point.pc = plan.boxPc
      · rcases hbox with ⟨hmod, hpc⟩
        have htstep : FullSsa.step runtime target t = .next [] t.advance := by
          simp only [FullSsa.step, hmod, hpc, plan.target_at_box, exec, execTerm]
          rw [← hpc, jump_advance]
        rw [htstep] at hstep; cases hstep
      · have hNotSunk' := plan.synced_never_enters_sunk t out t' hbox hNotSunk (Or.inr hstep)
        have heq := plan.synced_step t hbox hNotSunk
        rw [heq] at hstep
        exact ⟨0, [], out, t, t', Segment.nil _, hstep, SinkBoxRel.synced t' hNotSunk', rfl⟩
    | pending n hdef hNotSunk =>
      obtain ⟨hsstep, hdef'⟩ := plan.deferred_blocked t n out t' hdef hNotSunk hstep
      exact ⟨0, [], out, _, _, Segment.nil _, hsstep,
        SinkBoxRel.pending t' n hdef' (plan.deferred_not_sunk t' n hdef'), rfl⟩
    | atSunk n hmod hpc hraw =>
      have htstep : FullSsa.step runtime target t =
          .next [] (t.advance.withRegs (t.frame.regs.write plan.dst (.int n.toInt))) := by
        simp only [FullSsa.step, hmod, hpc, plan.target_at_sunk, exec]
        exact boxI64_execPrim runtime t plan.raw plan.dst n hraw
      rw [htstep] at hstep; cases hstep

/-- Universal finite `ObservableTraceRefines` for `opt.sink.sink_boxes`:
every finite observable trace of `target` from any initial state `s₀` (not
starting inside the sunk trampoline `sunkPc`) is an observable trace of `source`. -/
theorem SinkBoxPlan.observableTraceRefines {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SinkBoxPlan runtime source target)
    (s₀ : State World)
    (hNotSunk : ¬(s₀.currentModule = plan.modId ∧ s₀.frame.point.pc = plan.sunkPc)) :
    ObservableTraceRefines (executionTraces runtime target s₀)
      (executionTraces runtime source s₀) :=
  plan.stutteringSimulation.finite (SinkBoxRel.synced s₀ hNotSunk)

/-- Universal infinite-run preservation for `opt.sink.sink_boxes`:
every infinite execution of `target` (including silent divergence) has a
corresponding infinite execution of `source` with identical `VisiblePrefix`es. -/
theorem SinkBoxPlan.infiniteRun_refines {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SinkBoxPlan runtime source target)
    (s₀ : State World)
    (hNotSunk : ¬(s₀.currentModule = plan.modId ∧ s₀.frame.point.pc = plan.sunkPc))
    {states : Nat → State World} {events : Nat → Trace}
    (hinf : InfiniteRun (FullSsa.step runtime target) s₀ states events) :
    ∃ sourceStates sourceEvents,
      InfiniteRun (FullSsa.step runtime source) s₀ sourceStates sourceEvents ∧
      ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix events visible :=
  plan.stutteringSimulation.infinite (SinkBoxRel.synced s₀ hNotSunk) hinf

end BeamcProofs.Opt.FullPassSound.SinkBoxes
