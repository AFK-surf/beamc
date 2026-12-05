import BeamcProofs.Opt.FullPassSound.Motion
import BeamcProofs.Opt.FullPassSound.Stuttering

/-! # General Symbolic Soundness of `opt.sink.sink_boxes`

Proves universal semantic preservation (finite `ObservableTraceRefines` and
infinite `InfiniteRun` / `VisiblePrefix`) for sinking a `BoxI64` instruction
(`Prim.boxI64 [raw] [dst] none`) out of a hot region / loop body into a
single-predecessor exit block across arbitrary `FullSsa.Program`, `Runtime World`,
`State World`, and inputs — without any concrete `cbv` evaluation.

## Relationship to `Opt/Extracted/SinkSimulation.lean`
`Opt/Extracted/SinkSimulation.lean` verifies the CoreSSA-level pass invariants on
extracted `opt.sink.sink_boxes`; this module provides the complementary
`FullSsa`-level `StutteringSimulation` bridge covering both finite
`ObservableTraceRefines` and infinite-execution `InfiniteRun` / `VisiblePrefix`
preservation (including silent divergence) under real instruction deletion
(PC shift `-1`, no synthetic `.branch`) and exit-entry `BoxI64` insertion.

## Structure
1. **Single-step algebraic commutation lemmas** (building on `Motion.lean`):
   - `boxI64_eval`, `boxI64_execPrim`: exact semantics for `BoxI64`.
   - `boxI64_sinks_across_edge`: sinking `BoxI64` across an arbitrary `Edge`
     (including reduction-charging backedges).
   - `boxI64_sinks_across_condBr`: sinking `BoxI64` across `.condBr`.
2. **Program-level stuttering simulation (`SinkBoxPlan`)**:
   - Uses explicit PC-relocating state relations (`synced`, `deferred`, `atSunk`)
     matching real `opt.sink.sink_boxes` + `CoreToFullSsa.blockPc` where the
     original `BoxI64` is deleted directly (no fake `.branch`), subsequent
     instructions shift by `-1`, and `BoxI64` is prepended at `sunkPc`:
     - When `synced t s` reaches `(modId, sourceBoxPc)` in `source`, `target`
       takes 1 step (the shifted next instruction) while `source` takes a
       length-2 `Segment` (`BoxI64` + the matching next instruction), entering
       `deferred` or `atSunk`.
     - Inside `deferred`, `target` and `source` step in lockstep while `dst`'s
       write `.int n.toInt` is deferred in `target`.
     - At `atSunk` (`t` at `(modId, sunkPc)` with `raw = some (.i64 n)`),
       `target` executes the prepended `BoxI64` (`n = 0` source steps, `rank`
       drops `1 → 0`), re-establishing `synced` at `sunkPc + 1`.
   - `SinkBoxPlan.stutteringSimulation` derives both `observableTraceRefines`
     and `infiniteRun_refines`.
3. **Zero-`cbv` non-vacuity witness (`sinkExample_plan`)**:
   - Instantiates `SinkBoxPlan` on a real instruction-deletion / PC-shift
     `FullSsa` program pair (`sinkExampleSource` → `sinkExampleTarget`) for
     arbitrary `World` and `Runtime World`.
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
between arbitrary `FullSsa.Program`s `source` and `target` under real
instruction deletion (PC shift `-1`, no synthetic `.branch`) and exit-entry
`BoxI64` insertion.

- `synced t s` relates states outside the deferred window with arbitrary PC
  relocation (e.g. `t.pc = pcMap s.pc` and identical registers).
- `deferred t s n` relates target states after the deleted `BoxI64` (before
  reaching `sunkPc`) to source states where `dst := .int n.toInt` has already
  been written.
- `atSunk t s n` relates target states at `(modId, sunkPc)` (where `target`
  executes the prepended `.prim ⟨.boxI64, [raw], [dst], none⟩`) to source
  states already at the exit block entry with `dst := .int n.toInt`. -/
structure SinkBoxPlan {World : Type} (runtime : Runtime World)
    (source target : Program) where
  modId : Nat
  sourceBoxPc : Nat
  sunkPc : Nat
  raw : Operand
  dst : Nat
  /-- Synchronized state relation (arbitrary PC relocation, outside `sunkPc`). -/
  synced : State World → State World → Prop
  /-- Deferred state relation (between deleted `BoxI64` and `sunkPc`, outside `sunkPc`). -/
  deferred : State World → State World → Int64 → Prop
  /-- Exit-entry relation where `target` is at `(modId, sunkPc)` with `raw = .i64 n`. -/
  atSunk : State World → State World → Int64 → Prop
  /-- In `source`, `sourceBoxPc` executes `BoxI64 dst raw`. -/
  source_at_box :
    (source.blocks modId)[sourceBoxPc]? = some (.prim ⟨.boxI64, [raw], [dst], none⟩)
  /-- In `target`, `sunkPc` executes the prepended `BoxI64 dst raw`. -/
  target_at_sunk :
    (target.blocks modId)[sunkPc]? = some (.prim ⟨.boxI64, [raw], [dst], none⟩)
  /-- `synced` states never sit at the exit trampoline `sunkPc`. -/
  synced_not_sunk : ∀ {t s}, synced t s →
    ¬(t.currentModule = modId ∧ t.frame.point.pc = sunkPc)
  /-- `deferred` states never sit at `sunkPc`. -/
  deferred_not_sunk : ∀ {t s n}, deferred t s n →
    ¬(t.currentModule = modId ∧ t.frame.point.pc = sunkPc)
  /-- `atSunk` states are positioned at `(modId, sunkPc)` with `raw = some (.i64 n)`,
  and executing `BoxI64` there re-establishes `synced` at `sunkPc + 1`. -/
  atSunk_ready : ∀ {t s n}, atSunk t s n →
    t.currentModule = modId ∧ t.frame.point.pc = sunkPc ∧
    raw.read t.frame.regs = some (.i64 n) ∧
    synced (t.advance.withRegs (t.frame.regs.write dst (.int n.toInt))) s
  /-- Continuing step from `synced t s`:
  - If `s` is at `(modId, sourceBoxPc)`, `source` takes a 2-step `Segment`
    (`BoxI64` at `sourceBoxPc`, then the shifted instruction matching `target`),
    landing in `deferred`, `atSunk`, or `synced`.
  - Otherwise `source` takes 1 matching step, staying in `synced`. -/
  synced_step : ∀ {t s out t'}, synced t s →
    FullSsa.step runtime target t = .next out t' →
    if s.currentModule = modId ∧ s.frame.point.pc = sourceBoxPc then
      ∃ n sMid s',
        raw.read s.frame.regs = some (.i64 n) ∧
        sMid = s.advance.withRegs (s.frame.regs.write dst (.int n.toInt)) ∧
        FullSsa.step runtime source sMid = .next out s' ∧
        (deferred t' s' n ∨ atSunk t' s' n ∨ synced t' s')
    else
      ∃ s', FullSsa.step runtime source s = .next out s' ∧ synced t' s'
  /-- Terminal step from `synced t s` (including skipping `BoxI64` at `sourceBoxPc`
  if the shifted instruction immediately terminates). -/
  synced_done : ∀ {t s out final}, synced t s →
    FullSsa.step runtime target t = .done out final →
    if s.currentModule = modId ∧ s.frame.point.pc = sourceBoxPc then
      ∃ n,
        raw.read s.frame.regs = some (.i64 n) ∧
        FullSsa.step runtime source
          (s.advance.withRegs (s.frame.regs.write dst (.int n.toInt))) = .done out final
    else
      FullSsa.step runtime source s = .done out final
  /-- Blocked step from `synced t s`. -/
  synced_blocked : ∀ {t s out t'}, synced t s →
    FullSsa.step runtime target t = .blocked out t' →
    if s.currentModule = modId ∧ s.frame.point.pc = sourceBoxPc then
      ∃ n s',
        raw.read s.frame.regs = some (.i64 n) ∧
        FullSsa.step runtime source
          (s.advance.withRegs (s.frame.regs.write dst (.int n.toInt))) = .blocked out s' ∧
        (deferred t' s' n ∨ atSunk t' s' n ∨ synced t' s')
    else
      ∃ s', FullSsa.step runtime source s = .blocked out s' ∧ synced t' s'
  /-- Continuing step inside `deferred`: `source` matches 1-to-1 and lands in
  `atSunk`, `deferred`, or `synced`. -/
  deferred_step : ∀ {t s n out t'}, deferred t s n →
    FullSsa.step runtime target t = .next out t' →
    ∃ s', FullSsa.step runtime source s = .next out s' ∧
      (atSunk t' s' n ∨ (∃ n', deferred t' s' n') ∨ synced t' s')
  /-- Terminal step inside `deferred`. -/
  deferred_done : ∀ {t s n out final}, deferred t s n →
    FullSsa.step runtime target t = .done out final →
    FullSsa.step runtime source s = .done out final
  /-- Blocked step inside `deferred`. -/
  deferred_blocked : ∀ {t s n out t'}, deferred t s n →
    FullSsa.step runtime target t = .blocked out t' →
    ∃ s', FullSsa.step runtime source s = .blocked out s' ∧
      (atSunk t' s' n ∨ (∃ n', deferred t' s' n') ∨ synced t' s')

/-- Combined state relation for `SinkBoxPlan`. -/
inductive SinkBoxRel {World : Type} {runtime : Runtime World} {source target : Program}
    (plan : SinkBoxPlan runtime source target) : State World → State World → Prop where
  | synced {t s : State World} (h : plan.synced t s) : SinkBoxRel plan t s
  | pending {t s : State World} {n : Int64} (h : plan.deferred t s n) : SinkBoxRel plan t s
  | atSunk {t s : State World} (n : Int64) (h : plan.atSunk t s n) : SinkBoxRel plan t s

/-- Stuttering rank: `1` at `(modId, sunkPc)` (target executes prepended
`BoxI64` in 1 silent step while source takes 0 steps, dropping rank to `0`),
`0` everywhere else. -/
def SinkBoxPlan.rank {World : Type} {runtime : Runtime World} {source target : Program}
    (plan : SinkBoxPlan runtime source target) (t _s : State World) : Nat :=
  if t.currentModule = plan.modId ∧ t.frame.point.pc = plan.sunkPc then 1 else 0

/-- Universal backwards `StutteringSimulation` for any `SinkBoxPlan`. -/
def SinkBoxPlan.stutteringSimulation {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SinkBoxPlan runtime source target) :
    StutteringSimulation (FullSsa.step runtime target) (FullSsa.step runtime source) where
  related := SinkBoxRel plan
  rank := plan.rank
  continuing := by
    intro t s hrel out t' hstep
    cases hrel with
    | synced hsync =>
      have hspec := plan.synced_step hsync hstep
      by_cases hbox : s.currentModule = plan.modId ∧ s.frame.point.pc = plan.sourceBoxPc
      · rw [ite_eq_left hbox] at hspec
        obtain ⟨n, sMid, s', hraw, rfl, hstep2, hpost⟩ := hspec
        have hstep1 : FullSsa.step runtime source s =
            .next [] (s.advance.withRegs (s.frame.regs.write plan.dst (.int n.toInt))) := by
          simp only [FullSsa.step, hbox.1, hbox.2, plan.source_at_box, exec]
          exact boxI64_execPrim runtime s plan.raw plan.dst n hraw
        have hseg : Segment (FullSsa.step runtime source) s 2 ([] ++ (out ++ [])) s' :=
          Segment.cons hstep1 (Segment.cons hstep2 (Segment.nil _))
        rcases hpost with hdef' | hsunk' | hsync'
        · exact ⟨2, [] ++ (out ++ []), s', hseg, SinkBoxRel.pending hdef', by simp, fun h0 => by cases h0⟩
        · exact ⟨2, [] ++ (out ++ []), s', hseg, SinkBoxRel.atSunk n hsunk', by simp, fun h0 => by cases h0⟩
        · exact ⟨2, [] ++ (out ++ []), s', hseg, SinkBoxRel.synced hsync', by simp, fun h0 => by cases h0⟩
      · rw [ite_eq_right hbox] at hspec
        obtain ⟨s', hsstep, hsync'⟩ := hspec
        exact ⟨1, out ++ [], s', Segment.cons hsstep (Segment.nil _),
          SinkBoxRel.synced hsync', by simp, fun h0 => by cases h0⟩
    | pending hdef =>
      obtain ⟨s', hsstep, hpost⟩ := plan.deferred_step hdef hstep
      rcases hpost with hsunk' | ⟨n', hdef'⟩ | hsync'
      · exact ⟨1, out ++ [], s', Segment.cons hsstep (Segment.nil _),
          SinkBoxRel.atSunk _ hsunk', by simp, fun h0 => by cases h0⟩
      · exact ⟨1, out ++ [], s', Segment.cons hsstep (Segment.nil _),
          SinkBoxRel.pending hdef', by simp, fun h0 => by cases h0⟩
      · exact ⟨1, out ++ [], s', Segment.cons hsstep (Segment.nil _),
          SinkBoxRel.synced hsync', by simp, fun h0 => by cases h0⟩
    | atSunk n hsunk =>
      obtain ⟨hmod, hpc, hraw, hsync'⟩ := plan.atSunk_ready hsunk
      have htstep : FullSsa.step runtime target t =
          .next [] (t.advance.withRegs (t.frame.regs.write plan.dst (.int n.toInt))) := by
        simp only [FullSsa.step, hmod, hpc, plan.target_at_sunk, exec]
        exact boxI64_execPrim runtime t plan.raw plan.dst n hraw
      rw [htstep] at hstep
      cases hstep
      have hNotSunk' := plan.synced_not_sunk hsync'
      refine ⟨0, [], s, Segment.nil _, SinkBoxRel.synced hsync', rfl, fun _ => ?_⟩
      simp only [SinkBoxPlan.rank, hmod, hpc, and_self, ↓reduceIte]
      rw [ite_eq_right hNotSunk']
      omega
  finished := by
    intro t s hrel out final hstep
    cases hrel with
    | synced hsync =>
      have hspec := plan.synced_done hsync hstep
      by_cases hbox : s.currentModule = plan.modId ∧ s.frame.point.pc = plan.sourceBoxPc
      · rw [ite_eq_left hbox] at hspec
        obtain ⟨n, hraw, hdone⟩ := hspec
        have hstep1 : FullSsa.step runtime source s =
            .next [] (s.advance.withRegs (s.frame.regs.write plan.dst (.int n.toInt))) := by
          simp only [FullSsa.step, hbox.1, hbox.2, plan.source_at_box, exec]
          exact boxI64_execPrim runtime s plan.raw plan.dst n hraw
        exact ⟨1, [] ++ [], out, _, Segment.cons hstep1 (Segment.nil _), hdone, by simp⟩
      · rw [ite_eq_right hbox] at hspec
        exact ⟨0, [], out, s, Segment.nil _, hspec, rfl⟩
    | pending hdef =>
      exact ⟨0, [], out, s, Segment.nil _, plan.deferred_done hdef hstep, rfl⟩
    | atSunk n hsunk =>
      obtain ⟨hmod, hpc, hraw, _⟩ := plan.atSunk_ready hsunk
      have htstep : FullSsa.step runtime target t =
          .next [] (t.advance.withRegs (t.frame.regs.write plan.dst (.int n.toInt))) := by
        simp only [FullSsa.step, hmod, hpc, plan.target_at_sunk, exec]
        exact boxI64_execPrim runtime t plan.raw plan.dst n hraw
      rw [htstep] at hstep
      cases hstep
  suspended := by
    intro t s hrel out t' hstep
    cases hrel with
    | synced hsync =>
      have hspec := plan.synced_blocked hsync hstep
      by_cases hbox : s.currentModule = plan.modId ∧ s.frame.point.pc = plan.sourceBoxPc
      · rw [ite_eq_left hbox] at hspec
        obtain ⟨n, s', hraw, hblk, hpost⟩ := hspec
        have hstep1 : FullSsa.step runtime source s =
            .next [] (s.advance.withRegs (s.frame.regs.write plan.dst (.int n.toInt))) := by
          simp only [FullSsa.step, hbox.1, hbox.2, plan.source_at_box, exec]
          exact boxI64_execPrim runtime s plan.raw plan.dst n hraw
        rcases hpost with hdef' | hsunk' | hsync'
        · exact ⟨1, [] ++ [], out, _, s', Segment.cons hstep1 (Segment.nil _), hblk,
            SinkBoxRel.pending hdef', by simp⟩
        · exact ⟨1, [] ++ [], out, _, s', Segment.cons hstep1 (Segment.nil _), hblk,
            SinkBoxRel.atSunk n hsunk', by simp⟩
        · exact ⟨1, [] ++ [], out, _, s', Segment.cons hstep1 (Segment.nil _), hblk,
            SinkBoxRel.synced hsync', by simp⟩
      · rw [ite_eq_right hbox] at hspec
        obtain ⟨s', hblk, hsync'⟩ := hspec
        exact ⟨0, [], out, s, s', Segment.nil _, hblk, SinkBoxRel.synced hsync', rfl⟩
    | pending hdef =>
      obtain ⟨s', hblk, hpost⟩ := plan.deferred_blocked hdef hstep
      rcases hpost with hsunk' | ⟨n', hdef'⟩ | hsync'
      · exact ⟨0, [], out, s, s', Segment.nil _, hblk, SinkBoxRel.atSunk _ hsunk', rfl⟩
      · exact ⟨0, [], out, s, s', Segment.nil _, hblk, SinkBoxRel.pending hdef', rfl⟩
      · exact ⟨0, [], out, s, s', Segment.nil _, hblk, SinkBoxRel.synced hsync', rfl⟩
    | atSunk n hsunk =>
      obtain ⟨hmod, hpc, hraw, _⟩ := plan.atSunk_ready hsunk
      have htstep : FullSsa.step runtime target t =
          .next [] (t.advance.withRegs (t.frame.regs.write plan.dst (.int n.toInt))) := by
        simp only [FullSsa.step, hmod, hpc, plan.target_at_sunk, exec]
        exact boxI64_execPrim runtime t plan.raw plan.dst n hraw
      rw [htstep] at hstep
      cases hstep

/-- Universal finite `ObservableTraceRefines` for `opt.sink.sink_boxes` from any
synchronized pair `plan.synced t₀ s₀`. -/
theorem SinkBoxPlan.observableTraceRefines {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SinkBoxPlan runtime source target)
    {t₀ s₀ : State World} (hsync : plan.synced t₀ s₀) :
    ObservableTraceRefines (executionTraces runtime target t₀)
      (executionTraces runtime source s₀) :=
  plan.stutteringSimulation.finite (SinkBoxRel.synced hsync)

/-- Universal infinite-run preservation for `opt.sink.sink_boxes`:
every infinite execution of `target` (including silent divergence) has a
corresponding infinite execution of `source` with identical `VisiblePrefix`es. -/
theorem SinkBoxPlan.infiniteRun_refines {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SinkBoxPlan runtime source target)
    {t₀ s₀ : State World} (hsync : plan.synced t₀ s₀)
    {states : Nat → State World} {events : Nat → Trace}
    (hinf : InfiniteRun (FullSsa.step runtime target) t₀ states events) :
    ∃ sourceStates sourceEvents,
      InfiniteRun (FullSsa.step runtime source) s₀ sourceStates sourceEvents ∧
      ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix events visible :=
  plan.stutteringSimulation.infinite (SinkBoxRel.synced hsync) hinf

/-! ## Section 3: Zero-`cbv` Non-Vacuity Witness (Real Instruction Deletion & PC Shift) -/

/-- Source program with `BoxI64` inside the loop (PC 0), `condBr` at PC 1
(backedge to PC 0 or exit to PC 2), and `ret (param 2)` at PC 2. -/
def sinkExampleSource : Program where
  blocks m :=
    if m = 0 then
      #[ .prim ⟨.boxI64, [.param 1], [1], none⟩,
         .control (.condBr (.param 3) ⟨0, []⟩ ⟨2, []⟩),
         .control (.ret (.param 2)) ]
    else #[]
  exports _ _ _ := .undefined

/-- Target program after real `opt.sink.sink_boxes`:
`BoxI64` is **deleted** at PC 0 (shifting `condBr` to PC 0 with no fake `.branch`),
and **prepended** at exit block entry PC 1 (`sunkPc = 1`), shifting `ret` to PC 2. -/
def sinkExampleTarget : Program where
  blocks m :=
    if m = 0 then
      #[ .control (.condBr (.param 3) ⟨0, []⟩ ⟨1, []⟩),
         .prim ⟨.boxI64, [.param 1], [1], none⟩,
         .control (.ret (.param 2)) ]
    else #[]
  exports _ _ _ := .undefined

/-- Non-vacuity witness: `sinkExampleSource → sinkExampleTarget` instantiates
`SinkBoxPlan` for every `World` and `Runtime World` with zero `cbv`, exercising
real instruction deletion (`BoxI64` removed at PC 0, shifting `condBr` to PC 0
with no synthetic `.branch`) and exit-entry `BoxI64` insertion (`sunkPc = 1`),
including both backedge looping (including infinite divergence) and exit return. -/
def sinkExamplePlan {World : Type} (runtime : Runtime World) :
    SinkBoxPlan runtime sinkExampleSource sinkExampleTarget where
  modId := 0
  sourceBoxPc := 0
  sunkPc := 1
  raw := .param 1
  dst := 1
  synced t s :=
    t.currentModule = 0 ∧ t.stack = [] ∧
    ((t.frame.point.pc = 0 ∧
        (∃ n : Int64, t.frame.regs 0 = some (.i64 n)) ∧
        (∃ rs : RegFile, s = t.withRegs rs ∧ ∀ k, k ≠ 1 → rs k = t.frame.regs k)) ∨
     (t.frame.point.pc = 2 ∧ s = t))
  deferred _ _ _ := False
  atSunk t s n :=
    t.currentModule = 0 ∧ t.stack = [] ∧ t.frame.point.pc = 1 ∧
    t.frame.regs 0 = some (.i64 n) ∧
    s = t.advance.withRegs (t.frame.regs.write 1 (.int n.toInt))
  source_at_box := rfl
  target_at_sunk := rfl
  synced_not_sunk := by
    rintro t s ⟨_, _, ⟨hpc, _⟩ | ⟨hpc, _⟩⟩ ⟨_, hsunk⟩ <;> omega
  deferred_not_sunk := fun h => h.elim
  atSunk_ready := by
    rintro t s n ⟨hmod, hcs, hpc, hraw, rfl⟩
    refine ⟨hmod, hpc, hraw, hmod, hcs, Or.inr ⟨?_, rfl⟩⟩
    change t.frame.point.pc + 1 = 2
    omega
  synced_step := by
    rintro t s out t' ⟨hmod, hcs, ⟨hpc, ⟨n, hraw⟩, ⟨rs, rfl, hagree⟩⟩ | ⟨hpc, heq⟩⟩ hstep
    · rw [ite_eq_left ⟨hmod, hpc⟩]
      have htstep : FullSsa.step runtime sinkExampleTarget t =
          execTerm runtime sinkExampleTarget t (.condBr (.param 3) ⟨0, []⟩ ⟨1, []⟩) := by
        simp [FullSsa.step, sinkExampleTarget, hmod, hpc, exec]
      rw [htstep] at hstep
      have hrawS : (Operand.param 1).read (t.withRegs rs).frame.regs = some (.i64 n) := by
        change rs 0 = some (.i64 n)
        rw [hagree 0 (by decide)]
        exact hraw
      cases hc : t.frame.regs 2 with
      | none => simp [execTerm, Operand.read, hc] at hstep
      | some v =>
        cases v <;> simp only [execTerm, Operand.read, hc, reduceCtorEq] at hstep
        case bool b =>
          have hcS : rs 2 = some (.bool b) := by rw [hagree 2 (by decide)]; exact hc
          cases b with
          | true =>
            have hle : 0 ≤ t.frame.point.pc := Nat.zero_le _
            simp only [↓reduceIte, execEdge, List.mapM_nil, Option.pure_def, List.foldl_nil,
              jump, hle, State.charge, State.withRegs, State.atPc,
              TracedStep.next.injEq] at hstep
            obtain ⟨rfl, rfl⟩ := hstep
            have hmod' : t.frame.point.modAtom = 0 := hmod
            have hsrc : FullSsa.step runtime sinkExampleSource
                ((t.withRegs rs).advance.withRegs ((t.withRegs rs).frame.regs.write 1 (.int n.toInt))) =
                .next (t.charge runtime 1).1
                  (((t.charge runtime 1).2.atPc 0).withRegs (rs.write 1 (.int n.toInt))) := by
              simp [FullSsa.step, sinkExampleSource, State.currentModule, hmod', hpc, State.advance,
                State.atPc, exec, execTerm, Operand.read, RegFile.write, hcS, execEdge, jump,
                State.charge, State.withRegs]
            refine ⟨n, _, _, hrawS, rfl, hsrc, Or.inr (Or.inr ⟨hmod, hcs, Or.inl ⟨rfl, ⟨n, hraw⟩,
              rs.write 1 (.int n.toInt), rfl, fun k hk => ?_⟩⟩)⟩
            simp [RegFile.write, Ne.symm hk, hagree k hk]
          | false =>
            have hnotle : ¬(1 ≤ t.frame.point.pc) := by omega
            simp only [Bool.false_eq_true, ↓reduceIte, execEdge, List.mapM_nil, Option.pure_def,
              List.foldl_nil, jump, hnotle, State.withRegs, State.atPc,
              TracedStep.next.injEq] at hstep
            obtain ⟨rfl, rfl⟩ := hstep
            have hregEq : rs.write 1 (.int n.toInt) = t.frame.regs.write 1 (.int n.toInt) := by
              funext k
              by_cases hk : 1 = k
              · subst hk; simp [RegFile.write]
              · simp [RegFile.write, hk, hagree k (Ne.symm hk)]
            have hmod' : t.frame.point.modAtom = 0 := hmod
            have hsrc : FullSsa.step runtime sinkExampleSource
                ((t.withRegs rs).advance.withRegs ((t.withRegs rs).frame.regs.write 1 (.int n.toInt))) =
                .next [] ((t.withRegs (t.frame.regs.write 1 (.int n.toInt))).atPc 2) := by
              simp [FullSsa.step, sinkExampleSource, State.currentModule, hmod', hpc, State.advance,
                State.atPc, exec, execTerm, Operand.read, RegFile.write, hc, execEdge, jump,
                State.withRegs, hregEq]
            exact ⟨n, _, _, hrawS, rfl, hsrc, Or.inr (Or.inl ⟨hmod, hcs, rfl, hraw, rfl⟩)⟩
    · subst s
      rw [ite_eq_right (by intro ⟨_, h0⟩; omega)]
      have htstep : FullSsa.step runtime sinkExampleTarget t =
          execTerm runtime sinkExampleTarget t (.ret (.param 2)) := by
        simp [FullSsa.step, sinkExampleTarget, hmod, hpc, exec]
      rw [htstep] at hstep
      cases hr : t.frame.regs 1 with
      | none => simp [execTerm, Operand.read, hr] at hstep
      | some v => simp [execTerm, Operand.read, hr, returnValue, returnValues, hcs] at hstep
  synced_done := by
    rintro t s out final ⟨hmod, hcs, ⟨hpc, ⟨n, hraw⟩, ⟨rs, rfl, hagree⟩⟩ | ⟨hpc, heq⟩⟩ hstep
    · rw [ite_eq_left ⟨hmod, hpc⟩]
      have htstep : FullSsa.step runtime sinkExampleTarget t =
          execTerm runtime sinkExampleTarget t (.condBr (.param 3) ⟨0, []⟩ ⟨1, []⟩) := by
        simp [FullSsa.step, sinkExampleTarget, hmod, hpc, exec]
      rw [htstep] at hstep
      cases hc : t.frame.regs 2 with
      | none => simp [execTerm, Operand.read, hc] at hstep
      | some v =>
        cases v <;> simp only [execTerm, Operand.read, hc, reduceCtorEq] at hstep
        case bool b =>
          cases b with
          | true => simp [execEdge, jump] at hstep
          | false => simp [execEdge, jump, State.withRegs, hpc] at hstep
    · subst s
      rw [ite_eq_right (by intro ⟨_, h0⟩; omega)]
      have hsame : FullSsa.step runtime sinkExampleSource t =
          FullSsa.step runtime sinkExampleTarget t := by
        simp [FullSsa.step, sinkExampleSource, sinkExampleTarget, hmod, hpc, exec, execTerm]
      rw [hsame]; exact hstep
  synced_blocked := by
    rintro t s out t' ⟨hmod, hcs, ⟨hpc, ⟨n, hraw⟩, ⟨rs, rfl, hagree⟩⟩ | ⟨hpc, heq⟩⟩ hstep
    · rw [ite_eq_left ⟨hmod, hpc⟩]
      have htstep : FullSsa.step runtime sinkExampleTarget t =
          execTerm runtime sinkExampleTarget t (.condBr (.param 3) ⟨0, []⟩ ⟨1, []⟩) := by
        simp [FullSsa.step, sinkExampleTarget, hmod, hpc, exec]
      rw [htstep] at hstep
      cases hc : t.frame.regs 2 with
      | none => simp [execTerm, Operand.read, hc] at hstep
      | some v =>
        cases v <;> simp only [execTerm, Operand.read, hc, reduceCtorEq] at hstep
        case bool b =>
          cases b with
          | true => simp [execEdge, jump] at hstep
          | false => simp [execEdge, jump, State.withRegs, hpc] at hstep
    · subst s
      rw [ite_eq_right (by intro ⟨_, h0⟩; omega)]
      have htstep : FullSsa.step runtime sinkExampleTarget t =
          execTerm runtime sinkExampleTarget t (.ret (.param 2)) := by
        simp [FullSsa.step, sinkExampleTarget, hmod, hpc, exec]
      rw [htstep] at hstep
      cases hr : t.frame.regs 1 with
      | none => simp [execTerm, Operand.read, hr] at hstep
      | some v => simp [execTerm, Operand.read, hr, returnValue, returnValues, hcs] at hstep
  deferred_step := fun h => h.elim
  deferred_done := fun h => h.elim
  deferred_blocked := fun h => h.elim

/-- Concrete finite `ObservableTraceRefines` witness instantiated from `sinkExamplePlan`. -/
theorem sinkExample_observableTraceRefines {World : Type} (runtime : Runtime World)
    (process : Process World) (n : Int64) (cond : Bool) :
    let s₀ := State.initial ⟨0, 0⟩ process [.i64 n, .nil, .bool cond]
    ObservableTraceRefines (executionTraces runtime sinkExampleTarget s₀)
      (executionTraces runtime sinkExampleSource s₀) :=
  (sinkExamplePlan runtime).observableTraceRefines
    ⟨rfl, rfl, Or.inl ⟨rfl, ⟨n, rfl⟩, _, rfl, fun _ _ => rfl⟩⟩

/-- Concrete infinite-run (`VisiblePrefix`) witness instantiated from `sinkExamplePlan`. -/
theorem sinkExample_infiniteRun_refines {World : Type} (runtime : Runtime World)
    (process : Process World) (n : Int64) (cond : Bool)
    {states : Nat → State World} {events : Nat → Trace}
    (hinf : InfiniteRun (FullSsa.step runtime sinkExampleTarget)
      (State.initial ⟨0, 0⟩ process [.i64 n, .nil, .bool cond]) states events) :
    ∃ sourceStates sourceEvents,
      InfiniteRun (FullSsa.step runtime sinkExampleSource)
        (State.initial ⟨0, 0⟩ process [.i64 n, .nil, .bool cond]) sourceStates sourceEvents ∧
      ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix events visible :=
  (sinkExamplePlan runtime).infiniteRun_refines
    ⟨rfl, rfl, Or.inl ⟨rfl, ⟨n, rfl⟩, _, rfl, fun _ _ => rfl⟩⟩ hinf

end BeamcProofs.Opt.FullPassSound.SinkBoxes
