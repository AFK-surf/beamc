import BeamcProofs.Sim.BeamToSsa.LiftTypeTransfer
import BeamcProofs.Top.LiftTypeBlocks
import BeamcProofs.Top.LiftEdgeLabelLanding

/-! # What the analyses of one function say at an instruction

`Flow i types`: the handler analysis reached instruction `i`, and the type analysis entered it with the facts
`types`. This file proves how `Flow` moves: to the next instruction, along the row's edges, to a handler, and
that it holds at the function's start and at its entry. Every label a reached instruction names lies in the same
function. -/

namespace BeamcProofs.Top.LiftTypedFunction

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames (GuardEffect)
open BeamcProofs.Sim.BeamToSsa.LiftTypeFlow
open BeamcProofs.Sim.BeamToSsa.LiftHandlerAnalysis (Stack Recorded LabelBlock AnalysisWalk BlockDone)

/-! ## The first and the last block -/

/-- The first block starts at the function's start and the last one ends at its end. -/
theorem split_frame {self after : FnLift} {input : LiftInput} (empty : self.bend.val = [])
    (emptyStarts : self.bstart.val = []) (run : FnLift.split_blocks self input = ok (.Ok (), after)) :
    (self.fi.start.val < self.fi.end.val → after.bstart.val[0]? = some self.fi.start) ∧
      ∀ k, k + 1 = after.bend.val.length → after.bend.val[k]? = some self.fi.end := by
  unfold FnLift.split_blocks at run
  obtain ⟨⟨status, starts, ends, marks⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨statusOk, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  subst statusOk
  unfold FnLift.split_blocks_loop at loopRun
  let Inv (state : alloc.vec.Vec Usize × alloc.vec.Vec Usize × alloc.vec.Vec U32 × Usize) : Prop :=
    (state.1.val = [] → state.2.2.2 = self.fi.start) ∧
      (state.1.val ≠ [] → state.1.val[0]? = some self.fi.start) ∧
      ∀ k, k + 1 = state.2.1.val.length → state.2.1.val[k]? = some self.fi.end
  let Goal (o : core.result.Result Unit beamc_core.CompileError × alloc.vec.Vec Usize × alloc.vec.Vec Usize ×
      alloc.vec.Vec U32) : Prop :=
    o.1 = .Ok () → (self.fi.start.val < self.fi.end.val → o.2.1.val[0]? = some self.fi.start) ∧
      ∀ k, k + 1 = o.2.2.1.val.length → o.2.2.1.val[k]? = some self.fi.end
  have result := BeamcProofs.Opt.Escape.loop_success _ Inv Goal ?step ?finish _ _ ?initial loopRun
  · exact result rfl
  case initial =>
    exact ⟨fun _ => rfl, fun some' => absurd emptyStarts some', fun k last => by simp [empty] at last⟩
  case step =>
    rintro ⟨cur, ends1, labels1, i⟩ next ⟨first, rest, last⟩ step
    change cur.val = [] → i = self.fi.start at first
    change cur.val ≠ [] → cur.val[0]? = some self.fi.start at rest
    change ∀ k, k + 1 = ends1.val.length → ends1.val[k]? = some self.fi.end at last
    simp only [FnLift.split_blocks_loop.body] at step
    split at step
    · obtain ⟨bi, biAt, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨ba, baAt, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨v, vRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨lab, labRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, back⟩, backRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨number, numberRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨empty?, emptyRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ends2, labels2⟩, pairRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨starts3, pushStart, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨ends3, pushEnd, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        have endsEq := BeamcProofs.Ssa.push_ok _ _ _ pushEnd
        have startsEq := BeamcProofs.Ssa.push_ok _ _ _ pushStart
        refine ⟨fun none' => ?_, fun _ => ?_, fun k final => ?_⟩
        · change starts3.val = [] at none'
          rw [startsEq] at none'
          simp at none'
        · change starts3.val[0]? = some self.fi.start
          rw [startsEq]
          by_cases start : cur.val = []
          · simp [start, first start]
          · rw [List.getElem?_append_left (List.length_pos_iff.mpr start)]
            exact rest start
        · change k + 1 = ends3.val.length at final
          change ends3.val[k]? = some self.fi.end
          rw [endsEq] at final ⊢
          have here : k = ends2.val.length := by simpa using final
          rw [here]
          simp
      · obtain ⟨empty?, emptyRun, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        · rename_i filled
          obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
          have some' : cur.val ≠ [] := by
            intro none'
            apply filled
            simp only [alloc.vec.Vec.is_empty] at emptyRun
            rw [← Result.ok_injective emptyRun]
            simp [alloc.vec.Vec.length, none']
          exact ⟨fun none' => absurd none' some', fun _ => rest some', last⟩
    · cases Result.ok_injective step
  case finish =>
    rintro ⟨cur, ends1, labels1, i⟩ out ⟨first, rest, last⟩ step
    simp only [FnLift.split_blocks_loop.body] at step
    split at step
    · obtain ⟨bi, _, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
          intro failed
          cases failed
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
    · rename_i past
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      refine fun _ => ⟨fun less => ?_, last⟩
      change cur.val[0]? = some self.fi.start
      by_cases start : cur.val = []
      · have here : i = self.fi.start := first start
        subst here
        exact absurd less past
      · exact rest start

/-! ## The passes of one function -/

/-- The states of `lift_function`'s analyses: `layout` before the effects, `base` with them, `pruned` after the type
analysis, `fin` after the handler analysis, and `ready`, which emission starts from. -/
structure Passes (input : LiftInput) (info : ssa.program.FuncInfo) (layout base pruned fin ready : FnLift) :
    Prop where
  baseFi : base.fi = info
  lay : layout.lay = base.lay
  readyLay : ready.lay = base.lay
  readyFi : ready.fi = info
  readyEffs : ready.effs = pruned.effs
  sized : ∃ split : FnLift, split.fi = info ∧ FnLift.compute_layout split input = ok layout
  layoutEffs : layout.effs.val = []
  computed : FnLift.compute_effects layout input = ok (.Ok (), base)
  prune : FnLift.prune_guard_failures base input = ok (.Ok (), pruned)
  finFi : fin.fi = base.fi
  finEffs : fin.effs = pruned.effs
  finStarts : fin.bstart = base.bstart
  finEnds : fin.bend = base.bend
  finLabels : fin.label_block = base.label_block
  width : base.bstart.val.length ≤ U32.max
  lengths : base.bstart.val.length = base.bend.val.length
  contiguous : LiftF0Split.Contiguous base.bstart base.bend
  before : LiftF0Split.StartsBeforeEnds base.bstart base.bend
  first : info.start.val < info.end.val → base.bstart.val[0]? = some info.start
  last : ∀ k, k + 1 = base.bend.val.length → base.bend.val[k]? = some info.end
  labels : LiftF0Split.LabelStarts input.m.code base.bstart base.label_block
  low : ∀ (k : Nat) (p : Usize), base.bstart.val[k]? = some p → info.start.val ≤ p.val
  high : ∀ (k : Nat) (p : Usize), base.bend.val[k]? = some p → p.val ≤ info.end.val
  done : ∀ b st0, Recorded fin b st0 → BlockDone fin b
  started : ∃ st0, Recorded fin 0 st0
  entered : ∀ label, LiftLiteral.readEntryLabel input info.info_idx = ok label →
    ∃ t st, LabelBlock base label t ∧ Recorded fin t.val st

theorem prepared_passes {input : LiftInput} {info : ssa.program.FuncInfo} {ready : FnLift}
    (small : input.m.code.val.length ≤ U32.max) (prepared : LiftFunction.Prepared input info ready) :
    ∃ layout base pruned fin, Passes input info layout base pruned fin ready := by
  obtain ⟨labels, split, layout, effects, pruned, handlers, resized, splitRun, layoutRun, effectsRun, pruneRun,
    handlerRun, liveRun⟩ := prepared
  obtain ⟨endsAt, after, lengths, before, count⟩ :=
    LiftF0Split.split_ends_labels (self := LiftFunction.initialState input info labels) rfl rfl splitRun
  have contiguous := LiftF0Split.split_contiguous (self := LiftFunction.initialState input info labels) rfl rfl splitRun
  obtain ⟨first, last⟩ := split_frame (self := LiftFunction.initialState input info labels) rfl rfl splitRun
  have initial : labels.val = List.replicate (UScalar.cast .Usize input.m.label_count).val
      BeamcCore.Lift.ssa.program.NONE := by
    have spec := alloc.vec.Vec.resize_spec Aeneas.Std.core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (UScalar.cast .Usize input.m.label_count) BeamcCore.Lift.ssa.program.NONE rfl
    rw [resized] at spec
    simpa [List.resize] using (WP.spec_ok labels).mp spec
  have marks := LiftF0Split.split_label_starts (self := LiftFunction.initialState input info labels) rfl
    (fun x mem => by
      change x ∈ labels.val at mem
      rw [initial] at mem
      exact List.eq_of_mem_replicate mem) splitRun
  have splitShape : split = { LiftFunction.initialState input info labels with
      bstart := split.bstart, bend := split.bend, label_block := split.label_block } := by
    unfold FnLift.split_blocks at splitRun
    obtain ⟨⟨_, _, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp splitRun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    rfl
  have layoutShape := LiftEmissionGrowth.Worker.compute_layout_shape split input _ layoutRun
  have effectsShape : effects = { layout with effs := effects.effs } := by
    unfold FnLift.compute_effects at effectsRun
    obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp effectsRun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    rfl
  have pruneShape := LiftPreparedFrames.guard_pruning_frame pruneRun
  have splitFi : split.fi = info := by rw [splitShape]; rfl
  have effectsFi : effects.fi = info := by rw [effectsShape, layoutShape, splitShape]; rfl
  have starts : effects.bstart = split.bstart := by rw [effectsShape, layoutShape]
  have ends : effects.bend = split.bend := by rw [effectsShape, layoutShape]
  have names : effects.label_block = split.label_block := by rw [effectsShape, layoutShape]
  have prunedStarts : pruned.bstart = effects.bstart := by rw [pruneShape]
  have prunedEnds : pruned.bend = effects.bend := by rw [pruneShape]
  have prunedNames : pruned.label_block = effects.label_block := by rw [pruneShape]
  have prunedFi : pruned.fi = effects.fi := by rw [pruneShape]
  have prunedLay : pruned.lay = effects.lay := by rw [pruneShape]
  have fresh : pruned.entry_state.val = [] := by
    rw [pruneShape, effectsShape, layoutShape, splitShape]
    rfl
  have width : effects.bstart.val.length ≤ U32.max := by rw [starts]; exact count.trans small
  obtain ⟨handlersShape, done, started⟩ := LiftHandlerAnalysis.analysis_facts fresh
    (by rw [prunedStarts]; exact width) handlerRun
  have liveShape : ready = { handlers with live := ready.live } := by
    unfold FnLift.liveness at liveRun
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp liveRun
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [← Result.ok_injective run]
  have finFi : handlers.fi = pruned.fi := by rw [handlersShape]
  have finLay : handlers.lay = pruned.lay := by rw [handlersShape]
  have finEffs : handlers.effs = pruned.effs := by rw [handlersShape]
  have finStarts : handlers.bstart = pruned.bstart := by rw [handlersShape]
  have finEnds : handlers.bend = pruned.bend := by rw [handlersShape]
  have finNames : handlers.label_block = pruned.label_block := by rw [handlersShape]
  have readyLay : ready.lay = handlers.lay := by rw [liveShape]
  have readyFi : ready.fi = handlers.fi := by rw [liveShape]
  have readyEffs : ready.effs = handlers.effs := by rw [liveShape]
  exact ⟨layout, effects, pruned, handlers, {
    baseFi := effectsFi
    lay := by rw [effectsShape]
    readyLay := readyLay.trans (finLay.trans prunedLay)
    readyFi := readyFi.trans (finFi.trans (prunedFi.trans effectsFi))
    readyEffs := readyEffs.trans finEffs
    sized := ⟨split, splitFi, layoutRun⟩
    layoutEffs := by rw [layoutShape, splitShape]; rfl
    computed := effectsRun
    prune := pruneRun
    finFi := finFi.trans prunedFi
    finEffs := finEffs
    finStarts := finStarts.trans prunedStarts
    finEnds := finEnds.trans prunedEnds
    finLabels := finNames.trans prunedNames
    width := width
    lengths := by rw [starts, ends]; exact lengths
    contiguous := by rw [starts, ends]; exact contiguous
    before := by rw [starts, ends]; exact before
    first := by rw [starts]; exact first
    last := by rw [ends]; exact last
    labels := by rw [starts, names]; exact marks
    low := by rw [starts]; exact after
    high := by
      rw [ends]
      intro k p found
      rcases endsAt k p found with ⟨_, same⟩ | ⟨_, less⟩
      · exact le_of_eq same
      · exact Nat.le_of_lt less
    done := done
    started := started
    entered := by
      intro label read
      obtain ⟨t, ⟨n, at', present, same⟩, st, recorded, _⟩ := LiftF0Rows.analysis_entry fresh
        (by rw [prunedStarts]; exact width) handlerRun (by rw [prunedFi, effectsFi]; exact read)
      exact ⟨t, st, ⟨n, by rw [← prunedNames]; exact at', present, same⟩, recorded⟩ }⟩

section
variable {input : LiftInput} {info : ssa.program.FuncInfo} {layout base pruned fin ready : FnLift}

/-! ## Rows and labels -/

theorem Passes.ordered (passes : Passes input info layout base pruned fin ready) : BlocksOrdered base :=
  blocks_ordered passes.lengths passes.contiguous passes.before

theorem Passes.prunedFi (passes : Passes input info layout base pruned fin ready) : pruned.fi = base.fi := by
  rw [LiftPreparedFrames.guard_pruning_frame passes.prune]

theorem Passes.eff_fin (passes : Passes input info layout base pruned fin ready) (u : Usize) :
    FnLift.eff fin u = FnLift.eff pruned u := by
  unfold FnLift.eff
  rw [passes.finFi, passes.finEffs, passes.prunedFi]

/-- A final row against the row `effect_of` computed. -/
theorem Passes.row (passes : Passes input info layout base pruned fin ready) {u : Usize} {e : GuardEffect}
    (read : FnLift.eff pruned u = ok e) :
    ∃ e0, FnLift.eff base u = ok e0 ∧ FnLift.effect_of layout input u = ok (.Ok e0) ∧
      e.terminator = e0.terminator ∧ e.push = e0.push ∧ (e.bif_total = false → e.edges = e0.edges) := by
  obtain ⟨e1, read1, column⟩ := LiftPreparedFrames.term_read_before
    (LiftPreparedFrames.guard_pruning_terms passes.prune) read
  have term : e1.terminator = e.terminator := congrArg Prod.fst column
  obtain ⟨e2, read2, push, _, _⟩ := LiftLiteral.handler_effect_read_before
    (LiftLiteral.guard_pruning_handler_effects passes.prune) read
  obtain rfl := Result.ok_injective (read1.symm.trans read2)
  refine ⟨e1, read1, LiftEffectTable.computed_row passes.layoutEffs passes.computed read1, term.symm, push.symm,
    fun unmarked => ?_⟩
  obtain ⟨e3, read3, edges⟩ := LiftPreparedFrames.guard_pruning_edges passes.prune read unmarked
  obtain rfl := Result.ok_injective (read1.symm.trans read3)
  exact edges.symm

/-- Instruction `p` is a `label` instruction carrying `label`. -/
def StartsLabel (m : beam.BeamModule) (p : Nat) (label : U32) : Prop :=
  ∃ (ins : beam.BeamInstr) (ba : beam.BeamArg) (v : U64), m.code.val[p]? = some ins ∧
    ins.opcode = beam.opcodes.OP_LABEL ∧ ins.args.val[0]? = some ba ∧ BeamcCore.Lift.ssa.lift.uval ba = ok v ∧
    (UScalar.cast .Usize v).val = label.val

/-- The block a label names starts at that label. -/
theorem Passes.label (passes : Passes input info layout base pruned fin ready) {label : U32} {t : Usize}
    (named : LabelBlock base label t) :
    ∃ p, base.bstart.val[t.val]? = some p ∧ StartsLabel input.m p.val label := by
  obtain ⟨n, at', present, same⟩ := named
  obtain ⟨k, p, ins, ba, v, mod, startAt, code, op, arg, uv, cast⟩ := passes.labels label.val n at' present
  have inside : k < base.bstart.val.length := (List.getElem?_eq_some_iff.mp startAt).1
  have here : k = t.val := by
    have := passes.width
    have : U32.max < 2 ^ 32 := by simp [U32.max, U32.numBits]
    rw [same, ← mod]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  subst here
  exact ⟨p, startAt, ins, ba, v, code, op, arg, uv, cast⟩

/-! ## Instructions the handler analysis reached -/

/-- The handler analysis reached instruction `i`. -/
def Reached (fin : FnLift) (i : Nat) : Prop :=
  ∃ (u : Usize) (b : Nat) (st0 st : Stack) (first stop : Usize), u.val = i ∧ Recorded fin b st0 ∧
    fin.bstart.val[b]? = some first ∧ fin.bend.val[b]? = some stop ∧
    AnalysisWalk fin stop (st0, first) (st, u) ∧ u.val < stop.val

theorem Passes.reached_block (passes : Passes input info layout base pruned fin ready) {b : Nat} {st0 : Stack}
    {first : Usize} (recorded : Recorded fin b st0) (startAt : base.bstart.val[b]? = some first) :
    Reached fin first.val := by
  obtain ⟨stop, stopAt⟩ := passes.ordered.1 b first startAt
  exact ⟨first, b, st0, st0, first, stop, rfl, recorded, by rw [passes.finStarts]; exact startAt,
    by rw [passes.finEnds]; exact stopAt, .refl _, passes.before b first stop startAt stopAt⟩

theorem Passes.reached_range (passes : Passes input info layout base pruned fin ready) {i : Nat}
    (reached : Reached fin i) : info.start.val ≤ i ∧ i < info.end.val := by
  obtain ⟨u, b, st0, st, first, stop, rfl, _, startAt, stopAt, walk, inside⟩ := reached
  have low := passes.low b first (by rw [← passes.finStarts]; exact startAt)
  have high := passes.high b stop (by rw [← passes.finEnds]; exact stopAt)
  have order : first.val ≤ u.val := walk.index_le
  omega

theorem frozen_label (passes : Passes input info layout base pruned fin ready) {label : U32} {t : Usize}
    (named : LabelBlock fin label t) : LabelBlock base label t := by
  obtain ⟨n, at', rest⟩ := named
  exact ⟨n, by rw [← passes.finLabels]; exact at', rest⟩

/-- **A reached instruction reaches** the next one unless it ends the block, and the block of every label its
final row names. -/
theorem Passes.reached_visit (passes : Passes input info layout base pruned fin ready) {i : Nat}
    (reached : Reached fin i) :
    ∃ (u : Usize) (e e0 : GuardEffect), u.val = i ∧ FnLift.eff pruned u = ok e ∧ FnLift.eff base u = ok e0 ∧
      FnLift.effect_of layout input u = ok (.Ok e0) ∧
      (e0.terminator = false → i + 1 < info.end.val → Reached fin (i + 1)) ∧
      (e.bif_total = false → ∀ label ∈ e0.edges.val, ∃ t, LabelBlock base label t ∧ ∃ st, Recorded fin t.val st) ∧
      ∀ y label isCatch, e0.push = some (y, label, isCatch) →
        ∃ t, LabelBlock base label t ∧ ∃ st, Recorded fin t.val st := by
  obtain ⟨u, b, st0, st, first, stop, rfl, recorded, startAt, stopAt, walk, inside⟩ := reached
  obtain ⟨visits, fall⟩ := (passes.done b st0 recorded).2 st0 first stop recorded startAt stopAt
  obtain ⟨⟨e, st', read, apply, named⟩, after⟩ := visits st u walk inside
  obtain ⟨toEdges, toHandler⟩ := after e st' read apply
  have read' : FnLift.eff pruned u = ok e := by rw [← passes.eff_fin]; exact read
  obtain ⟨e0, read0, computed, term, push, edges⟩ := passes.row read'
  refine ⟨u, e, e0, rfl, read', read0, computed, fun ends room => ?_, fun unmarked label member => ?_,
    fun y label isCatch pushed => ?_⟩
  · have fits : u.val + (1#usize : Usize).val ≤ UScalar.max .Usize := by scalar_tac
    obtain ⟨next, _, nextVal⟩ := uadd_ok u 1#usize fits
    have nextVal : next.val = u.val + 1 := by simpa using nextVal
    have walk' : AnalysisWalk fin stop (st0, first) (st', next) :=
      .step walk inside read apply (by rw [term]; exact ends) nextVal
    by_cases more : next.val < stop.val
    · exact ⟨next, b, st0, st', first, stop, nextVal, recorded, startAt, stopAt, walk', more⟩
    · have stopIs : stop.val = u.val + 1 := by omega
      have endAt : base.bend.val[b]? = some stop := by rw [← passes.finEnds]; exact stopAt
      have endInside := (List.getElem?_eq_some_iff.mp endAt).1
      have another : b + 1 < base.bstart.val.length := by
        by_contra none'
        have final := passes.last b (by have := passes.lengths; omega)
        rw [endAt] at final
        have := congrArg UScalar.val (Option.some.inj final)
        omega
      have recorded' := fall st' next walk' (by omega) (by rw [passes.finStarts]; exact another)
      have startNext := List.getElem?_eq_getElem another
      have same := passes.contiguous b _ startNext
      rw [endAt] at same
      obtain same := Option.some.inj same
      have there := passes.reached_block recorded' startNext
      rw [← same, stopIs] at there
      exact there
  · rw [← edges unmarked] at member
    obtain ⟨j, insideE, rfl⟩ := List.getElem_of_mem member
    have found := List.getElem?_eq_getElem insideE
    obtain ⟨t, block⟩ := named.1 j _ found
    exact ⟨t, frozen_label passes block, _, toEdges j _ t found block⟩
  · rw [← push] at pushed
    obtain ⟨t, block⟩ := named.2 y label isCatch pushed
    exact ⟨t, frozen_label passes block, _, toHandler y label isCatch t pushed block⟩

/-! ## The facts of the type analysis -/

/-- No fact at all. -/
def Bare (types : List U16) : Prop := ∀ id k, ¬ Bit types id k

theorem bare_nil : Bare [] := by
  rintro id k ⟨x, found, _⟩
  simp at found

theorem bare_fewer {facts unknown : List U16} (zero : ∀ x ∈ unknown, x = 0#u16) (fewer : Fewer facts unknown) :
    Bare facts := by
  rintro id k ⟨x, found, on⟩
  obtain ⟨y, found', has⟩ := fewer id x found
  have on' := has k on
  rw [zero y (List.mem_of_getElem? found')] at on'
  exact no_bit on'

/-- The type analysis's final rows and entries. -/
structure Solved (input : LiftInput) (base pruned : FnLift) (unknown : List U16) (rows : alloc.vec.Vec GuardEffect)
    (entries : Entries) : Prop where
  zero : ∀ x ∈ unknown, x = 0#u16
  length : entries.length = base.bstart.val.length
  start : Enters entries 0 unknown
  entry : ∃ b, EntryBlock base input b ∧ Enters entries b.val unknown
  settled : ∀ (b : Nat) (t : alloc.vec.Vec U16), entries[b]? = some (some t) →
    Settled base input unknown rows.val entries b t
  bare : bareRows rows = bareRows base.effs
  marked : pruned.effs.val = rows.val.map erasedRow

/-- The facts before instruction `i`: none if the function has no typed call, and those of its block's rest
otherwise. -/
def Facts (input : LiftInput) (base pruned : FnLift) (i : Nat) (types : List U16) : Prop :=
  (types = [] ∧ pruned = base) ∨
    ∃ (unknown : List U16) (rows : alloc.vec.Vec GuardEffect) (entries : Entries) (b : Nat) (limit : Usize)
      (slice : Slice U16), Solved input base pruned unknown rows entries ∧ base.bend.val[b]? = some limit ∧
        i < limit.val ∧ Rest base input unknown rows.val entries b limit.val i slice ∧ types = slice.val

/-- Which of the two analyses the function had. -/
theorem Passes.typing (passes : Passes input info layout base pruned fin ready) :
    pruned = base ∨ ∃ unknown rows entries, Solved input base pruned unknown rows entries := by
  rcases pruned_solution passes.ordered passes.prune with ⟨same, _⟩ |
    ⟨unknown, start, rows, entries, entry, _, zero, length, first, block, enters, solution, marked⟩
  · exact .inl same
  · exact .inr ⟨unknown, rows, entries, {
      zero := zero
      length := solution.length.trans length
      start := solution.started 0 unknown first
      entry := ⟨entry, block, solution.started _ _ enters⟩
      settled := solution.settled
      bare := solution.bare
      marked := marked }⟩

theorem Passes.enter (passes : Passes input info layout base pruned fin ready) {unknown : List U16}
    {rows : alloc.vec.Vec GuardEffect} {entries : Entries} (solved : Solved input base pruned unknown rows entries)
    {b : Nat} {facts : List U16} (enters : Enters entries b facts) {first : Usize}
    (startAt : base.bstart.val[b]? = some first) :
    ∃ types, Facts input base pruned first.val types ∧ Fewer types facts := by
  obtain ⟨t, found, fewer⟩ := enters
  obtain ⟨first', limit, startAt', limitAt, rest⟩ := solved.settled b t found
  obtain rfl := Option.some.inj (startAt.symm.trans startAt')
  exact ⟨t.slice.val, .inr ⟨unknown, rows, entries, b, limit, t.slice, solved, limitAt,
    passes.before b _ limit startAt limitAt, rest, rfl⟩, fewer⟩

/-- The facts after an instruction are at most what its transfer computes. -/
def After (base : FnLift) (input : LiftInput) (u : Usize) (e0 : GuardEffect) (types types' : List U16) : Prop :=
  types' = [] ∨ ∃ slice out : Slice U16, types = slice.val ∧
    FnLift.transfer_types base input u e0 slice = ok out ∧ Fewer types' out.val

/-- The facts at a failure label are at most the facts before the instruction, without its writes. -/
def Failed (e0 : GuardEffect) (types facts : List U16) : Prop :=
  facts = [] ∨ ∃ (slice : Slice U16) (more : List U16), types = slice.val ∧ FailureFacts e0 slice more ∧
    Fewer facts more

theorem bare_row {a b : GuardEffect} (same : bareRow a = bareRow b) : a = { b with bif_total := a.bif_total } :=
  congrArg (fun r : GuardEffect => { r with bif_total := a.bif_total }) same

theorem transfer_mark (base : FnLift) (input : LiftInput) (u : Usize) (row : GuardEffect) (total : Bool)
    (types : Slice U16) : FnLift.transfer_types base input u { row with bif_total := total } types =
      FnLift.transfer_types base input u row types := by
  unfold FnLift.transfer_types
  rfl

theorem failure_mark {row : GuardEffect} {total : Bool} {types : Slice U16} {facts : List U16}
    (failure : FailureFacts { row with bif_total := total } types facts) : FailureFacts row types facts := by
  rcases failure with none' | ⟨after, forget, same⟩
  · exact .inl none'
  · exact .inr ⟨after, by rw [← forget_mark row total]; exact forget, same⟩

theorem erased_mark (row : GuardEffect) : (erasedRow row).bif_total = row.bif_total := by
  unfold erasedRow
  split <;> rfl

theorem rest_visit {unknown : List U16} {rows : List GuardEffect} {entries : Entries} {b limit i : Nat}
    {types : Slice U16} (rest : Rest base input unknown rows entries b limit i types) (inside : i < limit)
    {u : Usize} (here : u.val = i) :
    ∃ (types' : Slice U16) (falls : Bool), Nonempty (Visit base input unknown rows entries u types types' falls) ∧
      (falls = true → Rest base input unknown rows entries b limit (i + 1) types') := by
  cases rest with
  | exit past _ => omega
  | last _ visit =>
    have same := UScalar.eq_of_val_eq here
    exact ⟨_, false, by rw [same]; exact visit, fun falls => by cases falls⟩
  | step _ visit rest =>
    have same := UScalar.eq_of_val_eq here
    exact ⟨_, true, by rw [same]; exact visit, fun _ => rest⟩

theorem rest_exit {unknown : List U16} {rows : List GuardEffect} {entries : Entries} {b limit i : Nat}
    {types : Slice U16} (rest : Rest base input unknown rows entries b limit i types) (past : limit ≤ i)
    (another : b + 1 < entries.length) : Enters entries (b + 1) types.val := by
  cases rest with
  | exit _ enters => exact enters another
  | last inside _ => omega
  | step inside _ _ => omega

/-- **The facts move along an instruction.** -/
theorem Passes.facts_visit (passes : Passes input info layout base pruned fin ready) {i : Nat} {types : List U16}
    (facts : Facts input base pruned i types) {u : Usize} {e e0 : GuardEffect} (here : u.val = i)
    (read0 : FnLift.eff base u = ok e0) (read : FnLift.eff pruned u = ok e) :
    (e0.terminator = false → i + 1 < info.end.val →
      ∃ types', Facts input base pruned (i + 1) types' ∧ After base input u e0 types types') ∧
    (e.bif_total = false → ∀ label ∈ e0.edges.val, ∀ t p, LabelBlock base label t →
      base.bstart.val[t.val]? = some p → ∃ facts, Facts input base pruned p.val facts ∧ Failed e0 types facts) ∧
    (∀ y label isCatch, e0.push = some (y, label, isCatch) → ∀ t p, LabelBlock base label t →
      base.bstart.val[t.val]? = some p → ∃ facts, Facts input base pruned p.val facts ∧ Bare facts) ∧
    (e.bif_total = true → ∃ r ty x, e0.bif_type = some (r, ty) ∧ types[r.val]? = some x ∧ Has ty x) := by
  rcases facts with ⟨rfl, same⟩ | ⟨unknown, rows, entries, b, limit, slice, solved, limitAt, inside, rest, rfl⟩
  · refine ⟨fun _ _ => ⟨[], .inl ⟨rfl, same⟩, .inl rfl⟩, fun _ _ _ _ _ _ _ => ⟨[], .inl ⟨rfl, same⟩, .inl rfl⟩,
      fun _ _ _ _ _ _ _ _ => ⟨[], .inl ⟨rfl, same⟩, bare_nil⟩, fun marked => ?_⟩
    rw [same] at read
    have unmarked := LiftEffectTable.computed_unmarked passes.layoutEffs passes.computed e
      (LiftEdgeProduction.eff_mem read)
    rw [unmarked] at marked
    cases marked
  · obtain ⟨out, falls, ⟨visit⟩, later⟩ := rest_visit rest inside here
    unfold FnLift.eff at read0 read
    obtain ⟨slot0, sub0, at0⟩ := (bind_eq_ok _ _ _).mp read0
    obtain ⟨slot1, sub1, at1⟩ := (bind_eq_ok _ _ _).mp read
    rw [passes.prunedFi] at sub1
    obtain rfl := Result.ok_injective (visit.slotIs.symm.trans sub0)
    obtain rfl := Result.ok_injective (visit.slotIs.symm.trans sub1)
    have at0 := vec_read at0
    have at1 := vec_read at1
    have rowAt := visit.rowAt
    have rowIs : visit.row = { e0 with bif_total := visit.row.bif_total } := by
      have left := congrArg (fun l : List GuardEffect => l[visit.slot.val]?) solved.bare
      simp only [bareRows, List.getElem?_map, rowAt, at0, Option.map_some, Option.some.injEq] at left
      exact bare_row left
    have markIs : e.bif_total = visit.row.bif_total := by
      rw [solved.marked, List.getElem?_map, rowAt] at at1
      rw [← Option.some.inj at1]
      exact erased_mark _
    have edgesIs : visit.row.edges = e0.edges := by rw [rowIs]
    have pushIs : visit.row.push = e0.push := by rw [rowIs]
    have termIs : visit.row.terminator = e0.terminator := by rw [rowIs]
    have typeIs : visit.row.bif_type = e0.bif_type := by rw [rowIs]
    have transfer : FnLift.transfer_types base input u e0 slice = ok out := by
      have run := visit.transfer
      rw [rowIs, transfer_mark] at run
      exact run
    refine ⟨fun ends room => ?_, fun unmarked label member t p named startAt => ?_,
      fun y label isCatch pushed t p named startAt => ?_, fun marked => ?_⟩
    · have rest' := later (by simp [visit.fallsIs, termIs, ends])
      by_cases more : i + 1 < limit.val
      · exact ⟨out.val, .inr ⟨unknown, rows, entries, b, limit, out, solved, limitAt, more, rest', rfl⟩,
          .inr ⟨slice, out, rfl, transfer, Fewer.refl _⟩⟩
      · have limitIs : limit.val = i + 1 := by omega
        have endInside := (List.getElem?_eq_some_iff.mp limitAt).1
        have another : b + 1 < base.bstart.val.length := by
          by_contra none'
          have final := passes.last b (by have := passes.lengths; omega)
          rw [limitAt] at final
          have := congrArg UScalar.val (Option.some.inj final)
          omega
        have enters := rest_exit rest' (by omega) (by rw [solved.length]; exact another)
        have startNext := List.getElem?_eq_getElem another
        obtain ⟨types', there, fewer⟩ := passes.enter solved enters startNext
        have same := passes.contiguous b _ startNext
        rw [limitAt] at same
        rw [← Option.some.inj same, limitIs] at there
        exact ⟨types', there, .inr ⟨slice, out, rfl, transfer, fewer⟩⟩
    · obtain ⟨target, more, found, failure, enters⟩ := visit.edges (by rw [← markIs]; exact unmarked) label
        (by rw [edgesIs]; exact member)
      obtain rfl := (LiftHandlerAnalysis.block_of_label_ok found).1.unique named
      obtain ⟨facts, there, fewer⟩ := passes.enter solved enters startAt
      rw [rowIs] at failure
      exact ⟨facts, there, .inr ⟨slice, more, rfl, failure_mark failure, fewer⟩⟩
    · obtain ⟨target, found, enters⟩ := visit.handler y label isCatch (by rw [pushIs]; exact pushed)
      obtain rfl := (LiftHandlerAnalysis.block_of_label_ok found).1.unique named
      obtain ⟨facts, there, fewer⟩ := passes.enter solved enters startAt
      exact ⟨facts, there, bare_fewer solved.zero fewer⟩
    · obtain ⟨r, ty, x, typed, found, has⟩ := visit.marked (by rw [← markIs]; exact marked)
      exact ⟨r, ty, x, by rw [← typeIs]; exact typed, found, has⟩

/-! ## Both analyses -/

/-- The analyses reached instruction `i`, and `types` are the facts before it. -/
structure Flow (input : LiftInput) (base pruned fin : FnLift) (i : Nat) (types : List U16) : Prop where
  reached : Reached fin i
  facts : Facts input base pruned i types

/-- **From one instruction to the next points.** -/
theorem Passes.visit (passes : Passes input info layout base pruned fin ready) {i : Nat} {types : List U16}
    (flow : Flow input base pruned fin i types) :
    ∃ (u : Usize) (e e0 : GuardEffect), u.val = i ∧ FnLift.eff pruned u = ok e ∧
      FnLift.effect_of layout input u = ok (.Ok e0) ∧
      (e0.terminator = false → i + 1 < info.end.val →
        ∃ types', Flow input base pruned fin (i + 1) types' ∧ After base input u e0 types types') ∧
      (e.bif_total = false → ∀ label ∈ e0.edges.val, ∃ p facts, StartsLabel input.m p label ∧
        Flow input base pruned fin p facts ∧ Failed e0 types facts) ∧
      (∀ y label isCatch, e0.push = some (y, label, isCatch) → ∃ p facts, StartsLabel input.m p label ∧
        Flow input base pruned fin p facts ∧ Bare facts) ∧
      (e.bif_total = true → ∃ r ty x, e0.bif_type = some (r, ty) ∧ types[r.val]? = some x ∧ Has ty x) := by
  obtain ⟨u, e, e0, here, read, read0, computed, next, edges, handler⟩ := passes.reached_visit flow.reached
  obtain ⟨next', edges', handler', marked⟩ := passes.facts_visit flow.facts here read0 read
  refine ⟨u, e, e0, here, read, computed, fun ends room => ?_, fun unmarked label member => ?_,
    fun y label isCatch pushed => ?_, marked⟩
  · obtain ⟨types', there, after⟩ := next' ends room
    exact ⟨types', ⟨next ends room, there⟩, after⟩
  · obtain ⟨t, named, st, recorded⟩ := edges unmarked label member
    obtain ⟨p, startAt, starts⟩ := passes.label named
    obtain ⟨facts, there, failed⟩ := edges' unmarked label member t p named startAt
    exact ⟨p.val, facts, starts, ⟨passes.reached_block recorded startAt, there⟩, failed⟩
  · obtain ⟨t, named, st, recorded⟩ := handler y label isCatch pushed
    obtain ⟨p, startAt, starts⟩ := passes.label named
    obtain ⟨facts, there, bare⟩ := handler' y label isCatch pushed t p named startAt
    exact ⟨p.val, facts, starts, ⟨passes.reached_block recorded startAt, there⟩, bare⟩

/-- **The function's start** is reached with no facts. -/
theorem Passes.flow_start (passes : Passes input info layout base pruned fin ready)
    (some' : info.start.val < info.end.val) :
    ∃ types, Flow input base pruned fin info.start.val types ∧ Bare types := by
  have startAt := passes.first some'
  obtain ⟨st0, recorded⟩ := passes.started
  have reached := passes.reached_block recorded startAt
  rcases passes.typing with same | ⟨unknown, rows, entries, solved⟩
  · exact ⟨[], ⟨reached, .inl ⟨rfl, same⟩⟩, bare_nil⟩
  · obtain ⟨types, facts, fewer⟩ := passes.enter solved solved.start startAt
    exact ⟨types, ⟨reached, facts⟩, bare_fewer solved.zero fewer⟩

/-- **The function's entry**, the label after `func_info`, is reached with no facts. -/
theorem Passes.flow_entry (passes : Passes input info layout base pruned fin ready) {label : U32}
    (read : LiftLiteral.readEntryLabel input info.info_idx = ok label) :
    ∃ p types, StartsLabel input.m p label ∧ Flow input base pruned fin p types ∧ Bare types := by
  obtain ⟨t, st, named, recorded⟩ := passes.entered label read
  obtain ⟨p, startAt, starts⟩ := passes.label named
  have reached := passes.reached_block recorded startAt
  rcases passes.typing with same | ⟨unknown, rows, entries, solved⟩
  · exact ⟨p.val, [], starts, ⟨reached, .inl ⟨rfl, same⟩⟩, bare_nil⟩
  · obtain ⟨b, ⟨index, ins, arg, v, indexRun, insAt, argAt, value, found⟩, enters⟩ := solved.entry
    have labelIs : UScalar.cast .U32 v = label := by
      unfold LiftLiteral.readEntryLabel at read
      rw [← passes.baseFi, indexRun, bind_ok] at read
      obtain ⟨ins', readIns, read⟩ := (bind_eq_ok _ _ _).mp read
      obtain ⟨arg', readArg, read⟩ := (bind_eq_ok _ _ _).mp read
      obtain ⟨v', value', read⟩ := (bind_eq_ok _ _ _).mp read
      obtain rfl := Option.some.inj (insAt.symm.trans (vec_read readIns))
      obtain rfl := Option.some.inj (argAt.symm.trans (vec_read readArg))
      obtain rfl := Result.ok_injective (value.symm.trans value')
      exact Result.ok_injective read
    have named' := (LiftHandlerAnalysis.block_of_label_ok found).1
    rw [labelIs] at named'
    obtain rfl := named'.unique named
    obtain ⟨types, facts, fewer⟩ := passes.enter solved enters startAt
    exact ⟨p.val, types, starts, ⟨reached, facts⟩, bare_fewer solved.zero fewer⟩

end

end BeamcProofs.Top.LiftTypedFunction
