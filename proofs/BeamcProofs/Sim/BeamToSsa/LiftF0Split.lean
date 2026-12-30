import BeamcProofs.Sim.BeamToSsa.LiftRowsFixed

/-! The analysis passes of `lift_function` start the emitter with no rows and
no block numbers, and `split_blocks` cuts an F0-shaped function so that the
`func_info` instruction lies in block 0 alone: every later block starts after
it, and the entry label after `func_info` names a later block. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Split

set_option maxHeartbeats 3000000

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok)
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post post_mono post_bind post_pure post_ok post_loop flow)
open BeamcProofs.Sim.BeamToSsa.LiftRowsFixed (Same)

/-! ## The frame through the analysis passes -/

private theorem same_with_effs (self : FnLift) (effs : alloc.vec.Vec ssa.lift.Eff) :
    Same self { self with effs } := Same.refl self

/-- Pruning guard failures keeps the frame. -/
theorem prune_same (self : FnLift) (input : LiftInput) {origin : FnLift} (held : Same origin self) :
    Post (FnLift.prune_guard_failures self input) (fun out => Same origin out.2) := by
  intro out run
  unfold FnLift.prune_guard_failures at run
  obtain ⟨found, searched, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨g, rfl⟩ := LiftEmissionGrowth.Worker.prune_search self 0#usize _ searched
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain rfl := Result.ok_injective run
    exact held
  · simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨label, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases label with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      exact held
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      unfold FnLift.prune_guard_failures_loop1 at run
      refine post_loop
        (invariant := fun (cursor : FnLift × alloc.vec.Vec (Option (alloc.vec.Vec U16)) ×
          alloc.vec.Vec Usize × Usize) => Same origin cursor.1)
        (property := fun out => Same origin out.2) held ?_ out run
      rintro ⟨current, entries, work, wi⟩ kept step stepped
      change Same origin current at kept
      dsimp only at stepped
      unfold FnLift.prune_guard_failures_loop1.body at stepped
      dsimp only at stepped
      split at stepped
      · simp only [lift, bind_ok] at stepped
        obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨⟨result, next, _, _⟩, propagated, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        have nextKept := LiftRowsFixed.Worker.propagate_types current _ _ _ _ _ kept _ propagated
        cases result with
        | Ok _ =>
          simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at stepped
          obtain rfl := Result.ok_injective stepped
          exact nextKept
        | Err _ =>
          simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at stepped
          obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
          obtain rfl := Result.ok_injective stepped
          exact nextKept
      · obtain ⟨fields, pruned, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨_, rfl⟩ := LiftEmissionGrowth.Worker.prune_edges current 0#usize _ pruned
        simp only [uncurry_apply_pair] at stepped
        obtain rfl := Result.ok_injective stepped
        exact kept

/-- After the analysis passes the emitter has no rows and no block numbers,
and the block boundaries are the ones `split_blocks` recorded. -/
theorem prepared_frame {input : LiftInput} {info : ssa.program.FuncInfo} {ready : FnLift}
    (prepared : LiftFunction.Prepared input info ready) :
    ∃ (labels : alloc.vec.Vec U32) (split : FnLift),
      alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
        (UScalar.cast .Usize input.m.label_count) BeamcCore.Lift.ssa.program.NONE = ok labels ∧
      FnLift.split_blocks (LiftFunction.initialState input info labels) input = ok (.Ok (), split) ∧
      ready.blocks.val = [] ∧ ready.ssa_of.val = [] ∧ ready.bstart = split.bstart ∧
      ready.bend = split.bend ∧ ready.label_block = split.label_block ∧ ready.fi = info ∧
      ready.regs.val = [] := by
  obtain ⟨labels, split, layout, effects, pruned, handled, labelRun, splitRun, layoutRun, effectRun,
    pruneRun, handlerRun, liveRun⟩ := prepared
  have splitShape : split = { LiftFunction.initialState input info labels with
      bstart := split.bstart, bend := split.bend, label_block := split.label_block } := by
    unfold FnLift.split_blocks at splitRun
    obtain ⟨⟨_, starts, ends, marks⟩, _, splitRun⟩ := (bind_eq_ok _ _ _).mp splitRun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective splitRun)
    rfl
  have layoutSame : Same split layout := by
    have shape := LiftEmissionGrowth.Worker.compute_layout_shape split input _ layoutRun
    rw [shape]
    exact Same.refl split
  have effectSame : Same layout effects := by
    unfold FnLift.compute_effects at effectRun
    obtain ⟨⟨_, effs⟩, _, effectRun⟩ := (bind_eq_ok _ _ _).mp effectRun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective effectRun)
    exact Same.refl layout
  have pruneSame : Same split pruned :=
    prune_same effects input (layoutSame.trans effectSame) _ pruneRun
  have handlerSame : Same split handled :=
    LiftRowsFixed.Worker.handler_analysis pruned input pruneSame _ handlerRun
  have liveSame : Same split ready := by
    unfold FnLift.liveness at liveRun
    obtain ⟨_, _, liveRun⟩ := (bind_eq_ok _ _ _).mp liveRun
    obtain ⟨_, _, liveRun⟩ := (bind_eq_ok _ _ _).mp liveRun
    obtain ⟨_, _, liveRun⟩ := (bind_eq_ok _ _ _).mp liveRun
    obtain ⟨_, _, liveRun⟩ := (bind_eq_ok _ _ _).mp liveRun
    obtain rfl := Result.ok_injective liveRun
    exact handlerSame
  obtain ⟨blocks, numbers, starts, ends, marks, fi, regs⟩ := liveSame
  refine ⟨labels, split, labelRun, splitRun, ?_, ?_, starts, ends, marks, ?_, ?_⟩
  · rw [blocks, splitShape]; rfl
  · rw [numbers, splitShape]; rfl
  · rw [fi, splitShape]; rfl
  · rw [regs, splitShape]; rfl

/-! ## Block boundaries of an F0-shaped function -/

/-- The entry label after `func_info` names a block other than block 0. -/
def EntryLabeled (code : alloc.vec.Vec beam.BeamInstr) (infoIdx : Nat) (labels : alloc.vec.Vec U32) : Prop :=
  ∀ ins ba v, code.val[infoIdx + 1]? = some ins → ins.args.val[0]? = some ba → ssa.lift.uval ba = ok v →
    ∃ x, labels.val[(UScalar.cast .Usize v).val]? = some x ∧ x ≠ 0#u32

/-- The block boundaries `split_blocks` records for an F0-shaped function. -/
structure Boundaries (code : alloc.vec.Vec beam.BeamInstr) (info : ssa.program.FuncInfo)
    (starts ends : alloc.vec.Vec Usize) (labels : alloc.vec.Vec U32) : Prop where
  same_length : starts.val.length = ends.val.length
  count : starts.val.length ≤ info.end.val
  after_info : ∀ (k : Nat) (p : Usize), 1 ≤ k → starts.val[k]? = some p → info.info_idx.val < p.val
  ends_inside : ∀ (k : Nat) (p : Usize), ends.val[k]? = some p → p.val ≤ info.end.val
  entry : EntryLabeled code info.info_idx.val labels
  /-- Every block starts at or after the function's leading label. -/
  starts_low : ∀ (k : Nat) (p : Usize), starts.val[k]? = some p → info.start.val ≤ p.val

/-- The opcode at a code position. -/
def opAt (code : alloc.vec.Vec beam.BeamInstr) (p : Nat) : Option U16 := (code.val[p]?).map (·.opcode)

private structure SplitInv (code : alloc.vec.Vec beam.BeamInstr) (info : ssa.program.FuncInfo) (width : Nat)
    (state : alloc.vec.Vec Usize × alloc.vec.Vec Usize × alloc.vec.Vec U32 × Usize) : Prop where
  low : info.start.val ≤ state.2.2.2.val
  high : state.2.2.2.val ≤ info.end.val
  same_length : state.1.val.length = state.2.1.val.length
  count : state.1.val.length + info.start.val ≤ state.2.2.2.val
  started : info.start.val < state.2.2.2.val → 1 ≤ state.1.val.length
  after_info : ∀ (k : Nat) (p : Usize), 1 ≤ k → state.1.val[k]? = some p → info.info_idx.val < p.val
  ends_inside : ∀ (k : Nat) (p : Usize), state.2.1.val[k]? = some p → p.val ≤ info.end.val
  width : state.2.2.1.val.length = width
  entry : info.info_idx.val + 1 < state.2.2.2.val → EntryLabeled code info.info_idx.val state.2.2.1
  starts_low : ∀ (k : Nat) (p : Usize), state.1.val[k]? = some p → info.start.val ≤ p.val

private theorem entry_set {code : alloc.vec.Vec beam.BeamInstr} {infoIdx : Nat} {labels : alloc.vec.Vec U32}
    (held : EntryLabeled code infoIdx labels) (i : Usize) {x : U32} (nonzero : x ≠ 0#u32) :
    EntryLabeled code infoIdx (labels.set i x) := by
  intro ins ba v atIns atArg read
  obtain ⟨old, found, oldNonzero⟩ := held ins ba v atIns atArg read
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set]
  split
  · rename_i same
    have inside := (List.getElem?_eq_some_iff.mp found).1
    exact ⟨x, by rw [ite_eq_left (by omega)], nonzero⟩
  · exact ⟨old, found, oldNonzero⟩

private theorem cast_nonzero {n : Usize} (pos : 1 ≤ n.val) (small : n.val < 2 ^ 32) :
    UScalar.cast .U32 n ≠ 0#u32 := by
  intro same
  have := congrArg UScalar.val same
  simp [UScalar.cast_val_eq] at this
  omega

/-- The boundaries `split_blocks` records for a function whose code starts
with a label, has no label up to `func_info`, and an entry label right after. -/
theorem split_boundaries {self after : FnLift} {input : LiftInput}
    (empty : self.bstart.val = [] ∧ self.bend.val = [])
    (noLabel : ∀ p, self.fi.start.val < p → p ≤ self.fi.info_idx.val →
      opAt input.m.code p ≠ some beam.opcodes.OP_LABEL)
    (entryLabel : opAt input.m.code (self.fi.info_idx.val + 1) = some beam.opcodes.OP_LABEL)
    (order : self.fi.start.val < self.fi.info_idx.val ∧ self.fi.info_idx.val + 1 < self.fi.end.val)
    (fits : self.fi.end.val < 2 ^ 32)
    (run : FnLift.split_blocks self input = ok (.Ok (), after)) :
    after = { self with bstart := after.bstart, bend := after.bend, label_block := after.label_block } ∧
      after.label_block.val.length = self.label_block.val.length ∧
      Boundaries input.m.code self.fi after.bstart after.bend after.label_block := by
  unfold FnLift.split_blocks at run
  obtain ⟨⟨status, starts, ends, marks⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨statusOk, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  subst statusOk
  unfold FnLift.split_blocks_loop at loopRun
  let Goal (o : core.result.Result Unit CompileError × alloc.vec.Vec Usize × alloc.vec.Vec Usize ×
      alloc.vec.Vec U32) : Prop :=
    o.1 = .Ok () → o.2.2.2.val.length = self.label_block.val.length ∧
      Boundaries input.m.code self.fi o.2.1 o.2.2.1 o.2.2.2
  have result := BeamcProofs.Opt.Escape.loop_success _ (SplitInv input.m.code self.fi self.label_block.val.length) Goal
    ?step ?finish _ _ ?initial loopRun
  · obtain ⟨width, bounds⟩ := result rfl
    exact ⟨rfl, width, bounds⟩
  case initial =>
    constructor
    all_goals dsimp only
    · exact le_refl _
    · omega
    · simp [empty]
    · simp [empty]
    · intro h; exact absurd h (lt_irrefl _)
    · intro k p _ found; simp [empty] at found
    · intro k p found; simp [empty] at found
    · intro h; omega
    · intro k p found; simp [empty] at found
  case step =>
    rintro ⟨cur, ends', labels', i⟩ next held step
    obtain ⟨low, high, sameLength, count, started, afterInfo, endsInside, width, entry, startsLow⟩ := held
    simp only at low high sameLength count started afterInfo endsInside width entry startsLow
    simp only [FnLift.split_blocks_loop.body] at step
    split at step
    · rename_i inside
      have insideVal : i.val < self.fi.end.val := by scalar_tac
      obtain ⟨bi, biAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨biInside, biEq⟩ := vidx_ok _ _ _ biAt
      have opHere : opAt input.m.code i.val = some bi.opcode := by
        simp [opAt, List.getElem?_eq_getElem biInside, biEq]
      split at step
      · rename_i isLabel
        obtain ⟨ba, baAt, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨v, vRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨lab, labRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, back⟩, backRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨labInside, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ backRun
        obtain ⟨number, numberRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨empty?, emptyRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ends'', labels''⟩, pairRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨starts', pushStart, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨ends''', pushEnd, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        simp only [lift] at labRun numberRun
        obtain rfl := Result.ok_injective labRun
        obtain rfl := Result.ok_injective numberRun
        simp only [alloc.vec.Vec.is_empty] at emptyRun
        obtain rfl := Result.ok_injective emptyRun
        have nextIndex := add1_ok _ _ advance
        have startsEq := push_ok _ _ _ pushStart
        have endsEq := push_ok _ _ _ pushEnd
        -- the label written for this block
        have labelsShape : labels'' = labels'.set (UScalar.cast .Usize v) (UScalar.cast .U32 (alloc.vec.Vec.len cur)) ∧
            ends''.val.length = ends'.val.length ∧
            (∀ (k : Nat) (p : Usize), ends''.val[k]? = some p → p.val ≤ self.fi.end.val) := by
          split at pairRun
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective pairRun)
            exact ⟨rfl, rfl, endsInside⟩
          · obtain ⟨last, lastRun, pairRun⟩ := (bind_eq_ok _ _ _).mp pairRun
            obtain ⟨⟨_, back1⟩, back1Run, pairRun⟩ := (bind_eq_ok _ _ _).mp pairRun
            obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ back1Run
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective pairRun)
            refine ⟨rfl, by simp [alloc.vec.Vec.set_val_eq], fun k p found => ?_⟩
            rw [alloc.vec.Vec.set_val_eq, List.getElem?_set] at found
            split at found
            · obtain rfl := Option.some.inj found
              omega
            · exact endsInside k p found
        obtain ⟨rfl, endsLength, endsInside'⟩ := labelsShape
        have curLen : (alloc.vec.Vec.len cur).val = cur.val.length := by simp
        -- a label after the start opens a block other than block 0
        have nonzero : self.fi.start.val < i.val → UScalar.cast .U32 (alloc.vec.Vec.len cur) ≠ 0#u32 := by
          intro later
          refine cast_nonzero ?_ ?_
          · rw [curLen]; exact started later
          · rw [curLen]; omega
        refine ⟨?_, ?_, ?_, ?_, fun _ => ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; omega
        · dsimp only; omega
        · simp [startsEq, endsEq, endsLength, sameLength]
        · simp [startsEq]; omega
        · simp [startsEq]
        · intro k p pos found
          rw [startsEq] at found
          obtain ⟨hk, hp⟩ := List.getElem?_eq_some_iff.mp found
          by_cases before : k < cur.val.length
          · rw [List.getElem_append_left before] at hp
            exact afterInfo k p pos (by rw [← hp]; exact List.getElem?_eq_getElem before)
          · rw [List.getElem_append_right (by omega)] at hp
            simp at hp
            obtain rfl := hp
            have kEq : k = cur.val.length := by simp at hk; omega
            have later : self.fi.start.val < i.val := by omega
            by_contra notAfter
            exact noLabel i.val later (by omega) (by rw [opHere, isLabel])
        · intro k p found
          rw [endsEq] at found
          obtain ⟨hk, hp⟩ := List.getElem?_eq_some_iff.mp found
          by_cases before : k < ends''.val.length
          · rw [List.getElem_append_left before] at hp
            exact endsInside' k p (by rw [← hp]; exact List.getElem?_eq_getElem before)
          · rw [List.getElem_append_right (by omega)] at hp
            simp at hp
            obtain rfl := hp
            exact le_refl _
        · simp [alloc.vec.Vec.set_val_eq, width]
        · intro passed
          rw [nextIndex] at passed
          by_cases here : i.val = self.fi.info_idx.val + 1
          · intro ins ba' v' atIns atArg read
            have later : self.fi.start.val < i.val := by omega
            rw [← here, List.getElem?_eq_getElem biInside] at atIns
            have insEq : ins = bi := by rw [biEq]; exact (Option.some.inj atIns).symm
            subst insEq
            obtain ⟨baInside, baEq⟩ := vidx_ok _ _ _ baAt
            have baAt' : ins.args.val[0]? = some ba := by
              rw [baEq]; exact List.getElem?_eq_getElem baInside
            obtain rfl : ba' = ba := Option.some.inj (atArg.symm.trans baAt')
            obtain rfl : v' = v := Result.ok_injective (read.symm.trans vRun)
            refine ⟨_, ?_, nonzero later⟩
            rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self labInside]
          · exact entry_set (entry (by omega)) _ (nonzero (by omega))
        · intro k p found
          rw [startsEq] at found
          obtain ⟨hk, hp⟩ := List.getElem?_eq_some_iff.mp found
          by_cases before : k < cur.val.length
          · rw [List.getElem_append_left before] at hp
            exact startsLow k p (by rw [← hp]; exact List.getElem?_eq_getElem before)
          · rw [List.getElem_append_right (by omega)] at hp
            simp at hp
            obtain rfl := hp
            exact low
      · rename_i notLabel
        obtain ⟨empty?, emptyRun, step⟩ := (bind_eq_ok _ _ _).mp step
        simp only [alloc.vec.Vec.is_empty] at emptyRun
        obtain rfl := Result.ok_injective emptyRun
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        · rename_i nonEmpty
          obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
          have nextIndex := add1_ok _ _ advance
          have curPos : 1 ≤ cur.val.length := by
            rcases Nat.eq_zero_or_pos cur.val.length with zero | pos
            · exact absurd (by simp [alloc.vec.Vec.length, zero]) nonEmpty
            · exact pos
          refine ⟨?_, ?_, sameLength, ?_, fun _ => curPos, afterInfo, endsInside, width, ?_, startsLow⟩
          · dsimp only; omega
          · dsimp only; omega
          · dsimp only; omega
          dsimp only
          intro passed
          rw [nextIndex] at passed
          refine entry (lt_of_le_of_ne (by omega) fun same => ?_)
          rw [← same] at opHere
          exact notLabel (Option.some.inj (opHere.symm.trans entryLabel))
    · cases Result.ok_injective step
  case finish =>
    rintro ⟨cur, ends', labels', i⟩ out held step
    obtain ⟨low, high, sameLength, count, started, afterInfo, endsInside, width, entry, startsLow⟩ := held
    simp only at low high sameLength count started afterInfo endsInside width entry startsLow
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
      have atEnd : i.val = self.fi.end.val := by
        have : self.fi.end.val ≤ i.val := by scalar_tac
        omega
      intro _
      refine ⟨width, ⟨sameLength, ?_, afterInfo, endsInside, entry (by omega), startsLow⟩⟩
      dsimp only
      omega

end BeamcProofs.Sim.BeamToSsa.LiftF0Split
