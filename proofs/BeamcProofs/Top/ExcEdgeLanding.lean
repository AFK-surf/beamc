import BeamcProofs.Top.LiftEdgeLabelLanding
import BeamcProofs.Sim.BeamToSsa.LiftHandlerOrigin
import BeamcProofs.Sim.BeamToSsa.LiftExcEdgeLanding
import BeamcProofs.Sim.BeamToSsa.LiftClosedRows
import BeamcProofs.Frontend.FragmentCheck
import BeamcProofs.Top.LiftTrampolineLanding
import BeamcProofs.Sim.BeamToSsa.LiftFuncRows
import BeamcProofs.Top.LiftHopF0ExportEntry

/-!
# EXC-EDGE-LANDING (LV 12-14)

At a lifted site, a production exception edge (`exc_edge` under the site's handler stack, the edge
of a call or of a BIF with fail label 0) names a compacted row that `LiftSsaExt.exceptionTarget`
reads as a handler of the kind of the source frame's active handler:
* a catch handler: `exc_edge`'s own row starts with `CatchValue`;
* a try handler: `exc_edge`'s trampoline jumps to the handler label's block, which starts with
  `GetException` (`try_case`): every handler-stack row was pushed by a `try` / `catch` of the module
  (`LiftHandlerOrigin`), and the fragment check puts `try_case` right after a `try`'s label
  (`Fragment.HandlerHeads`).
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Ssa (bind_eq_ok)
open Spec FullMachine

variable {core : ssa.SsaProgram} [ProgOf core]

/-- **A row created after the schedule start, which the cursor has left, is final.** -/
theorem fresh_row_final {core : ssa.SsaProgram} [ProgOf core] {f : ssa.SsaFunction} (lifted : LinkedLift core f)
    {block index : Usize} {exc after : FnLift} {raw : U32}
    (grown : LiftEmissionGrowth.Grows exc after) (emission : lifted.emitsIn block index after)
    (away : exc.cur ≠ some raw) (inside : raw.val < exc.blocks.val.length)
    (newer : lifted.start.blocks.val.length ≤ raw.val)
    (fits : lifted.emitted.blocks.val.length < 2 ^ 32) :
    lifted.emitted.blocks.val[raw.val]? = exc.blocks.val[raw.val]? := by
  have frame := lifted.emitsIn_frame emission
  obtain ⟨next, blockIn, blockOut, start, finish, path, run, _, suffix, started, before, remaining, last⟩ :=
    emission
  have rest := (LiftEmissionGrowth.emission_steps_grow remaining).trans (LiftEmissionGrowth.block_finish_grows last)
  have toOut := grown.trans rest
  have tail := (LiftEmissionGrowth.function_steps_grow suffix).2.2.length_le
  dsimp only at tail
  obtain ⟨away', kept⟩ : blockOut.cur ≠ some raw ∧
      blockOut.blocks.val[raw.val]? = exc.blocks.val[raw.val]? := by
    rcases toOut.frozen with full | frozen
    · omega
    · exact frozen raw inside away
  have outInside : raw.val < blockOut.blocks.val.length := by
    have := toOut.rows.length_le
    try dsimp only at this
    omega
  have outNumbers : blockOut.ssa_of = lifted.start.ssa_of := rest.numbers.trans frame.2.1
  have scheduled := (LiftEmissionGrowth.function_steps_grow lifted.schedule).2.2.length_le
  dsimp only at scheduled
  obtain ⟨range, _⟩ := lifted.startNumbers (by omega)
  refine ((LiftClosedRows.function_steps_freeze suffix (c := raw) away' outInside ?_ fits).2).trans kept
  intro b id _ found present same
  subst same
  try dsimp only at found
  rw [outNumbers] at found
  have := range id (List.mem_of_getElem? found) present
  omega

/-- The landing a compactor header leaves: runtime checks dropped, the rest kept. -/
theorem after_header (header : Bool) (rest : List ssa.SsaInstr)
    (plain : ∀ ins ∈ rest.head?, CoreToFullSsa.isRuntimeCheck ins = false) :
    CoreToFullSsa.afterReductionHeader (LiftCompaction.headerInstructions header rest) = rest := by
  unfold CoreToFullSsa.afterReductionHeader
  cases header
  · cases rest with
    | nil => rfl
    | cons ins tail =>
      have := plain ins rfl
      simp only [LiftCompaction.headerInstructions, Bool.false_eq_true, ite_false]
      rw [List.dropWhile_cons, this]
      simp
  · cases rest with
    | nil => simp [LiftCompaction.headerInstructions, List.dropWhile]
    | cons ins tail =>
      have := plain ins rfl
      cases ins <;> simp_all [LiftCompaction.headerInstructions, List.dropWhile_cons]

/-- The active source handler is the row on top of the lifter's handler stack, under any handler
relation (`FrameHandlersAgree`). -/
theorem top_handler_of {ctx : Frontend.Context} {st : FnLift} {s t : Frame}
    (agree : FrameHandlersAgree ctx st s t)
    {handler : Handler} {outer : List Handler} (active : s.handlers = handler :: outer)
    (uncaught : s.caught = none) {y lab : U32} {isCatch : Bool}
    (top : st.hstack.val.getLast? = some (y, lab, isCatch)) :
    HandlerRow ctx handler (y, lab, isCatch) := by
  have paired : List.Forall₂ (HandlerRow ctx) s.handlers st.hstack.val.reverse := by
    simpa [uncaught] using agree.1
  have topRev : st.hstack.val.reverse.head? = some (y, lab, isCatch) := by simpa using top
  rw [active] at paired
  cases rows : st.hstack.val.reverse with
  | nil => rw [rows] at topRev; cases topRev
  | cons row rest =>
    rw [rows] at paired topRev
    obtain rfl := Option.some.inj topRev
    exact (List.forall₂_cons.mp paired).1

/-- The active source handler is the row on top of the placement's handler stack. -/
theorem FramePlacement.top_handler {s t : Frame} (site : FramePlacement core s t)
    {handler : Handler} {outer : List Handler} (active : s.handlers = handler :: outer)
    (uncaught : s.caught = none) {y lab : U32} {isCatch : Bool}
    (top : site.state.hstack.val.getLast? = some (y, lab, isCatch)) :
    HandlerRow site.context handler (y, lab, isCatch) :=
  top_handler_of site.handlers active uncaught top

/-- Every row of a placement's handler stack was pushed by a `try` / `catch` of the module. -/
theorem FramePlacement.stack_pushed {s t : Frame} (site : FramePlacement core s t) :
    LiftHandlerOrigin.RowsOk (LiftHandlerOrigin.PushedRow site.lifted.input.m) site.state.hstack := by
  obtain ⟨st0, recorded⟩ := BeamcProofs.Top.LiftHopGeneric.placementEntered core site
  have tables := (LiftEdgeProduction.site_tables site.lifted site.emission)
  have entries : site.state.entry_state = site.lifted.start.entry_state := congrArg (fun x => x.2.2.2.2.2.1) tables
  refine LiftHandlerOrigin.LinkedLift.emitsIn_hstack_pushed site.lifted site.emission ?_ (st0 := st0) ?_
  · rw [site.active]; exact Option.some_ne_none _
  · unfold LiftHandlerAnalysis.Recorded at recorded
    rw [← entries]
    exact recorded

/-- A retained emitted row in the placement's compacted function. -/
theorem FramePlacement.compacted_row {s t : Frame} (site : FramePlacement core s t) {raw : Nat}
    {row : ssa.SsaBlock} (rowAt : site.lifted.emitted.blocks.val[raw]? = some row)
    (reached : LiftReachability.Reachable site.lifted.emitted.blocks raw) :
    ∃ (ids : alloc.vec.Vec U32) (dense : U32) (moved final : ssa.SsaBlock) (header : Bool),
      ids.val[raw]? = some dense ∧ dense.val = LiftNumbering.reachableRank site.visited.val raw ∧
      site.fn.blocks.val[dense.val]? = some final ∧
      final.instrs.val = LiftCompaction.headerInstructions header moved.instrs.val ∧
      final.term = moved.term ∧
      ssa.verify.remap_term row.term (alloc.vec.Vec.deref ids) = ok moved.term ∧
      moved.instrs.val.length = row.instrs.val.length ∧
      (∀ (i : Nat) ins, row.instrs.val[i]? = some ins →
        ∃ updated, moved.instrs.val[i]? = some updated ∧
          LiftEdges.RemappedInstruction (alloc.vec.Vec.deref ids) ins updated) ∧
      (∀ (j : Nat) (r : ssa.SsaBlock), site.lifted.emitted.blocks.val[j]? = some r →
        LiftReachability.Reachable site.lifted.emitted.blocks j →
        ∃ (d : U32) (moved' final' : ssa.SsaBlock) (header' : Bool), ids.val[j]? = some d ∧
          d.val = LiftNumbering.reachableRank site.visited.val j ∧
          site.fn.blocks.val[d.val]? = some final' ∧
          final'.instrs.val = LiftCompaction.headerInstructions header' moved'.instrs.val ∧
          moved'.instrs.val.length = r.instrs.val.length ∧
          (∀ (i : Nat) ins, r.instrs.val[i]? = some ins →
            ∃ updated, moved'.instrs.val[i]? = some updated ∧
              LiftEdges.RemappedInstruction (alloc.vec.Vec.deref ids) ins updated)) := by
  have fits := site.lifted.rows
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  have rankEq : ∀ j, j ≤ site.lifted.emitted.blocks.val.length →
      LiftNumbering.reachableRank visited.val j = LiftNumbering.reachableRank site.visited.val j := by
    intro j hj
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  have each : ∀ (j : Nat) (r : ssa.SsaBlock), site.lifted.emitted.blocks.val[j]? = some r →
      LiftReachability.Reachable site.lifted.emitted.blocks j →
      ∃ (d : U32) (moved' final' : ssa.SsaBlock) (header' : Bool), ids.val[j]? = some d ∧
        d.val = LiftNumbering.reachableRank site.visited.val j ∧
        site.fn.blocks.val[d.val]? = some final' ∧
        final'.instrs.val = LiftCompaction.headerInstructions header' moved'.instrs.val ∧
        final'.term = moved'.term ∧
        ssa.verify.remap_term r.term (alloc.vec.Vec.deref ids) = ok moved'.term ∧
        moved'.instrs.val.length = r.instrs.val.length ∧
        (∀ (i : Nat) ins, r.instrs.val[i]? = some ins →
          ∃ updated, moved'.instrs.val[i]? = some updated ∧
            LiftEdges.RemappedInstruction (alloc.vec.Vec.deref ids) ins updated) := by
    intro j r rAt reachedJ
    obtain ⟨d, moved', final', header', idsAt, rank, remapped, finalAt, _, _, finalTerm, finalInstrs⟩ :=
      retained j r rAt reachedJ
    obtain ⟨mw, same⟩ := LiftEdges.remap_instructions remapped.2.2.1
    have inside := (List.getElem?_eq_some_iff.mp rAt).1
    exact ⟨d, moved', final', header', idsAt, by rw [rank, rankEq j (by omega)], finalAt, finalInstrs,
      finalTerm, remapped.2.2.2, mw, same⟩
  obtain ⟨dense, moved, final, header, idsAt, rank, finalAt, finalInstrs, finalTerm, termRun, mw, same⟩ :=
    each raw row rowAt reached
  refine ⟨ids, dense, moved, final, header, idsAt, rank, finalAt, finalInstrs, finalTerm, termRun, mw, same, ?_⟩
  · intro j r rAt reachedJ
    obtain ⟨d, moved', final', header', idsAt', rank', finalAt', finalInstrs', _, _, mw', same'⟩ :=
      each j r rAt reachedJ
    exact ⟨d, moved', final', header', idsAt', rank', finalAt', finalInstrs', mw', same'⟩

theorem plain_prim {d : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {a : alloc.vec.Vec ssa.ValId} :
    CoreToFullSsa.isRuntimeCheck (.Prim d op a none) = false := rfl

/-- A remapped instruction with no edge is unchanged. -/
theorem remapped_plain {ids : Slice U32} {d : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp}
    {a : alloc.vec.Vec ssa.ValId} {u : ssa.SsaInstr}
    (op' : LiftEdges.RemappedInstruction ids (.Prim d op a none) u) : u = .Prim d op a none := by
  rcases op'.1 with ⟨_, eq⟩ | ⟨old, new, edge, _, _⟩
  · exact eq
  · rw [CoreToFullSsa.rawFailure_eq] at edge
    simp [CoreToFullSsa.rawFailure] at edge

/-- **A catch edge's row is a catch handler** in the compacted function. -/
theorem FramePlacement.catch_target {s t : Frame} (site : FramePlacement core s t) {raw : Nat}
    {row : ssa.SsaBlock} (rowAt : site.lifted.emitted.blocks.val[raw]? = some row)
    (reached : LiftReachability.Reachable site.lifted.emitted.blocks raw) {d : alloc.vec.Vec ssa.ValId}
    (instrs : row.instrs.val = [.Prim d .CatchValue (alloc.vec.Vec.new ssa.ValId) none]) :
    ∃ dense : U32, dense.val = LiftNumbering.reachableRank site.visited.val raw ∧
      LiftSsaExt.exceptionTarget site.fn site.base dense =
        some ⟨CoreToFullSsa.blockPc site.fn site.base dense.val, .catchHandler⟩ := by
  obtain ⟨ids, dense, moved, final, header, _, rank, finalAt, finalInstrs, _, _, mw, same, _⟩ :=
    site.compacted_row rowAt reached
  obtain ⟨u, uAt, op⟩ := same 0 _ (by rw [instrs]; rfl)
  have uEq := remapped_plain op
  subst uEq
  obtain ⟨x, hx⟩ : ∃ x, moved.instrs.val = [x] := List.length_eq_one_iff.mp (by rw [mw, instrs]; rfl)
  rw [hx] at uAt
  obtain rfl := Option.some.inj uAt
  refine ⟨dense, rank, LiftSsaExt.catch_trampoline_target finalAt (dsts := d) (rest := []) ?_⟩
  rw [finalInstrs, hx]
  exact after_header header _ (fun ins mem => by simp at mem; subst mem; rfl)

/-- **A try edge's trampoline is a try handler** in the compacted function, when its landing row
starts with `GetException`. -/
theorem FramePlacement.try_target {s t : Frame} (site : FramePlacement core s t) {raw : Nat}
    {row : ssa.SsaBlock} (rowAt : site.lifted.emitted.blocks.val[raw]? = some row)
    (reached : LiftReachability.Reachable site.lifted.emitted.blocks raw)
    (empty : row.instrs.val = []) {dst : U32} {args : alloc.vec.Vec ssa.ValId}
    (term : row.term = .Jump dst args) {land : ssa.SsaBlock}
    (landAt : site.lifted.emitted.blocks.val[dst.val]? = some land) {d : alloc.vec.Vec ssa.ValId}
    {rest : List ssa.SsaInstr}
    (landInstrs : land.instrs.val = .Prim d .GetException (alloc.vec.Vec.new ssa.ValId) none :: rest) :
    ∃ dense : U32, dense.val = LiftNumbering.reachableRank site.visited.val raw ∧
      LiftSsaExt.exceptionTarget site.fn site.base dense =
        some ⟨CoreToFullSsa.blockPc site.fn site.base dense.val, .tryHandler⟩ := by
  have landReached : LiftReachability.Reachable site.lifted.emitted.blocks dst.val :=
    .edge reached (jump_successor rowAt term (by rw [empty]; simp; scalar_tac))
  obtain ⟨ids, dense, moved, final, header, _, rank, finalAt, finalInstrs, finalTerm, termRun, mw, _, others⟩ :=
    site.compacted_row rowAt reached
  rw [term] at termRun
  obtain ⟨new, newAt, movedTerm⟩ := LiftEdges.remap_jump termRun
  obtain ⟨d', moved', final', header', idsAt', _, finalAt', finalInstrs', mw', same'⟩ := others _ _ landAt landReached
  rw [BeamcProofs.Ssa.deref_val, idsAt'] at newAt
  obtain rfl := Option.some.inj newAt
  obtain ⟨u, uAt, op⟩ := same' 0 _ (by rw [landInstrs]; rfl)
  have uEq := remapped_plain op
  subst uEq
  obtain ⟨tail, hTail⟩ : ∃ tail, moved'.instrs.val = .Prim d .GetException (alloc.vec.Vec.new ssa.ValId) none :: tail := by
    cases hm : moved'.instrs.val with
    | nil => rw [hm] at uAt; cases uAt
    | cons x tail => rw [hm] at uAt; exact ⟨tail, by rw [Option.some.inj uAt]⟩
  have movedEmpty : moved.instrs.val = [] := List.eq_nil_of_length_eq_zero (by rw [mw, empty]; rfl)
  refine ⟨dense, rank, LiftSsaExt.try_trampoline_target finalAt (dsts := d) (rest := tail) ?_ (by rw [finalTerm, movedTerm]) finalAt' ?_⟩
  · rw [finalInstrs, movedEmpty]
    exact after_header header [] (fun ins mem => by simp at mem)
  · rw [finalInstrs', hTail]
    exact after_header header' _ (fun ins mem => by simp at mem; subst mem; rfl)

/-- **A linked lift's function ends at a label or `int_code_end`**: `ready` is prepared from the
row `lift_prepare` built (`LinkedLift.preparedRow`), whose end passed `check_function_end`
(`LiftFuncRows.prepared_function_end`), when `ProgOf.prog core` names a program whose module count
fits `u32`. -/
theorem LinkedLift.fi_end {f : ssa.SsaFunction} (lifted : LinkedLift core f) {src : ProgSource}
    (named : ProgOf.prog core = some src) (few : src.beam.modules.val.length ≤ 2 ^ 32) :
    ∀ ins, lifted.input.m.code.val[lifted.ready.fi.end.val]? = some ins →
      ins.opcode = beamc_core.beam.opcodes.OP_LABEL ∨
        ins.opcode = beamc_core.beam.opcodes.OP_INT_CODE_END := by
  intro ins insAt
  obtain ⟨info, prepared, origin⟩ := lifted.preparedRow
  obtain ⟨plan, prepareRun, mem, moduleAt, _⟩ := origin src named
  obtain ⟨_, _, _, _, _, _, _, _, _, readyFi, _⟩ := LiftF0Split.prepared_frame prepared
  obtain ⟨found, foundAt, ending⟩ := LiftFuncRows.prepared_function_end prepareRun few mem moduleAt
  rw [readyFi, foundAt] at insAt
  obtain rfl := Option.some.inj insAt
  exact ending

end BeamcProofs.Sim.BeamToSsa.LiftMixed

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Split

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

/-- Every block of the split is nonempty, and the last one ends at the function's end. -/
def Spans (fiEnd : Nat) (starts ends : alloc.vec.Vec Usize) : Prop :=
  starts.val.length = ends.val.length ∧
  (∀ (k : Nat) (p e : Usize), starts.val[k]? = some p → ends.val[k]? = some e → p.val < e.val) ∧
  (0 < ends.val.length → ∀ e : Usize, ends.val[ends.val.length - 1]? = some e → e.val = fiEnd)

theorem split_spans {self after : FnLift} {input : LiftInput} (empty : self.bend.val = [])
    (emptyStarts : self.bstart.val = [])
    (run : FnLift.split_blocks self input = ok (.Ok (), after)) :
    Spans self.fi.end.val after.bstart after.bend := by
  unfold FnLift.split_blocks at run
  obtain ⟨⟨status, starts, ends, marks⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨statusOk, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  subst statusOk
  unfold FnLift.split_blocks_loop at loopRun
  let Inv (state : alloc.vec.Vec Usize × alloc.vec.Vec Usize × alloc.vec.Vec U32 × Usize) : Prop :=
    Spans self.fi.end.val state.1 state.2.1 ∧
      (∀ (k : Nat) (p : Usize), state.1.val[k]? = some p → p.val < state.2.2.2.val)
  let Goal (o : core.result.Result Unit beamc_core.CompileError × alloc.vec.Vec Usize × alloc.vec.Vec Usize ×
      alloc.vec.Vec U32) : Prop :=
    o.1 = .Ok () → Spans self.fi.end.val o.2.1 o.2.2.1
  have result := BeamcProofs.Opt.Escape.loop_success _ Inv Goal ?step ?finish _ _ ?initial loopRun
  · exact result rfl
  case initial =>
    refine ⟨⟨by simp [empty, emptyStarts], fun k p e found => by simp [emptyStarts] at found,
      fun pos => by simp [empty] at pos⟩, fun k p found => by simp [emptyStarts] at found⟩
  case step =>
    rintro ⟨cur, ends1, labels1, i⟩ next ⟨⟨sameLen, span, lastEnd⟩, below⟩ step
    change cur.val.length = ends1.val.length at sameLen
    simp only [FnLift.split_blocks_loop.body] at step
    split at step
    · rename_i inRange
      obtain ⟨bi, biAt, step⟩ := (bind_eq_ok _ _ _).mp step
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
        simp only [alloc.vec.Vec.is_empty] at emptyRun
        obtain rfl := Result.ok_injective emptyRun
        have endsEq := BeamcProofs.Ssa.push_ok _ _ _ pushEnd
        have startsEq := BeamcProofs.Ssa.push_ok _ _ _ pushStart
        have iNext := BeamcProofs.Ssa.add1_ok _ _ advance
        have iLt : i.val < self.fi.end.val := inRange
        have mid : ends2.val.length = ends1.val.length ∧
            (∀ k, k + 1 < ends1.val.length → ends2.val[k]? = ends1.val[k]?) ∧
            (0 < ends1.val.length → ends2.val[ends1.val.length - 1]? = some i) := by
          split at pairRun
          · rename_i isEmpty
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective pairRun)
            have curEmpty : cur.val.length = 0 := by simpa [alloc.vec.Vec.length] using isEmpty
            exact ⟨rfl, fun k _ => rfl, fun pos => by omega⟩
          · obtain ⟨last, lastRun, pairRun⟩ := (bind_eq_ok _ _ _).mp pairRun
            obtain ⟨⟨_, back1⟩, back1Run, pairRun⟩ := (bind_eq_ok _ _ _).mp pairRun
            obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ back1Run
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective pairRun)
            have lastVal : last.val = ends1.val.length - 1 := by
              have := UScalar.sub_equiv (alloc.vec.Vec.len ends1) 1#usize
              rw [lastRun] at this
              simp [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
              omega
            refine ⟨by simp [alloc.vec.Vec.set_val_eq], fun k lt => ?_, fun pos => ?_⟩
            · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set]
              split
              · exfalso; rename_i h; omega
              · rfl
            · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set, if_pos (by omega)]
              simp
              omega
        obtain ⟨midLength, midKept, midLast⟩ := mid
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · change starts3.val.length = ends3.val.length
          rw [startsEq, endsEq]; simp; omega
        · intro k p e foundP foundE
          change starts3.val[k]? = some p at foundP
          change ends3.val[k]? = some e at foundE
          rw [startsEq] at foundP
          rw [endsEq] at foundE
          by_cases old : k < cur.val.length
          · rw [List.getElem?_append_left old] at foundP
            rw [List.getElem?_append_left (by omega)] at foundE
            by_cases notLast : k + 1 < cur.val.length
            · rw [midKept k (by omega)] at foundE
              exact span k p e foundP foundE
            · have kLast : k = ends1.val.length - 1 := by omega
              rw [kLast, midLast (by omega)] at foundE
              obtain rfl := Option.some.inj foundE
              exact below k p foundP
          · have kEq : k = cur.val.length := by
              have := (List.getElem?_eq_some_iff.mp foundP).1
              simp at this; omega
            subst kEq
            rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at foundP
            rw [List.getElem?_append_right (by omega), show cur.val.length - ends2.val.length = 0 by omega] at foundE
            obtain rfl := Option.some.inj foundP
            obtain rfl := Option.some.inj foundE
            exact iLt
        · intro _ e found
          change ends3.val[ends3.val.length - 1]? = some e at found
          rw [endsEq] at found
          simp at found
          rw [← found]
        · intro k p found
          change starts3.val[k]? = some p at found
          change p.val < i'.val
          rw [startsEq] at found
          rw [iNext]
          by_cases old : k < cur.val.length
          · rw [List.getElem?_append_left old] at found
            have : p.val < i.val := below k p found
            omega
          · have kEq : k = cur.val.length := by
              have := (List.getElem?_eq_some_iff.mp found).1
              simp at this; omega
            subst kEq
            rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at found
            obtain rfl := Option.some.inj found
            omega
      · obtain ⟨empty?, emptyRun, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        · obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
          have iNext := BeamcProofs.Ssa.add1_ok _ _ advance
          refine ⟨⟨sameLen, span, lastEnd⟩, fun k p found => ?_⟩
          have : p.val < i.val := below k p found
          change p.val < i'.val
          omega
    · cases Result.ok_injective step
  case finish =>
    rintro ⟨cur, ends1, labels1, i⟩ out ⟨spans, _⟩ step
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
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      intro _
      exact spans

end BeamcProofs.Sim.BeamToSsa.LiftF0Split

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

/-- **An open live cursor inside its block dispatches its instruction** and moves on. -/
theorem LinkedLift.emitsIn_dispatch_next {core : ssa.SsaProgram} [ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {block index : Usize} {state : FnLift} {current : U32} {stop : Usize}
    (emission : lifted.emitsIn block index state)
    (active : state.cur = some current) (stopAt : state.bend.val[block.val]? = some stop)
    (within : index < stop) :
    ∃ (skip : Usize) (after : FnLift) (nextIndex : Usize),
      FnLift.lift_instr state lifted.input index block = ok (.Ok skip, after) ∧
      nextIndex.val = index.val + 1 + skip.val ∧ lifted.emitsIn block nextIndex after := by
  obtain ⟨skip, after, dispatch⟩ := lifted.emitsIn_dispatch emission active stopAt within
  obtain ⟨nextIndex, width, nextEmission⟩ := lifted.emitsIn_successor emission active stopAt within dispatch
  exact ⟨skip, after, nextIndex, dispatch, width, nextEmission⟩

end BeamcProofs.Sim.BeamToSsa.LiftMixed

namespace BeamcProofs.Top.LiftHopGeneric

open BeamcProofs.Sim.BeamToSsa
open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted
open Spec FullMachine

private theorem cast_usize_lt' {w : U64} (h : w.val < 2 ^ 32) : (UScalar.cast .Usize w).val = w.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with bits | bits <;>
    simp only [UScalarTy.Usize_numBits_eq, bits] <;> omega

theorem block_of_label_nonzero {s : FnLift} {input : LiftInput} {label : U32} {«at» t : Usize}
    (run : FnLift.block_of_label s input label «at» = ok (.Ok t)) : label ≠ 0#u32 := by
  intro zero
  unfold FnLift.block_of_label at run
  rw [if_pos zero] at run
  obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run

theorem label_of_nonzero {a : beamc_core.beam.BeamArg} {l : U32} (run : BeamcCore.Lift.ssa.lift.label_of a = ok l)
    (nonzero : l ≠ 0#u32) : a = .Label l := by
  cases a <;> simp [BeamcCore.Lift.ssa.lift.label_of] at run <;> first | (subst run; exact absurd rfl nonzero) | (subst run; rfl)

theorem steps_same_index {input : LiftInput} {block : Usize} {start finish : FnLift × Usize}
    (steps : BeamcProofs.Sim.BeamToSsa.LiftCfgSim.EmissionSteps input block start finish) (same : finish.2.val = start.2.val) :
    finish = start := by
  have le : ∀ {f : FnLift × Usize}, BeamcProofs.Sim.BeamToSsa.LiftCfgSim.EmissionSteps input block start f → start.2.val ≤ f.2.val := by
    intro f st
    induction st with
    | refl => exact le_refl _
    | next _ _ _ width ih => rw [width]; omega
  cases steps with
  | refl => rfl
  | next prior _ _ width =>
    have := le prior
    omega

/-- **A placement's function ends at a label or `int_code_end`** (`LinkedLift.fi_end`): the
placement's program is `real`'s (`Setting.prog`), whose module count fits `u32` (`modules_fit`). -/
theorem FramePlacement.fi_end {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} (setting : Setting runtime core real lifted folded)
    {s t : Frame} (site : BeamcProofs.Sim.BeamToSsa.LiftMixed.FramePlacement core s t) :
    ∀ ins, site.lifted.input.m.code.val[site.lifted.ready.fi.end.val]? = some ins →
      ins.opcode = beamc_core.beam.opcodes.OP_LABEL ∨
        ins.opcode = beamc_core.beam.opcodes.OP_INT_CODE_END := by
  have fit := modules_fit real.projects
  rw [LiftProgram.prepared_program (deferOnLoad := false) real.prepares] at fit
  exact site.lifted.fi_end setting.prog fit

/-- **The block of a `try`'s handler label starts with `GetException`.** -/
theorem try_label_row {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {s t : Frame} (site : BeamcProofs.Sim.BeamToSsa.LiftMixed.FramePlacement core s t)
    {st : FnLift} {lab : U32} {idx b : Usize}
    (blockOk : FnLift.block_of_label st site.lifted.input lab idx = ok (.Ok b))
    (labels : st.label_block = site.state.label_block)
    (pushed : LiftHandlerOrigin.Pushed site.lifted.input.m lab false)
    {dst : U32} (numbered : site.state.ssa_of.val[b.val]? = some dst)
    (present : dst ≠ BeamcCore.Lift.ssa.program.NONE) :
    ∃ (land : ssa.SsaBlock) (d : alloc.vec.Vec ssa.ValId) (rest : List ssa.SsaInstr),
      site.lifted.emitted.blocks.val[dst.val]? = some land ∧
      land.instrs.val = .Prim d .GetException (alloc.vec.Vec.new ssa.ValId) none :: rest := by
  have fiEnd := FramePlacement.fi_end setting site
  have member := placement_module_mem setting site
  have width := site.bstart_width (codeFits _ member)
  have labNZ := block_of_label_nonzero blockOk
  obtain ⟨named0, _⟩ := LiftHandlerAnalysis.block_of_label_ok blockOk
  have named : LiftHandlerAnalysis.LabelBlock site.state lab b := by
    obtain ⟨n, at', valid, eq⟩ := named0
    exact ⟨n, by rw [← labels]; exact at', valid, eq⟩
  obtain ⟨p, labIns, ba, v, startAt, code, op, arg, uv, cast⟩ := site.label_start named width
  obtain ⟨bytes, d, decodedRun, hd⟩ := real.decoded _ member
  obtain ⟨dv, labelsOk, _⟩ := Frontend.decode_module_operands decodedRun
  obtain ⟨unsignedAll, _⟩ := Frontend.check_labels_defs labelsOk
  have codeEq : site.lifted.input.m.code = d.code := by rw [hd]; rfl
  have codeD : d.code.val[p.val]? = some labIns := by rw [← codeEq]; exact code
  obtain ⟨w, argW, _⟩ := unsignedAll _ _ codeD op
  rw [arg] at argW
  obtain rfl := Option.some.inj argW
  have vw : v = w := by
    simp only [BeamcCore.Lift.ssa.lift.uval] at uv
    exact (Result.ok_injective uv).symm
  subst vw
  have small : v.val < 2 ^ 32 := by scalar_tac
  have labEq : v.val = lab.val := by rw [← cast, cast_usize_lt' small]
  -- the `try` naming the label, and its head
  obtain ⟨j, tryIns, a, tryAt, tryOp, kind, aAt, labelOf⟩ := pushed
  have aEq := label_of_nonzero labelOf labNZ
  subst aEq
  have is104 : tryIns.opcode.val = 104 := by
    rcases tryOp with h | h
    · rw [h]; rfl
    · rw [h] at kind; simp at kind
  obtain ⟨i, atI⟩ := List.mem_iff_getElem?.mp member
  have heads := (real.inFragment i _ atI).handlerHeads
  obtain ⟨next, nextAt, nextOp⟩ := heads j p.val tryIns labIns lab v tryAt (.inl is104) aAt code
    (by rw [op]; with_unfolding_all rfl) arg labEq
  rw [is104] at nextOp
  simp only [if_true] at nextOp
  -- the block's span reaches past the label
  obtain ⟨info, prepared⟩ := site.lifted.prepared
  obtain ⟨labelsV, split, _, splitRun, _, _, sameStarts, sameEnds, _, sameFi, _⟩ :=
    LiftF0Split.prepared_frame prepared
  have tables := (LiftEdgeProduction.site_tables site.lifted site.emission).trans site.lifted.startTables
  have starts : site.state.bstart = site.lifted.ready.bstart := congrArg (fun x => x.2.2.1) tables
  have ends : site.state.bend = site.lifted.ready.bend := congrArg (fun x => x.2.2.2.1) tables
  have contig := LiftF0Split.split_contiguous
    (self := LiftFunction.initialState site.lifted.input info labelsV) rfl rfl splitRun
  have spans := LiftF0Split.split_spans
    (self := LiftFunction.initialState site.lifted.input info labelsV) rfl rfl splitRun
  have atLabels := LiftSplitLabels.split_labels (self := LiftFunction.initialState site.lifted.input info labelsV)
    rfl splitRun
  have startSplit : split.bstart.val[b.val]? = some p := by rw [← sameStarts, ← starts]; exact startAt
  have bInside := (List.getElem?_eq_some_iff.mp startSplit).1
  obtain ⟨stop, stopSplit⟩ : ∃ stop, split.bend.val[b.val]? = some stop :=
    ⟨_, List.getElem?_eq_getElem (by rw [← spans.1]; exact bInside)⟩
  have pBelow := spans.2.1 b.val p stop startSplit stopSplit
  have notLabel : ∀ q : Usize, q.val = p.val + 1 →
      ∀ ins, site.lifted.input.m.code.val[q.val]? = some ins →
        ins.opcode ≠ beamc_core.beam.opcodes.OP_LABEL ∧ ins.opcode ≠ beamc_core.beam.opcodes.OP_INT_CODE_END := by
    intro q qv ins at'
    rw [qv, nextAt] at at'
    obtain rfl := Option.some.inj at'
    constructor <;> intro h <;> rw [h] at nextOp <;> simp [beamc_core.beam.opcodes.OP_LABEL,
      beamc_core.beam.opcodes.OP_INT_CODE_END] at nextOp
  have past : p.val + 1 < stop.val := by
    by_cases last : b.val + 1 < split.bstart.val.length
    · obtain ⟨q, qAt⟩ : ∃ q, split.bstart.val[b.val + 1]? = some q := ⟨_, List.getElem?_eq_getElem last⟩
      have qe := contig b.val q qAt
      rw [stopSplit] at qe
      obtain rfl := Option.some.inj qe
      obtain ⟨ins, insAt, insOp⟩ := atLabels _ (List.mem_of_getElem? qAt)
      by_contra hle
      have : stop.val = p.val + 1 := by omega
      exact (notLabel stop this ins insAt).1 insOp
    · have isLast : b.val = split.bend.val.length - 1 := by rw [← spans.1]; omega
      have fe := spans.2.2 (by rw [← spans.1]; omega) stop (by rw [← isLast]; exact stopSplit)
      by_contra hle
      have stopEq : stop.val = p.val + 1 := by omega
      have fiEq : (LiftFunction.initialState site.lifted.input info labelsV).fi = site.lifted.ready.fi := by
        rw [sameFi]; rfl
      rw [fiEq] at fe
      obtain ⟨ins, insAt⟩ : ∃ ins, site.lifted.input.m.code.val[stop.val]? = some ins := by
        rw [stopEq]; exact ⟨_, nextAt⟩
      rw [fe] at insAt
      rcases fiEnd ins insAt with h | h
      · exact (notLabel stop stopEq ins (by rw [← fe] at insAt; exact insAt)).1 h
      · exact (notLabel stop stopEq ins (by rw [← fe] at insAt; exact insAt)).2 h
  -- the block start and its first dispatch
  obtain ⟨destination, destRow⟩ := site.numbered_row numbered present
  have room : b.val < site.state.bstart.val.length := (List.getElem?_eq_some_iff.mp startAt).1
  obtain ⟨destState, label, index, before, destEmission, indexEq, labelAt, startsEq, numberedD, fresh, empty,
    _, _⟩ := site.next_block_start room numbered present destRow
  have labelEq : label = p := by
    rw [startsEq] at labelAt
    exact Option.some.inj (labelAt.symm.trans startAt)
  subst labelEq
  have cursor : destState.cur = some dst := by
    have em := destEmission
    obtain ⟨_, blockIn, _, start, _, _, _, _, _, started, before', _, _⟩ := em
    obtain ⟨number, label', _, _, numberAt, labelAt', startIndex, startShape, _⟩ :=
      LiftMixed.block_start_shape started
    have eq := steps_same_index before' (by
      change index.val = start.2.val
      rw [indexEq, startIndex]
      have frame := LiftEmissionEffects.emission_frame before'
      have startFrame := LiftEmissionEffects.block_start_frame started
      have bs : destState.bstart = blockIn.bstart := frame.starts.trans startFrame.starts
      rw [bs] at labelAt
      rw [labelAt'] at labelAt
      rw [Option.some.inj labelAt])
    have cur := congrArg (fun c => c.1.cur) eq
    simp only at cur
    rw [cur, startShape]
    have frame := LiftEmissionEffects.emission_frame before'
    have startFrame := LiftEmissionEffects.block_start_frame started
    have nums : destState.ssa_of = blockIn.ssa_of := frame.numbers.trans startFrame.numbers
    rw [nums, numberAt] at numberedD
    simp only at numberedD ⊢
    rw [Option.some.inj numberedD]
  have stopState : destState.bend.val[b.val]? = some stop := by
    have frame := site.lifted.emitsIn_frame destEmission
    have dt := (LiftEdgeProduction.site_tables site.lifted destEmission).trans site.lifted.startTables
    have e : destState.bend = site.lifted.ready.bend := congrArg (fun x => x.2.2.2.1) dt
    rw [e, sameEnds]; exact stopSplit
  have within : index < stop := by
    show index.val < stop.val
    rw [indexEq]; exact past
  obtain ⟨skip, after, _, dispatch, _, nextEmission⟩ :=
    site.lifted.emitsIn_dispatch_next destEmission cursor stopState within
  have atNext : site.lifted.input.m.code.val[index.val]? = some next := by rw [indexEq]; exact nextAt
  obtain ⟨row1, dsts, row1At, _, row1Instrs⟩ :=
    LiftExcEdge.try_case_row atNext (UScalar.eq_of_val_eq (by rw [nextOp]; rfl)) dispatch cursor fresh
  rw [empty, List.nil_append] at row1Instrs
  -- the row only grows afterwards
  obtain ⟨final, finalAt, _, grownPrefix⟩ := (site.lifted.emitsIn_retained nextEmission).1 _ _ row1At
  rw [row1Instrs] at grownPrefix
  obtain ⟨rest, restEq⟩ := grownPrefix
  exact ⟨final, dsts, rest, finalAt, restEq.symm⟩

end BeamcProofs.Top.LiftHopGeneric

namespace BeamcProofs.Top.LiftHopGeneric

open BeamcProofs.Sim.BeamToSsa
open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted
open Spec FullMachine

theorem exc_edge_rows {state exc : FnLift} {input : LiftInput} {index : Usize} {r}
    (run : FnLift.exc_edge state input index = ok (r, exc)) :
    state.blocks.val.length ≤ exc.blocks.val.length := by
  have wide : LiftEmissionGrowth.Names (2 ^ 32) (LiftEmissionGrowth.count state) state.regs.val := by
    intro _ id _
    have : id.val < 2 ^ 32 := by scalar_tac
    omega
  have start : LiftEmissionGrowth.Keeps (2 ^ 32) state state :=
    ⟨rfl, le_refl _, .refl _, ⟨wide, rfl⟩, rfl, rfl, LiftEmissionGrowth.frozen_refl state, List.prefix_rfl,
      List.prefix_rfl⟩
  obtain ⟨_, _, grownRows, _⟩ := (LiftEmissionGrowth.Worker.exc_edge state input index start _ run).1
  exact grownRows.length_le

/-- **EXC-EDGE-LANDING, any cursor row and handler relation.** As `exc_edge_landing`, for an
`exc_edge` run with the cursor on any existing row `current` and a source frame related to the
placement's handler stack by `agree` (a multi-piece instruction's later pieces). -/
theorem exc_edge_landing_at {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {s t : Frame} (site : BeamcProofs.Sim.BeamToSsa.LiftMixed.FramePlacement core s t)
    {state exc after : FnLift} {index blk idx : Usize} {raw : U32}
    (run : FnLift.exc_edge state site.lifted.input index = ok (.Ok (some raw), exc))
    (grownState : LiftEmissionGrowth.Grows site.state state)
    (hstack : state.hstack = site.state.hstack) (labels : state.label_block = site.state.label_block)
    {current : U32} (cur : state.cur = some current) (currentIn : current.val < state.blocks.val.length)
    (grown : LiftEmissionGrowth.Grows exc after) (emission : site.lifted.emitsIn blk idx after)
    (reached : LiftReachability.Reachable site.lifted.emitted.blocks raw.val)
    {src tgt : Frame} (agree : LiftMixed.FrameHandlersAgree site.context site.state src tgt)
    {handler : Handler} {outer : List Handler} (active : src.handlers = handler :: outer)
    (uncaught : src.caught = none) :
    ∃ (dense : U32) (target : LiftSsaExt.ExceptionTarget),
      dense.val = LiftNumbering.reachableRank site.visited.val raw.val ∧
      LiftSsaExt.exceptionTarget site.fn site.base dense = some target ∧ handler.kind = target.kind ∧
      ∃ r, site.lifted.emitted.blocks.val[raw.val]? = some r := by
  have rowsFit := site.lifted.rows
  have none32 : ssa.verify.NONE.val < 2 ^ 32 := by with_unfolding_all decide
  have excToEmitted := (grown.rows.trans (site.lifted.emitsIn_retained emission)).length_le
  have stateToExc := exc_edge_rows run
  have fits : state.blocks.val.length < 2 ^ 32 := by omega
  obtain ⟨y, lab, isCatch, b, dst, args, row, top, labelled, dstAt, present, rawEq, excCur, excOf, _,
    excBlocks, rowTerm, catchRow, tryRow⟩ := LiftExcEdge.exc_edge_row run fits
  -- the row is final
  have siteRows : site.lifted.start.blocks.val.length ≤ site.state.blocks.val.length := by
    obtain ⟨_, blockIn, _, start, _, path, _, _, _, started, walked, _, _⟩ := _root_.id site.emission
    have startRows := (LiftEmissionGrowth.block_start_fields started).2.2.1
    have walkRows := (LiftEmissionGrowth.emission_steps_grow walked).rows.length_le
    have pathRows := (LiftEmissionGrowth.function_steps_grow path).2.2.length_le
    dsimp only at pathRows walkRows
    rw [startRows] at walkRows
    try simp only at walkRows
    omega
  have stateRows := grownState.rows.length_le
  have away : exc.cur ≠ some raw := by
    rw [excCur, cur]
    intro h
    have e := congrArg UScalar.val (Option.some.inj h)
    omega
  have inside : raw.val < exc.blocks.val.length := by
    rw [excBlocks]; simp; omega
  have rowFinal : site.lifted.emitted.blocks.val[raw.val]? = some row := by
    rw [LiftMixed.fresh_row_final site.lifted grown emission away inside (by omega) (by omega), excBlocks]
    rw [List.getElem?_append_right (by omega), show raw.val - state.blocks.val.length = 0 by omega]
    rfl
  -- the active handler is the stack top
  have handlerRow := LiftMixed.top_handler_of agree active uncaught (y := y) (lab := lab) (isCatch := isCatch)
    (by rw [← hstack]; exact top)
  have kindEq := handlerRow.2.2
  cases isCatch with
  | true =>
    obtain ⟨d, instrs⟩ := catchRow rfl
    obtain ⟨dense, rank, target⟩ := site.catch_target rowFinal reached instrs
    exact ⟨dense, _, rank, target, by rw [kindEq]; rfl, row, rowFinal⟩
  | false =>
    have empty := tryRow rfl
    have pushedRows := site.stack_pushed
    have pushed : LiftHandlerOrigin.Pushed site.lifted.input.m lab false := by
      have mem : (y, lab, false) ∈ site.state.hstack.val := by
        rw [← hstack]; exact List.mem_of_getLast? top
      exact pushedRows _ mem
    have numbered : site.state.ssa_of.val[b.val]? = some dst := by rw [← grownState.numbers]; exact dstAt
    obtain ⟨land, d, rest, landAt, landInstrs⟩ :=
      try_label_row setting codeFits site labelled labels pushed numbered present
    obtain ⟨dense, rank, target⟩ := site.try_target rowFinal reached empty rowTerm landAt landInstrs
    exact ⟨dense, _, rank, target, by rw [kindEq]; rfl, row, rowFinal⟩

/-- **EXC-EDGE-LANDING.** At a placed site, an exception edge that `exc_edge` produced under the
site's handler stack (on a state grown from the site's, its cursor still the site's row, which the
rest of the dispatch grows into a live cursor) names a compacted row that `exceptionTarget` reads as
a handler of the kind of the source frame's active handler. -/
theorem exc_edge_landing {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {s t : Frame} (site : BeamcProofs.Sim.BeamToSsa.LiftMixed.FramePlacement core s t)
    {state exc after : FnLift} {index blk idx : Usize} {raw : U32}
    (run : FnLift.exc_edge state site.lifted.input index = ok (.Ok (some raw), exc))
    (grownState : LiftEmissionGrowth.Grows site.state state)
    (hstack : state.hstack = site.state.hstack) (labels : state.label_block = site.state.label_block)
    (cur : state.cur = some site.current)
    (grown : LiftEmissionGrowth.Grows exc after) (emission : site.lifted.emitsIn blk idx after)
    (reached : LiftReachability.Reachable site.lifted.emitted.blocks raw.val)
    {handler : Handler} {outer : List Handler} (active : s.handlers = handler :: outer)
    (uncaught : s.caught = none) :
    ∃ (dense : U32) (target : LiftSsaExt.ExceptionTarget),
      dense.val = LiftNumbering.reachableRank site.visited.val raw.val ∧
      LiftSsaExt.exceptionTarget site.fn site.base dense = some target ∧ handler.kind = target.kind ∧
      ∃ r, site.lifted.emitted.blocks.val[raw.val]? = some r := by
  have stateRows := grownState.rows.length_le
  have currentIn : site.current.val < state.blocks.val.length := by
    have := (List.getElem?_eq_some_iff.mp site.prefixAt).1
    omega
  exact exc_edge_landing_at setting codeFits site run grownState hstack labels cur currentIn grown emission
    reached site.handlers active uncaught

end BeamcProofs.Top.LiftHopGeneric

namespace BeamcProofs.Top.LiftHopGeneric

open BeamcProofs.Sim.BeamToSsa
open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted
open Spec FullMachine

/-- A call or BIF exception edge is the instruction's verifier edge. -/
theorem callEdge_edge {ins ordinary : ssa.SsaInstr} {edge : ssa.BlockId}
    (h : CoreToFullSsa.callEdge ins = some (ordinary, edge)) :
    ssa.verify.instr_edge ins = ok (some edge) := by
  rw [CoreToFullSsa.rawFailure_eq]
  cases ins <;> simp [CoreToFullSsa.callEdge] at h
  all_goals first
    | (obtain ⟨_, rfl⟩ := h; rfl)
    | (split at h <;> simp_all [CoreToFullSsa.rawFailure])
    | simp_all [CoreToFullSsa.rawFailure]

/-- **`ExcEdgeOp`**: the instruction the placed row carries at `k` is the one an opcode emitted
whose edge is `exc_edge`'s under the site's handler stack (`call`, `call_ext`, `call_fun`, `apply`,
`bif` / `gc_bif` with fail label 0): the edge came from an `exc_edge` run on a state grown from the
site's with its cursor, registers, handler stack and label table, which the rest of the dispatch grows into a
live cursor, and that edge is the `j`-th emitted instruction's, `k` being `j` past the row header. -/
def ExcEdgeOp {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : Frame}
    (site : LiftMixed.FramePlacement core s t) (k : Nat) : Prop :=
  ∃ (state exc after : FnLift) (index blk idx : Usize) (raw : U32) (j : Nat) (ins0 : ssa.SsaInstr),
    FnLift.exc_edge state site.lifted.input index = ok (.Ok (some raw), exc) ∧
    LiftEmissionGrowth.Grows site.state state ∧ state.regs = site.state.regs ∧ state.hstack = site.state.hstack ∧
    state.label_block = site.state.label_block ∧ state.cur = some site.current ∧
    LiftEmissionGrowth.Grows exc after ∧ site.lifted.emitsIn blk idx after ∧
    site.original.instrs.val[j]? = some ins0 ∧ ssa.verify.instr_edge ins0 = ok (some raw) ∧
    k = j + (site.row.instrs.val.length - site.original.instrs.val.length)

/-- The edge of the row's instruction at `k` is the dense number of the edge its emitted form names. -/
theorem exc_edge_op_rank {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {s t : Frame} (site : LiftMixed.FramePlacement core s t)
    {k j : Nat} {ins ins0 : ssa.SsaInstr} {edge : ssa.BlockId} {raw dense : U32}
    (insAt : site.row.instrs.val[k]? = some ins) (insEdge : ssa.verify.instr_edge ins = ok (some edge))
    (ins0At : site.original.instrs.val[j]? = some ins0) (ins0Edge : ssa.verify.instr_edge ins0 = ok (some raw))
    (kEq : k = j + (site.row.instrs.val.length - site.original.instrs.val.length))
    (rawReached : LiftReachability.Reachable site.lifted.emitted.blocks raw.val)
    {rawRow : ssa.SsaBlock} (rawAt : site.lifted.emitted.blocks.val[raw.val]? = some rawRow)
    (rank : dense.val = LiftNumbering.reachableRank site.visited.val raw.val) : edge = dense := by
  -- the row's instruction at `k` is the remapped `ins0`, whose edge is `raw`'s dense number
  obtain ⟨ids, cdense, moved, final, header, _, crank, finalAt, finalInstrs, _, _, mw, same, others⟩ :=
    site.compacted_row site.originalAt site.reachable
  have finalEq : final = site.row := by
    rw [crank, ← site.rank] at finalAt
    rw [site.rowAt] at finalAt
    exact (Option.some.inj finalAt).symm
  subst finalEq
  obtain ⟨u, uAt, remapped⟩ := same j ins0 ins0At
  obtain ⟨shift, _, kept, width⟩ := LiftCfgSim.retained_header_instruction header uAt
  rw [← finalInstrs] at kept width
  have kPos : j + shift = k := by rw [kEq, width, mw]; omega
  rw [kPos, insAt] at kept
  obtain rfl := Option.some.inj kept
  rcases remapped.1 with ⟨noEdge, _⟩ | ⟨old, new, oldEdge, newEdge, idsAt⟩
  · rw [ins0Edge] at noEdge; cases Result.ok_injective noEdge
  rw [ins0Edge] at oldEdge
  obtain rfl := Option.some.inj (Result.ok_injective oldEdge)
  rw [insEdge] at newEdge
  have e1 : edge = new := Option.some.inj (Result.ok_injective newEdge)
  obtain ⟨d, _, _, _, idsRaw, dRank, _⟩ := others raw.val rawRow rawAt rawReached
  rw [BeamcProofs.Ssa.deref_val, idsRaw] at idsAt
  have e2 : d = new := Option.some.inj idsAt
  exact UScalar.eq_of_val_eq (by rw [e1, ← e2, dRank, rank])

/-- **EXC-EDGE-LANDING, row form, any edge-carrying row.** At a placed site whose row carries at `k` an
instruction with an exception edge (a call or a primitive) that came from `exc_edge` (`ExcEdgeOp`), the edge names a handler of the kind of
the source frame's active handler. -/
theorem exc_edge_row_landing_of_edge {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {s t : Frame} (site : LiftMixed.FramePlacement core s t)
    {k : Nat} (op : ExcEdgeOp site k) {ins : ssa.SsaInstr} {edge : ssa.BlockId}
    (insAt : site.row.instrs.val[k]? = some ins) (insEdge : ssa.verify.instr_edge ins = ok (some edge))
    {handler : Handler} {outer : List Handler} (active : s.handlers = handler :: outer)
    (uncaught : s.caught = none) :
    ∃ target, LiftSsaExt.exceptionTarget site.fn site.base edge = some target ∧ handler.kind = target.kind := by
  obtain ⟨state, exc, after, index, blk, idx, raw, j, ins0, run, grownState, _, hstack, labels, cur, grown,
    emission, ins0At, ins0Edge, kEq⟩ := op
  -- `raw` is reached from the site's row
  obtain ⟨ts, tsRun, cap⟩ := site.term_cap
  have rawReached : LiftReachability.Reachable site.lifted.emitted.blocks raw.val :=
    .edge site.reachable (LiftMixed.instr_successor site.originalAt tsRun cap ins0At ins0Edge)
  obtain ⟨dense, target, rank, found, kind, rawRow, rawAt⟩ :=
    exc_edge_landing setting codeFits site run grownState hstack labels cur grown emission rawReached
      active uncaught
  obtain rfl := exc_edge_op_rank site insAt insEdge ins0At ins0Edge kEq rawReached rawAt rank
  exact ⟨target, found, kind⟩

/-- **EXC-EDGE-LANDING, row form.** At a placed site whose row carries at `k` an instruction with
an exception edge that came from `exc_edge` (`ExcEdgeOp`), the edge names a handler of the kind of
the source frame's active handler. -/
theorem exc_edge_row_landing {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {s t : Frame} (site : LiftMixed.FramePlacement core s t)
    {k : Nat} (op : ExcEdgeOp site k) {ins ordinary : ssa.SsaInstr} {edge : ssa.BlockId}
    (insAt : site.row.instrs.val[k]? = some ins) (call : CoreToFullSsa.callEdge ins = some (ordinary, edge))
    {handler : Handler} {outer : List Handler} (active : s.handlers = handler :: outer)
    (uncaught : s.caught = none) :
    ∃ target, LiftSsaExt.exceptionTarget site.fn site.base edge = some target ∧ handler.kind = target.kind :=
  exc_edge_row_landing_of_edge setting codeFits site op insAt (callEdge_edge call) active uncaught

/-- **`DirectCallCursor.landing` from `ExcEdgeOp`**: the field a direct-call cursor carries, for a
call whose edge came from `exc_edge` (the call row at the placement's offset). -/
theorem direct_call_landing {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {s t : Frame} (site : LiftMixed.FramePlacement core s t)
    (op : ExcEdgeOp site site.offset) (uncaught : s.caught = none) :
    ∀ handler outer dsts id args edge target, s.handlers = handler :: outer →
      site.row.instrs.val[site.offset]? = some (.CallDirect dsts id args (some edge)) →
      LiftSsaExt.exceptionTarget site.fn site.base edge = some target → handler.kind = target.kind := by
  intro handler outer dsts id args edge target active insAt found
  obtain ⟨target', found', kind⟩ := exc_edge_row_landing setting codeFits site op insAt
    (ordinary := .CallDirect dsts id args none) (edge := edge) (by simp [CoreToFullSsa.callEdge]) active uncaught
  rw [found] at found'
  rw [Option.some.inj found']
  exact kind

end BeamcProofs.Top.LiftHopGeneric
