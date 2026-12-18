import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftHop.BsMatchGet
import BeamcProofs.Top.LiftB0Test
import BeamcProofs.Top.LiftB0Arms
import BeamcProofs.Top.LiftB0MapSite
import BeamcProofs.Sim.BeamToSsa.LiftStackFields

/-!
G4-bsmatch: the test commands of a `bs_match` piece (`ensure_at_least`, `ensure_exactly`, `=:=`).
A test command appends its boolean row to the piece's row and closes the row with
`Branch cond cont [] fail args`, `cont` a fresh row that becomes the cursor.

* `MatchPiecePlacement.closed_row`: a row the command moved away from is final: the emitted
  function holds it as the command left it.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

open private filter_length_congr from BeamcProofs.Top.LiftHopF0FallthroughSite
open scoped BeamcProofs.Sim.BeamToSsa.LiftSelectEdges

/-- `RegistersAgree` with a target register file that keeps every mapped SSA name's slot. -/
theorem registers_retarget {st : FnLift} {entry : List ssa.ValId} {source target target' : RegFile}
    (agree : LiftFrame.RegistersAgree st entry source target)
    (kept : ∀ (j : Nat) (id : ssa.ValId), st.regs.val[j]? = some (some id) →
      target' (CoreToFullSsa.slot entry id) = target (CoreToFullSsa.slot entry id)) :
    LiftFrame.RegistersAgree st entry source target' :=
  ⟨fun i hi id bound => (agree.x_agree i hi id bound).trans (kept _ id bound).symm,
    fun i hi id bound => (agree.y_agree i hi id bound).trans (kept _ id bound).symm,
    agree.x_defined, agree.y_defined,
    fun i hi id bound => (agree.f_agree i hi id bound).trans (kept _ id bound).symm,
    agree.f_defined⟩

/-- **A row the command moved away from is final.** When the command under the cursor leaves the
cursor off the piece's row, no later command and no later emission writes that row again: the emitted
function's row is the row as the command left it. -/
theorem MatchPiecePlacement.closed_row {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t)
    (bounded : piece.site.lifted.emitted.blocks.val.length < 2 ^ 32)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
    {k' k : Usize} {next after : FnLift} {r : Nat}
    (step : FnLift.lift_bs_match_command piece.state piece.site.lifted.input piece.commands piece.cursor
      piece.context piece.fail piece.site.bytecode = ok (.Ok k', next))
    (rest : BsMatchCommands piece.site.lifted.input piece.commands piece.context piece.fail piece.site.bytecode
      (next, k') r (after, k))
    (dispatch : FnLift.lift_instr piece.site.state piece.site.lifted.input piece.site.bytecode piece.site.block =
      ok (.Ok 0#usize, after))
    (moved : next.cur ≠ some piece.current) :
    piece.site.lifted.emitted.blocks.val[piece.current.val]? = next.blocks.val[piece.current.val]? := by
  have grown := (bs_match_command_grows step).rows.length_le
  have inside : piece.current.val < piece.state.blocks.val.length :=
    (List.getElem?_eq_some_iff.mp piece.prefixAt).1
  obtain ⟨_, _, emission⟩ := piece.site.lifted.emitsIn_successor piece.site.emission piece.site.active stopAt
    within dispatch
  have final := (piece.site.lifted.emitsIn_retained emission).length_le
  have restGrows := rest.grows
  rcases restGrows.frozen with full | frozen
  · simp only at full
    omega
  obtain ⟨away, same⟩ := frozen piece.current (by simp only; omega) moved
  rw [← same]
  exact LiftClosedRows.row_final piece.site.lifted piece.site.emission piece.origin piece.site.active stopAt
    within dispatch away (by have := restGrows.rows.length_le; simp only at this ⊢; omega) bounded

/-- **The piece's row fits its successors** (`FramePlacement.term_cap` on a piece's row). -/
theorem MatchPiecePlacement.term_cap {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) :
    ∃ ts, ssa.verify.term_succs piece.original.term (alloc.vec.Vec.new (ssa.BlockId × Usize)) = ok ts ∧
      (piece.original.instrs.val.filter hasEdge).length + ts.val.length ≤ Usize.max := by
  obtain ⟨ids, newId, moved, edges, remapped, succRun⟩ :=
    LiftLayout.compacted_moved_succs piece.site.lifted.rows piece.site.lifted.compaction _ _ piece.originalAt
      piece.reachable
  obtain ⟨_, _, instrRun, termRun⟩ := remapped
  have movedTs : ∃ ts', ssa.verify.term_succs moved.term (alloc.vec.Vec.new (ssa.BlockId × Usize)) = ok ts' := by
    have run := succRun
    unfold ssa.verify.block_succs at run
    obtain ⟨⟨st, out⟩, scan, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨ts', tsRun', _⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨out', scan', _⟩ := verify_succs_scan_ok moved _ (alloc.vec.Vec.new U32) 0#usize (le_refl _)
      (by
        have := moved.instrs.property
        have := List.length_filter_le hasEdge moved.instrs.val
        simp only [show (alloc.vec.Vec.new U32).val = [] from rfl, show (0#usize).val = 0 from rfl,
          List.drop_zero, List.length_nil, Nat.zero_add]
        omega)
    rw [scan'] at scan
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective scan)
    exact ⟨ts', tsRun'⟩
  obtain ⟨ts', tsRun'⟩ := movedTs
  have bound := succs_bound tsRun' succRun
  have e2 := term_succs_eq _ _ tsRun'
  have same := (remap_term_edges termRun).1
  have counts : ts'.val.length = (termEdges piece.original.term).length := by
    rw [e2]; simp [edgeCounts, same, alloc.vec.Vec.new]
  obtain ⟨width, rows⟩ := LiftEdges.remap_instructions instrRun
  have sameF : (piece.original.instrs.val.filter hasEdge).length = (moved.instrs.val.filter hasEdge).length :=
    filter_length_congr width.symm (fun k a b ha hb => by
      obtain ⟨updated, atK, step⟩ := rows k a ha
      rw [hb] at atK
      obtain rfl := Option.some.inj atK
      rcases step.1 with ⟨noEdge, same⟩ | ⟨_, _, oldEdge, newEdge, _⟩
      · subst same; rfl
      · rw [hasEdge_some oldEdge, hasEdge_some newEdge])
  have fitsOrig : (alloc.vec.Vec.new (ssa.BlockId × Usize)).val.length + (termEdges piece.original.term).length ≤
      Usize.max := by
    simp only [show (alloc.vec.Vec.new (ssa.BlockId × Usize)).val = [] from rfl, List.length_nil, Nat.zero_add]
    omega
  obtain ⟨ts, tsRun⟩ := term_succs_ok piece.original.term _ fitsOrig
  have e1 := term_succs_eq _ _ tsRun
  refine ⟨ts, tsRun, ?_⟩
  have : ts.val.length = (termEdges piece.original.term).length := by
    rw [e1]; simp [edgeCounts, alloc.vec.Vec.new]
  omega

/-- **Every edge target of the piece's row is reached** (`FramePlacement.term_edge_reached`). -/
theorem MatchPiecePlacement.term_edge_reached {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) {k : Nat} {id : U32} {args : alloc.vec.Vec ssa.ValId}
    (edgeAt : (termEdges piece.original.term)[k]? = some (id, args)) :
    LiftReachability.Reachable piece.site.lifted.emitted.blocks id.val := by
  obtain ⟨ts, tsRun, cap⟩ := piece.term_cap
  have e := term_succs_eq _ _ tsRun
  have target : ts.val[k]? = some (id, alloc.vec.Vec.len args) := by
    rw [e]; simp [edgeCounts, alloc.vec.Vec.new, edgeAt]
  exact .edge piece.reachable (term_successor piece.originalAt tsRun cap target)

/-- **The test row and its branch at a piece** (`guard_target` on a piece). A test command appends one
data row to the piece's row (no operand read: the context is already named) and closes the row with
`Branch cond cont [] fail args`, moving the cursor to the fresh row `cont`. The piece's point fetches the
linked test row and the next pc the linked `condBr` on `cond`: the then edge enters `cont`'s compacted
row, the else edge is the fail label's. -/
theorem MatchPiecePlacement.test_target {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
    {k' k : Usize} {next after : FnLift} {r : Nat}
    (step : FnLift.lift_bs_match_command piece.state piece.site.lifted.input piece.commands piece.cursor
      piece.context piece.fail piece.site.bytecode = ok (.Ok k', next))
    (rest : BsMatchCommands piece.site.lifted.input piece.commands piece.context piece.fail piece.site.bytecode
      (next, k') r (after, k))
    (dispatch : FnLift.lift_instr piece.site.state piece.site.lifted.input piece.site.bytecode piece.site.block =
      ok (.Ok 0#usize, after))
    {instruction : ssa.SsaInstr} {instrs : alloc.vec.Vec ssa.SsaInstr} {cond : ssa.ValId} {cont : U32}
    {failure : ssa.BlockId} {failureArgs : alloc.vec.Vec ssa.ValId}
    (moved : next.cur = some cont) (fresh : cont ≠ piece.current)
    (closedAt : next.blocks.val[piece.current.val]? = some ({ piece.prefixRow with instrs := instrs, term := .Branch cond cont (alloc.vec.Vec.new ssa.ValId) failure failureArgs } : ssa.SsaBlock))
    (appended : instrs.val = piece.prefixRow.instrs.val ++ [instruction])
    (noEdge : ssa.verify.instr_edge instruction = ok none)
    {contRow : ssa.SsaBlock} (contAt : next.blocks.val[cont.val]? = some contRow) :
    ∃ (body : LiftSsaExt.Block) (yes no : FullSsa.Edge),
      piece.original.instrs.val = piece.prefixRow.instrs.val ++ [instruction] ∧
      program.lowerInstr (.ofProgram core) piece.site.fn piece.site.base piece.site.entry.params.val instruction
        (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body ∧
      program.fetch t.point = some body ∧
      program.fetch { t.point with pc := t.point.pc + 1 } =
        some (.reference (.control (.condBr (CoreToFullSsa.operand piece.site.entry.params.val cond) yes no))) ∧
      piece.original.term = .Branch cond cont (alloc.vec.Vec.new ssa.ValId) failure failureArgs ∧
      LiftReachability.Reachable piece.site.lifted.emitted.blocks cont.val ∧
      (∃ newYes : U32, newYes.val = LiftNumbering.reachableRank piece.site.visited.val cont.val ∧
        yes = ⟨CoreToFullSsa.blockPc piece.site.fn piece.site.base newYes.val, []⟩) ∧
      ∃ newNo : U32, (∀ r, piece.site.lifted.emitted.blocks.val[failure.val]? = some r →
          LiftReachability.Reachable piece.site.lifted.emitted.blocks failure.val →
          newNo.val = LiftNumbering.reachableRank piece.site.visited.val failure.val) ∧
        CoreToFullSsa.edge piece.site.fn piece.site.base piece.site.entry.params.val newNo failureArgs.val =
          some no := by
  have bounded : piece.site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.numBits] at this
    omega
  have final := piece.closed_row bounded stopAt within step rest dispatch
    (by rw [moved]; intro same; exact fresh (Option.some.inj same))
  rw [closedAt, piece.originalAt] at final
  have rawEq := Option.some.inj final
  have rawBody : piece.original.instrs.val = piece.prefixRow.instrs.val ++ [instruction] := by
    rw [rawEq]; exact appended
  have rawTerm : piece.original.term =
      .Branch cond cont (alloc.vec.Vec.new ssa.ValId) failure failureArgs := by rw [rawEq]
  -- the test row
  have located := LiftSsaExt.module_function_at_of_callee unique piece.site.linked
  obtain ⟨body, lowered, fetchedBody⟩ := piece.fetch_data_instruction projected located fits
    (i := 0) (by rw [rawBody]; simp) noEdge
  -- the compacted row and its branch
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits piece.site.lifted.compaction
  obtain ⟨dense, mapped, final, header, _, rank, remap, finalAt, _, _, termAt, instructions⟩ :=
    retained _ _ piece.originalAt piece.reachable
  -- the fresh row's dense number
  obtain ⟨_, _, emission⟩ := piece.site.lifted.emitsIn_successor piece.site.emission piece.site.active stopAt
    within dispatch
  obtain ⟨contAfter, contAfterAt, _, _⟩ := rest.grows.rows.1 _ _ contAt
  obtain ⟨contOriginal, contOriginalAt, _, _⟩ := (piece.site.lifted.emitsIn_retained emission).1 _ _ contAfterAt
  have contReached : LiftReachability.Reachable piece.site.lifted.emitted.blocks cont.val :=
    piece.term_edge_reached (k := 0) (args := alloc.vec.Vec.new ssa.ValId) (by simp [rawTerm, termEdges])
  obtain ⟨contId, _, _, _, contIds, contRank, _⟩ := retained _ _ contOriginalAt contReached
  have inside := (List.getElem?_eq_some_iff.mp piece.originalAt).1
  have denseEq : dense.val = piece.dense.val := by
    rw [rank, piece.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [piece.site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (piece.site.visitedRows i).symm
  rw [denseEq, piece.rowAt] at finalAt
  obtain rfl := Option.some.inj finalAt
  have keepTerm := remap.2.2.2
  rw [rawTerm] at keepTerm
  obtain ⟨newYes, newNo, yesIds, noIds, remapped⟩ := LiftEdges.remap_branch keepTerm
  have yesNumber : newYes = contId := by
    rw [BeamcProofs.Ssa.deref_val] at yesIds
    exact Option.some.inj (yesIds.symm.trans contIds)
  have termEq : piece.row.term = .Branch cond newYes (alloc.vec.Vec.new ssa.ValId) newNo failureArgs :=
    termAt.trans remapped
  obtain ⟨entry, tail, entryAt, loweredTail, fetchedTail, _⟩ :=
    LiftSsaExt.linked_rows_at projected piece.site.lifted.installed located piece.dense.val piece.row piece.rowAt
  rw [piece.site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  rw [termEq] at loweredTail
  simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term] at loweredTail
  obtain ⟨yes, yesEdge, rest'⟩ := Option.bind_eq_some_iff.mp loweredTail
  obtain ⟨no, noEdge', tailEq⟩ := Option.bind_eq_some_iff.mp rest'
  obtain rfl := Option.some.inj tailEq
  have offsetEq : piece.offset + 1 = piece.row.instrs.val.length := by
    have := piece.offsetEq
    have lower := piece.widthLower
    have upper := piece.widthUpper
    have originalWidth : piece.original.instrs.val.length = piece.prefixRow.instrs.val.length + 1 := by
      rw [rawBody, List.length_append, List.length_singleton]
    omega
  have yesShape : yes = ⟨CoreToFullSsa.blockPc piece.site.fn piece.site.base newYes.val, []⟩ := by
    unfold CoreToFullSsa.edge at yesEdge
    obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.mp yesEdge
    split at h
    · obtain rfl := Option.some.inj h
      simp
    · cases h
  refine ⟨body, yes, no, rawBody, lowered, by simpa using fetchedBody, ?_, rawTerm, contReached,
    ⟨newYes, ?_, yesShape⟩, newNo, ?_, by simpa using noEdge'⟩
  · rw [piece.targetPc]
    simp only
    rw [Nat.add_assoc, offsetEq]
    exact fetchedTail
  · have contInside := (List.getElem?_eq_some_iff.mp contOriginalAt).1
    rw [yesNumber, contRank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [piece.site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (piece.site.visitedRows i).symm
  · intro r rAt rReached
    have failInside := (List.getElem?_eq_some_iff.mp rAt).1
    obtain ⟨failId, _, _, _, failIds, failRank, _⟩ := retained _ _ rAt rReached
    have noNumber : newNo = failId := by
      rw [BeamcProofs.Ssa.deref_val] at noIds
      exact Option.some.inj (noIds.symm.trans failIds)
    rw [noNumber, failRank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [piece.site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (piece.site.visitedRows i).symm

/-- An operand read only extends the emitter state. -/
theorem read_grows {state next : FnLift} {input : LiftInput} {arg : beam.BeamArg} {index : Usize} {out : _}
    (run : FnLift.read state input arg index = ok (out, next)) : LiftEmissionGrowth.Grows state next := by
  have start (floor : Nat) (names : LiftEmissionGrowth.Names floor (LiftEmissionGrowth.count state) state.regs.val) :
      LiftEmissionGrowth.Keeps floor state state :=
    ⟨rfl, le_refl _, .refl _, ⟨names, rfl⟩, rfl, rfl, LiftEmissionGrowth.frozen_refl state, List.prefix_rfl,
      List.prefix_rfl⟩
  have wide : LiftEmissionGrowth.Names (2 ^ 32) (LiftEmissionGrowth.count state) state.regs.val := by
    intro _ id _
    have : id.val < 2 ^ 32 := by scalar_tac
    omega
  have kept : ∀ floor, LiftEmissionGrowth.Keeps floor state state → LiftEmissionGrowth.Keeps floor state next :=
    fun floor held => (LiftEmissionGrowth.Worker.read state input arg index held _ run).2.1
  obtain ⟨lay, values, rows, ⟨_, width⟩, params, numbers, frozen, types, lits⟩ := kept _ (start _ wide)
  exact ⟨lay, values, rows, fun floor names => (kept floor (start floor names)).names, params, numbers, frozen,
    types, lits, width⟩

/-- The function state's rows are kept at every emission position. -/
theorem LinkedLift.emitsIn_start_rows {core : ssa.SsaProgram} [ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {block index : Usize} {state : FnLift} (emission : lifted.emitsIn block index state) :
    lifted.start.blocks.val.length ≤ state.blocks.val.length := by
  obtain ⟨_, blockIn, _, start, _, path, _, _, _, started, before, _, _⟩ := emission
  obtain ⟨_, _, _, sameRows⟩ := LiftClosedRows.block_start_cursor started
  have prefixRows := (LiftEmissionGrowth.function_steps_grow path).2.2.length_le
  have walked := (LiftEmissionGrowth.emission_steps_grow before).rows.length_le
  dsimp only at prefixRows walked
  rw [sameRows] at walked
  omega

/-- The piece's state has at least the rows of the instruction's start. -/
theorem MatchPiecePlacement.rows_le {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) :
    piece.site.lifted.start.blocks.val.length ≤ piece.state.blocks.val.length := by
  have first := piece.site.lifted.emitsIn_start_rows piece.site.emission
  have read := (read_grows piece.contextRead).rows.length_le
  have commands := piece.emitted.grows.rows.length_le
  simp only at commands
  omega

/-- **A fresh row in the linked function.** A row `cont` of the instruction's final state that is
reached is retained by the compaction: its dense number is its reachable rank, its linked row is the
emitted row behind a header of at most one instruction, and the target runs that header from the
row's first PC. -/
theorem MatchPiecePlacement.fresh_parts {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop) {after : FnLift}
    (dispatch : FnLift.lift_instr piece.site.state piece.site.lifted.input piece.site.bytecode piece.site.block =
      ok (.Ok 0#usize, after))
    {cont : U32} {contAfter : ssa.SsaBlock} (contAfterAt : after.blocks.val[cont.val]? = some contAfter)
    (reached : LiftReachability.Reachable piece.site.lifted.emitted.blocks cont.val) :
    ∃ (original : ssa.SsaBlock) (dense : U32) (final : ssa.SsaBlock),
      piece.site.lifted.emitted.blocks.val[cont.val]? = some original ∧
      dense.val = LiftNumbering.reachableRank piece.site.visited.val cont.val ∧
      piece.site.fn.blocks.val[dense.val]? = some final ∧
      original.instrs.val.length ≤ final.instrs.val.length ∧
      final.instrs.val.length ≤ original.instrs.val.length + 1 ∧
      ∀ u : Frame, LandingPrefixAt program
        { u with point := ⟨piece.site.fn.mod_atom.val, CoreToFullSsa.blockPc piece.site.fn piece.site.base dense.val⟩ }
        { u with point := ⟨piece.site.fn.mod_atom.val, CoreToFullSsa.blockPc piece.site.fn piece.site.base dense.val +
          (final.instrs.val.length - original.instrs.val.length)⟩ }
        (final.instrs.val.length - original.instrs.val.length) := by
  obtain ⟨_, _, emission⟩ := piece.site.lifted.emitsIn_successor piece.site.emission piece.site.active stopAt
    within dispatch
  obtain ⟨original, originalAt, _, _⟩ := (piece.site.lifted.emitsIn_retained emission).1 _ _ contAfterAt
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits piece.site.lifted.compaction
  obtain ⟨dense, moved', final, header, _, rank, remapped, finalAt, _, _, _, instructions⟩ :=
    retained _ _ originalAt reached
  have inside := (List.getElem?_eq_some_iff.mp originalAt).1
  have denseEq : dense.val = LiftNumbering.reachableRank piece.site.visited.val cont.val := by
    rw [rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [piece.site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (piece.site.visitedRows i).symm
  have movedLen : moved'.instrs.val.length = original.instrs.val.length :=
    (LiftLiteral.edge_remap_rows remapped.2.2.1).1
  have widths := header_width header moved'.instrs.val
  rw [← instructions, movedLen] at widths
  have located := LiftSsaExt.module_function_at_of_callee unique piece.site.linked
  exact ⟨original, dense, final, originalAt, denseEq, finalAt, widths.1, widths.2, fun u =>
    header_landing projected piece.site.lifted.installed located finalAt instructions movedLen
      { u with point := ⟨piece.site.fn.mod_atom.val, CoreToFullSsa.blockPc piece.site.fn piece.site.base dense.val⟩ } rfl⟩

/-- **The next piece on a fresh row** (`FramePlacement.fresh_row` on a piece). A test command that passed
left the cursor on the fresh empty row `cont`; with more commands to lift, the pair is a piece on `cont`:
the target runs the compacted row's header from the row's first PC and stands on the next command. -/
theorem MatchPiecePlacement.fresh {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
    {k' k : Usize} {next after : FnLift} {r : Nat}
    (step : FnLift.lift_bs_match_command piece.state piece.site.lifted.input piece.commands piece.cursor
      piece.context piece.fail piece.site.bytecode = ok (.Ok k', next))
    (rest : BsMatchCommands piece.site.lifted.input piece.commands piece.context piece.fail piece.site.bytecode
      (next, k') r (after, k))
    (dispatch : FnLift.lift_instr piece.site.state piece.site.lifted.input piece.site.bytecode piece.site.block =
      ok (.Ok 0#usize, after))
    (pending : k'.val < piece.commands.val.length)
    {cont : U32} {contRow : ssa.SsaBlock} (moved : next.cur = some cont)
    (contAt : next.blocks.val[cont.val]? = some contRow) (empty : contRow.instrs.val = [])
    (contLen : cont.val = piece.state.blocks.val.length)
    (reached : LiftReachability.Reachable piece.site.lifted.emitted.blocks cont.val)
    {s' u : Frame}
    (sourcePoint : s'.point = { piece.sourceStart.point with pc := piece.sourceStart.point.pc + (piece.done + 2) })
    (registers : LiftFrame.RegistersAgree next piece.site.entry.params.val s'.regs u.regs)
    (sized : LiftFrame.RegistersSized next)
    (handlers : FrameHandlersAgree piece.site.context next s' u)
    (snapshot : s'.regs 2048 = u.regs (CoreToFullSsa.slot piece.site.entry.params.val piece.context)) :
    ∃ (dense : U32) (final : ssa.SsaBlock) (count : Nat),
      dense.val = LiftNumbering.reachableRank piece.site.visited.val cont.val ∧
      piece.site.fn.blocks.val[dense.val]? = some final ∧
      LandingPrefixAt program
        { u with point := ⟨piece.site.fn.mod_atom.val, CoreToFullSsa.blockPc piece.site.fn piece.site.base dense.val⟩ }
        { u with point := ⟨piece.site.fn.mod_atom.val,
          CoreToFullSsa.blockPc piece.site.fn piece.site.base dense.val + count⟩ } count ∧
      PendingPieces core s'
        { u with point := ⟨piece.site.fn.mod_atom.val,
          CoreToFullSsa.blockPc piece.site.fn piece.site.base dense.val + count⟩ } := by
  obtain ⟨contAfter, contAfterAt, _, _⟩ := rest.grows.rows.1 _ _ contAt
  obtain ⟨original, dense, final, originalAt, denseEq, finalAt, widthLow, widthHigh, landings⟩ :=
    piece.fresh_parts projected unique fits stopAt within dispatch contAfterAt reached
  have landing := landings u
  have rowsLe := piece.rows_le
  have commandGrows := bs_match_command_grows step
  refine ⟨dense, final, final.instrs.val.length - original.instrs.val.length, denseEq, finalAt, landing,
    .matchPiece { piece with
      state := next
      cursor := k'
      done := piece.done + 1
      current := cont
      dense := dense
      original := original
      prefixRow := contRow
      row := final
      offset := final.instrs.val.length - original.instrs.val.length
      emitted := piece.emitted.snoc piece.pending step
      pending := pending
      sourcePoint := sourcePoint
      active := moved
      prefixAt := contAt
      originalAt := originalAt
      reachable := reached
      rank := denseEq
      rowAt := finalAt
      instructionPrefix := by rw [empty]; exact List.nil_prefix
      widthLower := widthLow
      widthUpper := widthHigh
      offsetEq := by rw [empty]; simp
      targetPc := rfl
      registers := registers
      registerWidth := sized
      handlers := handlers
      snapshot := snapshot
      bindingsBelow := fun i id bound => by
        have names := commandGrows.names 0 (fun i id found => by
          rw [Nat.zero_max]; exact piece.bindingsBelow i id found) i id bound
        simpa only [LiftEmissionGrowth.count, Nat.zero_max] using names
      litBase := by
        have same := LiftEmissionEffects.Worker.lift_bs_match_command _ _ _ _ _ _ _ _ step
        simp only [LiftEmissionEffects.effectTable, Prod.mk.injEq] at same
        exact same.2.2.2.2.2.2.2.trans piece.litBase
      origin := .inr (by omega) }⟩

/-- **The next bytecode on a fresh row** (`FramePlacement.fresh_row` at a piece). A test command that
passed as the last command left the cursor on the fresh empty row `cont`, ending the instruction: the
pair is a frame placement of the next bytecode on `cont`, after the compacted row's header. -/
theorem MatchPiecePlacement.fresh_finish {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop) {after : FnLift}
    (dispatch : FnLift.lift_instr piece.site.state piece.site.lifted.input piece.site.bytecode piece.site.block =
      ok (.Ok 0#usize, after))
    {cont : U32} {contRow : ssa.SsaBlock} (moved : after.cur = some cont)
    (contAt : after.blocks.val[cont.val]? = some contRow) (empty : contRow.instrs.val = [])
    (reached : LiftReachability.Reachable piece.site.lifted.emitted.blocks cont.val)
    {s' u : Frame}
    (sourcePc : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some s'.point.pc)
    (sourceMod : s'.point.modAtom = piece.site.context.modAtom)
    (registers : LiftFrame.RegistersAgree after piece.site.entry.params.val s'.regs u.regs)
    (sized : LiftFrame.RegistersSized after)
    (handlers : FrameHandlersAgree piece.site.context after s' u) :
    ∃ (dense : U32) (final : ssa.SsaBlock) (count : Nat),
      dense.val = LiftNumbering.reachableRank piece.site.visited.val cont.val ∧
      piece.site.fn.blocks.val[dense.val]? = some final ∧
      LandingPrefixAt program
        { u with point := ⟨piece.site.fn.mod_atom.val, CoreToFullSsa.blockPc piece.site.fn piece.site.base dense.val⟩ }
        { u with point := ⟨piece.site.fn.mod_atom.val,
          CoreToFullSsa.blockPc piece.site.fn piece.site.base dense.val + count⟩ } count ∧
      FrameSite core s'
        { u with point := ⟨piece.site.fn.mod_atom.val,
          CoreToFullSsa.blockPc piece.site.fn piece.site.base dense.val + count⟩ } := by
  obtain ⟨index, indexWidth, emission⟩ :=
    piece.site.lifted.emitsIn_successor piece.site.emission piece.site.active stopAt within dispatch
  have indexEq : index.val = piece.site.bytecode.val + 1 := by simpa using indexWidth
  obtain ⟨original, dense, final, originalAt, denseEq, finalAt, widthLow, widthHigh, landings⟩ :=
    piece.fresh_parts projected unique fits stopAt within dispatch contAt reached
  refine ⟨dense, final, final.instrs.val.length - original.instrs.val.length, denseEq, finalAt, landings u,
    ⟨{ piece.site with
      bytecode := index
      state := after
      current := cont
      dense := dense
      original := original
      prefixRow := contRow
      row := final
      offset := final.instrs.val.length - original.instrs.val.length
      sourcePc := by rw [indexEq]; exact sourcePc
      emission := emission
      active := moved
      prefixAt := contAt
      originalAt := originalAt
      reachable := reached
      rank := denseEq
      sourceMod := sourceMod
      rowAt := finalAt
      instructionPrefix := by rw [empty]; exact List.nil_prefix
      widthLower := widthLow
      widthUpper := widthHigh
      offsetEq := by rw [empty]; simp
      targetPc := rfl
      registers := registers
      registerWidth := sized
      handlers := handlers }⟩⟩

/-- **The fail label of a piece lands** (④, `MatchPiecePlacement.fail_lands`). For any state `tested`
with the piece's registers and block tables whose fail-label target is `failure` with arguments `failureArgs` (an edge of
the piece's row), and any target
registers that keep the piece's values, the fail label resolves to the source pc `pc` and the target
enters the fail label's compacted row: the edge arguments read, the row's header runs, and the pair is
a pending label block (`edge_label_landing` at a piece). -/
def MatchPiecePlacement.FailLands {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) (program : LiftSsaExt.Program) : Prop :=
  ∀ (tested : FnLift) (failure : ssa.BlockId) (failureArgs : alloc.vec.Vec ssa.ValId) (regs : RegFile),
    tested.regs = piece.state.regs → tested.param_regs = piece.state.param_regs →
    tested.label_block = piece.state.label_block → tested.ssa_of = piece.state.ssa_of →
    FnLift.target tested piece.site.lifted.input piece.fail piece.site.bytecode = ok (.Ok (failure, failureArgs)) →
    (∃ k : Nat, (termEdges piece.original.term)[k]? = some (failure, failureArgs)) →
    (∀ a : ssa.ValId, a.val < piece.state.val_types.val.length →
      regs (CoreToFullSsa.slot piece.site.entry.params.val a) =
        t.regs (CoreToFullSsa.slot piece.site.entry.params.val a)) →
    ∃ (pc : Nat) (destination final : ssa.SsaBlock) (dense : U32) (writes : List (Nat × FullVal)),
      piece.site.context.pc piece.fail.val = some pc ∧
      piece.site.lifted.emitted.blocks.val[failure.val]? = some destination ∧
      LiftReachability.Reachable piece.site.lifted.emitted.blocks failure.val ∧
      dense.val = LiftNumbering.reachableRank piece.site.visited.val failure.val ∧
      piece.site.fn.blocks.val[dense.val]? = some final ∧ final.params = destination.params ∧
      ((destination.params.val.zip failureArgs.val).map fun (d, a) =>
        (CoreToFullSsa.slot piece.site.entry.params.val d, CoreToFullSsa.operand piece.site.entry.params.val a)).mapM
        (fun (slot, value) => (value.read regs).map (slot, ·)) = some writes ∧
      (∀ frame : Frame,
        frame.point = ⟨piece.site.fn.mod_atom.val, CoreToFullSsa.blockPc piece.site.fn piece.site.base dense.val⟩ →
        LandingPrefixAt program frame
          { frame with point := ⟨piece.site.fn.mod_atom.val, CoreToFullSsa.blockPc piece.site.fn piece.site.base dense.val +
            (final.instrs.val.length - destination.instrs.val.length)⟩ }
          (final.instrs.val.length - destination.instrs.val.length)) ∧
      PendingBlockLabel core { s with point := ⟨s.point.modAtom, pc⟩ }
        { t with
          point := ⟨piece.site.fn.mod_atom.val, CoreToFullSsa.blockPc piece.site.fn piece.site.base dense.val +
            (final.instrs.val.length - destination.instrs.val.length)⟩
          regs := writes.foldl (fun rs (slot, value) => rs.write slot value) regs }

/-- **A test command's step at a piece** (`guard_arms` at a piece). The command (`ensure_at_least`,
`ensure_exactly`, `=:=`) lifted to `FnLift.test` on the context: one test row on the context, deciding
`passes` as the source step does, and `Branch cond cont [] fail args`. The pass arm enters the fresh
row `cont`: the next piece if commands remain (`fresh`), else the next bytecode (`fresh_finish`). The
fail arm enters the fail label's block (`FailLands`). The test may update the process when it holds
(`=:=` advances the match context): the source advances on `sourceProcess`, the target's test returns
`targetProcess`. -/
theorem MatchPiecePlacement.test_step {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [ProgOf core] {program : LiftSsaExt.Program}
    {s t : State World} (piece : MatchPiecePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
    {op : ssa.PrimOp} {k' : Usize} {next : FnLift}
    (commandRun : FnLift.lift_bs_match_command piece.state piece.site.lifted.input piece.commands piece.cursor
      piece.context piece.fail piece.site.bytecode = ok (.Ok k', next))
    (testRun : FnLift.test piece.state piece.site.lifted.input op (LiftLiteral.oneValue piece.context) piece.fail
      piece.site.bytecode = ok (.Ok (), next))
    (noEdge : ∀ (cond : ssa.ValId) (instruction : ssa.SsaInstr),
      ssa.lift.result_primitive cond op (LiftLiteral.oneValue piece.context) none = ok instruction →
      ssa.verify.instr_edge instruction = ok none)
    {top : LiftSsaExt.Primitive} {inputs : List FullSsa.Operand} {terms : List FullVal} {passes : Bool}
    {failure : Nat} {sourceProcess targetProcess : Process World}
    (lowers : ∀ (cond : ssa.ValId) (instruction : ssa.SsaInstr) (body : LiftSsaExt.Block),
      ssa.lift.result_primitive cond op (LiftLiteral.oneValue piece.context) none = ok instruction →
      piece.site.fn.val_types.val[cond.val]? = some .Bool →
      program.lowerInstr (.ofProgram core) piece.site.fn piece.site.base piece.site.entry.params.val instruction
        (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body →
      LiftSsaExt.PrimitiveBlock top inputs [CoreToFullSsa.slot piece.site.entry.params.val cond] none body)
    (targetRead : inputs.mapM (FullSsa.Operand.read t.frame.regs) = some terms)
    (eval : top.eval runtime t.currentModule t.process terms = .values [.bool passes] targetProcess [])
    (sourceStep : LiftGuard.sourceStep runtime source s =
      if passes then .next [] { s.advance with process := sourceProcess } else jump runtime s failure)
    (failPc : piece.site.context.pc piece.fail.val = some failure)
    (failLands : piece.FailLands program)
    (lastPc : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∨
      k'.val < piece.commands.val.length)
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    (processes : { (if passes then sourceProcess else s.process) with reds := 0 } =
      { targetProcess with reds := 0 }) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  intro tr s' step
  obtain ⟨k'', next', after, r, k, commandRun', rest, past, dispatch⟩ := piece.next_command stopAt within
  rw [commandRun] at commandRun'
  obtain ⟨sameCursor, rfl⟩ := Prod.mk.inj (Result.ok_injective commandRun')
  cases sameCursor
  obtain ⟨rowsFit, fnTypes, _, valuesFit⟩ :=
    BeamcProofs.Top.LiftB0Test.dispatch_bounds piece.site fits stopAt within dispatch
  have restGrows := rest.grows
  have nextValues : next.val_types.val.length < 2 ^ 32 :=
    lt_of_le_of_lt restGrows.types.length_le valuesFit
  have nextRows : next.blocks.val.length ≤ 2 ^ 32 := le_trans restGrows.rows.length_le rowsFit
  obtain ⟨cond, instruction, instrs, cont, failureB, failureArgs, tested, made, appended, condNum, targeted,
    contVal, moved, afterTypes, _, closedAt, testedRegs, testedHstack, branch, contRow, contAt, contEmpty⟩ :=
    BeamcProofs.Top.LiftB0Test.test_shape testRun nextValues nextRows piece.active piece.prefixAt
  have freshRow : cont ≠ piece.current := by
    intro same
    have := (List.getElem?_eq_some_iff.mp piece.prefixAt).1
    rw [same] at contVal
    omega
  obtain ⟨body, yes, no, _, lowered, testAt, branchAt, rawTerm, contReached, ⟨newYes, newYesRank, yesShape⟩,
    newNo, noRank, noEdgeT⟩ :=
    piece.test_target projected unique fits stopAt within commandRun rest dispatch moved freshRow closedAt appended
      (noEdge _ _ made) contAt
  have condType : piece.site.fn.val_types.val[cond.val]? = some .Bool := by
    obtain ⟨tail, grown⟩ := restGrows.types.trans fnTypes
    rw [← grown, afterTypes, condNum, List.append_assoc, List.getElem?_append_right (le_refl _)]
    simp
  have shape := lowers _ _ _ made condType lowered
  have nextFields := BeamcProofs.Top.LiftB0Test.branch_on_fields branch
  have nextRegs : next.regs = piece.state.regs := nextFields.2.2.1.trans testedRegs
  have nextHstack : next.hstack = piece.state.hstack := nextFields.2.2.2.2.2.2.1.trans testedHstack
  have nextLay : next.lay = piece.state.lay := (bs_match_command_grows commandRun).lay
  have testedParams : tested.param_regs = piece.state.param_regs :=
    nextFields.2.2.2.1.symm.trans (bs_match_command_grows commandRun).params
  have testedNumbers : tested.ssa_of = piece.state.ssa_of :=
    nextFields.2.2.2.2.2.1.symm.trans (bs_match_command_grows commandRun).numbers
  have testedLabels : tested.label_block = piece.state.label_block := by
    have bounds := congrArg (fun table : LiftBoundsFields.EffectTable => table.2.2)
      (LiftBoundsFields.Worker.lift_bs_match_command _ _ _ _ _ _ _ _ commandRun)
    simp only [LiftBoundsFields.effectTable] at bounds
    exact nextFields.2.2.2.2.1.symm.trans (Prod.mk.inj bounds).1
  have branchReady : program.fetch t.advance.frame.point = some (.reference (.control
      (.condBr (CoreToFullSsa.operand piece.site.entry.params.val cond) yes no))) := by
    show program.fetch { t.frame.point with pc := t.frame.point.pc + 1 } = _
    exact branchAt
  let dst := CoreToFullSsa.slot piece.site.entry.params.val cond
  have away : ∀ a : ssa.ValId, a.val < piece.state.val_types.val.length →
      dst ≠ CoreToFullSsa.slot piece.site.entry.params.val a := by
    intro a small same
    have eq := CoreToFullSsa.slot_injective _ same
    rw [← eq, condNum] at small
    omega
  suffices arm : ∃ (values : List (Nat × FullVal)) (landing : Frame) (count : Nat),
      (if passes then yes else no).arguments.mapM (fun (slot, operand) =>
        (operand.read (t.frame.regs.write dst (.bool passes))).map (slot, ·)) = some values ∧
      LandingPrefixAt program ((t.withRegs (values.foldl (fun rs (slot, value) => rs.write slot value)
        (t.frame.regs.write dst (.bool passes)))).atPc (if passes then yes else no).target).frame landing count ∧
      (FrameSite core (s.atPc (if passes then s.frame.point.pc + 1 else failure)).frame landing ∨
        PendingLanding core program (s.atPc (if passes then s.frame.point.pc + 1 else failure)).frame landing ∨
        PendingBlockLabel core (s.atPc (if passes then s.frame.point.pc + 1 else failure)).frame landing ∨
        PendingPieces core (s.atPc (if passes then s.frame.point.pc + 1 else failure)).frame landing) by
    obtain ⟨values, landing, count, readEdge, path, destination⟩ := arm
    obtain ⟨_, raw, _, t', ran, observed, span, agrees⟩ :=
      matched_guard_landing_process runtime source program s t (LiftBranchTrace.Prefix.refl runtime program t)
        sourceStep testAt shape branchReady targetRead eval readEdge path destination saved processes
    rw [ran] at step
    cases step
    exact ⟨raw, t', observed, .emitted span, agrees, trivial⟩
  cases passes with
  | false =>
    let regsW := t.frame.regs.write dst (.bool false)
    have keptRegs : ∀ a : ssa.ValId, a.val < piece.state.val_types.val.length →
        regsW (CoreToFullSsa.slot piece.site.entry.params.val a) =
          t.frame.regs (CoreToFullSsa.slot piece.site.entry.params.val a) := by
      intro a small
      show (t.frame.regs.write dst (.bool false)) _ = _
      unfold RegFile.write
      rw [if_neg (away a small)]
    obtain ⟨pc, destination, final, dense, writes, pcAt, destRow, reached, denseRank, finalAt, finalParams,
      writesRead, landingAll, pending⟩ :=
      failLands tested failureB failureArgs regsW testedRegs testedParams testedLabels testedNumbers targeted
        ⟨1, by rw [rawTerm]; rfl⟩ keptRegs
    have newNoEq : newNo.val = dense.val := (noRank _ destRow reached).trans denseRank.symm
    have noShape : no = ⟨CoreToFullSsa.blockPc piece.site.fn piece.site.base dense.val,
        (final.params.val.zip failureArgs.val).map (fun (d, a) =>
          (CoreToFullSsa.slot piece.site.entry.params.val d, CoreToFullSsa.operand piece.site.entry.params.val a))⟩ := by
      unfold CoreToFullSsa.edge at noEdgeT
      obtain ⟨b, bAt, h⟩ := Option.bind_eq_some_iff.mp noEdgeT
      rw [newNoEq, finalAt] at bAt
      obtain rfl := Option.some.inj bAt
      split at h
      · obtain rfl := Option.some.inj h
        rw [newNoEq]
      · cases h
    have pcEq : pc = failure := Option.some.inj (pcAt.symm.trans failPc)
    subst pcEq
    refine ⟨writes, _, _, ?_, landingAll _ ?_, .inr (.inr (.inl ?_))⟩
    · simp only [Bool.false_eq_true, ite_false]
      rw [noShape, finalParams]
      exact writesRead
    · simp only [Bool.false_eq_true, ite_false, State.atPc, State.withRegs]
      rw [noShape, piece.targetPc]
    · have sourceEq : (s.atPc (if false = true then s.frame.point.pc + 1 else pc)).frame =
          { s.frame with point := ⟨s.frame.point.modAtom, pc⟩ } := rfl
      rw [sourceEq]
      convert pending using 2
      all_goals rfl
  | true =>
    let u : Frame := (t.withRegs (t.frame.regs.write dst (.bool true))).frame
    have registers : LiftFrame.RegistersAgree next piece.site.entry.params.val
        (s.atPc (s.frame.point.pc + 1)).frame.regs u.regs := by
      have outside : ∀ (j : Nat) (id : ssa.ValId), piece.state.regs.val[j]? = some (some id) →
          dst ≠ CoreToFullSsa.slot piece.site.entry.params.val id :=
        fun j id bound => away id (piece.bindingsBelow j id bound)
      refine (registers_retarget piece.registers (fun j id bound => ?_)).transport (by rw [nextRegs]) nextLay
      show (t.frame.regs.write dst (.bool true)) _ = _
      unfold RegFile.write
      rw [if_neg (outside j id bound)]
    have sized : LiftFrame.RegistersSized next := by
      have w := piece.registerWidth
      unfold LiftFrame.RegistersSized at w ⊢
      rw [nextRegs, nextLay]
      exact w
    have handlers : FrameHandlersAgree piece.site.context next (s.atPc (s.frame.point.pc + 1)).frame u := by
      have h := piece.handlers
      unfold FrameHandlersAgree at h ⊢
      rw [nextHstack]
      exact h
    have snapshot : (s.atPc (s.frame.point.pc + 1)).frame.regs 2048 =
        u.regs (CoreToFullSsa.slot piece.site.entry.params.val piece.context) := by
      show s.frame.regs 2048 = (t.frame.regs.write dst (.bool true)) _
      unfold RegFile.write
      rw [if_neg (away _ piece.context_old)]
      exact piece.snapshot
    have sourceMod : (s.atPc (s.frame.point.pc + 1)).frame.point.modAtom = piece.site.context.modAtom := by
      show s.frame.point.modAtom = _
      rw [piece.sourcePoint]
      exact piece.site.sourceMod
    have readEdge : (if true then yes else no).arguments.mapM (fun (slot, operand) =>
        (operand.read (t.frame.regs.write dst (.bool true))).map (slot, ·)) = some [] := by
      rw [yesShape]; rfl
    have landingFrame : ∀ dense : U32, newYes.val = dense.val →
        ((t.withRegs (([] : List (Nat × FullVal)).foldl (fun rs (slot, v) => rs.write slot v)
          (t.frame.regs.write dst (.bool true)))).atPc (if true then yes else no).target).frame =
        { u with point := ⟨piece.site.fn.mod_atom.val, CoreToFullSsa.blockPc piece.site.fn piece.site.base dense.val⟩ } := by
      intro dense sameNumber
      rw [yesShape, ← sameNumber]
      simp only [State.atPc, State.withRegs, List.foldl_nil, ite_true, u]
      rw [piece.targetPc]
    by_cases more : k'.val < piece.commands.val.length
    · obtain ⟨dense, _, _, denseRank, _, path, destination⟩ :=
        piece.fresh projected unique fits stopAt within commandRun rest dispatch more moved contAt contEmpty contVal
          contReached (s' := (s.atPc (s.frame.point.pc + 1)).frame) (u := u)
          (by
            show (⟨s.frame.point.modAtom, s.frame.point.pc + 1⟩ : Point) = _
            rw [piece.sourcePoint]
            simp [Nat.add_assoc])
          registers sized handlers snapshot
      exact ⟨[], _, _, readEdge, by rw [landingFrame dense (newYesRank.trans denseRank.symm)]; exact path,
        .inr (.inr (.inr (by simpa using destination)))⟩
    · cases rest with
      | cons inside _ _ => exact absurd inside more
      | nil =>
        have offsets : piece.site.context.offsets[piece.site.bytecode.val + 1]? =
            some (s.atPc (s.frame.point.pc + 1)).frame.point.pc := by
          rcases lastPc with known | early
          · exact known
          · exact absurd early more
        obtain ⟨dense, _, _, denseRank, _, path, destination⟩ :=
          piece.fresh_finish projected unique fits stopAt within dispatch moved contAt contEmpty contReached
            (s' := (s.atPc (s.frame.point.pc + 1)).frame) (u := u) offsets sourceMod registers sized handlers
        exact ⟨[], _, _, readEdge, by rw [landingFrame dense (newYesRank.trans denseRank.symm)]; exact path,
          .inl (by simpa using destination)⟩

/-- **A `bs_match`'s effect lists its fail label.** `effect_of` pushes the fail label first; the
context use and the command loop (`effect_of_loop51`: command widths, defined registers) keep the
edges. -/
theorem bs_match_edges {st : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (isMatch : ins.opcode = 182#u16)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of st input j = ok (.Ok e0))
    {a : beam.BeamArg} {label : U32} (failArg : ins.args.val[0]? = some a)
    (labelOf : BeamcCore.Lift.ssa.lift.label_of a = ok label) : label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  rw [isMatch] at run
  reduce_at run
  obtain ⟨a0, a0At, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨target, targetRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨v, push, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨e1, used, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  have kept : e0.edges = e1.edges := by
    unfold FnLift.effect_of_loop51 at run
    have post := BeamcProofs.Opt.Escape.loop_success _ (fun x => x.1.edges = e1.edges)
      (fun y => ∀ e', y = .Ok e' → e'.edges = e1.edges) ?_ ?_ _ _ rfl run
    · exact post e0 rfl
    · rintro ⟨cur, kc⟩ ⟨next, kn⟩ held step
      simp only [FnLift.effect_of_loop51.body] at step
      split at step
      · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨cf, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases cf with
        | Continue val =>
          simp only at step
          obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          split at step
          · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            cases Result.ok_injective step
          · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨e2, defined, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
            split at defined
            · obtain ⟨_, _, defined⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp defined
              exact (BeamcProofs.Top.LiftB0MapSite.def_arg_edges defined).trans held
            · cases Result.ok_injective defined
              exact held
        | Break residual =>
          simp only at step
          obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
      · cases Result.ok_injective step
    · rintro ⟨cur, kc⟩ y held step e' isOk
      simp only [FnLift.effect_of_loop51.body] at step
      split at step
      · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨cf, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases cf with
        | Continue val =>
          simp only at step
          obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          split at step
          · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
            cases isOk
          · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            cases Result.ok_injective step
        | Break residual =>
          simp only at step
          obtain ⟨r1, residualRun, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
          subst isOk
          obtain ⟨_, bad⟩ := LiftCloseFields.residual_err residualRun
          cases bad
      · obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
        cases isOk
        exact held
  have same : a = a0 := by
    obtain ⟨inside, a0Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a0At
    have h : ins.args.val[(0#usize).val]? = some a0 := by rw [List.getElem?_eq_getElem inside, a0Val]
    change ins.args.val[0]? = some a0 at h
    rw [h] at failArg
    exact (Option.some.inj failArg).symm
  subst same
  obtain rfl := Result.ok_injective (labelOf.symm.trans targetRun)
  rw [kept, BeamcProofs.Top.LiftB0MapSite.use_arg_edges used]
  change label ∈ v.val
  rw [BeamcProofs.Ssa.push_ok _ _ _ push]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- A run of `bs_match` commands keeps the tables emission only reads, the block tables and the
handler stack. -/
theorem BsMatchCommands.tables {input : LiftInput} {commands : Slice beam.BeamArg} {context : ssa.ValId}
    {fail : U32} {index : Usize} {first last : FnLift × Usize} {n : Nat}
    (chain : BsMatchCommands input commands context fail index first n last) :
    LiftEmissionEffects.effectTable last.1 = LiftEmissionEffects.effectTable first.1 ∧
      LiftBoundsFields.effectTable last.1 = LiftBoundsFields.effectTable first.1 ∧
      LiftStackFields.effectTable last.1 = LiftStackFields.effectTable first.1 := by
  induction chain with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ step _ ih =>
    exact ⟨ih.1.trans (LiftEmissionEffects.Worker.lift_bs_match_command _ _ _ _ _ _ _ _ step),
      ih.2.1.trans (LiftBoundsFields.Worker.lift_bs_match_command _ _ _ _ _ _ _ _ step),
      ih.2.2.trans (LiftStackFields.Worker.lift_bs_match_command _ _ _ _ _ _ _ _ step)⟩

/-- **The piece's cursor keeps the instruction start's tables**: the context read and the lifted
commands write no block table, parameter-register table, layout or handler stack. -/
theorem MatchPiecePlacement.tables {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) :
    piece.state.label_block = piece.site.state.label_block ∧ piece.state.ssa_of = piece.site.state.ssa_of ∧
      piece.state.bstart = piece.site.state.bstart ∧ piece.state.param_regs = piece.site.state.param_regs ∧
      piece.state.lay = piece.site.state.lay ∧ piece.state.hstack = piece.site.state.hstack := by
  obtain ⟨effects, bounds, stack⟩ := piece.emitted.tables
  have readEffects := LiftEmissionEffects.Worker.read _ _ _ _ _ piece.contextRead
  have readBounds := LiftBoundsFields.Worker.read _ _ _ _ _ piece.contextRead
  have readStack := LiftStackFields.Worker.read _ _ _ _ _ piece.contextRead
  have e := effects.trans readEffects
  have b := bounds.trans readBounds
  have h := stack.trans readStack
  simp only [LiftEmissionEffects.effectTable, LiftBoundsFields.effectTable, LiftStackFields.effectTable,
    Prod.mk.injEq] at e b h
  exact ⟨b.2.2.1, e.2.2.2.2.2.1, e.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2.2.1, h⟩

/-- **④: the fail label of a piece lands** (`edge_label_landing` at a piece, over `edge_label_row`).
The fail label names a block of the piece's state with its SSA number and the production edge
arguments; the instruction start's tables are the piece's (`tables`), so the label resolves, the
handler analysis recorded the piece's stack at the label's block (the `bs_match` effect lists the fail
label), and the edge from the piece's row lands at the pending label block. The arguments read
(`edge_args_read_row` at the piece's state). -/
theorem MatchPiecePlacement.fail_lands {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram}
    [ProgOf core] {real : BeamcProofs.Top.LiftHopGeneric.RealLift core} {program : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {s t : Frame} (piece : MatchPiecePlacement core s t)
    (setting : BeamcProofs.Top.LiftHopGeneric.Setting runtime core real program folded)
    (codeFits : BeamcProofs.Top.LiftHopGeneric.F0CodeFits real)
    (enteredAll : BeamcProofs.Top.LiftHopGeneric.PlacementEntered)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop) :
    piece.FailLands program := by
  intro tested failure failureArgs regs testedRegs testedParams testedLabels testedNumbers targeted
    ⟨k, edgeAt⟩ kept
  obtain ⟨labelsP, numbersP, startsP, paramsP, layP, stackP⟩ := piece.tables
  obtain ⟨dest, named, numbered, present, edge⟩ := BeamcProofs.Top.LiftB0Arms.target_label_edge targeted
  have edgeP : FnLift.edge_args piece.state piece.site.lifted.input dest none piece.site.bytecode =
      ok (.Ok failureArgs) := BeamcProofs.Top.LiftB0Arms.edge_args_congr testedRegs testedParams edge
  have namedS : LiftHandlerAnalysis.LabelBlock piece.site.state piece.fail dest := by
    obtain ⟨number, at_, ne, eq⟩ := named
    exact ⟨number, by rw [← labelsP, ← testedLabels]; exact at_, ne, eq⟩
  have numberedS : piece.site.state.ssa_of.val[dest.val]? = some failure := by
    rw [← numbersP, ← testedNumbers]; exact numbered
  -- the label's source pc and the recorded stack
  have member := BeamcProofs.Top.LiftHopGeneric.placement_module_mem setting piece.site
  have width := piece.site.bstart_width (codeFits _ member)
  obtain ⟨p, ins, pc, startAt, code, op, pcAt, nextAt, resolved⟩ :=
    BeamcProofs.Top.LiftHopGeneric.label_pc setting piece.site namedS width
  obtain ⟨st0, entered⟩ := enteredAll core piece.site
  have listed : ∀ (st : FnLift) (e0 : BeamcCore.Lift.ssa.lift.Eff),
      FnLift.effect_of st piece.site.lifted.input piece.site.bytecode = ok (.Ok e0) → piece.fail ∈ e0.edges.val :=
    fun _ _ run => bs_match_edges piece.fetched piece.opcode run (by rw [piece.arguments]; rfl) piece.failLabel
  have stackAt := BeamcProofs.Top.LiftHopGeneric.effect_edge_stack piece.site width entered stopAt within
    piece.fetched (by rw [piece.opcode]; decide) (by rw [piece.opcode]; decide) listed namedS
  -- the destination row
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup :=
    BeamcProofs.Top.LiftHopGeneric.uniqueIds core real
  have located : CoreToFullSsa.ModuleFunctionAt core piece.site.fn piece.site.base :=
    LiftSsaExt.module_function_at_of_callee unique piece.site.linked
  have reached := piece.term_edge_reached edgeAt
  obtain ⟨destination, destRow⟩ := piece.site.numbered_row numberedS present
  have arity := piece.site.row_edge_arity setting.links located piece.originalAt piece.reachable edgeAt reached
    destRow
  have room : dest.val < piece.site.state.bstart.val.length := (List.getElem?_eq_some_iff.mp startAt).1
  obtain ⟨destState, label, bytecode, before, destEmission, indexEq, labelAt, startsEq, numberedD, fresh, empty,
    destSized, beforeParams⟩ := piece.site.next_block_start room numberedS present destRow
  have labelEq : label = p := by
    rw [startsEq] at labelAt
    exact Option.some.inj (labelAt.symm.trans startAt)
  subst labelEq
  obtain ⟨dense, final, _, _, rankEq, finalRow, finalParams, finalInstrs, movedLen⟩ :=
    piece.site.target_landing destRow reached
  have distinctParams : before.params.val.Nodup := by
    rw [beforeParams]
    refine BeamcProofs.Top.LiftHopGeneric.entryLift_paramsDistinct piece.site.lifted ?_ failure.val destination
      destRow
    have := piece.site.lifted.fits.1
    simp [U32.max, U32.numBits]
    omega
  -- the piece's relations with the edge's register file
  have registersR : LiftFrame.RegistersAgree piece.state piece.site.entry.params.val s.regs regs :=
    registers_retarget piece.registers fun j id bound => kept id (piece.bindingsBelow j id bound)
  obtain ⟨writes, readOk⟩ := BeamcProofs.Top.LiftHopGeneric.mapM_read_some (t := { t with regs := regs })
    piece.site.entry.params.val destination.params.val failureArgs.val
    (edge_args_read_row piece.site.lifted registersR piece.registerWidth edgeP)
  obtain ⟨_, blockIn, _, start, _, path, _, _, _, started, walked, _, _⟩ := _root_.id destEmission
  have entries : destState.entry_state = piece.site.lifted.start.entry_state :=
    (LiftEmissionEffects.emission_frame walked).entries.trans
      ((LiftEmissionEffects.block_start_frame started).entries.trans
        (LiftEmissionEffects.function_emission_frame path).entries)
  have entryStack : destState.entry_state.val[dest.val]? = some (some piece.state.hstack) := by
    rw [entries, stackP]; exact stackAt
  -- the piece's relations with the edge's register file
  have frame := piece.site.lifted.emitsIn_frame piece.site.emission
  let tLanding : Frame :=
    { t with
      point := ⟨piece.site.fn.mod_atom.val, CoreToFullSsa.blockPc piece.site.fn piece.site.base dense.val +
        (final.instrs.val.length - destination.instrs.val.length)⟩
      regs := writes.foldl (fun rs (slot, value) => rs.write slot value) regs }
  have pending : PendingBlockLabel core { s with point := ⟨s.point.modAtom, pc⟩ } tLanding :=
    piece.site.edge_label_row (s := s) (t := { t with regs := regs }) (st := piece.state)
      (paramsP.trans frame.1) (layP.trans frame.2.2) registersR piece.handlers
      (by rw [piece.sourcePoint]; exact piece.site.sourceMod)
      (sLabel := { s with point := ⟨s.point.modAtom, pc⟩ }) (tLanding := tLanding)
      piece.site.lifted.rows edgeP destEmission labelAt indexEq numberedD fresh empty destRow reached entryStack
      destSized distinctParams (by rw [beforeParams]; exact arity) (by rw [beforeParams]; exact readOk) pcAt
      nextAt code op rfl rfl
      (by
        intro dense' final' rank' finalAt'
        change dense'.val = LiftNumbering.reachableRank piece.site.visited.val failure.val at rank'
        change piece.site.fn.blocks.val[dense'.val]? = some final' at finalAt'
        have denseEq : dense' = dense := UScalar.eq_of_val_eq (by rw [rank', rankEq])
        subst denseEq
        rw [finalRow] at finalAt'
        obtain rfl := Option.some.inj finalAt'
        rfl)
      rfl rfl
  exact ⟨pc, destination, final, dense, writes, resolved, destRow, reached, rankEq, finalRow, finalParams, readOk,
    fun frame at_ => header_landing setting.links piece.site.lifted.installed located finalRow finalInstrs movedLen
      frame at_, pending⟩

end BeamcProofs.Sim.BeamToSsa.LiftMixed
