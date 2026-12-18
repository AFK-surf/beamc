import BeamcProofs.Top.LiftExTrampoline
import BeamcProofs.Sim.BeamToSsa.LiftCatchEdge
import BeamcProofs.Top.LiftHopF0EntryRow
import BeamcProofs.Top.LiftReadPrefix
import BeamcProofs.Top.LiftHopSharedFacts

/-! Exceptions/try lift side, the catch landing (Front C): a raise under an active catch handler
leaves through the lifter's catch trampoline (`FnLift.exc_edge`, catch branch): a fresh row that
reads the catch value into a fresh name `v` (`CatchValue`) and jumps to the handler label's block
with `v` passed for X0 (`edge_args … (some v)`). -/

namespace BeamcProofs.Top.LiftExLanding

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- `edge_args` reads only the register map and the block parameter registers, for any X0. -/
theorem edge_args_congr_x0 {a b : FnLift} {input : LiftInput} {dest index : Usize} {x0 : Option ssa.ValId}
    {args : alloc.vec.Vec ssa.ValId} (regs : a.regs = b.regs) (params : a.param_regs = b.param_regs)
    (run : FnLift.edge_args a input dest x0 index = ok (.Ok args)) :
    FnLift.edge_args b input dest x0 index = ok (.Ok args) := by
  unfold FnLift.edge_args at run ⊢
  rw [← regs, ← params]
  exact run

/-- **`FnLift.exc_edge` under a catch row** appends one fresh parameterless row reading the catch
value into a fresh name `v` and jumping to the label's block with the edge arguments read with `v`
in X0; it adds the row and `v`'s type, nothing else. -/
theorem exc_edge_catch {pre post : FnLift} {input : LiftInput} {at' : Usize} {fail : ssa.BlockId}
    {row : U32 × U32 × Bool} (top : pre.hstack.val.getLast? = some row) (isCatch : row.2.2 = true)
    (run : FnLift.exc_edge pre input at' = ok (.Ok (some fail), post))
    (fits : pre.blocks.val.length < 2 ^ 32) (typesFit : pre.val_types.val.length < 2 ^ 32) :
    ∃ (dest : Usize) (id : U32) (v : ssa.ValId) (args dsts : alloc.vec.Vec ssa.ValId) (trow : ssa.SsaBlock),
      LiftHandlerAnalysis.LabelBlock pre row.2.1 dest ∧ pre.ssa_of.val[dest.val]? = some id ∧
      id ≠ BeamcCore.Lift.ssa.program.NONE ∧ v.val = pre.val_types.val.length ∧
      FnLift.edge_args pre input dest (some v) at' = ok (.Ok args) ∧
      fail.val = pre.blocks.val.length ∧
      post = { pre with blocks := post.blocks, val_types := post.val_types } ∧
      post.val_types.val = pre.val_types.val ++ [.Term] ∧
      post.blocks.val = pre.blocks.val ++ [trow] ∧ trow.params.val = [] ∧ dsts.val = [v] ∧
      trow.instrs.val = [.Prim dsts .CatchValue (alloc.vec.Vec.new ssa.ValId) none] ∧
      trow.term = .Jump id args := by
  obtain ⟨y, lab, isCatch'⟩ := row
  change isCatch' = true at isCatch
  subst isCatch
  have nonempty : pre.hstack.val ≠ [] := by
    intro empty
    rw [empty] at top
    cases top
  have last : pre.hstack.val[pre.hstack.val.length - 1]? = some (y, lab, true) := by
    rw [List.getLast?_eq_getElem?] at top
    exact top
  unfold FnLift.exc_edge at run
  simp only [alloc.vec.Vec.is_empty, bind_ok] at run
  split at run
  · rename_i empty
    exact absurd (by simpa using empty) nonempty
  obtain ⟨i1, sub, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨y', lab', isCatch'⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [uncurry_apply_pair] at run
  have subVal : i1.val = pre.hstack.val.length - 1 := by
    have h := UScalar.sub_equiv (alloc.vec.Vec.len pre.hstack) 1#usize
    rw [sub] at h
    have index := h.2.1
    change pre.hstack.val.length = i1.val + 1 at index
    omega
  obtain ⟨bound, readAt⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
  have e := List.getElem?_eq_getElem bound
  rw [← readAt, subVal, last] at e
  have h := Option.some.inj e
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  simp only [ite_true] at run
  obtain ⟨r, blockRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok dest =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨id, idRun, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    rename_i present
    obtain ⟨⟨t, self1⟩, added, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨v, self2⟩, fresh, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨ys, ysRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨self3, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨r1, edgeRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r1 with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok args =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨id', idRun', run⟩ := (bind_eq_ok _ _ _).mp run
      simp only [lift, bind_ok] at run
      obtain ⟨⟨sb, back⟩, updated, run⟩ := (bind_eq_ok _ _ _).mp run
      have same := Result.ok_injective run
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      -- the fresh row
      unfold FnLift.new_block at added
      simp only [lift, bind_ok] at added
      obtain ⟨blocks1, pushed, added⟩ := (bind_eq_ok _ _ _).mp added
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective added)
      have rows1 := BeamcProofs.Ssa.push_ok _ _ _ pushed
      have tVal : (UScalar.cast .U32 (alloc.vec.Vec.len pre.blocks)).val = pre.blocks.val.length := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by simpa using fits)
      have atEnd : (UScalar.cast .Usize (UScalar.cast .U32 (alloc.vec.Vec.len pre.blocks))).val =
          pre.blocks.val.length := by rw [BeamcProofs.Ssa.cast_usize, tVal]
      -- the fresh value
      obtain ⟨shape2, types2, vVal⟩ := BeamcProofs.Top.LiftReadPrefix.new_val_shape fresh (by exact typesFit)
      clear shape2
      unfold FnLift.new_val at fresh
      obtain ⟨types, _, fresh⟩ := (bind_eq_ok _ _ _).mp fresh
      obtain ⟨_, _, fresh⟩ := (bind_eq_ok _ _ _).mp fresh
      simp only [lift, bind_ok] at fresh
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fresh)
      have ysVal : ys.val = [v] := by
        simp only [lift, Std.Array.to_slice, Array.make] at ysRun
        first
          | (rw [← Result.ok_injective ysRun]; rfl)
          | (rw [← Result.ok_injective ysRun])
          | (cases ysRun; rfl)
          | simp_all
      -- the catch-value row
      unfold FnLift.emit_in at emitted
      simp only [lift, bind_ok] at emitted
      obtain ⟨⟨sb0, back0⟩, upd0, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
      obtain ⟨ins, pushed2, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
      obtain rfl := Result.ok_injective emitted
      obtain ⟨inside0, rowEq0, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ upd0
      have rows2 := BeamcProofs.Ssa.push_ok _ _ _ pushed2
      obtain ⟨inside, rowEq, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ updated
      -- the label block's number, read twice
      obtain ⟨_, idEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ idRun
      obtain ⟨_, idEq'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ idRun'
      have idSame : id = id' := idEq.trans idEq'.symm
      subst idSame
      have sb0Eq : sb0 = ssa.SsaBlock.mk (UScalar.cast .U32 (alloc.vec.Vec.len pre.blocks))
          (alloc.vec.Vec.new ssa.ValId) (alloc.vec.Vec.new ssa.SsaInstr) ssa.SsaTerm.Unreachable := by
        rw [rowEq0]
        simp only [rows1, atEnd, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero]
      subst sb0Eq
      have sbEq : sb = ssa.SsaBlock.mk (UScalar.cast .U32 (alloc.vec.Vec.len pre.blocks))
          (alloc.vec.Vec.new ssa.ValId) ins ssa.SsaTerm.Unreachable := by
        rw [rowEq]
        simp only [alloc.vec.Vec.set_val_eq, atEnd, rows1, List.set_append_right _ _ (Nat.le_refl _),
          Nat.sub_self, List.set_cons_zero, List.getElem_append_right (Nat.le_refl _), List.getElem_cons_zero]
      subst sbEq
      refine ⟨dest, id, v, args, alloc.slice.Slice.into_vec ys,
        ssa.SsaBlock.mk (UScalar.cast .U32 (alloc.vec.Vec.len pre.blocks)) (alloc.vec.Vec.new ssa.ValId)
          ins (.Jump id args),
        (LiftHandlerAnalysis.block_of_label_ok blockRun).1, ?_, present, vVal,
        edge_args_congr_x0 rfl rfl edgeRun, tVal, rfl, types2, ?_, rfl, ?_, ?_, rfl⟩
      · rw [idEq]
        exact List.getElem?_eq_getElem _
      · simp only [alloc.vec.Vec.set_val_eq, atEnd, rows1, List.set_append_right _ _ (Nat.le_refl _),
          Nat.sub_self, List.set_cons_zero, List.length_append, List.length_singleton]
      · exact ysVal
      · rw [rows2]
        simp [alloc.slice.Slice.into_vec]

/-- **The linked catch-value row**: a reachable emitted row whose only instruction reads the catch
value lowers, after its compacted row's header, to the catch landing writing `dsts`' slots; its
jump follows (`row_jump_fetch`). -/
theorem row_catch_fetch {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {origin : Nat} {source : ssa.SsaBlock}
    (originAt : site.lifted.emitted.blocks.val[origin]? = some source)
    (originReached : LiftReachability.Reachable site.lifted.emitted.blocks origin)
    {dsts : alloc.vec.Vec ssa.ValId}
    (instrs : source.instrs.val = [.Prim dsts .CatchValue (alloc.vec.Vec.new ssa.ValId) none]) :
    ∃ (dense : U32) (final : ssa.SsaBlock),
      dense.val = LiftNumbering.reachableRank site.visited.val origin ∧
      site.fn.blocks.val[dense.val]? = some final ∧ 1 ≤ final.instrs.val.length ∧
      program.fetch ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val +
        (final.instrs.val.length - 1)⟩ =
        some (.landing .catchHandler (dsts.val.map (CoreToFullSsa.slot site.entry.params.val))) := by
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, final, header, _, rank, remapped, row, _, _, _, instructions⟩ :=
    retained _ _ originAt originReached
  have inside := (List.getElem?_eq_some_iff.mp originAt).1
  have rankEq : dense.val = LiftNumbering.reachableRank site.visited.val origin := by
    rw [rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  obtain ⟨movedWidth, runs⟩ := LiftEdges.remap_instruction_runs remapped.2.2.1
  obtain ⟨updated, movedAt, step⟩ := runs 0 _ (by rw [instrs]; rfl)
  have updatedEq : updated = .Prim dsts .CatchValue (alloc.vec.Vec.new ssa.ValId) none := by
    simp only [ssa.verify.set_instr_edge] at step
    exact (Result.ok_injective step).symm
  subst updatedEq
  obtain ⟨shift, _, kept, finalWidth⟩ := LiftCfgSim.retained_header_instruction header movedAt
  rw [← instructions] at kept finalWidth
  obtain ⟨entry, _, entryAt, _, _, bodyAt⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed located dense.val final row
  rw [site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  obtain ⟨body, translated, fetched⟩ := bodyAt _ _ kept
  have landing := LiftSsaExt.Program.lower_landing (kind := .catchHandler) translated
  subst landing
  have movedOne : moved.instrs.val.length = 1 := by
    have := movedWidth
    rw [instrs] at this
    simpa using this
  refine ⟨dense, final, rankEq, row, by omega, ?_⟩
  have position : final.instrs.val.length - 1 = 0 + shift := by omega
  rw [position]
  exact fetched

private theorem two_le_usize : 2 ≤ Usize.max := by scalar_tac

open BeamcProofs.Top.LiftHopGeneric in
set_option maxHeartbeats 2000000 in
/-- **A raise into an active catch handler lands where `LandingOrigin` says** (`EDGE-LANDS` for a
catch trampoline): the dispatch resolves the exception edge through `FnLift.exc_edge`'s catch
branch, a fresh row reading the catch value into a fresh name `v` and jumping to the handler label's
block with `v` for X0. The analysis recorded the raising stack at the label's block
(`handler_top_entry`, under `TRIM-HANDLER-FREE`). After the row's header the target reads the catch
value; for any value, the jump binds the label block's parameters from a state whose X0 names `v`
(`edge_args_x0`, `agree_x0`), and the label block's header reaches the `PendingBlockLabel` at the
handler's target with the value in X0, the exception caught on both sides. -/
theorem catch_trampoline_lands
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {s t : Frame} (site : FramePlacement core s t)
    {stop : Usize} (sourceStop : site.state.bend.val[site.block.val]? = some stop)
    (inside : site.bytecode.val < stop.val)
    {handler : Handler} {outer : List Handler}
    (active : s.handlers = handler :: outer) (uncaught : s.caught = none)
    (catchKind : handler.kind = .catchHandler)
    {pre post closed : FnLift} {skip : Usize}
    (preRegs : pre.regs = site.state.regs) (preParams : pre.param_regs = site.state.param_regs)
    (preNumbers : pre.ssa_of = site.state.ssa_of)
    (preLabels : pre.label_block = site.state.label_block)
    (preStack : pre.hstack = site.state.hstack)
    (preRows : site.state.blocks.val.length ≤ pre.blocks.val.length)
    (preFits : pre.blocks.val.length < 2 ^ 32) (preTypesPrefix : site.state.val_types.val <+: pre.val_types.val)
    {fail : ssa.BlockId}
    (edgeRun : FnLift.exc_edge pre site.lifted.input site.bytecode = ok (.Ok (some fail), post))
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, closed))
    (postRows : post.blocks.val.length ≤ closed.blocks.val.length)
    (postTypes : post.val_types.val <+: closed.val_types.val)
    (closedRow : closed.blocks.val[fail.val]? = post.blocks.val[fail.val]?) (away : closed.cur ≠ some fail)
    {i : Nat} {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {edge' : ssa.BlockId}
    (emittedAt : site.original.instrs.val[site.prefixRow.instrs.val.length + i]? =
      some (.Prim dsts op args (some fail)))
    (rowAt : site.row.instrs.val[site.offset + i]? = some (.Prim dsts op args (some edge')))
    {edge : LiftSsaExt.ExceptionTarget} (targetIs : LiftSsaExt.exceptionTarget site.fn site.base edge' = some edge)
    (edgeKind : handler.kind = edge.kind)
    {ready : Frame} (readyMod : ready.point.modAtom = site.fn.mod_atom.val)
    (readyHandlers : ready.handlers = t.handlers) (readyCaught : ready.caught = t.caught)
    (kept : ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
      ready.regs (CoreToFullSsa.slot site.entry.params.val a) = t.regs (CoreToFullSsa.slot site.entry.params.val a)) :
    EdgeLands core lifted s ready handler outer edge := by
  have wide : 0 < site.state.lay.nx.val := by
    have := LiftHopGeneric.layoutWide runtime core real lifted folded s t setting site
    omega
  have preTypes := preTypesPrefix.length_le
  have typesFit : pre.val_types.val.length < 2 ^ 32 := by
    obtain ⟨_, _, _, _, _, preToPost⟩ := LiftReachableFrames.exception_edge_fields edgeRun preFits
    obtain ⟨_, _, closedEmission⟩ := site.lifted.emitsIn_successor site.emission site.active sourceStop
      (show site.bytecode < stop from inside) dispatch
    have postFn : post.val_types.val <+: site.fn.val_types.val := by
      rw [site.lifted.types]
      exact postTypes.trans (site.lifted.emitsIn_kept closedEmission).1
    exact lt_of_le_of_lt preToPost.length_le (site.lifted.values_fit postFn)
  have failEdge := FramePlacement.instr_edge_successor site emittedAt (by rfl)
  have member := placement_module_mem setting site
  have width := site.bstart_width (codeFits _ member)
  obtain ⟨st0, entered⟩ := placementEntered core site
  obtain ⟨row, top, handlerRow⟩ := FramePlacement.top_handler site active uncaught
  have isCatch : row.2.2 = true := by
    have kindRow := handlerRow.2.2
    rw [catchKind] at kindRow
    cases flag : row.2.2 with
    | true => rfl
    | false => rw [flag] at kindRow; cases kindRow
  have fits := site.lifted.rows
  have none32 : ssa.verify.NONE.val < 2 ^ 32 := by with_unfolding_all decide
  -- the emitted rows bound the rows of every state on the way
  have closedGrows := (LiftEmissionGrowth.lift_instr_grows dispatch).rows.length_le
  have finalRows : closed.blocks.val.length ≤ site.lifted.emitted.blocks.val.length := by
    obtain ⟨_, _, rest⟩ := site.lifted.emitsIn_successor site.emission site.active sourceStop
      (show site.bytecode < stop from inside) dispatch
    obtain ⟨_, _, blockOut, _, _, _, _, _, suffix, _, _, remaining, last⟩ := rest
    have grown := (LiftEmissionGrowth.emission_steps_grow remaining).trans (LiftEmissionGrowth.block_finish_grows last)
    have tail := (LiftEmissionGrowth.function_steps_grow suffix).2.2.length_le
    have := grown.rows.length_le
    dsimp only at tail this
    omega
  -- the catch trampoline row
  obtain ⟨dest, id, v, args', dsts', trow, namedPre, numberedPre, present, vVal, edgeSome, failVal, _, _,
    postRowsEq, trowParams, dstsVal, trowInstrs, trowTerm⟩ :=
    exc_edge_catch (by rw [preStack]; exact top) isCatch edgeRun preFits typesFit
  have postAt : post.blocks.val[fail.val]? = some trow := by
    rw [postRowsEq, failVal, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have startRows : site.lifted.start.blocks.val.length ≤ site.state.blocks.val.length := by
    obtain ⟨_, blockIn, _, start, _, path, _, _, _, started, before, _, _⟩ := site.emission
    obtain ⟨_, _, _, sameRows⟩ := LiftClosedRows.block_start_cursor started
    have prefixRows := (LiftEmissionGrowth.function_steps_grow path).2.2.length_le
    have walked := (LiftEmissionGrowth.emission_steps_grow before).rows.length_le
    dsimp only at prefixRows walked
    rw [sameRows] at walked
    omega
  have postLen : post.blocks.val.length = pre.blocks.val.length + 1 := by rw [postRowsEq]; simp
  have emittedT : site.lifted.emitted.blocks.val[fail.val]? = some trow := by
    rw [LiftClosedRows.row_final site.lifted site.emission (.inr (by omega)) site.active sourceStop
      (show site.bytecode < stop from inside) dispatch away
      (List.getElem?_eq_some_iff.mp (closedRow.trans postAt)).1
      (by omega), closedRow, postAt]
  -- the label's block, from the site's tables
  have named : LiftHandlerAnalysis.LabelBlock site.state row.2.1 dest := by
    obtain ⟨number, at_, ne, eq⟩ := namedPre
    exact ⟨number, preLabels ▸ at_, ne, eq⟩
  have numbered : site.state.ssa_of.val[dest.val]? = some id := by rw [← preNumbers]; exact numberedPre
  -- reachability: the trampoline through the fail edge, the label block through its jump
  have reachedT : LiftReachability.Reachable site.lifted.emitted.blocks fail.val := .edge site.reachable failEdge
  have reachedL : LiftReachability.Reachable site.lifted.emitted.blocks id.val :=
    .edge reachedT (LiftMixed.jump_successor emittedT trowTerm (by
      rw [trowInstrs]
      have filtered := List.length_filter_le LiftMixed.hasEdge
        [ssa.SsaInstr.Prim dsts' .CatchValue (alloc.vec.Vec.new ssa.ValId) none]
      have big := two_le_usize
      simp only [List.length_singleton] at filtered
      omega))
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  have located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base :=
    LiftSsaExt.module_function_at_of_callee unique site.linked
  have arity : ∀ destination : ssa.SsaBlock, site.lifted.emitted.blocks.val[id.val]? = some destination →
      destination.params.val.length = args'.val.length := fun destination destRow =>
    site.row_edge_arity setting.links located emittedT reachedT (k := 0) (by rw [trowTerm]; rfl) reachedL destRow
  -- the label's stack and source PC
  have stackAt := LiftEdgeProduction.handler_top_entry site width entered sourceStop inside top named
  obtain ⟨p, ins, pc, startAt, code, opcode, pcAt, nextAt, resolved⟩ := label_pc setting site named width
  -- the edge, read in a state whose X0 names `v`
  have regsPos : 0 < site.state.regs.val.length := by
    have := site.registerWidth.1
    omega
  have edgeX0 : FnLift.edge_args { site.state with regs := site.state.regs.set 0#usize (some v) }
      site.lifted.input dest none site.bytecode = ok (.Ok args') := by
    rw [LiftCatchEdge.edge_args_x0 regsPos]
    exact edge_args_congr_x0 preRegs preParams edgeSome
  have older : ∀ (k : Nat) (b : ssa.ValId), site.state.regs.val[k]? = some (some b) → b.val < v.val := by
    intro k b bound
    have := site.lifted.emitsIn_names site.emission k b bound
    simp only [LiftEmissionGrowth.count] at this
    omega
  have sized' : LiftFrame.RegistersSized { site.state with regs := site.state.regs.set 0#usize (some v) } := by
    unfold LiftFrame.RegistersSized
    simp only [alloc.vec.Vec.set_val_eq, List.length_set]
    exact site.registerWidth
  have frame := site.lifted.emitsIn_frame site.emission
  -- the trampoline's compacted block: its header, the catch value, its jump
  obtain ⟨destination, destRow⟩ := site.numbered_row numbered present
  obtain ⟨denseC, finalC, rankC, rowC, oneLe, landingFetch⟩ :=
    row_catch_fetch site setting.links located fits emittedT reachedT trowInstrs
  obtain ⟨denseT, destD, finalT, movedT, headerT, rankT, rowT, instrsT, movedLenT, paramsT, termT, rankD, jumpAt⟩ :=
    site.row_jump_fetch setting.links located fits emittedT reachedT trowTerm destRow reachedL
  have sameDense : denseT = denseC := UScalar.eq_of_val_eq (by rw [rankC, rankT])
  subst sameDense
  rw [rowC] at rowT
  obtain rfl := Option.some.inj rowT
  -- the edge's handler is at the trampoline's compacted block
  obtain ⟨_, updated, new, _, step, newAt, newRank, rowNew, _, _⟩ :=
    site.fetch_edge_instruction setting.links located site.lifted.rows emittedAt emittedT reachedT
  have updatedEq := set_instr_edge_prim step (new := new) (by simpa using newAt)
  subst updatedEq
  rw [rowAt] at rowNew
  have edgeNew : edge' = new := by
    have := Option.some.inj rowNew
    simp only [ssa.SsaInstr.Prim.injEq] at this
    exact Option.some.inj this.2.2.2
  have edgePc : edge.pc = CoreToFullSsa.blockPc site.fn site.base denseT.val := by
    rw [rankT, ← newRank, ← edgeNew]
    rw [LiftSsaExt.exceptionTarget] at targetIs
    cases kindAt : LiftSsaExt.handlerAt site.fn edge' <;> simp [kindAt] at targetIs
    subst targetIs
    rfl
  have target : handler.target = pc := Option.some.inj (handlerRow.2.1.symm.trans resolved)
  have kindEq : handler.kind = edge.handler.kind := edgeKind
  have clear : t.handlers = [] := site.handlers.2.1
  intro exc
  rw [catchKind]
  have tgtEq : LiftSsaExt.handlerLanding ready edge.handler [] exc =
      { t with
        point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base denseT.val⟩
        regs := ready.regs
        caught := some (edge.handler, exc) } := by
    obtain ⟨⟨mod, readyPc⟩, regs, handlers, caught⟩ := ready
    simp only at readyMod readyHandlers readyCaught
    subst readyMod
    simp only [LiftSsaExt.handlerLanding, FullSsa.ExceptionTarget.handler, edgePc, clear]
  have trowLen : trow.instrs.val.length = 1 := by rw [trowInstrs]; rfl
  have headerPath := LiftMixed.header_landing setting.links site.lifted.installed located rowC instrsT movedLenT
    { t with
      point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base denseT.val⟩
      regs := ready.regs
      caught := some (edge.handler, exc) } rfl
  rw [trowLen] at headerPath
  rw [tgtEq]
  refine ⟨{ t with
      point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base denseT.val + (finalC.instrs.val.length - 1)⟩
      regs := ready.regs
      caught := some (edge.handler, exc) },
    CoreToFullSsa.slot site.entry.params.val v,
    ⟨CoreToFullSsa.blockPc site.fn site.base destD.val, (destination.params.val.zip args'.val).map
      (fun (d, a) => (CoreToFullSsa.slot site.entry.params.val d, CoreToFullSsa.operand site.entry.params.val a))⟩,
    ⟨_, headerPath⟩, ?_, ?_, ?_⟩
  · show lifted.fetch ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base denseT.val +
      (finalC.instrs.val.length - 1)⟩ = _
    rw [landingFetch, dstsVal]
    rfl
  · show lifted.fetch ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base denseT.val +
      (finalC.instrs.val.length - 1) + 1⟩ = _
    rw [show CoreToFullSsa.blockPc site.fn site.base denseT.val + (finalC.instrs.val.length - 1) + 1 =
      CoreToFullSsa.blockPc site.fn site.base denseT.val + finalC.instrs.val.length by omega]
    exact jumpAt
  · intro value
    have current := LiftCatchEdge.agree_x0 (value := value) (site.withRegs ready.regs kept).registers older wide
      regsPos
    obtain ⟨destination', final, dense, writes, destRow', _, rankEq, _, _, _, readOk, header, pending⟩ :=
      edge_label_reached_with setting site numbered present current sized' frame.1 frame.2.2 edgeX0 reachedL arity
        stackAt startAt code opcode pcAt nextAt
    rw [destRow] at destRow'
    obtain rfl := Option.some.inj destRow'
    have destDEq : destD = dense := UScalar.eq_of_val_eq (by rw [rankD, rankEq])
    subst destDEq
    refine ⟨writes, { t with
        point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base destD.val +
          (final.instrs.val.length - destination.instrs.val.length)⟩
        regs := writes.foldl (fun rs (slot, value) => rs.write slot value)
          (ready.regs.write (CoreToFullSsa.slot site.entry.params.val v) value)
        caught := some (edge.handler, exc) }, readOk,
      ⟨final.instrs.val.length - destination.instrs.val.length, ?_⟩, ?_⟩
    · exact header _ rfl
    · have caught := PendingBlockLabel.caughtAt pending exc active uncaught kindEq
      have frameEq : ({ ({ s with point := ⟨s.point.modAtom, pc⟩, regs := s.regs.write 0 value } : Frame) with
            handlers := outer
            caught := some (handler, exc) } : Frame) =
          { point := (LiftSsaExt.handlerLanding s handler outer exc).point,
            regs := (LiftSsaExt.handlerLanding s handler outer exc).regs.write 0 value,
            handlers := (LiftSsaExt.handlerLanding s handler outer exc).handlers,
            caught := (LiftSsaExt.handlerLanding s handler outer exc).caught } := by
        simp [LiftSsaExt.handlerLanding, target]
      rw [frameEq] at caught
      exact caught

open BeamcProofs.Top.LiftHopGeneric in
/-- **`EDGE-LANDS`**, for either handler kind: an exception edge that a placed dispatch resolved with
`FnLift.exc_edge` under the site's handler stack lands where `LandingOrigin` says (try:
`exc_edge_lands`, catch: `catch_trampoline_lands`). -/
theorem exc_edge_lands_any (argsRead : EdgeArgsRead)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {s t : Frame} (site : FramePlacement core s t)
    {stop : Usize} (sourceStop : site.state.bend.val[site.block.val]? = some stop)
    (inside : site.bytecode.val < stop.val)
    {handler : Handler} {outer : List Handler}
    (active : s.handlers = handler :: outer) (uncaught : s.caught = none)
    {pre post closed : FnLift} {skip : Usize}
    (preRegs : pre.regs = site.state.regs) (preParams : pre.param_regs = site.state.param_regs)
    (preNumbers : pre.ssa_of = site.state.ssa_of)
    (preLabels : pre.label_block = site.state.label_block)
    (preStack : pre.hstack = site.state.hstack)
    (preRows : site.state.blocks.val.length ≤ pre.blocks.val.length)
    (preFits : pre.blocks.val.length < 2 ^ 32) (preTypesPrefix : site.state.val_types.val <+: pre.val_types.val)
    {fail : ssa.BlockId}
    (edgeRun : FnLift.exc_edge pre site.lifted.input site.bytecode = ok (.Ok (some fail), post))
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, closed))
    (postRows : post.blocks.val.length ≤ closed.blocks.val.length)
    (postTypes : post.val_types.val <+: closed.val_types.val)
    (closedRow : closed.blocks.val[fail.val]? = post.blocks.val[fail.val]?) (away : closed.cur ≠ some fail)
    {i : Nat} {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {edge' : ssa.BlockId}
    (emittedAt : site.original.instrs.val[site.prefixRow.instrs.val.length + i]? =
      some (.Prim dsts op args (some fail)))
    (rowAt : site.row.instrs.val[site.offset + i]? = some (.Prim dsts op args (some edge')))
    {edge : LiftSsaExt.ExceptionTarget} (targetIs : LiftSsaExt.exceptionTarget site.fn site.base edge' = some edge)
    (edgeKind : handler.kind = edge.kind)
    {ready : Frame} (readyMod : ready.point.modAtom = site.fn.mod_atom.val)
    (readyHandlers : ready.handlers = t.handlers) (readyCaught : ready.caught = t.caught)
    (kept : ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
      ready.regs (CoreToFullSsa.slot site.entry.params.val a) = t.regs (CoreToFullSsa.slot site.entry.params.val a)) :
    EdgeLands core lifted s ready handler outer edge := by
  cases kind : handler.kind with
  | tryHandler =>
    exact exc_edge_lands argsRead setting codeFits site sourceStop inside active uncaught kind
      preRegs preParams preNumbers preLabels preStack preRows edgeRun dispatch postRows closedRow away
      emittedAt rowAt targetIs edgeKind readyMod readyHandlers readyCaught kept
  | catchHandler =>
    exact catch_trampoline_lands setting codeFits site sourceStop inside active uncaught kind
      preRegs preParams preNumbers preLabels preStack preRows preFits preTypesPrefix edgeRun dispatch postRows
      postTypes closedRow away emittedAt rowAt targetIs edgeKind readyMod readyHandlers readyCaught kept

end BeamcProofs.Top.LiftExLanding
