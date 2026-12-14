import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftTrampolineLanding


/-! Exceptions/try lift side, the landing (Front C): where a caught exception continues in the
target. A raise under an active try handler leaves through the lifter's trampoline for the
handler's label (`FnLift.exc_edge`), which jumps to the label's block; the analysis recorded the
raising stack there (`LiftEdgeProduction.handler_top_entry`, under `TRIM-HANDLER-FREE`). So the
landing reaches the `PendingBlockLabel` at the handler's label with the exception caught on both
sides (`LandingOrigin`). -/

namespace BeamcProofs.Top.LiftExLanding

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed

open private caughtPayload from BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Ssa (bind_eq_ok)

/-- Silent landing steps read neither the pending exception nor the handler list. -/
theorem LandingPrefixAt.withCaught {program : LiftSsaExt.Program} {first last : Frame} {count : Nat}
    (path : LandingPrefixAt program first last count) (c : Option (Handler × Exception)) :
    LandingPrefixAt program { first with caught := c } { last with caught := c } count := by
  induction path with
  | done frame => exact .done _
  | check fetched _ ih => exact .check fetched ih
  | safepoint fetched _ ih => exact .safepoint fetched ih
  | jump fetched arguments _ ih => exact .jump fetched arguments ih

/-- A placement whose source raises into its innermost handler stays a placement with the
exception caught on both sides: the lifter keeps the handler's row until the landing opcode. -/
def FramePlacement.caughtAt {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {handler handler' : Handler} {outer : List Handler} (exc : Exception)
    (active : s.handlers = handler :: outer) (uncaught : s.caught = none) (kind : handler.kind = handler'.kind) :
    FramePlacement core { s with handlers := outer, caught := some (handler, exc) }
      { t with caught := some (handler', exc) } :=
  { site with
    handlers := ⟨by simpa [uncaught, active] using site.handlers.1, site.handlers.2.1,
      by simp [caughtPayload, kind]⟩ }

/-- `PendingBlockLabel` with the exception caught on both sides. -/
theorem PendingBlockLabel.caughtAt {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (pending : PendingBlockLabel core s t) {handler handler' : Handler} {outer : List Handler} (exc : Exception)
    (active : s.handlers = handler :: outer) (uncaught : s.caught = none) (kind : handler.kind = handler'.kind) :
    PendingBlockLabel core { s with handlers := outer, caught := some (handler, exc) }
      { t with caught := some (handler', exc) } := by
  obtain ⟨site, index, instruction, startAt, next, pcAt, code, opcode⟩ := pending
  exact ⟨FramePlacement.caughtAt site exc active uncaught kind, index, instruction, startAt, next, pcAt, code, opcode⟩

open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Top.LiftHopGeneric

/-- The source's innermost handler is the top row of the placement's stack, whose label names the
handler's target. -/
theorem FramePlacement.top_handler {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {handler : Handler} {outer : List Handler}
    (active : s.handlers = handler :: outer) (uncaught : s.caught = none) :
    ∃ row : U32 × U32 × Bool, site.state.hstack.val.getLast? = some row ∧ HandlerRow site.context handler row := by
  have rows := site.handlers.1
  rw [uncaught, active] at rows
  simp only [Option.map_none, Option.toList_none, List.nil_append] at rows
  cases reversed : site.state.hstack.val.reverse with
  | nil =>
    rw [reversed] at rows
    cases rows
  | cons row rest =>
    rw [reversed] at rows
    refine ⟨row, ?_, (List.forall₂_cons.mp rows).1⟩
    rw [List.getLast?_eq_head?_reverse, reversed]
    rfl

set_option maxHeartbeats 1600000 in
/-- **A raise into an active try handler lands where `LandingOrigin` says** (`EDGE-LANDS` for a
try trampoline): the dispatch resolves the exception edge through `FnLift.trampoline` for the top
row's label; the analysis recorded the raising stack at that label's block
(`handler_top_entry`, under `TRIM-HANDLER-FREE`), so the trampoline's jump and the block header
reach the `PendingBlockLabel` at the handler's target, with the exception caught on both sides.
`ready` is the target frame at the raising instruction: the site's frame with registers that keep
the site's allocated values, at the edge's block in the same module. -/
theorem try_trampoline_lands (argsRead : EdgeArgsRead)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {s t : Frame} (site : FramePlacement core s t)
    {stop : Usize} (sourceStop : site.state.bend.val[site.block.val]? = some stop)
    (inside : site.bytecode.val < stop.val)
    {handler : Handler} {outer : List Handler}
    (active : s.handlers = handler :: outer) (uncaught : s.caught = none) (tryKind : handler.kind = .tryHandler)
    {row : U32 × U32 × Bool} (top : site.state.hstack.val.getLast? = some row)
    {pre post closed : FnLift} {skip : Usize}
    (preRegs : pre.regs = site.state.regs) (preParams : pre.param_regs = site.state.param_regs)
    (preNumbers : pre.ssa_of = site.state.ssa_of)
    (preLabels : pre.label_block = site.state.label_block)
    (preRows : site.state.blocks.val.length ≤ pre.blocks.val.length)
    {fail : ssa.BlockId}
    (run : FnLift.trampoline pre site.lifted.input row.2.1 site.bytecode = ok (.Ok fail, post))
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, closed))
    (postRows : post.blocks.val.length ≤ closed.blocks.val.length)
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
  have failEdge := FramePlacement.instr_edge_successor site emittedAt (by rfl)
  have member := placement_module_mem setting site
  have width := site.bstart_width (codeFits _ member)
  obtain ⟨st0, entered⟩ := placementEntered core site
  obtain ⟨pc, dense, landing, count, pcAt, rank, ⟨trow, trowAt, _⟩, reachT, _, _, path, pending⟩ :=
    trampoline_landing_core argsRead setting codeFits site sourceStop inside
      (fun _ named => LiftEdgeProduction.handler_top_entry site width entered sourceStop inside top named)
      preRegs preParams preNumbers preLabels preRows run dispatch postRows closedRow away failEdge ready.regs kept
  -- the edge's handler is at the trampoline's compacted block
  obtain ⟨_, updated, new, _, step, newAt, newRank, rowNew, _, _⟩ :=
    site.fetch_edge_instruction setting.links
      (LiftSsaExt.module_function_at_of_callee (uniqueIds core real) site.linked) site.lifted.rows emittedAt trowAt reachT
  have updatedEq := set_instr_edge_prim step (new := new) (by simpa using newAt)
  subst updatedEq
  rw [rowAt] at rowNew
  have edgeNew : edge' = new := by
    have := Option.some.inj rowNew
    simp only [ssa.SsaInstr.Prim.injEq] at this
    exact Option.some.inj this.2.2.2
  have edgePc : edge.pc = CoreToFullSsa.blockPc site.fn site.base dense.val := by
    rw [rank, ← newRank, ← edgeNew]
    rw [LiftSsaExt.exceptionTarget] at targetIs
    cases kindAt : LiftSsaExt.handlerAt site.fn edge' <;> simp [kindAt] at targetIs
    subst targetIs
    rfl
  obtain ⟨row', top', handlerRow⟩ := FramePlacement.top_handler site active uncaught
  obtain rfl : row' = row := Option.some.inj (top'.symm.trans top)
  have target : handler.target = pc := Option.some.inj (handlerRow.2.1.symm.trans pcAt)
  intro exc
  have kindEq : handler.kind = edge.handler.kind := edgeKind
  have pendingCaught := PendingBlockLabel.caughtAt pending exc active uncaught kindEq
  have pathCaught := LandingPrefixAt.withCaught path (some (edge.handler, exc))
  have frameEq : LiftSsaExt.handlerLanding ready edge.handler [] exc =
      { t with point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val⟩, regs := ready.regs, caught := some (edge.handler, exc) } := by
    obtain ⟨⟨mod, readyPc⟩, regs, handlers, caught⟩ := ready
    simp only at readyMod readyHandlers readyCaught
    subst readyMod
    have clear : t.handlers = [] := site.handlers.2.1
    simp only [LiftSsaExt.handlerLanding, FullSsa.ExceptionTarget.handler, edgePc, clear]
  rw [tryKind]
  show ∃ landing', LandingPrefix lifted _ landing' ∧ PendingBlockLabel core _ landing'
  refine ⟨{ landing with caught := some (edge.handler, exc) }, ⟨count, ?_⟩, ?_⟩
  · rw [frameEq]
    exact pathCaught
  · rw [show LiftSsaExt.handlerLanding s handler outer exc =
        { s with point := ⟨s.point.modAtom, pc⟩, handlers := outer, caught := some (handler, exc) } by
      simp [LiftSsaExt.handlerLanding, target]]
    exact pendingCaught

/-- **`FnLift.exc_edge` under a try row** is the trampoline for the top row's label. -/
theorem exc_edge_try {st st' : FnLift} {input : LiftInput} {at' : Usize} {fail : ssa.BlockId}
    {row : U32 × U32 × Bool} (top : st.hstack.val.getLast? = some row) (notCatch : row.2.2 = false)
    (run : FnLift.exc_edge st input at' = ok (.Ok (some fail), st')) :
    FnLift.trampoline st input row.2.1 at' = ok (.Ok fail, st') := by
  obtain ⟨y, lab, isCatch⟩ := row
  change isCatch = false at notCatch
  subst notCatch
  have nonempty : st.hstack.val ≠ [] := by
    intro empty
    rw [empty] at top
    cases top
  have last : st.hstack.val[st.hstack.val.length - 1]? = some (y, lab, false) := by
    rw [List.getLast?_eq_getElem?] at top
    exact top
  unfold FnLift.exc_edge at run
  simp only [alloc.vec.Vec.is_empty, bind_ok] at run
  split at run
  · rename_i empty
    exact absurd (by simpa using empty) nonempty
  · obtain ⟨i1, sub, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨y', lab', isCatch'⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [uncurry_apply_pair] at run
    have subVal : i1.val = st.hstack.val.length - 1 := by
      have h := UScalar.sub_equiv (alloc.vec.Vec.len st.hstack) 1#usize
      rw [sub] at h
      have index := h.2.1
      change st.hstack.val.length = i1.val + 1 at index
      omega
    obtain ⟨bound, readAt⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
    have e := List.getElem?_eq_getElem bound
    rw [← readAt, subVal, last] at e
    have h := Option.some.inj e
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨⟨r, st1⟩, tramp, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok val =>
      simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      obtain rfl := Option.some.inj (core.result.Result.Ok.inj h1)
      exact tramp

/-- **A dispatch that raises with `FnLift.exc_edge` under an active try handler lands where
`LandingOrigin` says** (`EDGE-LANDS`): `pre` is the dispatch's state at the edge lookup (same
registers, tables and stack as the site), the placed row's instruction `ins` carries the edge, and
the dispatch leaves the trampoline row alone. -/
theorem exc_edge_lands (argsRead : EdgeArgsRead)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {s t : Frame} (site : FramePlacement core s t)
    {stop : Usize} (sourceStop : site.state.bend.val[site.block.val]? = some stop)
    (inside : site.bytecode.val < stop.val)
    {handler : Handler} {outer : List Handler}
    (active : s.handlers = handler :: outer) (uncaught : s.caught = none) (tryKind : handler.kind = .tryHandler)
    {pre post closed : FnLift} {skip : Usize}
    (preRegs : pre.regs = site.state.regs) (preParams : pre.param_regs = site.state.param_regs)
    (preNumbers : pre.ssa_of = site.state.ssa_of)
    (preLabels : pre.label_block = site.state.label_block)
    (preStack : pre.hstack = site.state.hstack)
    (preRows : site.state.blocks.val.length ≤ pre.blocks.val.length)
    {fail : ssa.BlockId}
    (edgeRun : FnLift.exc_edge pre site.lifted.input site.bytecode = ok (.Ok (some fail), post))
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, closed))
    (postRows : post.blocks.val.length ≤ closed.blocks.val.length)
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
  obtain ⟨row, top, handlerRow⟩ := FramePlacement.top_handler site active uncaught
  have notCatch : row.2.2 = false := by
    have kindRow := handlerRow.2.2
    rw [tryKind] at kindRow
    cases catchFlag : row.2.2 with
    | false => rfl
    | true => rw [catchFlag] at kindRow; cases kindRow
  have run := exc_edge_try (by rw [preStack]; exact top) notCatch edgeRun
  exact try_trampoline_lands argsRead setting codeFits site sourceStop inside active uncaught tryKind top
    preRegs preParams preNumbers preLabels preRows run dispatch postRows closedRow away
    emittedAt rowAt targetIs edgeKind readyMod readyHandlers readyCaught kept

end BeamcProofs.Top.LiftExLanding
