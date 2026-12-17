import BeamcProofs.Top.LiftExRaise
import BeamcProofs.Top.LiftHopShared
import BeamcProofs.Top.LiftExTrampoline
import BeamcProofs.Top.LiftExCatchTrampoline

/-! Exceptions/try lift side, the caught raises (Front C). Under an active source handler the
lifter emits the raise as a primitive carrying an exception edge; the linked target row is a
`caughtPrimitive` whose handler has the source handler's kind (`CaughtKindAt`, switch-gate row
PLACEMENT-CAUGHT-KIND), so the raise reaches the target through `RaiseTarget.current`. -/

namespace BeamcProofs.Top.LiftExCaught

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Top.LiftReadPrefix (ImmediatesLinked ArgInRange ReadDone)
open BeamcProofs.Top.LiftB0Badmatch
open BeamcProofs.Top.LiftExRaise
open scoped BeamcProofs.Sim.BeamToSsa.LiftF0Rows

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

variable {World : Type}

/-- **A primitive with an exception edge at a placement.** As `FramePlacement.fetch_data_instruction`,
for a `Prim` row that carries an edge: compaction renumbers the edge, the linked row sits at the
same position, and the target fetches its lowering. -/
theorem fetch_prim_edge {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {edge : ssa.BlockId} {i : Nat}
    (emitted : site.original.instrs.val[site.prefixRow.instrs.val.length + i]? =
      some (.Prim dsts op args (some edge))) :
    ∃ (edge' : ssa.BlockId) (body : LiftSsaExt.Block),
      site.row.instrs.val[site.offset + i]? = some (.Prim dsts op args (some edge')) ∧
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op args (some edge')) (CoreToFullSsa.programLink core funIndex) = some body ∧
      program.fetch { t.point with pc := t.point.pc + i } = some body := by
  obtain ⟨visited, _, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, final, header, _, rank, remapped, row, _, _, _, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have inside := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  have finalEq : final = site.row := by
    rw [denseEq, site.rowAt] at row
    exact (Option.some.inj row).symm
  obtain ⟨movedWidth, same⟩ := LiftEdges.remap_instruction_runs remapped.2.2.1
  obtain ⟨updated, movedAt, step⟩ := same _ _ emitted
  obtain ⟨edge', rfl⟩ : ∃ edge', updated = .Prim dsts op args (some edge') := by
    simp only [ssa.verify.set_instr_edge, lift, bind_ok] at step
    first
      | (obtain ⟨e, _, step⟩ := (bind_eq_ok _ _ _).mp step
         exact ⟨e, (Result.ok_injective step).symm⟩)
      | (obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
         obtain ⟨e, _, step⟩ := (bind_eq_ok _ _ _).mp step
         exact ⟨e, (Result.ok_injective step).symm⟩)
  obtain ⟨shift, _, kept, finalWidth⟩ := LiftCfgSim.retained_header_instruction header movedAt
  rw [← instructions, finalEq] at kept finalWidth
  have position : site.prefixRow.instrs.val.length + i + shift = site.offset + i := by
    rw [site.offsetEq, finalWidth, movedWidth]
    omega
  rw [position] at kept
  obtain ⟨entry, _, entryAt, _, _, bodyAt⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed located site.dense.val site.row site.rowAt
  rw [site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  obtain ⟨body, translated, fetched⟩ := bodyAt _ _ kept
  refine ⟨edge', body, kept, translated, ?_⟩
  rw [site.targetPc]
  simpa only [Nat.add_assoc] using fetched

/-- The fixed raise with an edge lowers to a caught `raise error` once its edge is a
parameterless handler block. -/
theorem raise_lowered {program : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {edge : ssa.BlockId} {landing : ssa.SsaBlock} {handler : LiftSsaExt.ExceptionTarget}
    {args dsts : alloc.vec.Vec ssa.ValId} {body : LiftSsaExt.Block}
    (found : f.blocks.val[edge.val]? = some landing) (empty : landing.params.val = [])
    (target : LiftSsaExt.exceptionTarget f base edge = some handler)
    (lowered : program.lowerInstr names f base entry (.Prim dsts (.Raise 2#u64) args (some edge)) link =
      some body) :
    body = .caughtPrimitive (.raise .error) (args.val.map (CoreToFullSsa.operand entry))
      (dsts.val.map (CoreToFullSsa.slot entry)) handler := by
  cases program with
  | reference =>
    simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended =>
    rw [LiftSsaExt.Program.lowerInstr, LiftSsaExt.raise_instruction found empty target] at lowered
    exact (Option.some.inj lowered).symm

/-- The lifter's handler stack is not empty under an active, uncaught source handler. -/
theorem hstack_occupied {ctx : Frontend.Context} {state : FnLift} {s t : Frame}
    {handler : Handler} {outer : List Handler}
    (agree : FrameHandlersAgree ctx state s t) (active : s.handlers = handler :: outer)
    (uncaught : s.caught = none) : state.hstack.val ≠ [] := by
  intro empty
  obtain ⟨rows, _, _⟩ := agree
  rw [active, uncaught, empty] at rows
  simp at rows

/-- **A caught raise at a placement**: after a silent prefix the target raises from a primitive whose
exception edge `edge` has the source handler's kind (`RaiseTarget.current`), and the dispatch
resolved that edge with `FnLift.exc_edge` from a state `pre` that has the site's registers, tables and
stack; the dispatch then only closes the placed row. The raising frame keeps the site's values. -/
def CaughtRaise {World : Type} (runtime : Runtime World) (program : LiftSsaExt.Program)
    {core : ssa.SsaProgram} [ProgOf core] {s t : State World} (site : FramePlacement core s.frame t.frame)
    (exception : Exception) (handler : Handler) : Prop :=
  ∃ (ready : State World) (events : Trace) (edge : LiftSsaExt.ExceptionTarget) (pre post closed : FnLift)
    (skip : Usize) (fail edge' : ssa.BlockId) (i : Nat) (dsts args : alloc.vec.Vec ssa.ValId) (op : ssa.PrimOp),
    LiftBranchTrace.Prefix runtime program t ready events ∧
    LiftBranchTrace.RaiseInstruction runtime program ready exception (some edge) ∧ handler.kind = edge.kind ∧
    pre.regs = site.state.regs ∧ pre.param_regs = site.state.param_regs ∧ pre.ssa_of = site.state.ssa_of ∧
    pre.label_block = site.state.label_block ∧ pre.hstack = site.state.hstack ∧
    site.state.blocks.val.length ≤ pre.blocks.val.length ∧ site.current.val < pre.blocks.val.length ∧
    FnLift.exc_edge pre site.lifted.input site.bytecode = ok (.Ok (some fail), post) ∧
    FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, closed) ∧
    post.blocks.val.length ≤ closed.blocks.val.length ∧
    (∀ j, j ≠ site.current.val → closed.blocks.val[j]? = post.blocks.val[j]?) ∧
    (closed.cur = none ∨ closed.cur = some site.current) ∧
    site.original.instrs.val[site.prefixRow.instrs.val.length + i]? = some (.Prim dsts op args (some fail)) ∧
    site.row.instrs.val[site.offset + i]? = some (.Prim dsts op args (some edge')) ∧
    LiftSsaExt.exceptionTarget site.fn site.base edge' = some edge ∧
    ready.frame.point.modAtom = site.fn.mod_atom.val ∧ ready.frame.handlers = t.frame.handlers ∧
    ready.frame.caught = t.frame.caught ∧
    pre.blocks.val.length < 2 ^ 32 ∧ site.state.val_types.val <+: pre.val_types.val ∧
    post.val_types.val <+: closed.val_types.val ∧
    ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
      ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
        t.frame.regs (CoreToFullSsa.slot site.entry.params.val a)

theorem CaughtRaise.target {runtime : Runtime World} {program : LiftSsaExt.Program}
    {core : ssa.SsaProgram} [ProgOf core] {s t : State World} {site : FramePlacement core s.frame t.frame}
    {exception : Exception} {handler : Handler} {outer : List Handler}
    (parts : CaughtRaise runtime program site exception handler) (active : s.frame.handlers = handler :: outer) :
    LiftBranchTrace.RaiseTarget runtime program s t exception := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, prefix', instruction, kind, -⟩ := parts
  exact .current prefix' active site.handlers.2.1 instruction kind

open BeamcProofs.Top.LiftHopGeneric in
/-- **`RAISE-LANDS` for a try handler**: the caught raise's exception edge is the trampoline for the
handler's label (`LiftExLanding.exc_edge_lands`). -/
theorem CaughtRaise.lands (argsRead : EdgeArgsRead)
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {s t : State World} {site : FramePlacement core s.frame t.frame}
    {exception : Exception} {handler : Handler} {outer : List Handler}
    (parts : CaughtRaise runtime lifted site exception handler) (active : s.frame.handlers = handler :: outer)
    (uncaught : s.frame.caught = none) (tryKind : handler.kind = .tryHandler)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode.val < stop.val) :
    RaiseLands runtime core lifted s t exception := by
  obtain ⟨ready, events, edge, pre, post, closed, skip, fail, edge', i, dsts, args, op, prefix', instruction, kind,
    preRegs, preParams, preNumbers, preLabels, preStack, preRows, currentIn, edgeRun, dispatch, postRows, others,
    closedCur, emittedAt, rowAt, targetIs, readyMod, readyHandlers, readyCaught, _, _, _, kept⟩ := parts
  intro handler' outer' active'
  rw [active] at active'
  obtain ⟨rfl, rfl⟩ := List.cons.inj active'
  -- the trampoline row is fresh, past the placed row
  obtain ⟨row, top, handlerRow⟩ := LiftExLanding.FramePlacement.top_handler site active uncaught
  have notCatch : row.2.2 = false := by
    have kindRow := handlerRow.2.2
    rw [tryKind] at kindRow
    cases catchFlag : row.2.2 with
    | false => rfl
    | true => rw [catchFlag] at kindRow; cases kindRow
  have run := LiftExLanding.exc_edge_try (by rw [preStack]; exact top) notCatch edgeRun
  have finalRows : closed.blocks.val.length ≤ site.lifted.emitted.blocks.val.length := by
    obtain ⟨_, _, rest⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt
      (show site.bytecode < stop from within) dispatch
    obtain ⟨_, _, _, _, _, _, _, _, suffix, _, _, remaining, last⟩ := rest
    have grown := (LiftEmissionGrowth.emission_steps_grow remaining).trans (LiftEmissionGrowth.block_finish_grows last)
    have tail := (LiftEmissionGrowth.function_steps_grow suffix).2.2.length_le
    have := grown.rows.length_le
    dsimp only at tail this
    omega
  have none32 : ssa.verify.NONE.val < 2 ^ 32 := by with_unfolding_all decide
  have rowsNone := site.lifted.rows
  obtain ⟨_, _, _, _, _, _, _, failVal, _⟩ := LiftMixed.trampoline_shape run
    (by have := LiftMixed.trampoline_rows_grow run; omega)
  have away : fail.val ≠ site.current.val := by rw [failVal]; omega
  exact ⟨ready, events, edge, prefix', site.handlers.2.1, instruction, kind,
    LiftExLanding.exc_edge_lands argsRead setting codeFits site stopAt within active uncaught tryKind
      preRegs preParams preNumbers preLabels preStack preRows edgeRun dispatch postRows (others _ away)
      (by rcases closedCur with closedCur | closedCur <;> rw [closedCur] <;> simp [Ne.symm away]) emittedAt rowAt targetIs kind readyMod readyHandlers
      readyCaught kept⟩

open BeamcProofs.Top.LiftHopGeneric in
/-- **`RAISE-LANDS` for a catch handler**: the caught raise's exception edge is the catch trampoline
for the handler's label (`LiftExLanding.catch_trampoline_lands`). -/
theorem CaughtRaise.lands_catch
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {s t : State World} {site : FramePlacement core s.frame t.frame}
    {exception : Exception} {handler : Handler} {outer : List Handler}
    (parts : CaughtRaise runtime lifted site exception handler) (active : s.frame.handlers = handler :: outer)
    (uncaught : s.frame.caught = none) (catchKind : handler.kind = .catchHandler)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode.val < stop.val) :
    RaiseLands runtime core lifted s t exception := by
  obtain ⟨ready, events, edge, pre, post, closed, skip, fail, edge', i, dsts, args, op, prefix', instruction, kind,
    preRegs, preParams, preNumbers, preLabels, preStack, preRows, currentIn, edgeRun, dispatch, postRows, others,
    closedCur, emittedAt, rowAt, targetIs, readyMod, readyHandlers, readyCaught, preFits, preTypes, postTypes,
    kept⟩ := parts
  intro handler' outer' active'
  rw [active] at active'
  obtain ⟨rfl, rfl⟩ := List.cons.inj active'
  obtain ⟨row, top, handlerRow⟩ := LiftExLanding.FramePlacement.top_handler site active uncaught
  have isCatch : row.2.2 = true := by
    have kindRow := handlerRow.2.2
    rw [catchKind] at kindRow
    cases flag : row.2.2 with
    | true => rfl
    | false => rw [flag] at kindRow; cases kindRow
  have typesFit : pre.val_types.val.length < 2 ^ 32 := by
    obtain ⟨_, _, _, _, _, preToPost⟩ := LiftReachableFrames.exception_edge_fields edgeRun preFits
    obtain ⟨_, _, closedEmission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt
      (show site.bytecode < stop from within) dispatch
    have postFn : post.val_types.val <+: site.fn.val_types.val := by
      rw [site.lifted.types]
      exact postTypes.trans (site.lifted.emitsIn_kept closedEmission).1
    exact lt_of_le_of_lt preToPost.length_le (site.lifted.values_fit postFn)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, failVal, -⟩ :=
    LiftExLanding.exc_edge_catch (by rw [preStack]; exact top) isCatch edgeRun preFits typesFit
  have away : fail.val ≠ site.current.val := by
    rw [failVal]; omega
  exact ⟨ready, events, edge, prefix', site.handlers.2.1, instruction, kind,
    LiftExLanding.catch_trampoline_lands setting codeFits site stopAt within active uncaught catchKind
      preRegs preParams preNumbers preLabels preStack preRows preFits preTypes edgeRun dispatch postRows postTypes
      (others _ away)
      (by rcases closedCur with closedCur | closedCur <;> rw [closedCur] <;> simp [Ne.symm away])
      emittedAt rowAt targetIs kind readyMod readyHandlers readyCaught kept⟩

open BeamcProofs.Top.LiftHopGeneric in
/-- **`RAISE-LANDS`** for either handler kind. -/
theorem CaughtRaise.lands_any (argsRead : EdgeArgsRead)
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {s t : State World} {site : FramePlacement core s.frame t.frame}
    {exception : Exception} {handler : Handler} {outer : List Handler}
    (parts : CaughtRaise runtime lifted site exception handler) (active : s.frame.handlers = handler :: outer)
    (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode.val < stop.val) :
    RaiseLands runtime core lifted s t exception := by
  cases kind : handler.kind with
  | tryHandler => exact parts.lands argsRead setting codeFits active uncaught kind stopAt within
  | catchHandler => exact parts.lands_catch setting codeFits active uncaught kind stopAt within

set_option maxHeartbeats 2400000 in
/-- **The caught tagged raise** (`badmatch` 72, `case_end` 74, `try_case_end` 107, `badrecord` 180)
under an active source handler: the target reads the operand, builds `{tag, X}` and raises it from
a `caughtPrimitive` whose handler has the source handler's kind (`RaiseTarget.current`). -/
theorem tagged_raise_caught {runtime : Runtime World}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {external : Exports}
    {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (rowsFit : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {arg : beam.BeamArg} {src : FullBeam.Src} {x : FullVal} {stop : Usize}
    {kind : LiftLiteral.RaiseKind} {tag : U32} {handler : Handler} {outer : List Handler}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.raiseOpcode kind) (notIf : kind ≠ .ifEnd)
    (tagIs : LiftLiteral.raiseTag site.lifted.input.extra kind = ok tag)
    (operands : ins.args.val = [arg])
    (decoded : site.context.src arg = some src) (value : src.read s.frame.regs = some x)
    (active : s.frame.handlers = handler :: outer) (uncaught : s.frame.caught = none)
    (inRange : ArgInRange site.state arg)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (caughtKind : ∀ {skip : Usize} {after : FnLift},
      FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after) →
      LiftHopGeneric.CaughtKindAt site after) :
    CaughtRaise runtime program site ⟨.error, .tuple [.atom tag.val, x], .nil⟩ handler := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨_, arg', v, tv, d, readState, tagged, allocated, emitted, ret, argAt, read, atomRun, allocRun, retVal,
    emitRun, raiseRun⟩ := tagged_raise_parts code opcode notIf tagIs dispatch
  have argEq : arg' = arg := Result.ok_injective
    (argAt.symm.trans (LiftB0Tuple.index_usize_of_getElem _ 0#usize _ (by rw [LiftB0Tuple.deref_val]; simp [operands])))
  subst argEq
  -- the read
  have mono := LiftReadPrefix.read_mono read site.active
  obtain ⟨readRow, rowAt, readGrows⟩ := mono.row _ site.prefixAt
  obtain ⟨sameRegs, sameLay, sameCur, _, sameStack, _⟩ := mono.fields
  have readCur : readState.cur = some site.current := sameCur.trans site.active
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨keptTypes, keptLits⟩ := site.lifted.emitsIn_kept emission
  -- the rows fit a block number
  have stateFits : site.state.blocks.val.length < 2 ^ 32 := by
    have bound : ssa.verify.NONE.val < 2 ^ 32 := by scalar_tac
    by_contra large
    have last : site.lifted.emitted.blocks.val.length < site.state.blocks.val.length := by omega
    obtain ⟨_, beyond, _⟩ := (site.lifted.emitsIn_retained site.emission).1 _ _ (List.getElem?_eq_getElem last)
    exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp beyond).1
  have allocatedShape := LiftRegisters.value_allocation_shape allocRun
  obtain ⟨emittedShape, emittedBlocks⟩ := LiftLiteral.emit_fields emitRun
  have atomMono : LiftReadPrefix.Mono site.current readState tagged := by
    unfold FnLift.const_atom_g at atomRun
    exact LiftReadPrefix.emit_constant_mono atomRun readCur
  have taggedShape : tagged = { readState with val_types := tagged.val_types, blocks := tagged.blocks } := by
    unfold FnLift.const_atom_g FnLift.emit_constant at atomRun
    obtain ⟨⟨_, allocated'⟩, fresh, atomRun⟩ := (bind_eq_ok _ _ _).mp atomRun
    obtain ⟨_, _, atomRun⟩ := (bind_eq_ok _ _ _).mp atomRun
    obtain ⟨emitted', emitRun', atomRun⟩ := (bind_eq_ok _ _ _).mp atomRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective atomRun)
    rw [(LiftLiteral.emit_fields emitRun').1, LiftRegisters.value_allocation_shape fresh]
  have tStack : tagged.hstack = readState.hstack := by rw [taggedShape]
  have aStack : allocated.hstack = tagged.hstack := by rw [allocatedShape]
  have eStack : emitted.hstack = allocated.hstack := by rw [emittedShape]
  have stackE : emitted.hstack = site.state.hstack := by rw [eStack, aStack, tStack, sameStack]
  have taggedTypes : tagged.val_types.val = readState.val_types.val ++ [.Term] := by
    unfold FnLift.const_atom_g FnLift.emit_constant at atomRun
    obtain ⟨⟨_, allocated'⟩, fresh, atomRun⟩ := (bind_eq_ok _ _ _).mp atomRun
    obtain ⟨_, _, atomRun⟩ := (bind_eq_ok _ _ _).mp atomRun
    obtain ⟨emitted', emitRun', atomRun⟩ := (bind_eq_ok _ _ _).mp atomRun
    have e := Prod.mk.inj (Result.ok_injective atomRun)
    have t1 : emitted'.val_types = allocated'.val_types := by rw [(LiftLiteral.emit_fields emitRun').1]
    rw [← e.2, t1]
    exact LiftB0Tuple.new_val_types fresh
  have emittedTypes : emitted.val_types.val = readState.val_types.val ++ [.Term, .Term] := by
    have e2 : emitted.val_types = allocated.val_types := by rw [emittedShape]
    rw [e2, LiftB0Tuple.new_val_types allocRun, taggedTypes]; simp
  have emittedLits : emitted.new_lits = readState.new_lits := by
    have e2 : emitted.new_lits = allocated.new_lits := by rw [emittedShape]
    have e3 : allocated.new_lits = tagged.new_lits := by rw [allocatedShape]
    have e4 : tagged.new_lits = readState.new_lits := by rw [taggedShape]
    rw [e2, e3, e4]
  -- the row so far: constant and tuple
  have tCur : tagged.cur = readState.cur := by rw [taggedShape]
  have aCur : allocated.cur = tagged.cur := by rw [allocatedShape]
  have allocatedCur : allocated.cur = some site.current := aCur.trans (tCur.trans readCur)
  rw [allocatedCur] at emittedBlocks
  obtain ⟨row2', instrs3, found3, updated3, appended3⟩ := emittedBlocks
  -- the exception edge
  obtain ⟨edge, ready, edgeRun, finish⟩ := LiftLiteral.raise_error_parts raiseRun
  have occupied : site.state.hstack.val ≠ [] := hstack_occupied site.handlers active uncaught
  have emittedWidth : emitted.blocks.val.length = site.state.blocks.val.length := by
    rw [updated3, List.length_set]
    have aBlocks : allocated.blocks = tagged.blocks := by rw [allocatedShape]
    rw [aBlocks, atomMono.width, mono.width]
  obtain ⟨readyShape, typesLow, _, rowsKept, protection, typesGrow⟩ :=
    LiftReachableFrames.exception_edge_fields edgeRun (by rw [emittedWidth]; exact stateFits)
  obtain ⟨target, rfl⟩ : ∃ target, edge = some target := by
    cases edge with
    | none => exact absurd (by rw [← stackE]; exact protection.mp rfl) occupied
    | some target => exact ⟨target, rfl⟩
  obtain ⟨raised, primRun, termRun⟩ := finish
  rw [FnLift.prim0] at primRun
  obtain ⟨si, siRun, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain rfl : _ = si := Result.ok_injective siRun
  obtain ⟨raisedShape, raisedBlocks⟩ := LiftLiteral.emit_fields primRun
  have eCur : emitted.cur = some site.current := by rw [emittedShape]; exact allocatedCur
  have readyCur : ready.cur = some site.current := by rw [readyShape]; exact eCur
  rw [readyCur] at raisedBlocks
  obtain ⟨row4', instrs4, found4, updated4, appended4⟩ := raisedBlocks
  -- types and literals along the dispatch
  obtain ⟨afterTypes, afterLits⟩ := terminate_kept termRun
  have rTypes : raised.val_types = ready.val_types := by rw [raisedShape]
  have rLits : raised.new_lits = ready.new_lits := by rw [raisedShape]
  have yLits : ready.new_lits = emitted.new_lits := by rw [readyShape]
  have readTypes : readState.val_types.val <+: after.val_types.val := by
    rw [afterTypes, rTypes]
    refine List.IsPrefix.trans ?_ typesGrow
    rw [emittedTypes]; exact List.prefix_append _ _
  have typesPrefix : readState.val_types.val <+: site.fn.val_types.val := by
    rw [site.lifted.types]; exact readTypes.trans keptTypes
  have litsKept : readState.new_lits.val <+: site.lifted.emitted.new_lits.val := by
    have := keptLits
    rw [afterLits, rLits, yLits, emittedLits] at this
    exact this
  have readFit : readState.val_types.val.length < 2 ^ 32 := site.lifted.values_fit typesPrefix
  obtain ⟨c, row2, made, _, _, tVal, row2At, row2Instrs⟩ :=
    LiftReadPrefix.emit_constant_shape (by unfold FnLift.const_atom_g at atomRun; exact atomRun) readFit readCur rowAt
  simp only [ssa.lift.constant_instr] at made
  obtain rfl := (Result.ok_injective made).symm
  have taggedFit : tagged.val_types.val.length < 2 ^ 32 := by
    have : tagged.val_types.val <+: site.fn.val_types.val := by
      rw [site.lifted.types]
      refine List.IsPrefix.trans ?_ keptTypes
      rw [afterTypes, rTypes]
      refine List.IsPrefix.trans ?_ typesGrow
      rw [emittedTypes, taggedTypes]
      exact ⟨[.Term], by simp⟩
    exact site.lifted.values_fit this
  have dVal := (LiftReadPrefix.new_val_shape allocRun taggedFit).2.2
  have aBlocks : allocated.blocks = tagged.blocks := by rw [allocatedShape]
  rw [aBlocks, row2At] at found3
  obtain rfl := Option.some.inj found3
  have inside3 := (List.getElem?_eq_some_iff.mp row2At).1
  have row3At : emitted.blocks.val[site.current.val]? = some { row2 with instrs := instrs3 } := by
    rw [updated3, aBlocks]; simp [inside3]
  rw [rowsKept _ _ row3At] at found4
  obtain rfl := Option.some.inj found4
  have inside4 := (List.getElem?_eq_some_iff.mp (rowsKept _ _ row3At)).1
  have row4At : raised.blocks.val[site.current.val]? =
      some { { row2 with instrs := instrs3 } with instrs := instrs4 } := by
    rw [updated4]; simp [inside4]
  have raisedCur : raised.cur = some site.current := by rw [raisedShape]; exact readyCur
  obtain ⟨closedAt, finished, termLen, _, termOthers⟩ := terminate_row termRun raisedCur row4At
  obtain ⟨readExtra, readEq⟩ := readGrows
  let raiseRow : ssa.SsaInstr := .Prim (alloc.vec.Vec.new ssa.ValId) (.Raise beamc_core.abi.EXC_ERROR)
    (LiftGuard.singletonArgument d) (some target)
  have finalInstrs : ({ { { row2 with instrs := instrs3 } with instrs := instrs4 } with term := .Unreachable } :
      ssa.SsaBlock).instrs.val = site.prefixRow.instrs.val ++
        (readExtra ++ [.ConstAtom tv tag, .MakeTuple d ret false, raiseRow]) := by
    show instrs4.val = _
    rw [appended4, appended3, row2Instrs, ← readEq]
    simp [raiseRow]
  obtain ⟨rawBody, _, _, _⟩ := closed_rows_target site projected unique rowsFit stopAt within dispatch
    finished closedAt finalInstrs rfl (fun _ => rfl)
  have later : readRow.instrs.val <+: site.original.instrs.val := by
    rw [rawBody, ← readEq]; exact ⟨_, List.append_assoc _ _ _⟩
  -- the operand prefix
  obtain ⟨ready0, pre, done, vRead, grows⟩ := LiftReadPrefix.read_step (runtime := runtime) site
    projected unique rowsFit (LiftReadPrefix.ReadDone.start site) read decoded value inRange linked litsKept rowAt
    later (types_kept_of_prefix typesPrefix) site.lifted.fits.2 (by have := mono.types.length_le; omega)
  have vNamed := grows.named
  have vt : v ≠ tv := fun same => by rw [same] at vNamed; omega
  have readLen : readRow.instrs.val.length - site.prefixRow.instrs.val.length = readExtra.length := by
    rw [← readEq]; simp
  have constOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length + readExtra.length]? =
      some (.ConstAtom tv tag) := by
    rw [rawBody]; simp
  have tupleOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length + (readExtra.length + 1)]? =
      some (.MakeTuple d ret false) := by
    rw [rawBody]; simp
  have raiseOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length + (readExtra.length + 2)]? =
      some raiseRow := by
    rw [rawBody]; simp
  have constLowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val
      (.ConstAtom tv tag) (CoreToFullSsa.programLink core funIndex) =
      some (.prim ⟨.move, [.constant (.atom tag.val)],
        [CoreToFullSsa.slot site.entry.params.val tv], none⟩) := rfl
  have tupleLowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val
      (.MakeTuple d ret false) (CoreToFullSsa.programLink core funIndex) =
      some (.prim ⟨.makeTuple, ret.val.map (CoreToFullSsa.operand site.entry.params.val),
        [CoreToFullSsa.slot site.entry.params.val d], none⟩) := rfl
  obtain ⟨constBody, constTranslated, constAt⟩ := site.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) rowsFit constOriginal rfl
  rw [LiftSsaExt.Program.lower_reference constLowered rfl] at constTranslated
  obtain rfl := (Option.some.inj constTranslated).symm
  obtain ⟨tupleBody, tupleTranslated, tupleAt⟩ := site.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) rowsFit tupleOriginal rfl
  rw [LiftSsaExt.Program.lower_reference tupleLowered rfl] at tupleTranslated
  obtain rfl := (Option.some.inj tupleTranslated).symm
  have readyPoint : ready0.frame.point = { t.frame.point with pc := t.frame.point.pc + readExtra.length } := by
    rw [done.point, readLen]
  let atomB : FullVal := .atom tag.val
  let regs1 := ready0.frame.regs.write (CoreToFullSsa.slot site.entry.params.val tv) atomB
  have p1 : LiftBranchTrace.Prefix runtime program ready0 (ready0.advance.withRegs regs1) [] :=
    LiftBranchTrace.Prefix.primitive (values := [atomB]) (results := [atomB])
      (by rw [readyPoint]; exact constAt) (.reference _ _ _ _) (by simp [FullSsa.Operand.read] <;> rfl)
      (by simp [LiftSsaExt.Primitive.eval, Prim.eval] <;> rfl) (by simp [FullSsa.bindResults, regs1])
  let ready1 := ready0.advance.withRegs regs1
  let tuple : FullVal := .tuple [atomB, x]
  let regs2 := ready1.frame.regs.write (CoreToFullSsa.slot site.entry.params.val d) tuple
  have argsRead : (ret.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
      (FullSsa.Operand.read ready1.frame.regs) = some [atomB, x] := by
    rw [retVal]
    have r1 : (CoreToFullSsa.operand site.entry.params.val tv).read ready1.frame.regs = some atomB := read_same
    have r2 : (CoreToFullSsa.operand site.entry.params.val v).read ready1.frame.regs = some x := by
      show (CoreToFullSsa.operand site.entry.params.val v).read regs1 = _
      rw [read_other vt]; exact vRead
    simp [r1, r2]
  have p2 : LiftBranchTrace.Prefix runtime program ready1 (ready1.advance.withRegs regs2) [] :=
    LiftBranchTrace.Prefix.primitive (values := [atomB, x]) (results := [tuple])
      (by
        have : ready1.frame.point = { t.frame.point with pc := t.frame.point.pc + (readExtra.length + 1) } := by
          show ({ ready0.frame.point with pc := ready0.frame.point.pc + 1 } : Point) = _
          rw [readyPoint]
          all_goals (congr 1 <;> omega)
        rw [this]; exact tupleAt)
      (.reference _ _ _ _) argsRead
      (by simp [LiftSsaExt.Primitive.eval, Prim.eval] <;> rfl) (by simp [FullSsa.bindResults, regs2])
  let ready2 := ready1.advance.withRegs regs2
  -- the caught raise row
  obtain ⟨edge', raiseBody, rowEdge, raiseLowered, raiseAt⟩ := fetch_prim_edge site projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) rowsFit raiseOriginal
  have closedLen : site.prefixRow.instrs.val.length + (readExtra.length + 2) <
      ({ { { row2 with instrs := instrs3 } with instrs := instrs4 } with term := .Unreachable } :
        ssa.SsaBlock).instrs.val.length := by
    rw [finalInstrs]; simp
  obtain ⟨handlerTarget, landing, landingAt, noParams, targetIs, kindEq⟩ :=
    caughtKind dispatch handler outer active _ _ _ _ _ rowEdge ⟨_, closedAt, closedLen⟩
  have errorClass : beamc_core.abi.EXC_ERROR = 2#u64 := by first | simp [beamc_core.abi.EXC_ERROR] | (unfold beamc_core.abi.EXC_ERROR; rfl) | decide
  rw [errorClass] at raiseLowered
  have bodyEq := raise_lowered landingAt noParams targetIs raiseLowered
  subst bodyEq
  have singleton : (LiftGuard.singletonArgument d).val = [d] := by
    first
      | rfl
      | (simp [LiftGuard.singletonArgument, alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make]; rfl)
      | simp [LiftGuard.singletonArgument, alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make]
  have raisePoint : ready2.frame.point = { t.frame.point with pc := t.frame.point.pc + (readExtra.length + 2) } := by
    show ({ ready0.frame.point with pc := ready0.frame.point.pc + 1 + 1 } : Point) = _
    rw [readyPoint]
    all_goals (congr 1 <;> omega)
  have instruction : LiftBranchTrace.RaiseInstruction runtime program ready2
      ⟨.error, tuple, .nil⟩ (some handlerTarget) :=
    .caught (values := [tuple]) (by rw [raisePoint]; simpa [singleton] using raiseAt)
      (by
        have rd : (CoreToFullSsa.operand site.entry.params.val d).read ready2.frame.regs = some tuple := read_same
        simp [singleton, rd]) rfl
  -- the edge lookup state and the closing of the placed row
  have eRegs : emitted.regs = site.state.regs := by
    rw [show emitted.regs = allocated.regs by rw [emittedShape], show allocated.regs = tagged.regs by
      rw [allocatedShape], show tagged.regs = readState.regs by rw [taggedShape]]
    exact sameRegs
  have eTables : emitted.param_regs = site.state.param_regs ∧ emitted.ssa_of = site.state.ssa_of ∧
      emitted.label_block = site.state.label_block := by
    have a : emitted.param_regs = readState.param_regs ∧ emitted.ssa_of = readState.ssa_of ∧
        emitted.label_block = readState.label_block := by
      rw [emittedShape, allocatedShape, taggedShape]; exact ⟨rfl, rfl, rfl⟩
    exact ⟨a.1.trans mono.tables.1, a.2.1.trans mono.tables.2.1, a.2.2.trans mono.tables.2.2⟩
  have currentIn : site.current.val < emitted.blocks.val.length := by
    rw [emittedWidth]; exact (List.getElem?_eq_some_iff.mp site.prefixAt).1
  have raisedLen : raised.blocks.val.length = ready.blocks.val.length := by rw [updated4, List.length_set]
  have readyMod : ready2.frame.point.modAtom = site.fn.mod_atom.val := by
    rw [raisePoint]; show t.frame.point.modAtom = _; rw [site.targetPc]
  have prefixAll := (pre.append p1).append p2
  refine ⟨ready2, _, handlerTarget, emitted, ready, after, skip, target, edge', readExtra.length + 2, _, _, _,
    prefixAll, instruction, kindEq, eRegs, eTables.1, eTables.2.1, eTables.2.2, stackE,
    by rw [emittedWidth], currentIn, edgeRun, dispatch, by rw [termLen, raisedLen],
    fun j other => by rw [termOthers j other, updated4, List.getElem?_set_ne (Ne.symm other)],
    .inl finished, raiseOriginal, rowEdge, targetIs, readyMod, prefixAll.handlers, prefixAll.caught,
    by rw [emittedWidth]; exact stateFits, mono.types.trans (by rw [emittedTypes]; exact List.prefix_append _ _),
    by rw [afterTypes, rTypes] <;> exact List.prefix_refl _, ?_⟩
  intro a low
  have tvLow : site.state.val_types.val.length ≤ tv.val := by
    rw [tVal]; exact mono.types.length_le
  have dLow : site.state.val_types.val.length ≤ d.val := by
    rw [dVal]; have := atomMono.types.length_le; have := mono.types.length_le; omega
  have slotNe {x : ssa.ValId} (high : site.state.val_types.val.length ≤ x.val) :
      CoreToFullSsa.slot site.entry.params.val x ≠ CoreToFullSsa.slot site.entry.params.val a :=
    fun eq => by have := congrArg UScalar.val (CoreToFullSsa.slot_injective _ eq); omega
  show (ready1.frame.regs.write (CoreToFullSsa.slot site.entry.params.val d) tuple)
    (CoreToFullSsa.slot site.entry.params.val a) = _
  unfold RegFile.write
  rw [if_neg (slotNe dLow)]
  show (ready0.frame.regs.write (CoreToFullSsa.slot site.entry.params.val tv) atomB)
    (CoreToFullSsa.slot site.entry.params.val a) = _
  unfold RegFile.write
  rw [if_neg (slotNe tvLow)]
  exact grows.kept a low

/-- **The caught tagged raise** as a `RaiseTarget.current`. -/
theorem tagged_raise_caught_target {runtime : Runtime World}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {external : Exports}
    {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (rowsFit : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {arg : beam.BeamArg} {src : FullBeam.Src} {x : FullVal} {stop : Usize}
    {kind : LiftLiteral.RaiseKind} {tag : U32} {handler : Handler} {outer : List Handler}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.raiseOpcode kind) (notIf : kind ≠ .ifEnd)
    (tagIs : LiftLiteral.raiseTag site.lifted.input.extra kind = ok tag)
    (operands : ins.args.val = [arg])
    (decoded : site.context.src arg = some src) (value : src.read s.frame.regs = some x)
    (active : s.frame.handlers = handler :: outer) (uncaught : s.frame.caught = none)
    (inRange : ArgInRange site.state arg)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (caughtKind : ∀ {skip : Usize} {after : FnLift},
      FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after) →
      LiftHopGeneric.CaughtKindAt site after) :
    LiftBranchTrace.RaiseTarget runtime program s t ⟨.error, .tuple [.atom tag.val, x], .nil⟩ :=
  (tagged_raise_caught site projected unique rowsFit code opcode notIf tagIs operands decoded value active
    uncaught inRange linked stopAt within caughtKind).target active

/-- The reference lowering has no exception readers, so a function with a handler block is
linked only by the extended lowering. -/
theorem handler_extended {core : ssa.SsaProgram} {external : Exports} {old : FullSsa.Program}
    {f : ssa.SsaFunction} {base : Nat} {edge : ssa.BlockId} {handler : LiftSsaExt.ExceptionTarget}
    (run : LiftSsaExt.program core external funIndex = some (.reference old)) (member : f ∈ core.functions.val)
    (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (target : LiftSsaExt.exceptionTarget f base edge = some handler) : False := by
  have reader : ∀ (row : Nat) (block : ssa.SsaBlock) (dsts args : alloc.vec.Vec ssa.ValId) (op : ssa.PrimOp)
      (rest : List ssa.SsaInstr), (op = .CatchValue ∨ op = .GetException) →
      f.blocks.val[row]? = some block →
      CoreToFullSsa.afterReductionHeader block.instrs.val = .Prim dsts op args none :: rest → False := by
    intro row block dsts args op rest isReader atRow header
    obtain ⟨entry, _, _, _, _, rows⟩ := LiftSsaExt.linked_rows_at run member placed row block atRow
    have inBody : ssa.SsaInstr.Prim dsts op args none ∈ block.instrs.val := by
      have here : ssa.SsaInstr.Prim dsts op args none ∈ CoreToFullSsa.afterReductionHeader block.instrs.val := by
        rw [header]; exact List.mem_cons_self ..
      have sub : ∀ (l : List ssa.SsaInstr) (q : ssa.SsaInstr → Bool) (y : ssa.SsaInstr),
          y ∈ l.dropWhile q → y ∈ l := by
        intro l q y
        induction l with
        | nil => simp
        | cons a l ih =>
          intro h
          simp only [List.dropWhile_cons] at h
          split at h
          · exact List.mem_cons_of_mem _ (ih h)
          · exact h
      exact sub _ _ _ here
    obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp inBody
    obtain ⟨actual, lowered, _⟩ := rows index _ atIndex
    rcases isReader with rfl | rfl <;>
      simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  have hk : ∃ kind, CoreToFullSsa.handlerAt f edge = some kind := by
    cases h : CoreToFullSsa.handlerAt f edge with
    | none => simp [LiftSsaExt.exceptionTarget, CoreToFullSsa.exceptionTarget, h] at target
    | some kind => exact ⟨kind, rfl⟩
  obtain ⟨kind, hk⟩ := hk
  unfold CoreToFullSsa.handlerAt at hk
  cases hrow : f.blocks.val[edge.val]? with
  | none => simp [hrow] at hk
  | some block =>
    simp only [hrow] at hk
    try dsimp only [Bind.bind, Option.bind] at hk
    split at hk
    · exact reader _ _ _ _ _ _ (.inl rfl) hrow (by assumption)
    · exact reader _ _ _ _ _ _ (.inr rfl) hrow (by assumption)
    · split at hk
      · rename_i dst _ _
        cases hl : f.blocks.val[dst.val]? with
        | none => simp [hl] at hk
        | some landing =>
          simp only [hl] at hk
          try dsimp only [Bind.bind, Option.bind] at hk
          split at hk
          · exact reader _ _ _ _ _ _ (.inr rfl) hl (by assumption)
          · cases hk
      · cases hk
    · cases hk

/-- `raise` with an edge lowers to a caught `reRaise` once its edge is a parameterless handler
block. -/
theorem reraise_lowered {program : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {edge : ssa.BlockId} {landing : ssa.SsaBlock} {handler : LiftSsaExt.ExceptionTarget}
    {args dsts : alloc.vec.Vec ssa.ValId} {body : LiftSsaExt.Block}
    (found : f.blocks.val[edge.val]? = some landing) (empty : landing.params.val = [])
    (target : LiftSsaExt.exceptionTarget f base edge = some handler)
    (extended : ∀ old, program ≠ .reference old)
    (lowered : program.lowerInstr names f base entry (.Prim dsts .ReRaise args (some edge)) link =
      some body) :
    body = .caughtPrimitive (.reference .reRaise) (args.val.map (CoreToFullSsa.operand entry))
      (dsts.val.map (CoreToFullSsa.slot entry)) handler := by
  cases program with
  | reference old => exact absurd rfl (extended old)
  | extended =>
    have rows := LiftSsaExt.runtime_raise_instruction (names := names) (entry := entry) (link := link)
      (args := args) (dsts := dsts) false found empty target
    simp only [Bool.false_eq_true, ite_false] at rows
    rw [LiftSsaExt.Program.lowerInstr, rows] at lowered
    exact (Option.some.inj lowered).symm

set_option maxHeartbeats 2400000 in
/-- **The caught `raise` (108)** under an active source handler: the target reads both operands
and runs `ReRaise` from a `caughtPrimitive` whose handler has the source handler's kind. -/
theorem reraise_caught {runtime : Runtime World}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {external : Exports}
    {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (rowsFit : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {first second : beam.BeamArg} {srcR srcE : FullBeam.Src} {raw reason : FullVal}
    {stop : Usize} {handler : Handler} {outer : List Handler}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.runtimeRaiseOpcode false)
    (operands : ins.args.val = [first, second])
    (decodedR : site.context.src first = some srcR) (valueR : srcR.read s.frame.regs = some raw)
    (decodedE : site.context.src second = some srcE) (valueE : srcE.read s.frame.regs = some reason)
    (active : s.frame.handlers = handler :: outer) (uncaught : s.frame.caught = none)
    (inRangeR : ArgInRange site.state first) (inRangeE : ArgInRange site.state second)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (caughtKind : ∀ {skip : Usize} {after : FnLift},
      FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after) →
      LiftHopGeneric.CaughtKindAt site after) :
    CaughtRaise runtime program site ⟨(unpackStacktrace raw).1, reason, (unpackStacktrace raw).2⟩ handler := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have parts := LiftLiteral.runtime_raise_dispatch_emission code opcode dispatch
  simp only [Bool.false_eq_true, ite_false] at parts
  obtain ⟨first', second', vR, vE, readStack, readReason, edge, ready, emitted, firstAt, secondAt,
    readR, readE, edgeRun, primRun, termRun⟩ := parts
  rw [operands] at firstAt secondAt
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at firstAt secondAt
  subst firstAt secondAt
  -- the two reads
  have mono1 := LiftReadPrefix.read_mono readR site.active
  obtain ⟨_, sameLay1, sameCur1, _, sameStack1, _⟩ := mono1.fields
  have cur1 : readStack.cur = some site.current := sameCur1.trans site.active
  have mono2 := LiftReadPrefix.read_mono readE cur1
  obtain ⟨_, sameLay2, sameCur2, _, sameStack2, _⟩ := mono2.fields
  have cur2 : readReason.cur = some site.current := sameCur2.trans cur1
  -- the rows fit a block number
  have stateFits : site.state.blocks.val.length < 2 ^ 32 := by
    have bound : ssa.verify.NONE.val < 2 ^ 32 := by scalar_tac
    by_contra large
    have last : site.lifted.emitted.blocks.val.length < site.state.blocks.val.length := by omega
    obtain ⟨_, beyond, _⟩ := (site.lifted.emitsIn_retained site.emission).1 _ _ (List.getElem?_eq_getElem last)
    exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp beyond).1
  -- the exception edge
  have occupied : site.state.hstack.val ≠ [] := hstack_occupied site.handlers active uncaught
  have stack2 : readReason.hstack = site.state.hstack := by rw [sameStack2, sameStack1]
  obtain ⟨readyShape, _, _, rowsKept, protection, typesGrow⟩ :=
    LiftReachableFrames.exception_edge_fields edgeRun (by rw [mono2.width, mono1.width]; exact stateFits)
  obtain ⟨target, rfl⟩ : ∃ target, edge = some target := by
    cases edge with
    | none => exact absurd (by rw [← stack2]; exact protection.mp rfl) occupied
    | some target => exact ⟨target, rfl⟩
  -- the primitive row and the terminator
  rw [FnLift.prim0] at primRun
  obtain ⟨si, siRun, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain rfl : _ = si := Result.ok_injective siRun
  obtain ⟨emittedShape, emittedBlocks⟩ := LiftLiteral.emit_fields primRun
  have readyCur : ready.cur = some site.current := by rw [readyShape]; exact cur2
  rw [readyCur] at emittedBlocks
  obtain ⟨row1, row1At, grows1⟩ := mono1.row _ site.prefixAt
  obtain ⟨row2, row2At, grows2⟩ := mono2.row _ row1At
  obtain ⟨row2', instrs3, found3, updated3, appended3⟩ := emittedBlocks
  rw [rowsKept _ _ row2At] at found3
  obtain rfl := Option.some.inj found3
  have inside3 := (List.getElem?_eq_some_iff.mp (rowsKept _ _ row2At)).1
  have row3At : emitted.blocks.val[site.current.val]? = some { row2 with instrs := instrs3 } := by
    rw [updated3]; simp [inside3]
  have eCur : emitted.cur = some site.current := by rw [emittedShape]; exact readyCur
  obtain ⟨closedAt, finished, termLen, _, termOthers⟩ := terminate_row termRun eCur row3At
  obtain ⟨extra2, extraEq⟩ := grows1.trans grows2
  let primRow : ssa.SsaInstr := .Prim (alloc.vec.Vec.new ssa.ValId) .ReRaise
    (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [vR, vE]))) (some target)
  have finalInstrs : ({ { row2 with instrs := instrs3 } with term := .Unreachable } :
      ssa.SsaBlock).instrs.val = site.prefixRow.instrs.val ++ (extra2 ++ [primRow]) := by
    show instrs3.val = _
    rw [appended3, ← extraEq]
    simp [primRow]
  obtain ⟨rawBody, _, _, _⟩ := closed_rows_target site projected unique rowsFit stopAt within dispatch
    finished closedAt finalInstrs rfl (fun _ => rfl)
  -- types and literals
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨keptTypes, keptLits⟩ := site.lifted.emitsIn_kept emission
  obtain ⟨afterTypes, afterLits⟩ := terminate_kept termRun
  have eTypes : emitted.val_types = ready.val_types := by rw [emittedShape]
  have eLits : emitted.new_lits = ready.new_lits := by rw [emittedShape]
  have yLits : ready.new_lits = readReason.new_lits := by rw [readyShape]
  have types2 : readReason.val_types.val <+: site.fn.val_types.val := by
    rw [site.lifted.types]
    refine List.IsPrefix.trans typesGrow ?_
    have := keptTypes
    rw [afterTypes, eTypes] at this
    exact this
  have lits2 : readReason.new_lits.val <+: site.lifted.emitted.new_lits.val := by
    have := keptLits
    rw [afterLits, eLits, yLits] at this
    exact this
  have types1 : readStack.val_types.val <+: site.fn.val_types.val := mono2.types.trans types2
  have lits1 : readStack.new_lits.val <+: site.lifted.emitted.new_lits.val := mono2.lits.trans lits2
  have origEq : site.original.instrs.val = row2.instrs.val ++ [primRow] := by
    rw [rawBody, ← extraEq]; simp
  have later2 : row2.instrs.val <+: site.original.instrs.val := by rw [origEq]; exact List.prefix_append _ _
  have later1 : row1.instrs.val <+: site.original.instrs.val := grows2.trans later2
  have fit0 : site.state.val_types.val.length < 2 ^ 32 := by
    have := site.lifted.values_fit (mono1.types.trans types1); omega
  obtain ⟨ready1, pre1, done1, vRRead, readGrows1⟩ := LiftReadPrefix.read_step (runtime := runtime) site
    projected unique rowsFit (ReadDone.start site) readR decodedR valueR inRangeR linked lits1 row1At later1
    (types_kept_of_prefix types1) site.lifted.fits.2 fit0
  obtain ⟨ready2, pre2, done2, vERead, readGrows2⟩ := LiftReadPrefix.read_step (runtime := runtime) site
    projected unique rowsFit done1 readE decodedE valueE (argInRange_of_lay (sameLay1) inRangeE) linked lits2
    row2At later2 (types_kept_of_prefix types2) site.lifted.fits.2 (site.lifted.values_fit types1)
  have vRRead2 : (CoreToFullSsa.operand site.entry.params.val vR).read ready2.frame.regs = some raw := by
    show ready2.frame.regs (CoreToFullSsa.slot site.entry.params.val vR) = some raw
    rw [readGrows2.kept vR readGrows1.named]
    exact vRRead
  -- the caught primitive on the target
  have primOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length + extra2.length]? =
      some primRow := by
    rw [origEq, ← extraEq]; simp
  obtain ⟨edge', primBody, rowEdge, primLowered, primAt⟩ := fetch_prim_edge site projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) rowsFit primOriginal
  have closedLen : site.prefixRow.instrs.val.length + extra2.length <
      ({ { row2 with instrs := instrs3 } with term := .Unreachable } : ssa.SsaBlock).instrs.val.length := by
    rw [finalInstrs]; simp
  obtain ⟨handlerTarget, landing, landingAt, noParams, targetIs, kindEq⟩ :=
    caughtKind dispatch handler outer active _ _ _ _ _ rowEdge ⟨_, closedAt, closedLen⟩
  have bodyEq := reraise_lowered landingAt noParams targetIs
    (fun old same => handler_extended (same ▸ projected) site.lifted.installed
      (LiftSsaExt.module_function_at_of_callee unique site.linked) targetIs) primLowered
  subst bodyEq
  have pair : (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [vR, vE]))).val = [vR, vE] := by
    first
      | rfl
      | (simp [alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make]; rfl)
      | simp [alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make]
  have readyPoint : ready2.frame.point = { t.frame.point with pc := t.frame.point.pc + extra2.length } := by
    rw [done2.point, ← extraEq]; simp
  have instruction : LiftBranchTrace.RaiseInstruction runtime program ready2
      ⟨(unpackStacktrace raw).1, reason, (unpackStacktrace raw).2⟩ (some handlerTarget) :=
    .caught (values := [raw, reason]) (by rw [readyPoint]; simpa [pair] using primAt)
      (by simp [pair, vRRead2, vERead]) (by simp [LiftSsaExt.Primitive.eval, Prim.eval] <;> rfl)
  have currentIn : site.current.val < readReason.blocks.val.length := by
    rw [mono2.width, mono1.width]; exact (List.getElem?_eq_some_iff.mp site.prefixAt).1
  have raisedLen : emitted.blocks.val.length = ready.blocks.val.length := by rw [updated3, List.length_set]
  have prefixAll := pre1.append pre2
  refine ⟨ready2, _, handlerTarget, readReason, ready, after, skip, target, edge', extra2.length, _, _, _,
    prefixAll, instruction, kindEq, mono2.fields.1.trans mono1.fields.1, mono2.tables.1.trans mono1.tables.1,
    mono2.tables.2.1.trans mono1.tables.2.1, mono2.tables.2.2.trans mono1.tables.2.2, stack2,
    by rw [mono2.width, mono1.width], currentIn, edgeRun, dispatch, by rw [termLen, raisedLen],
    fun j other => by rw [termOthers j other, updated3, List.getElem?_set_ne (Ne.symm other)],
    .inl finished, primOriginal, rowEdge, targetIs, by rw [readyPoint]; show t.frame.point.modAtom = _; rw [site.targetPc],
    prefixAll.handlers, prefixAll.caught, by rw [mono2.width, mono1.width]; exact stateFits,
    mono1.types.trans mono2.types, by rw [afterTypes, eTypes] <;> exact List.prefix_refl _, ?_⟩
  intro a low
  have low1 : a.val < readStack.val_types.val.length := by
    have := mono1.types.length_le; omega
  rw [readGrows2.kept a low1, readGrows1.kept a low]

/-- **The caught `raise`** as a `RaiseTarget.current`. -/
theorem reraise_caught_target {runtime : Runtime World}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {external : Exports}
    {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (rowsFit : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {first second : beam.BeamArg} {srcR srcE : FullBeam.Src} {raw reason : FullVal}
    {stop : Usize} {handler : Handler} {outer : List Handler}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.runtimeRaiseOpcode false)
    (operands : ins.args.val = [first, second])
    (decodedR : site.context.src first = some srcR) (valueR : srcR.read s.frame.regs = some raw)
    (decodedE : site.context.src second = some srcE) (valueE : srcE.read s.frame.regs = some reason)
    (active : s.frame.handlers = handler :: outer) (uncaught : s.frame.caught = none)
    (inRangeR : ArgInRange site.state first) (inRangeE : ArgInRange site.state second)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (caughtKind : ∀ {skip : Usize} {after : FnLift},
      FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after) →
      LiftHopGeneric.CaughtKindAt site after) :
    LiftBranchTrace.RaiseTarget runtime program s t
      ⟨(unpackStacktrace raw).1, reason, (unpackStacktrace raw).2⟩ :=
  (reraise_caught site projected unique rowsFit code opcode operands decodedR valueR decodedE valueE active uncaught
    inRangeR inRangeE linked stopAt within caughtKind).target active

set_option maxHeartbeats 2400000 in
/-- **The caught `if_end` (73)** under an active source handler: the target loads `if_clause` and
raises it from a `caughtPrimitive` whose handler has the source handler's kind. -/
theorem if_end_caught {runtime : Runtime World}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {external : Exports}
    {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (rowsFit : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {stop : Usize} {tag : U32} {handler : Handler} {outer : List Handler}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.raiseOpcode .ifEnd)
    (tagIs : LiftLiteral.raiseTag site.lifted.input.extra .ifEnd = ok tag)
    (active : s.frame.handlers = handler :: outer) (uncaught : s.frame.caught = none)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (caughtKind : ∀ {skip : Usize} {after : FnLift},
      FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after) →
      LiftHopGeneric.CaughtKindAt site after) :
    CaughtRaise runtime program site ⟨.error, .atom tag.val, .nil⟩ handler := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨_, tv, tagged, atomRun, raiseRun⟩ := if_end_parts code opcode tagIs dispatch
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨keptTypes, keptLits⟩ := site.lifted.emitsIn_kept emission
  have stateFits : site.state.blocks.val.length < 2 ^ 32 := by
    have bound : ssa.verify.NONE.val < 2 ^ 32 := by scalar_tac
    by_contra large
    have last : site.lifted.emitted.blocks.val.length < site.state.blocks.val.length := by omega
    obtain ⟨_, beyond, _⟩ := (site.lifted.emitsIn_retained site.emission).1 _ _ (List.getElem?_eq_getElem last)
    exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp beyond).1
  have atomMono : LiftReadPrefix.Mono site.current site.state tagged := by
    unfold FnLift.const_atom_g at atomRun
    exact LiftReadPrefix.emit_constant_mono atomRun site.active
  obtain ⟨_, _, taggedCur, _, taggedStack, _⟩ := atomMono.fields
  have occupied : site.state.hstack.val ≠ [] := hstack_occupied site.handlers active uncaught
  obtain ⟨edge, ready, edgeRun, finish⟩ := LiftLiteral.raise_error_parts raiseRun
  obtain ⟨readyShape, _, _, rowsKept, protection, typesGrow⟩ :=
    LiftReachableFrames.exception_edge_fields edgeRun (by rw [atomMono.width]; exact stateFits)
  obtain ⟨target, rfl⟩ : ∃ target, edge = some target := by
    cases edge with
    | none => exact absurd (by rw [← taggedStack]; exact protection.mp rfl) occupied
    | some target => exact ⟨target, rfl⟩
  obtain ⟨raised, primRun, termRun⟩ := finish
  rw [FnLift.prim0] at primRun
  obtain ⟨si, siRun, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain rfl : _ = si := Result.ok_injective siRun
  obtain ⟨raisedShape, raisedBlocks⟩ := LiftLiteral.emit_fields primRun
  have tCur : tagged.cur = some site.current := taggedCur.trans site.active
  have readyCur : ready.cur = some site.current := by rw [readyShape]; exact tCur
  rw [readyCur] at raisedBlocks
  obtain ⟨row4', instrs4, found4, updated4, appended4⟩ := raisedBlocks
  -- the constant row
  have stateTypesFit : site.state.val_types.val.length < 2 ^ 32 := by
    obtain ⟨afterTypes, _⟩ := terminate_kept termRun
    have rTypes : raised.val_types = ready.val_types := by rw [raisedShape]
    have : site.state.val_types.val <+: site.fn.val_types.val := by
      rw [site.lifted.types]
      refine List.IsPrefix.trans ?_ keptTypes
      rw [afterTypes, rTypes]
      exact atomMono.types.trans typesGrow
    exact site.lifted.values_fit this
  obtain ⟨c, row2, made, _, _, tVal, row2At, row2Instrs⟩ :=
    LiftReadPrefix.emit_constant_shape (by unfold FnLift.const_atom_g at atomRun; exact atomRun)
      stateTypesFit site.active site.prefixAt
  simp only [ssa.lift.constant_instr] at made
  obtain rfl := (Result.ok_injective made).symm
  rw [rowsKept _ _ row2At] at found4
  obtain rfl := Option.some.inj found4
  have inside4 := (List.getElem?_eq_some_iff.mp (rowsKept _ _ row2At)).1
  have row4At : raised.blocks.val[site.current.val]? = some { row2 with instrs := instrs4 } := by
    rw [updated4]; simp [inside4]
  have raisedCur : raised.cur = some site.current := by rw [raisedShape]; exact readyCur
  obtain ⟨closedAt, finished, termLen, _, termOthers⟩ := terminate_row termRun raisedCur row4At
  let raiseRow : ssa.SsaInstr := .Prim (alloc.vec.Vec.new ssa.ValId) (.Raise beamc_core.abi.EXC_ERROR)
    (LiftGuard.singletonArgument tv) (some target)
  have finalInstrs : ({ { row2 with instrs := instrs4 } with term := .Unreachable } :
      ssa.SsaBlock).instrs.val = site.prefixRow.instrs.val ++ [.ConstAtom tv tag, raiseRow] := by
    show instrs4.val = _
    rw [appended4, row2Instrs]
    simp [raiseRow]
  obtain ⟨rawBody, _, _, _⟩ := closed_rows_target site projected unique rowsFit stopAt within dispatch
    finished closedAt finalInstrs rfl (fun _ => rfl)
  have constOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length + 0]? =
      some (.ConstAtom tv tag) := by
    rw [rawBody]; simp
  have raiseOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length + 1]? = some raiseRow := by
    rw [rawBody]; simp
  have constLowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val
      (.ConstAtom tv tag) (CoreToFullSsa.programLink core funIndex) =
      some (.prim ⟨.move, [.constant (.atom tag.val)],
        [CoreToFullSsa.slot site.entry.params.val tv], none⟩) := rfl
  obtain ⟨constBody, constTranslated, constAt⟩ := site.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) rowsFit constOriginal rfl
  rw [LiftSsaExt.Program.lower_reference constLowered rfl] at constTranslated
  obtain rfl := (Option.some.inj constTranslated).symm
  let atomB : FullVal := .atom tag.val
  let regs1 := t.frame.regs.write (CoreToFullSsa.slot site.entry.params.val tv) atomB
  have p1 : LiftBranchTrace.Prefix runtime program t (t.advance.withRegs regs1) [] :=
    LiftBranchTrace.Prefix.primitive (values := [atomB]) (results := [atomB])
      (by simpa using constAt) (.reference _ _ _ _) (by simp [FullSsa.Operand.read] <;> rfl)
      (by simp [LiftSsaExt.Primitive.eval, Prim.eval] <;> rfl) (by simp [FullSsa.bindResults, regs1])
  let ready1 := t.advance.withRegs regs1
  obtain ⟨edge', raiseBody, rowEdge, raiseLowered, raiseAt⟩ := fetch_prim_edge site projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) rowsFit raiseOriginal
  have closedLen : site.prefixRow.instrs.val.length + 1 <
      ({ { row2 with instrs := instrs4 } with term := .Unreachable } : ssa.SsaBlock).instrs.val.length := by
    rw [finalInstrs]; simp
  obtain ⟨handlerTarget, landing, landingAt, noParams, targetIs, kindEq⟩ :=
    caughtKind dispatch handler outer active _ _ _ _ _ rowEdge ⟨_, closedAt, closedLen⟩
  have errorClass : beamc_core.abi.EXC_ERROR = 2#u64 := by
    first | simp [beamc_core.abi.EXC_ERROR] | (unfold beamc_core.abi.EXC_ERROR; rfl) | decide
  rw [errorClass] at raiseLowered
  have bodyEq := raise_lowered landingAt noParams targetIs raiseLowered
  subst bodyEq
  have singleton : (LiftGuard.singletonArgument tv).val = [tv] := by
    first
      | rfl
      | (simp [LiftGuard.singletonArgument, alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make]; rfl)
  have instruction : LiftBranchTrace.RaiseInstruction runtime program ready1
      ⟨.error, atomB, .nil⟩ (some handlerTarget) :=
    .caught (values := [atomB]) (by
        have point : ready1.frame.point = { t.frame.point with pc := t.frame.point.pc + 1 } := rfl
        rw [point]; simpa [singleton] using raiseAt)
      (by
        have rd : (CoreToFullSsa.operand site.entry.params.val tv).read ready1.frame.regs = some atomB := read_same
        simp [singleton, rd]) rfl
  have currentIn : site.current.val < tagged.blocks.val.length := by
    rw [atomMono.width]; exact (List.getElem?_eq_some_iff.mp site.prefixAt).1
  have raisedLen : raised.blocks.val.length = ready.blocks.val.length := by rw [updated4, List.length_set]
  refine ⟨ready1, _, handlerTarget, tagged, ready, after, skip, target, edge', 1, _, _, _,
    p1, instruction, kindEq, atomMono.fields.1, atomMono.tables.1, atomMono.tables.2.1, atomMono.tables.2.2,
    taggedStack, by rw [atomMono.width], currentIn, edgeRun, dispatch, by rw [termLen, raisedLen],
    fun j other => by rw [termOthers j other, updated4, List.getElem?_set_ne (Ne.symm other)],
    .inl finished, raiseOriginal, rowEdge, targetIs, by show t.frame.point.modAtom = _; rw [site.targetPc],
    p1.handlers, p1.caught, by rw [atomMono.width]; exact stateFits, atomMono.types,
    by
      obtain ⟨afterTypes, _⟩ := terminate_kept termRun
      have rTypes : raised.val_types = ready.val_types := by rw [raisedShape]
      rw [afterTypes, rTypes] <;> exact List.prefix_refl _, ?_⟩
  intro a low
  have slotNe : CoreToFullSsa.slot site.entry.params.val tv ≠ CoreToFullSsa.slot site.entry.params.val a :=
    fun eq => by have := congrArg UScalar.val (CoreToFullSsa.slot_injective _ eq); omega
  show (t.frame.regs.write (CoreToFullSsa.slot site.entry.params.val tv) atomB)
    (CoreToFullSsa.slot site.entry.params.val a) = _
  unfold RegFile.write
  rw [if_neg slotNe]

/-- **The caught `if_end`** as a `RaiseTarget.current`. -/
theorem if_end_caught_target {runtime : Runtime World}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {external : Exports}
    {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (rowsFit : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {stop : Usize} {tag : U32} {handler : Handler} {outer : List Handler}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.raiseOpcode .ifEnd)
    (tagIs : LiftLiteral.raiseTag site.lifted.input.extra .ifEnd = ok tag)
    (active : s.frame.handlers = handler :: outer) (uncaught : s.frame.caught = none)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (caughtKind : ∀ {skip : Usize} {after : FnLift},
      FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after) →
      LiftHopGeneric.CaughtKindAt site after) :
    LiftBranchTrace.RaiseTarget runtime program s t ⟨.error, .atom tag.val, .nil⟩ :=
  (if_end_caught site projected unique rowsFit code opcode tagIs active uncaught stopAt within caughtKind).target
    active

/-- `read_prefix` that also keeps the frame's existing values: every value named before the read
holds the same register on the target after the read prefix (`ReadGrows.kept`). -/
theorem read_prefix_kept {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {arg : beam.BeamArg} {v : ssa.ValId} {readState : FnLift} {src : FullBeam.Src} {x : FullVal}
    (read : FnLift.read site.state site.lifted.input arg site.bytecode = ok (.Ok v, readState))
    (decoded : site.context.src arg = some src) (value : src.read s.frame.regs = some x)
    (inRange : LiftReadPrefix.ArgInRange site.state arg)
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (litsKept : readState.new_lits.val <+: site.lifted.emitted.new_lits.val)
    {readRow : ssa.SsaBlock} (rowAt : readState.blocks.val[site.current.val]? = some readRow)
    (later : readRow.instrs.val <+: site.original.instrs.val)
    (typesPrefix : readState.val_types.val <+: site.fn.val_types.val) :
    ∃ ready, LiftBranchTrace.Prefix runtime program t ready [] ∧ LiftReadPrefix.ReadDone site readState readRow ready ∧
      (CoreToFullSsa.operand site.entry.params.val v).read ready.frame.regs = some x ∧
      ∀ id : ssa.ValId, id.val < site.state.val_types.val.length →
        ready.frame.regs (CoreToFullSsa.slot site.entry.params.val id) =
          t.frame.regs (CoreToFullSsa.slot site.entry.params.val id) := by
  have grown := (LiftReadPrefix.read_mono read site.active).types.length_le
  have valuesFit := site.lifted.values_fit typesPrefix
  obtain ⟨ready, run, done, operandRead, grows⟩ := LiftReadPrefix.read_step site projected unique fits
    (LiftReadPrefix.ReadDone.start site) read decoded value inRange linked litsKept rowAt later
    (LiftMixed.types_kept_of_prefix typesPrefix) site.lifted.fits.2 (by omega)
  exact ⟨ready, run, done, operandRead, grows.kept⟩

end BeamcProofs.Top.LiftExCaught
