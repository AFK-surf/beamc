import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftB0BifTrampoline
import BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites
import BeamcProofs.Top.ExcEdgeLanding

/-! # BIF calls inside a `try`/`catch`, lift side (the caught route)

A `bif`/`gc_bif` with fail label `{f,0}` whose call is not proved total lifts its failure exit to the
active handler (`fail_edge` → `exc_edge`) and emits `CallBif dst m f args (some edge)`. With a handler
in the source frame the stack is not empty, so the edge is present; the extended projection lowers
the installed row to `caughtCall (callImport m f …) target`: the edge came from `exc_edge`
(`ExcEdgeOp`), so it is a handler landing of the kind of the source's innermost handler
(`exc_edge_row_landing`, EXC-EDGE-LANDING, #1572). The site is `ContinuingSite.bifImportCaught`.
-/

namespace BeamcProofs.Top.LiftB0BifCaught

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftB0Bif
open BeamcProofs.Top.LiftB0BifTrampoline

open private named_bif_operands select_bif_arithmetic emit_bif_result from BeamcProofs.Sim.BeamToSsa.LiftLiteral
open private native_call_dispatch_parts from BeamcProofs.Sim.BeamToSsa.LiftLiteral
open scoped BeamcProofs.Sim.BeamToSsa.LiftSelectEdges

variable {World : Type}

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-! ### Lifter side -/

/-- `fail_edge` on the label `0` is the handler edge. -/
theorem fail_edge_zero {st post : FnLift} {input : LiftInput} {index : Usize}
    {r : Aeneas.Std.core.result.Result (Option ssa.BlockId) beamc_core.CompileError}
    (run : FnLift.fail_edge st input (.Label 0#u32) index = ok (r, post)) :
    FnLift.exc_edge st input index = ok (r, post) := by
  unfold FnLift.fail_edge at run
  exact run

/-- The rows after a dispatch are at most those of the lifted function. -/
theorem dispatch_rows_le {core : ssa.SsaProgram} [ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    {stop skip : Usize} {after : FnLift}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after)) :
    after.blocks.val.length ≤ site.lifted.emitted.blocks.val.length := by
  obtain ⟨_, _, rest⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨_, _, blockOut, _, _, _, _, _, suffix, _, _, remaining, last⟩ := rest
  have grown := (LiftEmissionGrowth.emission_steps_grow remaining).trans
    (LiftEmissionGrowth.block_finish_grows last)
  have tail := (LiftEmissionGrowth.function_steps_grow suffix).2.2.length_le
  dsimp only at tail
  have rows := grown.rows.length_le
  dsimp only at rows
  omega

/-- The installed row at a placement: each instruction of the original row from the placement on
is compacted (`set_instr_edge`) into the installed row and fetched `i` past the placement. -/
theorem FramePlacement.installed_at {core : ssa.SsaProgram} [ProgOf core] {s t : Spec.FullMachine.Frame}
    (site : FramePlacement core s t) {program : LiftSsaExt.Program} {external : Spec.FullMachine.Exports}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {instruction : ssa.SsaInstr} {i : Nat}
    (emitted : site.original.instrs.val[site.prefixRow.instrs.val.length + i]? = some instruction) :
    ∃ (ids : alloc.vec.Vec U32) (updated : ssa.SsaInstr) (body : LiftSsaExt.Block),
      ssa.verify.set_instr_edge instruction ids.deref = ok updated ∧
      site.row.instrs.val[site.offset + i]? = some updated ∧
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val updated
        (CoreToFullSsa.programLink core funIndex) = some body ∧
      program.fetch { t.point with pc := t.point.pc + i } = some body := by
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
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
  obtain ⟨movedWidth, runs⟩ := LiftEdges.remap_instruction_runs remapped.2.2.1
  obtain ⟨updated, movedAt, step⟩ := runs _ _ emitted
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
  refine ⟨ids, updated, body, step, kept, translated, ?_⟩
  rw [site.targetPc]
  simpa only [Nat.add_assoc] using fetched

/-- Compaction renumbers a `CallBif` edge. -/
theorem set_instr_edge_callBif_some {d : ssa.ValId} {m n : U32} {args : alloc.vec.Vec ssa.ValId}
    {old : ssa.BlockId} {ids : Slice U32} {updated : ssa.SsaInstr}
    (step : ssa.verify.set_instr_edge (.CallBif d m n args (some old)) ids = ok updated) :
    ∃ new, updated = .CallBif d m n args (some new) := by
  simp only [ssa.verify.set_instr_edge, lift, bind_ok] at step
  obtain ⟨found, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
  exact ⟨found, (Result.ok_injective step).symm⟩

/-- **A `CallBif` whose edge is a handler landing lowers to the caught import call.** -/
theorem lower_call_bif_caught {prog : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {d : ssa.ValId} {m n : U32} {args : alloc.vec.Vec ssa.ValId} {new : U32}
    {handler : LiftSsaExt.ExceptionTarget} {body : LiftSsaExt.Block}
    (caught : LiftSsaExt.exceptionTarget f base new = some handler)
    (lowered : prog.lowerInstr names f base entry (.CallBif d m n args (some new)) link = some body) :
    body = .caughtCall (.callImport m.val n.val (args.val.map (CoreToFullSsa.operand entry))
      (.keep (CoreToFullSsa.slot entry d))) handler := by
  cases prog with
  | reference old => simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr] at lowered
  | extended tables code =>
    simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.callEdge, caught,
      CoreToFullSsa.instr] at lowered
    exact lowered.symm

/-! ### The site -/

/-- **A `bif`/`gc_bif` with fail label `{f,0}` inside a `try`/`catch`, at a frame placement.** The
source reads the operands and calls the BIF with its innermost handler active; the target runs the
operand prefix and the caught import call (`ContinuingSite.bifImportCaught`). -/
theorem bif_caught_site
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : LiftLiteral.NamedBifOpcode ins.opcode)
    {bifArg : beam.BeamArg} {operandArgs : Slice beam.BeamArg} {dst : LiftFrame.Register}
    (split : named_bif_operands (ins.opcode = 124#u16 || ins.opcode = 125#u16 || ins.opcode = 152#u16)
      (alloc.vec.Vec.deref ins.args) = ok (.Label 0#u32, bifArg, operandArgs, dst.operand))
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (inRange : ∀ a ∈ operandArgs.val, LiftReadPrefix.ArgInRange site.state a)
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    {m f : Nat} {srcs : List FullBeam.Src} {values : List FullVal}
    (fetched : source.fetch s.frame.point = some (.reference (.exec (.callBif m f) srcs [dst.beamSlot] none)))
    (sources : ∀ (i : Nat) (arg : beam.BeamArg), operandArgs.val[i]? = some arg →
      ∃ src x, site.context.src arg = some src ∧ src.read s.frame.regs = some x ∧ values[i]? = some x)
    (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (width : values.length = operandArgs.val.length)
    (mfa : ∀ mg fg, FnLift.bif_mfa site.state site.lifted.input bifArg site.bytecode = ok (.Ok (mg, fg)) →
      mg.val = m ∧ fg.val = f)
    (plain : ∀ st ready chosen (args : alloc.vec.Vec ssa.ValId) (edge : Option ssa.BlockId) (mg fg : U32),
      select_bif_arithmetic st site.lifted.input mg fg args edge = ok (ready, chosen) → chosen = none)
    (partialCall : ∀ e, FnLift.eff site.state site.bytecode = ok e → e.bif_total = false)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (targetBuiltin : program.tables.exports m f values.length = .builtin)
    (notApply : runtime.isApply m f values.length = false)
    {handler : Handler} {outer : List Handler} (sourceHandler : s.frame.handlers = handler :: outer)
    -- `EDGE-LANDS` (LIFTHOP_OPEN): the exception edge of the caught call the target reaches lands
    (lands : ∀ {ready : State World} {events : Trace} {call : FullSsa.Term} {edge : LiftSsaExt.ExceptionTarget},
      LiftBranchTrace.Prefix runtime program t ready events →
      program.fetch ready.frame.point = some (.caughtCall call edge) →
      EdgeLands core program s.frame ready.frame handler outer edge)
    {outcome : BifOutcome} {world : World} {bifTrace : Trace}
    (invoked : runtime.bifStep s.process.world s.currentModule m f values = (outcome, world, bifTrace)) :
    ContinuingSite runtime source program core s t := by
  have projected := setting.links
  have fits := site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  -- the dispatch
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  have rowsFinal := dispatch_rows_le site stopAt within dispatch
  have emittedFits : site.lifted.emitted.blocks.val.length < 2 ^ 32 - 1 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.numBits] at this
    omega
  obtain ⟨skipZero, failure', bifArg', operandArgs', dst', split', lifted⟩ := bif_dispatch found opcode dispatch
  rw [split] at split'
  obtain ⟨rfl, rfl, rfl, rfl⟩ : .Label 0#u32 = failure' ∧ bifArg = bifArg' ∧ operandArgs = operandArgs' ∧
      dst.operand = dst' := by
    have := Result.ok_injective split'
    simp only [Prod.mk.injEq] at this
    exact this
  obtain ⟨mg, fg, vals, ready, edged, edge, mfaRun, readRun, choice, emitRun⟩ := lift_bif_parts lifted
  obtain ⟨mEq, fEq⟩ := mfa mg fg mfaRun
  subst mEq fEq
  have readRun0 := readRun
  -- the reads keep the analysis tables
  have tablesRead := LiftEmissionEffects.Worker.read_list _ _ _ _ _ readRun0
  have effSame : FnLift.eff ready site.bytecode = FnLift.eff site.state site.bytecode := by
    have start : ready.fi.start = site.state.fi.start := congrArg (fun x => x.1) tablesRead
    have effs : ready.effs = site.state.effs := congrArg (fun x => x.2.1) tablesRead
    unfold FnLift.eff
    rw [start, effs]
  -- the failure edge is the handler edge
  have excRun : FnLift.exc_edge ready site.lifted.input site.bytecode = ok (.Ok edge, edged) := by
    rcases choice with ⟨e, effRun, total, _, _⟩ | ⟨e, effRun, _, failRun⟩
    · rw [effSame] at effRun
      rw [partialCall e effRun] at total
      cases total
    · exact fail_edge_zero failRun
  -- the operand reads
  unfold FnLift.read_list at readRun
  have readMono := LiftReadPrefix.read_list_loop_mono site.state _ _ _ _ _ operandArgs site.bytecode _ _
    site.active readRun
  obtain ⟨rowF, rowAtF, grownF⟩ := readMono.row _ site.prefixAt
  have readyActive : ready.cur = some site.current := readMono.fields.2.2.1.trans site.active
  obtain ⟨regsR, layR, curR, bendR, hstackR, litBaseR⟩ := readMono.fields
  obtain ⟨d, allocated, emitted, allocate, emitRun', writeRun⟩ :=
    emit_bif_parts emitRun (fun st rd ch run => plain st rd ch vals edge mg fg run)
  -- growth through the dispatch
  have wideOf : ∀ st : FnLift, LiftEmissionGrowth.Names (2 ^ 32) (LiftEmissionGrowth.count st) st.regs.val := by
    intro st _ v _
    have : v.val < 2 ^ 32 := by scalar_tac
    omega
  have heldOf : ∀ st : FnLift, LiftEmissionGrowth.Keeps (2 ^ 32) st st := fun st =>
    ⟨rfl, le_refl _, .refl _, ⟨wideOf st, rfl⟩, rfl, rfl, LiftEmissionGrowth.frozen_refl _, List.prefix_rfl,
      List.prefix_rfl⟩
  have readPost := LiftEmissionGrowth.Worker.read_list _ _ _ _ (heldOf site.state) _ readRun0
  have excPost := LiftEmissionGrowth.Worker.exc_edge _ _ _ (heldOf ready) _ excRun
  have allocPost := LiftEmissionGrowth.Worker.new_val _ _ excPost.1 _ allocate
  have emitPost := LiftEmissionGrowth.Worker.emit _ _ allocPost.2.1 _ emitRun'
  have writePost := LiftEmissionGrowth.Worker.write _ _ _ _ _ emitPost.1
    (show d.val < max (2 ^ 32) _ by have : d.val < 2 ^ 32 := by scalar_tac
                                    omega) _ writeRun
  have keptAfter := writePost.1
  have typesRA : ready.val_types.val <+: after.val_types.val := keptAfter.2.2.2.2.2.2.2.1
  have litsRA : ready.new_lits.val <+: after.new_lits.val := keptAfter.2.2.2.2.2.2.2.2
  have readyRows : ready.blocks.val.length < 2 ^ 32 := by
    have r0 := excPost.2.2
    have r1 := allocPost.2.2.2
    have r2 := emitPost.2.2
    have r3 := writePost.2.2
    simp only [LiftEmissionGrowth.rows] at r0 r1 r2 r3
    omega
  -- the handler edge is present
  obtain ⟨edgedShape, typesLe, _, rowsKept, noneIff, -⟩ :=
    LiftReachableFrames.exception_edge_fields excRun readyRows
  have stackFull : ready.hstack.val ≠ [] := by
    intro empty
    have h := site.handlers.1
    rw [sourceHandler, ← hstackR, empty] at h
    simp at h
  obtain ⟨old, rfl⟩ : ∃ old, edge = some old := by
    cases edge with
    | none => exact absurd (noneIff.mp rfl) stackFull
    | some old => exact ⟨old, rfl⟩
  -- the value, the row and the write
  have allocFields : allocated = { edged with val_types := allocated.val_types } :=
    LiftRegisters.value_allocation_shape allocate
  obtain ⟨emitShape, emitRow⟩ := LiftLiteral.emit_fields emitRun'
  have allocCur : allocated.cur = some site.current := by
    rw [allocFields]; change edged.cur = _; rw [edgedShape]; exact readyActive
  rw [allocCur] at emitRow
  obtain ⟨rowA, instrsN, rowAAt, emittedBlocks, instrsEq⟩ := emitRow
  have rowAEq : rowA = rowF := by
    have blocksEq : allocated.blocks = edged.blocks := by rw [allocFields]
    rw [blocksEq, rowsKept _ _ rowAtF] at rowAAt
    exact (Option.some.inj rowAAt).symm
  subst rowA
  have emittedLay : emitted.lay = site.state.lay := by
    rw [emitShape, allocFields]; change edged.lay = _; rw [edgedShape]; exact layR
  have emittedRegs : emitted.regs = site.state.regs := by
    rw [emitShape, allocFields]; change edged.regs = _; rw [edgedShape]; exact regsR
  have dstRangeE : dst.inRange emitted := by
    cases dst <;> simpa only [LiftFrame.Register.inRange, emittedLay] using dstRange
  have sizedE : LiftFrame.RegistersSized emitted := by
    have w := site.registerWidth
    unfold LiftFrame.RegistersSized at w ⊢
    rw [emittedRegs, emittedLay]; exact w
  obtain ⟨writeShape, writeRegs⟩ := LiftF0Sites.write_register dstRangeE sizedE writeRun
  have afterTypes : after.val_types = allocated.val_types := by rw [writeShape, emitShape]
  have edgedBelow : edged.val_types.val.length < 2 ^ 32 := by
    have c2 := emitPost.2.1
    have c3 := writePost.2.1
    have c1 := allocPost.2.2.1
    simp only [LiftEmissionGrowth.count] at c1 c2 c3
    omega
  obtain ⟨_, allocTypes, dVal⟩ := LiftReadPrefix.new_val_shape allocate edgedBelow
  -- the row the dispatch leaves
  let nextRow : ssa.SsaBlock := { rowF with instrs := instrsN }
  have nextAt : after.blocks.val[site.current.val]? = some nextRow := by
    have inside : site.current.val < allocated.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAAt).1
    rw [writeShape]
    change emitted.blocks.val[site.current.val]? = _
    rw [emittedBlocks, List.getElem?_set_self inside]
  have afterActive : after.cur = some site.current := by
    rw [writeShape]; change emitted.cur = _; rw [emitShape]; exact allocCur
  have instrsVal : instrsN.val = rowF.instrs.val ++ [.CallBif d mg fg vals (some old)] := instrsEq
  -- the row in the retained function
  obtain ⟨next, nextIdx, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨final, atFinal, _, finalBody⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have laterF : rowF.instrs.val <+: site.original.instrs.val :=
    (show rowF.instrs.val <+: nextRow.instrs.val by
      change rowF.instrs.val <+: instrsN.val
      rw [instrsVal]; exact List.prefix_append _ _).trans finalBody
  have typesF : ready.val_types.val <+: site.fn.val_types.val := typesRA.trans typesKept
  have litsF : ready.new_lits.val <+: site.lifted.emitted.new_lits.val := litsRA.trans litsKept
  -- the operand prefix
  dsimp only at readRun
  obtain ⟨readyT, setup, doneT, targetRead, _⟩ :=
    LiftReadPrefix.read_list_loop_prefix (runtime := runtime) site projected unique fits operandArgs sources width inRange linked
      rowAtF laterF typesF litsF _ site.state site.prefixRow t
      (alloc.vec.Vec.with_capacity ssa.ValId (Slice.len operandArgs)) 0#usize rfl (by simp)
      (LiftReadPrefix.ReadDone.start site) (by simp [alloc.vec.Vec.with_capacity])
      (by simp [alloc.vec.Vec.with_capacity]) readRun
  -- the installed BIF row
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  have grown := grownF.length_le
  have callAt : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (rowF.instrs.val.length - site.prefixRow.instrs.val.length)]? =
        some (.CallBif d mg fg vals (some old)) := by
    obtain ⟨suffix, complete⟩ := finalBody
    rw [Nat.add_sub_cancel' grown, ← complete]
    change (instrsN.val ++ suffix)[rowF.instrs.val.length]? = _
    rw [instrsVal]
    simp
  obtain ⟨ids, updated, body, step, keptCall, lowered, atCode⟩ :=
    FramePlacement.installed_at site projected located fits callAt
  obtain ⟨new, rfl⟩ := set_instr_edge_callBif_some step
  -- the edge came from `exc_edge` (`ExcEdgeOp`), so it is a handler landing of the active kind
  have labelsRead := LiftBoundsFields.Worker.read_list _ _ _ _ _ readRun0
  have labelsR : ready.label_block = site.state.label_block := congrArg (fun x => x.2.2.1) labelsRead
  have growsRead : LiftEmissionGrowth.Grows site.state ready :=
    LiftEmissionGrowth.grows_of_keeps fun _ held => (LiftEmissionGrowth.Worker.read_list _ _ _ _ held _ readRun0).1
  have growsTail : LiftEmissionGrowth.Grows edged after := LiftEmissionGrowth.grows_of_keeps fun _ held => by
    have a := LiftEmissionGrowth.Worker.new_val _ _ held _ allocate
    have e := LiftEmissionGrowth.Worker.emit _ _ a.2.1 _ emitRun'
    exact (LiftEmissionGrowth.Worker.write _ _ _ _ _ e.1 (lt_of_lt_of_le a.1 (max_le_max (le_refl _) e.2.1))
      _ writeRun).1
  have callAtJ : site.original.instrs.val[rowF.instrs.val.length]? = some (.CallBif d mg fg vals (some old)) := by
    rw [← Nat.add_sub_cancel' grown]; exact callAt
  have op : ExcEdgeOp site (site.offset + (rowF.instrs.val.length - site.prefixRow.instrs.val.length)) :=
    ⟨ready, edged, after, site.bytecode, site.block, next, old, rowF.instrs.val.length, _, excRun, growsRead,
      hstackR, labelsR, readyActive, growsTail, emission, callAtJ, rfl, by rw [site.offsetEq]; omega⟩
  obtain ⟨target, caught, kindEq⟩ := exc_edge_row_landing setting codeFits site op keptCall
    (ordinary := .CallBif d mg fg vals none) (edge := new) rfl sourceHandler uncaught
  rw [lower_call_bif_caught caught lowered] at atCode
  have targetAt : program.fetch readyT.frame.point = some (.caughtCall (.callImport mg.val fg.val
      (vals.val.map (CoreToFullSsa.operand site.entry.params.val))
      (.keep (CoreToFullSsa.slot site.entry.params.val d))) target) := by
    rw [doneT.point]; exact atCode
  have sameModule : s.currentModule = readyT.currentModule := by
    show s.frame.point.modAtom = readyT.frame.point.modAtom
    rw [doneT.point, site.sourceMod, site.functionMod, site.targetPc]
  -- a returned value resumes at the next bytecode
  have handlersReady : FrameHandlersAgree site.context site.state s.frame readyT.frame :=
    LiftB0MapSite.handlers_of_same site.handlers doneT.handlersTarget.1 doneT.handlersTarget.2
  have layoutA : after.lay = site.state.lay := by rw [writeShape]; exact emittedLay
  have liftSame : dst.liftSlot emitted = dst.liftSlot site.state := by
    cases dst <;> simp only [LiftFrame.Register.liftSlot, emittedLay]
  have writtenRegs : after.regs.val = ready.regs.val.set (dst.liftSlot site.state) (some d) := by
    rw [writeRegs, emittedRegs, liftSame, regsR]
  have stackA : after.hstack = site.state.hstack := by
    rw [writeShape]; change emitted.hstack = _
    rw [emitShape, allocFields]; change edged.hstack = _; rw [edgedShape]; exact hstackR
  have targetPcA : readyT.advance.frame.point =
      { t.frame.point with pc := t.frame.point.pc + (nextRow.instrs.val.length - site.prefixRow.instrs.val.length) } := by
    have lenN : nextRow.instrs.val.length = rowF.instrs.val.length + 1 := by
      change instrsN.val.length = _; rw [instrsVal]; simp
    show { readyT.frame.point with pc := readyT.frame.point.pc + 1 } = _
    rw [doneT.point, lenN]
    simp only
    congr 1
    omega
  have freshD : ready.val_types.val.length ≤ d.val := by rw [dVal]; exact typesLe
  exact .bifImportCaught fetched srcsRead setup targetAt targetRead sameModule targetBuiltin sourceHandler
    site.handlers.2.1 kindEq (lands setup targetAt) invoked (fun value _ =>
      ⟨s.frame.regs.write dst.beamSlot value, rfl,
        LiftPrimDispatchSites.FramePlacement.prim_write_successor (value := value) site doneT stopAt
          within dispatch nextIdx afterActive nextAt (by rw [nextIdx, skipZero]; exact nextPc) targetPcA dstRange
          aliasFree layoutA writtenRegs stackA freshD handlersReady⟩) notApply

/-! ### The family: one site for every BIF call -/

/-- An empty handler stack gives no handler edge and leaves the state as it is. -/
theorem exc_edge_empty {st post : FnLift} {input : LiftInput} {index : Usize} {edge : Option ssa.BlockId}
    (empty : st.hstack.val = [])
    (run : FnLift.exc_edge st input index = ok (.Ok edge, post)) : edge = none ∧ post = st := by
  unfold FnLift.exc_edge at run
  simp only [alloc.vec.Vec.is_empty, bind_ok] at run
  split at run
  · have h := Result.ok_injective run
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · rename_i occupied
    exact absurd empty (by simpa using occupied)

/-- **Every placed `bif`/`gc_bif` call (`bif0/1/2`, `gc_bif1/2/3`) is a continuing site**, routed by
the lifter's own choice: a call the analysis proves total, or one with fail label `0` and no handler,
is the edge-free import call (`bif_import_site`); one with a nonzero fail label is the trampoline
route (`bif_trampoline_site`); one with fail label `0` inside a `try`/`catch` is the caught route
(`bif_caught_site`). `totalSafe` is the BIF-semantics gate: a call the analysis proves total does
not raise. -/
theorem bif_site (argsRead : EdgeArgsRead)
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : LiftLiteral.NamedBifOpcode ins.opcode)
    {destLabel : U32} {bifArg : beam.BeamArg} {operandArgs : Slice beam.BeamArg} {dst : LiftFrame.Register}
    (split : named_bif_operands (ins.opcode = 124#u16 || ins.opcode = 125#u16 || ins.opcode = 152#u16)
      (alloc.vec.Vec.deref ins.args) = ok (.Label destLabel, bifArg, operandArgs, dst.operand))
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (inRange : ∀ a ∈ operandArgs.val, LiftReadPrefix.ArgInRange site.state a)
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    {m f : Nat} {srcs : List FullBeam.Src} {values : List FullVal} {fail : Option Nat}
    (fetched : source.fetch s.frame.point = some (.reference (.exec (.callBif m f) srcs [dst.beamSlot] fail)))
    (failOf : (destLabel = 0#u32 → fail = none) ∧
      (destLabel ≠ 0#u32 → ∃ pc, fail = some pc ∧ site.context.pc destLabel.val = some pc))
    (sources : ∀ (i : Nat) (arg : beam.BeamArg), operandArgs.val[i]? = some arg →
      ∃ src x, site.context.src arg = some src ∧ src.read s.frame.regs = some x ∧ values[i]? = some x)
    (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (width : values.length = operandArgs.val.length)
    (mfa : ∀ mg fg, FnLift.bif_mfa site.state site.lifted.input bifArg site.bytecode = ok (.Ok (mg, fg)) →
      mg.val = m ∧ fg.val = f)
    (plain : ∀ st ready chosen (args : alloc.vec.Vec ssa.ValId) (edge : Option ssa.BlockId) (mg fg : U32),
      select_bif_arithmetic st site.lifted.input mg fg args edge = ok (ready, chosen) → chosen = none)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (targetBuiltin : program.tables.exports m f values.length = .builtin)
    (notApply : runtime.isApply m f values.length = false)
    (notTry : destLabel ≠ 0#u32 → LabelNotTry site destLabel) -- `LABEL-NOT-TRY` (LIFTHOP_OPEN)
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    -- `EDGE-LANDS` (LIFTHOP_OPEN): under an active handler, the caught call's exception edge lands
    (lands : ∀ {handler : Handler} {outer : List Handler}, s.frame.handlers = handler :: outer →
      ∀ {ready : State World} {events : Trace} {call : FullSsa.Term} {edge : LiftSsaExt.ExceptionTarget},
        LiftBranchTrace.Prefix runtime program t ready events →
        program.fetch ready.frame.point = some (.caughtCall call edge) →
        EdgeLands core program s.frame ready.frame handler outer edge)
    {outcome : BifOutcome} {world : World} {bifTrace : Trace}
    (invoked : runtime.bifStep s.process.world s.currentModule m f values = (outcome, world, bifTrace))
    (totalSafe : ∀ e, FnLift.eff site.state site.bytecode = ok e → e.bif_total = true →
      ∀ exc, outcome ≠ .raised exc) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  have fits := site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  by_cases total : ∃ e, FnLift.eff site.state site.bytecode = ok e ∧ e.bif_total = true
  · obtain ⟨e, effRun, isTotal⟩ := total
    refine bif_import_site setting site unique fits stopAt within found opcode split linked inRange dstRange
      aliasFree fetched sources srcsRead width mfa plain ?_ nextPc targetBuiltin notApply invoked ?_
    · intro ready edge edged _ effSame choice
      rcases choice with ⟨_, _, _, rfl, rfl⟩ | ⟨e', effRun', partial', _⟩
      · exact ⟨rfl, rfl⟩
      · rw [effSame, effRun] at effRun'
        obtain rfl := Result.ok_injective effRun'
        rw [isTotal] at partial'
        cases partial'
    · intro exc raised
      exact absurd raised (totalSafe e effRun isTotal exc)
  · have partialCall : ∀ e, FnLift.eff site.state site.bytecode = ok e → e.bif_total = false := by
      intro e effRun
      cases h : e.bif_total
      · rfl
      · exact absurd ⟨e, effRun, h⟩ total
    by_cases zero : destLabel = 0#u32
    · subst zero
      obtain rfl := failOf.1 rfl
      cases handlers : s.frame.handlers with
      | nil =>
        refine bif_import_site setting site unique fits stopAt within found opcode split linked inRange dstRange
          aliasFree fetched sources srcsRead width mfa plain ?_ nextPc targetBuiltin notApply invoked ?_
        · intro ready edge edged stack _ choice
          rcases choice with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, failRun⟩
          · exact ⟨rfl, rfl⟩
          · have empty : ready.hstack.val = [] := by
              have h := site.handlers.1
              rw [handlers, uncaught, ← stack] at h
              simpa using h
            exact exc_edge_empty empty (fail_edge_zero failRun)
        · intro exc _
          exact ⟨rfl, handlers, site.handlers.2.1⟩
      | cons handler outer =>
        exact ⟨none, bif_caught_site setting codeFits site uncaught stopAt within found opcode split linked inRange dstRange
          aliasFree fetched sources srcsRead width mfa plain partialCall nextPc targetBuiltin notApply handlers (lands handlers) invoked⟩
    · obtain ⟨pc, rfl, failPc⟩ := failOf.2 zero
      exact ⟨_, .placed site (bif_trampoline_site argsRead setting codeFits site stopAt within found opcode split
        zero linked inRange dstRange aliasFree fetched failPc sources srcsRead width mfa plain partialCall nextPc
        (notTry zero) process)⟩

/-! ### `bif0` (9): no operands, no edge -/

/-- **`bif0`, its parts.** The import's atoms, one fresh value, one edge-free `CallBif` row with no
operands, then the destination write. -/
theorem bif0_parts {state after : FnLift} {input : LiftInput} {args : Slice beam.BeamArg} {index : Usize}
    (run : FnLift.lift_named_call state input args 9#u16 index = ok (.Ok (), after)) :
    ∃ (bifArg dstArg : beam.BeamArg) (mg fg : U32) (d : ssa.ValId) (allocated emitted : FnLift),
      args.val[0]? = some bifArg ∧ args.val[1]? = some dstArg ∧
      FnLift.bif_mfa state input bifArg index = ok (.Ok (mg, fg)) ∧
      FnLift.new_val state .Term = ok (d, allocated) ∧
      FnLift.emit allocated (.CallBif d mg fg (alloc.vec.Vec.new ssa.ValId) none) = ok emitted ∧
      FnLift.write emitted input dstArg d index = ok (.Ok (), after) := by
  unfold FnLift.lift_named_call at run
  reduce_at run
  obtain ⟨ba, baAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨r, mfaRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok v =>
    obtain ⟨mg, fg⟩ := v
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨d, allocated⟩, allocate, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨emitted, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨ba1, ba1At, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r1, written⟩, writeRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r1 with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u =>
      cases u
      simp [core.result.Result.Insts.CoreOpsTry.branch] at run
      subst run
      obtain ⟨inside0, val0⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ baAt
      obtain ⟨inside1, val1⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ ba1At
      refine ⟨ba, ba1, mg, fg, d, allocated, emitted, ?_, ?_, mfaRun, allocate, emitRun, writeRun⟩
      · have h : args.val[(0#usize).val]? = some ba := by rw [List.getElem?_eq_getElem inside0, val0]
        exact h
      · have h : args.val[(1#usize).val]? = some ba1 := by rw [List.getElem?_eq_getElem inside1, val1]
        exact h

/-- **A placed `bif0` (9) call is a continuing site.** The source calls the BIF with no operands
(`lowerBif ctx none i []`); the target runs the linked import call at the placement itself
(`LocalStepSite.bifImport`, or `ContinuingSite.bifImportRaise` with no handler). The lifter never
gives `bif0` an edge, so a raise inside a `try` is excluded by the BIF-semantics gate (`raiseClear`). -/
theorem bif0_site
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source)
    (site : FramePlacement core s.frame t.frame)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 9#u16)
    {bifArg : beam.BeamArg} {dst : LiftFrame.Register}
    (bifAt : ins.args.val[0]? = some bifArg) (dstAt : ins.args.val[1]? = some dst.operand)
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    {m f : Nat}
    (fetched : source.fetch s.frame.point = some (.reference (.exec (.callBif m f) [] [dst.beamSlot] none)))
    (mfa : ∀ mg fg, FnLift.bif_mfa site.state site.lifted.input bifArg site.bytecode = ok (.Ok (mg, fg)) →
      mg.val = m ∧ fg.val = f)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (targetBuiltin : program.tables.exports m f 0 = .builtin)
    {outcome : BifOutcome} {world : World} {bifTrace : Trace}
    (invoked : runtime.bifStep s.process.world s.currentModule m f [] = (outcome, world, bifTrace))
    (raiseClear : ∀ exc, outcome = .raised exc → s.frame.handlers = []) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  have projected := setting.links
  have fits := site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨_, typesKept, _, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  obtain ⟨skipped, named⟩ := native_call_dispatch_parts found (.inl (.inr opcode)) dispatch
  rw [opcode] at named
  obtain ⟨bifArg', dstArg, mg, fg, d, allocated, emitted, bifAt', dstAt', mfaRun, allocate, emitRun, writeRun⟩ :=
    bif0_parts named
  have argsEq : (alloc.vec.Vec.deref ins.args).val = ins.args.val := by simp only [BeamcProofs.Ssa.deref_val]
  rw [argsEq, bifAt] at bifAt'
  rw [argsEq, dstAt] at dstAt'
  obtain rfl := Option.some.inj bifAt'
  obtain rfl := Option.some.inj dstAt'
  obtain ⟨mEq, fEq⟩ := mfa mg fg mfaRun
  subst mEq fEq
  -- the value, the row and the write
  have allocFields : allocated = { site.state with val_types := allocated.val_types } :=
    LiftRegisters.value_allocation_shape allocate
  obtain ⟨emitShape, emitRow⟩ := LiftLiteral.emit_fields emitRun
  have allocCur : allocated.cur = some site.current := by rw [allocFields]; exact site.active
  rw [allocCur] at emitRow
  obtain ⟨rowA, instrsN, rowAAt, emittedBlocks, instrsEq⟩ := emitRow
  have rowAEq : rowA = site.prefixRow := by
    have blocksEq : allocated.blocks = site.state.blocks := by rw [allocFields]
    rw [blocksEq, site.prefixAt] at rowAAt
    exact (Option.some.inj rowAAt).symm
  subst rowA
  have emittedLay : emitted.lay = site.state.lay := by rw [emitShape, allocFields]
  have emittedRegs : emitted.regs = site.state.regs := by rw [emitShape, allocFields]
  have dstRangeE : dst.inRange emitted := by
    cases dst <;> simpa only [LiftFrame.Register.inRange, emittedLay] using dstRange
  have sizedE : LiftFrame.RegistersSized emitted := by
    have w := site.registerWidth
    unfold LiftFrame.RegistersSized at w ⊢
    rw [emittedRegs, emittedLay]; exact w
  obtain ⟨writeShape, writeRegs⟩ := LiftF0Sites.write_register dstRangeE sizedE writeRun
  have afterTypes : after.val_types = allocated.val_types := by rw [writeShape, emitShape]
  have allocLen : allocated.val_types.val.length = site.state.val_types.val.length + 1 := by
    have h1 := allocate
    unfold FnLift.new_val at h1
    obtain ⟨types, pushed, h1⟩ := (bind_eq_ok _ _ _).mp h1
    obtain ⟨_, _, h1⟩ := (bind_eq_ok _ _ _).mp h1
    simp only [lift, bind_ok] at h1
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
    rw [BeamcProofs.Ssa.push_ok _ _ _ pushed]
    simp
  have stateBelow : site.state.val_types.val.length < 2 ^ 32 := by
    have := valuesFit
    rw [afterTypes] at this
    omega
  obtain ⟨_, _, dVal⟩ := LiftReadPrefix.new_val_shape allocate stateBelow
  let nextRow : ssa.SsaBlock := { site.prefixRow with instrs := instrsN }
  have nextAt : after.blocks.val[site.current.val]? = some nextRow := by
    have inside : site.current.val < allocated.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAAt).1
    rw [writeShape]
    change emitted.blocks.val[site.current.val]? = _
    rw [emittedBlocks, List.getElem?_set_self inside]
  have afterActive : after.cur = some site.current := by
    rw [writeShape]; change emitted.cur = _; rw [emitShape]; exact allocCur
  have instrsVal : instrsN.val = site.prefixRow.instrs.val ++ [.CallBif d mg fg (alloc.vec.Vec.new ssa.ValId) none] :=
    instrsEq
  obtain ⟨next, nextIdx, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨final, atFinal, _, finalBody⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  -- the linked import call at the placement
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  have inOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length + 0]? =
      some (.CallBif d mg fg (alloc.vec.Vec.new ssa.ValId) none) := by
    obtain ⟨suffix, complete⟩ := finalBody
    rw [← complete]
    change (instrsN.val ++ suffix)[site.prefixRow.instrs.val.length + 0]? = _
    rw [instrsVal]
    simp
  obtain ⟨body, lowered, atCode⟩ := site.fetch_data_instruction projected located fits inOriginal
    (by simp [ssa.verify.instr_edge])
  rw [callBif_lowered lowered] at atCode
  have targetAt : program.fetch t.frame.point = some (.reference (.control (.callImport mg.val fg.val
      ((alloc.vec.Vec.new ssa.ValId).val.map (CoreToFullSsa.operand site.entry.params.val))
      (.keep (CoreToFullSsa.slot site.entry.params.val d))))) := by
    simpa using atCode
  have targetRead : ((alloc.vec.Vec.new ssa.ValId).val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
      (FullSsa.Operand.read t.frame.regs) = some [] := by
    simp [alloc.vec.Vec.new]
  have sameModule : s.currentModule = t.currentModule := by
    show s.frame.point.modAtom = t.frame.point.modAtom
    rw [site.sourceMod, site.functionMod, site.targetPc]
  have srcsRead : ([] : List FullBeam.Src).mapM (FullBeam.Src.read s.frame.regs) = some [] := rfl
  have setup := LiftBranchTrace.Prefix.refl runtime program t
  cases outcome
  case raised exc =>
    have sourceClear := raiseClear exc rfl
    exact ⟨none, .bifImportRaise fetched srcsRead setup targetAt targetRead sameModule targetBuiltin sourceClear
      site.handlers.2.1 invoked (by simp [Runtime.isApply])⟩
  rename_i value
  have written : s.frame.regs.writeMany [dst.beamSlot] [value] = some (s.frame.regs.write dst.beamSlot value) := rfl
  have layoutA : after.lay = site.state.lay := by rw [writeShape]; exact emittedLay
  have liftSame : dst.liftSlot emitted = dst.liftSlot site.state := by
    cases dst <;> simp only [LiftFrame.Register.liftSlot, emittedLay]
  have writtenRegs : after.regs.val = site.state.regs.val.set (dst.liftSlot site.state) (some d) := by
    rw [writeRegs, emittedRegs, liftSame]
  have stackA : after.hstack = site.state.hstack := by
    rw [writeShape]; change emitted.hstack = _; rw [emitShape, allocFields]
  have targetPcA : t.advance.frame.point =
      { t.frame.point with pc := t.frame.point.pc + (nextRow.instrs.val.length - site.prefixRow.instrs.val.length) } := by
    have lenN : nextRow.instrs.val.length = site.prefixRow.instrs.val.length + 1 := by
      change instrsN.val.length = _; rw [instrsVal]; simp
    show { t.frame.point with pc := t.frame.point.pc + 1 } = _
    rw [lenN]
    simp
  have resume := LiftPrimDispatchSites.FramePlacement.prim_write_successor (value := value) site
    (LiftReadPrefix.ReadDone.start site) stopAt within dispatch nextIdx afterActive nextAt
    (by rw [nextIdx, ← skipped]; exact nextPc) targetPcA dstRange aliasFree layoutA writtenRegs stackA
    (by rw [dVal]) site.handlers
  exact ⟨none, .placed site (.bifImport fetched srcsRead setup targetAt targetRead sameModule targetBuiltin
    invoked written resume (by simp [Runtime.isApply]))⟩

end BeamcProofs.Top.LiftB0BifCaught
