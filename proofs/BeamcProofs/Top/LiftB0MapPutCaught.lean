import BeamcProofs.Top.LiftB0MapPutSite

/-! # The `put_map_assoc|exact` site under an active handler (maps put, Front C)

With the fail operand `{f,0}` and an active handler, the lifter gives the update the exception edge
of the handler (`FnLift.exc_edge`), so the target row is a `caughtPrimitive`:

* the update returns: `LocalStepSite.fallibleValues` on the caught primitive row (#1632);
* it fails: both sides raise (#1632's `RaiseSource.primitive`, `RaiseTarget.current`), and the target's edge
  lands where `LandingOrigin` says (`CaughtRaise.lands_any`, EDGE-LANDS for both handler kinds).

The edge names a handler of the active handler's kind by `exc_edge_landing` (EXC-EDGE-LANDING), whose
`fiEnd` parameter (the function end opcode) this site passes through.
-/

namespace BeamcProofs.Top.LiftB0MapPutSite

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa.LiftBranchTrace (Prefix)
open BeamcProofs.Sim.BeamToSsa.LiftFrame (RegistersAgree RegistersSized Register)
open BeamcProofs.Top.LiftReadPrefix
open BeamcProofs.Top.LiftB0MapPut
open private mapM_some_length mapM_some_getElem from BeamcProofs.Top.LiftReadPrefix
open BeamcProofs.Top.LiftHopGeneric

variable {World : Type}

set_option maxHeartbeats 2000000 in
/-- **The `put_map_assoc|exact` site under an active handler** (fail operand `{f,0}`): a
`fallibleValues` step when the update returns, a `raiseSite` whose edge lands when it fails. -/
theorem putMap_site_caught {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {external : Exports}
    {real : RealLift core} {folded' : LiftGuard.SourceProgram}
    (setting : Setting runtime core real program folded') (codeFits : F0CodeFits real)
    {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (rowsFit : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (agree : StatesAgree core program s t)
    {ins : beam.BeamInstr} {exact : Bool} {mapArg live : beam.BeamArg} {changes : alloc.vec.Vec beam.BeamArg}
    {dst : Register} {srcMap : FullBeam.Src} {changeSrcs : List FullBeam.Src} {mapX : FullVal}
    {changeXs : List FullVal} {stop : Usize}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = if exact then 155#u16 else 154#u16)
    (operands : ins.args.val = [.Label 0#u32, mapArg, dst.operand, live, .List changes])
    (sourceAt : folded.fetch s.frame.point =
      some (.reference (.exec (putPrim exact) (srcMap :: changeSrcs) [dst.beamSlot] none)))
    (mapDecoded : site.context.src mapArg = some srcMap) (mapValue : srcMap.read s.frame.regs = some mapX)
    (changesDecoded : changes.val.mapM site.context.src = some changeSrcs)
    (changeValues : changeSrcs.mapM (FullBeam.Src.read s.frame.regs) = some changeXs)
    (even : changes.val.length % 2 = 0)
    (mapRange : ArgInRange site.state mapArg) (changesRange : ∀ a ∈ changes.val, ArgInRange site.state a)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (dstRange : dst.inRange site.state) (dstSmall : LiftB0Frame.Small dst)
    (xNarrow : site.state.lay.nx.val ≤ 1024)
    {handler : Handler} {outer : List Handler}
    (active : s.frame.handlers = handler :: outer) (uncaught : s.frame.caught = none)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (caughtKind : ∀ {skip : Usize} {after : FnLift},
      FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after) →
      CaughtKindAt site after) :
    ContinuingSite runtime folded program core s t := by
  have isPut : (if exact then 155#u16 else 154#u16) = 154#u16 ∨ (if exact then 155#u16 else 154#u16) = 155#u16 := by
    cases exact <;> simp
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨skipZero, mor⟩ := put_map_dispatch code opcode isPut dispatch
  obtain ⟨mapArg', changesArg, failArg, dstArg, changes', mapId, d, mapState, listState, failState, allocated,
    emitted, values, ops, fail, instr, mapAt, mapRead, changesAt, listed, listRead, opsVal, failAt, failRun,
    fresh, made, emitRun, dstAt, write⟩ := put_map_stages isPut mor
  have argAt : ∀ (i : Usize) (a b : beam.BeamArg), ins.args.val[i.val]? = some a →
      Slice.index_usize (alloc.vec.Vec.deref ins.args) i = ok b → b = a := by
    intro i a b found run
    obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ run
    simp only [BeamcProofs.Ssa.deref_val] at inside ⊢
    exact Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans found)
  obtain rfl := argAt _ mapArg _ (by rw [operands]; rfl) mapAt
  obtain rfl := argAt _ (.List changes) _ (by rw [operands]; rfl) changesAt
  obtain rfl := argAt _ (.Label 0#u32) _ (by rw [operands]; rfl) failAt
  obtain rfl := argAt _ dst.operand _ (by rw [operands]; rfl) dstAt
  rw [LiftB0Tuple.list_of_list] at listed
  obtain rfl := (Result.ok_injective listed).symm
  -- the reads
  have readMono := read_mono mapRead site.active
  have mapActive : mapState.cur = some site.current := readMono.fields.2.2.1.trans site.active
  have listRun := listRead
  simp only [FnLift.read_list] at listRun
  have listMono := read_list_loop_mono _ _ _ _ _ _ _ _ _ _ mapActive listRun
  have listActive : listState.cur = some site.current := listMono.fields.2.2.1.trans mapActive
  obtain ⟨mapRow, mapRowAt, mapGrows⟩ := readMono.row _ site.prefixAt
  obtain ⟨listRow, listRowAt, listGrows⟩ := listMono.row _ mapRowAt
  have preRegs : listState.regs = site.state.regs := listMono.fields.1.trans readMono.fields.1
  have preLay : listState.lay = site.state.lay := listMono.fields.2.1.trans readMono.fields.2.1
  have preStack : listState.hstack = site.state.hstack :=
    listMono.fields.2.2.2.2.1.trans readMono.fields.2.2.2.2.1
  have preParams : listState.param_regs = site.state.param_regs := listMono.tables.1.trans readMono.tables.1
  have preNumbers : listState.ssa_of = site.state.ssa_of := listMono.tables.2.1.trans readMono.tables.2.1
  have preLabels : listState.label_block = site.state.label_block :=
    listMono.tables.2.2.trans readMono.tables.2.2
  have preWidth : listState.blocks.val.length = site.state.blocks.val.length := listMono.width.trans readMono.width
  have stateFits : site.state.blocks.val.length < 2 ^ 32 := by
    have bound : ssa.verify.NONE.val < 2 ^ 32 := by scalar_tac
    by_contra large
    have last : site.lifted.emitted.blocks.val.length < site.state.blocks.val.length := by omega
    obtain ⟨_, beyond, _⟩ := (site.lifted.emitsIn_retained site.emission).1 _ _ (List.getElem?_eq_getElem last)
    exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp beyond).1
  have preFits : listState.blocks.val.length < 2 ^ 32 := by rw [preWidth]; exact stateFits
  -- the exception edge
  rw [show (Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize) = ok (.Label 0#u32) from by
    exact LiftB0Tuple.index_usize_of_getElem _ _ _ (by rw [LiftB0Tuple.deref_val, operands]; rfl)] at failAt
  have failEq : FnLift.fail_edge listState site.lifted.input (.Label 0#u32) site.bytecode =
      FnLift.exc_edge listState site.lifted.input site.bytecode := by
    unfold FnLift.fail_edge; rfl
  rw [failEq] at failRun
  obtain ⟨failShape, _, _, rowsKept, protection, typesGrow⟩ :=
    LiftReachableFrames.exception_edge_fields failRun preFits
  have occupied : listState.hstack.val ≠ [] := by
    rw [preStack]; exact LiftExCaught.hstack_occupied site.handlers active uncaught
  obtain ⟨raw, rfl⟩ : ∃ raw, fail = some raw := by
    cases fail with
    | none => exact absurd (protection.mp rfl) occupied
    | some raw => exact ⟨raw, rfl⟩
  have flagEq : decide ((if exact then 155#u16 else 154#u16) = beam.opcodes.OP_PUT_MAP_EXACT) = exact := by
    cases exact <;> with_unfolding_all decide
  rw [flagEq] at made
  obtain ⟨dsts, dstsVal, rfl⟩ := map_put_row made
  -- allocation, emission and write shapes
  have allocatedTypes := LiftB0Tuple.new_val_types fresh
  obtain ⟨emittedEq, blocks⟩ := LiftLiteral.emit_fields emitRun
  have allocatedShape := LiftRegisters.value_allocation_shape fresh
  have failCur : failState.cur = some site.current := by rw [failShape]; exact listActive
  have allocatedCur : allocated.cur = some site.current := by rw [allocatedShape]; exact failCur
  rw [allocatedCur] at blocks
  obtain ⟨original, instrs, found, updated, appendedRow⟩ := blocks
  have allocatedBlocks : allocated.blocks = failState.blocks := by rw [allocatedShape]
  have failRowAt : failState.blocks.val[site.current.val]? = some listRow := rowsKept _ _ listRowAt
  rw [allocatedBlocks, failRowAt] at found
  obtain rfl := Option.some.inj found
  have failRegs : failState.regs = listState.regs := by rw [failShape]
  have failLay : failState.lay = listState.lay := by rw [failShape]
  have failStack : failState.hstack = listState.hstack := by rw [failShape]
  have emittedRegs : emitted.regs = site.state.regs := by
    rw [emittedEq, allocatedShape]; exact failRegs.trans preRegs
  have emittedLay : emitted.lay = site.state.lay := by
    rw [emittedEq, allocatedShape]; exact failLay.trans preLay
  have dstRangeE : dst.inRange emitted := by
    cases dst <;> simpa only [LiftFrame.Register.inRange, emittedLay] using dstRange
  have sizedE : RegistersSized emitted := by
    obtain ⟨exact', small⟩ := site.registerWidth
    exact ⟨by rw [emittedRegs, emittedLay]; exact exact', by rw [emittedRegs]; exact small⟩
  obtain ⟨afterShape, written⟩ := LiftF0Sites.write_register dstRangeE sizedE write
  have afterTypes : after.val_types.val = failState.val_types.val ++ [.Term] := by
    rw [afterShape]; show emitted.val_types.val = _; rw [emittedEq]; exact allocatedTypes
  have afterLits : after.new_lits = listState.new_lits := by
    rw [afterShape]; show emitted.new_lits = _; rw [emittedEq, allocatedShape, failShape]
  have afterCur : after.cur = some site.current := by
    rw [afterShape]; show emitted.cur = _; rw [emittedEq]; exact allocatedCur
  have afterLay : after.lay = site.state.lay := by rw [afterShape]; exact emittedLay
  have afterStack : after.hstack = site.state.hstack := by
    rw [afterShape]; show emitted.hstack = _; rw [emittedEq, allocatedShape]; exact failStack.trans preStack
  have inside := (List.getElem?_eq_some_iff.mp failRowAt).1
  have afterBlocks : after.blocks = emitted.blocks := by rw [afterShape]
  have nextAt : after.blocks.val[site.current.val]? = some { listRow with instrs } := by
    rw [afterBlocks, updated]
    simp [allocatedBlocks, inside]
  -- the successor emission bounds the read state's types and literals
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨keptTypes, keptLits⟩ := site.lifted.emitsIn_kept emission
  have failTypesPrefix : failState.val_types.val <+: site.fn.val_types.val := by
    rw [site.lifted.types]
    refine List.IsPrefix.trans ?_ keptTypes
    rw [afterTypes]; exact List.prefix_append _ _
  have typesPrefix : listState.val_types.val <+: site.fn.val_types.val := typesGrow.trans failTypesPrefix
  have litsKept : listState.new_lits.val <+: site.lifted.emitted.new_lits.val := by
    rw [← afterLits]; exact keptLits
  obtain ⟨final, atFinal, _, finalPrefix⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have later : listRow.instrs.val <+: site.original.instrs.val := by
    refine List.IsPrefix.trans ?_ finalPrefix
    show listRow.instrs.val <+: instrs.val
    rw [appendedRow]; exact List.prefix_append _ _
  -- the operand reads: the map, then the changes
  have valuesFit : site.state.val_types.val.length < 2 ^ 32 := by
    have := (readMono.types.trans (listMono.types.trans typesPrefix)).length_le
    rw [site.lifted.types] at this
    have := site.lifted.fits.1
    omega
  obtain ⟨ready0, events0, run0, done0, mapRead0, grows0⟩ := read_step (runtime := runtime) site projected unique
    rowsFit (ReadDone.start site) mapRead mapDecoded mapValue mapRange linked (listMono.lits.trans litsKept)
    mapRowAt (listGrows.trans later) (types_kept_of_prefix (listMono.types.trans typesPrefix)) site.lifted.fits.2
    valuesFit
  have changeWidth : changeXs.length = changes.val.length := by
    rw [mapM_some_length changeValues, mapM_some_length changesDecoded]
  have sources : ∀ (i : Nat) (arg : beam.BeamArg), (alloc.vec.Vec.deref changes).val[i]? = some arg →
      ∃ src x, site.context.src arg = some src ∧ src.read s.frame.regs = some x ∧ changeXs[i]? = some x := by
    intro i arg argAt
    rw [LiftB0Tuple.deref_val] at argAt
    obtain ⟨src, srcAt, decodedAt⟩ := mapM_some_getElem changesDecoded argAt
    obtain ⟨x, xAt, readAt⟩ := mapM_some_getElem changeValues srcAt
    exact ⟨src, x, decodedAt, readAt, xAt⟩
  obtain ⟨ready, events1, run1, done, listRead1, kept1⟩ := read_list_loop_prefix site projected unique rowsFit
    (alloc.vec.Vec.deref changes) sources (by rw [changeWidth, LiftB0Tuple.deref_val])
    (fun a member => changesRange a (by rwa [LiftB0Tuple.deref_val] at member)) linked listRowAt later
    typesPrefix litsKept _ mapState mapRow ready0
    (alloc.vec.Vec.with_capacity ssa.ValId (Slice.len (alloc.vec.Vec.deref changes))) 0#usize rfl (by simp)
    done0 (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity]) listRun
  have pre := run0.append run1
  have mapReadF : (CoreToFullSsa.operand site.entry.params.val mapId).read ready.frame.regs = some mapX := by
    have keep := kept1 mapId grows0.named
    simp only [CoreToFullSsa.operand, FullSsa.Operand.read] at mapRead0 ⊢
    rw [keep]; exact mapRead0
  have operandsRead : (ops.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
      (FullSsa.Operand.read ready.frame.regs) = some (mapX :: changeXs) := by
    rw [opsVal, List.map_cons, List.mapM_cons, mapReadF, listRead1]
    rfl
  have sourceRead : (srcMap :: changeSrcs).mapM (FullBeam.Src.read s.frame.regs) = some (mapX :: changeXs) := by
    simp [List.mapM_cons, mapValue, changeValues]
  -- the target row: the update with the handler's exception edge
  have rowShape : instrs.val = listRow.instrs.val ++
      [.Prim dsts (if exact then .MapPutExact else .MapPutAssoc) ops (some raw)] := appendedRow
  have grownPrefix := done.grows.length_le
  have primAt : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (listRow.instrs.val.length - site.prefixRow.instrs.val.length)]? =
      some (.Prim dsts (if exact then .MapPutExact else .MapPutAssoc) ops (some raw)) := by
    rw [Nat.add_sub_cancel' grownPrefix]
    obtain ⟨tail, whole⟩ := finalPrefix
    change instrs.val ++ tail = _ at whole
    rw [← whole, rowShape, List.append_assoc]
    simp
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  obtain ⟨edge', body, rowEdge, lowered, bodyAt⟩ := LiftExCaught.fetch_prim_edge site projected located rowsFit primAt
  have longer : site.prefixRow.instrs.val.length + (listRow.instrs.val.length - site.prefixRow.instrs.val.length) <
      ({ listRow with instrs } : ssa.SsaBlock).instrs.val.length := by
    show _ < instrs.val.length
    rw [rowShape]; simp; omega
  obtain ⟨target, landing, landingAt, noParams, targetIs, kindEq⟩ :=
    caughtKind dispatch handler outer active _ _ _ _ _ rowEdge ⟨_, nextAt, longer⟩
  have caught : body = .caughtPrimitive (.reference (putPrim exact))
      (ops.val.map (CoreToFullSsa.operand site.entry.params.val))
      (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) target := by
    cases program with
    | reference old =>
      exact absurd (LiftExCaught.handler_extended projected site.lifted.installed located targetIs) id
    | extended =>
      rw [LiftSsaExt.Program.lowerInstr, map_put_instruction exact landingAt noParams targetIs] at lowered
      exact (Option.some.inj lowered).symm
  subst caught
  have readyAt : program.fetch ready.frame.point = some (.caughtPrimitive (.reference (putPrim exact))
      (ops.val.map (CoreToFullSsa.operand site.entry.params.val))
      (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) target) := by
    rw [done.point]; exact bodyAt
  have process : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
    rw [pre.process]; exact agree.process
  have even' : changeXs.length % 2 = 0 := by rw [changeWidth]; exact even
  have tClear : t.frame.handlers = [] := site.handlers.2.1
  rcases putMap_eval runtime exact mapX changeXs even' with ⟨v, evaluated⟩ | ⟨exc, evaluated⟩
  · -- the update returns: the edge is not taken, the destination binds the fresh value
    have dVal : d.val = failState.val_types.val.length := by
      have fits : failState.val_types.val.length < 2 ^ 32 := site.lifted.values_fit failTypesPrefix
      exact (LiftReadPrefix.new_val_shape fresh fits).2.2
    have liftSame : dst.liftSlot emitted = dst.liftSlot site.state := by
      cases dst <;> simp only [LiftFrame.Register.liftSlot, emittedLay]
    have writtenRead : after.regs.val = listState.regs.val.set (dst.liftSlot site.state) (some d) := by
      rw [written, emittedRegs, liftSame, preRegs]
    have aliasFree : dst.unaliased site.state := by
      cases dst with
      | x i => simp only [LiftFrame.Register.unaliased, LiftB0Frame.Small] at dstSmall ⊢; omega
      | y i => simp only [LiftFrame.Register.unaliased, LiftB0Frame.Small] at dstSmall ⊢; omega
    have sourcePc : site.context.offsets[next.val]? = some (s.frame.point.pc + 1) := by
      rw [width, skipZero]; simpa using offset
    have targetPc : ready.advance.frame.point = { t.frame.point with pc := t.frame.point.pc +
        ({ listRow with instrs }.instrs.val.length - site.prefixRow.instrs.val.length) } := by
      have len : ({ listRow with instrs } : ssa.SsaBlock).instrs.val.length = listRow.instrs.val.length + 1 := by
        show instrs.val.length = _
        rw [rowShape, List.length_append, List.length_singleton]
      rw [len]
      show ({ ready.frame.point with pc := ready.frame.point.pc + 1 } : Point) = _
      rw [done.point]
      simp only [Point.mk.injEq, true_and]
      omega
    have freshEnough : listState.val_types.val.length ≤ d.val := by
      rw [dVal]; exact typesGrow.length_le
    have successor := LiftPrimDispatchSites.FramePlacement.prim_write_successor site done stopAt within dispatch
      width afterCur nextAt sourcePc targetPc dstRange aliasFree afterLay writtenRead afterStack freshEnough
      (LiftB0Tuple.handlers_retarget site.handlers done.handlersTarget.1 done.handlersTarget.2) (value := v)
    have bound : FullSsa.bindResults ready.frame.regs (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) [v] =
        some (ready.frame.regs.write (CoreToFullSsa.slot site.entry.params.val d) v) := by
      rw [dstsVal]; rfl
    exact .placed site (.fallibleValues sourceAt sourceRead (evaluated _ _) rfl pre readyAt (.inr ⟨_, rfl⟩)
      operandsRead (evaluated _ _) rfl process bound successor)
  · -- the update fails: both sides raise, the target into the handler's edge
    have parts : LiftExCaught.CaughtRaise runtime program site exc handler :=
      ⟨ready, events0 ++ events1, target, listState, failState, after, skip, raw, edge',
        listRow.instrs.val.length - site.prefixRow.instrs.val.length, dsts, ops,
        (if exact then .MapPutExact else .MapPutAssoc), pre,
        .caught readyAt operandsRead (evaluated _ _), kindEq, preRegs, preParams, preNumbers, preLabels, preStack,
        le_of_eq preWidth.symm, (List.getElem?_eq_some_iff.mp listRowAt).1, failRun, dispatch,
        by rw [afterBlocks, updated, List.length_set, allocatedBlocks],
        fun j other => by rw [afterBlocks, updated, List.getElem?_set_ne (Ne.symm other), allocatedBlocks],
        .inr afterCur, primAt, rowEdge, targetIs,
        by rw [done.point]; show t.frame.point.modAtom = _; rw [site.targetPc],
        done.handlersTarget.1, done.handlersTarget.2, preFits, readMono.types.trans listMono.types,
        by rw [afterTypes]; exact List.prefix_append _ _,
        fun a low => by
          have := readMono.types.length_le
          rw [kept1 a (by omega), grows0.kept a low]⟩
    exact .raiseSite (.primitive sourceAt sourceRead (evaluated _ _))
      (.current pre active tClear (.caught readyAt operandsRead (evaluated _ _)) kindEq)
      (LiftExCaught.CaughtRaise.lands_any edgeArgsRead setting codeFits parts active uncaught stopAt within)


end BeamcProofs.Top.LiftB0MapPutSite
