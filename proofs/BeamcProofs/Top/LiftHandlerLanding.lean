import BeamcProofs.Top.ExcEdgeLanding
import BeamcProofs.Top.LiftHopF0AtStop
import BeamcProofs.Top.LiftHopF0JumpPlaced
import BeamcProofs.Top.LiftPrimDispatchSites
import BeamcProofs.Top.LiftHopSharedFacts
import BeamcProofs.Sim.BeamToSsa.LiftHandlerRoots

/-! # Where a caught exception lands

An exception edge names a row of its own: `[CatchValue v]` for a `catch`, an empty trampoline for a `try`, both ending
in a jump to the block of the handler's label. `HandlerLands` says that a target frame that entered such a row runs
silently to the label's block, with the registers of the source at the handler's label. `exc_edge_handler_lands` proves
it for every edge the production `exc_edge` made at a placement. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted
open Spec FullMachine

/-! ## The caught value as X0 -/

private theorem index_other {regs regs' : Slice (Option ssa.ValId)} {v : ssa.ValId}
    (set : regs'.val = regs.val.set 0 (some v)) {i : Usize} (other : i.val ≠ 0) :
    Slice.index_usize regs i = Slice.index_usize regs' i := by
  have same : regs.val[i.val]? = regs'.val[i.val]? := by rw [set, List.getElem?_set_ne (Ne.symm other)]
  have at1 : regs[i]? = regs.val[i.val]? := rfl
  have at2 : regs'[i]? = regs'.val[i.val]? := rfl
  unfold Slice.index_usize
  rw [at1, at2, same]

private theorem index_first {regs regs' : Slice (Option ssa.ValId)} {v : ssa.ValId}
    (set : regs'.val = regs.val.set 0 (some v)) (room : 0 < regs.val.length) {i : Usize} (first : i.val = 0) :
    Slice.index_usize regs' i = ok (some v) := by
  have at' : regs'.val[i.val]? = some (some v) := by rw [set, first, List.getElem?_set_self room]
  have at2 : regs'[i]? = regs'.val[i.val]? := rfl
  unfold Slice.index_usize
  rw [at2, at']

/-- **Passing a value for X0 is reading it from X0.** -/
theorem collect_edge_args_x0 {regs regs' : Slice (Option ssa.ValId)} {params : Slice U32} {v : ssa.ValId}
    (set : regs'.val = regs.val.set 0 (some v)) (room : 0 < regs.val.length) :
    ssa.lift.collect_edge_args regs params (some v) = ssa.lift.collect_edge_args regs' params none := by
  have body : ∀ (args : alloc.vec.Vec ssa.ValId) (k : Usize) (missing : Bool),
      ssa.lift.collect_edge_args_loop.body regs params (some v) args k missing =
        ssa.lift.collect_edge_args_loop.body regs' params none args k missing := by
    intro args k missing
    unfold ssa.lift.collect_edge_args_loop.body
    by_cases inside : k < Slice.len params
    · simp only [if_pos inside]
      cases missing with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, if_false]
        obtain ⟨r, read⟩ : ∃ r, Slice.index_usize params k = ok r := by
          have lt : k.val < (Slice.len params).val := inside
          rw [Slice.len_val] at lt
          have at' : params.val[k.val]? = some (params.val[k.val]'lt) := List.getElem?_eq_getElem lt
          have at2 : params[k]? = params.val[k.val]? := rfl
          refine ⟨params.val[k.val]'lt, ?_⟩
          unfold Slice.index_usize
          rw [at2, at']
        simp only [read, bind_ok, lift]
        by_cases zero : r = 0#u32
        · subst zero
          have first := index_first set room (i := UScalar.cast .Usize 0#u32) (by simp)
          first
            | (simp only [first, bind_ok]; done)
            | (rw [first]; rfl)
            | (split <;> simp_all)
        · have positive : (UScalar.cast .Usize r).val ≠ 0 := by
            rw [BeamcProofs.Ssa.cast_usize]
            exact fun h => zero (UScalar.eq_of_val_eq h)
          have other := index_other set positive
          split
          · exact absurd rfl zero
          · rw [other]
    · simp only [if_neg inside]
  unfold ssa.lift.collect_edge_args ssa.lift.collect_edge_args_loop
  simp only [body]

/-- The edge arguments with a caught value for X0 are the plain edge arguments of a state whose X0 is that value. -/
theorem edge_args_x0 {host next : FnLift} {input : LiftInput} {dest index : Usize} {v : ssa.ValId}
    {args : alloc.vec.Vec ssa.ValId} (regs : next.regs.val = host.regs.val.set 0 (some v))
    (params : next.param_regs = host.param_regs) (room : 0 < host.regs.val.length)
    (run : FnLift.edge_args host input dest (some v) index = ok (.Ok args)) :
    FnLift.edge_args next input dest none index = ok (.Ok args) := by
  unfold FnLift.edge_args at run ⊢
  rw [params]
  dsimp only at run ⊢
  obtain ⟨names, read, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  rw [collect_edge_args_x0 (regs' := alloc.vec.Vec.deref next.regs)
    (by rw [BeamcProofs.Ssa.deref_val, BeamcProofs.Ssa.deref_val]; exact regs)
    (by rw [BeamcProofs.Ssa.deref_val]; exact room)] at run
  obtain ⟨found, collected, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  rw [read, bind_ok, collected, bind_ok]
  cases found with
  | none =>
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  | some found => exact run

end BeamcProofs.Sim.BeamToSsa.LiftMixed

namespace BeamcProofs.Top.LiftHopGeneric

open BeamcProofs.Sim.BeamToSsa
open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted
open Spec FullMachine

/-- **An edge to a label block from any state of a placement's function** (`edge_label_reached_core` with an arbitrary
compiler state `st` and any pair of frames related through it). -/
theorem edge_label_reached_row {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded)
    {s0 t0 : Frame} (site : LiftMixed.FramePlacement core s0 t0) {s t : Frame} {st : FnLift}
    (stParams : st.param_regs = site.state.param_regs) (stLay : st.lay = site.state.lay)
    (stRegisters : LiftFrame.RegistersAgree st site.entry.params.val s.regs t.regs)
    (stSized : LiftFrame.RegistersSized st)
    (stHandlers : LiftMixed.FrameHandlersAgree site.context st s t) (sMod : s.point.modAtom = site.context.modAtom)
    {dest index : Usize} {id : U32} {arguments : alloc.vec.Vec ssa.ValId}
    (numbered : site.state.ssa_of.val[dest.val]? = some id) (present : id ≠ BeamcCore.Lift.ssa.program.NONE)
    (edge : FnLift.edge_args st site.lifted.input dest none index = ok (.Ok arguments))
    (reached : LiftReachability.Reachable site.lifted.emitted.blocks id.val)
    (arity : ∀ destination : ssa.SsaBlock, site.lifted.emitted.blocks.val[id.val]? = some destination →
      destination.params.val.length = arguments.val.length)
    (stackAt : site.lifted.start.entry_state.val[dest.val]? = some (some st.hstack))
    {p : Usize} {ins : beamc_core.beam.BeamInstr} {pc : Nat}
    (labelStart : site.state.bstart.val[dest.val]? = some p)
    (labelCode : site.lifted.input.m.code.val[p.val]? = some ins) (labelOp : ins.opcode = 1#u16)
    (pcAt : site.context.offsets[p.val]? = some pc) (nextAt : site.context.offsets[p.val + 1]? = some (pc + 1)) :
    ∃ (destination final : ssa.SsaBlock) (dense : U32) (writes : List (Nat × FullVal)),
      site.lifted.emitted.blocks.val[id.val]? = some destination ∧
      dense.val = LiftNumbering.reachableRank site.visited.val id.val ∧
      site.fn.blocks.val[dense.val]? = some final ∧ final.params = destination.params ∧
      destination.params.val.length = arguments.val.length ∧
      ((destination.params.val.zip arguments.val).map fun (d, a) =>
        (CoreToFullSsa.slot site.entry.params.val d, CoreToFullSsa.operand site.entry.params.val a)).mapM
        (fun (slot, value) => (value.read t.regs).map (slot, ·)) = some writes ∧
      (∀ frame : Frame, frame.point = ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val⟩ →
        LiftMixed.LandingPrefixAt lifted frame
          { frame with point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val +
            (final.instrs.val.length - destination.instrs.val.length)⟩ }
          (final.instrs.val.length - destination.instrs.val.length)) ∧
      LiftMixed.PendingBlockLabel core { s with point := ⟨s.point.modAtom, pc⟩ }
        { t with
          point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val +
            (final.instrs.val.length - destination.instrs.val.length)⟩
          regs := writes.foldl (fun rs (slot, value) => rs.write slot value) t.regs } := by
  obtain ⟨destination, destRow⟩ := site.numbered_row numbered present
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  have located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base :=
    LiftSsaExt.module_function_at_of_callee unique site.linked
  have arity := arity destination destRow
  have room : dest.val < site.state.bstart.val.length := (List.getElem?_eq_some_iff.mp labelStart).1
  obtain ⟨destState, label, bytecode, before, destEmission, indexEq, labelAt, startsEq, numberedD, fresh, empty,
    destSized, beforeParams⟩ := site.next_block_start room numbered present destRow
  have labelEq : label = p := by
    rw [startsEq] at labelAt
    exact Option.some.inj (labelAt.symm.trans labelStart)
  subst labelEq
  obtain ⟨dense, final, moved, header, rankEq, finalRow, finalParams, finalInstrs, movedLen⟩ :=
    site.target_landing destRow reached
  have distinctParams : before.params.val.Nodup := by
    rw [beforeParams]
    refine entryLift_paramsDistinct site.lifted ?_ id.val destination destRow
    have := site.lifted.fits.1
    simp [U32.max, U32.numBits]
    omega
  have reads := LiftMixed.edge_args_read_row site.lifted stRegisters stSized edge
  obtain ⟨writes, readOk⟩ := mapM_read_some (t := t) site.entry.params.val
    destination.params.val arguments.val reads
  obtain ⟨_, blockIn, _, start, _, path, _, _, _, started, walked, _, _⟩ := _root_.id destEmission
  have entries : destState.entry_state = site.lifted.start.entry_state :=
    (LiftEmissionEffects.emission_frame walked).entries.trans
      ((LiftEmissionEffects.block_start_frame started).entries.trans
        (LiftEmissionEffects.function_emission_frame path).entries)
  have siteFrame := site.lifted.emitsIn_frame site.emission
  let tLanding : Frame :=
    { t with
      point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val +
        (final.instrs.val.length - destination.instrs.val.length)⟩
      regs := writes.foldl (fun rs (slot, value) => rs.write slot value) t.regs }
  have pending : LiftMixed.PendingBlockLabel core { s with point := ⟨s.point.modAtom, pc⟩ } tLanding :=
    LiftMixed.FramePlacement.edge_label_row site (sLabel := { s with point := ⟨s.point.modAtom, pc⟩ })
      (tLanding := tLanding) (stParams.trans siteFrame.1) (stLay.trans siteFrame.2.2) stRegisters stHandlers sMod
      site.lifted.rows edge destEmission labelAt indexEq numberedD fresh empty destRow
      reached (by rw [entries]; exact stackAt) destSized distinctParams
      (by rw [beforeParams]; exact arity) (by rw [beforeParams]; exact readOk) pcAt nextAt labelCode labelOp rfl rfl
      (by
        intro dense' final' rank' finalAt'
        have denseEq : dense' = dense := UScalar.eq_of_val_eq (by rw [rank', rankEq])
        subst denseEq
        rw [finalRow] at finalAt'
        obtain rfl := Option.some.inj finalAt'
        rfl)
      rfl rfl
  exact ⟨destination, final, dense, writes, destRow, rankEq, finalRow, finalParams, arity,
    readOk, fun frame at_ => LiftMixed.header_landing setting.links site.lifted.installed located finalRow
      finalInstrs movedLen frame at_, pending⟩

/-- An exception target stands at the start of its row. -/
private theorem exceptionTarget_pc {f : ssa.SsaFunction} {base : Nat} {e : ssa.BlockId}
    {target : LiftSsaExt.ExceptionTarget} (found : LiftSsaExt.exceptionTarget f base e = some target) :
    target.pc = CoreToFullSsa.blockPc f base e.val := by
  unfold LiftSsaExt.exceptionTarget at found
  cases kind : LiftSsaExt.handlerAt f e with
  | none => simp [kind] at found
  | some k =>
    simp [kind] at found
    rw [← found]

/-- **The handler landing of a production exception edge.** As `exc_edge_landing_at`, for a state that keeps the site's
layout and parameter registers and relates the registers of the two frames: the edge names a handler of the active
handler's kind, and a target that lands there reaches the handler's label with the source (`HandlerLands`). -/
theorem exc_edge_handler_lands {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {s t : Frame} (site : LiftMixed.FramePlacement core s t)
    {state exc after : FnLift} {index blk idx : Usize} {raw : U32}
    (run : FnLift.exc_edge state site.lifted.input index = ok (.Ok (some raw), exc))
    (grownState : LiftEmissionGrowth.Grows site.state state)
    (hstack : state.hstack = site.state.hstack) (labels : state.label_block = site.state.label_block)
    (params : state.param_regs = site.state.param_regs) (lay : state.lay = site.state.lay)
    {current : U32} (cur : state.cur = some current) (currentIn : current.val < state.blocks.val.length)
    (grown : LiftEmissionGrowth.Grows exc after) (emission : site.lifted.emitsIn blk idx after)
    (reached : LiftReachability.Reachable site.lifted.emitted.blocks raw.val)
    {src tgt : Frame} (srcMod : src.point.modAtom = site.context.modAtom)
    (tgtMod : tgt.point.modAtom = site.fn.mod_atom.val)
    (registers : LiftFrame.RegistersAgree state site.entry.params.val src.regs tgt.regs)
    (sized : LiftFrame.RegistersSized state)
    (below : ∀ (i : Nat) (id : ssa.ValId), state.regs.val[i]? = some (some id) →
      id.val < state.val_types.val.length)
    (typesFit : state.val_types.val.length < 2 ^ 32)
    (agree : LiftMixed.FrameHandlersAgree site.context site.state src tgt)
    {handler : Handler} {outer : List Handler} (active : src.handlers = handler :: outer)
    (uncaught : src.caught = none) :
    ∃ (dense : U32) (target : LiftSsaExt.ExceptionTarget),
      dense.val = LiftNumbering.reachableRank site.visited.val raw.val ∧
      LiftSsaExt.exceptionTarget site.fn site.base dense = some target ∧ handler.kind = target.kind ∧
      LiftMixed.HandlerLands core lifted handler outer target.handler src tgt := by
  obtain ⟨denseE, target, rankE, found, kind, _, _⟩ :=
    exc_edge_landing_at setting codeFits site run grownState hstack labels cur currentIn grown emission reached agree
      active uncaught
  refine ⟨denseE, target, rankE, found, kind, ?_⟩
  -- the edge's row
  have rowsFit := site.lifted.rows
  have none32 : ssa.verify.NONE.val < 2 ^ 32 := by with_unfolding_all decide
  have excToEmitted := (grown.rows.trans (site.lifted.emitsIn_retained emission)).length_le
  have stateToExc := exc_edge_rows run
  obtain ⟨y, lab, isCatch, b, dst, args, row, top, labelled, dstAt, present, rawEq, excCur, excOf, _,
    excBlocks, rowTerm, catchRow, tryRow⟩ := LiftExcEdge.exc_edge_row_args run (by omega)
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
  -- the handler's label and its block
  have numbered : site.state.ssa_of.val[b.val]? = some dst := by rw [← grownState.numbers]; exact dstAt
  have named : LiftHandlerAnalysis.LabelBlock site.state lab b := by
    obtain ⟨n, at', valid, eq⟩ := (LiftHandlerAnalysis.block_of_label_ok labelled).1
    exact ⟨n, by rw [← labels]; exact at', valid, eq⟩
  have member := placement_module_mem setting site
  have width := site.bstart_width (codeFits _ member)
  obtain ⟨p, ins, pc, startAt, code, op, pcAt, nextAt, resolved⟩ := label_pc setting site named width
  obtain ⟨st0, entered⟩ := placementEntered core site
  obtain ⟨stop, stopAt⟩ := LiftMixed.FramePlacement.stop_exists site
  have siteTop : site.state.hstack.val.getLast? = some (y, lab, isCatch) := by rw [← hstack]; exact top
  have stackAt : site.lifted.start.entry_state.val[b.val]? = some (some state.hstack) := by
    rw [hstack]
    exact LiftHandlerRoots.FramePlacement.handler_entry site width entered stopAt (site.le_stop stopAt) siteTop named
  have handlerRow := LiftMixed.top_handler_of agree active uncaught siteTop
  have pcEq : pc = handler.target := Option.some.inj (resolved.symm.trans handlerRow.2.1)
  subst pcEq
  have landReached : LiftReachability.Reachable site.lifted.emitted.blocks dst.val :=
    .edge reached (LiftMixed.jump_successor rowFinal rowTerm (by
      have small : (row.instrs.val.filter LiftMixed.hasEdge).length ≤ 1 := by
        cases isCatch with
        | true =>
          obtain ⟨_, _, _, instrs, _⟩ := catchRow rfl
          rw [instrs]
          exact List.length_filter_le _ _
        | false => rw [(tryRow rfl).1]; simp
      have : 2 ≤ Usize.max := by scalar_tac
      omega))
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  have located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base :=
    LiftSsaExt.module_function_at_of_callee unique site.linked
  have arity : ∀ destination : ssa.SsaBlock, site.lifted.emitted.blocks.val[dst.val]? = some destination →
      destination.params.val.length = args.val.length := fun destination destRow =>
    site.row_edge_arity setting.links located rowFinal reached (k := 0) (by rw [rowTerm]; rfl) landReached destRow
  obtain ⟨destination, destRow⟩ := site.numbered_row numbered present
  obtain ⟨denseT, destD, finalT, movedT, headerT, rankT, rowT, instrsT, movedLenT, _, termT, rankD, jumpAt⟩ :=
    site.row_jump_fetch setting.links located rowsFit rowFinal reached rowTerm destRow landReached
  obtain rfl : denseE = denseT := UScalar.eq_of_val_eq (by rw [rankE, rankT])
  have kindOf := handlerRow.2.2
  have targetPc : target.handler.target = CoreToFullSsa.blockPc site.fn site.base denseE.val := by
    exact exceptionTarget_pc found
  have handlersAt : ∀ (st : FnLift) (e : Exception) (srcRegs tgtRegs : RegFile) (at' : Point),
      st.hstack = site.state.hstack →
      LiftMixed.FrameHandlersAgree site.context st
        { LiftMixed.caughtFrame (LiftSsaExt.handlerLanding src handler outer e) handler with regs := srcRegs }
        { LiftSsaExt.handlerLanding tgt target.handler [] e with
          regs := tgtRegs, point := at', caught := none } := by
    intro st e srcRegs tgtRegs at' same
    have paired := agree.rows
    rw [active] at paired
    exact ⟨by rw [same]; exact paired, rfl, rfl, rfl⟩
  intro e
  have entry : (LiftSsaExt.handlerLanding tgt target.handler [] e).point =
      ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base denseE.val⟩ := by
    simp only [LiftSsaExt.handlerLanding, targetPc, tgtMod]
  have headT := LiftMixed.header_landing setting.links site.lifted.installed located rowT instrsT movedLenT
    (LiftSsaExt.handlerLanding tgt target.handler [] e) entry
  constructor
  · intro isTry
    have plain : isCatch = false := by
      cases isCatch with
      | false => rfl
      | true => rw [kindOf] at isTry; cases isTry
    obtain ⟨empty, edgeRun⟩ := tryRow plain
    rw [empty, List.length_nil, Nat.sub_zero] at headT
    obtain ⟨destination', final, dense, writes, destRow', rankEq, finalRow, _, _, readOk, header, pending⟩ :=
      edge_label_reached_row setting site
        (s := LiftMixed.caughtFrame (LiftSsaExt.handlerLanding src handler outer e) handler)
        (t := { LiftSsaExt.handlerLanding tgt target.handler [] e with caught := none }) params lay registers sized
        (handlersAt state e src.regs tgt.regs _ hstack) srcMod numbered present edgeRun landReached arity stackAt
        startAt code op pcAt nextAt
    obtain rfl := Option.some.inj (destRow.symm.trans destRow')
    obtain rfl : destD = dense := UScalar.eq_of_val_eq (by rw [rankD, rankEq])
    let frameJ : Frame :=
      { LiftSsaExt.handlerLanding tgt target.handler [] e with point := ⟨site.fn.mod_atom.val,
        CoreToFullSsa.blockPc site.fn site.base denseE.val + finalT.instrs.val.length⟩ }
    have headL := header
      { frameJ with
        point := { frameJ.point with pc := CoreToFullSsa.blockPc site.fn site.base destD.val }
        regs := writes.foldl (fun regs (slot, value) => regs.write slot value) frameJ.regs } rfl
    have jumpPath := LiftMixed.LandingPrefixAt.jump (frame := frameJ) jumpAt readOk headL
    exact ⟨_, ⟨_, LiftMixed.LandingPrefixAt.trans headT jumpPath⟩, pending⟩
  · intro isCatchKind
    have plain : isCatch = true := by
      cases isCatch with
      | true => rfl
      | false => rw [kindOf] at isCatchKind; cases isCatchKind
    obtain ⟨d, v, host, instrs, oneResult, hostRegs, hostParams, numberV, edgeRun⟩ := catchRow plain
    have vVal := numberV typesFit
    -- the catch row in the compacted function
    obtain ⟨_, dense0, moved0, final0, header0, _, rank0, finalAt0, finalInstrs0, _, _, mw0, same0, _⟩ :=
      site.compacted_row rowFinal reached
    obtain rfl : denseE = dense0 := UScalar.eq_of_val_eq (by rw [rankE, rank0])
    obtain rfl := Option.some.inj (rowT.symm.trans finalAt0)
    obtain ⟨u, uAt, remapped⟩ := same0 0 _ (by rw [instrs]; rfl)
    have uEq := LiftMixed.remapped_plain remapped
    subst uEq
    obtain ⟨x, hx⟩ : ∃ x, moved0.instrs.val = [x] := List.length_eq_one_iff.mp (by rw [mw0, instrs]; rfl)
    rw [hx] at uAt
    obtain rfl := Option.some.inj uAt
    have reader : LiftSsaExt.afterReductionHeader finalT.instrs.val =
        [.Prim d .CatchValue (alloc.vec.Vec.new ssa.ValId) none] := by
      rw [finalInstrs0, hx]
      exact LiftMixed.after_header header0 _ (fun ins mem => by simp at mem; subst mem; rfl)
    obtain ⟨destD', finalD, movedD, headerD, rankD', finalRowD, finalParamsD, _, _⟩ :=
      site.target_landing destRow landReached
    obtain rfl : destD = destD' := UScalar.eq_of_val_eq (by rw [rankD, rankD'])
    obtain ⟨entryRow, dest, entryAt, edgeAt, _, atReader, _⟩ :=
      LiftMixed.linked_catch_landing_at setting.links site.lifted.installed located rowT finalRowD reader termT
    rw [site.entryAt] at entryAt
    obtain rfl := Option.some.inj entryAt
    obtain ⟨landing, path, fetched, jumped, sameRegs, sameModule⟩ :=
      atReader (LiftSsaExt.handlerLanding tgt target.handler [] e) entry
    rw [oneResult] at fetched
    -- the reader keeps the frame, except its program counter
    have noHandlers : landing.handlers = [] := by
      obtain ⟨_, steps⟩ := path
      exact steps.frame_fields.1
    have landMod : landing.point.modAtom = site.fn.mod_atom.val := sameModule.trans (congrArg Point.modAtom entry)
    have landRegs : landing.regs = tgt.regs := sameRegs
    -- the jump of the row, as an edge to the label's block
    have destArity := arity destination destRow
    have destEq : dest = ⟨CoreToFullSsa.blockPc site.fn site.base destD.val,
        (destination.params.val.zip args.val).map fun (p, a) =>
          (CoreToFullSsa.slot site.entry.params.val p, CoreToFullSsa.operand site.entry.params.val a)⟩ := by
      have made := edgeAt
      simp only [CoreToFullSsa.edge, finalRowD] at made
      change (if finalD.params.val.length = args.val.length then _ else none) = some dest at made
      rw [finalParamsD, if_pos destArity] at made
      exact (Option.some.inj made).symm
    -- the lifter's registers at the label: X0 is the caught value
    have layX : 0 < state.lay.nx.val := by
      have wide := (SharedRegisters.placement_layout site).1
      rw [lay]
      omega
    have room : 0 < state.regs.val.length := by rw [sized.1]; omega
    let st : FnLift := { state with regs := state.regs.set 0#usize (some v) }
    have setV : st.regs.val = state.regs.val.set 0 (some v) := by simp [st, alloc.vec.Vec.set_val_eq]
    have stSized : LiftFrame.RegistersSized st := by
      unfold LiftFrame.RegistersSized
      rw [setV, List.length_set]
      exact sized
    have edgeSt : FnLift.edge_args st site.lifted.input b none index = ok (.Ok args) :=
      LiftMixed.edge_args_x0 (by rw [hostRegs]; exact setV) hostParams.symm (by rw [hostRegs]; exact room) edgeRun
    refine ⟨landing, CoreToFullSsa.slot site.entry.params.val v, dest, path, landRegs, fetched, jumped,
      fun value => ?_⟩
    have regsAgree : LiftFrame.RegistersAgree st site.entry.params.val (src.regs.write 0 value)
        (tgt.regs.write (CoreToFullSsa.slot site.entry.params.val v) value) :=
      LiftPrimDispatchSites.registers_write_fresh (state := state) (after := st) (dst := .x 0#u32) layX
        (by simp [LiftFrame.Register.unaliased]) rfl setV sized below (Nat.le_of_eq vVal.symm) registers
    obtain ⟨destination', final, dense, writes, destRow', rankEq, finalRow, _, _, readOk, header, pending⟩ :=
      edge_label_reached_row setting site (st := st)
        (s := { LiftMixed.caughtFrame (LiftSsaExt.handlerLanding src handler outer e) handler with
          regs := src.regs.write 0 value })
        (t := { LiftSsaExt.handlerLanding tgt target.handler [] e with
          caught := none, regs := tgt.regs.write (CoreToFullSsa.slot site.entry.params.val v) value })
        params lay regsAgree stSized (handlersAt st e _ _ _ hstack) srcMod numbered present edgeSt landReached arity
        stackAt startAt code op pcAt nextAt
    obtain rfl := Option.some.inj (destRow.symm.trans destRow')
    obtain rfl : destD = dense := UScalar.eq_of_val_eq (by rw [rankD, rankEq])
    subst destEq
    refine ⟨writes, _, readOk, fun caught => ?_, pending⟩
    obtain ⟨⟨landModAtom, landPc⟩, landRegFile, landHandlers, landCaught⟩ := landing
    dsimp only at noHandlers landMod
    subst noHandlers landMod
    exact ⟨_, header _ rfl⟩

/-- **A production exception edge meets the source's innermost handler.** `exc_edge_row_landing_of_edge` with the path
from the edge's row to the handler's label (`HandlersMeet`), for any target frame of the site's module whose registers
agree with the source's under the site's register map (the target may have built operands since). -/
theorem exc_edge_row_meets {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {s t : Frame} (site : LiftMixed.FramePlacement core s t)
    {k : Nat} (op : ExcEdgeOp site k) {ins : ssa.SsaInstr} {edge : ssa.BlockId}
    (insAt : site.row.instrs.val[k]? = some ins) (insEdge : ssa.verify.instr_edge ins = ok (some edge))
    {handler : Handler} {outer : List Handler} (active : s.handlers = handler :: outer)
    {tgt : Frame} (tgtMod : tgt.point.modAtom = t.point.modAtom)
    (registers : LiftFrame.RegistersAgree site.state site.entry.params.val s.regs tgt.regs) :
    ∃ target, LiftSsaExt.exceptionTarget site.fn site.base edge = some target ∧ handler.kind = target.kind ∧
      LiftMixed.HandlersMeet core lifted handler outer target.handler s tgt := by
  have uncaught := site.handlers.uncaught
  obtain ⟨target, found, kind⟩ := exc_edge_row_landing_of_edge setting codeFits site op insAt insEdge active uncaught
  refine ⟨target, found, kind, kind, ?_⟩
  obtain ⟨state, exc, after, index, blk, idx, raw, j, ins0, run, grownState, regs, hstack, labels, cur, grown,
    emission, ins0At, ins0Edge, kEq⟩ := op
  obtain ⟨ts, tsRun, cap⟩ := site.term_cap
  have rawReached : LiftReachability.Reachable site.lifted.emitted.blocks raw.val :=
    .edge site.reachable (LiftMixed.instr_successor site.originalAt tsRun cap ins0At ins0Edge)
  have currentIn : site.current.val < state.blocks.val.length :=
    lt_of_lt_of_le (List.getElem?_eq_some_iff.mp site.prefixAt).1 grownState.rows.length_le
  have edged : LiftEmissionGrowth.Grows state exc := LiftEmissionGrowth.grows_of_keeps fun _ held =>
    (LiftEmissionGrowth.Worker.exc_edge _ _ _ held _ run).1
  have typesFit : state.val_types.val.length < 2 ^ 32 := by
    refine site.lifted.values_fit ?_
    rw [site.lifted.types]
    exact edged.types.trans (grown.types.trans (site.lifted.emitsIn_kept emission).1)
  have below : ∀ (i : Nat) (id : ssa.ValId), state.regs.val[i]? = some (some id) →
      id.val < state.val_types.val.length := by
    intro i id bound
    rw [regs] at bound
    exact lt_of_lt_of_le (site.lifted.emitsIn_bindings site.emission i id bound) grownState.types.length_le
  have sized : LiftFrame.RegistersSized state := by
    have w := site.registerWidth
    unfold LiftFrame.RegistersSized at w ⊢
    rw [regs, grownState.lay]
    exact w
  obtain ⟨_, _, _, _, _, rawRow, rawAt⟩ :=
    exc_edge_landing setting codeFits site run grownState hstack labels cur grown emission rawReached active uncaught
  obtain ⟨dense, target', rank, found', _, lands⟩ :=
    exc_edge_handler_lands setting codeFits site (src := s) (tgt := { t with regs := tgt.regs }) run grownState hstack
      labels grownState.params grownState.lay cur currentIn grown emission rawReached site.sourceMod
      (by rw [site.targetPc]) (registers.transport (by rw [regs]) grownState.lay) sized below typesFit site.handlers
      active uncaught
  obtain rfl : edge = dense := exc_edge_op_rank site insAt insEdge ins0At ins0Edge kEq rawReached rawAt rank
  rw [found] at found'
  obtain rfl := Option.some.inj found'
  exact lands.of_same rfl rfl tgtMod rfl

/-- `exc_edge_row_meets` at the call row of a direct call: the `landing` field of a `DirectCallCursor`. -/
theorem direct_call_meets {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {s t : Frame} (site : LiftMixed.FramePlacement core s t) (op : ExcEdgeOp site site.offset) :
    ∀ handler outer dsts id args edge target, s.handlers = handler :: outer →
      site.row.instrs.val[site.offset]? = some (.CallDirect dsts id args (some edge)) →
      LiftSsaExt.exceptionTarget site.fn site.base edge = some target →
      LiftMixed.HandlersMeet core lifted handler outer target.handler s t := by
  intro handler outer dsts id args edge target active insAt found
  obtain ⟨target', found', _, meet⟩ := exc_edge_row_meets setting codeFits site op insAt
    (callEdge_edge (ordinary := .CallDirect dsts id args none) (edge := edge) (by simp [CoreToFullSsa.callEdge])) active
    rfl site.registers
  rw [found] at found'
  rw [Option.some.inj found']
  exact meet

end BeamcProofs.Top.LiftHopGeneric
