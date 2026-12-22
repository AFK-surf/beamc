import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftRelocMisc
import BeamcProofs.Top.LiftBitFloatSite

/-! # `set_tuple_element` at a frame placement (F4: 67)

`plain_prim_site`: a primitive the lifter emits with no failure edge, after its operand reads, and whose
one result goes to an X or Y register. `set_tuple_element_decoded` is its use: the source writes the
element into the tuple register, the lifter emits `TupleSetElement` and rebinds that register.
-/

namespace BeamcProofs.Top.LiftTupleSetSite

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftReadPrefix
open BeamcProofs.Top.LiftRecordFamily (OutcomeAgree)
open BeamcProofs.Top.LiftRecordFamilySites (dst_of_register arg_at src_of_register)
open BeamcProofs.Top.LiftFloatSites (set_instr_edge_prim_none)
open BeamcProofs.Top.LiftBitFloatSite (argInRange_of_lay two_reads)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open private evalIndependent from BeamcProofs.Spec.FullPrim
open private miscBody miscUnit replaceTupleElement misc_dispatch_eq from BeamcProofs.Sim.BeamToSsa.LiftRelocMisc
open private lowerComparison lowerBits lowerStructured lowerFrameAndTypes lowerFloat lowerBitsExtra lowerRecords
  lowerSingle from BeamcProofs.Frontend.DecodeInstructions

set_option maxHeartbeats 2000000

variable {World : Type} {funIndex : Option CoreToFullSsa.FunIndexTable}

/-- **A primitive without a failure edge at a frame placement.** After the operand reads (`reads`, ending
at `readState`) the lifter emits the row and writes `dst`; the source runs `sop` on the same values, and
`sop` returns (`returns`). -/
theorem plain_prim_site
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source)
    (site : FramePlacement core s.frame t.frame)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (skipZero : skip = 0#usize)
    {readState : FnLift} (mono : LiftReadPrefix.Mono site.current site.state readState)
    {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId} {d : ssa.ValId} {emitted : FnLift}
    (primRun : FnLift.prim1 readState op args .Term none = ok (d, emitted))
    {dst : LiftFrame.Register}
    (writeRun : FnLift.write emitted site.lifted.input dst.operand d site.bytecode = ok (.Ok (), after))
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    {sop : Prim}
    (lowerPlain : ∀ (dsts : alloc.vec.Vec ssa.ValId) (rowBody : LiftSsaExt.Block),
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op args none) (CoreToFullSsa.programLink core real.funTable) = some rowBody →
      rowBody = .reference (.prim ⟨sop, args.val.map (CoreToFullSsa.operand site.entry.params.val),
        dsts.val.map (CoreToFullSsa.slot site.entry.params.val), none⟩))
    {srcs : List FullBeam.Src} {values : List FullVal}
    (fetched : source.fetch s.frame.point = some (.reference (.exec sop srcs [dst.beamSlot] none)))
    (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (returns : ∀ (caller : Nat) (p : Process World), ∃ v, sop.eval runtime caller p values = .values [v] p [] ∧
      ∀ (caller' : Nat) (q : Process World), sop.eval runtime caller' q values = .values [v] q [])
    (reads : ∀ readRow, readState.blocks.val[site.current.val]? = some readRow →
      readRow.instrs.val <+: site.original.instrs.val →
      readState.val_types.val <+: site.fn.val_types.val →
      readState.new_lits.val <+: site.lifted.emitted.new_lits.val →
      ∃ ready events, LiftBranchTrace.Prefix runtime program t ready events ∧
        ReadDone site readState readRow ready ∧
        (args.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
          (FullSsa.Operand.read ready.frame.regs) = some values ∧
        ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
          ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
            t.frame.regs (CoreToFullSsa.slot site.entry.params.val a))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 }) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  have projected := setting.links
  have fits := site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  unfold FnLift.prim1 at primRun
  obtain ⟨⟨d', allocated⟩, allocate, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain ⟨instruction, made, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain ⟨emitted', emitRun, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain ⟨hd, he⟩ := Prod.mk.inj (Result.ok_injective primRun)
  subst hd he
  obtain ⟨dsts, rfl, dstsVal⟩ := LiftControl.result_primitive_spec made
  -- growth through the dispatch
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  have wideOf : ∀ st : FnLift, LiftEmissionGrowth.Names (2 ^ 32) (LiftEmissionGrowth.count st) st.regs.val := by
    intro st _ v _
    have : v.val < 2 ^ 32 := by scalar_tac
    omega
  have heldOf : ∀ st : FnLift, LiftEmissionGrowth.Keeps (2 ^ 32) st st := fun st =>
    ⟨rfl, le_refl _, .refl _, ⟨wideOf st, rfl⟩, rfl, rfl, LiftEmissionGrowth.frozen_refl _, List.prefix_rfl,
      List.prefix_rfl⟩
  have allocPost := LiftEmissionGrowth.Worker.new_val _ _ (heldOf readState) _ allocate
  have emitPost := LiftEmissionGrowth.Worker.emit _ _ allocPost.2.1 _ emitRun
  have writePost := LiftEmissionGrowth.Worker.write _ _ _ _ _ emitPost.1
    (show d'.val < max (2 ^ 32) _ by have : d'.val < 2 ^ 32 := by scalar_tac
                                     omega) _ writeRun
  obtain ⟨regsR, layR, curR, bendR, hstackR, litBaseR⟩ := mono.fields
  have readyActive : readState.cur = some site.current := curR.trans site.active
  obtain ⟨rowF, rowAtF, grownF⟩ := mono.row _ site.prefixAt
  have allocFields : allocated = { readState with val_types := allocated.val_types } :=
    LiftRegisters.value_allocation_shape allocate
  obtain ⟨emitShape, emitRow⟩ := LiftLiteral.emit_fields emitRun
  have allocCur : allocated.cur = some site.current := by rw [allocFields]; exact readyActive
  rw [allocCur] at emitRow
  obtain ⟨rowA, instrsN, rowAAt, emittedBlocks, instrsEq⟩ := emitRow
  have rowAEq : rowA = rowF := by
    have blocksEq : allocated.blocks = readState.blocks := by rw [allocFields]
    rw [blocksEq, rowAtF] at rowAAt
    exact (Option.some.inj rowAAt).symm
  subst rowA
  have emittedLay : emitted'.lay = site.state.lay := by
    rw [emitShape, allocFields]; exact layR
  have emittedRegs : emitted'.regs = site.state.regs := by
    rw [emitShape, allocFields]; exact regsR
  have dstRangeE : dst.inRange emitted' := by
    cases dst <;> simpa only [LiftFrame.Register.inRange, emittedLay] using dstRange
  have sizedE : LiftFrame.RegistersSized emitted' := by
    have w := site.registerWidth
    unfold LiftFrame.RegistersSized at w ⊢
    rw [emittedRegs, emittedLay]; exact w
  obtain ⟨writeShape, writeRegs⟩ := LiftF0Sites.write_register dstRangeE sizedE writeRun
  have readBelow : readState.val_types.val.length < 2 ^ 32 := by
    have c2 := emitPost.2.1
    have c3 := writePost.2.1
    have c1 := allocPost.2.2.1
    simp only [LiftEmissionGrowth.count] at c1 c2 c3
    omega
  obtain ⟨_, allocTypes, dVal⟩ := LiftReadPrefix.new_val_shape allocate readBelow
  -- the row the dispatch leaves
  let nextRow : ssa.SsaBlock := { rowF with instrs := instrsN }
  have nextAt : after.blocks.val[site.current.val]? = some nextRow := by
    have inside : site.current.val < allocated.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAAt).1
    rw [writeShape]
    change emitted'.blocks.val[site.current.val]? = _
    rw [emittedBlocks, List.getElem?_set_self inside]
  have afterActive : after.cur = some site.current := by
    rw [writeShape]; change emitted'.cur = _; rw [emitShape]; exact allocCur
  have instrsVal : instrsN.val = rowF.instrs.val ++ [.Prim dsts op args none] := instrsEq
  obtain ⟨next, nextIdx, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨final, atFinal, _, finalBody⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have grown := grownF.length_le
  have primAt : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (rowF.instrs.val.length - site.prefixRow.instrs.val.length)]? = some (.Prim dsts op args none) := by
    obtain ⟨suffix, complete⟩ := finalBody
    rw [Nat.add_sub_cancel' grown, ← complete]
    change (instrsN.val ++ suffix)[rowF.instrs.val.length]? = _
    rw [instrsVal]
    simp
  have laterF : rowF.instrs.val <+: site.original.instrs.val :=
    (show rowF.instrs.val <+: nextRow.instrs.val by
      change rowF.instrs.val <+: instrsN.val
      rw [instrsVal]; exact List.prefix_append _ _).trans finalBody
  have keptAfter := writePost.1
  have typesF : readState.val_types.val <+: site.fn.val_types.val := keptAfter.2.2.2.2.2.2.2.1.trans typesKept
  have litsF : readState.new_lits.val <+: site.lifted.emitted.new_lits.val :=
    keptAfter.2.2.2.2.2.2.2.2.trans litsKept
  obtain ⟨ready, events, setup, done, targetRead, _⟩ := reads rowF rowAtF laterF typesF litsF
  obtain ⟨ids, updated, rowBody, step, _, lowered, atCode⟩ :=
    LiftB0BifCaught.FramePlacement.installed_at site projected located fits primAt
  obtain rfl := set_instr_edge_prim_none step
  have shape := lowerPlain _ _ lowered
  rw [show dsts.val.map (CoreToFullSsa.slot site.entry.params.val) =
    [CoreToFullSsa.slot site.entry.params.val d'] by rw [dstsVal]; rfl] at shape
  subst shape
  have targetAt : program.fetch ready.frame.point = some (.reference (.prim ⟨sop,
      args.val.map (CoreToFullSsa.operand site.entry.params.val),
      [CoreToFullSsa.slot site.entry.params.val d'], none⟩)) := by
    rw [done.point]; exact atCode
  -- the values and the next placement
  obtain ⟨v, evalS, evalAll⟩ := returns s.currentModule s.process
  have evalT : (LiftSsaExt.Primitive.reference sop).eval runtime ready.currentModule ready.process values =
      .values [v] ready.process [] := by
    simp only [LiftSsaExt.Primitive.eval]
    exact evalAll _ _
  have processReady : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
    rw [process, setup.process]
  have layoutA : after.lay = site.state.lay := by rw [writeShape]; exact emittedLay
  have liftSame : dst.liftSlot emitted' = dst.liftSlot site.state := by
    cases dst <;> simp only [LiftFrame.Register.liftSlot, emittedLay]
  have writtenRegs : after.regs.val = readState.regs.val.set (dst.liftSlot site.state) (some d') := by
    rw [writeRegs, emittedRegs, liftSame, regsR]
  have stackA : after.hstack = site.state.hstack := by
    rw [writeShape]; change emitted'.hstack = _
    rw [emitShape, allocFields]; exact hstackR
  have targetPcA : ready.advance.frame.point =
      { t.frame.point with pc := t.frame.point.pc + (nextRow.instrs.val.length - site.prefixRow.instrs.val.length) } := by
    have lenN : nextRow.instrs.val.length = rowF.instrs.val.length + 1 := by
      change instrsN.val.length = _; rw [instrsVal]; simp
    show { ready.frame.point with pc := ready.frame.point.pc + 1 } = _
    rw [done.point, lenN]
    simp only
    congr 1
    omega
  have handlersReady : FrameHandlersAgree site.context site.state s.frame ready.frame :=
    LiftB0MapSite.handlers_of_same site.handlers done.handlersTarget.1 done.handlersTarget.2
  have resume := LiftPrimDispatchSites.FramePlacement.prim_write_successor (value := v) site done
    stopAt within dispatch nextIdx afterActive nextAt (by rw [nextIdx, skipZero]; exact nextPc) targetPcA
    dstRange aliasFree layoutA writtenRegs stackA (le_of_eq dVal.symm) handlersReady
  exact ⟨_, .placed site (.fallibleValues fetched srcsRead evalS rfl setup targetAt
    (.inl ⟨none, .reference _ _ _ _⟩) targetRead evalT rfl processReady (by simp [FullSsa.bindResults]) resume)⟩

/-- **How `set_tuple_element` (67) decodes.** -/
theorem lower_set_tuple_element {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {l : List FullBeam.Instr} (op : ins.opcode.val = 67) (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ (valueArg tupleArg : beam.BeamArg) (index : U64) (slot : Nat) (value : FullBeam.Src),
      ins.args.val = [valueArg, tupleArg, .Unsigned index] ∧ Frontend.register tupleArg = some slot ∧
      ctx.src valueArg = some value ∧ l = [.exec (.tupleSet index.val) [.reg slot, value] [slot] none] := by
  generalize hargs : ins.args.val = args at low ⊢
  have single : Frontend.lowerInstruction ctx pc ins = (lowerRecords ctx 67 args).map fun i => [i] := by
    have none_right : ∀ x : Option FullBeam.Instr, (x <|> none) = x := fun x => by cases x <;> rfl
    have none_left : ∀ x : Option FullBeam.Instr, (none <|> x) = x := fun x => rfl
    have cmp : lowerComparison ctx 67 args = none := by
      unfold lowerComparison
      split <;> first | rfl | simp_all
    have bits : lowerBits ctx 67 args = none := by unfold lowerBits; split <;> first | rfl | omega | simp_all
    have structured : lowerStructured ctx 67 args = none := by
      unfold lowerStructured; split <;> first | rfl | omega | simp_all
    have float : lowerFloat ctx 67 args = none := by unfold lowerFloat; split <;> first | rfl | omega | simp_all
    have extra : lowerBitsExtra ctx 67 args = none := by
      unfold lowerBitsExtra; dsimp only; split <;> first | rfl | omega | simp_all
    have frame : lowerFrameAndTypes ctx 67 args = none := by
      unfold lowerFrameAndTypes; split <;> first | rfl | omega | simp_all
    have chain : lowerSingle ctx pc 67 args = lowerRecords ctx 67 args := by
      have groups : lowerSingle ctx pc 67 args = (lowerComparison ctx 67 args <|> lowerBits ctx 67 args <|>
          lowerStructured ctx 67 args <|> lowerFloat ctx 67 args <|> lowerBitsExtra ctx 67 args <|>
          lowerRecords ctx 67 args <|> lowerFrameAndTypes ctx 67 args) := rfl
      rw [groups, cmp, bits, structured, float, extra, frame, none_left, none_left, none_left, none_left,
        none_left, none_right]
    unfold Frontend.lowerInstruction
    rw [op, hargs]
    split <;> first | omega | (rw [← chain])
  rw [single] at low
  obtain ⟨i, at_, rfl⟩ := Option.map_eq_some_iff.mp low
  unfold lowerRecords at at_
  split at at_
  all_goals first
    | omega
    | cases at_
    | skip
  rename_i valueArg tupleArg index _
  obtain ⟨slot, hslot, at_⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨value, hvalue, e⟩ := Option.bind_eq_some_iff.mp at_
  obtain rfl := Option.some.inj e
  exact ⟨valueArg, tupleArg, index, slot, value, rfl, hslot, hvalue, rfl⟩

/-- The `TupleSetElement` row lowers to its reference primitive. -/
theorem lower_tuple_set_row {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {argsV dsts : alloc.vec.Vec ssa.ValId} {index : U32}
    {rowBody : LiftSsaExt.Block}
    (lowered : program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.TupleSetElement index) argsV none)
      (CoreToFullSsa.programLink core funIndex) = some rowBody) :
    rowBody = .reference (.prim ⟨.tupleSet index.val, argsV.val.map (CoreToFullSsa.operand entry),
      dsts.val.map (CoreToFullSsa.slot entry), none⟩) := by
  cases program with
  | reference old =>
    simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended tables code =>
    simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.instr, CoreToFullSsa.prim,
      LiftSsaExt.prim, CoreToFullSsa.Internal.continuation, primitiveBlock, LiftSsaExt.rawFailure,
      LiftSsaExt.callEdge] at lowered
    exact lowered.symm

/-- `tupleSet` returns the updated tuple, whatever the process, once it does not get stuck. -/
theorem tuple_set_returns (runtime : Runtime World) (index : Nat) (x y : FullVal) (caller : Nat)
    (p : Process World) (safe : (Prim.tupleSet index).eval runtime caller p [x, y] ≠ .malformed) :
    ∃ v, ∀ (caller' : Nat) (q : Process World),
      (Prim.tupleSet index).eval runtime caller' q [x, y] = .values [v] q [] := by
  cases x
  case tuple fields =>
    by_cases inside : index < fields.length
    · exact ⟨.tuple (fields.set index y), fun _ _ => by simp [Prim.eval, evalIndependent, inside]⟩
    · exact absurd (by simp [Prim.eval, evalIndependent, inside]) safe
  all_goals exact absurd (by simp [Prim.eval, evalIndependent]) safe

/-- **`set_tuple_element` (67) at a frame placement.** `indexFits`: the lifter keeps the index's low 32
bits; the decoder refuses a wider one (`beam/validate.rs` `narrowed_positions`, position 2). `plain`: the
tuple register is not a typed one (`DST-PLAIN`). -/
theorem set_tuple_element_decoded
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source)
    (site : FramePlacement core s.frame t.frame)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (op : ins.opcode.val = 67)
    (below : ∀ arg ∈ ins.args.val, RegisterBelow site.state.lay arg)
    (xNarrow : site.state.lay.nx.val ≤ 1024)
    (plain : ∀ dst, ins.args.val[1]? = some dst → ∀ r isY ty, dst ≠ .TypedReg r isY ty)
    (indexFits : ∀ index : U64, ins.args.val[2]? = some (.Unsigned index) → index.val ≤ U32.max)
    {f : FullBeam.Instr} {l : List FullBeam.Instr}
    (low : Frontend.lowerInstruction site.context s.frame.point.pc ins = some (f :: l))
    (fetched : source.fetch s.frame.point = some (.reference f))
    (nextOf : l = [] → site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    {s' : State World} {events : Trace} (moves : LiftGuard.sourceStep runtime source s = .next events s') :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨valueArg, tupleArg, index, slot, valueSrc, args, slotDec, valueDec, e⟩ := lower_set_tuple_element op low
  obtain ⟨rfl, rfl⟩ := List.cons.inj e
  have opcode : ins.opcode = LiftLiteral.miscOpcode .tupleSet := UScalar.eq_of_val_eq (by rw [op]; rfl)
  obtain ⟨dst, rfl, rfl, dstRange, aliasFree⟩ :=
    dst_of_register slotDec (plain tupleArg (by simp [args])) xNarrow (below tupleArg (by simp [args]))
  obtain ⟨xs, srcsRead⟩ := LiftB0Tuple.exec_reads fetched moves
  obtain ⟨x, y, tupleValue, value, rfl⟩ : ∃ x y, (FullBeam.Src.reg dst.beamSlot).read s.frame.regs = some x ∧
      valueSrc.read s.frame.regs = some y ∧ xs = [x, y] := by
    cases hx : (FullBeam.Src.reg dst.beamSlot).read s.frame.regs with
    | none => simp [hx] at srcsRead
    | some x =>
      cases hy : valueSrc.read s.frame.regs with
      | none => simp [hx, hy] at srcsRead
      | some y => exact ⟨x, y, rfl, rfl, by simpa [hx, hy, eq_comm] using srcsRead⟩
  have valueRange := argInRange_of_registerBelow (below valueArg (by simp [args]))
  have tupleRange := argInRange_of_registerBelow (below dst.operand (by simp [args]))
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have run := dispatch
  rw [misc_dispatch_eq .tupleSet site.state site.lifted.input found opcode (fun h => by cases h)] at run
  simp only [miscBody, miscUnit] at run
  obtain ⟨⟨⟩, final, body, finished⟩ := LiftLiteral.lift_continue_success run
  obtain ⟨skipEq, finalEq⟩ := Prod.mk.inj (Result.ok_injective finished)
  subst final
  have skipZero : skip = 0#usize := by cases skipEq; rfl
  unfold replaceTupleElement at body
  obtain ⟨valueOperand, valueAt, body⟩ := (bind_eq_ok _ _ _).mp body
  obtain ⟨v, mid, valueRun, body⟩ := LiftLiteral.lift_continue_success body
  obtain ⟨tupleOperand, tupleAt, body⟩ := (bind_eq_ok _ _ _).mp body
  obtain ⟨w, readState, tupleRun, body⟩ := LiftLiteral.lift_continue_success body
  obtain ⟨indexArg, indexAt, body⟩ := (bind_eq_ok _ _ _).mp body
  obtain ⟨number, numberRun, body⟩ := (bind_eq_ok _ _ _).mp body
  obtain ⟨⟨d, emitted⟩, primRun, writeRun⟩ := (bind_eq_ok _ _ _).mp body
  obtain rfl := Result.ok_injective
    ((arg_at (ins := ins) (k := 0#usize) (x := valueArg) (by simp [args])).symm.trans valueAt)
  obtain rfl := Result.ok_injective
    ((arg_at (ins := ins) (k := 1#usize) (x := dst.operand) (by simp [args])).symm.trans tupleAt)
  obtain rfl := Result.ok_injective
    ((arg_at (ins := ins) (k := 2#usize) (x := .Unsigned index) (by simp [args])).symm.trans indexAt)
  have sameIndex : (UScalar.cast .U32 number : U32).val = index.val := by
    have word : index = number := by
      simp only [BeamcCore.Lift.ssa.lift.uval] at numberRun
      exact Result.ok_injective numberRun
    subst word
    have small := indexFits index (by simp [args])
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
  rw [← sameIndex] at fetched
  unfold LiftLiteral.writeOperand at writeRun
  obtain ⟨⟨⟩, written, writeRun, wrote⟩ := LiftLiteral.lift_continue_success writeRun
  obtain ⟨_, writtenEq⟩ := Prod.mk.inj (Result.ok_injective wrote)
  subst written
  have firstMono := read_mono valueRun site.active
  have secondMono := read_mono tupleRun (firstMono.fields.2.2.1.trans site.active)
  have safe := LiftRecordFamily.not_malformed_of_step_at fetched srcsRead moves
  obtain ⟨result, evalAll⟩ := tuple_set_returns runtime _ x y _ _ safe
  refine plain_prim_site setting site stopAt within dispatch skipZero (firstMono.trans secondMono) primRun writeRun
    dstRange aliasFree (fun _ _ => lower_tuple_set_row) fetched srcsRead
    (fun caller p => ⟨result, evalAll caller p, evalAll⟩) ?_ (nextOf rfl) process
  intro readRow rowAt later typesP litsP
  obtain ⟨ready, events', setup, done, both, kept⟩ := two_reads setting site linked valueRun tupleRun valueRange
    (argInRange_of_lay firstMono.fields.2.1 tupleRange) valueDec value (src_of_register slotDec) tupleValue
    readRow rowAt later typesP litsP
  refine ⟨ready, events', setup, done, ?_, kept⟩
  -- the lifter reads the value first, the primitive takes the tuple first
  rw [show (LiftLiteral.twoValues v w).val = [v, w] from rfl] at both
  rw [show (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 2#usize [w, v]))).val = [w, v] from rfl]
  cases hv : (CoreToFullSsa.operand site.entry.params.val v).read ready.frame.regs with
  | none => simp [hv] at both
  | some a =>
    cases hw : (CoreToFullSsa.operand site.entry.params.val w).read ready.frame.regs with
    | none => simp [hv, hw] at both
    | some b =>
      simp [hv, hw] at both
      obtain ⟨rfl, rfl⟩ := both
      simp [hv, hw]

end BeamcProofs.Top.LiftTupleSetSite
