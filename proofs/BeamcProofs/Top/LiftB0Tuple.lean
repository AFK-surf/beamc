import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftB0Frame
import BeamcProofs.Top.LiftPrimDispatchSites

/-! # Batch 0 widening, `put_tuple2` (164) (E1, L2)

The lifter reads the element operands (`read_list`), allocates one fresh term value, appends one
`MakeTuple` row and binds the destination register to it. The source executes
`exec .makeTuple srcs [dst]`. This file decomposes the production dispatch; the site follows the
`fallibleValues` shape of `LocalStepSite` (operand prefix by `read_prefix_list`, one primitive,
successor by `prim_write_successor`). -/

namespace BeamcProofs.Top.LiftB0Tuple

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

set_option maxHeartbeats 800000 in
/-- **A successful `put_tuple2` (164) dispatch.** Reads the element list, allocates a term value,
appends its `MakeTuple` row, writes the destination; no bytecode skipped. -/
theorem put_tuple2_parts {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 164#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ (listArg dstArg : beam.BeamArg) (elems : Slice beam.BeamArg)
      (vs : alloc.vec.Vec ssa.ValId) (readState allocated emitted : FnLift) (d : ssa.ValId)
      (row : ssa.SsaInstr),
      Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok listArg ∧
      BeamcCore.Lift.ssa.lift.list_of listArg = ok elems ∧
      FnLift.read_list state input elems index = ok (.Ok vs, readState) ∧
      FnLift.new_val readState ssa.ValType.Term = ok (d, allocated) ∧
      ssa.lift.make_tuple_instr d vs = ok row ∧
      FnLift.emit allocated row = ok emitted ∧
      Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok dstArg ∧
      FnLift.write emitted input dstArg d index = ok (.Ok (), after) := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  rw [FnLift.lift_instr, indexed, bind_ok, opcode] at run
  change (do
    let (r, self1) ← FnLift.lift_data state input (alloc.vec.Vec.deref ins.args) 164#u16 index
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok 0#usize, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Std.Usize (core.convert.FromSame _) residual
      ok (r1, self1)) = _ at run
  obtain ⟨⟨dataResult, dataState⟩, data, run⟩ := (bind_eq_ok _ _ _).mp run
  cases dataResult with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
    cases u
    simp [core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨skipEq, rfl⟩ := run
    refine ⟨skipEq.symm, ?_⟩
    unfold FnLift.lift_data at data
    change (do
      let ba ← Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize
      let s ← BeamcCore.Lift.ssa.lift.list_of ba
      let (r, self1) ← FnLift.read_list state input s index
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (d, self2) ← FnLift.new_val self1 ssa.ValType.Term
        let si ← ssa.lift.make_tuple_instr d val
        let self3 ← FnLift.emit self2 si
        let ba1 ← Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize
        let (r1, self4) ← FnLift.write self3 input ba1 d index
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok (), self4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame _) residual
          ok (r2, self4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame _) residual
        ok (r1, self1)) = _ at data
    obtain ⟨listArg, listAt, data⟩ := (bind_eq_ok _ _ _).mp data
    obtain ⟨elems, elemsAt, data⟩ := (bind_eq_ok _ _ _).mp data
    obtain ⟨⟨readResult, readState⟩, read, data⟩ := (bind_eq_ok _ _ _).mp data
    cases readResult with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at data
    | Ok vs =>
      change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Ok (E := beamc_core.CompileError) vs)) _ = _ at data
      rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at data
      obtain ⟨⟨d, allocated⟩, allocRun, data⟩ := (bind_eq_ok _ _ _).mp data
      obtain ⟨row, rowAt, data⟩ := (bind_eq_ok _ _ _).mp data
      obtain ⟨emitted, emitAt, data⟩ := (bind_eq_ok _ _ _).mp data
      obtain ⟨dstArg, dstAt, data⟩ := (bind_eq_ok _ _ _).mp data
      obtain ⟨⟨writeResult, written⟩, write, data⟩ := (bind_eq_ok _ _ _).mp data
      cases writeResult with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at data
      | Ok u =>
        cases u
        simp [core.result.Result.Insts.CoreOpsTry.branch] at data
        subst data
        exact ⟨listArg, dstArg, elems, vs, readState, allocated, emitted, d, row, listAt, elemsAt, read,
          allocRun, rowAt, emitAt, dstAt, write⟩

open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftFrame (Register RegistersSized)
open BeamcProofs.Top.LiftReadPrefix (ImmediatesLinked ArgInRange ReadDone)

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

variable {World : Type}

open private caughtPayload from BeamcProofs.Sim.BeamToSsa.LiftMixed

/-- `new_val` appends the requested type (no width premise). -/
theorem new_val_types {state after : FnLift} {ty : ssa.ValType} {id : ssa.ValId}
    (run : FnLift.new_val state ty = ok (id, after)) :
    after.val_types.val = state.val_types.val ++ [ty] := by
  unfold FnLift.new_val at run
  obtain ⟨types, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨last, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact BeamcProofs.Ssa.push_ok _ _ _ pushed

/-- A placement's handler relation holds against any target frame with the same handlers and
pending exception (the operand prefix keeps both). -/
theorem handlers_retarget {ctx : Frontend.Context} {state : FnLift} {s t u : Frame}
    (agree : FrameHandlersAgree ctx state s t) (handlers : u.handlers = t.handlers)
    (caught : u.caught = t.caught) : FrameHandlersAgree ctx state s u := by
  obtain ⟨rows, empty, payload⟩ := agree
  refine ⟨rows, handlers.trans empty, ?_⟩
  rw [payload]
  simp only [caughtPayload, caught]

/-- `list_of` of a list operand is its items. -/
theorem list_of_list (items : alloc.vec.Vec beam.BeamArg) :
    BeamcCore.Lift.ssa.lift.list_of (.List items) = ok (alloc.vec.Vec.deref items) := rfl

/-- `make_tuple_instr` builds the `MakeTuple` row. -/
theorem make_tuple_row {d : ssa.ValId} {vs : alloc.vec.Vec ssa.ValId} {row : ssa.SsaInstr}
    (run : ssa.lift.make_tuple_instr d vs = ok row) : ∃ extra, row = .MakeTuple d vs extra := by
  unfold ssa.lift.make_tuple_instr at run
  exact ⟨_, (Result.ok_injective run).symm⟩

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  show (Slice.from v.val v.property).val = v.val
  rw [Slice.from_val]

/-- Indexing a slice inside its length. -/
theorem index_usize_of_getElem {α : Type} (v : Slice α) (i : Usize) (x : α) (h : v.val[i.val]? = some x) :
    Slice.index_usize v i = ok x := by
  unfold Slice.index_usize
  simp [h]

/-- The data row `n` places after the placement's prefix on the target, at `t.pc + n`, when the
dispatch's row is the read row followed by `instruction` and the read row extends the prefix. -/
theorem fetch_after_read {core : ssa.SsaProgram} [ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {skip stop : Usize} {after : FnLift} {nextRow readRow : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {body : FullSsa.Block}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (nextAt : after.blocks.val[site.current.val]? = some nextRow)
    (grows : site.prefixRow.instrs.val <+: readRow.instrs.val)
    (appended : nextRow.instrs.val = readRow.instrs.val ++ [instruction])
    (noEdge : ssa.verify.instr_edge instruction = ok none)
    (lowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val instruction
      (CoreToFullSsa.programLink core funIndex) = some body) :
    program.fetch { t.point with pc := t.point.pc + (readRow.instrs.val.length - site.prefixRow.instrs.val.length) } =
      some (.reference body) := by
  obtain ⟨_, _, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨final, atFinal, _, ⟨rest, complete⟩⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have longer := grows.length_le
  have inOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (readRow.instrs.val.length - site.prefixRow.instrs.val.length)]? = some instruction := by
    rw [Nat.add_sub_cancel' longer, ← complete, appended, List.append_assoc]
    simp
  obtain ⟨actual, translated, fetched⟩ := site.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) fits inOriginal noEdge
  rw [LiftSsaExt.Program.lower_reference lowered noEdge] at translated
  rw [← (Option.some.inj translated)] at fetched
  exact fetched

/-- A source primitive that takes a continuing step read all its operands. -/
theorem exec_reads {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s s' : State World}
    {events : Trace} {op : Prim} {srcs : List FullBeam.Src} {dsts : List Nat} {fail : Option Nat}
    (fetched : source.fetch s.frame.point = some (.reference (.exec op srcs dsts fail)))
    (moves : LiftGuard.sourceStep runtime source s = .next events s') :
    ∃ values, srcs.mapM (FullBeam.Src.read s.frame.regs) = some values := by
  rw [LiftGuard.source_fetch_reference runtime source s fetched] at moves
  cases read : srcs.mapM (FullBeam.Src.read s.frame.regs) with
  | none => simp [FullBeam.exec, read] at moves
  | some values => exact ⟨values, rfl⟩

set_option maxHeartbeats 800000 in
/-- **L2: the placed `put_tuple2` (164) site.** The element reads run as the silent operand prefix
(`read_prefix_list`), the appended `MakeTuple` row builds the same tuple as the source, and the
destination register is bound to its fresh value (`LocalStepSite.fallibleValues`). -/
theorem put_tuple2_site {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {external : Exports}
    {s t s' : State World} {events : Trace}
    (site : FramePlacement core s.frame t.frame)
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (rowsFit : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (agree : StatesAgree core program s t)
    (moves : LiftGuard.sourceStep runtime folded s = .next events s')
    {ins : beam.BeamInstr} {items : alloc.vec.Vec beam.BeamArg} {dst : Register} {srcs : List FullBeam.Src}
    {stop : Usize}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode.val = 164)
    (operands : ins.args.val = [dst.operand, .List items])
    (decoded : items.val.mapM site.context.src = some srcs)
    (fetched : folded.fetch s.frame.point = some (.reference (.exec .makeTuple srcs [dst.beamSlot] none)))
    (inRange : ∀ a ∈ items.val, ArgInRange site.state a)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (dstRange : dst.inRange site.state) (dstSmall : LiftB0Frame.Small dst)
    (xNarrow : site.state.lay.nx.val ≤ 1024)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    LocalStepSite runtime folded program s t site := by
  have opcode16 : ins.opcode = 164#u16 := UScalar.eq_of_val_eq (by simpa using opcode)
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨skipZero, listArg, dstArg, elems, vs, readState, allocated, emitted, d, row, listAt, elemsAt, read,
    allocRun, rowRun, emitRun, dstAt, write⟩ := put_tuple2_parts code opcode16 dispatch
  have listEq : listArg = .List items := Result.ok_injective
    (listAt.symm.trans (index_usize_of_getElem _ 1#usize _ (by rw [deref_val]; simp [operands])))
  have dstEq : dstArg = dst.operand := Result.ok_injective
    (dstAt.symm.trans (index_usize_of_getElem _ 0#usize _ (by rw [deref_val]; simp [operands])))
  subst listEq dstEq
  rw [list_of_list] at elemsAt
  obtain rfl := (Result.ok_injective elemsAt).symm
  -- the read keeps the frame fields and grows the active row
  have mono : LiftReadPrefix.Mono site.current site.state readState := by
    simp only [FnLift.read_list] at read
    exact LiftReadPrefix.read_list_loop_mono _ _ _ _ _ _ _ _ _ _ site.active read
  obtain ⟨readRow, rowAt, _⟩ := mono.row _ site.prefixAt
  obtain ⟨sameRegs, sameLay, sameCur, _, sameStack, _⟩ := mono.fields
  -- allocation, emission and write shapes
  have allocatedTypes := new_val_types allocRun
  obtain ⟨emittedEq, blocks⟩ := LiftLiteral.emit_fields emitRun
  have allocatedShape := LiftRegisters.value_allocation_shape allocRun
  have allocCur : allocated.cur = readState.cur := by rw [allocatedShape]
  have allocatedCur : allocated.cur = some site.current := allocCur.trans (sameCur.trans site.active)
  rw [allocatedCur] at blocks
  obtain ⟨original, instrs, found, updated, appendedRow⟩ := blocks
  have allocatedBlocks : allocated.blocks = readState.blocks := by rw [allocatedShape]
  rw [allocatedBlocks, rowAt] at found
  obtain rfl := Option.some.inj found
  have eRegs : emitted.regs = allocated.regs := by rw [emittedEq]
  have aRegs : allocated.regs = readState.regs := by rw [allocatedShape]
  have eLay : emitted.lay = allocated.lay := by rw [emittedEq]
  have aLay : allocated.lay = readState.lay := by rw [allocatedShape]
  have emittedRegs : emitted.regs = site.state.regs := eRegs.trans (aRegs.trans sameRegs)
  have emittedLay : emitted.lay = site.state.lay := eLay.trans (aLay.trans sameLay)
  have dstRangeE : dst.inRange emitted := by
    cases dst <;> simpa only [LiftFrame.Register.inRange, emittedLay] using dstRange
  have sizedE : RegistersSized emitted := by
    obtain ⟨exact, small⟩ := site.registerWidth
    exact ⟨by rw [emittedRegs, emittedLay]; exact exact, by rw [emittedRegs]; exact small⟩
  obtain ⟨afterShape, written⟩ := LiftF0Sites.write_register dstRangeE sizedE write
  have fTypes : after.val_types = emitted.val_types := by rw [afterShape]
  have eTypes : emitted.val_types = allocated.val_types := by rw [emittedEq]
  have afterTypes : after.val_types.val = readState.val_types.val ++ [.Term] := by
    rw [fTypes, eTypes]; exact allocatedTypes
  have fLits : after.new_lits = emitted.new_lits := by rw [afterShape]
  have eLits : emitted.new_lits = allocated.new_lits := by rw [emittedEq]
  have aLits : allocated.new_lits = readState.new_lits := by rw [allocatedShape]
  have afterLits : after.new_lits = readState.new_lits := fLits.trans (eLits.trans aLits)
  have fCur : after.cur = emitted.cur := by rw [afterShape]
  have eCur : emitted.cur = allocated.cur := by rw [emittedEq]
  have afterCur : after.cur = some site.current := fCur.trans (eCur.trans allocatedCur)
  have fLay : after.lay = emitted.lay := by rw [afterShape]
  have afterLay : after.lay = site.state.lay := fLay.trans emittedLay
  have fStack : after.hstack = emitted.hstack := by rw [afterShape]
  have eStack : emitted.hstack = allocated.hstack := by rw [emittedEq]
  have aStack : allocated.hstack = readState.hstack := by rw [allocatedShape]
  have afterStack : after.hstack = site.state.hstack := fStack.trans (eStack.trans (aStack.trans sameStack))
  have inside := (List.getElem?_eq_some_iff.mp rowAt).1
  have fBlocks : after.blocks = emitted.blocks := by rw [afterShape]
  have nextAt : after.blocks.val[site.current.val]? = some { readRow with instrs } := by
    rw [fBlocks, updated]
    simp [allocatedBlocks, inside]
  -- the successor emission bounds the read state's types and literals
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨keptTypes, keptLits⟩ := site.lifted.emitsIn_kept emission
  have readTypes : readState.val_types.val <+: after.val_types.val := by
    rw [afterTypes]; exact List.prefix_append _ _
  have typesPrefix : readState.val_types.val <+: site.fn.val_types.val := by
    rw [site.lifted.types]; exact readTypes.trans keptTypes
  have litsKept : readState.new_lits.val <+: site.lifted.emitted.new_lits.val := by
    rw [← afterLits]; exact keptLits
  obtain ⟨final, atFinal, _, finalPrefix⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have later : readRow.instrs.val <+: site.original.instrs.val := by
    refine List.IsPrefix.trans ?_ finalPrefix
    show readRow.instrs.val <+: instrs.val
    rw [appendedRow]; exact List.prefix_append _ _
  -- the source reads every element
  obtain ⟨xs, values⟩ := exec_reads fetched moves
  obtain ⟨ready, prefixEvents, pre, done, operandsRead, _⟩ := LiftReadPrefix.read_prefix_list site projected unique
    rowsFit read (by rw [deref_val]; exact decoded) values
    (fun a member => inRange a (by rwa [deref_val] at member)) linked litsKept rowAt later typesPrefix
  -- the appended `MakeTuple` row
  obtain ⟨extra, rfl⟩ := make_tuple_row rowRun
  have noEdge : ssa.verify.instr_edge (.MakeTuple d vs extra) = ok none := rfl
  have lowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val (.MakeTuple d vs extra)
      (CoreToFullSsa.programLink core funIndex) = some (.prim ⟨.makeTuple,
        vs.val.map (CoreToFullSsa.operand site.entry.params.val),
        [CoreToFullSsa.slot site.entry.params.val d], none⟩) := rfl
  have bodyAt := fetch_after_read site projected unique rowsFit stopAt within dispatch nextAt done.grows
    appendedRow noEdge lowered
  rw [← done.point] at bodyAt
  -- the successor placement
  have dVal : d.val = readState.val_types.val.length := by
    have fits : readState.val_types.val.length < 2 ^ 32 := site.lifted.values_fit typesPrefix
    exact (LiftReadPrefix.new_val_shape allocRun fits).2.2
  have liftSame : dst.liftSlot emitted = dst.liftSlot site.state := by
    cases dst <;> simp only [LiftFrame.Register.liftSlot, emittedLay]
  have writtenRead : after.regs.val = readState.regs.val.set (dst.liftSlot site.state) (some d) := by
    rw [written, emittedRegs, liftSame, sameRegs]
  have aliasFree : dst.unaliased site.state := by
    cases dst with
    | x i => simp only [LiftFrame.Register.unaliased, LiftB0Frame.Small] at dstSmall ⊢; omega
    | y i => simp only [LiftFrame.Register.unaliased, LiftB0Frame.Small] at dstSmall ⊢; omega
  have sourcePc : site.context.offsets[next.val]? = some (s.frame.point.pc + 1) := by
    rw [width, skipZero]; simpa using offset
  have targetPc : ready.advance.frame.point = { t.frame.point with pc := t.frame.point.pc +
      ({ readRow with instrs }.instrs.val.length - site.prefixRow.instrs.val.length) } := by
    have longer := done.grows.length_le
    have len : ({ readRow with instrs } : ssa.SsaBlock).instrs.val.length = readRow.instrs.val.length + 1 := by
      show instrs.val.length = _
      rw [appendedRow, List.length_append, List.length_singleton]
    rw [len]
    show ({ ready.frame.point with pc := ready.frame.point.pc + 1 } : Point) = _
    rw [done.point]
    simp only [Point.mk.injEq, true_and]
    omega
  have successor := LiftPrimDispatchSites.FramePlacement.prim_write_successor site done stopAt within dispatch
    width afterCur nextAt sourcePc targetPc dstRange aliasFree afterLay writtenRead afterStack (le_of_eq dVal.symm)
    (handlers_retarget site.handlers done.handlersTarget.1 done.handlersTarget.2) (value := .tuple xs)
  have process : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
    rw [pre.process]; exact agree.process
  exact .fallibleValues fetched values rfl rfl pre bodyAt (.inl ⟨_, .reference _ _ _ _⟩) operandsRead rfl rfl process
    rfl successor

end BeamcProofs.Top.LiftB0Tuple
