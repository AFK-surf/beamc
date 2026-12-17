import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftF0Sites
import BeamcProofs.Top.LiftHopReads

/-!
# The tuples/lists sites of the lift hop (M1 widening, LV 12-14)

`get_tuple_element` (66), `get_hd` / `get_tl` (162 / 163), `get_list` (65) and `put_list` (69) at a
frame placement, as `LocalStepSite.data` (`LiftMixed.DataStepSite`, whose `simulate` is on main),
built from the production dispatch (`LiftLiteral.*_parts`). Destinations are X registers (the Y
form waits on E1's #1484).
-/

set_option maxHeartbeats 800000

namespace BeamcProofs.Top.LiftB0Tuples

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftFrame (RegistersAgree RegistersSized Register)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

variable {World : Type}

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

open private caughtPayload from BeamcProofs.Sim.BeamToSsa.LiftMixed
open private new_value_id from BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites

/-- **A successful `tupleGet` source step reads a tuple holding the field.** -/
theorem tupleGet_ran {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s s' : State World}
    {trace : Trace} {index : Nat} {src : FullBeam.Src} {dst : Nat}
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec (.tupleGet index) [src] [dst])))
    (ran : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ fields value, src.read s.frame.regs = some (.tuple fields) ∧ fields[index]? = some value := by
  rw [LiftGuard.source_fetch_reference runtime source s sourceAt] at ran
  simp only [FullBeam.exec, List.mapM_cons, List.mapM_nil] at ran
  cases read : src.read s.frame.regs with
  | none => simp [read] at ran
  | some x =>
    simp only [read] at ran
    cases x with
    | tuple fields =>
      cases selected : fields[index]? with
      | none => simp [Prim.eval, selected] at ran
      | some value => exact ⟨fields, value, rfl, selected⟩
    | _ => simp [Prim.eval] at ran

/-- The lifter's `UScalar.cast .U32` of a tuple index below `2^32` keeps it. -/
theorem cast_index {offset : U64} (small : offset.val < 2 ^ 32) :
    (UScalar.cast .U32 offset).val = offset.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt small

/-- **A placed `get_tuple_element Src Index Dst`** (X source and destination) is a local data step. -/
theorem tuple_element_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t s' : State World}
    {trace : Trace} (site : FramePlacement core s.frame t.frame)
    {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {r : U32} {offset : U64} {dst : Register} {stop : Usize}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 66#u16)
    (operands : ins.args.val = [.XReg r, .Unsigned offset, dst.operand])
    (small : offset.val < 2 ^ 32)
    (sourceAt : source.fetch s.frame.point =
      some (.reference (.exec (.tupleGet offset.val) [.reg r.val] [dst.beamSlot])))
    (ran : LiftGuard.sourceStep runtime source s = .next trace s')
    (srcRange : r.val < site.state.lay.nx.val) (dstRange : dst.inRange site.state)
    (aliasFree : dst.unaliased site.state)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offsetPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (valuesFit : site.state.val_types.val.length < 2 ^ 32) :
    LocalStepSite runtime source program s t site := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨src, field, dstArg, readState, value, id, allocated, emitted, offset', srcAt, fieldAt, dstAt,
    fieldVal, read, fresh, emit, write, rfl⟩ := LiftLiteral.tuple_projection_parts bytecode opcode dispatch
  have srcEq : src = .XReg r := by simpa [Slice.index_usize, operands] using srcAt.symm
  have fieldEq : field = .Unsigned offset := by simpa [Slice.index_usize, operands] using fieldAt.symm
  have dstEq : dstArg = dst.operand := by simpa [Slice.index_usize, operands] using dstAt.symm
  subst srcEq fieldEq dstEq
  have hoff : offset' = offset := by
    simpa [BeamcCore.Lift.ssa.lift.uval] using fieldVal.symm
  subst offset'
  obtain ⟨rfl, binding⟩ := LiftF0Sites.read_x read
  -- the fresh result and the appended row
  obtain ⟨allocShape, _, idNum⟩ := LiftReadPrefix.new_val_shape fresh valuesFit
  obtain ⟨emitShape, blocks⟩ := LiftLiteral.emit_fields emit
  have allocCur : allocated.cur = some site.current := by rw [allocShape]; exact site.active
  have allocAt : allocated.blocks.val[site.current.val]? = some site.prefixRow := by
    rw [allocShape]; exact site.prefixAt
  rw [allocCur] at blocks
  obtain ⟨original, instrs, found, updated, appended⟩ := blocks
  rw [allocAt] at found
  obtain rfl := Option.some.inj found
  have sized : RegistersSized emitted := by
    obtain ⟨exact, small'⟩ := site.registerWidth
    rw [emitShape, allocShape]; exact ⟨exact, small'⟩
  have emittedLay : emitted.lay = site.state.lay := by rw [emitShape, allocShape]
  have dstRange' : dst.inRange emitted := by
    cases dst <;> simpa only [Register.inRange, emittedLay] using dstRange
  obtain ⟨afterShape, written⟩ := LiftF0Sites.write_register dstRange' sized write
  have inside := (List.getElem?_eq_some_iff.mp site.prefixAt).1
  have nextAt : after.blocks.val[site.current.val]? = some { site.prefixRow with instrs } := by
    rw [afterShape, emitShape]; simp only; rw [updated, allocShape]; simp [inside]
  have afterCur : after.cur = some site.current := by rw [afterShape, emitShape]; exact allocCur
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have kept : instrs.val <+: site.original.instrs.val := by
    obtain ⟨final, atFinal, _, body⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
    obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
    exact body
  obtain ⟨fields, selected, tupleRead, fieldAt⟩ := tupleGet_ran sourceAt ran
  have appendedEq : instrs.val = site.prefixRow.instrs.val ++
      [.TupleGet id value (UScalar.cast .U32 offset)] := appended
  have emittedRegs : emitted.regs = site.state.regs := by rw [emitShape, allocShape]
  have afterLay : after.lay = site.state.lay := by rw [afterShape, emitShape, allocShape]
  have afterStack : after.hstack = site.state.hstack := by rw [afterShape, emitShape, allocShape]
  have targetRead : (CoreToFullSsa.operand site.entry.params.val value).read t.frame.regs = some (.tuple fields) := by
    have agree := site.registers.1 r.val srcRange value binding
    simp only [CoreToFullSsa.operand, FullSsa.Operand.read]
    rw [← agree]
    simpa [FullBeam.Src.read] using tupleRead
  exact .data {
    external := external
    funIndex := funIndex
    projected := projected
    uniqueFunctionIds := unique
    fits := fits
    ins := ins
    operation := .tupleElement value (UScalar.cast .U32 offset) id
    bytecode := bytecode
    opcode := opcode
    after := after
    dispatch := dispatch
    stop := stop
    stopAt := stopAt
    within := within
    sourceOffset := offsetPc
    prelude := []
    emitted := ⟨allocated, emitted, .next emit (.done _), .next write (.done _)⟩
    allocatedRow := site.prefixRow
    allocatedActive := allocCur
    allocatedAt := allocAt
    priorBody := by simp
    nextPrefix := by
      rw [List.append_nil]
      simpa [LiftData.Instruction.emitted, appendedEq] using kept
    ready := t
    readOperands := .refl _
    readyPoint := by simp
    readyStack := rfl
    readyProcess := rfl
    sourceArgs := [.reg r.val]
    sourceWrites := [dst.beamSlot]
    sourceFetch := by
      simp only [LiftData.Instruction.source, cast_index small]
      exact sourceAt
    args := [.tuple fields]
    values := [selected]
    computed := .tupleElement (by rw [cast_index small]; exact fieldAt)
    readSource := by simp [tupleRead]
    readTarget := by
      simp only [LiftData.Instruction.inputs, List.map_cons, List.map_nil, List.mapM_cons,
        List.mapM_nil]
      rw [targetRead]; rfl
    inputStable := trivial
    sourceRegs := s.frame.regs.write dst.beamSlot selected
    putSource := rfl
    sized := LiftPrimDispatchSites.registers_sized_write site.registerWidth afterLay
      (by rw [written, List.length_set, emittedRegs])
    registers := LiftPrimDispatchSites.registers_write_fresh (value := selected) dstRange aliasFree afterLay
      (by rw [written, emittedRegs, show dst.liftSlot emitted = dst.liftSlot site.state by
        cases dst <;> simp [Register.liftSlot, emittedLay]])
      site.registerWidth (site.lifted.emitsIn_bindings site.emission) (by omega) site.registers
    handlers := LiftPrimDispatchSites.handlers_advance site.handlers afterStack }

/-- **A successful `consHead` / `consTail` source step reads a cons cell.** -/
theorem consElement_ran {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s s' : State World}
    {trace : Trace} {head : Bool} {src : FullBeam.Src} {dst : Nat}
    (sourceAt : source.fetch s.frame.point =
      some (.reference (.exec (if head then .consHead else .consTail) [src] [dst])))
    (ran : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ first rest, src.read s.frame.regs = some (.cons first rest) := by
  rw [LiftGuard.source_fetch_reference runtime source s sourceAt] at ran
  simp only [FullBeam.exec, List.mapM_cons, List.mapM_nil] at ran
  cases read : src.read s.frame.regs with
  | none => simp [read] at ran
  | some x =>
    simp only [read] at ran
    cases x with
    | cons first rest => exact ⟨first, rest, rfl⟩
    | _ => cases head <;> simp [Prim.eval] at ran

/-- **A placed `get_hd` / `get_tl Src Dst`** (X source and destination) is a local data step. -/
theorem cons_element_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t s' : State World}
    {trace : Trace} (site : FramePlacement core s.frame t.frame)
    {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {head : Bool} {r : U32} {dst : Register} {stop : Usize}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = (if head then 162#u16 else 163#u16))
    (operands : ins.args.val = [.XReg r, dst.operand])
    (sourceAt : source.fetch s.frame.point =
      some (.reference (.exec (if head then .consHead else .consTail) [.reg r.val] [dst.beamSlot])))
    (ran : LiftGuard.sourceStep runtime source s = .next trace s')
    (srcRange : r.val < site.state.lay.nx.val) (dstRange : dst.inRange site.state)
    (aliasFree : dst.unaliased site.state)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offsetPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (valuesFit : site.state.val_types.val.length < 2 ^ 32) :
    LocalStepSite runtime source program s t site := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨src, dstArg, readState, value, id, allocated, emitted, srcAt, dstAt, read, fresh, emit, write,
    rfl⟩ := LiftLiteral.cons_projection_parts (head := head) bytecode opcode dispatch
  have srcEq : src = .XReg r := by simpa [Slice.index_usize, operands] using srcAt.symm
  have dstEq : dstArg = dst.operand := by simpa [Slice.index_usize, operands] using dstAt.symm
  subst srcEq dstEq
  obtain ⟨rfl, binding⟩ := LiftF0Sites.read_x read
  obtain ⟨allocShape, _, idNum⟩ := LiftReadPrefix.new_val_shape fresh valuesFit
  obtain ⟨emitShape, blocks⟩ := LiftLiteral.emit_fields emit
  have allocCur : allocated.cur = some site.current := by rw [allocShape]; exact site.active
  have allocAt : allocated.blocks.val[site.current.val]? = some site.prefixRow := by
    rw [allocShape]; exact site.prefixAt
  rw [allocCur] at blocks
  obtain ⟨original, instrs, found, updated, appended⟩ := blocks
  rw [allocAt] at found
  obtain rfl := Option.some.inj found
  have sized : RegistersSized emitted := by
    obtain ⟨exact, small'⟩ := site.registerWidth
    rw [emitShape, allocShape]; exact ⟨exact, small'⟩
  have emittedLay : emitted.lay = site.state.lay := by rw [emitShape, allocShape]
  have dstRange' : dst.inRange emitted := by
    cases dst <;> simpa only [Register.inRange, emittedLay] using dstRange
  obtain ⟨afterShape, written⟩ := LiftF0Sites.write_register dstRange' sized write
  have inside := (List.getElem?_eq_some_iff.mp site.prefixAt).1
  have nextAt : after.blocks.val[site.current.val]? = some { site.prefixRow with instrs } := by
    rw [afterShape, emitShape]; simp only; rw [updated, allocShape]; simp [inside]
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have kept : instrs.val <+: site.original.instrs.val := by
    obtain ⟨final, atFinal, _, body⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
    obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
    exact body
  obtain ⟨first, rest, consRead⟩ := consElement_ran sourceAt ran
  have appendedEq : instrs.val = site.prefixRow.instrs.val ++
      [if head then .ConsHead id value else .ConsTail id value] := appended
  have emittedRegs : emitted.regs = site.state.regs := by rw [emitShape, allocShape]
  have afterLay : after.lay = site.state.lay := by rw [afterShape, emitShape, allocShape]
  have afterStack : after.hstack = site.state.hstack := by rw [afterShape, emitShape, allocShape]
  have targetRead : (CoreToFullSsa.operand site.entry.params.val value).read t.frame.regs = some (.cons first rest) := by
    have agree := site.registers.1 r.val srcRange value binding
    simp only [CoreToFullSsa.operand, FullSsa.Operand.read]
    rw [← agree]
    simpa [FullBeam.Src.read] using consRead
  exact .data {
    external := external
    funIndex := funIndex
    projected := projected
    uniqueFunctionIds := unique
    fits := fits
    ins := ins
    operation := .consElement head value id
    bytecode := bytecode
    opcode := opcode
    after := after
    dispatch := dispatch
    stop := stop
    stopAt := stopAt
    within := within
    sourceOffset := offsetPc
    prelude := []
    emitted := ⟨allocated, emitted, .next emit (.done _), .next write (.done _)⟩
    allocatedRow := site.prefixRow
    allocatedActive := allocCur
    allocatedAt := allocAt
    priorBody := by simp
    nextPrefix := by
      rw [List.append_nil]
      simpa [LiftData.Instruction.emitted, appendedEq] using kept
    ready := t
    readOperands := .refl _
    readyPoint := by simp
    readyStack := rfl
    readyProcess := rfl
    sourceArgs := [.reg r.val]
    sourceWrites := [dst.beamSlot]
    sourceFetch := sourceAt
    args := [.cons first rest]
    values := [if head then first else rest]
    computed := .consElement head first rest
    readSource := by simp [consRead]
    readTarget := by
      simp only [LiftData.Instruction.inputs, List.map_cons, List.map_nil, List.mapM_cons,
        List.mapM_nil]
      rw [targetRead]; rfl
    inputStable := trivial
    sourceRegs := s.frame.regs.write dst.beamSlot (if head then first else rest)
    putSource := rfl
    sized := LiftPrimDispatchSites.registers_sized_write site.registerWidth afterLay
      (by rw [written, List.length_set, emittedRegs])
    registers := LiftPrimDispatchSites.registers_write_fresh (value := if head then first else rest)
      dstRange aliasFree afterLay
      (by rw [written, emittedRegs, show dst.liftSlot emitted = dst.liftSlot site.state by
        cases dst <;> simp [Register.liftSlot, emittedLay]])
      site.registerWidth (site.lifted.emitsIn_bindings site.emission) (by omega) site.registers
    handlers := LiftPrimDispatchSites.handlers_advance site.handlers afterStack }

/-- **A successful `get_list` source step reads a cons cell.** -/
theorem splitCons_ran {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s s' : State World}
    {trace : Trace} {src : FullBeam.Src} {hd tl : Nat}
    (sourceAt : source.fetch s.frame.point = some (.data ⟨.splitCons, [src], [hd, tl]⟩))
    (ran : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ first rest, src.read s.frame.regs = some (.cons first rest) := by
  rw [LiftGuard.source_fetch_data runtime source s sourceAt] at ran
  simp only [LiftGuard.SourceData.step, List.mapM_cons, List.mapM_nil] at ran
  cases read : src.read s.frame.regs with
  | none => simp [read] at ran
  | some x =>
    cases x with
    | cons first rest => exact ⟨first, rest, rfl⟩
    | _ => simp [read, LiftGuard.SourceDataOp.eval] at ran

/-- **A placed `get_list Src Hd Tl`** (X source and destinations) is a local data step: two rows
(`ConsHead`, `ConsTail`), the head then the tail destination bound to their fresh ids. -/
theorem split_cons_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t s' : State World}
    {trace : Trace} (site : FramePlacement core s.frame t.frame)
    {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {r : U32} {hd tl : Register} {stop : Usize}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 65#u16)
    (operands : ins.args.val = [.XReg r, hd.operand, tl.operand])
    (sourceAt : source.fetch s.frame.point =
      some (.data ⟨.splitCons, [.reg r.val], [hd.beamSlot, tl.beamSlot]⟩))
    (ran : LiftGuard.sourceStep runtime source s = .next trace s')
    (srcRange : r.val < site.state.lay.nx.val)
    (hdRange : hd.inRange site.state) (hdAlias : hd.unaliased site.state)
    (tlRange : tl.inRange site.state) (tlAlias : tl.unaliased site.state)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offsetPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (valuesFit : site.state.val_types.val.length + 2 < 2 ^ 32) :
    LocalStepSite runtime source program s t site := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨src, hdArg, tlArg, readState, value, hId, tId, hAlloc, tAlloc, hEmit, tEmit, hWrite,
    srcAt, hdAt, tlAt, read, freshH, freshT, emitH, emitT, writeH, writeT, rfl⟩ :=
    LiftLiteral.get_list_parts bytecode opcode dispatch
  have srcEq : src = .XReg r := by simpa [Slice.index_usize, operands] using srcAt.symm
  have hdEq : hdArg = hd.operand := by simpa [Slice.index_usize, operands] using hdAt.symm
  have tlEq : tlArg = tl.operand := by simpa [Slice.index_usize, operands] using tlAt.symm
  subst srcEq hdEq tlEq
  obtain ⟨rfl, binding⟩ := LiftF0Sites.read_x read
  obtain ⟨hAllocShape, hTypes, hNum⟩ := LiftReadPrefix.new_val_shape freshH (by omega)
  have hLen : hAlloc.val_types.val.length = site.state.val_types.val.length + 1 := by
    rw [hTypes]; simp
  obtain ⟨tAllocShape, tTypes, tNum⟩ := LiftReadPrefix.new_val_shape freshT (by omega)
  obtain ⟨hEmitShape, blocksH⟩ := LiftLiteral.emit_fields emitH
  obtain ⟨tEmitShape, blocksT⟩ := LiftLiteral.emit_fields emitT
  have tAllocCur : tAlloc.cur = some site.current := by rw [tAllocShape, hAllocShape]; exact site.active
  have tAllocAt : tAlloc.blocks.val[site.current.val]? = some site.prefixRow := by
    rw [tAllocShape, hAllocShape]; exact site.prefixAt
  have hEmitCur : hEmit.cur = some site.current := by rw [hEmitShape]; exact tAllocCur
  rw [tAllocCur] at blocksH
  rw [hEmitCur] at blocksT
  obtain ⟨o1, i1, found1, upd1, app1⟩ := blocksH
  rw [tAllocAt] at found1
  obtain rfl := Option.some.inj found1
  have inside := (List.getElem?_eq_some_iff.mp site.prefixAt).1
  obtain ⟨o2, i2, found2, upd2, app2⟩ := blocksT
  rw [upd1, List.getElem?_set_self (by rw [tAllocShape, hAllocShape]; exact inside)] at found2
  obtain rfl := Option.some.inj found2
  -- lifter state facts
  have tEmitLay : tEmit.lay = site.state.lay := by
    rw [tEmitShape, hEmitShape, tAllocShape, hAllocShape]
  have tEmitRegs : tEmit.regs = site.state.regs := by
    rw [tEmitShape, hEmitShape, tAllocShape, hAllocShape]
  have tEmitStack : tEmit.hstack = site.state.hstack := by
    rw [tEmitShape, hEmitShape, tAllocShape, hAllocShape]
  have sizedT : RegistersSized tEmit := by
    obtain ⟨exact, small'⟩ := site.registerWidth
    exact ⟨by rw [tEmitRegs, tEmitLay]; exact exact, by rw [tEmitRegs]; exact small'⟩
  have hdRange' : hd.inRange tEmit := by
    cases hd <;> simpa only [Register.inRange, tEmitLay] using hdRange
  obtain ⟨hWriteShape, hWritten⟩ := LiftF0Sites.write_register hdRange' sizedT writeH
  have hWriteLay : hWrite.lay = site.state.lay := by rw [hWriteShape]; exact tEmitLay
  have sizedH : RegistersSized hWrite := by
    obtain ⟨exact, small'⟩ := sizedT
    exact ⟨by rw [hWritten, List.length_set, hWriteLay, ← tEmitLay]; exact exact,
      by rw [hWritten, List.length_set]; exact small'⟩
  have tlRange' : tl.inRange hWrite := by
    cases tl <;> simpa only [Register.inRange, hWriteLay] using tlRange
  obtain ⟨afterShape, tWritten⟩ := LiftF0Sites.write_register tlRange' sizedH writeT
  have afterLay : after.lay = site.state.lay := by rw [afterShape]; exact hWriteLay
  have afterStack : after.hstack = site.state.hstack := by rw [afterShape, hWriteShape]; exact tEmitStack
  have nextAt : after.blocks.val[site.current.val]? = some { { site.prefixRow with instrs := i1 } with instrs := i2 } := by
    rw [afterShape, hWriteShape, upd2, List.getElem?_set_self]
    rw [hEmitShape, upd1, List.length_set, tAllocShape, hAllocShape]; exact inside
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have kept : i2.val <+: site.original.instrs.val := by
    obtain ⟨final, atFinal, _, body⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
    obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
    exact body
  have appendedEq : i2.val = site.prefixRow.instrs.val ++ [.ConsHead hId value, .ConsTail tId value] := by
    rw [app2]; simp [app1]
  obtain ⟨first, rest, consRead⟩ := splitCons_ran sourceAt ran
  have targetRead : (CoreToFullSsa.operand site.entry.params.val value).read t.frame.regs =
      some (.cons first rest) := by
    have agree := site.registers.1 r.val srcRange value binding
    simp only [CoreToFullSsa.operand, FullSsa.Operand.read]
    rw [← agree]
    simpa [FullBeam.Src.read] using consRead
  have valueBelow := site.lifted.emitsIn_bindings site.emission _ _ binding
  -- the two register writes
  have agreeH := LiftPrimDispatchSites.registers_write_fresh (value := first) hdRange hdAlias hWriteLay
    (by rw [hWritten, tEmitRegs, show hd.liftSlot tEmit = hd.liftSlot site.state by
      cases hd <;> simp [Register.liftSlot, tEmitLay]])
    site.registerWidth (site.lifted.emitsIn_bindings site.emission) (by omega) site.registers
  let mid : FnLift := { hWrite with val_types := hAlloc.val_types }
  have midBelow : LiftReadPrefix.RegistersBelow mid :=
    LiftPrimDispatchSites.registers_below_write (site.lifted.emitsIn_bindings site.emission)
      (slot := hd.liftSlot site.state) (id := hId)
      (by show hWrite.regs.val = _; rw [hWritten, tEmitRegs, show hd.liftSlot tEmit = hd.liftSlot site.state by
        cases hd <;> simp [Register.liftSlot, tEmitLay]])
      (by show _ ≤ hAlloc.val_types.val.length; omega)
      (by show hId.val < hAlloc.val_types.val.length; omega)
  have agreeT := LiftPrimDispatchSites.registers_write_fresh (state := mid) (dst := tl) (id := tId) (value := rest)
    (by cases tl <;> simpa only [Register.inRange, mid, hWriteLay] using tlRange)
    (by cases tl <;> simpa only [Register.unaliased, mid, hWriteLay] using tlAlias)
    (by show after.lay = hWrite.lay; rw [afterShape])
    (by show after.regs.val = hWrite.regs.val.set _ _; rw [tWritten]; rfl)
    sizedH midBelow (by show hAlloc.val_types.val.length ≤ tId.val; omega)
    (agreeH.transport (b := mid) rfl rfl)
  exact .data {
    external := external
    funIndex := funIndex
    projected := projected
    uniqueFunctionIds := unique
    fits := fits
    ins := ins
    operation := .splitCons value hId tId
    bytecode := bytecode
    opcode := opcode
    after := after
    dispatch := dispatch
    stop := stop
    stopAt := stopAt
    within := within
    sourceOffset := offsetPc
    prelude := []
    emitted := ⟨tAlloc, tEmit, .next emitH (.next emitT (.done _)), .next writeH (.next writeT (.done _))⟩
    allocatedRow := site.prefixRow
    allocatedActive := tAllocCur
    allocatedAt := tAllocAt
    priorBody := by simp
    nextPrefix := by
      rw [List.append_nil]
      simpa [LiftData.Instruction.emitted, appendedEq] using kept
    ready := t
    readOperands := .refl _
    readyPoint := by simp
    readyStack := rfl
    readyProcess := rfl
    sourceArgs := [.reg r.val]
    sourceWrites := [hd.beamSlot, tl.beamSlot]
    sourceFetch := sourceAt
    args := [.cons first rest]
    values := [first, rest]
    computed := .splitCons first rest
    readSource := by simp [consRead]
    readTarget := by
      simp only [LiftData.Instruction.inputs, List.map_cons, List.map_nil, List.mapM_cons,
        List.mapM_nil]
      rw [targetRead]; rfl
    inputStable := by
      intro same
      have equal : hId.val = value.val :=
        congrArg (fun x : ssa.ValId => x.val) (CoreToFullSsa.slot_injective _ same)
      omega
    sourceRegs := (s.frame.regs.write hd.beamSlot first).write tl.beamSlot rest
    putSource := rfl
    sized := LiftPrimDispatchSites.registers_sized_write site.registerWidth afterLay
      (by rw [tWritten, List.length_set, hWritten, List.length_set, tEmitRegs])
    registers := agreeT
    handlers := LiftPrimDispatchSites.handlers_advance
      (targetRegs := (t.frame.regs.write (CoreToFullSsa.slot site.entry.params.val hId) first).write
        (CoreToFullSsa.slot site.entry.params.val tId) rest) site.handlers afterStack }

/-- **A placed `put_list Hd Tl Dst`** with X register operands and an X destination is a local
data step: one `MakeCons` row, the destination bound to its fresh id. -/
theorem make_cons_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t s' : State World}
    {trace : Trace} (site : FramePlacement core s.frame t.frame)
    {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {a b : U32} {dst : Register} {stop : Usize}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 69#u16)
    (operands : ins.args.val = [.XReg a, .XReg b, dst.operand])
    (sourceAt : source.fetch s.frame.point =
      some (.data ⟨.makeCons, [.reg a.val, .reg b.val], [dst.beamSlot]⟩))
    (aRange : a.val < site.state.lay.nx.val) (bRange : b.val < site.state.lay.nx.val)
    (aRead : ∃ x, s.frame.regs a.val = some x) (bRead : ∃ x, s.frame.regs b.val = some x)
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offsetPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (valuesFit : site.state.val_types.val.length < 2 ^ 32) :
    LocalStepSite runtime source program s t site := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨headArg, tailArg, dstArg, first, second, headId, tailId, id, allocated, emitted, headAt, tailAt,
    dstAt, headRead, tailRead, fresh, emit, write, rfl⟩ := LiftLiteral.cons_lift_parts bytecode opcode dispatch
  have headEq : headArg = .XReg a := by simpa [Slice.index_usize, operands] using headAt.symm
  have tailEq : tailArg = .XReg b := by simpa [Slice.index_usize, operands] using tailAt.symm
  have dstEq : dstArg = dst.operand := by simpa [Slice.index_usize, operands] using dstAt.symm
  subst headEq tailEq dstEq
  obtain ⟨rfl, headBinding⟩ := LiftF0Sites.read_x headRead
  obtain ⟨rfl, tailBinding⟩ := LiftF0Sites.read_x tailRead
  obtain ⟨allocShape, _, idNum⟩ := LiftReadPrefix.new_val_shape fresh valuesFit
  obtain ⟨emitShape, blocks⟩ := LiftLiteral.emit_fields emit
  have allocCur : allocated.cur = some site.current := by rw [allocShape]; exact site.active
  have allocAt : allocated.blocks.val[site.current.val]? = some site.prefixRow := by
    rw [allocShape]; exact site.prefixAt
  rw [allocCur] at blocks
  obtain ⟨original, instrs, found, updated, appended⟩ := blocks
  rw [allocAt] at found
  obtain rfl := Option.some.inj found
  have emittedLay : emitted.lay = site.state.lay := by rw [emitShape, allocShape]
  have sized : RegistersSized emitted := by
    obtain ⟨exact, small'⟩ := site.registerWidth
    rw [emitShape, allocShape]; exact ⟨exact, small'⟩
  have dstRange' : dst.inRange emitted := by
    cases dst <;> simpa only [Register.inRange, emittedLay] using dstRange
  obtain ⟨afterShape, written⟩ := LiftF0Sites.write_register dstRange' sized write
  have inside := (List.getElem?_eq_some_iff.mp site.prefixAt).1
  have nextAt : after.blocks.val[site.current.val]? = some { site.prefixRow with instrs } := by
    rw [afterShape, emitShape]; simp only; rw [updated, allocShape]; simp [inside]
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have kept : instrs.val <+: site.original.instrs.val := by
    obtain ⟨final, atFinal, _, body⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
    obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
    exact body
  have appendedEq : instrs.val = site.prefixRow.instrs.val ++ [.MakeCons id headId tailId] := appended
  have emittedRegs : emitted.regs = site.state.regs := by rw [emitShape, allocShape]
  have afterLay : after.lay = site.state.lay := by rw [afterShape, emitShape, allocShape]
  have afterStack : after.hstack = site.state.hstack := by rw [afterShape, emitShape, allocShape]
  obtain ⟨hx, hxRead⟩ := aRead
  obtain ⟨tx, txRead⟩ := bRead
  have headTarget : (CoreToFullSsa.operand site.entry.params.val headId).read t.frame.regs = some hx := by
    have agree := site.registers.1 a.val aRange headId headBinding
    simp only [CoreToFullSsa.operand, FullSsa.Operand.read]
    rw [← agree]; exact hxRead
  have tailTarget : (CoreToFullSsa.operand site.entry.params.val tailId).read t.frame.regs = some tx := by
    have agree := site.registers.1 b.val bRange tailId tailBinding
    simp only [CoreToFullSsa.operand, FullSsa.Operand.read]
    rw [← agree]; exact txRead
  exact .data {
    external := external
    funIndex := funIndex
    projected := projected
    uniqueFunctionIds := unique
    fits := fits
    ins := ins
    operation := .cons headId tailId id
    bytecode := bytecode
    opcode := opcode
    after := after
    dispatch := dispatch
    stop := stop
    stopAt := stopAt
    within := within
    sourceOffset := offsetPc
    prelude := []
    emitted := ⟨allocated, emitted, .next emit (.done _), .next write (.done _)⟩
    allocatedRow := site.prefixRow
    allocatedActive := allocCur
    allocatedAt := allocAt
    priorBody := by simp
    nextPrefix := by
      rw [List.append_nil]
      simpa [LiftData.Instruction.emitted, appendedEq] using kept
    ready := t
    readOperands := .refl _
    readyPoint := by simp
    readyStack := rfl
    readyProcess := rfl
    sourceArgs := [.reg a.val, .reg b.val]
    sourceWrites := [dst.beamSlot]
    sourceFetch := sourceAt
    args := [hx, tx]
    values := [.cons hx tx]
    computed := .cons hx tx
    readSource := by simp [FullBeam.Src.read, hxRead, txRead]
    readTarget := by
      simp only [LiftData.Instruction.inputs, List.map_cons, List.map_nil, List.mapM_cons,
        List.mapM_nil]
      rw [headTarget, tailTarget]; rfl
    inputStable := trivial
    sourceRegs := s.frame.regs.write dst.beamSlot (.cons hx tx)
    putSource := rfl
    sized := LiftPrimDispatchSites.registers_sized_write site.registerWidth afterLay
      (by rw [written, List.length_set, emittedRegs])
    registers := LiftPrimDispatchSites.registers_write_fresh (value := .cons hx tx) dstRange aliasFree afterLay
      (by rw [written, emittedRegs, show dst.liftSlot emitted = dst.liftSlot site.state by
        cases dst <;> simp [Register.liftSlot, emittedLay]])
      site.registerWidth (site.lifted.emitsIn_bindings site.emission) (by omega) site.registers
    handlers := LiftPrimDispatchSites.handlers_advance
      (targetRegs := t.frame.regs.write (CoreToFullSsa.slot site.entry.params.val id) (.cons hx tx))
      site.handlers afterStack }

/-- **A successful `put_list` source step reads both operands.** -/
theorem makeCons_ran {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s s' : State World}
    {trace : Trace} {hsrc tsrc : FullBeam.Src} {dst : Nat}
    (sourceAt : source.fetch s.frame.point = some (.data ⟨.makeCons, [hsrc, tsrc], [dst]⟩))
    (ran : LiftGuard.sourceStep runtime source s = .next trace s') :
    (∃ hx, hsrc.read s.frame.regs = some hx) ∧ ∃ tx, tsrc.read s.frame.regs = some tx := by
  rw [LiftGuard.source_fetch_data runtime source s sourceAt] at ran
  simp only [LiftGuard.SourceData.step, List.mapM_cons, List.mapM_nil] at ran
  cases h : hsrc.read s.frame.regs with
  | none => simp [h] at ran
  | some hx =>
    cases t : tsrc.read s.frame.regs with
    | none => simp [h, t] at ran
    | some tx => exact ⟨⟨hx, rfl⟩, ⟨tx, rfl⟩⟩

/-- **A placed `put_list Hd Tl Dst`** with any readable operands (registers or immediates, read by
`read_step`: an immediate first runs as a silent constant `move`) and an X destination. -/
theorem make_cons_read_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t s' : State World}
    {trace : Trace} (site : FramePlacement core s.frame t.frame)
    {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {ins : beam.BeamInstr} {headArg tailArg : beam.BeamArg} {hsrc tsrc : FullBeam.Src}
    {dst : Register} {stop : Usize}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 69#u16)
    (operands : ins.args.val = [headArg, tailArg, dst.operand])
    (decodedH : site.context.src headArg = some hsrc) (decodedT : site.context.src tailArg = some tsrc)
    (sourceAt : source.fetch s.frame.point = some (.data ⟨.makeCons, [hsrc, tsrc], [dst.beamSlot]⟩))
    (ran : LiftGuard.sourceStep runtime source s = .next trace s')
    (rangeH : LiftReadPrefix.ArgInRange site.state headArg)
    (rangeT : LiftReadPrefix.ArgInRange site.state tailArg)
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offsetPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    LocalStepSite runtime source program s t site := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨headArg', tailArg', dstArg, first, second, headId, tailId, id, allocated, emitted, headAt, tailAt,
    dstAt, headRead, tailRead, fresh, emit, write, rfl⟩ := LiftLiteral.cons_lift_parts bytecode opcode dispatch
  have headEq : headArg' = headArg := by simpa [Slice.index_usize, operands] using headAt.symm
  have tailEq : tailArg' = tailArg := by simpa [Slice.index_usize, operands] using tailAt.symm
  have dstEq : dstArg = dst.operand := by simpa [Slice.index_usize, operands] using dstAt.symm
  subst headArg' tailArg' dstArg
  obtain ⟨⟨hx, hRead⟩, ⟨tx, tRead⟩⟩ := makeCons_ran sourceAt ran
  -- the reads' compiler states
  have m1 := LiftReadPrefix.read_mono headRead site.active
  have active1 : first.cur = some site.current := by rw [m1.fields.2.2.1]; exact site.active
  have m2 := LiftReadPrefix.read_mono tailRead active1
  obtain ⟨row1, row1At, pre01⟩ := m1.row _ site.prefixAt
  obtain ⟨row2, row2At, pre12⟩ := m2.row _ row1At
  have kept := LiftHopGeneric.dispatch_kept site.lifted site.emission site.active stopAt within dispatch
  have allocShape := LiftRegisters.value_allocation_shape fresh
  have aLen := (new_value_id fresh).1
  obtain ⟨emitShape, blocks⟩ := LiftLiteral.emit_fields emit
  have secondLay : second.lay = site.state.lay := m2.fields.2.1.trans m1.fields.2.1
  have secondRegs : second.regs = site.state.regs := m2.fields.1.trans m1.fields.1
  have secondStack : second.hstack = site.state.hstack := m2.fields.2.2.2.2.1.trans m1.fields.2.2.2.2.1
  have emittedLay : emitted.lay = site.state.lay := by rw [emitShape, allocShape]; exact secondLay
  have emittedRegs : emitted.regs = site.state.regs := by rw [emitShape, allocShape]; exact secondRegs
  have sized : RegistersSized emitted := by
    obtain ⟨exact, small'⟩ := site.registerWidth
    exact ⟨by rw [emittedRegs, emittedLay]; exact exact, by rw [emittedRegs]; exact small'⟩
  have dstRange' : dst.inRange emitted := by
    cases dst <;> simpa only [Register.inRange, emittedLay] using dstRange
  obtain ⟨afterShape, written⟩ := LiftF0Sites.write_register dstRange' sized write
  have afterTypes : after.val_types = allocated.val_types := by rw [afterShape, emitShape]
  have afterLits : after.new_lits = second.new_lits := by rw [afterShape, emitShape, allocShape]
  have fnFit := site.lifted.values_fit kept.1
  rw [afterTypes, aLen] at fnFit
  obtain ⟨-, -, idNum⟩ := LiftReadPrefix.new_val_shape fresh (by omega)
  have allocCur : allocated.cur = some site.current := by
    rw [allocShape, m2.fields.2.2.1]; exact active1
  have allocAt : allocated.blocks.val[site.current.val]? = some row2 := by rw [allocShape]; exact row2At
  rw [allocCur] at blocks
  obtain ⟨original, instrs, found, updated, appended⟩ := blocks
  rw [allocAt] at found
  obtain rfl := Option.some.inj found
  have inside := (List.getElem?_eq_some_iff.mp row2At).1
  have nextAt : after.blocks.val[site.current.val]? = some { row2 with instrs } := by
    rw [afterShape, emitShape]; simp only; rw [updated, allocShape]; simp [inside]
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have keptRow : instrs.val <+: site.original.instrs.val := by
    obtain ⟨final, atFinal, _, body⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
    obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
    exact body
  have appendedEq : instrs.val = row2.instrs.val ++ [.MakeCons id headId tailId] := appended
  have later2 : row2.instrs.val <+: site.original.instrs.val :=
    (List.prefix_append _ _).trans (appendedEq ▸ keptRow)
  have later1 : row1.instrs.val <+: site.original.instrs.val := pre12.trans later2
  -- types and literals of the read states
  have types2 : second.val_types.val <+: site.fn.val_types.val := by
    have : allocated.val_types.val = second.val_types.val ++ [.Term] :=
      (LiftReadPrefix.new_val_shape fresh (by omega)).2.1
    exact (List.prefix_append _ _).trans (this ▸ afterTypes ▸ kept.1)
  have types1 : first.val_types.val <+: site.fn.val_types.val := m2.types.trans types2
  have lits2 : second.new_lits.val <+: site.lifted.emitted.new_lits.val := afterLits ▸ kept.2
  have lits1 : first.new_lits.val <+: site.lifted.emitted.new_lits.val := m2.lits.trans lits2
  have fit0 : site.state.val_types.val.length < 2 ^ 32 :=
    site.lifted.values_fit (m1.types.trans types1)
  have fit1 : first.val_types.val.length < 2 ^ 32 := site.lifted.values_fit types1
  -- the two reads on the target
  obtain ⟨u1, p1, done1, read1, grows1⟩ := LiftReadPrefix.read_step site projected unique fits
    (LiftReadPrefix.ReadDone.start site) headRead decodedH hRead rangeH linked lits1 row1At later1
    (LiftMixed.types_kept_of_prefix types1) site.lifted.fits.2 fit0
  have rangeT' : LiftReadPrefix.ArgInRange first tailArg := by
    cases tailArg <;> simp only [LiftReadPrefix.ArgInRange, m1.fields.2.1] at rangeT ⊢ <;> exact rangeT
  obtain ⟨u2, p2, done2, read2, grows2⟩ := LiftReadPrefix.read_step site projected unique fits
    done1 tailRead decodedT tRead rangeT' linked lits2 row2At later2
    (LiftMixed.types_kept_of_prefix types2) site.lifted.fits.2 fit1
  have headStill : (CoreToFullSsa.operand site.entry.params.val headId).read u2.frame.regs = some hx := by
    simp only [CoreToFullSsa.operand, FullSsa.Operand.read] at read1 ⊢
    rw [grows2.kept headId grows1.named]; exact read1
  obtain ⟨prelude, hpre⟩ := pre01.trans pre12
  have p12 := p1.append p2
  have afterLay : after.lay = site.state.lay := by rw [afterShape]; exact emittedLay
  have afterStack : after.hstack = site.state.hstack := by
    rw [afterShape, emitShape, allocShape]; exact secondStack
  have handlersReady : FrameHandlersAgree site.context site.state s.frame u2.frame := by
    obtain ⟨h1, h2, h3⟩ := site.handlers
    refine ⟨h1, by rw [done2.handlersTarget.1]; exact h2, ?_⟩
    rw [h3]; simp only [caughtPayload, done2.handlersTarget.2]
  have agreeU2 : RegistersAgree site.state site.entry.params.val s.frame.regs u2.frame.regs := by
    exact done2.registers.transport (by rw [secondRegs]) secondLay.symm
  exact .data {
    external := external
    funIndex := funIndex
    projected := projected
    uniqueFunctionIds := unique
    fits := fits
    ins := ins
    operation := .cons headId tailId id
    bytecode := bytecode
    opcode := opcode
    after := after
    dispatch := dispatch
    stop := stop
    stopAt := stopAt
    within := within
    sourceOffset := offsetPc
    prelude := prelude
    emitted := ⟨allocated, emitted, .next emit (.done _), .next write (.done _)⟩
    allocatedRow := row2
    allocatedActive := allocCur
    allocatedAt := allocAt
    priorBody := hpre.symm
    nextPrefix := by
      rw [hpre]
      simpa [LiftData.Instruction.emitted, appendedEq] using keptRow
    ready := u2
    readOperands := p12.steps
    readyPoint := by
      rw [done2.point]
      congr 2
      rw [← hpre]; simp
    readyStack := p12.stack
    readyProcess := p12.process
    sourceArgs := [hsrc, tsrc]
    sourceWrites := [dst.beamSlot]
    sourceFetch := sourceAt
    args := [hx, tx]
    values := [.cons hx tx]
    computed := .cons hx tx
    readSource := by simp [hRead, tRead]
    readTarget := by
      simp only [LiftData.Instruction.inputs, List.map_cons, List.map_nil, List.mapM_cons,
        List.mapM_nil]
      rw [headStill, read2]; rfl
    inputStable := trivial
    sourceRegs := s.frame.regs.write dst.beamSlot (.cons hx tx)
    putSource := rfl
    sized := LiftPrimDispatchSites.registers_sized_write site.registerWidth afterLay
      (by rw [written, List.length_set, emittedRegs])
    registers := LiftPrimDispatchSites.registers_write_fresh (value := .cons hx tx) dstRange aliasFree afterLay
      (by rw [written, emittedRegs, show dst.liftSlot emitted = dst.liftSlot site.state by
        cases dst <;> simp [Register.liftSlot, emittedLay]])
      site.registerWidth (site.lifted.emitsIn_bindings site.emission)
      (by have := m1.types.length_le; have := m2.types.length_le; omega) agreeU2
    handlers := LiftPrimDispatchSites.handlers_advance
      (targetRegs := u2.frame.regs.write (CoreToFullSsa.slot site.entry.params.val id) (.cons hx tx))
      handlersReady afterStack }

end BeamcProofs.Top.LiftB0Tuples
