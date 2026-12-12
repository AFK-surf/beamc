import BeamcProofs.Sim.BeamToSsa.LiftRelocBitstring
import BeamcProofs.Opt.Extracted.LiftControl

/-! What the lifter emits for a single-piece binary instruction (G4 `binary`, C3).

`LiftLiteral.bitstring_dispatch_parts` turns a successful `lift_instr` on a bitstring opcode into
the structured body `bitstringBody`. This file opens each body into its operand reads, the one
primitive (`prim1` with a register write, `prim0`, or a guard test) and the writes, in the form a
site proof consumes. -/

set_option maxHeartbeats 400000

namespace BeamcProofs.Sim.BeamToSsa.LiftBinaryEmission

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa.LiftLiteral

/-- `prim1`: a fresh id, then one emitted primitive row. -/
theorem prim1_parts {state after : FnLift} {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {ty : ssa.ValType} {edge : Option ssa.BlockId} {dst : ssa.ValId}
    (run : FnLift.prim1 state op args ty edge = ok (dst, after)) :
    ∃ allocated dsts, FnLift.new_val state ty = ok (dst, allocated) ∧ dsts.val = [dst] ∧
      FnLift.emit allocated (.Prim dsts op args edge) = ok after := by
  unfold FnLift.prim1 at run
  obtain ⟨⟨id, allocated⟩, allocate, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨instr, built, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨emitted, emit, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨dsts, rfl, single⟩ := BeamcProofs.Opt.Extracted.LiftControl.result_primitive_spec built
  exact ⟨allocated, dsts, allocate, single, emit⟩

/-- `primitiveWrite`: `prim1` then the write of its id to the destination operand. -/
theorem primitive_write_parts {state after : FnLift} {input : LiftInput}
    {operands : Slice beam.BeamArg} {destination index : Usize} {op : ssa.PrimOp}
    {args : alloc.vec.Vec ssa.ValId} {edge : Option ssa.BlockId}
    (run : primitiveWrite state input operands destination op args edge index = ok (.Ok (), after)) :
    ∃ dst emitted dest, FnLift.prim1 state op args .Term edge = ok (dst, emitted) ∧
      Slice.index_usize operands destination = ok dest ∧
      FnLift.write emitted input dest dst index = ok (.Ok (), after) := by
  unfold primitiveWrite at run
  obtain ⟨⟨dst, emitted⟩, prim, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold writeResult at run
  obtain ⟨dest, destAt, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold writeOperand at run
  obtain ⟨⟨⟩, written, write, done⟩ := lift_continue_success run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  exact ⟨dst, emitted, dest, prim, destAt, write⟩

/-- `bs_get_position` (167) / `bs_get_tail` (165): read the context operand, then one `prim1`
without a failure edge, written to operand 1. -/
theorem get_position_parts {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {tail : Bool} {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = bitstringOpcode (.getPosition tail))
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ ctxArg ctx readState,
      Slice.index_usize ins.args.deref 0#usize = ok ctxArg ∧
      FnLift.read state input ctxArg index = ok (.Ok ctx, readState) ∧
      primitiveWrite readState input ins.args.deref 1#usize
        (if tail then ssa.PrimOp.BsGetTail else .BsGetPosition) (oneValue ctx) none index =
        ok (.Ok (), after) := by
  obtain ⟨body, width⟩ := bitstring_dispatch_parts found opcode run
  refine ⟨width, ?_⟩
  simp only [bitstringBody, getBitPosition] at body
  obtain ⟨ctx, readState, read, rest⟩ := lift_continue_success body
  unfold readBitOperand at read
  obtain ⟨ctxArg, ctxAt, read⟩ := (bind_eq_ok _ _ _).mp read
  exact ⟨ctxArg, ctx, readState, ctxAt, read, rest⟩

/-- `bs_set_position` (168): read the context and the position, then one `prim0` without a
failure edge. -/
theorem set_position_parts {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = bitstringOpcode .setPosition)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ ctxArg posArg ctx pos ctxState readState,
      Slice.index_usize ins.args.deref 0#usize = ok ctxArg ∧
      Slice.index_usize ins.args.deref 1#usize = ok posArg ∧
      FnLift.read state input ctxArg index = ok (.Ok ctx, ctxState) ∧
      FnLift.read ctxState input posArg index = ok (.Ok pos, readState) ∧
      FnLift.prim0 readState .BsSetPosition (twoValues ctx pos) none = ok after := by
  obtain ⟨body, width⟩ := bitstring_dispatch_parts found opcode run
  refine ⟨width, ?_⟩
  simp only [bitstringBody, setBitPosition] at body
  obtain ⟨ctx, ctxState, readCtx, body⟩ := lift_continue_success body
  obtain ⟨pos, readState, readPos, body⟩ := lift_continue_success body
  unfold readBitOperand at readCtx readPos
  obtain ⟨ctxArg, ctxAt, readCtx⟩ := (bind_eq_ok _ _ _).mp readCtx
  obtain ⟨posArg, posAt, readPos⟩ := (bind_eq_ok _ _ _).mp readPos
  simp only [emitBitPrimitive] at body
  obtain ⟨emitted, prim, done⟩ := (bind_eq_ok _ _ _).mp body
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  exact ⟨ctxArg, posArg, ctx, pos, ctxState, readState, ctxAt, posAt, readCtx, readPos, prim⟩

/-- `bs_test_tail2` (121) / `bs_test_unit` (131): read the context, decode the count, then the
guard test that branches to the fail label. -/
theorem test_size_parts {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {unit : Bool} {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = bitstringOpcode (.testSize unit))
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ ctxArg ctx readState countArg count,
      Slice.index_usize ins.args.deref 1#usize = ok ctxArg ∧
      FnLift.read state input ctxArg index = ok (.Ok ctx, readState) ∧
      Slice.index_usize ins.args.deref 2#usize = ok countArg ∧
      BeamcCore.Lift.ssa.lift.uval countArg = ok count ∧
      finishGuard readState input ins.args.deref index
        (if unit then ssa.PrimOp.BsTestUnit (UScalar.cast .U32 count) else .BsTestTail count)
        (oneValue ctx) = ok (.Ok (), after) := by
  obtain ⟨body, width⟩ := bitstring_dispatch_parts found opcode run
  refine ⟨width, ?_⟩
  simp only [bitstringBody, testBitSize] at body
  obtain ⟨ctx, readState, read, body⟩ := lift_continue_success body
  unfold readBitOperand at read
  obtain ⟨ctxArg, ctxAt, read⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨countArg, countAt, body⟩ := (bind_eq_ok _ _ _).mp body
  obtain ⟨count, decoded, body⟩ := (bind_eq_ok _ _ _).mp body
  exact ⟨ctxArg, ctx, readState, countArg, count, ctxAt, read, countAt, decoded, body⟩

/-- The tail of a field read or skip (`bitFieldEnd`): the failure edge, the unit and flag words,
then one primitive (`prim1` + write when there is a destination, `prim0` otherwise). -/
theorem bit_field_end_parts {state after : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg}
    {kind : ssa.BsKind} {unitArg : Option Usize} {flagArg : Usize} {dest : Option Usize}
    {sizeArg : Option beam.BeamArg} {args : alloc.vec.Vec ssa.ValId} {index : Usize}
    (run : bitFieldEnd state input operands kind unitArg flagArg dest sizeArg args index = ok (.Ok (), after)) :
    ∃ failure edge ready unit flagOperand flags full,
      Slice.index_usize operands 0#usize = ok failure ∧
      FnLift.fail_edge state input failure index = ok (.Ok edge, ready) ∧
      Slice.index_usize operands flagArg = ok flagOperand ∧
      FnLift.bs_flags ready input flagOperand = ok flags ∧
      (unitArg = none → unit = 0#u32) ∧
      (∀ slot, unitArg = some slot → ∃ arg raw, Slice.index_usize operands slot = ok arg ∧
        BeamcCore.Lift.ssa.lift.uval arg = ok raw ∧ unit = UScalar.cast .U32 raw) ∧
      (sizeArg = none → full = flags) ∧
      (∀ arg, sizeArg = some arg → ∃ sizeFlag, FnLift.bs_default_size_flag ready input arg = ok sizeFlag ∧
        full = (flags ||| sizeFlag)) ∧
      emitBitPrimitive ready input operands dest
        (if dest.isSome then ssa.PrimOp.BsGet kind unit full else .BsSkip kind unit full) args edge index =
        ok (.Ok (), after) := by
  unfold bitFieldEnd at run
  obtain ⟨failure, failureAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨edge, ready, failed, run⟩ := lift_continue_success run
  obtain ⟨unit, unitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨flagOperand, flagAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨flags, flagsRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨full, fullRun, run⟩ := (bind_eq_ok _ _ _).mp run
  refine ⟨failure, edge, ready, unit, flagOperand, flags, full, failureAt, failed, flagAt, flagsRun,
    ?_, ?_, ?_, ?_, run⟩
  · rintro rfl
    exact (Result.ok_injective unitRun).symm
  · rintro slot rfl
    obtain ⟨arg, argAt, unitRun⟩ := (bind_eq_ok _ _ _).mp unitRun
    obtain ⟨raw, decoded, unitRun⟩ := (bind_eq_ok _ _ _).mp unitRun
    exact ⟨arg, raw, argAt, decoded, (Result.ok_injective unitRun).symm⟩
  · rintro rfl
    exact (Result.ok_injective fullRun).symm
  · rintro arg rfl
    obtain ⟨sizeFlag, sizeRun, fullRun⟩ := (bind_eq_ok _ _ _).mp fullRun
    exact ⟨sizeFlag, sizeRun, (Result.ok_injective fullRun).symm⟩

/-- `bs_get_utf8/16/32` (138/140/142) and `bs_skip_utf*` (139/141/143): read the context, then
`bitFieldEnd` with no unit and no size operand. -/
theorem utf_parts {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {get : Bool} {kind : UtfBitKind} {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = bitstringOpcode (.utf get kind))
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ ctxArg ctx readState,
      Slice.index_usize ins.args.deref 1#usize = ok ctxArg ∧
      FnLift.read state input ctxArg index = ok (.Ok ctx, readState) ∧
      bitFieldEnd readState input ins.args.deref (utfBsKind kind) none 3#usize
        (if get then some 4#usize else none) none (oneValue ctx) index = ok (.Ok (), after) := by
  obtain ⟨body, width⟩ := bitstring_dispatch_parts found opcode run
  refine ⟨width, ?_⟩
  simp only [bitstringBody, utfBitField] at body
  obtain ⟨ctx, readState, read, body⟩ := lift_continue_success body
  unfold readBitOperand at read
  obtain ⟨ctxArg, ctxAt, read⟩ := (bind_eq_ok _ _ _).mp read
  exact ⟨ctxArg, ctx, readState, ctxAt, read, body⟩

/-- `fixedBitField` (integer / float reads, integer skip): read the context and the size, then
`bitFieldEnd` with the unit, flag and size operands at their fixed positions. -/
theorem fixed_field_parts {state after : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg}
    {kind : ssa.BsKind} {get : Bool} {index : Usize}
    (run : fixedBitField state input operands kind get index = ok (.Ok (), after)) :
    ∃ ctxArg ctx ctxState sizeArg size readState,
      Slice.index_usize operands 1#usize = ok ctxArg ∧
      FnLift.read state input ctxArg index = ok (.Ok ctx, ctxState) ∧
      Slice.index_usize operands (if get then 3#usize else 2#usize) = ok sizeArg ∧
      FnLift.read ctxState input sizeArg index = ok (.Ok size, readState) ∧
      bitFieldEnd readState input operands kind (some (if get then 4#usize else 3#usize))
        (if get then 5#usize else 4#usize) (if get then some 6#usize else none) (some sizeArg)
        (twoValues ctx size) index = ok (.Ok (), after) := by
  unfold fixedBitField at run
  obtain ⟨ctx, ctxState, readCtx, run⟩ := lift_continue_success run
  unfold readBitOperand at readCtx
  obtain ⟨ctxArg, ctxAt, readCtx⟩ := (bind_eq_ok _ _ _).mp readCtx
  obtain ⟨sizeArg, sizeAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨size, readState, readSize, run⟩ := lift_continue_success run
  exact ⟨ctxArg, ctx, ctxState, sizeArg, size, readState, ctxAt, readCtx, sizeAt, readSize, run⟩

/-- `bs_match_string` (132): read the context, decode the bit count and the string offset, take
the bytes from the module's string table, then the guard test. -/
theorem match_string_parts {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = bitstringOpcode .matchString)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ ctxArg ctx readState bitsArg bits offsetArg off nbytes,
      Slice.index_usize ins.args.deref 1#usize = ok ctxArg ∧
      FnLift.read state input ctxArg index = ok (.Ok ctx, readState) ∧
      Slice.index_usize ins.args.deref 2#usize = ok bitsArg ∧
      BeamcCore.Lift.ssa.lift.uval bitsArg = ok bits ∧
      Slice.index_usize ins.args.deref 3#usize = ok offsetArg ∧
      BeamcCore.Lift.ssa.lift.uval offsetArg = ok off ∧
      core.num.U64.div_ceil bits 8#u64 = ok nbytes ∧
      testStringBytes readState input ins.args.deref ctx bits (UScalar.cast .Usize off)
        (UScalar.cast .Usize nbytes) index = ok (.Ok (), after) := by
  obtain ⟨body, width⟩ := bitstring_dispatch_parts found opcode run
  refine ⟨width, ?_⟩
  simp only [bitstringBody, testBitString] at body
  obtain ⟨ctx, readState, read, body⟩ := lift_continue_success body
  unfold readBitOperand at read
  obtain ⟨ctxArg, ctxAt, read⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨bitsArg, bitsAt, body⟩ := (bind_eq_ok _ _ _).mp body
  obtain ⟨bits, bitsRun, body⟩ := (bind_eq_ok _ _ _).mp body
  obtain ⟨offsetArg, offsetAt, body⟩ := (bind_eq_ok _ _ _).mp body
  obtain ⟨off, offRun, body⟩ := (bind_eq_ok _ _ _).mp body
  obtain ⟨nbytes, nbytesRun, body⟩ := (bind_eq_ok _ _ _).mp body
  exact ⟨ctxArg, ctx, readState, bitsArg, bits, offsetArg, off, nbytes, ctxAt, read, bitsAt, bitsRun,
    offsetAt, offRun, nbytesRun, body⟩

/-- `bs_start_match3` (166) / `bs_start_match4` (170): read the source, then `prim1 BsStartMatch`
(with the failure edge when the fail operand is a label), written to operand 3. -/
theorem start_parts {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {withLive : Bool} {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = bitstringOpcode (.start withLive))
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ failure source dest value readState,
      startBitOperands ins.args.deref withLive = ok (failure, source, dest) ∧
      FnLift.read state input source index = ok (.Ok value, readState) ∧
      startWithValue readState input failure dest value index = ok (.Ok (), after) := by
  obtain ⟨body, width⟩ := bitstring_dispatch_parts found opcode run
  refine ⟨width, ?_⟩
  simp only [bitstringBody, startBitMatch] at body
  obtain ⟨⟨failure, source, dest⟩, operands, body⟩ := (bind_eq_ok _ _ _).mp body
  obtain ⟨value, readState, read, body⟩ := lift_continue_success body
  exact ⟨failure, source, dest, value, readState, operands, read, body⟩

/-- `startWithValue`: the failure edge (only for a label), then `prim1 BsStartMatch` and the
write of its id. -/
theorem start_with_value_parts {state after : FnLift} {input : LiftInput}
    {failure dest : beam.BeamArg} {value : ssa.ValId} {index : Usize}
    (run : startWithValue state input failure dest value index = ok (.Ok (), after)) :
    ∃ edge ready dst emitted,
      (match failure with
        | .Label _ => FnLift.fail_edge state input failure index = ok (.Ok edge, ready)
        | _ => edge = none ∧ ready = state) ∧
      FnLift.prim1 ready .BsStartMatch (oneValue value) .Term edge = ok (dst, emitted) ∧
      FnLift.write emitted input dest dst index = ok (.Ok (), after) := by
  have finish : ∀ {edge : Option ssa.BlockId} {ready : FnLift},
      (do
        let (dst, next) ← FnLift.prim1 ready .BsStartMatch (oneValue value) .Term edge
        writeOperand next input dest dst index) = ok (.Ok (), after) →
      ∃ dst emitted, FnLift.prim1 ready .BsStartMatch (oneValue value) .Term edge = ok (dst, emitted) ∧
        FnLift.write emitted input dest dst index = ok (.Ok (), after) := by
    intro edge ready run
    obtain ⟨⟨dst, emitted⟩, prim, run⟩ := (bind_eq_ok _ _ _).mp run
    unfold writeOperand at run
    obtain ⟨⟨⟩, written, write, done⟩ := lift_continue_success run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
    exact ⟨dst, emitted, prim, write⟩
  unfold startWithValue at run
  cases failure
  case Label label =>
    obtain ⟨edge, ready, failed, run⟩ := lift_continue_success run
    obtain ⟨dst, emitted, prim, write⟩ := finish run
    exact ⟨edge, ready, dst, emitted, failed, prim, write⟩
  all_goals
    obtain ⟨dst, emitted, prim, write⟩ := finish run
    exact ⟨none, state, dst, emitted, ⟨rfl, rfl⟩, prim, write⟩

end BeamcProofs.Sim.BeamToSsa.LiftBinaryEmission
