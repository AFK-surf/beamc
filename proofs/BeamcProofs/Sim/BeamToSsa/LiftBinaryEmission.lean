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

end BeamcProofs.Sim.BeamToSsa.LiftBinaryEmission
