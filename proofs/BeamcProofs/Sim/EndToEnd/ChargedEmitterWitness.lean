import BeamcProofs.Sim.MachToIsa.ChargedLayout
import BeamcProofs.Sim.SsaToMach.FoldedReturnSite

namespace BeamcProofs.Sim.EndToEnd.OptimizerChargedWitness

open SsaToMach (foldedReturnSite)

open Aeneas Aeneas.Std Result beamc_core

def a64Ops : Slice mach.MachOp :=
  Slice.from [.Jmp 0#u32, .Label 0#u32, .AluRI .Sub 27#u8 1#i32,
    .Jcc .Le 1#u32, .Jmp 0#u32, .Label 1#u32] (by scalar_tac)

def a64Code : List U8 :=
  [0x01#u8, 0x00#u8, 0x00#u8, 0x14#u8, 0x7B#u8, 0x07#u8, 0x00#u8, 0xF1#u8,
   0x4D#u8, 0x00#u8, 0x00#u8, 0x54#u8, 0xFE#u8, 0xFF#u8, 0xFF#u8, 0x17#u8]

def x86Ops : Slice mach.MachOp :=
  Slice.from [.Jmp 0#u32, .Label 0#u32, .AluRI .Sub 14#u8 1#i32,
    .Jcc .Le 1#u32, .Jmp 0#u32, .Label 1#u32] (by scalar_tac)

def x86EntryBytes : List U8 := [0xE9#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8]
def x86SubBytes : List U8 := [0x49#u8, 0x83#u8, 0xEE#u8, 0x01#u8]
def x86SlowBytes : List U8 := [0x0F#u8, 0x8E#u8, 0x05#u8, 0x00#u8, 0x00#u8, 0x00#u8]
def x86BackBytes : List U8 := [0xE9#u8, 0xF1#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8]
def x86Code : List U8 := x86EntryBytes ++ x86SubBytes ++ x86SlowBytes ++ x86BackBytes

section EmitterEvaluation

attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail
attribute [local cbv_opaque] Slice.from
attribute [local cbv_eval] Slice.from_val

open Lean Meta in
local cbv_simproc ↓ resolvePlatformBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ resolvePlatformBitsProj ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits U32.max Usize.max

@[local cbv_eval] private theorem emitPureEq {α : Type} (x : α) :
    (pure x : Result α) = ok x := rfl
@[local cbv_eval] private theorem emitUsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem emitU32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem emitScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem emitScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem emitIntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem emitIntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 600000 in
theorem a64_emits :
    (do
      let (out, e) ← encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ a64Ops 2#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, a64Code) := by
  rcases System.Platform.numBits_eq with bits | bits <;> cbv

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 600000 in
theorem x86_emits :
    (do
      let (out, e) ← encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ x86Ops 2#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, x86Code) := by
  rcases System.Platform.numBits_eq with bits | bits <;> cbv

def chargedReturnOps (reg : U8) : Slice mach.MachOp :=
  foldedReturnSite.ops reg

def a64ReturnCode : List U8 :=
  [0x60#u8, 0x03#u8, 0x80#u8, 0xD2#u8, 0x7B#u8, 0x07#u8, 0x00#u8, 0xF1#u8,
   0x4D#u8, 0x00#u8, 0x00#u8, 0x54#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x14#u8]

def x86ReturnCode : List U8 :=
  [0xB8#u8, 0x1B#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x49#u8, 0x83#u8, 0xEE#u8, 0x01#u8,
   0x0F#u8, 0x8E#u8, 0x05#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xE9#u8, 0x00#u8, 0x00#u8,
   0x00#u8, 0x00#u8]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 600000 in
theorem a64_emits_return :
    (do
      let (out, e) ← encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ (chargedReturnOps 27#u8) 1#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, a64ReturnCode) := by
  rcases System.Platform.numBits_eq with bits | bits <;> cbv

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 600000 in
theorem x86_emits_return :
    (do
      let (out, e) ← encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ (chargedReturnOps 14#u8) 1#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, x86ReturnCode) := by
  rcases System.Platform.numBits_eq with bits | bits <;> cbv

end EmitterEvaluation

end BeamcProofs.Sim.EndToEnd.OptimizerChargedWitness
