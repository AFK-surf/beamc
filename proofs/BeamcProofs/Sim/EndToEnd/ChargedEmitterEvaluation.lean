import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval
import BeamcCore.Encode.Funs

namespace BeamcProofs.Sim.EndToEnd.OptimizerChargedWitness

open Aeneas Aeneas.Std Result beamc_core

open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option Elab.async false

attribute [local cbv_opaque] Slice.from
attribute [local cbv_eval] Slice.from_val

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

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 600000 in
theorem a64_emits :
    (do
      let (out, e) ← encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ a64Ops 2#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, a64Code) := by
  rcases System.Platform.numBits_eq with bits | bits <;> cbv

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 600000 in
theorem x86_emits :
    (do
      let (out, e) ← encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ x86Ops 2#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, x86Code) := by
  rcases System.Platform.numBits_eq with bits | bits <;> cbv

/-- Operations used to evaluate the concrete Fold return fixture with a pinned
reduction counter. The checked-source witness proves its operations equal this list. -/
def returnOpsFixture (reg : U8) : Slice mach.MachOp :=
  Slice.from [.MovRI 0#u8 27#u64, .AluRI .Sub reg 1#i32,
    .Jcc .Le 0#u32, .Jmp 0#u32, .Label 0#u32] (by scalar_tac)

def a64ReturnCode : List U8 :=
  [0x60#u8, 0x03#u8, 0x80#u8, 0xD2#u8, 0x7B#u8, 0x07#u8, 0x00#u8, 0xF1#u8,
   0x4D#u8, 0x00#u8, 0x00#u8, 0x54#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x14#u8]

def x86ReturnCode : List U8 :=
  [0xB8#u8, 0x1B#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x49#u8, 0x83#u8, 0xEE#u8, 0x01#u8,
   0x0F#u8, 0x8E#u8, 0x05#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xE9#u8, 0x00#u8, 0x00#u8,
   0x00#u8, 0x00#u8]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 600000 in
theorem a64_emits_return_fixture :
    (do
      let (out, e) ← encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ (returnOpsFixture 27#u8) 1#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, a64ReturnCode) := by
  rcases System.Platform.numBits_eq with bits | bits <;> cbv

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 600000 in
theorem x86_emits_return_fixture :
    (do
      let (out, e) ← encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ (returnOpsFixture 14#u8) 1#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, x86ReturnCode) := by
  rcases System.Platform.numBits_eq with bits | bits <;> cbv

end BeamcProofs.Sim.EndToEnd.OptimizerChargedWitness
