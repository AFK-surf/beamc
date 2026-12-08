import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval
import BeamcProofs.Sim.MachToIsa.FunctionFixup

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std Result beamc_core

namespace NativeNifFixture

private def calls : Slice mach.MachOp := Slice.from [
  .CallFunc 1#u32 0#u32, .Ret, .CallRt .ApplyMfa 1#u32, .Ret] (by scalar_tac)

def x86NifBytes : List U8 :=
  [0xE8#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0xC3#u8,
   0x4D#u8, 0x89#u8, 0x2F#u8, 0x4D#u8, 0x89#u8, 0x77#u8, 0x20#u8,
   0x49#u8, 0x89#u8, 0x67#u8, 0x58#u8, 0x4C#u8, 0x8D#u8, 0x1D#u8, 0x0D#u8, 0#u8, 0#u8, 0#u8,
   0x4D#u8, 0x89#u8, 0x5F#u8, 0x50#u8, 0x49#u8, 0x8B#u8, 0x67#u8, 0x18#u8,
   0xE8#u8, 0xDB#u8, 0#u8, 0#u8, 0#u8,
   0x49#u8, 0x8B#u8, 0x67#u8, 0x58#u8, 0x4D#u8, 0x8B#u8, 0x2F#u8,
   0x4D#u8, 0x8B#u8, 0x77#u8, 0x20#u8, 0xC3#u8]

def a64NifBytes : List U8 :=
  ([0x94000002, 0xD65F03C0, 0xF900039A, 0xF900139B, 0x910003F0, 0xF9002F90,
    0x100000B0, 0xF9002B90, 0xF9400F90, 0x9100021F, 0x94000036, 0xF9402F90,
    0x9100021F, 0xF940039A, 0xF940139B, 0xD65F03C0] : List (BitVec 32)).flatMap le32

def emitX86Nif : Result (List U8 × List U32) := do
  let (out, emit) ← encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ calls 0#u32 2#usize 0#u32
  match out.bad, out.func_fixups.val, out.relocs.val with
  | false, [site], [.RtCall rtPos .ApplyMfa] =>
    match x86ResolveFunction #[0#u32, 6#u32] site with
    | some fixup =>
      let linked ← linkFunctions (fun i => if i = 0 then fixup else x86CallFixup rtPos 256#u32)
        2 emit.buf.slice
      ok (linked.val, out.safepoint_pcs.val)
    | none => fail .arrayOutOfBounds
  | _, _, _ => fail .assertionFailure

def emitA64Nif : Result (List U8 × List U32) := do
  let (out, emit) ← encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ calls 0#u32 2#usize 0#u32
  match out.bad, out.func_fixups.val, out.relocs.val with
  | false, [site], [.RtCall rtPos .ApplyMfa] =>
    let direct ← a64ResolveFunction #[0#u32, 8#u32, 256#u32] emit.buf.slice site
    let helper ← a64ResolveFunction #[0#u32, 8#u32, 256#u32] emit.buf.slice ⟨rtPos, 2#u32⟩
    match direct, helper with
    | some fixup, some rtFixup =>
      let linked ← linkFunctions (fun i => if i = 0 then fixup else rtFixup) 2 emit.buf.slice
      ok (linked.val, out.safepoint_pcs.val)
    | _, _ => fail .arrayOutOfBounds
  | _, _, _ => fail .assertionFailure

end NativeNifFixture

open NativeNifFixture

open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option Elab.async false

attribute [local cbv_opaque] Slice.from
attribute [local cbv_eval] Slice.from_val

set_option maxHeartbeats 3000000 in
theorem x86_nif_emitted : emitX86Nif = ok (x86NifBytes, [5#u32, 37#u32]) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

set_option maxHeartbeats 3000000 in
theorem a64_nif_emitted : emitA64Nif = ok (a64NifBytes, [4#u32, 44#u32]) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Sim.EndToEnd
