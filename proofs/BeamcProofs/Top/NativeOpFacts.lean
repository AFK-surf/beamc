import BeamcProofs.Top.NativeEncodedIn
import BeamcProofs.Top.NativeDispatchX86
import BeamcProofs.Sim.MachToIsa.Trap

/-!
# The engine's op facts from ENC-IN (`X86OpFacts`, x86-64)

The dispatch reads each op's bytes at `opAddrOf prog f k`; ENC-IN states them at the validated step
addresses `stepAddr addrs f k` (the local layout, the site clause `X86SiteAt`). With the instance's
op addresses the step addresses, the site clause of an op the emitter writes without a fixup or a
relocation is its emitted bytes at the address (`site_bytes`), and the emit lemmas name those bytes.
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcCore.Mach

/-- Bytes given one by one at `addr` are the bytes at `addr`. -/
theorem bytesAt_of_get {code bs : List Std.U8} {addr : Nat} (hlen : addr + bs.length ≤ code.length)
    (h : ∀ k < bs.length, code[addr + k]? = bs[k]?) : X86BytesAt code addr bs := by
  refine x86BytesAt_of_prefix ?_ (by omega)
  refine ⟨code.drop (addr + bs.length), ?_⟩
  apply List.ext_getElem?
  intro k
  by_cases hk : k < bs.length
  · rw [List.getElem?_append_left hk, ← h k hk, List.getElem?_drop]
  · rw [List.getElem?_append_right (by omega), List.getElem?_drop, List.getElem?_drop]
    congr 1; omega

/-- **The site clause of a field-free op is its emitted bytes**: when `emit_op` writes `bs` and
leaves the op state as it was (no fixup, no relocation request). -/
theorem site_bytes {prog : mach.PhysMachProgram} {code : List Std.U8} {relocs : List Reloc}
    {funcAddr : Nat → Nat} {addr : Nat} {op : mach.MachOp} {mask : Std.U8} {bs : List Std.U8}
    {n : Std.Usize} {e' : encode.x86_64.X86Emitter}
    (h : X86SiteAt prog code relocs funcAddr addr op mask)
    (emit : encode.x86_64.emit_op ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask mask) (oneOp op) 0#usize
      0#u32 = .ok (n, e', x86OpsStateMask mask))
    (buf : e'.buf.val = bs) : X86BytesAt code addr bs := by
  obtain ⟨r, hr, hlen, hb, -⟩ := h
  rw [emit] at hr
  cases Result.ok_injective hr
  simp only [buf] at hlen hb
  refine bytesAt_of_get hlen fun k hk => hb k hk ?_
  simp [X86InField, x86OpsStateMask, x86OpsState0, alloc.vec.Vec.new]

theorem site_frameEnter {prog : mach.PhysMachProgram} {code : List Std.U8} {relocs : List Reloc}
    {funcAddr : Nat → Nat} {addr : Nat} {frame : Std.U32} {mask : Std.U8}
    (h : X86SiteAt prog code relocs funcAddr addr (.FrameEnter frame) mask)
    (hm : mask.val < 8) (hf : frame.val < 2 ^ 31) :
    X86BytesAt code addr (frameEnterBytes frame.val mask.val) := by
  obtain ⟨e', emit, buf⟩ := x86_emit_frameEnter ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask mask)
    (oneOp (.FrameEnter frame)) 0#usize 0#u32 frame (oneOp_get _) hm hf (by show 0 + 13 ≤ U32.max; scalar_tac)
  exact site_bytes h emit (by rw [buf]; rfl)

theorem site_frameExit {prog : mach.PhysMachProgram} {code : List Std.U8} {relocs : List Reloc}
    {funcAddr : Nat → Nat} {addr : Nat} {frame : Std.U32} {mask : Std.U8}
    (h : X86SiteAt prog code relocs funcAddr addr (.FrameExit frame) mask)
    (hm : mask.val < 8) (hf : frame.val < 2 ^ 31) :
    X86BytesAt code addr (frameExitBytes frame.val mask.val) := by
  obtain ⟨e', emit, buf⟩ := x86_emit_frameExit ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask mask)
    (oneOp (.FrameExit frame)) 0#usize 0#u32 frame (oneOp_get _) hm hf (by show 0 + 13 ≤ U32.max; scalar_tac)
  exact site_bytes h emit (by rw [buf]; rfl)

theorem site_ret {prog : mach.PhysMachProgram} {code : List Std.U8} {relocs : List Reloc}
    {funcAddr : Nat → Nat} {addr : Nat} {mask : Std.U8}
    (h : X86SiteAt prog code relocs funcAddr addr .Ret mask) : X86BytesAt code addr retBytes := by
  obtain ⟨e', emit, buf⟩ := x86_emit_ret ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask mask)
    (oneOp .Ret) 0#usize 0#u32 (oneOp_get _) (by show 0 + 1 ≤ U32.max; scalar_tac)
  exact site_bytes h emit (by rw [buf]; rfl)

theorem site_trap {prog : mach.PhysMachProgram} {code : List Std.U8} {relocs : List Reloc}
    {funcAddr : Nat → Nat} {addr : Nat} {mask : Std.U8}
    (h : X86SiteAt prog code relocs funcAddr addr .Trap mask) :
    X86BytesAt code addr [15#u8, 11#u8] := by
  obtain ⟨e', emit, buf⟩ := x86_emit_trap ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask mask)
    (oneOp .Trap) 0#usize 0#u32 (oneOp_get _) (by show 0 + 2 ≤ U32.max; scalar_tac)
  exact site_bytes h emit (by rw [buf]; rfl)

end BeamcProofs.Top
