import BeamcProofs.Top.NativeEncodedIn
import BeamcProofs.Top.NativeDispatchX86
import BeamcProofs.Sim.MachToIsa.Trap
import BeamcProofs.Sim.MachToIsa.X86BlockSym
import BeamcProofs.Sim.MachToIsa.X86CallEmit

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
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcCore.Mach BeamcCore.Verify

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
records no fixup and no relocation request. -/
theorem site_bytes' {prog : mach.PhysMachProgram} {code : List Std.U8} {relocs : List Reloc}
    {funcAddr : Nat → Nat} {addr : Nat} {op : mach.MachOp} {mask : Std.U8} {bs : List Std.U8}
    {n : Std.Usize} {e' : encode.x86_64.X86Emitter} {st' : encode.x86_64.OpsState}
    (h : X86SiteAt prog code relocs funcAddr addr op mask)
    (emit : encode.x86_64.emit_op ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask mask) (oneOp op) 0#usize
      0#u32 = .ok (n, e', st'))
    (buf : e'.buf.val = bs) (hf : st'.func_fixups.val = []) (hr : st'.relocs.val = [])
    (hs : st'.sym_fixups.val = []) : X86BytesAt code addr bs := by
  obtain ⟨r, hr', hlen, hb, -⟩ := h
  rw [emit] at hr'
  cases Result.ok_injective hr'
  simp only [buf] at hlen hb
  refine bytesAt_of_get hlen fun k hk => hb k hk ?_
  simp [X86InField, hf, hr, hs]

theorem site_bytes {prog : mach.PhysMachProgram} {code : List Std.U8} {relocs : List Reloc}
    {funcAddr : Nat → Nat} {addr : Nat} {op : mach.MachOp} {mask : Std.U8} {bs : List Std.U8}
    {n : Std.Usize} {e' : encode.x86_64.X86Emitter}
    (h : X86SiteAt prog code relocs funcAddr addr op mask)
    (emit : encode.x86_64.emit_op ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask mask) (oneOp op) 0#usize
      0#u32 = .ok (n, e', x86OpsStateMask mask))
    (buf : e'.buf.val = bs) : X86BytesAt code addr bs :=
  site_bytes' h emit buf rfl rfl rfl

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

theorem site_callInd {prog : mach.PhysMachProgram} {code : List Std.U8} {relocs : List Reloc}
    {funcAddr : Nat → Nat} {addr : Nat} {r : Std.U8} {sp : Std.U32} {mask : Std.U8}
    (h : X86SiteAt prog code relocs funcAddr addr (.CallInd r sp) mask) :
    ∃ bs, X86BytesAt code addr bs ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 2, some (.reg (r.bv.setWidth 4)), []⟩ := by
  obtain ⟨e', bs, after, sps, emit, buf, -, hd, -⟩ := x86_emit_callInd ⟨alloc.vec.Vec.new _⟩
    (x86OpsStateMask mask) (oneOp (.CallInd r sp)) 0#usize 0#u32 r sp (oneOp_get _)
    (by show 0 + 3 ≤ U32.max; scalar_tac)
  exact ⟨bs, site_bytes' h emit (by rw [buf]; rfl) rfl rfl rfl, hd⟩

theorem site_tailJmpInd {prog : mach.PhysMachProgram} {code : List Std.U8} {relocs : List Reloc}
    {funcAddr : Nat → Nat} {addr : Nat} {r : Std.U8} {mask : Std.U8}
    (h : X86SiteAt prog code relocs funcAddr addr (.TailJmpInd r) mask) :
    ∃ bs, X86BytesAt code addr bs ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 4, some (.reg (r.bv.setWidth 4)), []⟩ := by
  obtain ⟨e', bs, emit, buf, -, hd⟩ := x86_emit_tailJmpInd ⟨alloc.vec.Vec.new _⟩
    (x86OpsStateMask mask) (oneOp (.TailJmpInd r)) 0#usize 0#u32 r (oneOp_get _)
    (by show 0 + 3 ≤ U32.max; scalar_tac)
  exact ⟨bs, site_bytes h emit (by rw [buf]; rfl), hd⟩

/-- The bytes at `p` read back one by one. -/
theorem get_of_bytesAt {code bs : List Std.U8} {p : Nat} (h : X86BytesAt code p bs) :
    ∀ k < bs.length, code[p + k]? = bs[k]? := by
  obtain ⟨pre, post, rfl, hl⟩ := h
  intro k hk
  rw [List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
  congr 1; omega

/-- An opcode byte followed by a field whose bytes are given at `p + 1`. -/
theorem bytesAt_cons_field {code : List Std.U8} {p : Nat} {b : Std.U8} {d : BitVec 32}
    (h0 : code[p]? = some b) (hd : X86BytesAt code (p + 1) (le32 d)) :
    X86BytesAt code p ([b] ++ le32 d) := by
  have hg := get_of_bytesAt hd
  obtain ⟨pre, post, hc, hl⟩ := hd
  have hlen : p + ([b] ++ le32 d).length ≤ code.length := by
    rw [hc]; simp [le32] at *; omega
  refine bytesAt_of_get hlen fun k hk => ?_
  rcases k with _ | k
  · simpa using h0
  · have := hg k (by simp [le32] at hk ⊢; omega)
    rw [show p + (k + 1) = p + 1 + k by omega, this]; simp

theorem x86Target_succ (p : Nat) (d : BitVec 32) : x86Target (p + 1) 4 d = x86Target p 5 d := by
  unfold x86Target; congr 2

/-- Shared shape of the `call rel32` / `jmp rel32` site clause: the opcode byte, then a `FuncFixup`
field at offset 1 that the image fills with the callee's displacement. -/
theorem site_rel32 {prog : mach.PhysMachProgram} {code : List Std.U8} {relocs : List Reloc}
    {funcAddr : Nat → Nat} {addr : Nat} {op : mach.MachOp} {mask : Std.U8} {b : Std.U8}
    {g : Std.U32} {e' : encode.x86_64.X86Emitter} {st' : encode.x86_64.OpsState}
    {pos : Std.U32}
    (h : X86SiteAt prog code relocs funcAddr addr op mask)
    (emit : encode.x86_64.emit_op ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask mask) (oneOp op) 0#usize
      0#u32 = .ok (1#usize, e', st'))
    (buf : e'.buf.val = [b] ++ le32 0) (hpos : pos.val = 1)
    (hff : st'.func_fixups.val = [⟨pos, g⟩]) (hrel : st'.relocs.val = [])
    (hsym : st'.sym_fixups.val = [])
    (hth : abi_names.native_thunk.thunk_symbol g = .ok none) :
    ∃ d : BitVec 32, X86BytesAt code addr ([b] ++ le32 d) ∧
      x86Target addr 5 d = some (funcAddr g.val) := by
  obtain ⟨r, hr', hlen, hb, hfix, -, -⟩ := h
  rw [emit] at hr'
  cases Result.ok_injective hr'
  simp only [hff, List.mem_singleton, forall_eq] at hfix
  obtain ⟨d, hd, ht⟩ := (hfix.2 hth)
  simp only [hpos] at hd ht
  refine ⟨d, bytesAt_cons_field ?_ hd, by rw [← x86Target_succ]; exact ht⟩
  have := hb 0 (by simp [buf, le32]) (by
    simp [X86InField, hff, hrel, hsym, hpos])
  simpa [buf] using this

theorem site_callFunc {prog : mach.PhysMachProgram} {code : List Std.U8} {relocs : List Reloc}
    {funcAddr : Nat → Nat} {addr : Nat} {g sp : Std.U32} {mask : Std.U8}
    (h : X86SiteAt prog code relocs funcAddr addr (.CallFunc g sp) mask)
    (hth : abi_names.native_thunk.thunk_symbol g = .ok none) :
    ∃ d, X86BytesAt code addr (call32Bytes d) ∧ x86Target addr 5 d = some (funcAddr g.val) := by
  obtain ⟨e', pos, -, ff, sps, emit, buf, hpos, hff, -, -⟩ := x86_emit_callFunc
    ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask mask) (oneOp (.CallFunc g sp)) 0#usize 0#u32 g sp
    (oneOp_get _) (by show 0 + 5 ≤ U32.max; scalar_tac)
    (by show 0 + 1 ≤ U32.max; scalar_tac)
  exact site_rel32 h emit (by rw [buf]; rfl) (by simpa using hpos)
    (by simpa [x86OpsStateMask, x86OpsState0] using hff) rfl rfl hth

theorem site_tailJmpFunc {prog : mach.PhysMachProgram} {code : List Std.U8} {relocs : List Reloc}
    {funcAddr : Nat → Nat} {addr : Nat} {g : Std.U32} {mask : Std.U8}
    (h : X86SiteAt prog code relocs funcAddr addr (.TailJmpFunc g) mask)
    (hth : abi_names.native_thunk.thunk_symbol g = .ok none) :
    ∃ d, X86BytesAt code addr (jmp32Bytes d) ∧ x86Target addr 5 d = some (funcAddr g.val) := by
  obtain ⟨e', pos, ff, emit, buf, hpos, hff⟩ := x86_emit_tailJmpFunc
    ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask mask) (oneOp (.TailJmpFunc g)) 0#usize 0#u32 g
    (oneOp_get _) (by show 0 + 5 ≤ U32.max; scalar_tac)
    (by show 0 + 1 ≤ U32.max; scalar_tac)
  exact site_rel32 h emit (by rw [buf]; rfl) (by simpa using hpos)
    (by simpa [x86OpsStateMask, x86OpsState0] using hff) rfl rfl hth

/-- ENC-IN's step size of a site op: the address after it is its emitted length on. -/
abbrev SiteNext (op : mach.MachOp) (mask : Std.U8) (addr addr' : Nat) : Prop :=
  ∀ r, encode.x86_64.emit_op ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask mask) (oneOp op) 0#usize 0#u32
    = .ok r → addr' = addr + r.2.1.buf.val.length

theorem siteNext_frameEnter {frame : Std.U32} {mask : Std.U8} {addr addr' : Nat}
    (h : SiteNext (.FrameEnter frame) mask addr addr') (hm : mask.val < 8) (hf : frame.val < 2 ^ 31) :
    addr' = addr + (frameEnterBytes frame.val mask.val).length := by
  obtain ⟨e', emit, buf⟩ := x86_emit_frameEnter ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask mask)
    (oneOp (.FrameEnter frame)) 0#usize 0#u32 frame (oneOp_get _) hm hf (by show 0 + 13 ≤ U32.max; scalar_tac)
  rw [h _ emit, buf]; rfl

theorem siteNext_frameExit {frame : Std.U32} {mask : Std.U8} {addr addr' : Nat}
    (h : SiteNext (.FrameExit frame) mask addr addr') (hm : mask.val < 8) (hf : frame.val < 2 ^ 31) :
    addr' = addr + (frameExitBytes frame.val mask.val).length := by
  obtain ⟨e', emit, buf⟩ := x86_emit_frameExit ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask mask)
    (oneOp (.FrameExit frame)) 0#usize 0#u32 frame (oneOp_get _) hm hf (by show 0 + 13 ≤ U32.max; scalar_tac)
  rw [h _ emit, buf]; rfl

theorem siteNext_callFunc {g sp : Std.U32} {mask : Std.U8} {addr addr' : Nat}
    (h : SiteNext (.CallFunc g sp) mask addr addr') : addr' = addr + 5 := by
  obtain ⟨e', pos, -, ff, sps, emit, buf, -, -, -, -⟩ := x86_emit_callFunc
    ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask mask) (oneOp (.CallFunc g sp)) 0#usize 0#u32 g sp
    (oneOp_get _) (by show 0 + 5 ≤ U32.max; scalar_tac)
    (by show 0 + 1 ≤ U32.max; scalar_tac)
  rw [h _ emit, buf]; simp [call32Bytes, le32]

theorem site_callInd_next {prog : mach.PhysMachProgram} {code : List Std.U8} {relocs : List Reloc}
    {funcAddr : Nat → Nat} {addr addr' : Nat} {r : Std.U8} {sp : Std.U32} {mask : Std.U8}
    (h : X86SiteAt prog code relocs funcAddr addr (.CallInd r sp) mask)
    (hn : SiteNext (.CallInd r sp) mask addr addr') :
    ∃ bs, X86BytesAt code addr bs ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 2, some (.reg (r.bv.setWidth 4)), []⟩ ∧
      addr' = addr + bs.length := by
  obtain ⟨e', bs, after, sps, emit, buf, -, hd, -⟩ := x86_emit_callInd ⟨alloc.vec.Vec.new _⟩
    (x86OpsStateMask mask) (oneOp (.CallInd r sp)) 0#usize 0#u32 r sp (oneOp_get _)
    (by show 0 + 3 ≤ U32.max; scalar_tac)
  exact ⟨bs, site_bytes' h emit (by rw [buf]; rfl) rfl rfl rfl, hd, by rw [hn _ emit, buf]; rfl⟩

end BeamcProofs.Top
