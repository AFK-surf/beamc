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

/-! ## `X86OpFacts` from ENC-IN -/

theorem X86PlainZone.mono {code : List Std.U8} {relocs : List Reloc} {costs : Nat → Option Nat}
    {lo hi lo' hi' : Nat} (h : X86PlainZone code relocs costs lo hi) (hl : lo = lo') (hh : hi' ≤ hi) :
    X86PlainZone code relocs costs lo' hi' := by
  subst hl
  refine ⟨by have := h.1; omega, h.2.1, fun p h1 h2 => ?_⟩
  obtain ⟨c, e, r⟩ := h.2.2 p h1 (by omega)
  exact ⟨c, fun h5 => e (by omega), fun bs i hb hd hend => r bs i hb hd (by omega)⟩

/-- An op no local step runs (and no label or branch) is not local. -/
theorem nonLocalOp_of {op : mach.MachOp}
    (h : ∀ (ops : List mach.MachOp) (m m' : MState), ops[m.pc]? = some op → MachStep ops m m' → False)
    (hl : ∀ l, op ≠ .Label l) (hj : ∀ l, op ≠ .Jmp l) (hc : ∀ c l, op ≠ .Jcc c l) : NonLocalOp op :=
  ⟨fun ⟨_, ops, m, m', hop, st⟩ => h ops m m' hop st, hl, hj, hc⟩

macro "nonlocal_tac" : tactic =>
  `(tactic| exact nonLocalOp_of (fun _ _ _ hop st => by cases st <;> simp_all)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h))

theorem nonLocal_frameEnter (fr : Std.U32) : NonLocalOp (.FrameEnter fr) := by nonlocal_tac
theorem nonLocal_frameExit (fr : Std.U32) : NonLocalOp (.FrameExit fr) := by nonlocal_tac
theorem nonLocal_ret : NonLocalOp .Ret := by nonlocal_tac
theorem nonLocal_trap : NonLocalOp .Trap := by nonlocal_tac
theorem nonLocal_callFunc (g n : Std.U32) : NonLocalOp (.CallFunc g n) := by nonlocal_tac
theorem nonLocal_tailJmpFunc (g : Std.U32) : NonLocalOp (.TailJmpFunc g) := by nonlocal_tac
theorem nonLocal_callInd (r : Std.U8) (n : Std.U32) : NonLocalOp (.CallInd r n) := by nonlocal_tac
theorem nonLocal_tailJmpInd (r : Std.U8) : NonLocalOp (.TailJmpInd r) := by nonlocal_tac

theorem opAt_split {prog : Prog} {f k : Nat} {op : mach.MachOp} (h : prog.opAt f k = some op) :
    ∃ ops, prog.funcs[f]? = some ops ∧ ops[k]? = some op := by
  simp only [Prog.opAt] at h
  cases hf : prog.funcs[f]? with
  | none => rw [hf] at h; cases h
  | some ops => rw [hf] at h; exact ⟨ops, rfl, h⟩

variable {W : Type} in
/-- **The engine's op facts from ENC-IN-X86** at the instance's op addresses (`opAddrOf prog f`
is ENC-IN's `encAddr`), the function addresses its op 0, the masks its `saved_csr_mask`: the
bytes, sizes and targets of each op come from the local layout, the site clause and the step
size; the plain zones (`LocalPlain`, `SitePlain`), the address moves, the frame facts, the entry
table, the runtime-call sites and the stubs stay named. -/
theorem x86OpFacts_of_encIn {code : List Std.U8} {relocs : List Reloc} {costs : Nat → Option Nat}
    {mabi : Abi} {prog : Prog} {ret : Nat} {mask : Nat → Nat} {thunkOf : Nat → Option ThunkKind}
    {sym : Callee → String} {envOk : Nat → MachConsts → Prop} {symName : mach.SymRef → String} {xsym : mach.SymRef → Nat}
    (P : mach.PhysMachProgram) (fa : Nat → Nat) (maskU8 : Nat → Std.U8)
    (lay : ∀ f ops, prog.funcs[f]? = some ops →
      X86LocalLayout ops code (opAddrOf prog f) (NotEnvAt ops))
    (site : ∀ f ops k op, prog.funcs[f]? = some ops → ops[k]? = some op → SiteOp op →
      X86SiteAt P code relocs fa (opAddrOf prog f k) op (maskU8 f))
    (next : ∀ f ops k op, prog.funcs[f]? = some ops → ops[k]? = some op → SiteOp op →
      SiteNext op (maskU8 f) (opAddrOf prog f k) (opAddrOf prog f (k + 1)))
    (envL : ∀ f ops, prog.funcs[f]? = some ops →
      X86EnvLayout ops code relocs (opAddrOf prog f) (envOk f) symName xsym)
    (envConsts : ∀ f, envOk f (prog.consts f))
    (maskEq : ∀ f, mask f = (maskU8 f).val) (maskLt : ∀ f, (maskU8 f).val < 8)
    (funcAddr : ∀ g, fa g = opAddrOf prog g 0)
    (thunkNone : ∀ g : Std.U32, thunkOf g.val = none → g.val < prog.funcs.length →
      abi_names.native_thunk.thunk_symbol g = .ok none)
    (plain : ∀ f ops (m m' : MState), prog.funcs[f]? = some ops → MachStep ops m m' →
      (∀ l, ops[m.pc]? ≠ some (.Label l)) → (∀ d sym, ops[m.pc]? ≠ some (.LeaSym d sym)) →
      costs (opAddrOf prog f m.pc) = none →
      X86PlainBody code relocs costs (opAddrOf prog f m.pc) (localEnd (opAddrOf prog f) m.pc))
    (redsAt : ∀ f ops k c, prog.funcs[f]? = some ops → opAddrOf prog f (k + 1) ≠ opAddrOf prog f k →
      costs (opAddrOf prog f k) = some c →
      ∃ imm l, ops[k]? = some (.AluRI .Sub 14#u8 imm) ∧ ops[k + 1]? = some (.Jcc .Le l) ∧
        (∃ j, LabelAt ops l j) ∧
        (∀ j, LabelAt ops l j → ¬ (opAddrOf prog f (k + 1) ≤ opAddrOf prog f j ∧
          opAddrOf prog f j < opAddrOf prog f (k + 1 + 1))) ∧
        opAddrOf prog f k < code.length ∧
        ∀ x : X86St, x.pc = opAddrOf prog f k → ∃ taken t, X86Reduction code x c taken t)
    (sitePlain : ∀ f k op, prog.opAt f k = some op → SiteOp op →
      (∀ fr, op = .FrameEnter fr ∨ op = .FrameExit fr → fr.val ≠ 0) → (∀ g n, op = .CallFunc g n → thunkOf g.val = none ∧ g.val < prog.funcs.length) →
      (∀ g, op = .TailJmpFunc g → thunkOf g.val = none ∧ g.val < prog.funcs.length) →
      X86PlainZone code relocs costs (opAddrOf prog f k) (localEnd (opAddrOf prog f) k))
    (movesEnc : MovesEnc (opAddrOf prog) prog) (movesJump : MovesJump (opAddrOf prog) prog)
    (saved : ∀ f, prog.saved Arch.x86 f = savedCsrs Arch.x86.csrs (mask f))
    (frame : ∀ f k fr, (prog.opAt f k = some (.FrameEnter fr) ∨ prog.opAt f k = some (.FrameExit fr)) →
      FrameOk prog mask f fr)
    (trapNoSite : ∀ p, X86BytesAt code p [15#u8, 11#u8] → costs p = none)
    (landing : prog.entryRet.toNat = ret)
    (funcEntry : ∀ a f, prog.funcAt a = some f → XEntryStub code relocs costs mabi prog a.toNat f)
    (regLt : ∀ f k r, (∃ n, prog.opAt f k = some (.CallInd r n)) ∨
      prog.opAt f k = some (.TailJmpInd r) → r.val < 16)
    (rtCallAt : ∀ f k s n, prog.opAt f k = some (.CallRt s n) →
      X86BytesAt code (opAddrOf prog f k) (call32Bytes 0) ∧
      RelocAtX86 relocs (opAddrOf prog f k + 1) (sym (.rt s)) ∧ costs (opAddrOf prog f k) = none ∧
      opAddrOf prog f (k + 1) = opAddrOf prog f k + 5)
    (thunkCallAt : ∀ f k g n kk, prog.opAt f k = some (.CallFunc g n) → thunkOf g.val = some kk →
      ∃ d, X86BytesAt code (opAddrOf prog f k) (call32Bytes d) ∧
      RelocAtX86 relocs (opAddrOf prog f k + 1) (sym (.thunk kk)) ∧ costs (opAddrOf prog f k) = none ∧
      opAddrOf prog f (k + 1) = opAddrOf prog f k + 5)
    (growAt : ∀ f k fr, prog.opAt f k = some (.GrowStack fr) → ∃ (bs : List Std.U8) (d : BitVec 32)
      (v : Std.U64), X86BytesAt code (opAddrOf prog f k) (bs ++ call32Bytes d) ∧ 0 < bs.length ∧
      BlockInX86 bs (effOp (.MovRI 10#u8 v)) ∧ v.bv = BitVec.ofNat 64 fr.val ∧
      X86PlainZone code relocs costs (opAddrOf prog f k) (opAddrOf prog f k + bs.length) ∧
      RelocAtX86 relocs (opAddrOf prog f k + bs.length + 1) (sym .grow) ∧
      costs (opAddrOf prog f k + bs.length) = none ∧
      opAddrOf prog f (k + 1) = opAddrOf prog f k + bs.length + 5)
    (xretStub : X86BytesAt code prog.xret.toNat xretLoadBytes ∧
      X86BytesAt code (prog.xret.toNat + 4) retBytes ∧
      X86PlainZone code relocs costs prog.xret.toNat (prog.xret.toNat + 5) ∧
      mabi.ctxOff (.xReg 0) = 104)
    (real : mabi = Sim.F0.AbiWitness.abiReal) :
    X86OpFacts code relocs costs mabi prog ret mask thunkOf sym envOk symName xsym := by
  have siteAt : ∀ f k op, prog.opAt f k = some op → SiteOp op →
      X86SiteAt P code relocs fa (opAddrOf prog f k) op (maskU8 f) := fun f k op h hn => by
    obtain ⟨ops, fn, hop⟩ := opAt_split h; exact site f ops k op fn hop hn
  have nextAt : ∀ f k op, prog.opAt f k = some op → SiteOp op →
      SiteNext op (maskU8 f) (opAddrOf prog f k) (opAddrOf prog f (k + 1)) := fun f k op h hn => by
    obtain ⟨ops, fn, hop⟩ := opAt_split h; exact next f ops k op fn hop hn
  have zone1 : ∀ f k op, prog.opAt f k = some op → SiteOp op →
      (∀ fr, op = .FrameEnter fr ∨ op = .FrameExit fr → fr.val ≠ 0) → (∀ g n, op = .CallFunc g n → thunkOf g.val = none ∧ g.val < prog.funcs.length) →
      (∀ g, op = .TailJmpFunc g → thunkOf g.val = none ∧ g.val < prog.funcs.length) →
      X86PlainZone code relocs costs (opAddrOf prog f k) (opAddrOf prog f k + 1) :=
    fun f k op h hn h1 h3 h4 => X86PlainZone.mono (sitePlain f k op h hn h1 h3 h4) rfl
      (by unfold localEnd; omega)
  refine
    { layout := lay, envLayout := envL, envConsts := envConsts, plain := plain, redsAt := redsAt,
      movesEnc := movesEnc, movesJump := movesJump, saved := saved, frame := frame,
      enter := ?_, exit := ?_, retAt := ?_, trapAt := ?_, trapNoSite := trapNoSite,
      landing := landing, callAt := ?_, tailAt := ?_, funcEntry := funcEntry, callIndAt := ?_,
      rtCallAt := rtCallAt, thunkCallAt := thunkCallAt, growAt := growAt, xretStub := xretStub,
      tailIndAt := ?_, real := real }
  · intro f k fr h
    have hn := nonLocal_frameEnter fr
    have fok := frame f k fr (.inl h)
    have hb := site_frameEnter (siteAt f k _ h trivial) (maskLt f) fok.2.1
    have hnx := siteNext_frameEnter (nextAt f k _ h trivial) (maskLt f) fok.2.1
    have pos := frameEnterBytes_pos (m := (maskU8 f).val) fok.1
    have z := sitePlain f k _ h trivial
      (fun _ h' => by rcases h' with h' | h' <;> cases h' <;> exact fok.1) (fun _ _ h => by cases h) (fun _ h => by cases h)
    rw [maskEq]
    refine ⟨hb, X86PlainZone.mono z rfl (by unfold localEnd; omega), hnx⟩
  · intro f k fr h
    have hn := nonLocal_frameExit fr
    have fok := frame f k fr (.inr h)
    have hb := site_frameExit (siteAt f k _ h trivial) (maskLt f) fok.2.1
    have hnx := siteNext_frameExit (nextAt f k _ h trivial) (maskLt f) fok.2.1
    have pos := frameExitBytes_pos (m := (maskU8 f).val) fok.1
    have z := sitePlain f k _ h trivial
      (fun _ h' => by rcases h' with h' | h' <;> cases h' <;> exact fok.1) (fun _ _ h => by cases h) (fun _ h => by cases h)
    rw [maskEq]
    refine ⟨hb, X86PlainZone.mono z rfl (by unfold localEnd; omega), hnx⟩
  · intro f k h
    have hn := nonLocal_ret
    have z := zone1 f k _ h trivial (fun _ h => by rcases h with h | h <;> cases h)
      (fun _ _ h => by cases h) (fun _ h => by cases h)
    obtain ⟨e, r⟩ := z.2.1
    obtain ⟨c, -, -⟩ := z.2.2 _ (Nat.le_refl _) (by omega)
    exact ⟨site_ret (siteAt f k _ h trivial), e, r, c⟩
  · intro f k h
    have hn := nonLocal_trap
    exact site_trap (siteAt f k _ h trivial)
  · intro f k g n h hth hg
    have hn := nonLocal_callFunc g n
    obtain ⟨d, hb, ht⟩ := site_callFunc (siteAt f k _ h trivial) (thunkNone g hth hg)
    refine ⟨d, hb, by rw [ht, funcAddr], zone1 f k _ h trivial (fun _ h => by rcases h with h | h <;> cases h)
      (fun g' n' h' => by cases h'; exact ⟨hth, hg⟩) (fun _ h => by cases h),
      siteNext_callFunc (nextAt f k _ h trivial)⟩
  · intro f k g h hth hg
    have hn := nonLocal_tailJmpFunc g
    obtain ⟨d, hb, ht⟩ := site_tailJmpFunc (siteAt f k _ h trivial) (thunkNone g hth hg)
    exact ⟨d, hb, by rw [ht, funcAddr], zone1 f k _ h trivial (fun _ h => by rcases h with h | h <;> cases h)
      (fun _ _ h => by cases h) (fun _ h' => by cases h'; exact ⟨hth, hg⟩)⟩
  · intro f k r n h
    have hn := nonLocal_callInd r n
    obtain ⟨bs, hb, hd, hnx⟩ := site_callInd_next (siteAt f k _ h trivial) (nextAt f k _ h trivial)
    exact ⟨regLt f k r (.inl ⟨n, h⟩), bs, hb, hd, zone1 f k _ h trivial (fun _ h => by rcases h with h | h <;> cases h)
      (fun _ _ h => by cases h) (fun _ h => by cases h), hnx⟩
  · intro f k r h
    have hn := nonLocal_tailJmpInd r
    obtain ⟨bs, hb, hd⟩ := site_tailJmpInd (siteAt f k _ h trivial)
    exact ⟨regLt f k r (.inr h), bs, hb, hd, zone1 f k _ h trivial (fun _ h => by rcases h with h | h <;> cases h)
      (fun _ _ h => by cases h) (fun _ h => by cases h)⟩

end BeamcProofs.Top
