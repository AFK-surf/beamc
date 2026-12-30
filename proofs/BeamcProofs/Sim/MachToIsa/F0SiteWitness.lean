/-
`ENC-STUB-BYTES` on the F0 instance (x86-64): the four steps of `module_info/0` that
`encode_function` emits through a setup site instead of `emit_op` (the encoder's `Step` record:
`STEP_SITES`), stated on the bytes the production encoder writes there (transcribed from its
output for this object; that the encoder emits them is the `ENC-STUB-BYTES` obligation) and evaluated
on the ISA model.

| step | Mach ops | site bytes | stub bytes |
|---|---|---|---|
| CallImm | `MovRI rsi imm` + `CallFunc <apply thunk>` | `call stub` | `movabs rsi, imm; jmp thunk` |
| Cmp | `CmpRI r0 0` | `test rax, rax` | — |
| Yield | `Store`* + `MovRR rdi r15` + `CallRt Yield` | `call stub` | `(mov [rsp+off], r)*; mov rdi, r15; jmp thunk` |
| Return | `MovRI r0 19` + `FrameExit 8` + `Ret` | `jmp stub` | `mov eax, 19; add rsp, 8; ret` |

Each lemma takes the bytes at the site and the stub as `X86BytesAt` premises, so it applies to
the image's `.text` once the slices are read off it (`objF0.text`, P3's `Top/F0/RunData.lean`);
the target of a site's `rel32` field (the stub, resolved by the encoder) is a premise
(`x86Target … = some …`). The call sites run on the pre-link machine (`x86LTSR`, B0a): the
stub's `jmp` field is a relocation to the thunk (`RelocAtX86`), so they end at `externPc` of that
field (neither the site's `call` nor the stub's first instruction holds a relocation); the return
site stays on `x86LTS` (it branches to no external symbol). The results are what the Mach ops do:
the register, flag and memory effects of the direct-branch encodings (`MovRI`, `CmpRI`, `MovRR`,
`FrameExit`, `Ret`) followed by the call / jump to the thunk; the return address a call site
pushes is the instruction after the site (`s.pc + 5`).
-/
import BeamcProofs.Sim.MachToIsa.X86GrowSite
import BeamcProofs.Sim.MachToIsa.X86Block

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0SiteWitness

variable {dataAddr : String → Option (BitVec 64)}

open BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Sim

/-! ## Cmp: `test rax, rax` for `CmpRI r0, 0` -/

def testRaxBytes : List Std.U8 := [0x48#u8, 0x85#u8, 0xC0#u8]

set_option maxRecDepth 8192 in
theorem decode_testRax :
    decodeX86 (testRaxBytes.map (·.bv)) = some ⟨0, true, [0x85], 0, some (.reg 0), []⟩ := by
  decide

/-- `test rax, rax` sets exactly the flags `cmp rax, 0` sets (`CmpRI r0 0` on the direct branch:
`x86SubFlags (r0) 0`) and changes nothing else. -/
theorem f0_x86_cmp_site {code : List Std.U8} {s : X86St}
    (hb : X86BytesAt code s.pc testRaxBytes) :
    Star (x86LTS code) s [] ({ s with flags := x86SubFlags (s.r 0) 0 }.adv 3) := by
  have h := x86_run_one hb decode_testRax (ExecX86.testRR (n := testRaxBytes.length))
  have hf : x86AluFlags .And (s.r (0 : BitVec 4).toNat) (s.r (0 : BitVec 4).toNat) =
      x86SubFlags (s.r 0) 0 := by
    rw [x86_logic_flags .And (.inl rfl)]
    simp [aluVal]
  rw [show testRaxBytes.length = 3 from rfl, hf] at h
  exact h

/-! ## Call sites: `call stub; stub: mov …; jmp thunk` -/

def movRdiR15Bytes : List Std.U8 := [0x4C#u8, 0x89#u8, 0xFF#u8]

theorem decode_movRdiR15 :
    decodeX86 (movRdiR15Bytes.map (·.bv)) = some ⟨0, true, [0x89], 15, some (.reg 7), []⟩ := by
  decide

/-- The 64-bit immediate `movabs` loads from its little-endian bytes. -/
def le64val (b0 b1 b2 b3 b4 b5 b6 b7 : Std.U8) : BitVec 64 :=
  b7.bv ++ b6.bv ++ b5.bv ++ b4.bv ++ b3.bv ++ b2.bv ++ b1.bv ++ b0.bv

/-- `movabs rsi, imm64` (`48 BE` + 8 immediate bytes). -/
def movabsRsiBytes (b0 b1 b2 b3 b4 b5 b6 b7 : Std.U8) : List Std.U8 :=
  [0x48#u8, 0xBE#u8, b0, b1, b2, b3, b4, b5, b6, b7]

theorem decode_movabsRsi (b0 b1 b2 b3 b4 b5 b6 b7 : Std.U8) :
    decodeX86 ((movabsRsiBytes b0 b1 b2 b3 b4 b5 b6 b7).map (·.bv)) =
      some ⟨0, true, [0xB8], 6, none, [b0.bv, b1.bv, b2.bv, b3.bv, b4.bv, b5.bv, b6.bv, b7.bv]⟩ := by
  have h := decode_rex_plusR 0x48#8 0xBE#8 [b0.bv, b1.bv, b2.bv, b3.bv, b4.bv, b5.bv, b6.bv, b7.bv]
    (by decide) (by decide) (by simp)
  exact h.trans (by rfl)

/-- A `CallImm` site (`MovRI rsi, imm` + `CallFunc` to the `apply_mfa_packed` thunk; the
immediate is the stub's, as the object carries it): the ISA reaches the thunk's relocation with
RSP − 8, the return address (the instruction after the site) at the new RSP, `rsi` = the
immediate, and the flags unchanged. An instance reads `b0 .. b7` off the image (the F0 stubs at
368 / 385 hold different MFAs). -/
theorem f0_x86_callImm_site {code : List Std.U8} {relocs : List Reloc} {s : X86St}
    {d d2 : BitVec 32} {stub : Nat} {b0 b1 b2 b3 b4 b5 b6 b7 : Std.U8}
    (hs : X86BytesAt code s.pc (call32Bytes d)) (ht : x86Target s.pc 5 d = some stub)
    (hl : NoRelocIn relocs s.pc 5) (hl2 : NoRelocIn relocs stub 10)
    (hstub : X86BytesAt code stub (movabsRsiBytes b0 b1 b2 b3 b4 b5 b6 b7 ++ jmp32Bytes d2))
    (hr : RelocAtX86 relocs (stub + 10 + 1) "beamrt_apply_mfa_packed_thunk") :
    ∃ t, Star (x86LTSR code relocs dataAddr) s [] t ∧ t.pc = externPc (stub + 10 + 1) ∧
      t.r = Function.update (Function.update s.r 4 (s.r 4 - 8)) 6
        (le64val b0 b1 b2 b3 b4 b5 b6 b7) ∧
      t.mem = s.mem.write64 (s.r 4 - 8) (BitVec.ofNat 64 (s.pc + 5)) ∧ t.flags = s.flags := by
  obtain ⟨u, hu, upc, ur, umem, uflags⟩ := x86R_callFunc_run (dataAddr := dataAddr) s d stub hl hs ht
  have hb1 : X86BytesAt code u.pc (movabsRsiBytes b0 b1 b2 b3 b4 b5 b6 b7) := by
    rw [upc]; exact bytesAt_left hstub
  have h2 := x86R_run_one (relocs := relocs) (dataAddr := dataAddr) (by rw [upc]; simpa [movabsRsiBytes] using hl2)
    (by simp [movabsRsiBytes]) hb1 (decode_movabsRsi b0 b1 b2 b3 b4 b5 b6 b7)
    (ExecX86.movRI (n := 10) (d := 6) (v := le64val b0 b1 b2 b3 b4 b5 b6 b7) rfl rfl)
  have hb2 : X86BytesAt code (u.pc + 10) (jmp32Bytes d2) := by
    have := bytesAt_right hstub; simpa [upc, movabsRsiBytes] using this
  have h3 := x86R_externJmp_run (dataAddr := dataAddr) ((u.write 6 (le64val b0 b1 b2 b3 b4 b5 b6 b7)).adv 10) d2
    (by simpa [X86St.adv, X86St.write] using hb2) (by simpa [X86St.adv, X86St.write, upc] using hr)
  refine ⟨_, x86_star_trans0 hu (x86_star_trans0 h2 h3), by simp [X86St.adv, X86St.write, upc],
    ?_, ?_, ?_⟩
  · simp only [X86St.adv, X86St.write, ur]; rfl
  · simp only [X86St.adv, X86St.write, umem]
  · simp only [X86St.adv, X86St.write, uflags]

/-! ## Spill stores before a runtime call: `mov [rsp + off], r` -/

/-- One spill store of a call stub, `mov [rsp + off], src` (`REX.W 89 /r`): its bytes, the
register it stores and its displacement from RSP (after the site's `call`). -/
structure X86Spill where
  bytes : List Std.U8
  src : BitVec 4
  off : BitVec 32

/-- `sp.bytes` decode to `mov [rsp + sp.off], sp.src`. -/
def X86Spill.Ok (sp : X86Spill) : Prop :=
  2 ≤ sp.bytes.length ∧
    decodeX86 (sp.bytes.map (·.bv)) = some ⟨0, true, [0x89], sp.src, some (.mem 4 sp.off), []⟩

instance (sp : X86Spill) : Decidable sp.Ok := inferInstanceAs (Decidable (_ ∧ _))

/-- The stub bytes of the spills, in order. -/
def spillBytes (sps : List X86Spill) : List Std.U8 := sps.flatMap (·.bytes)

/-- Memory after the spills, all with the registers `r` (a store writes no register):
`write64 (rsp + off) (r src)` in order. -/
def spillMem (r : Nat → BitVec 64) : Memory → List X86Spill → Memory
  | m, [] => m
  | m, sp :: sps => spillMem r (m.write64 (r 4 + sp.off.signExtend 64) (r sp.src.toNat)) sps

theorem noRelocIn_append {relocs : List Reloc} {pc a b : Nat} (h : NoRelocIn relocs pc (a + b)) :
    NoRelocIn relocs pc a ∧ NoRelocIn relocs (pc + a) b := by
  constructor <;> intro r hr <;> rcases h r hr with h | h <;> omega

/-- The spills run straight through (no relocation in their bytes): only the memory changes. -/
theorem x86R_spills_run {code : List Std.U8} {relocs : List Reloc} :
    ∀ (sps : List X86Spill) (s : X86St), (∀ sp ∈ sps, sp.Ok) →
      NoRelocIn relocs s.pc (spillBytes sps).length → X86BytesAt code s.pc (spillBytes sps) →
      Star (x86LTSR code relocs dataAddr) s []
        { s with mem := spillMem s.r s.mem sps, pc := s.pc + (spillBytes sps).length }
  | [], s, _, _, _ => by
    have e : ({ s with mem := spillMem s.r s.mem [], pc := s.pc + (spillBytes []).length } : X86St) = s := by
      cases s; simp [spillMem, spillBytes]
    rw [e]; exact Star.refl _
  | sp :: sps, s, hok, hn, hb => by
    obtain ⟨hlen, hd⟩ := hok sp (by simp)
    have hsplit : spillBytes (sp :: sps) = sp.bytes ++ spillBytes sps := by simp [spillBytes]
    rw [hsplit, List.length_append] at hn
    rw [hsplit] at hb
    obtain ⟨hn1, hn2⟩ := noRelocIn_append hn
    have h1 := x86R_run_one (relocs := relocs) (dataAddr := dataAddr) hn1 hlen (bytesAt_left hb) hd
      (ExecX86.store64 (n := sp.bytes.length) (s := s) (r := sp.src) (b := 4) (off := sp.off))
    have h2 := x86R_spills_run sps
      ({ s with mem := s.mem.write64 (s.addr 4 sp.off) (s.r sp.src.toNat) }.adv sp.bytes.length)
      (fun q hq => hok q (by simp [hq])) (by simpa [X86St.adv] using hn2)
      (by simpa [X86St.adv] using bytesAt_right hb)
    have h := x86_star_trans0 h1 h2
    simp only [X86St.adv, X86St.addr] at h
    simpa [hsplit, spillMem, Nat.add_assoc] using h

/-! ## Yield sites: `call stub; stub: (mov [rsp + off], r)*; mov rdi, r15; jmp thunk` -/

/-- A `Yield` site (`Store`s of live values to their frame slots, then `MovRR rdi, r15` +
`CallRt Yield`, through a stub): the ISA reaches the yield thunk with RSP − 8, the return
address at the new RSP, each spill's register stored at `[RSP + off]` (RSP after the `call`, so
a frame slot `k` is `off = k + 8`), `rdi` = `r15` (ctx), and the flags unchanged. `sps = []` is a stub without
spills (`module_info/0` in F0); an instance reads the spills off the image. -/
theorem f0_x86_yield_site {code : List Std.U8} {relocs : List Reloc} {s : X86St}
    {d d2 : BitVec 32} {stub : Nat} {sps : List X86Spill}
    (hs : X86BytesAt code s.pc (call32Bytes d)) (ht : x86Target s.pc 5 d = some stub)
    (hok : ∀ sp ∈ sps, sp.Ok)
    (hl : NoRelocIn relocs s.pc 5) (hl2 : NoRelocIn relocs stub ((spillBytes sps).length + 3))
    (hstub : X86BytesAt code stub (spillBytes sps ++ movRdiR15Bytes ++ jmp32Bytes d2))
    (hr : RelocAtX86 relocs (stub + (spillBytes sps).length + 3 + 1) "beamrt_yield_thunk") :
    ∃ t, Star (x86LTSR code relocs dataAddr) s [] t ∧
      t.pc = externPc (stub + (spillBytes sps).length + 3 + 1) ∧
      t.r = Function.update (Function.update s.r 4 (s.r 4 - 8)) 7 (s.r 15) ∧
      t.mem = spillMem (Function.update s.r 4 (s.r 4 - 8))
        (s.mem.write64 (s.r 4 - 8) (BitVec.ofNat 64 (s.pc + 5))) sps ∧ t.flags = s.flags := by
  obtain ⟨u, hu, upc, ur, umem, uflags⟩ := x86R_callFunc_run (dataAddr := dataAddr) s d stub hl hs ht
  obtain ⟨hn1, hn2⟩ := noRelocIn_append hl2
  have hsp := x86R_spills_run (dataAddr := dataAddr) sps u hok (by rw [upc]; exact hn1)
    (by rw [upc]; exact bytesAt_left (bytesAt_left hstub))
  set v : X86St := { u with mem := spillMem u.r u.mem sps, pc := u.pc + (spillBytes sps).length }
    with hv
  have hb1 : X86BytesAt code v.pc movRdiR15Bytes := by
    have := bytesAt_right (bytesAt_left hstub); simpa [hv, upc] using this
  have h2 := x86R_run_one (relocs := relocs) (dataAddr := dataAddr) (by simpa [hv, upc, movRdiR15Bytes] using hn2) (by decide) hb1
    decode_movRdiR15 (ExecX86.movRR (n := 3))
  have hb2 : X86BytesAt code (v.pc + 3) (jmp32Bytes d2) := by
    have := bytesAt_right hstub
    simpa [hv, upc, movRdiR15Bytes, Nat.add_assoc] using this
  have h3 := x86R_externJmp_run (dataAddr := dataAddr) ((v.write 7 (v.r 15)).adv 3) d2
    (by simpa [X86St.adv, X86St.write] using hb2)
    (by simpa [X86St.adv, X86St.write, hv, upc, Nat.add_assoc] using hr)
  refine ⟨_, x86_star_trans0 hu (x86_star_trans0 hsp (x86_star_trans0 h2 h3)),
    by simp [X86St.adv, X86St.write, hv, upc, Nat.add_assoc], ?_, ?_, ?_⟩
  · simp only [X86St.adv, X86St.write, hv, ur]
    funext k
    simp [Function.update]
  · simp only [X86St.adv, X86St.write, hv, ur, umem]
  · simp only [X86St.adv, X86St.write, hv, uflags]

/-! ## Return: `jmp stub; stub: mov eax, 19; add rsp, 8; ret` -/

def movEax19Bytes : List Std.U8 := [0xB8#u8, 0x13#u8, 0x00#u8, 0x00#u8, 0x00#u8]

theorem decode_movEax19 :
    decodeX86 (movEax19Bytes.map (·.bv)) = some ⟨0, false, [0xB8], 0, none, [0x13, 0, 0, 0]⟩ := by
  decide

/-- The return site of `module_info/0` (`MovRI r0 19` + `FrameExit 8` + `Ret`, through a shared
stub): the ISA ends at the return address on the stack after the frame (`[RSP + 8]`), with
`r0` = 19 and RSP + 16. -/
theorem f0_x86_return_site {code : List Std.U8} {s : X86St} {d : BitVec 32} {stub : Nat}
    (hs : X86BytesAt code s.pc (jmp32Bytes d)) (ht : x86Target s.pc 5 d = some stub)
    (hstub : X86BytesAt code stub (movEax19Bytes ++ frameExitBytes 8 0 ++ retBytes)) :
    ∃ t, Star (x86LTS code) s [] t ∧
      t.pc = (s.mem.read64 (s.r 4 + 8)).toNat ∧ t.r 0 = 19 ∧ t.r 4 = s.r 4 + 8 + 8 ∧
      (∀ k, k ≠ 0 → k ≠ 4 → t.r k = s.r k) ∧ t.mem = s.mem := by
  have h1 := x86_tailJmpFunc_run code s d stub hs ht
  set u : X86St := { s with pc := stub } with hu
  have hb1 : X86BytesAt code u.pc movEax19Bytes := bytesAt_left (bytesAt_left hstub)
  have h2 := x86_run_one hb1 decode_movEax19 (ExecX86.movRI (n := 5) (d := 0) (v := 19) rfl (by decide))
  set u2 := (u.write 0 19).adv 5 with hu2
  have hb2 : X86BytesAt code u2.pc (frameExitBytes 8 0) := by
    have := bytesAt_right (bytesAt_left hstub); simpa [hu2, hu, X86St.adv, X86St.write, movEax19Bytes] using this
  obtain ⟨u3, h3, u3pc, u3r, u3mem, -⟩ :=
    x86_frameExit_run code u2 8 0 (by decide) (by decide) (by decide) hb2
  have hb3 : X86BytesAt code u3.pc retBytes := by
    have := bytesAt_right hstub
    simp only [List.length_append, movEax19Bytes, List.length_cons, List.length_nil] at this
    rw [u3pc]
    show X86BytesAt code (stub + 5 + (frameExitBytes 8 0).length) retBytes
    have e : ∀ L : List U8, stub + (0 + 1 + 1 + 1 + 1 + 1 + L.length) = stub + 5 + L.length := by
      intro L; omega
    rw [e] at this; exact this
  obtain ⟨u4, h4, u4pc, u4r, u4mem, -⟩ := x86_ret_run code u3 hb3
  have r3 : u3.r = Function.update (Function.update s.r 0 19) 4 (s.r 4 + 8) := by
    rw [u3r]; simp [hu2, hu, X86St.adv, X86St.write, popRegs, x86CsrSaved]
  refine ⟨u4, x86_star_trans0 h1 (x86_star_trans0 h2 (x86_star_trans0 h3 h4)), ?_, ?_, ?_,
    fun k h0 h4' => ?_, ?_⟩
  · rw [u4pc, u3mem, r3]; simp [hu2, hu, X86St.adv, X86St.write]
  · rw [u4r, r3]; simp [Function.update]
  · rw [u4r, r3]; simp [Function.update]
  · rw [u4r, r3]; simp [Function.update, h0, h4']
  · rw [u4mem, u3mem]; simp [hu2, hu, X86St.adv, X86St.write]

end BeamcProofs.Sim.F0SiteWitness
