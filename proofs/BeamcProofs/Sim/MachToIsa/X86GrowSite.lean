/-
x86-64 `MachOp::GrowStack frame` on the production path (Front B V1.6b, ISA part).

Production `encode_function` never runs `emit_op`'s `GrowStack` arm: `cold_copies::Sites::sync`
marks a `GrowStack` cold and `native::setup::match_site` (`setup.rs:347`) emits it as a setup
site, a `call rel32` to a shared stub (`x64_setup::record`, `x64_setup.rs`), whose body is
`mov r10, frame` (`X86_GROW_FRAME`) and `jmp rel32` to `beamrt_grow_stack_thunk`
(`x64_setup::emit_stub`, `Setup::GrowStack`). The site and stub bytes are premises here: they are
`verify_encoded`'s expected bytes (`ENC-STUB-BYTES`, B2's `expected_stub`).

The machine is the pre-link one (`x86LTSR`, `ExternReloc.lean`, B0a): the stub's `jmp` field
is a relocation to `beamrt_grow_stack_thunk` (`RelocAtX86`), so the run ends at `externPc` of
that field; the site's `call` to the stub is resolved by the encoder (no relocation at its
field).

* `x86_grow_site_run`: from the site, `call` + `mov r10, frame` + `jmp` reach the thunk entry
  (`externPc off`, `RelocAtX86 relocs off "beamrt_grow_stack_thunk"`) with RSP − 8, the return
  address `pc + 5` at the new RSP, `r10 = frame`.
* `X86GrowThunk`: **trusted** — R-GROW (`proofs/README.md`) at the ISA level, for any process
  running compiled code, the portable service included (it is Rust-native but runs compiled code
  through `call_xentry`; a `GrowStack` its reservation cannot meet ends it with `system_limit` as
  any other process, `exports.rs` `exhaustion_ends_process`, `Caller::Compiled`), the behaviour of
  the runtime thunk (`asm_ctx.rs:3733-3758`, `naked_asm`, outside the extracted code) together
  with `beamrt_grow_stack` (`exports.rs:952-970`) when it returns.
* `x86_grow_resume`: site → thunk → back at `pc + 5` with RSP and the kept registers as before
  and memory changed only in the return-address slot, the two `ctx` words and runtime-owned
  memory.
* `x86GrowThunk_consistent`: a pair of ISA states satisfying the contract (R10: the contract
  cannot be instantiated on the real thunk in Lean; this shows it is not contradictory).
-/
import BeamcProofs.Sim.MachToIsa.X86Call
import BeamcProofs.Sim.MachToIsa.SpillReadWrite
import BeamcProofs.Sim.MachToIsa.ExternReloc

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

variable {dataAddr : String → Option (BitVec 64)}

open BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach

theorem x86_star_trans0 {L : LTS} {s1 s2 s3 : L.St} (h1 : Star L s1 [] s2) (h2 : Star L s2 [] s3) :
    Star L s1 [] s3 := by
  simpa using Star.trans h1 h2

/-- An instruction of at least 2 bytes with no relocation in them is not an external branch
(whose relocation is at `pc + 1`). -/
theorem not_x86ExternAt_of_noReloc {code : List Std.U8} {relocs : List Reloc} {pc len : Nat}
    (h : NoRelocIn relocs pc len) (hl : 2 ≤ len) : ¬ X86ExternAt code relocs pc := by
  rintro ⟨⟨S, r, hr, ho, -⟩, -⟩
  rcases h r hr with h1 | h1 <;> omega

/-- One instruction at `s.pc` (at least 2 bytes, none of them relocated) steps `x86LTSR` as it
steps `x86LTS`. -/
theorem x86R_run_one {code : List Std.U8} {relocs : List Reloc} {s s' : X86St} {bs : List Std.U8}
    {i : Inst} (hn : NoRelocIn relocs s.pc bs.length) (hl : 2 ≤ bs.length)
    (hf : X86BytesAt code s.pc bs)
    (hd : decodeX86 (bs.map (·.bv)) = some i) (hx : ExecX86 bs.length s i s') :
    Star (x86LTSR code relocs dataAddr) s [] s' :=
  star_one ⟨rfl, Or.inr (Or.inl ⟨not_x86ExternAt_of_noReloc hn hl, bs, i, hf, hd, hn, hx⟩)⟩

/-- A `call rel32` the encoder resolved (to `t`, no relocation in its bytes), on `x86LTSR`. -/
theorem x86R_callFunc_run {code : List Std.U8} {relocs : List Reloc} (s : X86St) (d : BitVec 32)
    (t : Nat) (hn : NoRelocIn relocs s.pc 5)
    (hb : X86BytesAt code s.pc (call32Bytes d))
    (ht : x86Target s.pc 5 d = some t) :
    ∃ u, Star (x86LTSR code relocs dataAddr) s [] u ∧ u.pc = t ∧
      u.r = Function.update s.r 4 (s.r 4 - 8) ∧
      u.mem = s.mem.write64 (s.r 4 - 8) (BitVec.ofNat 64 (s.pc + 5)) ∧ u.flags = s.flags := by
  refine ⟨s.call 5 t, x86R_run_one (by rw [call32Bytes_length]; exact hn)
    (by rw [call32Bytes_length]; decide) hb (decode_call32 d) (x86_call32_exec s d t ht), rfl,
    ?_, rfl, rfl⟩
  simp [X86St.call, X86St.write]

/-- An external `jmp rel32` whose field is a relocation to `S`: `pc := externPc` of the field,
nothing else changes. -/
theorem x86R_externJmp_run {code : List Std.U8} {relocs : List Reloc} (s : X86St) (d : BitVec 32)
    {S : String} (hb : X86BytesAt code s.pc (jmp32Bytes d))
    (hr : RelocAtX86 relocs (s.pc + 1) S) :
    Star (x86LTSR code relocs dataAddr) s [] { s with pc := externPc (s.pc + 1) } :=
  x86_extern_jmp_run hb ⟨S, hr⟩

/-- The 8 bytes of the word at `p`, by address value (the word does not wrap). -/
def InWord (p a : BitVec 64) : Prop := p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 8

/-- Registers the grow thunk keeps (R-GROW): the SysV argument registers it saves around the
call (`rdi rsi rdx rcx r8 r9`), the callee-saved registers the Rust helper preserves (`rbx rbp
r12 r13 r14 r15`: CSRs, heap top, reds, `ctx`). Clobbered: `rax r10 r11` and the FP registers. -/
def x86GrowKept : List Nat := [7, 6, 2, 1, 8, 9, 3, 5, 12, 13, 14, 15]

/-- **R-GROW at the ISA level (trusted).** `t` is the state at the thunk entry (`r10` = frame,
the return address on top of the stack); `t'` the state when it returns. `ctx` is the
`ProcessCtx` address, `offLimit` / `offSaved` the offsets of `stack_limit` / `saved_sp`, `owned`
the memory the runtime owns (the scheduler's OS stack; its separation from the process's memory
is R-RT-SEPARATED), `lo` the lowest value `stack_limit` may take (`stack_lo + STACK_GUARD`). -/
structure X86GrowThunk (ctx : BitVec 64) (offLimit offSaved frame lo : Nat)
    (owned : BitVec 64 → Prop) (t t' : X86St) : Prop where
  /-- Returns to the address on top of the stack (`push r11; ret`, `asm_ctx.rs:3756-3757`). -/
  ret : t'.pc = (t.mem.read64 (t.r 4)).toNat
  /-- Pops it (`mov rsp, [r15 + saved_sp]` restores the entry RSP, then `push r11; ret`). -/
  sp : t'.r 4 = t.r 4 + 8
  keep : ∀ r ∈ x86GrowKept, t'.r r = t.r r
  /-- Memory changes only in `stack_limit`, `saved_sp` and runtime-owned memory. -/
  mem : ∀ a, t'.mem a ≠ t.mem a →
    InWord (ctx + BitVec.ofNat 64 offLimit) a ∨ InWord (ctx + BitVec.ofNat 64 offSaved) a ∨ owned a
  /-- `stack_limit` drops by at least `frame` rounded up to 16 (`exports.rs:911`) … -/
  lower : (t'.mem.read64 (ctx + BitVec.ofNat 64 offLimit)).toNat + (frame + 15) / 16 * 16 ≤
    (t.mem.read64 (ctx + BitVec.ofNat 64 offLimit)).toNat
  /-- … and stays at or above `stack_lo + STACK_GUARD` (`exports.rs:887-888`). -/
  guard : lo ≤ (t'.mem.read64 (ctx + BitVec.ofNat 64 offLimit)).toNat

/-- The site and stub bytes (`ENC-STUB-BYTES`): `call rel32` at the site to `stub`; at `stub`,
a `mov r10, imm` (any encoding `mov_ri` produces: `movImm` gives `r10`, `frame`) then
`jmp rel32` whose field is a relocation to `beamrt_grow_stack_thunk`. Neither the site's
`call` nor the stub's `mov` holds a relocation (`hlocal`, `hmovLocal`). -/
structure X86GrowBytes (code : List Std.U8) (relocs : List Reloc) (site frame stub : Nat) where
  d : BitVec 32
  hcall : X86BytesAt code site (call32Bytes d)
  hstub : x86Target site 5 d = some stub
  hlocal : NoRelocIn relocs site 5
  bs : List Std.U8
  hmovLocal : NoRelocIn relocs stub bs.length
  hmovLen : 2 ≤ bs.length
  i : Inst
  d2 : BitVec 32
  hbytes : X86BytesAt code stub (bs ++ jmp32Bytes d2)
  hdec : decodeX86 (bs.map (·.bv)) = some i
  hpfx : i.pfx = 0
  hmov : movImm i = some (10, BitVec.ofNat 64 frame)
  hthunk : RelocAtX86 relocs (stub + bs.length + 1) "beamrt_grow_stack_thunk"

/-- From the site to the thunk entry: `externPc off`, `off` the relocated `jmp` field. -/
theorem x86_grow_site_run {code : List Std.U8} {relocs : List Reloc} {s : X86St} {frame stub : Nat}
    (b : X86GrowBytes code relocs s.pc frame stub) :
    ∃ t off, Star (x86LTSR code relocs dataAddr) s [] t ∧ t.pc = externPc off ∧
      RelocAtX86 relocs off "beamrt_grow_stack_thunk" ∧
      t.r = Function.update (Function.update s.r 4 (s.r 4 - 8)) 10 (BitVec.ofNat 64 frame) ∧
      t.mem = s.mem.write64 (s.r 4 - 8) (BitVec.ofNat 64 (s.pc + 5)) := by
  obtain ⟨u, hu, upc, ur, umem, -⟩ := x86R_callFunc_run (dataAddr := dataAddr) s b.d stub b.hlocal b.hcall b.hstub
  have hb1 : X86BytesAt code u.pc b.bs := by rw [upc]; exact bytesAt_left b.hbytes
  have h2 := x86R_run_one (relocs := relocs) (dataAddr := dataAddr) (by rw [upc]; exact b.hmovLocal) b.hmovLen hb1 b.hdec
    (ExecX86.movRI (n := b.bs.length) b.hpfx b.hmov)
  set u2 := (u.write 10 (BitVec.ofNat 64 frame)).adv b.bs.length with hu2
  have hb2 : X86BytesAt code u2.pc (jmp32Bytes b.d2) := by
    have := bytesAt_right b.hbytes
    simpa [hu2, X86St.adv, X86St.write, upc] using this
  have u2pc : u2.pc = stub + b.bs.length := by simp [hu2, X86St.adv, X86St.write, upc]
  have hr : RelocAtX86 relocs (u2.pc + 1) "beamrt_grow_stack_thunk" := by
    rw [u2pc]; exact b.hthunk
  have h3 := x86R_externJmp_run (dataAddr := dataAddr) u2 b.d2 hb2 hr
  refine ⟨{ u2 with pc := externPc (u2.pc + 1) }, u2.pc + 1,
    x86_star_trans0 hu (x86_star_trans0 h2 h3), rfl, hr, ?_, ?_⟩
  · simp only [hu2, X86St.adv, X86St.write, ur]
    rfl
  · simp only [hu2, X86St.adv, X86St.write, umem]

/-- **Site → thunk → resume.** With the thunk satisfying `X86GrowThunk`, the ISA is back at the
instruction after the site call (`pc + 5`, the next op), RSP as before, every kept register as
before, and memory changed only in the return-address slot `[RSP − 8, RSP)`, the `stack_limit` /
`saved_sp` words and runtime-owned memory; `stack_limit` lowered as R-GROW says. -/
theorem x86_grow_resume {code : List Std.U8} {relocs : List Reloc} {s : X86St} {frame stub : Nat}
    {ctx : BitVec 64} {offLimit offSaved lo : Nat} {owned : BitVec 64 → Prop}
    (b : X86GrowBytes code relocs s.pc frame stub) (hpc : s.pc + 5 < 2 ^ 64) :
    ∃ t off, Star (x86LTSR code relocs dataAddr) s [] t ∧ t.pc = externPc off ∧
      RelocAtX86 relocs off "beamrt_grow_stack_thunk" ∧
      t.mem = s.mem.write64 (s.r 4 - 8) (BitVec.ofNat 64 (s.pc + 5)) ∧
      ∀ t', X86GrowThunk ctx offLimit offSaved frame lo owned t t' →
        t'.pc = s.pc + 5 ∧ t'.r 4 = s.r 4 ∧ (∀ r ∈ x86GrowKept, t'.r r = s.r r) ∧
        (∀ a, t'.mem a ≠ s.mem a →
          (∃ k < 8, a = s.r 4 - 8 + BitVec.ofNat 64 k) ∨
          InWord (ctx + BitVec.ofNat 64 offLimit) a ∨ InWord (ctx + BitVec.ofNat 64 offSaved) a ∨
          owned a) ∧
        (t'.mem.read64 (ctx + BitVec.ofNat 64 offLimit)).toNat + (frame + 15) / 16 * 16 ≤
          (t.mem.read64 (ctx + BitVec.ofNat 64 offLimit)).toNat ∧
        lo ≤ (t'.mem.read64 (ctx + BitVec.ofNat 64 offLimit)).toNat := by
  obtain ⟨t, off, ht, tpc, hrel, tr, tmem⟩ := x86_grow_site_run (dataAddr := dataAddr) b
  refine ⟨t, off, ht, tpc, hrel, tmem, fun t' c => ⟨?_, ?_, fun r hr => ?_, fun a ha => ?_, c.lower, c.guard⟩⟩
  · rw [c.ret, tmem, tr]
    simp only [Function.update_of_ne (show (4 : Nat) ≠ 10 by decide), Function.update_self,
      Memory.read64_write64_same, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hpc
  · rw [c.sp, tr]
    simp only [Function.update_of_ne (show (4 : Nat) ≠ 10 by decide), Function.update_self]
    exact sub_add_cancel _ _
  · rw [c.keep r hr, tr]
    have h10 : r ≠ 10 := by simp [x86GrowKept] at hr; omega
    have h4 : r ≠ 4 := by simp [x86GrowKept] at hr; omega
    simp only [Function.update_of_ne h10, Function.update_of_ne h4]
  · by_cases hs : t'.mem a = t.mem a
    · left
      rw [hs, tmem] at ha
      by_contra hk
      push Not at hk
      exact ha (write64_byte_outside _ _ _ _ hk)
    · right
      exact c.mem a hs

/-- **R10 consistency witness**: a thunk entry / return pair satisfying `X86GrowThunk` (frame 16,
`stack_limit` 4096 → 2048 at `ctx + 0`, nothing runtime-owned). The contract itself is not
instantiated on the real thunk: it is beamrt's `naked_asm`, outside the extracted code. -/
theorem x86GrowThunk_consistent (fl : X86Flags) :
    ∃ t t', X86GrowThunk 0x100000 0 8 16 0 (fun _ => False) t t' := by
  let ra : BitVec 64 := 0x2000
  let sp : BitVec 64 := 0x8000
  let m0 : Memory := (Memory.write64 (fun _ => 0) sp ra).write64 0x100000 4096
  let t : X86St := { pc := 0x3000, r := (fun i => if i = 4 then sp else 0), flags := fl, mem := m0 }
  let t' : X86St := { pc := ra.toNat, r := (fun i => if i = 4 then sp + 8 else 0), flags := fl, mem := m0.write64 0x100000 2048 }
  refine ⟨t, t', ⟨?_, ?_, fun r hr => ?_, fun a ha => ?_, ?_, ?_⟩⟩
  · show ra.toNat = (m0.read64 sp).toNat
    rw [show m0.read64 sp = ra by
      simp only [m0]
      rw [read64_write64_far _ _ _ _ (by unfold Far; decide), Memory.read64_write64_same]]
  · show (if (4 : Nat) = 4 then sp + 8 else 0) = (if (4 : Nat) = 4 then sp else 0) + 8
    simp
  · have : r ≠ 4 := by simp [x86GrowKept] at hr; omega
    show (if r = 4 then sp + 8 else 0) = (if r = 4 then sp else 0)
    simp [this]
  · left
    by_contra hk
    apply ha
    apply write64_byte_outside
    intro i hi he
    apply hk
    subst he
    unfold InWord
    have h0 : ((0x100000 : BitVec 64) + BitVec.ofNat 64 0).toNat = 0x100000 := by decide
    have hi' : ((0x100000 : BitVec 64) + BitVec.ofNat 64 i).toNat = 0x100000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (0x100000 : BitVec 64).toNat = 0x100000 from rfl,
        Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h0, hi']
    omega
  · show (Memory.read64 (m0.write64 0x100000 2048) (0x100000 + BitVec.ofNat 64 0)).toNat +
      (16 + 15) / 16 * 16 ≤ (m0.read64 (0x100000 + BitVec.ofNat 64 0)).toNat
    simp only [m0, show (0x100000 : BitVec 64) + BitVec.ofNat 64 0 = 0x100000 by decide,
      Memory.read64_write64_same]
    decide
  · exact Nat.zero_le _

end BeamcProofs.Sim
