/-
**B0a: branches to external symbols on the ISA models** (Front B; META-IMAGE /
`ENC-EXTERN-RELOC`, lead's ruling 12-11).

The object's text is the pre-link image: a branch to an external symbol (a runtime thunk:
R-GROW's `beamrt_grow_stack_thunk`, `beamrt_yield_thunk`, `beamrt_apply_mfa_packed_thunk`) holds
a placeholder displacement that the linker fills in. Decoding it (as `x86LTS` / `a64LTS` do)
lands on an address that is not the thunk. Here the relocation table (`encode.Relocation`, the
extracted type the encoder returns: `CompiledProgram.relocs`, `f0-trace`'s RELOC rows) decides:

* **x86-64** (`X86PcRel32`, `offset` = the displacement field): an `E8` / `E9` whose field at
  `pc + 1` is a relocation goes to `externPc (pc + 1)` (the call pushes `pc + 5`, as on hardware);
* **AArch64** (`AArch64Call26`, `offset` = the instruction): a `b` / `bl` at a relocation goes
  to `externPc pc` (`bl` writes `x30 := pc + 4`);
* the displacement bytes are never read.

`externPc off = 2^64 + off` lies outside every code buffer the models fetch from (code addresses
are below `2^64`), so the model is stuck there: what happens at `externPc off` is the runtime
contract of the symbol at `off` (`RelocAtX86` / `RelocAtA64 relocs off S`), and that the linker resolves `S` to
that runtime function is `TCB-LINK`. One address per relocation site keeps the site (and through
`RelocAtX86` / `RelocAtA64`, the symbol) in the state without a symbol-to-number encoding.

Everywhere else `x86LTSR` / `a64LTSR` are `x86LTS` / `a64LTS`, except that they are **stuck** on
an instruction whose bytes hold any other relocation (`NoRelocIn`: a data reference, a
`jcc rel32`, a relocation of the wrong kind or addend), which would otherwise run on its
placeholder (fail-closed). Every existing run lemma lifts to the new models for runs that execute
neither (`x86LTSR_step_of` / `a64LTSR_step_of`, `x86LTSR_star_of` / `a64LTSR_star_of`). Instruction semantics
(`ExecX86` / `ExecA64`, the DiffFuzz executable steps) are unchanged.
-/
import BeamcProofs.Sim.MachToIsa.X86Det
import BeamcProofs.Sim.MachToIsa.A64Det
import BeamcProofs.Sim.MachToIsa.X86CallEmit
import BeamcProofs.Sim.MachToIsa.A64Run
import BeamcCore.Verify.Types

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

variable {dataAddr : String → Option (BitVec 64)}

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.A64 BeamcProofs.Spec.Mach

/-- The extracted relocation record (`beamc_core::encode::Relocation`). -/
abbrev Reloc := BeamcCore.Verify.encode.Relocation

/-- An x86-64 branch relocation to `S` whose displacement field is at `off`: `X86PcRel32` with
addend −4, so the linker makes the branch target exactly `S` (target = field + 4 + displacement,
displacement = `S` + addend − field). -/
def RelocAtX86 (relocs : List Reloc) (off : Nat) (S : String) : Prop :=
  ∃ r ∈ relocs, r.offset.val = off ∧ r.symbol = S ∧ r.kind = .X86PcRel32 ∧ r.addend.val = -4

/-- An AArch64 branch relocation to `S` at the `b` / `bl` at `off`: `AArch64Call26` with addend 0,
so the target is exactly `S`. -/
def RelocAtA64 (relocs : List Reloc) (off : Nat) (S : String) : Prop :=
  ∃ r ∈ relocs, r.offset.val = off ∧ r.symbol = S ∧ r.kind = .AArch64Call26 ∧ r.addend.val = 0

/-- Some x86-64 branch relocation sits at `off`. -/
def ExternSiteX86 (relocs : List Reloc) (off : Nat) : Prop := ∃ S, RelocAtX86 relocs off S

/-- Some AArch64 branch relocation sits at `off`. -/
def ExternSiteA64 (relocs : List Reloc) (off : Nat) : Prop := ∃ S, RelocAtA64 relocs off S

/-- The symbolic address of the external branch target of the relocation at `off`: outside
every code buffer. -/
def externPc (off : Nat) : Nat := 2 ^ 64 + off

/-- The width in bytes of the field a relocation of kind `k` patches (`Abs64`: 8; the PC-relative
and AArch64 kinds: 4). -/
def relocWidth : BeamcCore.Verify.encode.RelocKind → Nat
  | .X86PcRel32 => 4
  | .X86Pc32 => 4
  | .AArch64Call26 => 4
  | .AArch64AdrpPage21 => 4
  | .AArch64AddLo12 => 4
  | .Abs64 => 8

/-- Every relocated field is at least one byte wide. -/
theorem relocWidth_pos (k : BeamcCore.Verify.encode.RelocKind) : 1 ≤ relocWidth k := by
  cases k <;> decide

/-- No relocation of any kind patches a byte of `[pc, pc + len)`: every relocated field
`[offset, offset + width)` lies wholly before or after it. Any other relocated instruction (a
data reference, a `jcc rel32`, a relocation of the wrong kind or addend, a pc inside a patched
field) would be executed on its placeholder bytes, so the machines below are stuck there
(fail-closed). -/
def NoRelocIn (relocs : List Reloc) (pc len : Nat) : Prop :=
  ∀ r ∈ relocs, r.offset.val + relocWidth r.kind ≤ pc ∨ pc + len ≤ r.offset.val

/-! ## x86-64 -/

/-- An external `call rel32` / `jmp rel32` starts at `pc`. -/
def X86ExternAt (code : List Std.U8) (relocs : List Reloc) (pc : Nat) : Prop :=
  ExternSiteX86 relocs (pc + 1) ∧ pc + 5 ≤ code.length ∧
    (code[pc]? = some 232#u8 ∨ code[pc]? = some 233#u8)

/-- The step of an external branch: `call` pushes the return address `pc + 5` and goes to
`externPc (pc + 1)`; `jmp` only goes there. -/
inductive X86ExternStep (code : List Std.U8) : X86St → X86St → Prop
  | call {s : X86St} : code[s.pc]? = some 232#u8 →
      X86ExternStep code s (s.call 5 (externPc (s.pc + 1)))
  | jmp {s : X86St} : code[s.pc]? = some 233#u8 →
      X86ExternStep code s { s with pc := externPc (s.pc + 1) }

/-- **A literal's `lea r, [rip + d]` at `pc` on the linked image** (ISA-DATA-RELOC): its
displacement field (`pc + 3`) is an `X86Pc32` data relocation (addend −4) to `S`, linked at `a`
(`dataAddr S = some a`, `TCB-LINK` `LINK-DATA`), and no other relocation patches its seven bytes. The
linker writes `d` so that `pc + 7 + d` is `a`. -/
def X86DataLeaAt (code : List Std.U8) (relocs : List Reloc)
    (dataAddr : String → Option (BitVec 64)) (pc : Nat) (r : Std.U8) (a : BitVec 64) : Prop :=
  r.val < 16 ∧ ∃ (disp : BitVec 32) (S : String),
    X86BytesAt code pc (leaRipBytes r disp) ∧
    (∃ q ∈ relocs, q.offset.val = pc + 3 ∧ q.symbol = S ∧ q.kind = .X86Pc32 ∧ q.addend.val = -4) ∧
    dataAddr S = some a ∧
    ∀ rr ∈ relocs, (rr.offset.val = pc + 3 ∧ rr.symbol = S ∧ rr.kind = .X86Pc32 ∧
        rr.addend.val = -4) ∨
      rr.offset.val + relocWidth rr.kind ≤ pc ∨ pc + 7 ≤ rr.offset.val

/-- **The x86-64 machine over a pre-link code buffer, its relocations and the linked data
addresses.** An external branch goes to its symbol (`externPc`); a literal's `lea` writes its
symbol's linked address (`X86DataLeaAt`); any other relocated instruction is stuck. -/
def x86LTSR (code : List Std.U8) (relocs : List Reloc) (dataAddr : String → Option (BitVec 64)) :
    LTS where
  St := X86St
  step s e s' := e = none ∧
    ((X86ExternAt code relocs s.pc ∧ X86ExternStep code s s') ∨
     (¬ X86ExternAt code relocs s.pc ∧ ∃ bs i, X86BytesAt code s.pc bs ∧
       decodeX86 (bs.map (·.bv)) = some i ∧ NoRelocIn relocs s.pc bs.length ∧
       ExecX86 bs.length s i s') ∨
     (∃ r a, X86DataLeaAt code relocs dataAddr s.pc r a ∧
       s' = (s.write (r.bv.setWidth 4) a).adv 7))
  final _ _ := False

/-- The state type of the x86-64 machine over `code` and its relocations (`x86LTSR code relocs
dataAddr`'s `St`, which is `X86St` for every `dataAddr`), naming the image so that it stays
inferable from a model's type. -/
abbrev X86StOf (_code : List Std.U8) (_relocs : List Reloc) : Type := X86St

/-- A literal's `lea` is neither an external branch nor a relocation-free instruction: the
relocation-aware steps there are its data step only. -/
theorem not_extern_of_dataLea {code : List Std.U8} {relocs : List Reloc}
    {dataAddr : String → Option (BitVec 64)} {pc : Nat} {r : Std.U8} {a : BitVec 64}
    (h : X86DataLeaAt code relocs dataAddr pc r a) : ¬ X86ExternAt code relocs pc := by
  obtain ⟨-, disp, S, -, -, -, hall⟩ := h
  rintro ⟨⟨S', r1, hr1, ho1, -, hk1, -⟩, -⟩
  rcases hall r1 hr1 with ⟨ho, -, hk, -⟩ | h1 | h1
  · omega
  · rw [hk1] at h1; simp [relocWidth] at h1; omega
  · omega

/-- A literal's `lea` decodes at `pc`, inside the code, and starts with a `REX.W` byte. -/
theorem dataLea_decodes {code : List Std.U8} {relocs : List Reloc}
    {dataAddr : String → Option (BitVec 64)} {pc : Nat} {r : Std.U8} {a : BitVec 64}
    (h : X86DataLeaAt code relocs dataAddr pc r a) :
    ∃ bs i, X86BytesAt code pc bs ∧ decodeX86 (bs.map (·.bv)) = some i ∧ pc + 7 ≤ code.length ∧
      ∃ b : Std.U8, code[pc]? = some b ∧ b.bv &&& 0xF8#8 = 0x48#8 := by
  obtain ⟨-, disp, S, hb, -⟩ := h
  refine ⟨_, _, hb, lea_rip_decode r disp, ?_, ⟨rexByte true r 0#u8 0#u8⟩, ?_, rexByte_w_high r⟩
  · obtain ⟨pre, post, hc, hp⟩ := hb
    rw [hc]; simp [leaRipBytes, le32]; omega
  · obtain ⟨pre, post, hc, hp⟩ := hb
    rw [hc, ← hp]; simp [leaRipBytes]

theorem reloc_of_dataLea {code : List Std.U8} {relocs : List Reloc}
    {dataAddr : String → Option (BitVec 64)} {pc : Nat} {r : Std.U8} {a : BitVec 64}
    (h : X86DataLeaAt code relocs dataAddr pc r a) :
    ∀ bs i, X86BytesAt code pc bs → decodeX86 (bs.map (·.bv)) = some i →
      ¬ NoRelocIn relocs pc bs.length := by
  obtain ⟨-, disp, S, hb, ⟨q, hq, hoff, -, hkind, -⟩, -, -⟩ := h
  intro bs i hbs hd hno
  obtain ⟨rfl, -⟩ := x86_decode_boundary hbs hd hb (lea_rip_decode r disp)
  rw [leaRipBytes_length] at hno
  rcases hno q hq with h1 | h1
  · rw [hkind] at h1; simp [relocWidth] at h1; omega
  · omega

/-- The instruction decoded at `pc` (whatever its length) holds no relocation. -/
def X86NoRelocAt (code : List Std.U8) (relocs : List Reloc) (pc : Nat) : Prop :=
  ∀ bs i, X86BytesAt code pc bs → decodeX86 (bs.map (·.bv)) = some i →
    NoRelocIn relocs pc bs.length

theorem x86LTSR_step_of {code : List Std.U8} {relocs : List Reloc} {s s' : X86St}
    {e : Option Obs} (hn : ¬ X86ExternAt code relocs s.pc) (hr : X86NoRelocAt code relocs s.pc)
    (h : (x86LTS code).step s e s') :
    (x86LTSR code relocs dataAddr).step s e s' := by
  obtain ⟨he, bs, i, hb, hd, hx⟩ := h
  subst he
  exact ⟨rfl, Or.inr (Or.inl ⟨hn, bs, i, hb, hd, hr bs i hb hd, hx⟩)⟩

/-- Runs of `x86LTS` that never stand at an external branch nor execute a relocated instruction
are runs of `x86LTSR`. -/
theorem x86LTSR_star_of {code : List Std.U8} {relocs : List Reloc} {s t : (x86LTS code).St}
    (hn : ∀ u, Star (x86LTS code) s [] u → (∃ v, (x86LTS code).step u none v) →
      ¬ X86ExternAt code relocs u.pc ∧ X86NoRelocAt code relocs u.pc)
    (h : Star (x86LTS code) s [] t) :
    Star (x86LTSR code relocs dataAddr) s [] t := by
  generalize hl : ([] : List Obs) = tr at h
  induction h with
  | refl u => exact Star.refl _
  | @step u u' v e tr hst hrest ih =>
    obtain ⟨rfl, rfl⟩ : e = none ∧ tr = [] := by
      cases e with
      | none => simpa using hl.symm
      | some o => simp at hl
    have hstep := x86LTSR_step_of (relocs := relocs) (dataAddr := dataAddr) (hn u (Star.refl u) ⟨u', hst⟩).1
      (hn u (Star.refl u) ⟨u', hst⟩).2 hst
    have hrest' := ih (fun w hw hv => hn w (by simpa using Star.step hst hw) hv) rfl
    simpa using Star.step hstep hrest'

/-- An external `call rel32` at `s.pc` (`call32Bytes d` there, its field relocated). -/
theorem x86_extern_call_run {code : List Std.U8} {relocs : List Reloc} {s : X86St}
    {d : BitVec 32} (hb : X86BytesAt code s.pc (call32Bytes d))
    (hs : ExternSiteX86 relocs (s.pc + 1)) :
    Star (x86LTSR code relocs dataAddr) s [] (s.call 5 (externPc (s.pc + 1))) := by
  obtain ⟨pre, post, rfl, hpre⟩ := hb
  have h0 : (pre ++ call32Bytes d ++ post)[s.pc]? = some 232#u8 := by
    rw [← hpre]; simp [call32Bytes]
  have hlen : s.pc + 5 ≤ (pre ++ call32Bytes d ++ post).length := by
    simp [call32Bytes, le32]; omega
  exact star_one ⟨rfl, Or.inl ⟨⟨hs, hlen, Or.inl h0⟩, X86ExternStep.call h0⟩⟩

/-- An external `jmp rel32` at `s.pc`. -/
theorem x86_extern_jmp_run {code : List Std.U8} {relocs : List Reloc} {s : X86St}
    {d : BitVec 32} (hb : X86BytesAt code s.pc (jmp32Bytes d))
    (hs : ExternSiteX86 relocs (s.pc + 1)) :
    Star (x86LTSR code relocs dataAddr) s [] { s with pc := externPc (s.pc + 1) } := by
  obtain ⟨pre, post, rfl, hpre⟩ := hb
  have h0 : (pre ++ jmp32Bytes d ++ post)[s.pc]? = some 233#u8 := by
    rw [← hpre]; simp [jmp32Bytes]
  have hlen : s.pc + 5 ≤ (pre ++ jmp32Bytes d ++ post).length := by
    simp [jmp32Bytes, le32]; omega
  exact star_one ⟨rfl, Or.inl ⟨⟨hs, hlen, Or.inr h0⟩, X86ExternStep.jmp h0⟩⟩

/-- `x86LTSR` is deterministic wherever `x86LTS` is. -/
theorem x86LTSR_step_det {code : List Std.U8} {relocs : List Reloc}
    {dataAddr : String → Option (BitVec 64)} {s s₁ s₂ : X86St}
    {e₁ e₂ : Option Obs} (h₁ : (x86LTSR code relocs dataAddr).step s e₁ s₁)
    (h₂ : (x86LTSR code relocs dataAddr).step s e₂ s₂) (hn : ¬ X86NanSelfAt code s) : s₁ = s₂ := by
  obtain ⟨-, h₁⟩ := h₁
  obtain ⟨-, h₂⟩ := h₂
  rcases h₁ with ⟨ha, x₁⟩ | ⟨ha, x₁⟩ | ⟨r₁, a₁, hl₁, rfl⟩ <;>
    rcases h₂ with ⟨hb, x₂⟩ | ⟨hb, x₂⟩ | ⟨r₂, a₂, hl₂, rfl⟩
  · cases x₁ with
    | call c₁ => cases x₂ with
      | call _ => rfl
      | jmp c₂ => rw [c₁] at c₂; cases c₂
    | jmp c₁ => cases x₂ with
      | call c₂ => rw [c₁] at c₂; cases c₂
      | jmp _ => rfl
  · exact absurd ha hb
  · exact absurd ha (not_extern_of_dataLea hl₂)
  · exact absurd hb ha
  · obtain ⟨bs, i, hb₁, hd₁, -, hx₁⟩ := x₁
    obtain ⟨bs', i', hb₂, hd₂, -, hx₂⟩ := x₂
    exact x86_step_det ⟨rfl, bs, i, hb₁, hd₁, hx₁⟩ ⟨rfl, bs', i', hb₂, hd₂, hx₂⟩ hn
  · obtain ⟨bs, i, hb₁, hd₁, hno, -⟩ := x₁
    exact absurd hno (reloc_of_dataLea hl₂ bs i hb₁ hd₁)
  · exact absurd hb (not_extern_of_dataLea hl₁)
  · obtain ⟨bs, i, hb₂, hd₂, hno, -⟩ := x₂
    exact absurd hno (reloc_of_dataLea hl₁ bs i hb₂ hd₂)
  · obtain ⟨-, disp₁, S₁, hb₁, ⟨q₁, hq₁, hoff₁, hsym₁, hk₁, -⟩, ha₁, -⟩ := hl₁
    obtain ⟨-, disp₂, S₂, hb₂, -, ha₂, hall₂⟩ := hl₂
    obtain ⟨-, hi⟩ := x86_decode_boundary hb₁ (lea_rip_decode r₁ disp₁) hb₂ (lea_rip_decode r₂ disp₂)
    simp only [Inst.mk.injEq] at hi
    obtain ⟨-, -, -, hr, -⟩ := hi
    have hS : S₁ = S₂ := by
      rcases hall₂ q₁ hq₁ with ⟨-, h, -⟩ | h | h
      · rw [← hsym₁, h]
      · rw [hk₁] at h; simp [relocWidth] at h; omega
      · omega
    subst hS
    rw [ha₁, Option.some.injEq] at ha₂
    rw [hr, ha₂]

/-- No `x86LTSR` step leaves an external address. -/
theorem x86LTSR_stuck_extern {code : List Std.U8} {relocs : List Reloc}
    {dataAddr : String → Option (BitVec 64)} {s s' : X86St}
    {e : Option Obs} (hc : code.length ≤ 2 ^ 64) (off : Nat) (hpc : s.pc = externPc off) :
    ¬ (x86LTSR code relocs dataAddr).step s e s' := by
  rintro ⟨-, ⟨⟨-, hlen, -⟩, -⟩ | ⟨-, bs, i, ⟨pre, post, hcode, hpre⟩, hdec, -, -⟩ |
    ⟨r, a, ⟨-, disp, S, ⟨pre, post, hcode, hpre⟩, -⟩, -⟩⟩
  · simp [externPc] at hpc; omega
  · cases bs with
    | nil => simp [decodeX86] at hdec
    | cons b bs =>
      have : pre.length + 1 ≤ code.length := by rw [hcode]; simp
      simp [externPc] at hpc; omega
  · have : pre.length + 1 ≤ code.length := by rw [hcode]; simp [leaRipBytes]
    simp [externPc] at hpc; omega

/-! ## AArch64 -/

/-- An external `b` / `bl` is at `pc`. -/
def A64ExternAt (code : List Std.U8) (relocs : List Reloc) (pc : Nat) : Prop :=
  ExternSiteA64 relocs pc ∧ ∃ w, fetch32 code pc = some w ∧ w &&& 0x7C000000#32 = 0x14000000#32

/-- The step of an external branch: `b` goes to `externPc pc`; `bl` also writes
`x30 := pc + 4`. -/
inductive A64ExternStep (code : List Std.U8) : A64St → A64St → Prop
  | b {s : A64St} {w : BitVec 32} : fetch32 code s.pc = some w → w.getLsbD 31 = false →
      A64ExternStep code s { s with pc := externPc s.pc }
  | bl {s : A64St} {w : BitVec 32} : fetch32 code s.pc = some w → w.getLsbD 31 = true →
      A64ExternStep code s
        { s with pc := externPc s.pc, x := Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4)) }

/-- **The AArch64 machine over a pre-link code buffer and its relocations.** -/
def a64LTSR (code : List Std.U8) (relocs : List Reloc) : LTS where
  St := A64St
  step s e s' := e = none ∧
    ((A64ExternAt code relocs s.pc ∧ A64ExternStep code s s') ∨
     (¬ A64ExternAt code relocs s.pc ∧ NoRelocIn relocs s.pc 4 ∧ (a64LTS code).step s none s'))
  final _ _ := False

theorem a64LTSR_step_of {code : List Std.U8} {relocs : List Reloc} {s s' : A64St}
    {e : Option Obs} (hn : ¬ A64ExternAt code relocs s.pc) (hr : NoRelocIn relocs s.pc 4)
    (h : (a64LTS code).step s e s') :
    (a64LTSR code relocs).step s e s' := by
  have he : e = none := h.1
  subst he
  exact ⟨rfl, Or.inr ⟨hn, hr, h⟩⟩

/-- Runs of `a64LTS` that never stand at an external branch nor execute a relocated word are runs
of `a64LTSR`. -/
theorem a64LTSR_star_of {code : List Std.U8} {relocs : List Reloc} {s t : (a64LTS code).St}
    (hn : ∀ u, Star (a64LTS code) s [] u → (∃ v, (a64LTS code).step u none v) →
      ¬ A64ExternAt code relocs u.pc ∧ NoRelocIn relocs u.pc 4)
    (h : Star (a64LTS code) s [] t) :
    Star (a64LTSR code relocs) s [] t := by
  generalize hl : ([] : List Obs) = tr at h
  induction h with
  | refl u => exact Star.refl _
  | @step u u' v e tr hst hrest ih =>
    obtain ⟨rfl, rfl⟩ : e = none ∧ tr = [] := by
      cases e with
      | none => simpa using hl.symm
      | some o => simp at hl
    have hstep := a64LTSR_step_of (relocs := relocs) (hn u (Star.refl u) ⟨u', hst⟩).1
      (hn u (Star.refl u) ⟨u', hst⟩).2 hst
    have hrest' := ih (fun w hw hv => hn w (by simpa using Star.step hst hw) hv) rfl
    simpa using Star.step hstep hrest'

/-- An external `bl` at `s.pc`. -/
theorem a64_extern_bl_run {code : List Std.U8} {relocs : List Reloc} {s : A64St}
    {w : BitVec 32} (hc : CodeAt code s.pc [w]) (hw : w &&& 0xFC000000#32 = 0x94000000#32)
    (hs : ExternSiteA64 relocs s.pc) :
    Star (a64LTSR code relocs) s []
      { s with pc := externPc s.pc, x := Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4)) } := by
  have hf := codeAt_head hc
  have hm : w &&& 0x7C000000#32 = 0x14000000#32 := by
    rw [show (0x7C000000#32 : BitVec 32) = 0xFC000000#32 &&& 0x7C000000#32 by decide,
      ← BitVec.and_assoc, hw]
    decide
  have h31 : w.getLsbD 31 = true := by
    have := congrArg (fun v => v.getLsbD 31) hw
    simpa [BitVec.getLsbD_and] using this
  exact star_one ⟨rfl, Or.inl ⟨⟨hs, w, hf, hm⟩, A64ExternStep.bl hf h31⟩⟩

/-- An external `b` at `s.pc`. -/
theorem a64_extern_b_run {code : List Std.U8} {relocs : List Reloc} {s : A64St}
    {w : BitVec 32} (hc : CodeAt code s.pc [w]) (hw : w &&& 0xFC000000#32 = 0x14000000#32)
    (hs : ExternSiteA64 relocs s.pc) :
    Star (a64LTSR code relocs) s [] { s with pc := externPc s.pc } := by
  have hf := codeAt_head hc
  have hm : w &&& 0x7C000000#32 = 0x14000000#32 := by
    rw [show (0x7C000000#32 : BitVec 32) = 0xFC000000#32 &&& 0x7C000000#32 by decide,
      ← BitVec.and_assoc, hw]
    decide
  have h31 : w.getLsbD 31 = false := by
    have := congrArg (fun v => v.getLsbD 31) hw
    simpa [BitVec.getLsbD_and] using this
  exact star_one ⟨rfl, Or.inl ⟨⟨hs, w, hf, hm⟩, A64ExternStep.b hf h31⟩⟩

theorem fetch32_none_of_le {code : List Std.U8} {pc : Nat} (h : code.length ≤ pc) :
    fetch32 code pc = none := by
  simp [fetch32, List.getElem?_eq_none h]

/-- No `a64LTSR` step leaves an external address. -/
theorem a64LTSR_stuck_extern {code : List Std.U8} {relocs : List Reloc} {s s' : A64St}
    {e : Option Obs} (hc : code.length ≤ 2 ^ 64) (off : Nat) (hpc : s.pc = externPc off) :
    ¬ (a64LTSR code relocs).step s e s' := by
  have hn : fetch32 code s.pc = none :=
    fetch32_none_of_le (by rw [hpc]; simp only [externPc]; omega)
  rintro ⟨-, ⟨⟨-, w, hf, -⟩, -⟩ | ⟨-, -, -, w, i, hf, -, -⟩⟩ <;> rw [hn] at hf <;> cases hf

/-- `a64LTSR` is deterministic wherever `a64LTS` is. -/
theorem a64LTSR_step_det {code : List Std.U8} {relocs : List Reloc} {s s₁ s₂ : A64St}
    {e₁ e₂ : Option Obs} (h₁ : (a64LTSR code relocs).step s e₁ s₁)
    (h₂ : (a64LTSR code relocs).step s e₂ s₂) (hn : ¬ A64NanSelfAt code s) : s₁ = s₂ := by
  obtain ⟨-, h₁⟩ := h₁
  obtain ⟨-, h₂⟩ := h₂
  rcases h₁ with ⟨ha, x₁⟩ | ⟨ha, x₁⟩ <;> rcases h₂ with ⟨hb, x₂⟩ | ⟨hb, x₂⟩
  · cases x₁ with
    | b f₁ c₁ => cases x₂ with
      | b _ _ => rfl
      | bl f₂ c₂ => rw [f₁] at f₂; cases f₂; rw [c₁] at c₂; cases c₂
    | bl f₁ c₁ => cases x₂ with
      | b f₂ c₂ => rw [f₁] at f₂; cases f₂; rw [c₁] at c₂; cases c₂
      | bl _ _ => rfl
  · exact absurd ha hb
  · exact absurd hb ha
  · exact a64_step_det x₁.2 x₂.2 hn

end BeamcProofs.Sim
