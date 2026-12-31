/-
AArch64 `GrowStack` on the production path refines `MachEv`'s runtime-call edge with the `.grow`
row (Front B V1.6b).

Production `encode_function` (`aarch64.rs:1306-1318`) emits a `GrowStack` as
`a64_setup::emit_grow_stack`: `mov x10, x30` (`A64_GROW_LINK`) and `bl` to a shared stub whose
body is `mov x9, frame` (`A64_GROW_FRAME`, a `mov_imm` sequence) and `b` to
`beamrt_grow_stack_thunk`. The site words and the stub are premises (`ENC-STUB-BYTES`, B2's
`expected_stub`); the stub's *effect* (`mov_imm x9, frame; b thunk`) is assumed as `A64GrowStub`,
not derived from its bytes (on x86-64 the stub run is proved from `X86GrowBytes`).

The machine is the pre-link one (`a64LTSR`, `ExternReloc.lean`, B0a): the stub's `b` is a
relocation to `beamrt_grow_stack_thunk` (`RelocAtA64`), so the thunk entry is `externPc` of it;
the site's two words hold no relocation (`A64GrowSite.hlocal`).

The thunk (`asm_ctx.rs:3762-3786`, `naked_asm`) saves `x0..x7`, `x30` and `x10` on the OS stack,
calls `beamrt_grow_stack`, reloads them (the return address into `x17`, the original link into
`x30`), restores SP from `ctx.saved_sp` and returns with `br x17`. `A64GrowThunk` states that
(**trusted**, R-GROW); `a64GrowThunk_consistent` shows it is not contradictory (R10: the real thunk
cannot be instantiated in Lean).
-/
import BeamcProofs.Sim.MachToIsa.X86GrowMachEv
import BeamcProofs.Sim.MachToIsa.A64Call

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv

variable {W : Type}

/-- Registers the AArch64 grow thunk keeps: `x0..x7` (saved and reloaded), and the AAPCS64
callee-saved `x19..x29` (CSRs, heap top `x26`, reds `x27`, `ctx` `x28`, `x29`). `x30` comes back
as the original link (`A64GrowThunk.lr`); `x9 x10 x11 x16 x17` and the FP registers are
clobbered. -/
def a64GrowKept : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]

/-- **R-GROW at the ISA level, AArch64 (trusted).** `t`: the thunk entry (`x30` = the return
address of the site's `bl`, `x10` = the original link, `x9` = frame); `t'`: its return. -/
structure A64GrowThunk (ctx : BitVec 64) (offLimit offSaved frame lo : Nat)
    (owned : BitVec 64 → Prop) (t t' : A64St) : Prop where
  ret : t'.pc = (t.x 30).toNat
  sp : t'.sp = t.sp
  lr : t'.x 30 = t.x 10
  keep : ∀ r ∈ a64GrowKept, t'.x r = t.x r
  mem : ∀ a, t'.mem a ≠ t.mem a →
    InWord (ctx + BitVec.ofNat 64 offLimit) a ∨ InWord (ctx + BitVec.ofNat 64 offSaved) a ∨ owned a
  lower : (t'.mem.read64 (ctx + BitVec.ofNat 64 offLimit)).toNat + (frame + 15) / 16 * 16 ≤
    (t.mem.read64 (ctx + BitVec.ofNat 64 offLimit)).toNat
  guard : lo ≤ (t'.mem.read64 (ctx + BitVec.ofNat 64 offLimit)).toNat

/-- The shared stub (`ENC-STUB-BYTES`): from its entry, `mov x9, frame` then `b` at `off`, a
relocation to `beamrt_grow_stack_thunk`; only `x9` and the pc change. -/
def A64GrowStub (code : List Std.U8) (relocs : List Reloc) (stub frame off : Nat) : Prop :=
  RelocAtA64 relocs off "beamrt_grow_stack_thunk" ∧
  ∀ u : A64St, u.pc = stub → ∃ u', Star (a64LTSR code relocs) u [] u' ∧ u'.pc = externPc off ∧
    u'.x = Function.update u.x 9 (BitVec.ofNat 64 frame) ∧ u'.sp = u.sp ∧ u'.mem = u.mem

/-- The site words (`ENC-STUB-BYTES`): `mov x10, x30` (`orr x10, xzr, x30`) and `bl stub`. -/
structure A64GrowSite (code : List Std.U8) (relocs : List Reloc) (site stub : Nat) where
  w1 : BitVec 32
  w2 : BitVec 32
  imm : BitVec 26
  hc : CodeAt code site [w1, w2]
  hd1 : decodeA64 w1 = some (.logicReg 1 0 10 31 30 0)
  hd2 : decodeA64 w2 = some (.branch true imm)
  ht : brTarget (site + 4) imm.toInt = some stub
  hlocal : NoRelocIn relocs site 8

theorem a64_mov_x10_x30 {code : List Std.U8} {s : A64St} {w : BitVec 32}
    (hc : CodeAt code s.pc [w]) (hd : decodeA64 w = some (.logicReg 1 0 10 31 30 0)) :
    Star (a64LTS code) s [] { s with pc := s.pc + 4, x := Function.update s.x 10 (s.x 30) } :=
  star_eq (star_one (a64_step (codeAt_head hc) hd ExecA64.logicReg)) (by
    simp [A64St.wz, A64St.adv, A64St.rz, logicOp, shiftReg]; rfl)

/-- A word with no relocation in it is not an external branch. -/
theorem not_a64ExternAt_of_noReloc {code : List Std.U8} {relocs : List Reloc} {pc : Nat}
    (h : NoRelocIn relocs pc 4) : ¬ A64ExternAt code relocs pc := by
  rintro ⟨⟨S, r, hr, ho, -⟩, -⟩
  have := relocWidth_pos r.kind
  rcases h r hr with h1 | h1 <;> omega

/-- `mov x10, x30` on `a64LTSR` (no relocation in it). -/
theorem a64R_mov_x10_x30 {code : List Std.U8} {relocs : List Reloc} {s : A64St} {w : BitVec 32}
    (hn : NoRelocIn relocs s.pc 4)
    (hc : CodeAt code s.pc [w]) (hd : decodeA64 w = some (.logicReg 1 0 10 31 30 0)) :
    Star (a64LTSR code relocs) s []
      { s with pc := s.pc + 4, x := Function.update s.x 10 (s.x 30) } :=
  star_eq (star_one (a64LTSR_step_of (not_a64ExternAt_of_noReloc hn) hn
    (a64_step (codeAt_head hc) hd ExecA64.logicReg))) (by
    simp [A64St.wz, A64St.adv, A64St.rz, logicOp, shiftReg]; rfl)

/-- A `bl` the encoder resolved (to `t`, no relocation at it), on `a64LTSR`. -/
theorem a64R_bl_run {code : List Std.U8} {relocs : List Reloc} {s : A64St} {w : BitVec 32}
    {imm26 : BitVec 26} {t : Nat} (hn : NoRelocIn relocs s.pc 4)
    (hc : CodeAt code s.pc [w]) (hd : decodeA64 w = some (.branch true imm26))
    (ht : brTarget s.pc imm26.toInt = some t) :
    Star (a64LTSR code relocs) s []
      { s with pc := t, x := Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4)) } :=
  star_eq (star_one (a64LTSR_step_of (not_a64ExternAt_of_noReloc hn) hn
    (a64_step (codeAt_head hc) hd (ExecA64.branchLink ht)))) (by
    simp only [A64St.wz, if_neg (show (30 : Reg) ≠ 31 by decide)]; rfl)

/-- Site → stub → thunk entry (`externPc off`) → resume (AArch64). -/
theorem a64_grow_resume {code : List Std.U8} {relocs : List Reloc} {s : A64St}
    {frame stub off : Nat}
    {ctx : BitVec 64} {offLimit offSaved lo : Nat} {owned : BitVec 64 → Prop}
    (b : A64GrowSite code relocs s.pc stub) (hstub : A64GrowStub code relocs stub frame off)
    (hpc : s.pc + 8 < 2 ^ 64) :
    ∃ t, Star (a64LTSR code relocs) s [] t ∧ t.pc = externPc off ∧
      RelocAtA64 relocs off "beamrt_grow_stack_thunk" ∧ t.mem = s.mem ∧
      ∀ t', A64GrowThunk ctx offLimit offSaved frame lo owned t t' →
        t'.pc = s.pc + 8 ∧ t'.sp = s.sp ∧ t'.x 30 = s.x 30 ∧
        (∀ r ∈ a64GrowKept, t'.x r = s.x r) ∧
        (∀ a, t'.mem a ≠ s.mem a →
          InWord (ctx + BitVec.ofNat 64 offLimit) a ∨ InWord (ctx + BitVec.ofNat 64 offSaved) a ∨
            owned a) ∧
        (t'.mem.read64 (ctx + BitVec.ofNat 64 offLimit)).toNat + (frame + 15) / 16 * 16 ≤
          (s.mem.read64 (ctx + BitVec.ofNat 64 offLimit)).toNat ∧
        lo ≤ (t'.mem.read64 (ctx + BitVec.ofNat 64 offLimit)).toNat := by
  have h1 := a64R_mov_x10_x30 (fun r hr => by rcases b.hlocal r hr with h | h <;> omega)
    (codeAt_head1 b.hc) b.hd1
  set u1 : A64St := { s with pc := s.pc + 4, x := Function.update s.x 10 (s.x 30) } with hu1
  have hc2 : CodeAt code u1.pc [b.w2] := by
    have := (codeAt_append (ws1 := [b.w1]) (ws2 := [b.w2]) b.hc).2
    simpa [hu1] using this
  have h2 := a64R_bl_run (relocs := relocs) (fun r hr => by
    rcases b.hlocal r hr with h | h <;> simp [hu1] <;> omega) hc2 b.hd2
    (t := stub) (by simpa [hu1] using b.ht)
  obtain ⟨u3, h3, u3pc, u3x, u3sp, u3mem⟩ :=
    hstub.2 { u1 with pc := stub, x := Function.update u1.x 30 (BitVec.ofNat 64 (u1.pc + 4)) } rfl
  refine ⟨u3, star_trans0 h1 (star_trans0 h2 h3), u3pc, hstub.1, by rw [u3mem], fun t' c => ?_⟩
  have x30 : u3.x 30 = BitVec.ofNat 64 (s.pc + 8) := by
    rw [u3x]; simp [hu1, Function.update]
  have x10 : u3.x 10 = s.x 30 := by rw [u3x]; simp [hu1, Function.update]
  have xr : ∀ r ∈ a64GrowKept, u3.x r = s.x r := by
    intro r hr
    have h9 : r ≠ 9 := by simp [a64GrowKept] at hr; omega
    have h10 : r ≠ 10 := by simp [a64GrowKept] at hr; omega
    have h30 : r ≠ 30 := by simp [a64GrowKept] at hr; omega
    rw [u3x]; simp [hu1, Function.update, h9, h10, h30]
  refine ⟨?_, ?_, ?_, fun r hr => ?_, fun a ha => ?_, ?_, c.guard⟩
  · rw [c.ret, x30, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hpc
  · rw [c.sp, u3sp]
  · rw [c.lr, x10]
  · rw [c.keep r hr, xr r hr]
  · have : u3.mem = s.mem := by rw [u3mem]
    rw [← this] at ha
    exact c.mem a ha
  · have : u3.mem = s.mem := by rw [u3mem]
    have := c.lower; rwa [‹u3.mem = s.mem›] at this

/-- **R10 consistency witness** for `A64GrowThunk` (frame 16, `stack_limit` 4096 → 2048 at
`ctx + 0`, nothing runtime-owned). -/
theorem a64GrowThunk_consistent (fl : NZCV) :
    ∃ t t', A64GrowThunk 0x100000 0 8 16 0 (fun _ => False) t t' := by
  let m0 : Memory := Memory.write64 (fun _ => 0) 0x100000 4096
  let t : A64St := { pc := 0x3000, x := (fun i => if i = 30 then 0x2000 else 0), sp := 0x8000, nzcv := fl, mem := m0 }
  let t' : A64St := { pc := 0x2000, x := (fun _ => 0), sp := 0x8000, nzcv := fl, mem := m0.write64 0x100000 2048 }
  refine ⟨t, t', ⟨rfl, rfl, rfl, fun r hr => ?_, fun a ha => ?_, ?_, Nat.zero_le _⟩⟩
  · have : r ≠ 30 := by simp [a64GrowKept] at hr; omega
    show (0 : BitVec 64) = if r = 30 then 0x2000 else 0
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

/-- The Mach state after the `.grow` edge on AArch64: next op, registers (SP as index 31) and
memory as the ISA left them, flags forgotten. -/
def a64GrowM (m : MState) (t' : A64St) : MState :=
  { m with pc := m.pc + 1, regs := fun r => if r = 31 then t'.sp else t'.x r, mem := t'.mem,
           flags := none, mulOverflow := none, xflags := none }

theorem a64GrowM_rel {m : MState} {s : A64St} (hr : RegsRel m s) (t' : A64St) :
    RegsRel (a64GrowM m t') t' := by
  refine ⟨fun r hr' => ?_, fun a b h => by simp [a64GrowM] at h, by simp [a64GrowM], rfl,
    fun ov h => by simp [a64GrowM] at h, fun src h => by simp [a64GrowM] at h,
    by simp [a64GrowM], hr.flagless⟩
  have : r ≠ 31 := by rcases hr' with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  simp [a64GrowM, this]

/-- **`RowSat` for the `.grow` row** (AArch64), from the resume facts of `a64_grow_resume`. -/
theorem a64_growStack_rowSat {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (ms : State W) (s t' : A64St) (frame : Std.U32) (owned : BitVec 64 → Prop)
    (hrun : ms.outcome = .running) (hop : prog.opAt ms.func ms.m.pc = some (.GrowStack frame))
    (hr : RegsRel ms.m s) (henv : ms.m.env = prog.consts ms.func)
    (hsep : Separated Arch.a64 abi ms)
    (hapart : ∀ f, CtxReal abi f → f ≠ .stackLimit → f ≠ .savedSp →
      ∀ g, (g = .stackLimit ∨ g = .savedSp) →
        (ctxAt abi ms f).toNat + 8 ≤ (ctxAt abi ms g).toNat ∨
          (ctxAt abi ms g).toNat + 8 ≤ (ctxAt abi ms f).toNat)
    (hown : ∀ a, owned a → ¬ (ms.stackLo.toNat ≤ a.toNat ∧ a.toNat < ms.stackTop.toNat) ∧
      ¬ (ms.proc.youngLo.toNat ≤ a.toNat ∧ a.toNat < (ms.m.regs 26).toNat) ∧
      ∀ f, CtxReal abi f → ¬ InWord (ctxAt abi ms f) a)
    (hownOff : ∀ a, owned a → ∀ w, ((ms.proc.off w).orElse fun _ => prog.literals w).isSome →
      ¬ (w ≤ a.toNat ∧ a.toNat < w + 8))
    (hownBins : ∀ a, owned a → ¬ BinsByte ms a)
    (hownBuf : ∀ a, owned a → ¬ ((ctxWord abi ms .xExtra).toNat ≤ a.toNat ∧
      a.toNat < (ctxWord abi ms .xExtra).toNat + 8 * xExtraCap abi))
    (hlo : ms.stackLo.toNat ≤ (ms.m.regs 31).toNat)
    (sp : t'.sp = s.sp) (lr : t'.x 30 = s.x 30) (keep : ∀ r ∈ a64GrowKept, t'.x r = s.x r)
    (mem : ∀ a, t'.mem a ≠ s.mem a →
      InWord (ctxAt abi ms .stackLimit) a ∨ InWord (ctxAt abi ms .savedSp) a ∨ owned a)
    (lower : (t'.mem.read64 (ctxAt abi ms .stackLimit)).toNat + (frame.val + 15) / 16 * 16 ≤
      (s.mem.read64 (ctxAt abi ms .stackLimit)).toNat)
    (guard : ms.stackLo.toNat + abi.stackGuard + 16 ≤ (t'.mem.read64 (ctxAt abi ms .stackLimit)).toNat) :
    RowSat Arch.a64 abi prog runtime (abiTable (W := W) Arch.a64 thunkOf unpack exportOf).signals
      ((abiTable (W := W) Arch.a64 thunkOf unpack exportOf).row .grow) ms []
      { ms with m := a64GrowM ms.m t' } := by
  have hm : s.mem = ms.m.mem := hr.mem
  have keepReg : ∀ r, r ∈ a64GrowKept → (a64GrowM ms.m t').regs r = ms.m.regs r := by
    intro r hr'
    have h31 : r ≠ 31 := by simp [a64GrowKept] at hr'; omega
    show (if r = 31 then t'.sp else t'.x r) = ms.m.regs r
    rw [if_neg h31, keep r hr', hr.regs r (by simp [a64GrowKept] at hr'; unfold A64Reg; omega)]
  have keep30 : (a64GrowM ms.m t').regs 30 = ms.m.regs 30 := by
    show (if (30 : Nat) = 31 then t'.sp else t'.x 30) = ms.m.regs 30
    rw [if_neg (by decide), lr, hr.regs 30 (by unfold A64Reg; omega)]
  have h26 : (a64GrowM ms.m t').regs 26 = ms.m.regs 26 := keepReg 26 (by decide)
  obtain ⟨hheap, hyoung, hctxs, hyl⟩ := hsep
  simp only [Arch.a64] at hheap
  have ctxKeep : ∀ f, CtxReal abi f → f ≠ .stackLimit → f ≠ .savedSp →
      ∀ a : BitVec 64, (ctxAt abi ms f).toNat ≤ a.toNat → a.toNat < (ctxAt abi ms f).toNat + 8 →
        t'.mem a = ms.m.mem a := by
    intro f hf hl hs a h1 h2
    rw [← hm]
    by_contra hne
    rcases mem a hne with hw | hw | ho
    · have := hapart f hf hl hs .stackLimit (.inl rfl); simp only [ctxAt, InWord] at *; omega
    · have := hapart f hf hl hs .savedSp (.inr rfl); simp only [ctxAt, InWord] at *; omega
    · exact (hown a ho).2.2 f hf ⟨h1, h2⟩
  have ctxWordKeep : ∀ f, CtxReal abi f → f ≠ .stackLimit → f ≠ .savedSp →
      ctxWord abi { ms with m := a64GrowM ms.m t' } f = ctxWord abi ms f := by
    intro f hf hl hs
    exact read64_keep (hctxs f hf).1 (ctxKeep f hf hl hs)
  have heapLim : ctxWord abi { ms with m := a64GrowM ms.m t' } .heapLimit =
      ctxWord abi ms .heapLimit :=
    ctxWordKeep .heapLimit trivial (by decide) (by decide)
  have xPtr : ctxWord abi { ms with m := a64GrowM ms.m t' } .xExtra = ctxWord abi ms .xExtra :=
    ctxWordKeep .xExtra trivial (by decide) (by decide)
  have bufKeep : XExtraPlaced abi ms → ∀ a : BitVec 64, (ctxWord abi ms .xExtra).toNat ≤ a.toNat →
      a.toNat < (ctxWord abi ms .xExtra).toNat + 8 * xExtraCap abi → t'.mem a = ms.m.mem a := by
    intro hpl a h1 h2
    obtain ⟨pin, -, hc⟩ := hpl
    rw [← hm]
    by_contra hne
    rcases mem a hne with hw | hw | ho
    · have := hc .stackLimit trivial; simp only [ctxAt, InWord] at *; omega
    · have := hc .savedSp trivial; simp only [ctxAt, InWord] at *; omega
    · exact hownBuf a ho ⟨h1, h2⟩
  have youngKeep : ∀ a : BitVec 64, ms.proc.youngLo.toNat ≤ a.toNat →
      a.toNat < (ms.m.regs 26).toNat → t'.mem a = ms.m.mem a := by
    intro a h1 h2
    rw [← hm]
    by_contra hne
    rcases mem a hne with hw | hw | ho
    · obtain ⟨_, hy, _⟩ := hctxs .stackLimit trivial; simp only [ctxAt, InWord] at *; omega
    · obtain ⟨_, hy, _⟩ := hctxs .savedSp trivial; simp only [ctxAt, InWord] at *; omega
    · exact (hown a ho).2.1 ⟨h1, h2⟩
  have hwords : ∀ a, ms.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (ms.m.regs 26).toNat →
      t'.mem.words a = ms.m.mem.words a := by
    intro a hin
    have hlt26 := (ms.m.regs 26).isLt
    unfold Memory.words
    by_cases ha : a % 8 = 0 ∧ a < 2 ^ 64
    · rw [if_pos ha, if_pos ha]
      have hto : (BitVec.ofNat 64 a).toNat = a := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ha.2
      rw [read64_keep (m := ms.m.mem) (m' := t'.mem) (by rw [hto]; omega)
        (fun b hb1 hb2 => youngKeep b (by rw [hto] at hb1; omega) (by rw [hto] at hb2; omega))]
    · rw [if_neg ha, if_neg ha]
  have hview : heapView Arch.a64 prog { ms with m := a64GrowM ms.m t' } =
      heapView Arch.a64 prog ms := by
    have h26' : (a64GrowM ms.m t').regs Arch.a64.heapReg = ms.m.regs Arch.a64.heapReg := h26
    simp only [heapView, h26']
    congr 1
    funext a
    by_cases hctx : (List.range 8).any (fun i => ms.proc.ctxAddrs (a + i))
    · rw [if_pos hctx, if_pos hctx]
    · rw [if_neg hctx, if_neg hctx]
      by_cases hin : ms.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (ms.m.regs Arch.a64.heapReg).toNat
      · rw [if_pos hin, if_pos hin]; exact hwords a hin
      · rw [if_neg hin, if_neg hin]
  have lower' : (ctxWord abi { ms with m := a64GrowM ms.m t' } .stackLimit).toNat +
      (frame.val + 15) / 16 * 16 ≤ (ctxWord abi ms .stackLimit).toNat := by
    rw [hm] at lower; exact lower
  have hsubK : ∀ r ∈ Arch.a64.growKeeps, r ∈ a64GrowKept ∨ r = 30 := by decide
  have hsubC : ∀ r ∈ Arch.a64.csrs, r ∈ a64GrowKept := by decide
  have hspm : (a64GrowM ms.m t').regs 31 = ms.m.regs 31 := by
    show (if (31 : Nat) = 31 then t'.sp else t'.x 31) = ms.m.regs 31
    rw [if_pos rfl, sp, hr.sp]
  simp only [RowSat, abiTable, rowOf, entryOf]
  refine ⟨⟨rfl, trivial, trivial, trivial, hspm⟩, hrun, trivial, trivial, henv, rfl, rfl, rfl, trivial,
    keepReg 28 (by decide), fun r hr' => ?_, ?_, ?_, ?_, ms.proc.world, ?_, ?_, (by simp), ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rcases hsubK r hr' with h | h
    · exact keepReg r h
    · subst h; exact keep30
  · intro f hf hw
    left
    simp only [decide_eq_false_iff_not, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
    exact ctxWordKeep f hf hw.1 hw.2
  · intro _ a hin _
    right; left
    unfold InStack at hin
    simp only [Arch.a64] at hin
    have hlt : a < 2 ^ 64 := by have := ms.stackTop.isLt; omega
    have hto : (BitVec.ofNat 64 a).toNat = a := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
    refine read64_keep (by rw [hto]; omega) (fun b hb1 hb2 => ?_)
    rw [hto] at hb1 hb2
    rw [← hm]
    by_contra hne
    rcases mem b hne with hw | hw | ho
    · obtain ⟨_, _, hs⟩ := hctxs .stackLimit trivial; simp only [ctxAt, InWord] at *; omega
    · obtain ⟨_, _, hs⟩ := hctxs .savedSp trivial; simp only [ctxAt, InWord] at *; omega
    · exact (hown b ho).1 ⟨by omega, by omega⟩
  · rw [if_neg Bool.false_ne_true]
    exact ⟨fun r hr' => keepReg r (hsubC r hr'), trivial,
      fun _ => ⟨fun w v h => by rw [hview]; exact h, fun _ _ h => h⟩, trivial, trivial, fun _ => List.take_length,
      fun _ => by rw [hview]; exact BeamcProofs.Sim.HeapView.Le.refl _⟩
  · exact ⟨rfl, rfl, frame, hop, lower', guard⟩
  · rw [if_pos ⟨trivial, rfl⟩]
    refine ⟨[], none, Spec.Runtime.Fetches.done _, by simp [ArgsRepr], le_refl _, by simp, ?_⟩
    cases ms.proc.pendingExit <;> rfl
  · intro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, fun f hf => ?_, ?_, by rw [heapLim]; exact h5, fun a ha hlim => ?_⟩
    · show ((a64GrowM ms.m t').regs Arch.a64.heapReg).toNat ≤ _
      rw [show (a64GrowM ms.m t').regs Arch.a64.heapReg = ms.m.regs Arch.a64.heapReg from h26,
        heapLim]; exact h1
    · rw [heapLim]; exact h2
    · obtain ⟨a1, a2, a3⟩ := h3 f hf
      exact ⟨a1, by rw [heapLim]; exact a2, a3⟩
    · show _ ≤ ((a64GrowM ms.m t').regs Arch.a64.heapReg).toNat
      rw [show (a64GrowM ms.m t').regs Arch.a64.heapReg = ms.m.regs Arch.a64.heapReg from h26]
      exact h4
    · exact h6 a ha (by rwa [heapLim] at hlim)
  · -- The old words: the thunk wrote the stack, two `ctx` words and its own memory, all apart
    -- from them (`OffSeparated`, `hownOff`); `off`, `youngLo`, the stack and `heap_limit` stay.
    rintro _ ⟨hin, hos⟩
    refine ⟨fun a x hx => ?_, fun a ha => ?_⟩
    · have hsome : ((ms.proc.off a).orElse fun _ => prog.literals a).isSome := by rw [hx]; rfl
      obtain ⟨a1, _, a3, a4, -⟩ := hos a hsome
      rw [← hin a x hx]
      show Memory.words t'.mem a = Memory.words ms.m.mem a
      unfold Memory.words
      by_cases ha : a % 8 = 0 ∧ a < 2 ^ 64
      · rw [if_pos ha, if_pos ha]
        have hto : (BitVec.ofNat 64 a).toNat = a := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ha.2
        rw [read64_keep (m := ms.m.mem) (m' := t'.mem) (by rw [hto]; omega) (fun b hb1 hb2 => ?_)]
        rw [hto] at hb1 hb2
        rw [← hm]
        by_contra hne
        rcases mem b hne with hw | hw | ho
        · have := a4 .stackLimit trivial; simp only [ctxAt, InWord] at *; omega
        · have := a4 .savedSp trivial; simp only [ctxAt, InWord] at *; omega
        · exact hownOff b ho a hsome ⟨hb1, hb2⟩
      · rw [if_neg ha, if_neg ha]
    · obtain ⟨a1, a2, a3, a4⟩ := hos a ha
      exact ⟨a1, by rw [heapLim]; exact a2, a3, a4⟩
  · -- The binaries: the thunk wrote two `ctx` words other than `heap_limit` and its own memory,
    -- all apart from them (`BinsSeparated`, `hownBins`).
    intro _ hb
    have bsep := hb.2
    obtain ⟨nwl, -, -⟩ := hctxs .heapLimit trivial
    refine bins_keep (s := ms) rfl rfl rfl (fun b hne => ?_) hb
    have hne' : t'.mem b ≠ s.mem b := by rw [hm]; exact hne
    rcases mem b hne' with hw | hw | ho
    · have := hapart .heapLimit trivial (by decide) (by decide) .stackLimit (.inl rfl)
      simp only [ctxAt, InWord] at hw this
      exact ⟨not_limitByte nwl fun h => by omega,
        not_binsByte bsep fun a len ⟨_, _, _, hc⟩ h1 h2 => by have := hc .stackLimit trivial; omega⟩
    · have := hapart .heapLimit trivial (by decide) (by decide) .savedSp (.inr rfl)
      simp only [ctxAt, InWord] at hw this
      exact ⟨not_limitByte nwl fun h => by omega,
        not_binsByte bsep fun a len ⟨_, _, _, hc⟩ h1 h2 => by have := hc .savedSp trivial; omega⟩
    · exact ⟨not_limitByte nwl fun h => (hown b ho).2.2 .heapLimit trivial h, hownBins b ho⟩
  · -- The overflow x registers: the thunk writes none of them.
    intro hpl j hj _
    left
    have pin := hpl.1
    have hsl := ms.stackLo.isLt
    have e : (ctxWord abi ms .xExtra + BitVec.ofNat 64 (8 * j)).toNat =
        (ctxWord abi ms .xExtra).toNat + 8 * j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * j) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    unfold xExtraWord
    rw [xPtr]
    exact read64_keep (by rw [e]; omega)
      (fun a h1 h2 => bufKeep hpl a (by rw [e] at h1; omega) (by rw [e] at h2; omega))
  · rintro ⟨⟨pin, young, ctxs, offs, bins⟩, bsep⟩
    have hdr : ∀ rc bs, ms.proc.bins rc = some bs →
        Memory.words t'.mem (rc + 32) = Memory.words ms.m.mem (rc + 32) := by
      intro rc bs hb
      obtain ⟨nw, -, -, hc⟩ := (bsep rc bs hb).1
      unfold Memory.words
      by_cases ha : (rc + 32) % 8 = 0 ∧ rc + 32 < 2 ^ 64
      · rw [if_pos ha, if_pos ha]
        have hto : (BitVec.ofNat 64 (rc + 32)).toNat = rc + 32 := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ha.2
        rw [read64_keep (m := ms.m.mem) (m' := t'.mem) (by rw [hto]; omega) (fun b h1 h2 => ?_)]
        rw [hto] at h1 h2
        rw [← hm]
        by_contra hne
        rcases mem b hne with hw | hw | ho
        · have := hc .stackLimit trivial; simp only [ctxAt, InWord] at *; omega
        · have := hc .savedSp trivial; simp only [ctxAt, InWord] at *; omega
        · exact hownBins b ho ⟨rc, bs, hb, .inl ⟨by omega, by omega⟩⟩
      · rw [if_neg ha, if_neg ha]
    refine ⟨by rw [xPtr]; exact pin, by rw [xPtr, heapLim]; exact young,
      fun f hf => by rw [xPtr]; exact ctxs f hf, fun a x hx => by rw [xPtr]; exact offs a x hx,
      fun rc bs hb => ?_⟩
    obtain ⟨r1, r2⟩ := bins rc bs hb
    refine ⟨by rw [xPtr]; exact r1, fun d hd => ?_⟩
    rw [xPtr]
    exact r2 d ((hdr rc bs hb).symm.trans hd)
  · rintro ⟨pin, young, ctxs⟩
    exact ⟨by rw [xPtr]; exact pin, by rw [xPtr, heapLim]; exact young,
      fun f hf => by rw [xPtr]; exact ctxs f hf⟩
  · -- HEAP-ALIGN: the grow thunk keeps the heap register.
    intro h; exact (congrArg (fun x : BitVec 64 => x.toNat % 8) h26).trans h

/-- **`GrowStack` refines `MachEvStep.rtCall` with the `.grow` row** (AArch64). -/
theorem a64_growStack_machEv {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {code : List Std.U8} {relocs : List Reloc} (ms : State W) (s : A64St) (frame : Std.U32)
    {stub off : Nat} (owned : BitVec 64 → Prop) (b : A64GrowSite code relocs s.pc stub)
    (hstub : A64GrowStub code relocs stub frame.val off) (hpc : s.pc + 8 < 2 ^ 64)
    (hrun : ms.outcome = .running) (hop : prog.opAt ms.func ms.m.pc = some (.GrowStack frame))
    (hr : RegsRel ms.m s) (henv : ms.m.env = prog.consts ms.func)
    (hsep : Separated Arch.a64 abi ms)
    (hlo : ms.stackLo.toNat ≤ (ms.m.regs 31).toNat)
    (htop : (ms.m.regs 31).toNat ≤ ms.stackTop.toNat)
    (halign : (ms.m.regs 31).toNat % 16 = 0) (hctx : ms.m.regs 28 = ms.proc.ctxAddr)
    (hapart : ∀ f, CtxReal abi f → f ≠ .stackLimit → f ≠ .savedSp →
      ∀ g, (g = .stackLimit ∨ g = .savedSp) →
        (ctxAt abi ms f).toNat + 8 ≤ (ctxAt abi ms g).toNat ∨
          (ctxAt abi ms g).toNat + 8 ≤ (ctxAt abi ms f).toNat)
    (hown : ∀ a, owned a → ¬ (ms.stackLo.toNat ≤ a.toNat ∧ a.toNat < ms.stackTop.toNat) ∧
      ¬ (ms.proc.youngLo.toNat ≤ a.toNat ∧ a.toNat < (ms.m.regs 26).toNat) ∧
      ∀ f, CtxReal abi f → ¬ InWord (ctxAt abi ms f) a)
    (hownOff : ∀ a, owned a → ∀ w, ((ms.proc.off w).orElse fun _ => prog.literals w).isSome →
      ¬ (w ≤ a.toNat ∧ a.toNat < w + 8))
    (hownBins : ∀ a, owned a → ¬ BinsByte ms a)
    (hownBuf : ∀ a, owned a → ¬ ((ctxWord abi ms .xExtra).toNat ≤ a.toNat ∧
      a.toNat < (ctxWord abi ms .xExtra).toNat + 8 * xExtraCap abi)) :
    ∃ t, Star (a64LTSR code relocs) s [] t ∧ t.pc = externPc off ∧
      RelocAtA64 relocs off "beamrt_grow_stack_thunk" ∧
      ∀ t', A64GrowThunk ms.proc.ctxAddr (abi.ctxOff .stackLimit) (abi.ctxOff .savedSp) frame.val
          (ms.stackLo.toNat + abi.stackGuard + 16) owned t t' →
        t'.pc = s.pc + 8 ∧
        MachEvStep Arch.a64 abi prog (abiTable (W := W) Arch.a64 thunkOf unpack exportOf) runtime ms []
          { ms with m := a64GrowM ms.m t' } ∧
        RegsRel (a64GrowM ms.m t') t' := by
  obtain ⟨t, ht, tpc, hrel, -, hres⟩ := a64_grow_resume (ctx := ms.proc.ctxAddr)
    (offLimit := abi.ctxOff .stackLimit) (offSaved := abi.ctxOff .savedSp)
    (lo := ms.stackLo.toNat + abi.stackGuard + 16) (owned := owned) b hstub hpc
  refine ⟨t, ht, tpc, hrel, fun t' c => ?_⟩
  obtain ⟨rpc, rsp, rlr, rkeep, rmem, rlower, rguard⟩ := hres t' c
  refine ⟨rpc, .rtCall hrun (by simp [AbiTable.calleeAt, hop]) ?_
    (a64_growStack_rowSat ms s t' frame owned hrun hop hr henv hsep hapart hown hownOff hownBins hownBuf hlo rsp rlr rkeep
      rmem rlower rguard), a64GrowM_rel hr t'⟩
  simp only [CallSiteOk, abiTable, rowOf, entryOf, Arch.a64]
  exact ⟨hlo, htop, halign, hctx, trivial, fun h => by simp at h⟩

end BeamcProofs.Sim
