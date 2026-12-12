import BeamcProofs.Top.NativeFirstHopA64
import BeamcProofs.Sim.MachToIsa.Trap
import BeamcProofs.Sim.MachToIsa.A64Call

/-!
# The engine's op facts from ENC-IN-A64 (`A64OpFacts`)

As `x86OpFacts_of_encIn`: the site clause of an op the emitter writes without a fixup or a
relocation is its emitted words at the op's address (`site_wordsA64`), and the emit lemmas name
those words (`FrameEnter` / `FrameExit` with their In runs, `Ret`, `Trap`, `CallInd`,
`TailJmpInd`); ENC-IN's step size gives the next op's address.
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcCore.Mach BeamcCore.Verify

/-- The words `ws` given byte by byte at `addr` are the words at `addr`. -/
theorem codeAt_of_get {code : List Std.U8} {addr : Nat} {ws : List (BitVec 32)}
    (hlen : addr + ((ws.map le32).flatten).length ≤ code.length)
    (h : ∀ k < ((ws.map le32).flatten).length, code[addr + k]? = ((ws.map le32).flatten)[k]?) :
    CodeAt code addr ws :=
  bytesAt_of_get hlen h

/-- **The site clause of a field-free op is its emitted words** (AArch64). -/
theorem site_wordsA64 {prog : mach.PhysMachProgram} {code : List Std.U8} {relocs : List Reloc}
    {funcAddr : Nat → Nat} {addr : Nat} {op : mach.MachOp} {mask : Std.U8} {ws : List (BitVec 32)}
    {n : Std.Usize} {e' : encode.aarch64.A64Emitter} {st' : encode.aarch64.OpsState}
    (h : A64SiteAt prog code relocs funcAddr addr op mask)
    (emit : encode.aarch64.emit_op ⟨alloc.vec.Vec.new _⟩ (a64OpsStateMask mask) (oneOp op) 0#usize
      0#u32 = .ok (n, e', st'))
    (buf : e'.buf.val = (ws.map le32).flatten) (hf : st'.func_fixups.val = [])
    (hr : st'.relocs.val = []) : CodeAt code addr ws := by
  obtain ⟨r, hr', hlen, hb, -⟩ := h
  rw [emit] at hr'
  cases Result.ok_injective hr'
  simp only [buf] at hlen hb
  refine codeAt_of_get hlen fun k hk => hb k hk ?_
  simp [hf, hr]

/-- ENC-IN's step size of a site op (AArch64). -/
abbrev SiteNextA64 (op : mach.MachOp) (mask : Std.U8) (addr addr' : Nat) : Prop :=
  ∀ r, encode.aarch64.emit_op ⟨alloc.vec.Vec.new _⟩ (a64OpsStateMask mask) (oneOp op) 0#usize 0#u32
    = .ok r → addr' = addr + r.2.1.buf.val.length

theorem flat_le32_length (ws : List (BitVec 32)) : ((ws.map le32).flatten).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [le32] at ih ⊢; omega

/-- **`FrameEnter` at its site** (AArch64): the emitted words, their In run to the frame post, the
next op after them. -/
theorem site_frameEnterA64 {prog : mach.PhysMachProgram} {code : List Std.U8} {relocs : List Reloc}
    {funcAddr : Nat → Nat} {addr addr' : Nat} {frame : Std.U32} {mask : Std.U8}
    (h : A64SiteAt prog code relocs funcAddr addr (.FrameEnter frame) mask)
    (hn : SiteNextA64 (.FrameEnter frame) mask addr addr')
    (hf : A64FrameOk frame.val mask.val) :
    ∃ ws : List (BitVec 32), CodeAt code addr ws ∧
      (∀ code (s : A64St) (m : MState), CodeAt code s.pc ws → RegsRel m s →
        ∃ s' m', RunWithin (a64LTS code) A64St.pc s.pc (s.pc + 4 * ws.length) s s' ∧
          s'.pc = s.pc + 4 * ws.length ∧
          FrameEnterPost Arch.a64 (savedCsrs Arch.a64.csrs mask.val) frame.val m m' ∧
          RegsRel m' s') ∧
      addr' = addr + 4 * ws.length := by
  obtain ⟨e', ws, emit, buf, -, hrun⟩ := a64_emit_frameEnter_machEvIn ⟨alloc.vec.Vec.new _⟩
    (a64OpsStateMask mask) (oneOp (.FrameEnter frame)) 0#usize 0#u32 frame (oneOp_get _) hf
    (by show 0 + 128 ≤ U32.max; scalar_tac)
  have buf' : e'.buf.val = (ws.map le32).flatten := by rw [buf]; rfl
  exact ⟨ws, site_wordsA64 h emit buf' rfl rfl, hrun, by rw [hn _ emit, buf', flat_le32_length]⟩

/-- **`FrameExit` at its site** (AArch64). -/
theorem site_frameExitA64 {prog : mach.PhysMachProgram} {code : List Std.U8} {relocs : List Reloc}
    {funcAddr : Nat → Nat} {addr addr' : Nat} {frame : Std.U32} {mask : Std.U8}
    (h : A64SiteAt prog code relocs funcAddr addr (.FrameExit frame) mask)
    (hn : SiteNextA64 (.FrameExit frame) mask addr addr')
    (hf : A64FrameOk frame.val mask.val) :
    ∃ ws : List (BitVec 32), CodeAt code addr ws ∧
      (∀ code (s : A64St) (m : MState), CodeAt code s.pc ws → RegsRel m s →
        ∃ s' m', RunWithin (a64LTS code) A64St.pc s.pc (s.pc + 4 * ws.length) s s' ∧
          s'.pc = s.pc + 4 * ws.length ∧
          FrameExitPost Arch.a64 (savedCsrs Arch.a64.csrs mask.val) frame.val m m' ∧
          RegsRel m' s') ∧
      addr' = addr + 4 * ws.length := by
  obtain ⟨e', ws, emit, buf, -, hrun⟩ := a64_emit_frameExit_machEvIn ⟨alloc.vec.Vec.new _⟩
    (a64OpsStateMask mask) (oneOp (.FrameExit frame)) 0#usize 0#u32 frame (oneOp_get _) hf
    (by show 0 + 128 ≤ U32.max; scalar_tac)
  have buf' : e'.buf.val = (ws.map le32).flatten := by rw [buf]; rfl
  exact ⟨ws, site_wordsA64 h emit buf' rfl rfl, hrun, by rw [hn _ emit, buf', flat_le32_length]⟩

theorem site_retA64 {prog : mach.PhysMachProgram} {code : List Std.U8} {relocs : List Reloc}
    {funcAddr : Nat → Nat} {addr : Nat} {mask : Std.U8}
    (h : A64SiteAt prog code relocs funcAddr addr .Ret mask) :
    CodeAt code addr [encode.aarch64.RET.bv] := by
  obtain ⟨e', emit, buf, -⟩ := a64_emit_ret ⟨alloc.vec.Vec.new _⟩ (a64OpsStateMask mask)
    (oneOp .Ret) 0#usize 0#u32 (oneOp_get _) (by show 0 + 4 ≤ U32.max; scalar_tac)
  exact site_wordsA64 h emit (by rw [buf]; simp) rfl rfl

theorem site_trapA64 {prog : mach.PhysMachProgram} {code : List Std.U8} {relocs : List Reloc}
    {funcAddr : Nat → Nat} {addr : Nat} {mask : Std.U8}
    (h : A64SiteAt prog code relocs funcAddr addr .Trap mask) :
    CodeAt code addr [encode.aarch64.BRK0.bv] := by
  obtain ⟨e', emit, buf⟩ := a64_emit_trap ⟨alloc.vec.Vec.new _⟩ (a64OpsStateMask mask)
    (oneOp .Trap) 0#usize 0#u32 (oneOp_get _) (by show 0 + 4 ≤ U32.max; scalar_tac)
  exact site_wordsA64 h emit (by rw [buf]; simp) rfl rfl

theorem site_callIndA64 {prog : mach.PhysMachProgram} {code : List Std.U8} {relocs : List Reloc}
    {funcAddr : Nat → Nat} {addr addr' : Nat} {r : Std.U8} {sp : Std.U32} {mask : Std.U8}
    (h : A64SiteAt prog code relocs funcAddr addr (.CallInd r sp) mask)
    (hn : SiteNextA64 (.CallInd r sp) mask addr addr') :
    ∃ w : BitVec 32, CodeAt code addr [w] ∧ decodeA64 w = some (.blr (r.bv.setWidth 5)) ∧
      addr' = addr + 4 := by
  obtain ⟨e', st', w, after, emit, buf, hd, -, hst, -⟩ := a64_emit_callInd ⟨alloc.vec.Vec.new _⟩
    (a64OpsStateMask mask) (oneOp (.CallInd r sp)) 0#usize 0#u32 r sp (oneOp_get _)
    (by show 0 + 4 ≤ U32.max; scalar_tac)
  have hf : st'.func_fixups.val = [] := by rw [hst]; rfl
  have hr : st'.relocs.val = [] := by rw [hst]; rfl
  refine ⟨w, site_wordsA64 h emit (by rw [buf]; simp) hf hr, hd, ?_⟩
  rw [hn _ emit, buf]; simp [le32]

theorem site_tailJmpIndA64 {prog : mach.PhysMachProgram} {code : List Std.U8} {relocs : List Reloc}
    {funcAddr : Nat → Nat} {addr : Nat} {r : Std.U8} {mask : Std.U8}
    (h : A64SiteAt prog code relocs funcAddr addr (.TailJmpInd r) mask) :
    ∃ w : BitVec 32, CodeAt code addr [w] ∧ decodeA64 w = some (.br (r.bv.setWidth 5)) := by
  obtain ⟨e', w, emit, buf, hd⟩ := a64_emit_tailJmpInd ⟨alloc.vec.Vec.new _⟩ (a64OpsStateMask mask)
    (oneOp (.TailJmpInd r)) 0#usize 0#u32 r (oneOp_get _) (by show 0 + 4 ≤ U32.max; scalar_tac)
  exact ⟨w, site_wordsA64 h emit (by rw [buf]; simp) rfl rfl, hd⟩

theorem A64PlainZone.mono {code : List Std.U8} {relocs : List Reloc} {costs : Nat → Option Nat}
    {lo hi lo' hi' : Nat} (h : A64PlainZone code relocs costs lo hi) (hl : lo ≤ lo') (hh : hi' ≤ hi) :
    A64PlainZone code relocs costs lo' hi' :=
  ⟨by have := h.1; omega, fun p h1 h2 => h.2 p (by omega) (by omega)⟩

/-- **The engine's op facts from ENC-IN-A64** (as `x86OpFacts_of_encIn`): the bytes, sizes and
targets of the frame ops, `Ret`, `Trap`, `CallInd`, `TailJmpInd` come from the site clause and
the step size; the direct calls and tail calls (`bl` / `b` without a branch-island veneer), the
runtime-call sites (E4 `A64RtCallAt`), the plain zones, the address moves, the frame facts, the
entry table and the stubs stay named. -/
theorem a64OpFacts_of_encIn {code : List Std.U8} {relocs : List Reloc} {costs : Nat → Option Nat}
    {mabi : Abi} {prog : Prog} {ret : Nat} {mask : Nat → Nat} {thunkOf : Nat → Option ThunkKind}
    {sym : Callee → String} {envOk : Nat → MachConsts → Prop} {symName : mach.SymRef → String}
    (P : mach.PhysMachProgram) (fa : Nat → Nat) (maskU8 : Nat → Std.U8)
    (lay : ∀ f ops, prog.funcs[f]? = some ops →
      A64LocalLayout ops code (opAddrOf prog f) (fun _ => none) (NotEnvAt ops))
    (site : ∀ f ops k op, prog.funcs[f]? = some ops → ops[k]? = some op → SiteOp op →
      A64SiteAt P code relocs fa (opAddrOf prog f k) op (maskU8 f))
    (next : ∀ f ops k op, prog.funcs[f]? = some ops → ops[k]? = some op → SiteOp op →
      SiteNextA64 op (maskU8 f) (opAddrOf prog f k) (opAddrOf prog f (k + 1)))
    (envL : ∀ f ops, prog.funcs[f]? = some ops →
      A64EnvLayout ops code relocs (opAddrOf prog f) (envOk f) symName)
    (envConsts : ∀ f, envOk f (prog.consts f))
    (flagless : ∀ f, (prog.consts f).logicFlags = false ∧ (prog.consts f).shiftFlags = false)
    (maskEq : ∀ f, mask f = (maskU8 f).val)
    (plain : ∀ f ops (m m' : MState), prog.funcs[f]? = some ops → MachStep ops m m' →
      (∀ l, ops[m.pc]? ≠ some (.Label l)) → (∀ d sym, ops[m.pc]? ≠ some (.LeaSym d sym)) →
      A64PlainZone code relocs costs (opAddrOf prog f m.pc) (localEnd (opAddrOf prog f) m.pc))
    (sitePlain : ∀ f k op, prog.opAt f k = some op → NonLocalOp op → (∀ s n, op ≠ .CallRt s n) →
      (∀ fr, op ≠ .GrowStack fr) → (∀ g n, op = .CallFunc g n → thunkOf g.val = none) →
      A64PlainZone code relocs costs (opAddrOf prog f k) (localEnd (opAddrOf prog f) k))
    (movesEnc : MovesEnc (opAddrOf prog) prog) (movesJump : MovesJump (opAddrOf prog) prog)
    (saved : ∀ f, prog.saved Arch.a64 f = savedCsrs Arch.a64.csrs (mask f))
    (frame : ∀ f k fr, (prog.opAt f k = some (.FrameEnter fr) ∨ prog.opAt f k = some (.FrameExit fr)) →
      A64FrameOk fr.val (mask f) ∧ prog.frameSize f = fr.val)
    (trapNoSite : ∀ p, CodeAt code p [encode.aarch64.BRK0.bv] → costs p = none)
    (landing : prog.entryRet.toNat = ret)
    (callAt : ∀ f k g n, prog.opAt f k = some (.CallFunc g n) → thunkOf g.val = none →
      ∃ (w : BitVec 32) (imm26 : BitVec 26), CodeAt code (opAddrOf prog f k) [w] ∧
        decodeA64 w = some (.branch true imm26) ∧
        brTarget (opAddrOf prog f k) imm26.toInt = some (opAddrOf prog g.val 0) ∧
        A64PlainZone code relocs costs (opAddrOf prog f k) (opAddrOf prog f k + 4) ∧
        opAddrOf prog f (k + 1) = opAddrOf prog f k + 4)
    (tailAt : ∀ f k g, prog.opAt f k = some (.TailJmpFunc g) → thunkOf g.val = none →
      ∃ (w : BitVec 32) (imm26 : BitVec 26), CodeAt code (opAddrOf prog f k) [w] ∧
        decodeA64 w = some (.branch false imm26) ∧
        brTarget (opAddrOf prog f k) imm26.toInt = some (opAddrOf prog g.val 0) ∧
        A64PlainZone code relocs costs (opAddrOf prog f k) (opAddrOf prog f k + 4))
    (funcEntry : ∀ a f, prog.funcAt a = some f → XEntryStubA64 code relocs costs mabi prog a.toNat f)
    (regA64 : ∀ f k r, (∃ n, prog.opAt f k = some (.CallInd r n)) ∨
      prog.opAt f k = some (.TailJmpInd r) → A64Reg r.val)
    (xretStub : XRetStubA64 code relocs costs mabi prog.xret.toNat)
    (rtCallAt : ∀ f k s n, prog.opAt f k = some (.CallRt s n) →
      A64ThunkBl code relocs costs (opAddrOf prog f k) (sym (.rt s)))
    (thunkCallAt : ∀ f k g n kk, prog.opAt f k = some (.CallFunc g n) → thunkOf g.val = some kk →
      A64ThunkBl code relocs costs (opAddrOf prog f k) (sym (.thunk kk))) :
    A64OpFacts code relocs costs mabi prog ret mask thunkOf sym envOk symName := by
  have siteAt : ∀ f k op, prog.opAt f k = some op → SiteOp op →
      A64SiteAt P code relocs fa (opAddrOf prog f k) op (maskU8 f) := fun f k op h hn => by
    obtain ⟨ops, fn, hop⟩ := opAt_split h; exact site f ops k op fn hop hn
  have nextAt : ∀ f k op, prog.opAt f k = some op → SiteOp op →
      SiteNextA64 op (maskU8 f) (opAddrOf prog f k) (opAddrOf prog f (k + 1)) := fun f k op h hn => by
    obtain ⟨ops, fn, hop⟩ := opAt_split h; exact next f ops k op fn hop hn
  have zone4 : ∀ f k op, prog.opAt f k = some op → NonLocalOp op → (∀ s n, op ≠ .CallRt s n) →
      (∀ fr, op ≠ .GrowStack fr) → (∀ g n, op = .CallFunc g n → thunkOf g.val = none) →
      opAddrOf prog f k + 4 ≤ localEnd (opAddrOf prog f) k →
      A64PlainZone code relocs costs (opAddrOf prog f k) (opAddrOf prog f k + 4) :=
    fun f k op h hn h1 h2 h3 hle => A64PlainZone.mono (sitePlain f k op h hn h1 h2 h3) (Nat.le_refl _) hle
  have moves : ∀ f k op, prog.opAt f k = some op → (∀ l, op ≠ .Label l) →
      (∀ fr, op = .FrameEnter fr ∨ op = .FrameExit fr → fr.val ≠ 0) →
      opAddrOf prog f (k + 1) ≠ opAddrOf prog f k := fun f k op h hl hf => by
    obtain ⟨ops, fn, hop⟩ := opAt_split h; exact movesEnc f ops k op fn hop hl hf
  refine
    { layout := lay, envLayout := envL, envConsts := envConsts, flagless := flagless, plain := plain,
      movesEnc := movesEnc, movesJump := movesJump, saved := saved, frame := frame,
      enter := ?_, exit := ?_, retAt := ?_, trapAt := ?_, trapNoSite := trapNoSite,
      landing := landing, callAt := callAt, tailAt := tailAt, funcEntry := funcEntry,
      callIndAt := ?_, tailIndAt := ?_, xretStub := xretStub, rtCallAt := rtCallAt,
      thunkCallAt := thunkCallAt }
  · intro f k fr h
    have hn := nonLocal_frameEnter fr
    have fok := frame f k fr (.inl h)
    have sop : SiteOp (.FrameEnter fr) := ⟨hn, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
    obtain ⟨ws, hc, hrun, hnx⟩ := site_frameEnterA64 (siteAt f k _ h sop) (nextAt f k _ h sop)
      (by rw [← maskEq]; exact fok.1)
    have mv := moves f k _ h (fun _ h => by cases h)
      (fun fr' h' => by rcases h' with h' | h' <;> cases h'; exact fok.1.ne)
    have z := sitePlain f k _ h hn (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h)
    rw [maskEq]
    refine ⟨ws, hc, by omega, hrun, A64PlainZone.mono z (Nat.le_refl _) (by unfold localEnd; omega), hnx⟩
  · intro f k fr h
    have hn := nonLocal_frameExit fr
    have fok := frame f k fr (.inr h)
    have sop : SiteOp (.FrameExit fr) := ⟨hn, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
    obtain ⟨ws, hc, hrun, hnx⟩ := site_frameExitA64 (siteAt f k _ h sop) (nextAt f k _ h sop)
      (by rw [← maskEq]; exact fok.1)
    have mv := moves f k _ h (fun _ h => by cases h)
      (fun fr' h' => by rcases h' with h' | h' <;> cases h'; exact fok.1.ne)
    have z := sitePlain f k _ h hn (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h)
    rw [maskEq]
    refine ⟨ws, hc, by omega, hrun, A64PlainZone.mono z (Nat.le_refl _) (by unfold localEnd; omega), hnx⟩
  · intro f k h
    have hn := nonLocal_ret
    have sop : SiteOp .Ret := ⟨hn, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
    have hc := site_retA64 (siteAt f k _ h sop)
    have z := sitePlain f k _ h hn (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h)
    have mv := moves f k _ h (fun _ h => by cases h) (fun _ h => by rcases h with h | h <;> cases h)
    obtain ⟨c, e, r⟩ := z.2 _ (Nat.le_refl _) (by unfold localEnd; omega)
    exact ⟨hc, e, r, c⟩
  · intro f k h
    exact site_trapA64 (siteAt f k _ h ⟨nonLocal_trap, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩)
  · intro f k r n h
    have hn := nonLocal_callInd r n
    have sop : SiteOp (.CallInd r n) := ⟨hn, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
    obtain ⟨w, hc, hd, hnx⟩ := site_callIndA64 (siteAt f k _ h sop) (nextAt f k _ h sop)
    exact ⟨regA64 f k r (.inl ⟨n, h⟩), w, hc, hd,
      zone4 f k _ h hn (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (by unfold localEnd; omega), hnx⟩
  · intro f k r h
    have hn := nonLocal_tailJmpInd r
    have sop : SiteOp (.TailJmpInd r) := ⟨hn, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
    obtain ⟨w, hc, hd⟩ := site_tailJmpIndA64 (siteAt f k _ h sop)
    have nx : SiteNextA64 (.TailJmpInd r) (maskU8 f) (opAddrOf prog f k) (opAddrOf prog f (k + 1)) :=
      nextAt f k _ h sop
    obtain ⟨e', w', emit, buf, -⟩ := a64_emit_tailJmpInd ⟨alloc.vec.Vec.new _⟩
      (a64OpsStateMask (maskU8 f)) (oneOp (.TailJmpInd r)) 0#usize 0#u32 r (oneOp_get _)
      (by show 0 + 4 ≤ U32.max; scalar_tac)
    have hnx := nx _ emit
    rw [buf] at hnx
    simp [le32] at hnx
    exact ⟨regA64 f k r (.inr h), w, hc, hd,
      zone4 f k _ h hn (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (by unfold localEnd; omega)⟩

end BeamcProofs.Top
