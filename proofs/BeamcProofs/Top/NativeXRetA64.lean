import BeamcProofs.Top.NativeXEntryA64

/-!
# `TailJmpInd` to `beamc_xret` on AArch64

`encode_xret` (`aarch64.rs`): `ldr x0, [x28, #X_REGS]` then `ret`. A `br r` with `r` holding the
stub's address runs the branch, the load (`x0` := `x_regs[0]`) and the `ret` to `x30`: the
entry's return landing (`xretTop_planA64`) or the caller's next op (`xretNested_planA64`).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top (Lane BlockExit RelSeg)

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI A64St W}
  {runtime : Runtime W} {reds : RedsBackend A64St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}
  {start : Nat → Nat → Bool}

/-- A plain-zone word that is not the NaN case is a quiet point (AArch64). -/
theorem quietPointA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {lo hi : Nat} (zone : A64PlainZone code relocs costs lo hi) {s : A64St} {w : BitVec 32}
    {i : Inst} (hlo : lo ≤ s.pc) (hhi : s.pc < hi) (hf : fetch32 code s.pc = some w)
    (hd : decodeA64 w = some i) (nn : ∀ t, ¬ A64NanSelf t i) :
    QuietPoint (a64LTSR code relocs) abi reds costs s := by
  obtain ⟨noSite, notExtern, -⟩ := zone.2 _ hlo hhi
  obtain ⟨noBif, noGc, noOther, noExit, noReturn, -⟩ := quiet s (Nat.lt_of_lt_of_le hhi zone.1)
  refine ⟨by rw [pcOf]; exact noSite, noBif, noGc, noOther, noExit, noReturn,
    a64LTSR_det_of notExtern ?_⟩
  rintro ⟨w', i', hf', hd', h⟩
  rw [hf] at hf'; cases hf'
  rw [hd] at hd'; cases hd'
  exact nn _ h

/-- The `beamc_xret` stub's words: `ldr x0, [x28, #8·imm]` (`x_regs[0]`), `ret`, in a plain zone. -/
def XRetStubA64 (code : List Std.U8) (relocs : List Reloc) (costs : Nat → Option Nat)
    (mabi : Abi) (a : Nat) : Prop :=
  ∃ (wl : BitVec 32) (imm : BitVec 12),
    CodeAt code a [wl, encode.aarch64.RET.bv] ∧
    decodeA64 wl = some (.ldStImm true false 0 28 imm) ∧
    imm.setWidth 64 * 8 = BitVec.ofNat 64 (mabi.ctxOff (.xReg 0)) ∧
    A64PlainZone code relocs costs a (a + 8)

/-- **`br r` through `beamc_xret`**: from `x` (at the `br`, `r` holding the stub address), a quiet
lane of two steps (the `br`, the load) and the `ret` to `x30`, with `x0` = `x_regs[0]`. -/
theorem xret_runA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {x : A64St} {m : MState} {w : BitVec 32} {r : Std.U8} {ctx xret : BitVec 64}
    (regs : RegsRel m x) (hrA : A64Reg r.val) (hx : m.regs r.val = xret) (r28 : m.regs 28 = ctx)
    (hc : CodeAt code x.pc [w]) (hd : decodeA64 w = some (.br (r.bv.setWidth 5)))
    (zone : A64PlainZone code relocs costs x.pc (x.pc + 4))
    (stub : XRetStubA64 code relocs costs mabi xret.toNat) :
    ∃ u, QuietN (a64LTSR code relocs) abi reds costs 2 x u ∧
      QuietPoint (a64LTSR code relocs) abi reds costs u ∧
      (a64LTSR code relocs).step u none
        { x with pc := (m.regs 30).toNat,
                 x := Function.update x.x 0
                   (m.mem.read64 (ctx + BitVec.ofNat 64 (mabi.ctxOff (.xReg 0)))) } := by
  obtain ⟨wl, imm, hcs, hdl, himm, xzone⟩ := stub
  have hv : x.rz (r.bv.setWidth 5) = m.regs r.val := rel_reg regs hrA
  obtain ⟨-, notExtern, noReloc⟩ := zone.2 x.pc (Nat.le_refl _) (by omega)
  let x₁ : A64St := { x with pc := xret.toNat }
  have step₀ : (a64LTSR code relocs).step x none x₁ := by
    have h := a64_step (codeAt_head hc) hd (ExecA64.br (s := x) (rn := r.bv.setWidth 5))
    rw [hv, hx] at h
    exact a64LTSR_step_of notExtern noReloc h
  have qp₀ := quietPointA64 (reds := reds) (abi := abi) quiet pcOf zone (s := x) (Nat.le_refl _)
    (by omega) (codeAt_head hc) hd (by rintro t ⟨_, _, h, _⟩; cases h)
  let v := m.mem.read64 (ctx + BitVec.ofNat 64 (mabi.ctxOff (.xReg 0)))
  let x₂ : A64St := { x with pc := xret.toNat + 4, x := Function.update x.x 0 v }
  have hf₁ : fetch32 code x₁.pc = some wl := codeAt_head hcs
  obtain ⟨-, notExtern₁, noReloc₁⟩ := xzone.2 x₁.pc (Nat.le_refl _) (by simp [x₁])
  have h28 : x₁.rsp 28 = ctx := by
    simp only [A64St.rsp, show (28 : Reg) ≠ 31 by decide, ite_false, x₁]
    rw [show (28 : Reg).toNat = 28 from rfl, regs.tracked 28 (.inl ⟨by decide, by decide, by decide⟩), r28]
  have step₁ : (a64LTSR code relocs).step x₁ none x₂ := by
    have e := ExecA64.ldStImm (s := x₁) (load := true) (rt := 0) (rn := 28) (off := imm)
    have h := a64_step hf₁ hdl e
    refine a64LTSR_step_of notExtern₁ noReloc₁ ?_
    convert h using 1
    simp only [A64St.transfer64, A64St.wz, A64St.adv, ite_true, show (0 : Reg) ≠ 31 by decide,
      ite_false, h28, himm, x₁, x₂, v]
    rw [← regs.mem]; rfl
  have qp₁ := quietPointA64 (reds := reds) (abi := abi) quiet pcOf xzone (s := x₁) (Nat.le_refl _)
    (by simp [x₁]) hf₁ hdl (by rintro t ⟨_, _, h, _⟩; cases h)
  have hf₂ : fetch32 code x₂.pc = some encode.aarch64.RET.bv := codeAt_head (codeAt_tail hcs)
  obtain ⟨-, notExtern₂, noReloc₂⟩ := xzone.2 x₂.pc (by simp [x₂]) (by simp [x₂])
  have h30 : x₂.x 30 = m.regs 30 := by
    simp only [x₂]; rw [Function.update_of_ne (by decide)]; exact regs.tracked 30 lr_tracked
  have step₂ : (a64LTSR code relocs).step x₂ none
      { x with pc := (m.regs 30).toNat, x := Function.update x.x 0 v } := by
    have h := a64_step hf₂ ret_spec (ExecA64.ret (s := x₂))
    rw [h30] at h
    exact a64LTSR_step_of notExtern₂ noReloc₂ h
  have qp₂ := quietPointA64 (reds := reds) (abi := abi) quiet pcOf xzone (s := x₂) (by simp [x₂])
    (by simp [x₂]) hf₂ ret_spec (by rintro t ⟨_, _, h, _⟩; cases h)
  exact ⟨x₂, .succ qp₀ step₀ (.succ qp₁ step₁ (QuietN.zero (I := a64LTSR code relocs) (abi := abi) (reds := reds)
    (costs := costs) x₂)), qp₂, step₂⟩

/-- **`TailJmpInd r` to `beamc_xret` from the entry activation** (AArch64): `x0` := `x_regs[0]`,
`ret` to the boot landing. -/
theorem xretTop_planA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState A64St W} {ms : State W} {r : Std.U8} {w : BitVec 32}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (rel : A64Rel mabi prog ms t.cpu)
    (hop : prog.opAt ms.func ms.m.pc = some (.TailJmpInd r)) (hrA : A64Reg r.val)
    (hx : ms.m.regs r.val = prog.xret) (frames : ms.frames = [])
    (ra : raOf Arch.a64 ms.m = prog.entryRet) (landing : prog.entryRet.toNat = ret)
    (hc : CodeAt code t.cpu.pc [w]) (hd : decodeA64 w = some (.br (r.bv.setWidth 5)))
    (zone : A64PlainZone code relocs costs t.cpu.pc (t.cpu.pc + 4))
    (stub : XRetStubA64 code relocs costs mabi prog.xret.toNat) :
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  simp only at rel hc zone
  have regs := rel.match_.2
  obtain ⟨u, qrun, qu, last⟩ := xret_runA64 (reds := reds) (abi := abi) quiet pcOf regs hrA hx
    rel.ctx hc hd zone stub
  have edge : MachEvStep Arch.a64 mabi prog tbl runtime ms []
      { ms with outcome := .returned (ctxWord mabi ms (.xReg 0)) } :=
    MachEvStep.xretTop running hop hx frames ra
  have hpc : (ms.m.regs 30).toNat = ret := by
    rw [← landing]
    exact congrArg BitVec.toNat ra
  have block : A64Block code relocs costs mabi prog ret dep start
      ⟨{ x with pc := (ms.m.regs 30).toNat, x := Function.update x.x 0 (ctxWord mabi ms (.xReg 0)) }, world⟩
      { ms with outcome := .returned (ctxWord mabi ms (.xReg 0)) } [] :=
    ⟨rfl, Or.inr (Or.inl ⟨ctxWord mabi ms (.xReg 0), rfl, pending, hpc,
      Function.update_self 0 (ctxWord mabi ms (.xReg 0)) x.x, regs.mem, by
        have h28 : x.x 28 = ms.proc.ctxAddr :=
          (regs.tracked 28 (.inl ⟨by decide, by decide, by decide⟩)).trans rel.ctx
        simpa [Function.update] using h28⟩)⟩
  have hvx : ms.m.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff (.xReg 0))) =
      ctxWord mabi ms (.xReg 0) := rfl
  rw [hvx] at last
  have ex := exit_of_quiet (runtime := runtime)
      (halt := fun u => abi.failStopAt u.cpu) (stuck := fun _ ms => ms.outcome = .fault)
      (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.a64 mabi prog tbl))
      (Block := A64Block code relocs costs mabi prog ret dep start)
      qrun qu last (k := 1) (by omega) (RelSeg.cons edge (.nil _)) rfl world block
  exact ⟨2, ⟨u, world⟩, ex⟩

/-- **`TailJmpInd r` to `beamc_xret` under a caller** (AArch64): `x0` := `x_regs[0]`, `ret` to
the caller's next op (as `retNested_planA64`). -/
theorem xretNested_planA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState A64St W} {ms : State W} {fr : MachFrame} {rest : List MachFrame}
    {r : Std.U8} {w : BitVec 32}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : A64Rel mabi prog ms t.cpu) (top : TopRetA64 mabi dep prog ms)
    (allStart : ∀ f k, start f k = true)
    (flagless : (prog.consts fr.func).logicFlags = false ∧ (prog.consts fr.func).shiftFlags = false)
    (hop : prog.opAt ms.func ms.m.pc = some (.TailJmpInd r)) (hrA : A64Reg r.val)
    (hx : ms.m.regs r.val = prog.xret) (hfr : ms.frames = fr :: rest)
    (hsp : ms.m.regs Arch.a64.spReg = fr.sp)
    (hra : raOf Arch.a64 ms.m = prog.retAddr fr.func fr.retOp)
    (hc : CodeAt code t.cpu.pc [w]) (hd : decodeA64 w = some (.br (r.bv.setWidth 5)))
    (zone : A64PlainZone code relocs costs t.cpu.pc (t.cpu.pc + 4))
    (stub : XRetStubA64 code relocs costs mabi prog.xret.toNat) :
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  simp only at rel hc zone
  obtain ⟨b0, lo, hi, ch, -, -⟩ := top
  rw [hfr] at ch
  obtain ⟨chEq, chDep, chTop, chAl, chRest⟩ := ch
  have sp31 : ms.m.regs 31 = fr.sp := hsp
  have regs := rel.match_.2
  have ra30 : ms.m.regs 30 = prog.retAddr fr.func fr.retOp := by simpa [raOf, Arch.a64] using hra
  obtain ⟨u, qrun, qu, last⟩ := xret_runA64 (reds := reds) (abi := abi) quiet pcOf regs hrA hx
    rel.ctx hc hd zone stub
  let v := ctxWord mabi ms (.xReg 0)
  let m0 : MState := ms.m.set Arch.a64.retReg v
  let m' : MState := a64RetM m0 (prog.consts fr.func) fr.retOp
  let ms2 : State W := { ms with m := m', func := fr.func, frames := rest, entered := true }
  have edge : MachEvStep Arch.a64 mabi prog tbl runtime ms [] ms2 :=
    MachEvStep.xret running hop hx hfr hsp hra (a64RetM_post m0 _ fr.retOp)
  have regs0 : RegsRel m0 { x with x := Function.update x.x 0 v } :=
    rel_write_keep regs (d := 0) (.inl ⟨by decide, by decide, by decide⟩) v
  have regs2 : RegsRel m' { x with pc := (ms.m.regs 30).toNat, x := Function.update x.x 0 v } :=
    a64RetM_rel fr.retOp _ regs0 flagless
  have keep : ∀ q, q ≠ 0 → m'.regs q = ms.m.regs q := fun q hq => by
    simp only [m', m0, a64RetM, MState.set, Arch.a64]; rw [Function.update_of_ne hq]
  have sp2 : m'.regs 31 = fr.sp := by rw [keep 31 (by decide)]; exact sp31
  have rel2 : A64Rel mabi prog ms2 { x with pc := (ms.m.regs 30).toNat, x := Function.update x.x 0 v } := by
    refine ⟨⟨?_, regs2⟩, ?_, ?_, ?_, ?_⟩
    · show (ms.m.regs 30).toNat = opAddrOf prog fr.func fr.retOp
      rw [ra30]; rfl
    · show m'.regs 28 = ms.proc.ctxAddr
      rw [keep 28 (by decide)]; exact rel.ctx
    · show ms.stackLo.toNat ≤ (m'.regs 31).toNat
      rw [sp2, ← sp31]; exact rel.stackLo
    · show (m'.regs 31).toNat ≤ ms.stackTop.toNat
      rw [sp2]; exact chTop
    · have h := rel.sep
      have hwc : ctxWord mabi ms2 .heapLimit = ctxWord mabi ms .heapLimit := rfl
      unfold Separated at h ⊢
      rw [hwc]
      refine ⟨?_, h.2.1, h.2.2.1, ?_⟩
      · show (m'.regs 26).toNat ≤ _
        rw [keep 26 (by decide)]; exact h.1
      · show _ ≤ (m'.regs 26).toNat
        rw [keep 26 (by decide)]; exact h.2.2.2
  have hfs : prog.frameSize fr.func ≤ (actSpA64 b0 rest).toNat := by omega
  have hv : (BitVec.ofNat 64 (prog.frameSize fr.func)).toNat = prog.frameSize fr.func :=
    Nat.mod_eq_of_lt (by have := (actSpA64 b0 rest).isLt; omega)
  have top2 : TopRetA64 mabi dep prog ms2 := by
    refine ⟨b0, lo, hi, chRest, fun _ => ?_, ?_⟩
    · show ms.stackLo.toNat + prog.frameSize fr.func ≤ (actSpA64 b0 rest).toNat
      have := rel.stackLo; simp only [Arch.a64] at this; rw [sp31] at this; omega
    · show m'.regs 31 = if dep fr.func fr.retOp then actSpA64 b0 rest -
        BitVec.ofNat 64 (prog.frameSize fr.func) else actSpA64 b0 rest
      rw [chDep, if_pos rfl, sp2]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hv]; exact hfs), hv]
      omega
  have facts2 : TopFactsA64 dep prog ms2 := by
    refine ⟨rfl, fun _ => rfl, ?_⟩
    show (m'.regs 31).toNat % 16 = 0
    rw [sp2]; exact chAl
  have block : A64Block code relocs costs mabi prog ret dep start
      ⟨{ x with pc := (ms.m.regs 30).toNat, x := Function.update x.x 0 v }, world⟩ ms2 [] :=
    ⟨rfl, Or.inl ⟨running, pending, rel2, top2, facts2, allStart _ _, hw⟩⟩
  have hvx : ms.m.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff (.xReg 0))) = v := rfl
  rw [hvx] at last
  have ex := exit_of_quiet (runtime := runtime)
      (halt := fun u => abi.failStopAt u.cpu) (stuck := fun _ ms => ms.outcome = .fault)
      (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.a64 mabi prog tbl))
      (Block := A64Block code relocs costs mabi prog ret dep start)
      qrun qu last (k := 1) (by omega) (RelSeg.cons edge (.nil _)) rfl world block
  exact ⟨2, ⟨u, world⟩, ex⟩

/-- **`CallInd r` to `beamc_xret`** (`callXret`, E2-APPLYMFA-RESTATE; AArch64): `blr r` links `x30`
to the next op and lands on the stub, whose `ldr x0, [x28, #X_REGS]; ret` loads `x_regs[0]` and
returns to the next op: the same activation, SP and frames, `x0` the x register, `x30` the link. -/
theorem callXretGen_planA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState A64St W} {ms : State W} {r : Std.U8} {n : Std.U32} {w : BitVec 32}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : A64Rel mabi prog ms t.cpu) (top : TopRetA64 mabi dep prog ms)
    (facts : TopFactsA64 dep prog ms) (allStart : ∀ f k, start f k = true)
    (flagless : (prog.consts ms.func).logicFlags = false ∧ (prog.consts ms.func).shiftFlags = false)
    (hop : prog.opAt ms.func ms.m.pc = some (.CallInd r n)) (hrA : A64Reg r.val)
    (hx : ms.m.regs r.val = prog.xret) (hnone : prog.funcAt prog.xret = none)
    (depth : dep ms.func (ms.m.pc + 1) = dep ms.func ms.m.pc)
    (hc : CodeAt code t.cpu.pc [w]) (hd : decodeA64 w = some (.blr (r.bv.setWidth 5)))
    (zone : A64PlainZone code relocs costs t.cpu.pc (t.cpu.pc + 4))
    (next : opAddrOf prog ms.func (ms.m.pc + 1) = t.cpu.pc + 4)
    (stub : XRetStubA64 code relocs costs mabi prog.xret.toNat) :
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  simp only at rel hc zone next
  have regs := rel.match_.2
  obtain ⟨wl, imm, hcs, hdl, himm, xzone⟩ := stub
  obtain ⟨-, notExtern, noReloc⟩ := zone.2 x.pc (Nat.le_refl _) (by omega)
  have hv : x.rz (r.bv.setWidth 5) = ms.m.regs r.val := rel_reg regs hrA
  -- `blr r`
  let x₁ : A64St := a64Linked x (ms.m.regs r.val).toNat
  have step0 : (a64LTS code).step x none x₁ := by
    have h := a64_step (codeAt_head hc) hd (ExecA64.blr (s := x) (rn := r.bv.setWidth 5))
    rw [hv] at h
    convert h using 2
    simp only [x₁, a64Linked, A64St.wz, if_neg (show (30 : Reg) ≠ 31 by decide)]
    all_goals rfl
  have step₀ : (a64LTSR code relocs).step x none x₁ := a64LTSR_step_of notExtern noReloc step0
  have qp₀ := quietPointA64 (reds := reds) (abi := abi) quiet pcOf zone (s := x) (Nat.le_refl _)
    (by omega) (codeAt_head hc) hd (by rintro t ⟨_, _, h, _⟩; cases h)
  have pc₁ : x₁.pc = prog.xret.toNat := by simp only [x₁, a64Linked]; rw [hx]
  -- `ldr x0, [x28, #X_REGS]`
  let v := ctxWord mabi ms (.xReg 0)
  let x₂ : A64St := { x₁ with pc := prog.xret.toNat + 4, x := Function.update x₁.x 0 v }
  have hf₁ : fetch32 code x₁.pc = some wl := by rw [pc₁]; exact codeAt_head hcs
  obtain ⟨-, notExtern₁, noReloc₁⟩ := xzone.2 x₁.pc (by rw [pc₁]) (by rw [pc₁]; omega)
  have h28 : x₁.rsp 28 = ms.proc.ctxAddr := by
    simp only [A64St.rsp, show (28 : Reg) ≠ 31 by decide, ite_false, x₁, a64Linked]
    rw [show (28 : Reg).toNat = 28 from rfl, Function.update_of_ne (by decide),
      regs.tracked 28 (.inl ⟨by decide, by decide, by decide⟩)]
    exact rel.ctx
  have step₁ : (a64LTSR code relocs).step x₁ none x₂ := by
    have e := ExecA64.ldStImm (s := x₁) (load := true) (rt := 0) (rn := 28) (off := imm)
    have h := a64_step hf₁ hdl e
    refine a64LTSR_step_of notExtern₁ noReloc₁ ?_
    convert h using 1
    simp only [A64St.transfer64, A64St.wz, A64St.adv, ite_true, show (0 : Reg) ≠ 31 by decide,
      ite_false, h28, himm, x₂, v, pc₁]
    simp only [x₁, a64Linked, ctxWord]
    rw [regs.mem]; rfl
  have qp₁ := quietPointA64 (reds := reds) (abi := abi) quiet pcOf xzone (s := x₁) (by rw [pc₁])
    (by rw [pc₁]; omega) hf₁ hdl (by rintro t ⟨_, _, h, _⟩; cases h)
  -- `ret`
  have hf₂ : fetch32 code x₂.pc = some encode.aarch64.RET.bv := codeAt_head (codeAt_tail hcs)
  obtain ⟨-, notExtern₂, noReloc₂⟩ := xzone.2 x₂.pc (by simp [x₂]) (by simp [x₂])
  have ra : prog.retAddr ms.func (ms.m.pc + 1) = BitVec.ofNat 64 (x.pc + 4) := by
    rw [← next]; simp [opAddrOf]
  have h30 : x₂.x 30 = prog.retAddr ms.func (ms.m.pc + 1) := by
    simp only [x₂, x₁, a64Linked]
    rw [Function.update_of_ne (by decide), Function.update_self, ra]
  let x₃ : A64St := { x₂ with pc := (prog.retAddr ms.func (ms.m.pc + 1)).toNat }
  have step₂ : (a64LTSR code relocs).step x₂ none x₃ := by
    have h := a64_step hf₂ ret_spec (ExecA64.ret (s := x₂))
    rw [h30] at h
    exact a64LTSR_step_of notExtern₂ noReloc₂ h
  have qp₂ := quietPointA64 (reds := reds) (abi := abi) quiet pcOf xzone (s := x₂) (by simp [x₂])
    (by simp [x₂]) hf₂ ret_spec (by rintro t ⟨_, _, h, _⟩; cases h)
  -- the machine side
  let m₁ := a64CallM ms.m (prog.consts ms.func) (prog.retAddr ms.func (ms.m.pc + 1))
  let m0 : MState := m₁.set Arch.a64.retReg v
  let m' : MState := a64RetM m0 (prog.consts ms.func) (ms.m.pc + 1)
  have room' : ms.stackLo.toNat + Arch.a64.raPush ≤ (ms.m.regs Arch.a64.spReg).toNat := by
    have := rel.stackLo; simpa [Arch.a64] using this
  have edge : MachEvStep Arch.a64 mabi prog tbl runtime ms [] { ms with m := m' } :=
    MachEvStep.callXret running hop hx hnone room' (a64CallM_post ms.m _ _) (a64RetM_post m0 _ _)
  have regs1 : RegsRel m₁ x₁ := by
    have := a64CallM_rel (env := prog.consts ms.func) (ra := BitVec.ofNat 64 (x.pc + 4))
      (ms.m.regs r.val).toNat regs flagless
    simp only [m₁, x₁, a64Linked, ra]; exact this
  have regs0 : RegsRel m0 { x₁ with x := Function.update x₁.x 0 v } :=
    rel_write_keep regs1 (d := 0) (.inl ⟨by decide, by decide, by decide⟩) v
  have regs2 : RegsRel m' x₃ := a64RetM_rel (ms.m.pc + 1) _ regs0 flagless
  have keep : ∀ q, q ≠ 0 → q ≠ 30 → m'.regs q = ms.m.regs q := fun q h0 h30 => by
    simp only [m', m0, m₁, a64RetM, a64CallM, MState.set, Arch.a64]
    rw [Function.update_of_ne h0, Function.update_of_ne h30]
  have sp2 : m'.regs 31 = ms.m.regs 31 := keep 31 (by decide) (by decide)
  have rel2 : A64Rel mabi prog { ms with m := m' } x₃ := by
    refine ⟨⟨?_, regs2⟩, ?_, ?_, ?_, ?_⟩
    · show (prog.retAddr ms.func (ms.m.pc + 1)).toNat = opAddrOf prog ms.func (ms.m.pc + 1)
      rfl
    · show m'.regs 28 = ms.proc.ctxAddr
      rw [keep 28 (by decide) (by decide)]; exact rel.ctx
    · show ms.stackLo.toNat ≤ (m'.regs 31).toNat
      rw [sp2]; exact rel.stackLo
    · show (m'.regs 31).toNat ≤ ms.stackTop.toNat
      rw [sp2]; exact rel.stackTop
    · have h := rel.sep
      have hwc : ctxWord mabi { ms with m := m' } .heapLimit = ctxWord mabi ms .heapLimit := rfl
      unfold Separated at h ⊢
      rw [hwc]
      refine ⟨?_, h.2.1, h.2.2⟩
      show (m'.regs 26).toNat ≤ _
      rw [keep 26 (by decide) (by decide)]; exact h.1
  have top2 : TopRetA64 mabi dep prog { ms with m := m' } := top.keepSp sp2 depth
  have facts2 : TopFactsA64 dep prog { ms with m := m' } := facts.keep (by show prog.consts ms.func = _; exact facts.1.symm) sp2 depth
  have block : A64Block code relocs costs mabi prog ret dep start ⟨x₃, world⟩ { ms with m := m' } [] :=
    ⟨rfl, Or.inl ⟨running, pending, rel2, top2, facts2, allStart _ _, hw⟩⟩
  have ex := exit_of_quiet (runtime := runtime)
      (halt := fun u => abi.failStopAt u.cpu) (stuck := fun _ ms => ms.outcome = .fault)
      (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.a64 mabi prog tbl))
      (Block := A64Block code relocs costs mabi prog ret dep start)
      (.succ qp₀ step₀ (.succ qp₁ step₁ (QuietN.zero (I := a64LTSR code relocs) (abi := abi)
        (reds := reds) (costs := costs) x₂))) qp₂ step₂ (k := 1) (by omega)
      (RelSeg.cons edge (.nil _)) rfl world block
  exact ⟨2, ⟨x₂, world⟩, ex⟩

end BeamcProofs.Top
