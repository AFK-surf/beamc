/-
**The running blocks of the first hop on x86-64 (B4)**: `RunningPlan` from the op at the pc.

* `runningPlan_of`: labels have no bytes, so a running state at a `Label` is merged into the next
  op's block (`plan_prefix`, by recursion on the ops left); every other op supplies its own plan.
* `trap_plan`: `Trap` at a `ud2`: the fault edge into the fault block (no native step).
* `retTop_plan`: `Ret` of the entry activation (`frames = []`, depth flat): `TopRet` puts the boot
  return address at SP, the `retTop` edge, the return landing.
* `frameEnter_plan` / `frameExit_plan`: `sub rsp, n` / `add rsp, n` with no CSR; the depth table
  moves between the boot SP and the boot SP less the frame.
* `tailInd_plan`: `TailJmpInd` to a function, `jmp r64` to its entry, the `tailInd` edge.
* `xretTop_plan`: `TailJmpInd` to `beamc_xret` at top level: `jmp`, `mov rax, [r15 + X_REGS]`,
  `ret` to the return landing.
* `TopRet.store`: a `Store` whose word is apart from the boot return slot keeps `TopRet`; the two
  F0 forms: `apart_ctx` (a real `ctx` field, outside the stack by `Separated`) and `apart_frame`
  (`[rsp + off]` inside the frame, below the boot SP).
-/
import BeamcProofs.Sim.MachToIsa.X86FirstHop

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv
open BeamcProofs.Top (Lane BlockExit RelSeg)

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI X86St W}
  {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}
  {start : Nat → Nat → Bool}

/-- An op of a function lies inside it. -/
theorem Prog.opAt_lt {f pc : Nat} {op : mach.MachOp} (h : prog.opAt f pc = some op) :
    ∃ ops, prog.funcs[f]? = some ops ∧ ops[pc]? = some op ∧ pc < ops.length := by
  unfold Prog.opAt at h
  cases hf : prog.funcs[f]? with
  | none => rw [hf] at h; cases h
  | some ops =>
    rw [hf] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    exact ⟨ops, rfl, h, (List.getElem?_eq_some_iff.mp h).1⟩

/-- **`Trap`**: the fault edge leads to the fault block at the same `ud2`. -/
theorem trap_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (trapNoSite : ∀ p, X86BytesAt code p [15#u8, 11#u8] → costs p = none)
    {t : EventState X86St W} {ms : State W} (running : ms.outcome = .running)
    (hop : prog.opAt ms.func ms.m.pc = some .Trap) (ud2 : X86BytesAt code t.cpu.pc [15#u8, 11#u8]) :
    ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u :=
  ⟨0, t, .zero t, BlockExit.prefix
    (RelSeg.cons (MachEvStep.trap (arch := Arch.x86) (abi := mabi) (tbl := tbl)
      (runtime := runtime) running hop) (.nil _)) rfl
    (fault_exit (ms := { ms with outcome := .fault }) quiet pcOf trapNoSite rfl ud2)⟩

/-- **`Ret` of the entry activation**: the return address is `entryRet` (`Guard`'s `RetKept`). -/
theorem retTop_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} (running : ms.outcome = .running)
    (pending : ms.proc.pendingExit = none) (rel : IsaMachEvRelX86 mabi prog ms t.cpu)
    (ra : raOf Arch.x86 ms.m = prog.entryRet) (hop : prog.opAt ms.func ms.m.pc = some .Ret)
    (frames : ms.frames = []) (landing : prog.entryRet.toNat = ret)
    (hb : X86BytesAt code t.cpu.pc retBytes) (notExtern : ¬ X86ExternAt code relocs t.cpu.pc)
    (noReloc : X86NoRelocAt code relocs t.cpu.pc) (noSite : costs t.cpu.pc = none) :
    ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  exact ⟨0, t, .zero t, retTop_exit quiet pcOf running pending rel hop frames landing
    ra hb notExtern noReloc noSite⟩

/-- **One `sub rsp, n` / `add rsp, n`** at a quiet point: one native step to a block start of `ms'`,
one `MachEv` edge. -/
theorem rspImm_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {op : mach.AluOp} {c : Std.U8} (hop : op = .Sub ∧ c = 236#u8 ∨ op = .Add ∧ c = 196#u8)
    {n : Nat} (hn : n < 2 ^ 31) {t : EventState X86St W} {ms ms' : State W}
    (hb : X86BytesAt code t.cpu.pc (rspImmBytes c n)) (notExtern : ¬ X86ExternAt code relocs t.cpu.pc)
    (noReloc : X86NoRelocAt code relocs t.cpu.pc) (noSite : costs t.cpu.pc = none)
    (edge : MachEvStep Arch.x86 mabi prog tbl runtime ms [] ms')
    (block : X86Block code mabi prog ret dep start
      ⟨(t.cpu.alu op 4 (BitVec.ofNat 64 n)).adv (rspImmBytes c n).length, t.world⟩ ms' []) :
    ∃ k u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) k t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  simp only at hb notExtern noReloc noSite block
  obtain ⟨i, hd, hx, hpfx⟩ := rspImm_exec op c hop n hn x
  have step := x86LTSR_step_of notExtern noReloc (x86_step hb hd hx)
  have det := x86LTSR_det_at (relocs := relocs) hb hd (by
    rintro ⟨d, r, rfl, -⟩
    exact absurd hpfx (by simp))
  have inText : x.pc < code.length := by
    unfold rspImmBytes at hb; split at hb <;> exact hb.lt_length
  exact ⟨0, ⟨x, world⟩, .zero _, single_exit quiet pcOf inText noSite det step (k := 1) (by omega)
    (RelSeg.cons edge (.nil _)) block⟩

/-- The `MState` after `sub rsp, frame` / `add rsp, frame` with no CSR to save. -/
def rspMState (m : MState) (sp : BitVec 64) : MState where
  pc := m.pc + 1
  regs := Function.update m.regs 4 sp
  flags := none
  mem := m.mem
  mulOverflow := none
  xflags := none
  env := m.env

theorem rspMState_regsRel {m : MState} {x : X86St} (hr : RegsRelX86 m x) (op : mach.AluOp)
    (v : BitVec 64) (len : Nat) :
    RegsRelX86 (rspMState m (aluVal op (m.regs 4) v)) ((x.alu op 4 v).adv len) := by
  have h4 : x.r 4 = m.regs 4 := hr.tracked 4 (Or.inl (by decide))
  refine ⟨fun q hq => ?_, fun a b hab => ?_, ?_, fun ov hov => ?_, fun src hs => ?_⟩
  · simp only [X86St.adv, X86St.alu, X86St.write, toNat_four4, rspMState]
    by_cases h : q = 4
    · subst h; simp [h4]
    · simp [Function.update_of_ne h, hr.tracked q hq]
  · simp [rspMState] at hab
  · simp only [X86St.adv, X86St.alu, X86St.write, rspMState]; exact hr.mem
  · simp [rspMState] at hov
  · simp [rspMState] at hs

/-- **`FrameEnter frame`** with no CSR to save (`sub rsp, frame`): the frame goes up where the
depth table says so; the guard room below the boot SP holds it. -/
theorem frameEnter_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {frame : Std.U32} (running : ms.outcome = .running)
    (pending : ms.proc.pendingExit = none) (frames : ms.frames = [])
    (rel : IsaMachEvRelX86 mabi prog ms t.cpu) (top : TopRet mabi dep prog ms)
    (hop : prog.opAt ms.func ms.m.pc = some (.FrameEnter frame)) (hf0 : frame.val ≠ 0)
    (hf : frame.val < 2 ^ 31) (noCsr : prog.saved Arch.x86 ms.func = [])
    (hsize : prog.frameSize ms.func = frame.val) (room : frame.val ≤ mabi.stackGuard)
    (flat : dep ms.func ms.m.pc = false) (up : dep ms.func (ms.m.pc + 1) = true)
    (startNext : start ms.func (ms.m.pc + 1) = true) (facts : TopFacts dep prog ms)
    (h8 : frame.val % 8 = 0)
    (hb : X86BytesAt code t.cpu.pc (rspImmBytes 236#u8 frame.val))
    (notExtern : ¬ X86ExternAt code relocs t.cpu.pc) (noReloc : X86NoRelocAt code relocs t.cpu.pc)
    (noSite : costs t.cpu.pc = none)
    (next : opAddrOf prog ms.func (ms.m.pc + 1) =
      t.cpu.pc + (rspImmBytes 236#u8 frame.val).length) :
    ∃ k u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) k t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨b, lo, hi, hsp⟩ := top
  rw [flat] at hsp
  simp only [Bool.false_eq_true, ↓reduceIte] at hsp
  let m' := rspMState ms.m (aluVal .Sub (ms.m.regs 4) (BitVec.ofNat 64 frame.val))
  have post : FrameEnterPost Arch.x86 (prog.saved Arch.x86 ms.func) frame.val ms.m m' := by
    rw [noCsr]
    refine ⟨by simp [m', rspMState, Arch.x86, aluVal], fun q hq => ?_, fun k hk => ?_,
      fun lr slot h => ?_, fun a _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp [m', rspMState, Function.update_of_ne (show q ≠ 4 from hq)]
    · simp at hk
    · simp [Arch.x86] at h
  have edge : MachEvStep Arch.x86 mabi prog tbl runtime ms [] { ms with m := m', entered := true } :=
    MachEvStep.frameEnter running hop hf0 post
  have sp' : m'.regs 4 = b - BitVec.ofNat 64 frame.val := by
    simp [m', rspMState, aluVal, hsp]
  have rel' : IsaMachEvRelX86 mabi prog { ms with m := m', entered := true }
      ((t.cpu.alu .Sub 4 (BitVec.ofNat 64 frame.val)).adv (rspImmBytes 236#u8 frame.val).length) :=
    IsaMachEvRelX86.moveSp (ms := { ms with entered := true })
      { match_ := rel.match_, ctx := rel.ctx, stackLo := rel.stackLo, stackTop := rel.stackTop,
        sep := rel.sep, ret := rel.ret } frames
      ⟨by simp [X86St.adv, X86St.alu, X86St.write, m', rspMState, next, rel.match_.1],
        rspMState_regsRel rel.match_.2 .Sub _ _⟩
      (fun r hr => by rcases hr with rfl | rfl <;> simp [m', rspMState])
      (by rw [sp']; have := rel.stackLo; bv_omega) (by rw [sp']; have := rel.stackTop; bv_omega)
      rfl
  have top' : TopRet mabi dep prog { ms with m := m', entered := true } :=
    ⟨b, lo, hi, by
      show m'.regs 4 = if dep ms.func m'.pc then _ else _
      have hpc : m'.pc = ms.m.pc + 1 := rfl
      rw [hpc, up, hsize]; exact sp'⟩
  have facts' : TopFacts dep prog { ms with m := m', entered := true } := by
    obtain ⟨henv, -, hal⟩ := facts
    refine ⟨henv, fun _ => rfl, ?_⟩
    show (m'.regs 4).toNat % 8 = 0
    rw [sp']
    rw [hsp] at hal
    have hf2 : frame.val < 2147483648 := hf
    have hfr : frame.val ≤ b.toNat := by have := lo; omega
    have hv : (BitVec.ofNat 64 frame.val).toNat = frame.val :=
      Nat.mod_eq_of_lt (Nat.lt_trans hf2 (by norm_num))
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hv]; exact hfr), hv]
    omega
  exact rspImm_plan quiet pcOf (.inl ⟨rfl, rfl⟩) hf hb notExtern noReloc noSite edge
    ⟨rfl, Or.inl ⟨running, pending, frames, rel', top', facts', startNext⟩⟩

/-- **`FrameExit frame`** with no CSR to restore (`add rsp, frame`): the frame goes down back to
the boot SP. -/
theorem frameExit_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {frame : Std.U32} (running : ms.outcome = .running)
    (pending : ms.proc.pendingExit = none) (frames : ms.frames = [])
    (rel : IsaMachEvRelX86 mabi prog ms t.cpu) (top : TopRet mabi dep prog ms)
    (hop : prog.opAt ms.func ms.m.pc = some (.FrameExit frame)) (hf0 : frame.val ≠ 0)
    (hf : frame.val < 2 ^ 31) (noCsr : prog.saved Arch.x86 ms.func = [])
    (hsize : prog.frameSize ms.func = frame.val)
    (upHere : dep ms.func ms.m.pc = true) (down : dep ms.func (ms.m.pc + 1) = false)
    (startNext : start ms.func (ms.m.pc + 1) = true) (facts : TopFacts dep prog ms)
    (h8 : frame.val % 8 = 0) (room : frame.val ≤ mabi.stackGuard)
    (hb : X86BytesAt code t.cpu.pc (rspImmBytes 196#u8 frame.val))
    (notExtern : ¬ X86ExternAt code relocs t.cpu.pc) (noReloc : X86NoRelocAt code relocs t.cpu.pc)
    (noSite : costs t.cpu.pc = none)
    (next : opAddrOf prog ms.func (ms.m.pc + 1) =
      t.cpu.pc + (rspImmBytes 196#u8 frame.val).length) :
    ∃ k u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) k t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨b, lo, hi, hsp⟩ := top
  rw [upHere, hsize] at hsp
  simp only [↓reduceIte] at hsp
  let m' := rspMState ms.m (aluVal .Add (ms.m.regs 4) (BitVec.ofNat 64 frame.val))
  have post : FrameExitPost Arch.x86 (prog.saved Arch.x86 ms.func) frame.val ms.m m' := by
    rw [noCsr]
    refine ⟨by simp [m', rspMState, Arch.x86, aluVal], fun k hk => ?_, fun lr slot h => ?_,
      fun q hq _ _ => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp at hk
    · simp [Arch.x86] at h
    · simp [m', rspMState, Function.update_of_ne (show q ≠ 4 from hq)]
  have edge : MachEvStep Arch.x86 mabi prog tbl runtime ms [] { ms with m := m' } :=
    MachEvStep.frameExit running hop hf0 post
  have sp' : m'.regs 4 = b := by
    simp [m', rspMState, aluVal, hsp]
  have rel' : IsaMachEvRelX86 mabi prog { ms with m := m' }
      ((t.cpu.alu .Add 4 (BitVec.ofNat 64 frame.val)).adv (rspImmBytes 196#u8 frame.val).length) :=
    IsaMachEvRelX86.moveSp rel frames
      ⟨by simp [X86St.adv, X86St.alu, X86St.write, m', rspMState, next, rel.match_.1],
        rspMState_regsRel rel.match_.2 .Add _ _⟩
      (fun r hr => by rcases hr with rfl | rfl <;> simp [m', rspMState])
      (by rw [sp']; omega) (by rw [sp']; omega) rfl
  have top' : TopRet mabi dep prog { ms with m := m' } :=
    ⟨b, lo, hi, by
      show m'.regs 4 = if dep ms.func m'.pc then _ else _
      have hpc : m'.pc = ms.m.pc + 1 := rfl
      rw [hpc, down]; exact sp'⟩
  have facts' : TopFacts dep prog { ms with m := m' } := by
    obtain ⟨henv, -, hal⟩ := facts
    refine ⟨henv, fun h => ?_, ?_⟩
    · have hpc : m'.pc = ms.m.pc + 1 := rfl
      simp only at h; rw [hpc, down] at h; cases h
    · show (m'.regs 4).toNat % 8 = 0
      rw [sp']
      rw [hsp] at hal
      have hf2 : frame.val < 2147483648 := hf
      have hfr : frame.val ≤ b.toNat := by have := lo; omega
      have hv : (BitVec.ofNat 64 frame.val).toNat = frame.val :=
        Nat.mod_eq_of_lt (Nat.lt_trans hf2 (by norm_num))
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hv]; exact hfr), hv] at hal
      omega
  exact rspImm_plan quiet pcOf (.inr ⟨rfl, rfl⟩) hf hb notExtern noReloc noSite edge
    ⟨rfl, Or.inl ⟨running, pending, frames, rel', top', facts', startNext⟩⟩

/-- A state at a decoded, non-NaN instruction inside a plain zone is a quiet point. -/
theorem quietPoint_of (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {lo hi : Nat} (zone : X86PlainZone code relocs costs lo hi) {s : X86St} {bs : List Std.U8}
    {i : Inst} (hlo : lo ≤ s.pc) (hhi : s.pc < hi) (hb : X86BytesAt code s.pc bs)
    (hd : decodeX86 (bs.map (·.bv)) = some i) (notNan : ¬ X86NanSelf s i) :
    QuietPoint (x86LTSR code relocs) abi reds costs s := by
  obtain ⟨noSite, -, -⟩ := zone.2 _ hlo hhi
  obtain ⟨noBif, noGc, noOther, noExit, noReturn, -⟩ := quiet s (Nat.lt_of_lt_of_le hhi zone.1)
  exact ⟨by rw [pcOf]; exact noSite, noBif, noGc, noOther, noExit, noReturn,
    x86LTSR_det_at hb hd notNan⟩

/-- **`TailJmpInd r` to a function** (`jmp r64`): to the callee's x-entry, an arity-0 x-entry
(`encode_xentry`: `jmp rel32` to the callee's op 0, no argument loads; arity ≥ 1 entries load
arguments from `ctx.x_regs`, which `tailInd` does not model: OPEN `MACHEV-XENTRY-ARGS`), then to
op 0; the `tailInd` edge. The entry activation stays the entry activation: SP is the boot SP here
(depth flat) and at the callee's op 0 (`flat0`). -/
theorem tailInd_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {r : Std.U8} {f : Nat} {bs : List Std.U8}
    {de : BitVec 32}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (frames : ms.frames = []) (rel : IsaMachEvRelX86 mabi prog ms t.cpu)
    (top : TopRet mabi dep prog ms) (hop : prog.opAt ms.func ms.m.pc = some (.TailJmpInd r))
    (hr16 : r.val < 16) (hfun : prog.funcAt (ms.m.regs r.val) = some f)
    (hlt : f < prog.funcs.length)
    (xentry : X86BytesAt code (ms.m.regs r.val).toNat (jmp32Bytes de))
    (xentryT : x86Target (ms.m.regs r.val).toNat 5 de = some (opAddrOf prog f 0))
    (ezone : X86PlainZone code relocs costs (ms.m.regs r.val).toNat ((ms.m.regs r.val).toNat + 1))
    (flat : dep ms.func ms.m.pc = false) (flat0 : dep f 0 = false) (start0 : start f 0 = true)
    (facts : TopFacts dep prog ms) (hb : X86BytesAt code t.cpu.pc bs)
    (hd : decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 4, some (.reg (r.bv.setWidth 4)), []⟩)
    (zone : X86PlainZone code relocs costs t.cpu.pc (t.cpu.pc + 1)) :
    ∃ k u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) k t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨b, lo, hi, hsp⟩ := top
  rw [flat] at hsp
  simp only [Bool.false_eq_true, ↓reduceIte] at hsp
  obtain ⟨x, world⟩ := t
  simp only at rel hb zone
  have regs := rel.match_.2
  have hv : x.r (r.bv.setWidth 4).toNat = ms.m.regs r.val := by
    rw [x86_reg4 r hr16]; exact regs.regs r.val hr16
  have notNan : ∀ {s : X86St} {i : Inst}, i.pfx = 0 → ¬ X86NanSelf s i := by
    rintro s i hp ⟨d', r', heq, -⟩
    rw [heq] at hp; simp at hp
  -- `jmp r64` to the x-entry
  obtain ⟨-, notExtern, noReloc⟩ := zone.2 x.pc (Nat.le_refl _) (Nat.lt_succ_self _)
  let x₁ : X86St := { x with pc := (x.r (r.bv.setWidth 4).toNat).toNat }
  have pc₁ : x₁.pc = (ms.m.regs r.val).toNat := by show (x.r _).toNat = _; rw [hv]
  have step₀ : (x86LTSR code relocs).step x none x₁ :=
    x86LTSR_step_of notExtern noReloc (x86_step hb hd (ExecX86.jmpReg (s := x)))
  have qp₀ := quietPoint_of (relocs := relocs) (reds := reds) quiet pcOf zone (Nat.le_refl _)
    (Nat.lt_succ_self _) hb hd (notNan rfl)
  -- the x-entry's `jmp rel32` to op 0
  have hs₁ : X86BytesAt code x₁.pc (jmp32Bytes de) := by rw [pc₁]; exact xentry
  obtain ⟨-, notExtern₁, noReloc₁⟩ := ezone.2 x₁.pc (by rw [pc₁]) (by rw [pc₁]; omega)
  let x₂ : X86St := { x₁ with pc := opAddrOf prog f 0 }
  have step₁ : (x86LTSR code relocs).step x₁ none x₂ := by
    refine x86LTSR_step_of notExtern₁ noReloc₁ (x86_step hs₁ (decode_jmp32 de) ?_)
    rw [jmp32Bytes_length]
    simp only [le32, List.map_cons, List.map_nil]
    apply ExecX86.jmp
    convert (show x86Target x₁.pc 5 de = some (opAddrOf prog f 0) by rw [pc₁]; exact xentryT)
      using 2
    exact le32val_le32 de
  have qp₁ := quietPoint_of (relocs := relocs) (reds := reds) quiet pcOf ezone (by rw [pc₁])
    (by rw [pc₁]; omega) hs₁ (decode_jmp32 de) (notNan rfl)
  let m' := x86TailState ms.m (prog.consts f)
  have edge : MachEvStep Arch.x86 mabi prog tbl runtime ms []
      { ms with m := m', func := f, entered := false } :=
    MachEvStep.tailInd running hop hfun hlt (x86TailState_post ms.m (prog.consts f))
  have rel' : IsaMachEvRelX86 mabi prog { ms with m := m', func := f, entered := false } x₂ :=
    { match_ := ⟨rfl, x86TailState_rel (s := x) regs _ _⟩
      ctx := rel.ctx, stackLo := rel.stackLo, stackTop := rel.stackTop, sep := rel.sep
      ret := fun fr member => by simp [frames] at member }
  have top' : TopRet mabi dep prog { ms with m := m', func := f, entered := false } :=
    ⟨b, lo, hi, by
      show ms.m.regs 4 = if dep f 0 then _ else _
      rw [flat0]; exact hsp⟩
  have facts' : TopFacts dep prog { ms with m := m', func := f, entered := false } :=
    by
      refine ⟨rfl, fun h => ?_, facts.2.2⟩
      change dep f 0 = true at h
      rw [flat0] at h; cases h
  refine ⟨1, ⟨x₁, world⟩, ?_⟩
  exact exit_of_quiet (runtime := runtime) (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.x86 mabi prog tbl))
    (Block := X86Block code mabi prog ret dep start)
    (.succ qp₀ step₀ (.zero _)) qp₁ step₁ (k := 1) (by omega)
    (RelSeg.cons edge (.nil _)) rfl world
    ⟨rfl, Or.inl ⟨running, pending, frames, rel', top', facts', start0⟩⟩

/-- The bytes of `beamc_xret` on x86-64 (`encode_xret`): `mov rax, [r15 + 0x68]` (`CTX_OFF_X_REGS`). -/
def xretLoadBytes : List Std.U8 := [73#u8, 139#u8, 71#u8, 104#u8]

/-- **`TailJmpInd r` to `beamc_xret` in the entry activation** (`xretTop`): `jmp r64` to
`beamc_xret`, its `mov rax, [r15 + X_REGS]` and its `ret` to the return landing with `x_regs[0]`
in `rax`. One `MachEv` edge; the first two instructions are the lane, the `ret` the exit. -/
theorem xretTop_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {r : Std.U8} {bs : List Std.U8}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (frames : ms.frames = []) (rel : IsaMachEvRelX86 mabi prog ms t.cpu)
    (top : TopRet mabi dep prog ms)
    (slot : ∀ b : BitVec 64, ms.m.regs 4 =
      (if dep ms.func ms.m.pc then b - BitVec.ofNat 64 (prog.frameSize ms.func) else b) →
      ms.m.mem.read64 b = prog.entryRet)
    (hop : prog.opAt ms.func ms.m.pc = some (.TailJmpInd r))
    (hr16 : r.val < 16) (hx : ms.m.regs r.val = prog.xret)
    (flat : dep ms.func ms.m.pc = false) (landing : prog.entryRet.toNat = ret)
    (hb : X86BytesAt code t.cpu.pc bs)
    (hd : decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 4, some (.reg (r.bv.setWidth 4)), []⟩)
    (zone : X86PlainZone code relocs costs t.cpu.pc (t.cpu.pc + 1))
    (xload : X86BytesAt code prog.xret.toNat xretLoadBytes)
    (xret : X86BytesAt code (prog.xret.toNat + 4) retBytes)
    (xzone : X86PlainZone code relocs costs prog.xret.toNat (prog.xret.toNat + 5))
    (xoff : mabi.ctxOff (.xReg 0) = 104) :
    ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨b, -, -, hsp⟩ := top
  have hb' := slot b hsp
  rw [flat] at hsp
  simp only [Bool.false_eq_true, ↓reduceIte] at hsp
  obtain ⟨x, world⟩ := t
  simp only at rel hb zone
  have regs := rel.match_.2
  have hv : x.r (r.bv.setWidth 4).toNat = ms.m.regs r.val := by
    rw [x86_reg4 r hr16]; exact regs.regs r.val hr16
  have sp : x.r 4 = ms.m.regs 4 := regs.tracked 4 (Or.inl (by decide))
  have ctx : x.r 15 = ms.proc.ctxAddr := by
    rw [regs.tracked 15 (Or.inl (by decide))]; exact rel.ctx
  obtain ⟨-, notExtern, noReloc⟩ := zone.2 x.pc (Nat.le_refl _) (Nat.lt_succ_self _)
  -- the jump
  let x₁ : X86St := { x with pc := (x.r (r.bv.setWidth 4).toNat).toNat }
  have pc₁ : x₁.pc = prog.xret.toNat := by show (x.r _).toNat = _; rw [hv, hx]
  have step₀ : (x86LTSR code relocs).step x none x₁ :=
    x86LTSR_step_of notExtern noReloc (x86_step hb hd ExecX86.jmpReg)
  have qp₀ := quietPoint_of (relocs := relocs) (reds := reds) quiet pcOf zone (Nat.le_refl _)
    (Nat.lt_succ_self _) hb hd (by
      rintro ⟨d, r', heq, -⟩
      simp only [Inst.mk.injEq] at heq
      exact absurd heq.1 (by decide))
  -- the load
  have dload : decodeX86 (xretLoadBytes.map (·.bv)) =
      some ⟨0, true, [0x8B], 0, some (.mem 15 104#32), []⟩ := by decide
  let x₂ : X86St := (x₁.write 0 (x₁.mem.read64 (x₁.addr 15 104#32))).adv xretLoadBytes.length
  have xload₁ : X86BytesAt code x₁.pc xretLoadBytes := by rw [pc₁]; exact xload
  obtain ⟨-, notExtern₁, noReloc₁⟩ := xzone.2 x₁.pc (by omega) (by omega)
  have step₁ : (x86LTSR code relocs).step x₁ none x₂ :=
    x86LTSR_step_of notExtern₁ noReloc₁ (x86_step xload₁ dload ExecX86.load64)
  have qp₁ := quietPoint_of (relocs := relocs) (reds := reds) quiet pcOf xzone (by omega)
    (by omega) xload₁ dload (by
      rintro ⟨d, r', heq, -⟩
      simp only [Inst.mk.injEq] at heq
      exact absurd heq.1 (by decide))
  -- the return
  have pc₂ : x₂.pc = prog.xret.toNat + 4 := by
    show x₁.pc + 4 = _; rw [pc₁]
  have dret : decodeX86 (retBytes.map (·.bv)) = some ⟨0, false, [0xC3], 0, none, []⟩ := by decide
  have xret₂ : X86BytesAt code x₂.pc retBytes := by rw [pc₂]; exact xret
  obtain ⟨-, notExtern₂, noReloc₂⟩ := xzone.2 x₂.pc (by omega) (by omega)
  have step₂ : (x86LTSR code relocs).step x₂ none x₂.ret :=
    x86LTSR_step_of notExtern₂ noReloc₂ (x86_step xret₂ dret ExecX86.ret)
  have qp₂ := quietPoint_of (relocs := relocs) (reds := reds) quiet pcOf xzone (by omega)
    (by omega) xret₂ dret (by
      rintro ⟨d, r', heq, -⟩
      simp only [Inst.mk.injEq] at heq
      exact absurd heq.1 (by decide))
  have edge : MachEvStep Arch.x86 mabi prog tbl runtime ms []
      { ms with outcome := .returned (ctxWord mabi ms (.xReg 0)) } :=
    MachEvStep.xretTop running hop hx frames (by
      show ms.m.mem.read64 (ms.m.regs 4) = _; rw [hsp]; exact hb')
  have mem₂ : x₂.mem = ms.m.mem := regs.mem
  have sp₂ : x₂.r 4 = ms.m.regs 4 := by
    simp [x₂, x₁, X86St.adv, X86St.write, sp]
  have rax₂ : x₂.r 0 = ctxWord mabi ms (.xReg 0) := by
    have : x₂.r 0 = x.mem.read64 (x.r 15 + (104#32).signExtend 64) := by
      simp [x₂, x₁, X86St.adv, X86St.write, X86St.addr]
    rw [this, ctx, regs.mem, ctxWord, xoff]; rfl
  refine ⟨2, ⟨x₂, world⟩, ?_⟩
  refine exit_of_quiet (runtime := runtime) (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.x86 mabi prog tbl))
    (Block := X86Block code mabi prog ret dep start)
    (.succ qp₀ step₀ (.succ qp₁ step₁ (.zero _))) qp₂ step₂ (k := 1) (by omega)
    (RelSeg.cons edge (.nil _)) rfl world
    ⟨rfl, Or.inr (Or.inl ⟨ctxWord mabi ms (.xReg 0), rfl, pending, ?_, ?_, ?_⟩)⟩
  · show (x₂.mem.read64 (x₂.r 4)).toNat = ret
    rw [mem₂, sp₂, hsp, hb', landing]
  · show (x₂.ret.r 0) = _
    simp only [X86St.ret, X86St.write]
    rw [Function.update_of_ne (by decide)]; exact rax₂
  · show x₂.ret.mem = ms.m.mem
    simp only [X86St.ret, X86St.write]; exact mem₂

/-- **The running blocks from the ops**: labels are merged into the next op's block; every other
op gives its plan (`other`). -/
theorem runningPlan_of {inv : State W → Prop}
    (closed : ∀ {a tr b}, inv a → MachEvStep Arch.x86 mabi prog tbl runtime a tr b → inv b)
    (labelAddr : ∀ f pc l, prog.opAt f pc = some (.Label l) →
      opAddrOf prog f (pc + 1) = opAddrOf prog f pc)
    (labelDep : ∀ f pc l, prog.opAt f pc = some (.Label l) → dep f (pc + 1) = dep f pc)
    (labelCall : ∀ f pc l, prog.opAt f pc = some (.Label l) → tbl.calleeAt prog f (pc + 1) = none)
    (labelStart : ∀ f pc l, prog.opAt f pc = some (.Label l) → start f pc = true →
      start f (pc + 1) = true)
    (other : ∀ {t : EventState X86St W} {ms : State W}, ms.outcome = .running →
      ms.proc.pendingExit = none → ms.frames = [] → IsaMachEvRelX86 mabi prog ms t.cpu →
      TopRet mabi dep prog ms → TopFacts dep prog ms → start ms.func ms.m.pc = true → inv ms → Guard Arch.x86 mabi prog tbl ms →
      (∀ l, prog.opAt ms.func ms.m.pc ≠ some (.Label l)) →
      ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u) :
    RunningPlan code relocs abi runtime reds costs mabi prog tbl ret dep start inv := by
  intro t ms running pending frames rel top facts starts hinv guard
  suffices main : ∀ N (ms : State W), ((prog.funcs[ms.func]?).map List.length).getD 0 ≤ ms.m.pc + N →
      ms.outcome = .running → ms.proc.pendingExit = none → ms.frames = [] →
      IsaMachEvRelX86 mabi prog ms t.cpu → TopRet mabi dep prog ms → TopFacts dep prog ms → start ms.func ms.m.pc = true → inv ms →
      Guard Arch.x86 mabi prog tbl ms → ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u from
    main _ ms (Nat.le_add_left _ _) running pending frames rel top facts starts hinv guard
  intro N
  induction N with
  | zero =>
    intro ms bound running pending frames rel top facts starts hinv guard
    refine other running pending frames rel top facts starts hinv guard fun l hl => ?_
    obtain ⟨ops, hf, -, lt⟩ := Prog.opAt_lt hl
    rw [hf] at bound
    simp only [Option.map_some, Option.getD_some] at bound
    omega
  | succ N ih =>
    intro ms bound running pending frames rel top facts starts hinv guard
    by_cases isLabel : ∃ l, prog.opAt ms.func ms.m.pc = some (.Label l)
    · obtain ⟨l, hl⟩ := isLabel
      obtain ⟨ops, hf, hop, -⟩ := Prog.opAt_lt hl
      have edge : MachEvStep Arch.x86 mabi prog tbl runtime ms [] { ms with m := ms.m.adv } :=
        MachEvStep.localOp running hf (MachStep.label hop) (.of_mem rfl)
      have rel' : IsaMachEvRelX86 mabi prog { ms with m := ms.m.adv } t.cpu :=
        rel.keep frames ⟨by rw [rel.match_.1]; exact (labelAddr _ _ _ hl).symm, rel.match_.2⟩
          (fun _ _ => rfl) rfl
      have top' : TopRet mabi dep prog { ms with m := ms.m.adv } :=
        top.keep rfl rfl (labelDep _ _ _ hl)
      have guard' : Guard Arch.x86 mabi prog tbl { ms with m := ms.m.adv } := by
        refine ⟨fun c hc => ?_, fun ops' hops' => ?_, fun ops' hops' top' hret => ?_⟩
        · have none := labelCall _ _ _ hl
          simp only [MState.adv] at hc
          rw [none] at hc; cases hc
        · have hl' : ops'[ms.m.pc]? = some (.Label l) := by
            simpa only [Prog.opAt, hops', Option.bind_eq_bind, Option.bind_some] using hl
          have k := guard.2.1 ops' hops'
          show WriteKeptAt mabi ms ops' (nextNonLabel ops' (ms.m.pc + 1))
          rw [nextNonLabel_label hl']
          exact k
        · have hl' : ops'[ms.m.pc]? = some (.Label l) := by
            simpa only [Prog.opAt, hops', Option.bind_eq_bind, Option.bind_some] using hl
          change ops'[nextNonLabel ops' (ms.m.pc + 1)]? = some .Ret ∨
            ∃ r, ops'[nextNonLabel ops' (ms.m.pc + 1)]? = some (.TailJmpInd r) ∧
              ms.m.regs r.val = prog.xret ∧ prog.funcAt prog.xret = none at hret
          rw [nextNonLabel_label hl'] at hret
          exact guard.2.2 ops' hops' top' hret
      exact plan_prefix edge (ih { ms with m := ms.m.adv }
        (by simp only [MState.adv]; omega) running pending frames rel' top'
        (facts.keep rfl rfl (labelDep _ _ _ hl)) (labelStart _ _ _ hl starts)
        (closed hinv edge) guard')
    · exact other running pending frames rel top facts starts hinv guard fun l hl => isLabel ⟨l, hl⟩

/-- **A store apart from the boot return slot keeps `TopRet`** (SP and the depth kept). -/
theorem TopRet.store {ms : State W} {r b : Nat} {off : Std.I32} (top : TopRet mabi dep prog ms)
    (depth : dep ms.func (ms.m.pc + 1) = dep ms.func ms.m.pc)
    (away : ∀ bs : BitVec 64, ms.m.regs 4 =
      (if dep ms.func ms.m.pc then bs - BitVec.ofNat 64 (prog.frameSize ms.func) else bs) →
      mabi.stackGuard + ms.stackLo.toNat ≤ bs.toNat → bs.toNat + 8 ≤ ms.stackTop.toNat →
      Far bs (ms.m.addr b off)) :
    TopRet mabi dep prog { ms with m := (ms.m.store64 r b off).adv } := by
  obtain ⟨bs, lo, hi, hsp⟩ := top
  refine ⟨bs, lo, hi, ?_⟩
  show ms.m.regs 4 = if dep ms.func (ms.m.pc + 1) then _ else _
  rw [depth]; exact hsp

/-- Two words that do not overlap as numbers (and do not wrap) are `Far`. -/
theorem far_of_sep {a b : BitVec 64} (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) : Far a b := by
  unfold Far
  rw [BitVec.toNat_sub]
  rcases h with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- A real `ctx` word is apart from any word of the stack (`Separated`). -/
theorem apart_ctx {ms : State W} {g : CtxField} {bs : BitVec 64}
    (sep : Separated Arch.x86 mabi ms) (real : CtxReal mabi g)
    (lo : ms.stackLo.toNat ≤ bs.toNat) (hi : bs.toNat + 8 ≤ ms.stackTop.toNat) :
    Far bs (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff g)) := by
  obtain ⟨wrap, -, stk⟩ := (sep.2.2 g real)
  have := ms.stackTop.isLt
  exact far_of_sep (by omega) (by omega) wrap

/-- A word `[rsp + o]` inside the frame (`o + 8 ≤ frame`) while the frame is up lies below the
boot SP, apart from the boot return slot. -/
theorem apart_frame {sp bs o : BitVec 64} {fs : Nat} (hsp : sp = bs - BitVec.ofNat 64 fs)
    (room : fs ≤ bs.toNat) (hbs : bs.toNat + 8 ≤ 2 ^ 64) (ho : o.toNat + 8 ≤ fs) :
    Far bs (sp + o) := by
  have hfs : fs < 2 ^ 64 := by omega
  have hf : (BitVec.ofNat 64 fs).toNat = fs := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfs]
  subst hsp
  unfold Far
  have := o.isLt
  bv_omega


/-- **The return group of the entry activation** (`MovRI r0 19; FrameExit frame; Ret`, one site of
the encoder: `jmp` to the shared epilogue stub `mov eax, 19; add rsp, frame; ret`): three `MachEv`
edges (`localOp`, `frameExit`, `retTop`); the `jmp`, the `mov` and the `add` are the lane, the
`ret` to the return landing the exit. The frame is up at the group (`dep`), so `add rsp` brings SP
back to the boot SP, whose word is `entryRet` (`TopRet`). -/
theorem retGroup_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {ops : List mach.MachOp} {frame : Std.U32}
    {d : BitVec 32} {stub : Nat}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (frames : ms.frames = []) (rel : IsaMachEvRelX86 mabi prog ms t.cpu)
    (top : TopRet mabi dep prog ms)
    (slot : ∀ b : BitVec 64, ms.m.regs 4 =
      (if dep ms.func ms.m.pc then b - BitVec.ofNat 64 (prog.frameSize ms.func) else b) →
      ms.m.mem.read64 b = prog.entryRet)
    (hfn : prog.funcs[ms.func]? = some ops)
    (h0 : ops[ms.m.pc]? = some (.MovRI 0#u8 19#u64))
    (h1 : prog.opAt ms.func (ms.m.pc + 1) = some (.FrameExit frame))
    (h2 : prog.opAt ms.func (ms.m.pc + 1 + 1) = some .Ret)
    (hf0 : frame.val ≠ 0) (hf : frame.val ≤ 127) (noCsr : prog.saved Arch.x86 ms.func = [])
    (hsize : prog.frameSize ms.func = frame.val) (up : dep ms.func ms.m.pc = true)
    (landing : prog.entryRet.toNat = ret)
    (hs : X86BytesAt code t.cpu.pc (jmp32Bytes d)) (ht : x86Target t.cpu.pc 5 d = some stub)
    (zone : X86PlainZone code relocs costs t.cpu.pc (t.cpu.pc + 1))
    (hstub : X86BytesAt code stub
      (F0SiteWitness.movEax19Bytes ++ rspImmBytes 196#u8 frame.val ++ retBytes))
    (szone : X86PlainZone code relocs costs stub (stub + 10)) :
    ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨b, -, -, hsp⟩ := top
  have hb' := slot b hsp
  rw [up, hsize] at hsp
  simp only [↓reduceIte] at hsp
  obtain ⟨x, world⟩ := t
  simp only at rel hs ht zone
  have regs := rel.match_.2
  have sp : x.r 4 = ms.m.regs 4 := regs.tracked 4 (Or.inl (by decide))
  have hlen : (rspImmBytes 196#u8 frame.val).length = 4 := by
    unfold rspImmBytes; simp [hf]
  have notNan : ∀ {s : X86St} {i : Inst}, i.pfx = 0 → ¬ X86NanSelf s i := by
    rintro s i hp ⟨d', r', heq, -⟩
    rw [heq] at hp; simp at hp
  -- the jump to the stub
  obtain ⟨-, notExtern₀, noReloc₀⟩ := zone.2 x.pc (Nat.le_refl _) (Nat.lt_succ_self _)
  let x₁ : X86St := { x with pc := stub }
  have step₀ : (x86LTSR code relocs).step x none x₁ := by
    refine x86LTSR_step_of notExtern₀ noReloc₀ (x86_step hs (decode_jmp32 d) ?_)
    rw [jmp32Bytes_length]
    simp only [le32, List.map_cons, List.map_nil]
    apply ExecX86.jmp
    convert ht using 2
    exact le32val_le32 d
  have qp₀ := quietPoint_of (relocs := relocs) (reds := reds) quiet pcOf zone (Nat.le_refl _)
    (Nat.lt_succ_self _) hs (decode_jmp32 d) (notNan rfl)
  -- `mov eax, 19`
  have hb₁ : X86BytesAt code x₁.pc F0SiteWitness.movEax19Bytes :=
    bytesAt_left (bytesAt_left hstub)
  let x₂ : X86St := (x₁.write 0 19).adv 5
  obtain ⟨-, notExtern₁, noReloc₁⟩ := szone.2 stub (Nat.le_refl _) (by omega)
  have step₁ : (x86LTSR code relocs).step x₁ none x₂ :=
    x86LTSR_step_of notExtern₁ noReloc₁
      (x86_step hb₁ F0SiteWitness.decode_movEax19 (ExecX86.movRI (n := 5) (d := 0) (v := 19) rfl rfl))
  have qp₁ := quietPoint_of (relocs := relocs) (reds := reds) quiet pcOf szone (Nat.le_refl _)
    (by show stub < stub + 10; omega) hb₁ F0SiteWitness.decode_movEax19 (notNan rfl)
  -- `add rsp, frame`
  have pc₂ : x₂.pc = stub + 5 := rfl
  have hb₂ : X86BytesAt code x₂.pc (rspImmBytes 196#u8 frame.val) := by
    have := bytesAt_right (bytesAt_left hstub)
    simpa [x₂, x₁, X86St.adv, X86St.write, F0SiteWitness.movEax19Bytes] using this
  have hf31 : frame.val < 2 ^ 31 := by omega
  obtain ⟨i₂, hd₂, hx₂, hp₂⟩ := rspImm_exec .Add 196#u8 (.inr ⟨rfl, rfl⟩) frame.val hf31 x₂
  let x₃ : X86St := (x₂.alu .Add 4 (BitVec.ofNat 64 frame.val)).adv (rspImmBytes 196#u8 frame.val).length
  obtain ⟨-, notExtern₂, noReloc₂⟩ := szone.2 x₂.pc (by omega) (by omega)
  have step₂ : (x86LTSR code relocs).step x₂ none x₃ :=
    x86LTSR_step_of notExtern₂ noReloc₂ (x86_step hb₂ hd₂ hx₂)
  have qp₂ := quietPoint_of (relocs := relocs) (reds := reds) quiet pcOf szone (by omega)
    (by omega) hb₂ hd₂ (notNan hp₂)
  -- `ret`
  have pc₃ : x₃.pc = stub + 9 := by
    show x₂.pc + _ = _; rw [hlen, pc₂]
  have hb₃ : X86BytesAt code x₃.pc retBytes := by
    have := bytesAt_right hstub
    rw [pc₃]; simpa [F0SiteWitness.movEax19Bytes, hlen] using this
  have dret : decodeX86 (retBytes.map (·.bv)) = some ⟨0, false, [0xC3], 0, none, []⟩ := by decide
  obtain ⟨-, notExtern₃, noReloc₃⟩ := szone.2 x₃.pc (by omega) (by omega)
  have step₃ : (x86LTSR code relocs).step x₃ none x₃.ret :=
    x86LTSR_step_of notExtern₃ noReloc₃ (x86_step hb₃ dret ExecX86.ret)
  have qp₃ := quietPoint_of (relocs := relocs) (reds := reds) quiet pcOf szone (by omega)
    (by omega) hb₃ dret (notNan rfl)
  -- the `MachEv` edges
  have gpr : IsGpr (0#u8) := by unfold IsGpr; decide
  let m₁ : MState := (ms.m.set (0#u8 : Std.U8).val (19#u64 : Std.U64).bv).adv
  have edge₁ : MachEvStep Arch.x86 mabi prog tbl runtime ms [] { ms with m := m₁ } :=
    MachEvStep.localOp running hfn (MachStep.movRI h0 gpr) (.of_mem rfl)
  let m₂ := rspMState m₁ (aluVal .Add (m₁.regs 4) (BitVec.ofNat 64 frame.val))
  have post : FrameExitPost Arch.x86 (prog.saved Arch.x86 ms.func) frame.val m₁ m₂ := by
    rw [noCsr]
    refine ⟨by simp [m₂, rspMState, Arch.x86, aluVal], fun k hk => ?_, fun lr slot h => ?_,
      fun q hq _ _ => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp at hk
    · simp [Arch.x86] at h
    · simp [m₂, rspMState, Function.update_of_ne (show q ≠ 4 from hq)]
  have edge₂ : MachEvStep Arch.x86 mabi prog tbl runtime { ms with m := m₁ } []
      { ms with m := m₂ } :=
    MachEvStep.frameExit running h1 hf0 post
  have sp₂ : m₂.regs 4 = b := by
    simp [m₂, m₁, rspMState, aluVal, MState.set, MState.adv, hsp]
  have mem₂ : m₂.mem = ms.m.mem := rfl
  have edge₃ : MachEvStep Arch.x86 mabi prog tbl runtime { ms with m := m₂ } []
      { ms with m := m₂, outcome := .returned (m₂.regs Arch.x86.retReg) } :=
    MachEvStep.retTop running h2 frames (by
      show m₂.mem.read64 (m₂.regs 4) = _; rw [sp₂, mem₂]; exact hb')
  have rax₂ : m₂.regs Arch.x86.retReg = 19 := by
    simp [m₂, m₁, rspMState, MState.set, MState.adv, Arch.x86]
  -- native values
  have sp₃ : x₃.r 4 = b := by
    simp [x₃, x₂, x₁, X86St.adv, X86St.alu, X86St.write, aluVal, sp, hsp]
  have mem₃ : x₃.mem = ms.m.mem := by
    simp only [x₃, x₂, x₁, X86St.adv, X86St.alu, X86St.write]; exact regs.mem
  have rax₃ : x₃.r 0 = 19 := by
    simp [x₃, x₂, x₁, X86St.adv, X86St.alu, X86St.write]
  refine ⟨3, ⟨x₃, world⟩, ?_⟩
  refine exit_of_quiet (runtime := runtime) (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.x86 mabi prog tbl))
    (Block := X86Block code mabi prog ret dep start)
    (.succ qp₀ step₀ (.succ qp₁ step₁ (.succ qp₂ step₂ (.zero _)))) qp₃ step₃ (k := 3) (by omega)
    (RelSeg.cons edge₁ (RelSeg.cons edge₂ (RelSeg.cons edge₃ (.nil _)))) rfl world
    ⟨rfl, Or.inr (Or.inl ⟨m₂.regs Arch.x86.retReg, rfl, pending, ?_, ?_, ?_⟩)⟩
  · show (x₃.mem.read64 (x₃.r 4)).toNat = ret
    rw [mem₃, sp₃, hb', landing]
  · show (x₃.ret.r 0) = _
    simp only [X86St.ret, X86St.write]
    rw [Function.update_of_ne (by decide), rax₂]; exact rax₃
  · show x₃.ret.mem = m₂.mem
    simp only [X86St.ret, X86St.write]; exact mem₃

/-- **`TailJmpInd r` in the entry activation**: the target is an x-entry (`tailInd_plan`) or
`beamc_xret` (`xretTop_plan`). Which one it is comes from the block-start invariant (`target`);
`funcAtOk` is the program's entry table read off once for every address. -/
theorem tailJmpInd_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {r : Std.U8} {bs : List Std.U8}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (frames : ms.frames = []) (rel : IsaMachEvRelX86 mabi prog ms t.cpu)
    (top : TopRet mabi dep prog ms) (facts : TopFacts dep prog ms)
    (slot : ∀ b : BitVec 64, ms.m.regs 4 =
      (if dep ms.func ms.m.pc then b - BitVec.ofNat 64 (prog.frameSize ms.func) else b) →
      ms.m.mem.read64 b = prog.entryRet)
    (hop : prog.opAt ms.func ms.m.pc = some (.TailJmpInd r))
    (hr16 : r.val < 16)
    (target : (∃ f, prog.funcAt (ms.m.regs r.val) = some f) ∨ ms.m.regs r.val = prog.xret)
    (funcAtOk : ∀ a f, prog.funcAt a = some f →
      f < prog.funcs.length ∧ (∃ de, X86BytesAt code a.toNat (jmp32Bytes de) ∧
        x86Target a.toNat 5 de = some (opAddrOf prog f 0) ∧
        X86PlainZone code relocs costs a.toNat (a.toNat + 1)) ∧ dep f 0 = false ∧
      start f 0 = true)
    (flat : dep ms.func ms.m.pc = false) (landing : prog.entryRet.toNat = ret)
    (hb : X86BytesAt code t.cpu.pc bs)
    (hd : decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 4, some (.reg (r.bv.setWidth 4)), []⟩)
    (zone : X86PlainZone code relocs costs t.cpu.pc (t.cpu.pc + 1))
    (xload : X86BytesAt code prog.xret.toNat xretLoadBytes)
    (xret : X86BytesAt code (prog.xret.toNat + 4) retBytes)
    (xzone : X86PlainZone code relocs costs prog.xret.toNat (prog.xret.toNat + 5))
    (xoff : mabi.ctxOff (.xReg 0) = 104) :
    ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  rcases target with ⟨f, hfun⟩ | hx
  · obtain ⟨hlt, ⟨de, xentry, xentryT, ezone⟩, flat0, start0⟩ := funcAtOk _ _ hfun
    exact tailInd_plan quiet pcOf running pending frames rel top hop hr16 hfun hlt xentry xentryT
      ezone flat flat0 start0 facts hb hd zone
  · exact xretTop_plan quiet pcOf running pending frames rel top slot hop hr16 hx flat landing hb hd zone
      xload xret xzone xoff

end BeamcProofs.Sim
