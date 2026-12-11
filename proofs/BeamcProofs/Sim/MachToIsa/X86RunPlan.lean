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
* `X86XretTopPlan`: OPEN named premise for `TailJmpInd` to `beamc_xret` at top level.
-/
import BeamcProofs.Sim.MachToIsa.X86FirstHop

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv
open BeamcProofs.Top (Lane BlockExit RelSeg)

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI X86St W}
  {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}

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
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep ms u :=
  ⟨0, t, .zero t, BlockExit.prefix
    (RelSeg.cons (MachEvStep.trap (arch := Arch.x86) (abi := mabi) (tbl := tbl)
      (runtime := runtime) running hop) (.nil _)) rfl
    (fault_exit (ms := { ms with outcome := .fault }) quiet pcOf trapNoSite ud2)⟩

/-- **`Ret` of the entry activation**: where the depth table says the frame is down, SP is the
boot SP, whose word is `entryRet` (`TopRet`). -/
theorem retTop_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} (running : ms.outcome = .running)
    (pending : ms.proc.pendingExit = none) (rel : IsaMachEvRelX86 mabi prog ms t.cpu)
    (top : TopRet mabi dep prog ms) (hop : prog.opAt ms.func ms.m.pc = some .Ret)
    (frames : ms.frames = []) (landing : prog.entryRet.toNat = ret)
    (flat : dep ms.func ms.m.pc = false)
    (hb : X86BytesAt code t.cpu.pc retBytes) (notExtern : ¬ X86ExternAt code relocs t.cpu.pc)
    (noReloc : X86NoRelocAt code relocs t.cpu.pc) (noSite : costs t.cpu.pc = none) :
    ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep ms u := by
  obtain ⟨b, hb', -, -, hsp⟩ := top
  rw [flat] at hsp
  simp only [Bool.false_eq_true, ↓reduceIte] at hsp
  exact ⟨0, t, .zero t, retTop_exit quiet pcOf running pending rel hop frames landing
    (by show ms.m.mem.read64 (ms.m.regs 4) = _; rw [hsp]; exact hb') hb notExtern noReloc noSite⟩

/-- **One `sub rsp, n` / `add rsp, n`** at a quiet point: one native step to a block start of `ms'`,
one `MachEv` edge. -/
theorem rspImm_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {op : mach.AluOp} {c : Std.U8} (hop : op = .Sub ∧ c = 236#u8 ∨ op = .Add ∧ c = 196#u8)
    {n : Nat} (hn : n < 2 ^ 31) {t : EventState X86St W} {ms ms' : State W}
    (hb : X86BytesAt code t.cpu.pc (rspImmBytes c n)) (notExtern : ¬ X86ExternAt code relocs t.cpu.pc)
    (noReloc : X86NoRelocAt code relocs t.cpu.pc) (noSite : costs t.cpu.pc = none)
    (edge : MachEvStep Arch.x86 mabi prog tbl runtime ms [] ms')
    (block : X86Block code mabi prog ret dep
      ⟨(t.cpu.alu op 4 (BitVec.ofNat 64 n)).adv (rspImmBytes c n).length, t.world⟩ ms' []) :
    ∃ k u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) k t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep ms u := by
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
    (hb : X86BytesAt code t.cpu.pc (rspImmBytes 236#u8 frame.val))
    (notExtern : ¬ X86ExternAt code relocs t.cpu.pc) (noReloc : X86NoRelocAt code relocs t.cpu.pc)
    (noSite : costs t.cpu.pc = none)
    (next : opAddrOf prog ms.func (ms.m.pc + 1) =
      t.cpu.pc + (rspImmBytes 236#u8 frame.val).length) :
    ∃ k u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) k t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep ms u := by
  obtain ⟨b, hb', lo, hi, hsp⟩ := top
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
    ⟨b, hb', lo, hi, by
      show m'.regs 4 = if dep ms.func m'.pc then _ else _
      have hpc : m'.pc = ms.m.pc + 1 := rfl
      rw [hpc, up, hsize]; exact sp'⟩
  exact rspImm_plan quiet pcOf (.inl ⟨rfl, rfl⟩) hf hb notExtern noReloc noSite edge
    ⟨rfl, Or.inl ⟨running, pending, frames, rel', top'⟩⟩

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
    (hb : X86BytesAt code t.cpu.pc (rspImmBytes 196#u8 frame.val))
    (notExtern : ¬ X86ExternAt code relocs t.cpu.pc) (noReloc : X86NoRelocAt code relocs t.cpu.pc)
    (noSite : costs t.cpu.pc = none)
    (next : opAddrOf prog ms.func (ms.m.pc + 1) =
      t.cpu.pc + (rspImmBytes 196#u8 frame.val).length) :
    ∃ k u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) k t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep ms u := by
  obtain ⟨b, hb', lo, hi, hsp⟩ := top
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
    ⟨b, hb', lo, hi, by
      show m'.regs 4 = if dep ms.func m'.pc then _ else _
      have hpc : m'.pc = ms.m.pc + 1 := rfl
      rw [hpc, down]; exact sp'⟩
  exact rspImm_plan quiet pcOf (.inr ⟨rfl, rfl⟩) hf hb notExtern noReloc noSite edge
    ⟨rfl, Or.inl ⟨running, pending, frames, rel', top'⟩⟩

/-- **`TailJmpInd r` to a function** (`jmp r64`): one native step to the callee's entry, the
`tailInd` edge. The entry activation stays the entry activation: SP is the boot SP here (depth
flat) and at the callee's op 0 (`flat0`). -/
theorem tailInd_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {r : Std.U8} {f : Nat} {bs : List Std.U8}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (frames : ms.frames = []) (rel : IsaMachEvRelX86 mabi prog ms t.cpu)
    (top : TopRet mabi dep prog ms) (hop : prog.opAt ms.func ms.m.pc = some (.TailJmpInd r))
    (hr16 : r.val < 16) (hfun : prog.funcAt (ms.m.regs r.val) = some f)
    (hlt : f < prog.funcs.length) (entry : opAddrOf prog f 0 = (ms.m.regs r.val).toNat)
    (flat : dep ms.func ms.m.pc = false) (flat0 : dep f 0 = false)
    (hb : X86BytesAt code t.cpu.pc bs)
    (hd : decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 4, some (.reg (r.bv.setWidth 4)), []⟩)
    (notExtern : ¬ X86ExternAt code relocs t.cpu.pc) (noReloc : X86NoRelocAt code relocs t.cpu.pc)
    (noSite : costs t.cpu.pc = none) :
    ∃ k u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) k t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep ms u := by
  obtain ⟨b, hb', lo, hi, hsp⟩ := top
  rw [flat] at hsp
  simp only [Bool.false_eq_true, ↓reduceIte] at hsp
  obtain ⟨x, world⟩ := t
  simp only at rel hb notExtern noReloc noSite
  have regs := rel.match_.2
  have hv : x.r (r.bv.setWidth 4).toNat = ms.m.regs r.val := by
    rw [x86_reg4 r hr16]; exact regs.regs r.val hr16
  have step := x86LTSR_step_of notExtern noReloc (x86_step hb hd (ExecX86.jmpReg (s := x)))
  have det := x86LTSR_det_at (relocs := relocs) hb hd (by
    rintro ⟨d, r', heq, -⟩
    simp only [Inst.mk.injEq] at heq
    exact absurd heq.1 (by decide))
  have inText : x.pc < code.length := by
    obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil (decodeX86_ne_nil hd)
    exact hb.lt_length
  let m' := x86TailState ms.m (prog.consts f)
  have edge : MachEvStep Arch.x86 mabi prog tbl runtime ms []
      { ms with m := m', func := f, entered := false } :=
    MachEvStep.tailInd running hop hfun hlt (x86TailState_post ms.m (prog.consts f))
  have rel' : IsaMachEvRelX86 mabi prog { ms with m := m', func := f, entered := false }
      { x with pc := (x.r (r.bv.setWidth 4).toNat).toNat } :=
    { match_ := ⟨by show _ = opAddrOf prog f 0; rw [hv, entry], x86TailState_rel regs _ _⟩
      ctx := rel.ctx, stackLo := rel.stackLo, stackTop := rel.stackTop, sep := rel.sep
      ret := fun fr member => by simp [frames] at member }
  have top' : TopRet mabi dep prog { ms with m := m', func := f, entered := false } :=
    ⟨b, hb', lo, hi, by
      show ms.m.regs 4 = if dep f 0 then _ else _
      rw [flat0]; exact hsp⟩
  exact ⟨0, ⟨x, world⟩, .zero _, single_exit quiet pcOf inText noSite det step (k := 1) (by omega)
    (RelSeg.cons edge (.nil _)) ⟨rfl, Or.inl ⟨running, pending, frames, rel', top'⟩⟩⟩

variable (code relocs abi runtime reds costs mabi prog tbl ret dep) in
/-- **OPEN (B4, to be closed by 22:00): the entry activation's tail jump to `beamc_xret`.**
`beamc_xret` is compiled code in the same text (`encode_xret`: `mov rax, [r15 + X_REGS]; ret`),
so this is provable: `x86_xret_machEv` to `beamc_xret`, its two instructions, the return landing.
Until then it is a named premise of the first hop (scoreboard OPEN, not TCB). -/
def X86XretTopPlan : Prop :=
  ∀ {t : EventState X86St W} {ms : State W} {r : Std.U8}, ms.outcome = .running →
    ms.proc.pendingExit = none → ms.frames = [] → IsaMachEvRelX86 mabi prog ms t.cpu →
    TopRet mabi dep prog ms → prog.opAt ms.func ms.m.pc = some (.TailJmpInd r) →
    ms.m.regs r.val = prog.xret →
    ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep ms u

/-- **The running blocks from the ops**: labels are merged into the next op's block; every other
op gives its plan (`other`). -/
theorem runningPlan_of
    (labelAddr : ∀ f pc l, prog.opAt f pc = some (.Label l) →
      opAddrOf prog f (pc + 1) = opAddrOf prog f pc)
    (labelDep : ∀ f pc l, prog.opAt f pc = some (.Label l) → dep f (pc + 1) = dep f pc)
    (labelCall : ∀ f pc l, prog.opAt f pc = some (.Label l) → tbl.calleeAt prog f (pc + 1) = none)
    (other : ∀ {t : EventState X86St W} {ms : State W}, ms.outcome = .running →
      ms.proc.pendingExit = none → ms.frames = [] → IsaMachEvRelX86 mabi prog ms t.cpu →
      TopRet mabi dep prog ms → Guard Arch.x86 mabi prog tbl ms →
      (∀ l, prog.opAt ms.func ms.m.pc ≠ some (.Label l)) →
      ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep ms u) :
    RunningPlan code relocs abi runtime reds costs mabi prog tbl ret dep := by
  intro t ms running pending frames rel top guard
  suffices main : ∀ N (ms : State W), ((prog.funcs[ms.func]?).map List.length).getD 0 ≤ ms.m.pc + N →
      ms.outcome = .running → ms.proc.pendingExit = none → ms.frames = [] →
      IsaMachEvRelX86 mabi prog ms t.cpu → TopRet mabi dep prog ms → Guard Arch.x86 mabi prog tbl ms →
      ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep ms u from
    main _ ms (Nat.le_add_left _ _) running pending frames rel top guard
  intro N
  induction N with
  | zero =>
    intro ms bound running pending frames rel top guard
    refine other running pending frames rel top guard fun l hl => ?_
    obtain ⟨ops, hf, -, lt⟩ := Prog.opAt_lt hl
    rw [hf] at bound
    simp only [Option.map_some, Option.getD_some] at bound
    omega
  | succ N ih =>
    intro ms bound running pending frames rel top guard
    by_cases isLabel : ∃ l, prog.opAt ms.func ms.m.pc = some (.Label l)
    · obtain ⟨l, hl⟩ := isLabel
      obtain ⟨ops, hf, hop, -⟩ := Prog.opAt_lt hl
      have edge : MachEvStep Arch.x86 mabi prog tbl runtime ms [] { ms with m := ms.m.adv } :=
        MachEvStep.localOp running hf (MachStep.label hop)
      have rel' : IsaMachEvRelX86 mabi prog { ms with m := ms.m.adv } t.cpu :=
        rel.keep frames ⟨by rw [rel.match_.1]; exact (labelAddr _ _ _ hl).symm, rel.match_.2⟩
          (fun _ _ => rfl) rfl
      have top' : TopRet mabi dep prog { ms with m := ms.m.adv } :=
        top.keep rfl rfl (labelDep _ _ _ hl)
      have guard' : Guard Arch.x86 mabi prog tbl { ms with m := ms.m.adv } := by
        intro c hc
        have none := labelCall _ _ _ hl
        simp only [MState.adv] at hc
        rw [none] at hc; cases hc
      exact plan_prefix edge (ih { ms with m := ms.m.adv }
        (by simp only [MState.adv]; omega) running pending frames rel' top' guard')
    · exact other running pending frames rel top guard fun l hl => isLabel ⟨l, hl⟩

end BeamcProofs.Sim
