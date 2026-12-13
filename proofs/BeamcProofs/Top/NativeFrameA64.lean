import BeamcProofs.Top.NativeRunPlanA64
import BeamcProofs.Sim.MachToIsa.A64FrameIn

/-!
# `FrameEnter` / `FrameExit` blocks on AArch64 (`nativeMachEv`)

The frame words run within their bytes (`a64_emit_frameEnter_machEvIn` /
`a64_emit_frameExit_machEvIn`, `A64FrameIn.lean`) to a state related to the `MachEv` frame post;
the run is the block's lane and the next op's block is its exit (as `frameEnterGen_plan` /
`frameExitGen_plan` on x86-64). On AArch64 the frame holds the saved CSRs and the link register,
SP stays 16-aligned (`A64FrameOk.al`).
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

theorem frame_toNat_a64 {frame : Nat} (h : frame ≤ 32768) : (BitVec.ofNat 64 frame).toNat = frame :=
  Nat.mod_eq_of_lt (by omega)

/-- **`FrameEnter frame`** (AArch64): `sub sp` and the CSR/LR stores run within their words; the
frame goes up where the depth table says so. -/
theorem frameEnterGen_planA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState A64St W} {ms : State W} {frame : Std.U32} {mask : Nat} {ws : List (BitVec 32)}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : A64Rel mabi prog ms t.cpu)
    (top : TopRetA64 mabi dep prog ms) (facts : TopFactsA64 dep prog ms)
    (hop : prog.opAt ms.func ms.m.pc = some (.FrameEnter frame))
    (hf : A64FrameOk frame.val mask)
    (hsaved : prog.saved Arch.a64 ms.func = savedCsrs Arch.a64.csrs mask)
    (hsize : prog.frameSize ms.func = frame.val)
    (room : ms.stackLo.toNat + frame.val ≤ (ms.m.regs 31).toNat)
    (flat : dep ms.func ms.m.pc = false) (up : dep ms.func (ms.m.pc + 1) = true)
    (startNext : start ms.func (ms.m.pc + 1) = true)
    (hc : CodeAt code t.cpu.pc ws) (pos : 0 < ws.length)
    (hrun : ∀ code (s : A64St) (m : MState), CodeAt code s.pc ws → RegsRel m s →
      ∃ s' m', RunWithin (a64LTS code) A64St.pc s.pc (s.pc + 4 * ws.length) s s' ∧
        s'.pc = s.pc + 4 * ws.length ∧
        FrameEnterPost Arch.a64 (savedCsrs Arch.a64.csrs mask) frame.val m m' ∧ RegsRel m' s')
    (zone : A64PlainZone code relocs costs t.cpu.pc (t.cpu.pc + 4 * ws.length))
    (next : opAddrOf prog ms.func (ms.m.pc + 1) = t.cpu.pc + 4 * ws.length)
    (hl : ∀ m', FrameEnterPost Arch.a64 (prog.saved Arch.a64 ms.func) frame.val ms.m m' →
      m'.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) =
        ms.m.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit))) :
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  simp only at rel hc zone next
  obtain ⟨b0, lo, hi, ch, -, hsp⟩ := top
  rw [flat] at hsp
  simp only [Bool.false_eq_true, ↓reduceIte] at hsp
  generalize he : actSpA64 b0 ms.frames = b at hsp
  obtain ⟨y, m', run, pcy, post, regsRel⟩ := hrun code x ms.m hc rel.match_.2
  have post' : FrameEnterPost Arch.a64 (prog.saved Arch.a64 ms.func) frame.val ms.m m' := by
    rw [hsaved]; exact post
  have edge : MachEvStep Arch.a64 mabi prog tbl runtime ms [] { ms with m := m', entered := true } :=
    MachEvStep.frameEnter running hop hf.ne room post'
  have sp' : m'.regs 31 = b - BitVec.ofNat 64 frame.val := by
    have := post'.1; simp only [Arch.a64] at this; rw [this, hsp]
  have hpc' : m'.pc = ms.m.pc + 1 := post'.2.2.2.2.2.1
  have hv := frame_toNat_a64 hf.le
  have hle : frame.val ≤ b.toNat := by rw [hsp] at room; omega
  have hsub : (b - BitVec.ofNat 64 frame.val).toNat = b.toNat - frame.val := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hv]; exact hle), hv]
  have stTop := rel.stackTop
  change (ms.m.regs 31).toNat ≤ ms.stackTop.toNat at stTop
  have rel' : A64Rel mabi prog { ms with m := m', entered := true } y :=
    A64Rel.moveSp (ms := { ms with entered := true })
      { match_ := rel.match_, ctx := rel.ctx, stackLo := rel.stackLo, stackTop := rel.stackTop,
        sep := rel.sep }
      ⟨by show y.pc = opAddrOf prog ms.func m'.pc; rw [hpc', next, pcy, rel.match_.1], regsRel⟩
      (fun r hr => post'.2.1 r (by rcases hr with rfl | rfl <;> simp [Arch.a64]))
      (by dsimp only; rw [sp', hsub]; rw [hsp] at room; omega)
      (by dsimp only; rw [sp', hsub]; rw [hsp] at stTop; omega)
      (hl m' post')
  have top' : TopRetA64 mabi dep prog { ms with m := m', entered := true } :=
    ⟨b0, lo, hi, ch, fun _ => by
      show ms.stackLo.toNat + prog.frameSize ms.func ≤ (actSpA64 b0 ms.frames).toNat
      rw [he, hsize]; rw [hsp] at room; omega, by
      show m'.regs 31 = if dep ms.func m'.pc then actSpA64 b0 ms.frames -
        BitVec.ofNat 64 (prog.frameSize ms.func) else actSpA64 b0 ms.frames
      rw [hpc', up, hsize, he]; exact sp'⟩
  have facts' : TopFactsA64 dep prog { ms with m := m', entered := true } := by
    obtain ⟨henv, -, hal⟩ := facts
    refine ⟨by show m'.env = _; rw [post'.2.2.2.2.2.2.1]; exact henv, fun _ => rfl, ?_⟩
    show (m'.regs 31).toNat % 16 = 0
    rw [sp', hsub]
    rw [hsp] at hal
    have := hf.al
    omega
  have block : A64Block code relocs costs mabi prog ret dep start ⟨y, world⟩
      { ms with m := m', entered := true } [] :=
    ⟨rfl, Or.inl ⟨running, pending, rel', top', facts', by rw [hpc']; exact startNext, hw⟩⟩
  rcases quiet_of_runWithinA64 quiet pcOf zone run with h | ⟨n, u, qrun, here, last⟩
  · subst h; omega
  · refine ⟨n, ⟨u, world⟩, ?_⟩
    exact exit_of_quiet (runtime := runtime)
      (halt := fun u => abi.failStopAt u.cpu) (stuck := fun _ ms => ms.outcome = .fault)
      (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.a64 mabi prog tbl))
      (Block := A64Block code relocs costs mabi prog ret dep start)
      qrun here last (k := 1) (by omega) (RelSeg.cons edge (.nil _)) rfl world block

/-- **`FrameExit frame`** (AArch64): the CSR/LR reloads and `add sp` run within their words; the
frame goes down where the depth table says so. Memory is untouched; `x26`/`x28` are neither
CSRs nor the link register. -/
theorem frameExitGen_planA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState A64St W} {ms : State W} {frame : Std.U32} {mask : Nat} {ws : List (BitVec 32)}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : A64Rel mabi prog ms t.cpu)
    (top : TopRetA64 mabi dep prog ms) (facts : TopFactsA64 dep prog ms)
    (hop : prog.opAt ms.func ms.m.pc = some (.FrameExit frame))
    (hf : A64FrameOk frame.val mask)
    (hsaved : prog.saved Arch.a64 ms.func = savedCsrs Arch.a64.csrs mask)
    (hsize : prog.frameSize ms.func = frame.val)
    (upHere : dep ms.func ms.m.pc = true) (down : dep ms.func (ms.m.pc + 1) = false)
    (startNext : start ms.func (ms.m.pc + 1) = true)
    (hc : CodeAt code t.cpu.pc ws) (pos : 0 < ws.length)
    (hrun : ∀ code (s : A64St) (m : MState), CodeAt code s.pc ws → RegsRel m s →
      ∃ s' m', RunWithin (a64LTS code) A64St.pc s.pc (s.pc + 4 * ws.length) s s' ∧
        s'.pc = s.pc + 4 * ws.length ∧
        FrameExitPost Arch.a64 (savedCsrs Arch.a64.csrs mask) frame.val m m' ∧ RegsRel m' s')
    (zone : A64PlainZone code relocs costs t.cpu.pc (t.cpu.pc + 4 * ws.length))
    (next : opAddrOf prog ms.func (ms.m.pc + 1) = t.cpu.pc + 4 * ws.length) :
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  simp only at rel hc zone next
  obtain ⟨b0, lo, hi, ch, roomT, hsp⟩ := top
  have roomE := roomT upHere
  rw [upHere, hsize] at hsp
  rw [hsize] at roomE
  simp only [↓reduceIte] at hsp
  have hbT := actSpA64_le hi ms.frames ch
  generalize he : actSpA64 b0 ms.frames = b at hsp hbT roomE
  obtain ⟨y, m', run, pcy, post, regsRel⟩ := hrun code x ms.m hc rel.match_.2
  have post' : FrameExitPost Arch.a64 (prog.saved Arch.a64 ms.func) frame.val ms.m m' := by
    rw [hsaved]; exact post
  have edge : MachEvStep Arch.a64 mabi prog tbl runtime ms [] { ms with m := m' } :=
    MachEvStep.frameExit running hop hf.ne post'
  have sp' : m'.regs 31 = b := by
    have := post'.1; simp only [Arch.a64] at this; rw [this, hsp]; simp
  have hpc' : m'.pc = ms.m.pc + 1 := post'.2.2.2.2.2.1
  have notCsr : ∀ r, r = 26 ∨ r = 28 → r ∉ prog.saved Arch.a64 ms.func := by
    intro r hr h
    rw [hsaved] at h
    have := mem_savedCsrs h
    rcases hr with rfl | rfl <;> simp [Arch.a64] at this
  have hv := frame_toNat_a64 hf.le
  have hle : frame.val ≤ b.toNat := by omega
  have hsub : (b - BitVec.ofNat 64 frame.val).toNat = b.toNat - frame.val := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hv]; exact hle), hv]
  have rel' : A64Rel mabi prog { ms with m := m' } y :=
    A64Rel.moveSp rel
      ⟨by show y.pc = opAddrOf prog ms.func m'.pc; rw [hpc', next, pcy, rel.match_.1], regsRel⟩
      (fun r hr => post'.2.2.2.1 r (by rcases hr with rfl | rfl <;> simp [Arch.a64]) (notCsr r hr)
        (fun lr slot h => by
          simp only [Arch.a64, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]; rcases hr with rfl | rfl <;> decide))
      (by rw [sp']; omega) (by rw [sp']; omega)
      (by rw [post'.2.2.2.2.1])
  have top' : TopRetA64 mabi dep prog { ms with m := m' } :=
    ⟨b0, lo, hi, ch, fun h => absurd h (by
      show ¬ dep ms.func m'.pc = true; rw [hpc', down]; decide), by
      show m'.regs 31 = if dep ms.func m'.pc then actSpA64 b0 ms.frames -
        BitVec.ofNat 64 (prog.frameSize ms.func) else actSpA64 b0 ms.frames
      rw [hpc', down, he]; exact sp'⟩
  have facts' : TopFactsA64 dep prog { ms with m := m' } := by
    obtain ⟨henv, -, hal⟩ := facts
    refine ⟨by show m'.env = _; rw [post'.2.2.2.2.2.2.1]; exact henv, fun h => ?_, ?_⟩
    · simp only at h; rw [hpc', down] at h; cases h
    · show (m'.regs 31).toNat % 16 = 0
      rw [sp']
      rw [hsp, hsub] at hal
      have := hf.al
      omega
  have block : A64Block code relocs costs mabi prog ret dep start ⟨y, world⟩ { ms with m := m' } [] :=
    ⟨rfl, Or.inl ⟨running, pending, rel', top', facts', by rw [hpc']; exact startNext, hw⟩⟩
  rcases quiet_of_runWithinA64 quiet pcOf zone run with h | ⟨n, u, qrun, here, last⟩
  · subst h; omega
  · refine ⟨n, ⟨u, world⟩, ?_⟩
    exact exit_of_quiet (runtime := runtime)
      (halt := fun u => abi.failStopAt u.cpu) (stuck := fun _ ms => ms.outcome = .fault)
      (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.a64 mabi prog tbl))
      (Block := A64Block code relocs costs mabi prog ret dep start)
      qrun here last (k := 1) (by omega) (RelSeg.cons edge (.nil _)) rfl world block

end BeamcProofs.Top
