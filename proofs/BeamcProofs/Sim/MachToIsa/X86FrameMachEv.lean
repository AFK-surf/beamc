/- Bridge from the x86-64 `FrameEnter` / `FrameExit` runs (`X86Frame`) to the `MachEv`
frame-op postconditions (`MachEv.FrameEnterPost` / `FrameExitPost` for `Arch.x86`). -/
import BeamcProofs.Sim.MachToIsa.X86Frame
import BeamcProofs.Sim.MachEv

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach MachEv

theorem savedCsrs_x86 (mask : Nat) : savedCsrs Arch.x86.csrs mask = x86CsrSaved mask := by
  simp only [Arch.x86, savedCsrs, x86CsrSaved, Nat.testBit_succ, Nat.testBit_zero,
    Nat.div_div_eq_div_mul]
  simp

/-- `FrameEnter frame` (`frame ≠ 0`) on x86-64 implements `FrameEnterPost`. -/
theorem x86_frameEnter_machEv (code : List Std.U8) (s : X86St) (m : MState) (frame mask : Nat)
    (hf0 : frame ≠ 0) (hf : frame < 2 ^ 31)
    (hN : 8 * (savedCsrs Arch.x86.csrs mask).length ≤ frame)
    (hb : X86BytesAt code s.pc (frameEnterBytes frame mask)) (hr : RegsRelX86 m s) :
    ∃ s' m', Star (x86LTS code) s [] s' ∧ s'.pc = s.pc + (frameEnterBytes frame mask).length ∧
      FrameEnterPost Arch.x86 (savedCsrs Arch.x86.csrs mask) frame m m' ∧ RegsRelX86 m' s' := by
  rw [savedCsrs_x86] at hN ⊢
  obtain ⟨t, ht, pc, r, mem, -⟩ := x86_frameEnter_run code s frame mask hf0 hf hN hb
  have h4 : s.r 4 = m.regs 4 := hr.regs 4 (by decide)
  let m' : MState :=
    { m with
      pc := m.pc + 1
      regs := Function.update m.regs 4 (m.regs 4 - BitVec.ofNat 64 frame)
      mem := t.mem
      flags := none
      mulOverflow := none
      xflags := none }
  refine ⟨t, m', ht, pc, ?_, ?_⟩
  · refine ⟨by simp [m', Arch.x86], fun q hq => ?_, fun k hk => ?_, fun lr slot h => ?_,
      fun a ha => ?_, rfl, rfl, rfl, rfl, rfl⟩
    · simp [m', Function.update_of_ne (show q ≠ 4 from hq)]
    · have hlen := x86_csrSaved_length mask
      have hsl := x86_frameEnter_slot s t frame mask hN r mem k hk
      have hlt : (x86CsrSaved mask)[k] < 16 :=
        stackReg_lt _ (csrSaved_stack mask _ (List.getElem_mem hk))
      simp only [Arch.x86, m']
      rw [← hr.regs _ hlt, ← hsl, r, Function.update_self, h4]
    · simp [Arch.x86] at h
    · simp only [Arch.x86, m'] at ha ⊢
      rw [mem, x86_frameEnter_outside s frame mask hf hN a (by rw [h4]; exact ha), hr.mem]
  · refine ⟨fun q hq => ?_, fun a b hab => ?_, rfl, fun ov hov => ?_, fun src hs => ?_⟩
    · rw [r]
      by_cases h : q = 4
      · subst h; simp [m', h4]
      · simp [m', Function.update_of_ne h, hr.tracked q hq]
    · simp [m'] at hab
    · simp [m'] at hov
    · simp [m'] at hs

/-- `FrameExit frame` (`frame ≠ 0`) on x86-64 implements `FrameExitPost`. -/
theorem x86_frameExit_machEv (code : List Std.U8) (s : X86St) (m : MState) (frame mask : Nat)
    (hf0 : frame ≠ 0) (hf : frame < 2 ^ 31)
    (hN : 8 * (savedCsrs Arch.x86.csrs mask).length ≤ frame)
    (hb : X86BytesAt code s.pc (frameExitBytes frame mask)) (hr : RegsRelX86 m s) :
    ∃ s' m', Star (x86LTS code) s [] s' ∧ s'.pc = s.pc + (frameExitBytes frame mask).length ∧
      FrameExitPost Arch.x86 (savedCsrs Arch.x86.csrs mask) frame m m' ∧ RegsRelX86 m' s' := by
  rw [savedCsrs_x86] at hN ⊢
  obtain ⟨t, ht, pc, r, mem, -⟩ := x86_frameExit_run code s frame mask hf0 hf hN hb
  have h4 : s.r 4 = m.regs 4 := hr.regs 4 (by decide)
  let m' : MState :=
    { m with
      pc := m.pc + 1
      regs := Function.update
        (popRegs m.regs m.mem (m.regs 4 + BitVec.ofNat 64 (frameRem frame mask)) (x86CsrSaved mask))
        4 (m.regs 4 + BitVec.ofNat 64 frame)
      flags := none
      mulOverflow := none
      xflags := none }
  have tracked : ∀ q, X86Tracked q → t.r q = m'.regs q := by
    intro q hq
    rw [r]
    by_cases h : q = 4
    · subst h; simp [m', h4]
    · simp only [m', Function.update_of_ne h]
      rw [h4, hr.mem]
      exact popRegs_congr _ _ _ _ _ X86Tracked (fun x hx => hr.tracked x hx) q hq
  refine ⟨t, m', ht, pc, ?_, ?_⟩
  · refine ⟨by simp [m', Arch.x86], fun k hk => ?_, fun lr slot h => ?_, fun q hq4 hq _ => ?_,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hlt : (x86CsrSaved mask)[k] < 16 :=
        stackReg_lt _ (csrSaved_stack mask _ (List.getElem_mem hk))
      simp only [Arch.x86]
      rw [← tracked _ (.inl hlt), x86_frameExit_slot s t frame mask hN r k hk, h4, hr.mem]
    · simp [Arch.x86] at h
    · simp only [Arch.x86] at hq4
      simp [m', Function.update_of_ne hq4, popRegs_not_mem _ _ _ _ _ hq]
  · refine ⟨tracked, fun a b hab => ?_, by rw [mem, hr.mem], fun ov hov => ?_, fun src hs => ?_⟩
    · simp [m'] at hab
    · simp [m'] at hov
    · simp [m'] at hs

/-- `MachEv` (G1) ops whose production bytes have their ISA-level facts here: `x86_frameEnter_machEv` / `x86_frameExit_machEv` (Post bridges), `x86_emit_ret` + `x86_ret_run`, `x86_emit_growStack` + `x86_growStack_prefix_run` / `x86_growStack_suffix_run` (R-GROW), `x86_emit_trap` + `ud2_no_step` (`Trap.lean`).
Read by `top-obligations.sh`; the call ops (`CallFunc`, `CallInd`, `CallRt`, `TailJmpFunc`,
`TailJmpInd`) are V1.5/V1.6. -/
def EncodedEvX86 : beamc_core.mach.MachOp → Prop
  | .FrameEnter _ | .FrameExit _ | .Ret | .GrowStack _ | .Trap => True
  | _ => False

end BeamcProofs.Sim
