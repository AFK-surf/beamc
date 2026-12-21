/-
# F0 templates: the call-site guard

`MachEv.Guard` (the `guard` of LV's `RankedSimulationRel`, V5's `failStopAt` scope) asks
`CallSiteOk` at every runtime call. In a template, a runtime call comes after a run of moves from
a boundary, so SP, `ctx` and the ghost state are the boundary's. `machRel_callSiteOk` derives
`CallSiteOk` there from `MachRel` and the certificate's facts about the call:

* the frame's parity (`Cert.WellFormed.parity`): a nonzero frame keeps the body SP 16-aligned;
* the callee's alignment is 8 or 16 (`Arch.callAlign`), and a frameless function calls only
  callees whose alignment divides the pushed return address (x86-64: the `CallRt` symbols of
  `x64_rt_allows_zero_frame` and `GrowStack`, `mach.rs:10095-10117`);
* a collecting call has a StackMap row (the linear checker's "valid safepoint"), and so has every
  caller frame (F0: none).

`machRel_guard` is the same for `Guard`.
-/
import BeamcProofs.Sim.F0.Moves

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec MachEv MachRel

variable {W : Type}
variable {runtime : Runtime W}

/-- What the certificate says about a runtime call to `c` at op `pc` of function `g`. -/
structure CallCert (arch : Arch) (prog : Prog) (tbl : AbiTable W) (g pc : Nat) (c : Callee) :
    Prop where
  align : arch.callAlign c = 8 ∨ arch.callAlign c = 16
  frameless : prog.frameSize g = 0 → arch.raPush % arch.callAlign c = 0
  roots : (tbl.row c).collects = true → (prog.stackRoots g (pc + 1)).isSome

/-- **The call-site premise at a template's runtime call.** -/
theorem machRel_callSiteOk {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert}
    {bootSp : BitVec 64} {tbl : AbiTable W} {s : MachEv.State W} {t : FullMachine.State W}
    (rel : MachRel arch abi prog cert runtime bootSp s t)
    (parity : prog.frameSize s.func = 0 ∨ (prog.frameSize s.func + arch.raPush) % 16 = 0)
    {m' : MState} (sp' : m'.regs arch.spReg = s.m.regs arch.spReg)
    (ctx' : m'.regs arch.ctxReg = s.m.regs arch.ctxReg) {c : Callee}
    (call : CallCert arch prog tbl s.func m'.pc c)
    (callerRoots : ∀ fr ∈ s.frames, (prog.stackRoots fr.func fr.retOp).isSome)
    (ra16 : arch.raPush ≤ 16) :
    CallSiteOk arch abi prog (tbl.row c) c { s with m := m' } := by
  obtain ⟨spf, lof⟩ := machRel_spFrame rel
  obtain ⟨aligned, lo, top, _⟩ := rel.entry
  have env := machRel_moveEnv rel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show s.stackLo.toNat + arch.raPush ≤ (m'.regs arch.spReg).toNat
    rw [sp']
    -- Frame up: the frame and a return address fit (`EntryOk`); frame down: SP is the entry SP,
    -- above `stack_limit`, which is 16 bytes above `stackLo + stackGuard` (R-RT-STACK-LIMIT).
    obtain ⟨-, -, -, lim, fitsE⟩ := rel.entry
    have limLo := rel.ctx.2.1
    rcases rel.entered with h | h
    · have := fitsE (by simp [MachRel.enteredAt, h]); simp only [MachRel.calleeAt] at this; omega
    · rw [h] at spf; simp only [Nat.add_zero] at spf; omega
  · show (m'.regs arch.spReg).toNat ≤ s.stackTop.toNat
    rw [sp']; have := env.room; omega
  · show (m'.regs arch.spReg).toNat % _ = 0
    rw [sp']
    rcases call.align with h | h <;> rw [h] <;>
      rcases parity with h0 | hp
    · have := call.frameless h0; rw [h] at this; omega
    · omega
    · have := call.frameless h0; rw [h] at this; omega
    · omega
  · show m'.regs arch.ctxReg = _
    rw [ctx']; exact rel.ctx.1
  · cases c with
    | grow => trivial
    | rt _ => exact rel.entered
    | thunk _ => exact rel.entered
  · intro collects
    exact ⟨call.roots collects, callerRoots⟩

/-- **`Guard` at a template's runtime call.** -/
theorem machRel_guard {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert}
    {bootSp : BitVec 64} {tbl : AbiTable W} {s : MachEv.State W} {t : FullMachine.State W}
    (rel : MachRel arch abi prog cert runtime bootSp s t)
    (parity : prog.frameSize s.func = 0 ∨ (prog.frameSize s.func + arch.raPush) % 16 = 0)
    {m' : MState} (sp' : m'.regs arch.spReg = s.m.regs arch.spReg)
    (ctx' : m'.regs arch.ctxReg = s.m.regs arch.ctxReg)
    (calls : ∀ c, tbl.calleeAt prog s.func m'.pc = some c → CallCert arch prog tbl s.func m'.pc c)
    (callerRoots : ∀ fr ∈ s.frames, (prog.stackRoots fr.func fr.retOp).isSome)
    (kept : StoreKept abi prog { s with m := m' }) (retKept : RetKept arch prog { s with m := m' })
    (canStep : CanStep arch abi prog tbl { s with m := m' })
    (noInd : NoIndirect prog { s with m := m' }) (ra16 : arch.raPush ≤ 16) :
    Guard arch abi prog tbl { s with m := m' } :=
  ⟨fun c hc => machRel_callSiteOk rel parity sp' ctx' (calls c hc) callerRoots ra16, kept, retKept,
    canStep, noInd⟩

end BeamcProofs.Sim.F0
