/- Bridge from the x86-64 call / tail runs (`X86Call`, `X86BlockSym`) to the `MachEv` call and
tail postconditions (`MachEv.CallPost` / `TailPost` for `Arch.x86`).

The layout facts are premises: `hra` says the address after the call instruction is the return
address `MachEv` pushes (`prog.retAddr cur (pc + 1)`), and `hent` says the resolved rel32 target is
the callee's entry address; the layout witness discharges both. -/
import BeamcProofs.Sim.MachToIsa.X86Call
import BeamcProofs.Sim.MachToIsa.X86BlockSym
import BeamcProofs.Sim.MachEv

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach MachEv

/-- The Mach state after an x86-64 call edge: SP − 8, the return address stored at the new SP,
op 0 of the callee with constants `env`, flags forgotten. -/
def x86CallState (m : MState) (ra : BitVec 64) (env : MachConsts) : MState :=
  { m with
    pc := 0
    env := env
    regs := Function.update m.regs 4 (m.regs 4 - BitVec.ofNat 64 8)
    mem := m.mem.write64 (m.regs 4 - BitVec.ofNat 64 8) ra
    flags := none
    mulOverflow := none
    xflags := none }

/-- The Mach state after a tail edge: op 0 of the target with constants `env`, flags forgotten. -/
def x86TailState (m : MState) (env : MachConsts) : MState :=
  { m with pc := 0, env := env, flags := none, mulOverflow := none, xflags := none }

theorem x86CallState_post (m : MState) (ra : BitVec 64) (env : MachConsts) :
    CallPost Arch.x86 ra m env (x86CallState m ra env) := by
  refine ⟨by simp [x86CallState, Arch.x86], by simp [x86CallState, Arch.x86], fun r _ h4 _ => ?_,
    rfl, rfl, rfl, rfl, rfl⟩
  simp only [Arch.x86] at h4
  simp [x86CallState, Function.update_of_ne h4]

theorem x86TailState_post (m : MState) (env : MachConsts) :
    TailPost Arch.x86 m env (x86TailState m env) := by
  exact ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An ISA state whose registers are those of `s` with RSP − 8 and whose memory is `s`'s with the
return address `ra` stored at the new RSP is related to `x86CallState m ra env`. -/
theorem x86CallState_rel {m : MState} {s : X86St} (hr : RegsRelX86 m s) (ra : BitVec 64)
    (env : MachConsts) (u : X86St) (hu : u.r = Function.update s.r 4 (s.r 4 - 8))
    (hm : u.mem = s.mem.write64 (s.r 4 - 8) ra) : RegsRelX86 (x86CallState m ra env) u := by
  have h4 : s.r 4 = m.regs 4 := hr.regs 4 (by decide)
  refine ⟨fun q hq => ?_, fun a b hab => ?_, ?_, fun ov hov => ?_, fun src hs => ?_⟩
  · rw [hu]
    by_cases h : q = 4
    · subst h; simp only [x86CallState, Function.update_self, h4]; rfl
    · simp [x86CallState, Function.update_of_ne h, hr.tracked q hq]
  · simp [x86CallState] at hab
  · rw [hm, hr.mem, h4]; rfl
  · simp [x86CallState] at hov
  · simp [x86CallState] at hs

theorem x86TailState_rel {m : MState} {s : X86St} (hr : RegsRelX86 m s) (env : MachConsts)
    (t : Nat) : RegsRelX86 (x86TailState m env) { s with pc := t } := by
  refine ⟨fun q hq => hr.tracked q hq, fun a b hab => ?_, hr.mem, fun ov hov => ?_, fun src hs => ?_⟩
  · simp [x86TailState] at hab
  · simp [x86TailState] at hov
  · simp [x86TailState] at hs

/-- `CallFunc` on x86-64 (`E8 rel32`, rel32 resolved to `t`, the callee entry `entry`): one
`call` step implements `CallPost Arch.x86 ra`, where `ra` is the address after the call. -/
theorem x86_callFunc_machEv (code : List Std.U8) (s : X86St) (m : MState) (d : BitVec 32)
    (t : Nat) (env : MachConsts) (ra entry : BitVec 64)
    (hb : X86BytesAt code s.pc (call32Bytes d)) (ht : x86Target s.pc 5 d = some t)
    (hra : BitVec.ofNat 64 (s.pc + 5) = ra) (hent : BitVec.ofNat 64 t = entry)
    (hr : RegsRelX86 m s) :
    ∃ s' m', Star (x86LTS code) s [] s' ∧ s'.pc = t ∧ BitVec.ofNat 64 s'.pc = entry ∧
      CallPost Arch.x86 ra m env m' ∧ RegsRelX86 m' s' := by
  obtain ⟨u, hu, pc, r, mem, -⟩ := x86_callFunc_run code s d t hb ht
  refine ⟨u, x86CallState m ra env, hu, pc, by rw [pc, hent], x86CallState_post m ra env,
    x86CallState_rel hr ra env u r (by rw [mem, hra])⟩

/-- `TailJmpFunc` on x86-64 (`E9 rel32`, rel32 resolved to `t`, the target entry `entry`):
`pc := t` implements `TailPost Arch.x86`. -/
theorem x86_tailJmpFunc_machEv (code : List Std.U8) (s : X86St) (m : MState) (d : BitVec 32)
    (t : Nat) (env : MachConsts) (entry : BitVec 64)
    (hb : X86BytesAt code s.pc (jmp32Bytes d)) (ht : x86Target s.pc 5 d = some t)
    (hent : BitVec.ofNat 64 t = entry) (hr : RegsRelX86 m s) :
    ∃ s' m', Star (x86LTS code) s [] s' ∧ s'.pc = t ∧ BitVec.ofNat 64 s'.pc = entry ∧
      TailPost Arch.x86 m env m' ∧ RegsRelX86 m' s' :=
  ⟨{ s with pc := t }, x86TailState m env, x86_tailJmpFunc_run code s d t hb ht, rfl, hent,
    x86TailState_post m env, x86TailState_rel hr env t⟩

/-- `TailJmpInd r` on x86-64 (`jmp r64`, the bytes `x86_emit_tailJmpInd` gives): RIP := the
register's value (so the target address is `m.regs r`, the address `MachEv.tailInd` resolves
with `funcAt`), implementing `TailPost Arch.x86`. -/
theorem x86_tailJmpInd_machEv (code : List Std.U8) (s : X86St) (m : MState) (r : Std.U8)
    (hr16 : r.val < 16) (bs : List Std.U8) (env : MachConsts) (hb : X86BytesAt code s.pc bs)
    (hd : decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 4, some (.reg (r.bv.setWidth 4)), []⟩)
    (hr : RegsRelX86 m s) :
    ∃ s' m', Star (x86LTS code) s [] s' ∧ s'.pc = (m.regs r.val).toNat ∧
      BitVec.ofNat 64 s'.pc = m.regs r.val ∧
      TailPost Arch.x86 m env m' ∧ RegsRelX86 m' s' := by
  have hv : s.r r.val = m.regs r.val := hr.regs r.val hr16
  refine ⟨_, x86TailState m env, x86_tailJmpInd_run hr16 hb hd, by simp [hv], ?_,
    x86TailState_post m env, x86TailState_rel hr env _⟩
  simp [hv]

/-- `CallInd r` on x86-64 (`call r64`, the bytes `x86_emit_callInd` gives): one `call` step to
the register's value (the address `MachEv.callInd` resolves with `funcAt`) implements
`CallPost Arch.x86 ra`, where `ra` is the address after the call. -/
theorem x86_callInd_machEv (code : List Std.U8) (s : X86St) (m : MState) (r : Std.U8)
    (hr16 : r.val < 16) (bs : List Std.U8) (env : MachConsts) (ra : BitVec 64)
    (hb : X86BytesAt code s.pc bs)
    (hd : decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 2, some (.reg (r.bv.setWidth 4)), []⟩)
    (hra : BitVec.ofNat 64 (s.pc + bs.length) = ra) (hr : RegsRelX86 m s) :
    ∃ s' m', Star (x86LTS code) s [] s' ∧ s'.pc = (m.regs r.val).toNat ∧
      BitVec.ofNat 64 s'.pc = m.regs r.val ∧
      CallPost Arch.x86 ra m env m' ∧ RegsRelX86 m' s' := by
  have hv : s.r r.val = m.regs r.val := hr.regs r.val hr16
  obtain ⟨u, hu, pc, ur, mem, -⟩ := x86_callInd_run code s r hr16 bs hb hd
  refine ⟨u, x86CallState m ra env, hu, by rw [pc, hv], by rw [pc, hv]; simp,
    x86CallState_post m ra env, x86CallState_rel hr ra env u ur (by rw [mem, hra])⟩

end BeamcProofs.Sim
