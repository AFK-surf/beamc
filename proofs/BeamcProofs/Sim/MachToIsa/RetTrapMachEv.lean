/-
`MachEv` bridges for `Ret` and `Trap` on both ISAs (Front B V1.6a, `EV-BRIDGE`).

* `Ret` (`MachEvStep.ret`): the production `ret` (`x86_ret_run`, `a64_emit_ret`) from a state
  related to a Mach state ends in a state related to a Mach state satisfying
  `MachEv.RetPost`, at the ISA address `raOf arch m`. The `ret` edge itself requires
  `raOf arch s.m = prog.retAddr fr.func fr.retOp`, so the ISA lands on the physical address of the
  caller's resume op; that this address is where op `fr.retOp` is laid out is the layout witness's
  job (B2 V1.9), as for the call ops.
* `retTop` / `xret` / `xretTop`: the same ISA run ends at `raOf arch m` with the return register
  unchanged (`retTop`); `TailJmpInd` to `beamc_xret` reaches it with every register unchanged
  (`xret` / `xretTop`). `beamc_xret` is compiled code in the same text, after the functions
  (`encode_xret`: `mov rax, [r15 + X_REGS]; ret` on x86-64), not runtime code: its two
  instructions load `x_regs[0]` and return.
* `Trap` (`MachEvStep.trap`, `.fault`): the production `ud2` / `brk #0` leaves the ISA with no
  step at all.

On AArch64 the constants of the function resumed (for `Ret`, the caller's, `prog.consts fr.func`)
must be flagless (`RegsRel.flagless`), as for the call bridges.
-/
import BeamcProofs.Sim.MachToIsa.X86CallMachEv
import BeamcProofs.Sim.MachToIsa.X86Frame
import BeamcProofs.Sim.MachToIsa.A64CallEv
import BeamcProofs.Sim.MachToIsa.A64FrameEv
import BeamcProofs.Sim.MachToIsa.Trap

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach MachEv

/-! ## x86-64 -/

/-- The Mach state after an x86-64 return to op `pc` with constants `env`: RSP + 8, flags
forgotten. -/
def x86RetState (m : MState) (env : MachConsts) (pc : Nat) : MState :=
  { m with
    pc := pc
    env := env
    regs := Function.update m.regs 4 (m.regs 4 + BitVec.ofNat 64 8)
    flags := none
    mulOverflow := none
    xflags := none }

theorem x86RetState_post (m : MState) (env : MachConsts) (pc : Nat) :
    RetPost Arch.x86 m env pc (x86RetState m env pc) := by
  refine ⟨by simp [x86RetState, Arch.x86], fun r _ h4 => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [Arch.x86] at h4
  simp [x86RetState, Function.update_of_ne h4]

theorem x86RetState_rel {m : MState} {s : X86St} (hr : RegsRelX86 m s) (env : MachConsts)
    (pc : Nat) (u : X86St) (hu : u.r = Function.update s.r 4 (s.r 4 + 8))
    (hm : u.mem = s.mem) : RegsRelX86 (x86RetState m env pc) u := by
  have h4 : s.r 4 = m.regs 4 := hr.regs 4 (by decide)
  refine ⟨fun q hq => ?_, fun a b hab => ?_, ?_, fun ov hov => ?_, fun src hs => ?_⟩
  · rw [hu]
    by_cases h : q = 4
    · subst h; simp only [x86RetState, Function.update_self, h4]; rfl
    · simp [x86RetState, Function.update_of_ne h, hr.tracked q hq]
  · simp [x86RetState] at hab
  · rw [hm, hr.mem]; rfl
  · simp [x86RetState] at hov
  · simp [x86RetState] at hs

/-- **`Ret` refines `MachEv.RetPost`** (x86-64): one `ret` (`C3`, `x86_emit_ret`) pops the return
address, lands at `raOf Arch.x86 m` (the word at RSP), and implements `RetPost Arch.x86` for any
resume op `pc` and constants `env`. -/
theorem x86_ret_machEv (code : List Std.U8) (s : X86St) (m : MState) (env : MachConsts)
    (pc : Nat) (hb : X86BytesAt code s.pc retBytes) (hr : RegsRelX86 m s) :
    ∃ s' m', Star (x86LTS code) s [] s' ∧ s'.pc = (raOf Arch.x86 m).toNat ∧
      RetPost Arch.x86 m env pc m' ∧ RegsRelX86 m' s' := by
  have h4 : s.r 4 = m.regs 4 := hr.regs 4 (by decide)
  obtain ⟨u, hu, upc, ur, umem, -⟩ := x86_ret_run code s hb
  refine ⟨u, x86RetState m env pc, hu, ?_, x86RetState_post m env pc,
    x86RetState_rel hr env pc u ur umem⟩
  rw [upc, h4, hr.mem]; rfl

/-- `MachEvStep.retTop` (x86-64): the same `ret` lands at `raOf Arch.x86 m` (the boot return
address `prog.entryRet` under the edge's premise) with the return register unchanged. -/
theorem x86_retTop_machEv (code : List Std.U8) (s : X86St) (m : MState)
    (hb : X86BytesAt code s.pc retBytes) (hr : RegsRelX86 m s) :
    ∃ s', Star (x86LTS code) s [] s' ∧ s'.pc = (raOf Arch.x86 m).toNat ∧
      s'.r Arch.x86.retReg = m.regs Arch.x86.retReg := by
  obtain ⟨s', m', hrun, hpc, hpost, hrel⟩ := x86_ret_machEv code s m m.env 0 hb hr
  refine ⟨s', hrun, hpc, ?_⟩
  rw [hrel.regs Arch.x86.retReg (by decide)]
  exact hpost.2.1 _ (by decide) (by decide)

/-- `MachEvStep.xret` / `xretTop` (x86-64): `TailJmpInd r` with `r` holding `beamc_xret` reaches
`beamc_xret` with the state otherwise unchanged; `beamc_xret` is compiled code in the same text
(`encode_xret`), its two instructions are `xretTop_plan`'s (`X86RunPlan`). -/
theorem x86_xret_machEv (code : List Std.U8) (s : X86St) (m : MState) (r : Std.U8)
    (hr16 : r.val < 16) (bs : List Std.U8) (xret : BitVec 64) (hb : X86BytesAt code s.pc bs)
    (hd : decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 4, some (.reg (r.bv.setWidth 4)), []⟩)
    (hx : m.regs r.val = xret) (hr : RegsRelX86 m s) :
    ∃ s', Star (x86LTS code) s [] s' ∧ BitVec.ofNat 64 s'.pc = xret ∧ RegsRelX86 m s' := by
  have hv : s.r r.val = m.regs r.val := hr.regs r.val hr16
  refine ⟨_, x86_tailJmpInd_run hr16 hb hd, ?_, hr⟩
  simp [hv, hx]

/-- The production `Trap` bytes (`ud2`) admit no `x86LTS` step. -/
theorem x86_trap_stuck (code : List Std.U8) (s : X86St)
    (hb : X86BytesAt code s.pc [15#u8, 11#u8]) : ∀ e s', ¬ (x86LTS code).step s e s' := by
  rintro e s' ⟨-, bs, i, hat, hdec, hex⟩
  obtain ⟨rfl, rfl⟩ := x86_decode_boundary hb
    (show decodeX86 ([15#u8, 11#u8].map (·.bv)) = some ud2Inst by decide) hat hdec
  exact ud2_no_step hex

/-- **`Trap` refines `MachEvStep.trap`** (x86-64): the `MachEv` edge goes to `.fault`, and the ISA
at the production bytes (`x86_emit_trap`) has no step. -/
theorem x86_trap_machEv {W : Type} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Spec.Runtime W} (ms : State W) (hrun : ms.outcome = .running)
    (hop : prog.opAt ms.func ms.m.pc = some .Trap) (code : List Std.U8) (s : X86St)
    (hb : X86BytesAt code s.pc [15#u8, 11#u8]) :
    MachEvStep Arch.x86 abi prog tbl runtime ms [] { ms with outcome := .fault } ∧
      ∀ e s', ¬ (x86LTS code).step s e s' :=
  ⟨.trap hrun hop, x86_trap_stuck code s hb⟩

/-! ## AArch64 -/

section A64
open BeamcProofs.A64

/-- The Mach state after an AArch64 return to op `pc` with constants `env` (SP unchanged: LR
holds the return address). -/
def a64RetM (m : MState) (env : MachConsts) (pc : Nat) : MState :=
  { m with pc := pc, env := env, flags := none, mulOverflow := none, xflags := none }

theorem a64RetM_post (m : MState) (env : MachConsts) (pc : Nat) :
    RetPost Arch.a64 m env pc (a64RetM m env pc) :=
  ⟨by simp [a64RetM, Arch.a64], fun _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem a64RetM_rel {m : MState} {s : A64St} {env : MachConsts} (pc t : Nat)
    (hr : RegsRel m s) (henv : env.logicFlags = false ∧ env.shiftFlags = false) :
    RegsRel (a64RetM m env pc) { s with pc := t } :=
  ⟨hr.tracked, fun a b h => by simp [a64RetM] at h, hr.sp, hr.mem,
    fun ov h => by simp [a64RetM] at h, fun src h => by simp [a64RetM] at h, hr.x17, henv⟩

/-- **`Ret` refines `MachEv.RetPost`** (AArch64): one `ret` (`a64_emit_ret`) jumps to `x30`
(`raOf Arch.a64 m`) and implements `RetPost Arch.a64`. -/
theorem a64_ret_machEv {code : List Std.U8} {s : A64St} {m : MState} {env : MachConsts}
    (pc : Nat) (hc : CodeAt code s.pc [encode.aarch64.RET.bv]) (hr : RegsRel m s)
    (henv : env.logicFlags = false ∧ env.shiftFlags = false) :
    ∃ s' m', Star (a64LTS code) s [] s' ∧ s'.pc = (raOf Arch.a64 m).toNat ∧
      RetPost Arch.a64 m env pc m' ∧ RegsRel m' s' := by
  have h30 : s.x 30 = m.regs 30 := hr.tracked 30 lr_tracked
  refine ⟨{ s with pc := (s.x 30).toNat }, a64RetM m env pc,
    star_one (a64_step (codeAt_head hc) ret_spec ExecA64.ret), ?_, a64RetM_post m env pc,
    a64RetM_rel pc _ hr henv⟩
  simp [raOf, Arch.a64, h30]

/-- `MachEvStep.retTop` (AArch64): the same `ret` lands at `raOf Arch.a64 m` with `x0` unchanged. -/
theorem a64_retTop_machEv {code : List Std.U8} {s : A64St} {m : MState}
    (hc : CodeAt code s.pc [encode.aarch64.RET.bv]) (hr : RegsRel m s) :
    ∃ s', Star (a64LTS code) s [] s' ∧ s'.pc = (raOf Arch.a64 m).toNat ∧
      s'.x Arch.a64.retReg = m.regs Arch.a64.retReg := by
  have h30 : s.x 30 = m.regs 30 := hr.tracked 30 lr_tracked
  refine ⟨{ s with pc := (s.x 30).toNat },
    star_one (a64_step (codeAt_head hc) ret_spec ExecA64.ret), by simp [raOf, Arch.a64, h30], ?_⟩
  exact hr.tracked 0 (.inl ⟨by decide, by decide, by decide⟩)

/-- `MachEvStep.xret` / `xretTop` (AArch64): `TailJmpInd r` (`br`) with `r` holding `beamc_xret`
reaches the trampoline with the state otherwise unchanged (R-RT-XENTRY, trusted runtime code). -/
theorem a64_xret_machEv {code : List Std.U8} {s : A64St} {m : MState} {w : BitVec 32}
    {r : Std.U8} (xret : BitVec 64) (hc : CodeAt code s.pc [w])
    (dec : decodeA64 w = some (.br (r.bv.setWidth 5))) (hr31 : r.val < 31) (hr16 : r.val ≠ 16)
    (hx : m.regs r.val = xret) (hr : RegsRel m s) :
    ∃ s', Star (a64LTS code) s [] s' ∧ BitVec.ofNat 64 s'.pc = xret ∧ RegsRel m s' := by
  have hv : s.x r.val = m.regs r.val := by
    by_cases h17 : r.val = 17
    · rw [h17]; exact hr.x17
    · exact hr.tracked _ (.inl ⟨hr31, hr16, h17⟩)
  refine ⟨_, a64_tailJmpInd_run hr31 (codeAt_head hc) dec, ?_, hr⟩
  simp [hv, hx]

/-- The production `Trap` word (`brk #0`) admits no `a64LTS` step. -/
theorem a64_trap_stuck {code : List Std.U8} {s : A64St}
    (hc : CodeAt code s.pc [encode.aarch64.BRK0.bv]) : ∀ e s', ¬ (a64LTS code).step s e s' := by
  rintro e s' ⟨-, w, i, hf, hd, hex⟩
  rw [codeAt_head hc] at hf
  injection hf with hw
  subst hw
  rw [brk0_decode] at hd
  injection hd with hi
  subst hi
  exact brk0_no_step hex

/-- **`Trap` refines `MachEvStep.trap`** (AArch64): the `MachEv` edge goes to `.fault`, and the
ISA at the production word (`a64_emit_trap`) has no step. -/
theorem a64_trap_machEv {W : Type} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Spec.Runtime W} (ms : State W) (hrun : ms.outcome = .running)
    (hop : prog.opAt ms.func ms.m.pc = some .Trap) {code : List Std.U8} {s : A64St}
    (hc : CodeAt code s.pc [encode.aarch64.BRK0.bv]) :
    MachEvStep Arch.a64 abi prog tbl runtime ms [] { ms with outcome := .fault } ∧
      ∀ e s', ¬ (a64LTS code).step s e s' :=
  ⟨.trap hrun hop, a64_trap_stuck hc⟩

end A64

end BeamcProofs.Sim
