/-
**(a) x86-64: the non-local `MachEvStep` edges of the F0 code on the relocation-aware machine**
(Front B, for K2's B4 first hop).

Each lemma starts from `x86Match x.pc ms.m x` (the pc-valued match of `IsaMachEvRel`), runs on
`x86LTSR code relocs` (#1160) and ends with the edge as an explicit `MachEvStep` target state, the
match at the next ISA pc, and the ISA run. Re-establishing the whole `IsaMachEvRelX86` (layout,
stack bounds, `ret` / `Guard`) is B4's.

| F0 op(s) | lemma | edge |
|---|---|---|
| `FrameEnter frame` | `x86_frameEnter_edge` | `frameEnter` |
| `FrameExit frame` | `x86_frameExit_edge` | `frameExit` |
| `Ret` | `x86_ret_edge` / `x86_retTop_edge` | `ret` / `retTop` |
| `TailJmpInd r` | `x86_tailInd_edge` | `tailInd` |
| `Trap` | `x86_trap_edge` | `trap` (and `x86LTSR` has no step) |
| Return site: `jmp stub` + `MovRI r0 19` | `x86_returnSite_movRI_edge` | `localOp` (the `jmp` is in-block stutter) |

The Return site's `FrameExit 8` and `Ret` are `x86_frameExit_edge` / `x86_ret_edge` on the stub's
`add rsp, 8` and `ret`. The path premise `hfree` is the B0b side condition (`ENC-EXTERN-RELOC`):
no state the block steps from stands at an external branch or a relocated instruction.
-/
import BeamcProofs.Sim.MachToIsa.IsaMachEvRel
import BeamcProofs.Sim.MachToIsa.ExternReloc
import BeamcProofs.Sim.MachToIsa.RetTrapMachEv
import BeamcProofs.Sim.MachToIsa.X86FrameMachEv
import BeamcProofs.Sim.MachToIsa.X86CallMachEv
import BeamcProofs.Sim.MachToIsa.F0SiteWitness

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv

variable {W : Type}

/-- The B0b side condition along an `x86LTS` run from `x`. -/
def X86PathFree (code : List Std.U8) (relocs : List Reloc) (x : X86St) : Prop :=
  ∀ u, Star (x86LTS code) x [] u → (∃ v, (x86LTS code).step u none v) →
    ¬ X86ExternAt code relocs u.pc ∧ X86NoRelocAt code relocs u.pc

theorem X86PathFree.lift {code : List Std.U8} {relocs : List Reloc} {x t : X86St}
    (hf : X86PathFree code relocs x) (h : Star (x86LTS code) x [] t) :
    Star (x86LTSR code relocs) x [] t :=
  x86LTSR_star_of (s := x) hf h

theorem x86_frameEnter_edge {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W}
    {ms : State W} {x : X86St} {code : List Std.U8} {relocs : List Reloc} {frame : Std.U32}
    {mask : Nat} (hrun : ms.outcome = .running)
    (hop : prog.opAt ms.func ms.m.pc = some (.FrameEnter frame)) (hf0 : frame.val ≠ 0)
    (hf : frame.val < 2 ^ 31) (hsaved : prog.saved Arch.x86 ms.func = savedCsrs Arch.x86.csrs mask)
    (hN : 8 * (savedCsrs Arch.x86.csrs mask).length ≤ frame.val)
    (hb : X86BytesAt code x.pc (frameEnterBytes frame.val mask)) (hm : x86Match x.pc ms.m x)
    (hfree : X86PathFree code relocs x)
    (room : ms.stackLo.toNat + frame.val ≤ (ms.m.regs Arch.x86.spReg).toNat) :
    ∃ x' m', Star (x86LTSR code relocs) x [] x' ∧
      x86Match (x.pc + (frameEnterBytes frame.val mask).length) m' x' ∧
      MachEvStep Arch.x86 abi prog tbl runtime ms [] { ms with m := m', entered := true } := by
  obtain ⟨x', m', hrunx, hpc, hpost, hrel⟩ :=
    x86_frameEnter_machEv code x ms.m frame.val mask hf0 hf hN hb hm.2
  exact ⟨x', m', hfree.lift hrunx, ⟨hpc, hrel⟩,
    MachEvStep.frameEnter hrun hop hf0 room (by rw [hsaved]; exact hpost)⟩

theorem x86_frameExit_edge {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W}
    {ms : State W} {x : X86St} {code : List Std.U8} {relocs : List Reloc} {frame : Std.U32}
    {mask : Nat} (hrun : ms.outcome = .running)
    (hop : prog.opAt ms.func ms.m.pc = some (.FrameExit frame)) (hf0 : frame.val ≠ 0)
    (hf : frame.val < 2 ^ 31) (hsaved : prog.saved Arch.x86 ms.func = savedCsrs Arch.x86.csrs mask)
    (hN : 8 * (savedCsrs Arch.x86.csrs mask).length ≤ frame.val)
    (hb : X86BytesAt code x.pc (frameExitBytes frame.val mask)) (hm : x86Match x.pc ms.m x)
    (hfree : X86PathFree code relocs x) :
    ∃ x' m', Star (x86LTSR code relocs) x [] x' ∧
      x86Match (x.pc + (frameExitBytes frame.val mask).length) m' x' ∧
      MachEvStep Arch.x86 abi prog tbl runtime ms [] { ms with m := m' } := by
  obtain ⟨x', m', hrunx, hpc, hpost, hrel⟩ :=
    x86_frameExit_machEv code x ms.m frame.val mask hf0 hf hN hb hm.2
  exact ⟨x', m', hfree.lift hrunx, ⟨hpc, hrel⟩,
    MachEvStep.frameExit hrun hop hf0 (by rw [hsaved]; exact hpost)⟩

/-- `Ret` to the caller: the frame's return address is the word at the frame's entry SP (the
relation's `ret` clause), and SP is back at that entry SP. -/
theorem x86_ret_edge {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W}
    {ms : State W} {x : X86St} {code : List Std.U8} {relocs : List Reloc}
    {fr : MachFrame} {rest : List MachFrame} (hrun : ms.outcome = .running)
    (hop : prog.opAt ms.func ms.m.pc = some .Ret) (hfr : ms.frames = fr :: rest)
    (hsp : ms.m.regs Arch.x86.spReg = fr.sp)
    (hra : ms.m.mem.read64 fr.sp = prog.retAddr fr.func fr.retOp)
    (hb : X86BytesAt code x.pc retBytes) (hm : x86Match x.pc ms.m x)
    (hfree : X86PathFree code relocs x) :
    ∃ x' m', Star (x86LTSR code relocs) x [] x' ∧
      x86Match (prog.retAddr fr.func fr.retOp).toNat m' x' ∧
      MachEvStep Arch.x86 abi prog tbl runtime ms []
        { ms with m := m', func := fr.func, frames := rest, entered := true } := by
  obtain ⟨x', m', hrunx, hpc, hpost, hrel⟩ :=
    x86_ret_machEv code x ms.m (prog.consts fr.func) fr.retOp hb hm.2
  have hraOf : raOf Arch.x86 ms.m = prog.retAddr fr.func fr.retOp := by
    show ms.m.mem.read64 (ms.m.regs Arch.x86.spReg) = _
    rw [hsp, hra]
  refine ⟨x', m', hfree.lift hrunx, ⟨by rw [hpc, hraOf], hrel⟩, ?_⟩
  exact MachEvStep.ret hrun hop hfr hsp hraOf hpost

/-- `Ret` from the entry function to the boot trampoline. -/
theorem x86_retTop_edge {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W}
    {ms : State W} {x : X86St} {code : List Std.U8} {relocs : List Reloc}
    (hrun : ms.outcome = .running) (hop : prog.opAt ms.func ms.m.pc = some .Ret)
    (hfr : ms.frames = []) (hra : ms.m.mem.read64 (ms.m.regs Arch.x86.spReg) = prog.entryRet)
    (hb : X86BytesAt code x.pc retBytes) (hm : x86Match x.pc ms.m x)
    (hfree : X86PathFree code relocs x) :
    ∃ x', Star (x86LTSR code relocs) x [] x' ∧ x'.pc = prog.entryRet.toNat ∧
      x'.r Arch.x86.retReg = ms.m.regs Arch.x86.retReg ∧
      MachEvStep Arch.x86 abi prog tbl runtime ms []
        { ms with outcome := .returned (ms.m.regs Arch.x86.retReg) } := by
  obtain ⟨x', hrunx, hpc, hret⟩ := x86_retTop_machEv code x ms.m hb hm.2
  have hraOf : raOf Arch.x86 ms.m = prog.entryRet := hra
  exact ⟨x', hfree.lift hrunx, by rw [hpc, hraOf], hret, MachEvStep.retTop hrun hop hfr hraOf⟩

theorem x86_tailInd_edge {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W}
    {ms : State W} {x : X86St} {code : List Std.U8} {relocs : List Reloc} {r : Std.U8} {f : Nat}
    {bs : List Std.U8} (hrun : ms.outcome = .running)
    (hop : prog.opAt ms.func ms.m.pc = some (.TailJmpInd r)) (hr16 : r.val < 16)
    (hfun : prog.funcAt (ms.m.regs r.val) = some f) (hlt : f < prog.funcs.length)
    (hb : X86BytesAt code x.pc bs)
    (hd : decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 4, some (.reg (r.bv.setWidth 4)), []⟩)
    (hm : x86Match x.pc ms.m x) (hfree : X86PathFree code relocs x) :
    ∃ x' m', Star (x86LTSR code relocs) x [] x' ∧ x86Match (ms.m.regs r.val).toNat m' x' ∧
      MachEvStep Arch.x86 abi prog tbl runtime ms []
        { ms with m := m', func := f, entered := false } := by
  obtain ⟨x', m', hrunx, hpc, -, hpost, hrel⟩ :=
    x86_tailJmpInd_machEv code x ms.m r hr16 bs (prog.consts f) hb hd hm.2
  exact ⟨x', m', hfree.lift hrunx, ⟨hpc, hrel⟩, MachEvStep.tailInd hrun hop hfun hlt hpost⟩

/-- `Trap`: the fault edge, and no `x86LTSR` step at `ud2`. -/
theorem x86_trap_edge {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W}
    {ms : State W} {x : X86St} {code : List Std.U8} {relocs : List Reloc}
    (hrun : ms.outcome = .running) (hop : prog.opAt ms.func ms.m.pc = some .Trap)
    (hb : X86BytesAt code x.pc [15#u8, 11#u8]) :
    MachEvStep Arch.x86 abi prog tbl runtime ms [] { ms with outcome := .fault } ∧
      ∀ e x', ¬ (x86LTSR code relocs).step x e x' := by
  obtain ⟨hedge, hstuck⟩ := x86_trap_machEv (abi := abi) (tbl := tbl) (runtime := runtime) ms hrun
    hop code x hb
  refine ⟨hedge, fun e x' hst => ?_⟩
  obtain ⟨-, ⟨⟨-, -, h0⟩, -⟩ | ⟨-, bs, i, hb', hd, -, hx⟩⟩ := hst
  · obtain ⟨pre, post, rfl, hpre⟩ := hb
    have : (pre ++ [15#u8, 11#u8] ++ post)[x.pc]? = some 15#u8 := by rw [← hpre]; simp
    rcases h0 with h0 | h0 <;> rw [this] at h0 <;> cases h0
  · exact hstuck none x' ⟨rfl, bs, i, hb', hd, hx⟩

/-- The Return site's first block: `jmp stub` (in-function, in-block stutter) and the stub's
`mov eax, 19` for `MovRI r0 19`, a `localOp` edge. -/
theorem x86_returnSite_movRI_edge {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {ms : State W} {x : X86St} {code : List Std.U8} {relocs : List Reloc}
    {ops : List mach.MachOp} {d : BitVec 32} {stub : Nat} (hrun : ms.outcome = .running)
    (hfn : prog.funcs[ms.func]? = some ops) (hi : ops[ms.m.pc]? = some (.MovRI 0#u8 19#u64))
    (hs : X86BytesAt code x.pc (jmp32Bytes d)) (ht : x86Target x.pc 5 d = some stub)
    (hstub : X86BytesAt code stub F0SiteWitness.movEax19Bytes) (hm : x86Match x.pc ms.m x)
    (hfree : X86PathFree code relocs x) :
    ∃ x', Star (x86LTSR code relocs) x [] x' ∧ x86Match (stub + 5) (ms.m.set 0 19).adv x' ∧
      MachEvStep Arch.x86 abi prog tbl runtime ms [] { ms with m := (ms.m.set 0 19).adv } := by
  have h1 := x86_tailJmpFunc_run code x d stub hs ht
  set u : X86St := { x with pc := stub } with hu
  have h2 := x86_run_one (s := u) (by simpa [hu] using hstub) F0SiteWitness.decode_movEax19
    (ExecX86.movRI (n := 5) (d := 0) (v := 19) rfl rfl)
  have hu0 : RegsRelX86 ms.m u := hm.2
  have hrel : RegsRelX86 (ms.m.set (0#u8 : Std.U8).val 19) (u.write ((0#u8 : Std.U8).bv.setWidth 4) 19) :=
    x86_write_keep hu0 0#u8 19 (by decide)
  have hgpr : IsGpr 0#u8 := by unfold IsGpr; decide
  refine ⟨_, hfree.lift (x86_star_trans0 h1 h2), ⟨by simp [hu, X86St.adv, X86St.write], ?_⟩,
    MachEvStep.localOp hrun hfn (MachStep.movRI hi hgpr) (.of_mem rfl)⟩
  exact hrel

end BeamcProofs.Sim
