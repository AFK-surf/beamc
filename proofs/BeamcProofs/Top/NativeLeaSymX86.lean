import BeamcProofs.Top.NativeEnvX86
import BeamcProofs.Sim.MachToIsa.X86BlockSym
import BeamcProofs.Sim.MachToIsa.X86BlockIn
import BeamcProofs.Sim.MachToIsa.X86RunWithin

/-!
# `LeaSym` of an x-entry on x86-64 (Front B, K2's `nativeMachEv_x86`'s `leaSym` input)

ENC-IN's env layout (`X86EnvLayout.leaSymX`, from `local_env_leaX`) puts `lea dst, [rip + disp]`
at the op's address with `disp` reaching the symbol's address (`xsym x`), and the next op seven
bytes on. Under the function's constants (`m.env = prog.consts f`, `TopFacts`) whose `syms x` is
that address, the instruction is the op's `MachStep` (`x86_leaSym_block`), and `local_plan_run`
turns the run into a lane to the step's exit (as `envOp_plan` does for the other env ops).

A literal's `LeaSym` (`X86Pc32` data relocation, ISA-DATA-RELOC) is not run here; the narrow
certified build refuses it (E1's projection on the strict route, `CUT_LITERAL_LEA` on CUT-SWITCH:
`Top/NoLiteralLeaCut.lean`; a premise of the field's assembly).
-/

namespace BeamcProofs.Top

variable {dataAddr : String → Option (BitVec 64)}

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top (Lane BlockExit RelSeg)

/-- A resolved `rip` displacement as the bit-vector sum `lea` computes. -/
theorem x86Target_bv {p n t : Nat} {disp : BitVec 32} (h : x86Target p n disp = some t) :
    BitVec.ofNat 64 (p + n) + disp.signExtend 64 = BitVec.ofNat 64 t := by
  unfold x86Target at h
  dsimp only at h
  split at h
  · rename_i hge
    cases h
    have e : ((p + n : Nat) : Int) + disp.toInt = ((((p : Int) + (n : Int) + disp.toInt).toNat : Nat) : Int) := by
      rw [Int.toNat_of_nonneg hge]; push_cast; ring
    rw [show disp.signExtend 64 = BitVec.ofInt 64 disp.toInt from rfl,
      ← BitVec.ofInt_natCast, ← BitVec.ofInt_add, e, BitVec.ofInt_natCast]
  · cases h

/-- The step of a `LeaSym`. -/
theorem machStep_leaSym_eq {ops : List mach.MachOp} {m m' : MState} {d : Std.U8} {x : mach.SymRef}
    (h : MachStep ops m m') (hs : ops[m.pc]? = some (.LeaSym d x)) :
    m' = (m.set d.val (m.env.syms x)).adv := by
  cases h <;> simp_all

/-- **An x-entry's `LeaSym` step** runs inside its seven bytes to the op's result, given the
function's `syms x` is the address the displacement reaches. -/
theorem x86_leaX_step {ops : List mach.MachOp} {code : List Std.U8} {relocs : List Reloc}
    {addr : Nat → Nat} {envOk : MachConsts → Prop} {symName : mach.SymRef → String}
    {xsym : mach.SymRef → Nat}
    (h : X86EnvLayout ops code relocs addr envOk symName xsym) {d : Std.U8} {x : mach.SymRef}
    {m m' : MState} {s : X86St} (hop : ops[m.pc]? = some (.LeaSym d x))
    (hx : ∀ n, x ≠ .Literal n) (hd : d.val < 16) (hsym : m.env.syms x = BitVec.ofNat 64 (xsym x))
    (hs : X86Match addr m s) (step : MachStep ops m m') :
    ∃ s', RunWithin (x86LTS (code.take (localEnd addr m.pc))) X86St.pc (addr m.pc)
      (localEnd addr m.pc) s s' ∧ X86Match addr m' s' := by
  have hpc : s.pc = addr m.pc := hs.1
  obtain ⟨disp, hcode, htgt, hnext⟩ := h.leaSymX m.pc d x hop hx
  have hlen : localEnd addr m.pc = addr m.pc + 7 := by unfold localEnd; omega
  have hcode' : X86BytesAt (code.take (localEnd addr m.pc)) s.pc (leaRipBytes d disp) := by
    rw [hpc]
    exact X86BytesAt.take hcode (by rw [hlen, leaRipBytes_length])
  have htarget : BitVec.ofNat 64 (s.pc + 7) + disp.signExtend 64 = m.env.syms x := by
    rw [hsym, hpc]; exact x86Target_bv htgt
  have hrun := x86_within_one hcode' (lea_rip_decode d disp) (ExecX86.leaRip (n := 7))
    (x86_not_nanSelf_of_pfx_ne (by simp)) (by simp [leaRipBytes, le32])
  rw [machStep_leaSym_eq step hop]
  refine ⟨(s.write (d.bv.setWidth 4) (BitVec.ofNat 64 (s.pc + 7) + disp.signExtend 64)).adv 7,
    ?_, ?_, ?_⟩
  · rw [leaRipBytes_length] at hrun
    rw [← hpc]
    exact hrun.mono (Nat.le_refl _) (by omega)
  · simp only [MState.adv, X86St.adv]
    simp [X86St.write, MState.set, hnext, hpc]
  · simp only [MState.adv]
    rw [← htarget]
    exact ⟨x86_write_regs hs.2 d _ hd, hs.2.cmp, hs.2.mem, hs.2.overflow, hs.2.xflags⟩

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI X86St W}
  {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}
  {start : Nat → Nat → Bool}

/-- **An x-entry's `LeaSym`** starts a block whose exit is the next op's block (the `leaSym`
field's shape for a non-literal symbol): its `lea` runs under the function's constants. -/
theorem leaSymX_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {ops : List mach.MachOp} {d : Std.U8}
    {x : mach.SymRef} {m' : MState} {envOk : MachConsts → Prop}
    {symName : mach.SymRef → String} {xsym : mach.SymRef → Nat}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : IsaMachEvRelX86 mabi prog ms t.cpu)
    (top : TopRet mabi dep prog ms) (facts : TopFacts dep prog ms)
    (guard : Guard Arch.x86 mabi prog tbl ms)
    (fn : prog.funcs[ms.func]? = some ops)
    (envL : X86EnvLayout ops code relocs (opAddrOf prog ms.func) envOk symName xsym)
    (hsyms : (prog.consts ms.func).syms x = BitVec.ofNat 64 (xsym x))
    (P : PinnedSafe pinnedX86Cut prog) (hb : HeapRegOk mabi prog ms) (allStart : ∀ f k, start f k = true)
    (hop : ops[ms.m.pc]? = some (.LeaSym d x)) (hx : ∀ n, x ≠ .Literal n) (hd : d.val < 16)
    (mstep : MachStep ops ms.m m') (depth : dep ms.func m'.pc = dep ms.func ms.m.pc)
    (zone : X86PlainBody code relocs costs (opAddrOf prog ms.func ms.m.pc)
      (localEnd (opAddrOf prog ms.func) ms.m.pc)) :
    ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x0, world⟩ := t
  have keepAll : ∀ r ∈ pinnedX86Cut, m'.regs r = ms.m.regs r := P ms.func ops ms.m m' fn mstep
  have keep : ∀ r, r = 4 ∨ r = 15 → m'.regs r = ms.m.regs r := by
    rintro r (rfl | rfl) <;> exact keepAll _ (by simp [pinnedX86Cut])
  have heap : HeapStep mabi ms m' := hb ops m' fn mstep
  have top' : TopRet mabi dep prog { ms with m := m' } := top.keepSp (keep 4 (.inl rfl)) depth
  have facts' : TopFacts dep prog { ms with m := m' } :=
    facts.keep mstep.env_eq (keep 4 (.inl rfl)) depth
  have hsym : ms.m.env.syms x = BitVec.ofNat 64 (xsym x) := by rw [facts.1]; exact hsyms
  have moves : opAddrOf prog ms.func m'.pc ≠ opAddrOf prog ms.func ms.m.pc := by
    obtain ⟨_, _, _, hnext⟩ := envL.leaSymX ms.m.pc d x hop hx
    rw [machStep_leaSym_eq mstep hop]
    simp only [MState.adv, MState.set]
    omega
  exact local_plan_run (tbl := tbl) quiet pcOf running pending hw rel fn
    (x86_leaX_step envL hop hx hd hsym rel.match_ mstep) mstep top' facts' (allStart _ _) zone
    keep heap (heapLimit_of_guard guard fn hop (fun l h => by cases h) mstep) moves

end BeamcProofs.Top
