import BeamcProofs.Sim.MachToIsa.A64FirstHop
import BeamcProofs.Top.NativeRunPlanX86

/-!
# The running blocks of any program on AArch64 (`nativeMachEv`)

The AArch64 counterparts of `NativeRunPlanX86.lean`: the local ops (`localOp_planA64`).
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

/-- **A local step keeps the heap-limit word** (AArch64). -/
theorem heapLimit_of_guardA64 {ms : State W} {ops : List mach.MachOp} {op : mach.MachOp}
    {m' : MState} (guard : Guard Arch.a64 mabi prog tbl ms)
    (fn : prog.funcs[ms.func]? = some ops) (hop : ops[ms.m.pc]? = some op)
    (nl : ∀ l, op ≠ .Label l) (mstep : MachStep ops ms.m m') :
    m'.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) =
      ms.m.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) := by
  have kept := guard.2.1 ops fn
  rw [nextNonLabel_of_not_label hop nl] at kept
  by_cases isStore : ∃ r b off, op = .Store r b off
  · obtain ⟨r, b, off, rfl⟩ := isStore
    rw [BeamcProofs.Sim.F0.machStep_store_eq mstep hop]
    exact kept.1 r b off hop
  · by_cases isDiv : ∃ rem, op = .DivRem rem
    · obtain ⟨rem, rfl⟩ := isDiv
      rw [BeamcProofs.Sim.F0.machStep_divRem_eq mstep hop]
      exact kept.2 rem hop
    · rw [MachStep.mem_eq_of_not_write mstep
        (fun r b off h => isStore ⟨r, b, off, Option.some.inj (hop.symm.trans h)⟩)
        (fun rem h => isDiv ⟨rem, Option.some.inj (hop.symm.trans h)⟩)]

/-- **A local op starts a block whose exit is its successor's block** (AArch64, any `MachStep`),
given the successor's depth and that its address moves. -/
theorem localOp_planA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState A64St W} {ms : State W} {ops : List mach.MachOp} {op : mach.MachOp}
    {m' : MState} (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : A64Rel mabi prog ms t.cpu)
    (top : TopRetA64 mabi dep prog ms) (facts : TopFactsA64 dep prog ms)
    (guard : Guard Arch.a64 mabi prog tbl ms)
    (fn : prog.funcs[ms.func]? = some ops)
    {own : Nat → Prop} (layout : A64LocalLayout ops code (opAddrOf prog ms.func) (fun _ => none) own)
    (owned : own ms.m.pc)
    (P : PinnedSafe pinnedA64 prog) (allStart : ∀ f k, start f k = true)
    (hop : ops[ms.m.pc]? = some op) (nl : ∀ l, op ≠ .Label l)
    (mstep : MachStep ops ms.m m') (depth : dep ms.func m'.pc = dep ms.func ms.m.pc)
    (zone : A64PlainZone code relocs costs (opAddrOf prog ms.func ms.m.pc)
      (localEnd (opAddrOf prog ms.func) ms.m.pc))
    (moves : opAddrOf prog ms.func m'.pc ≠ opAddrOf prog ms.func ms.m.pc) :
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  have keepAll : ∀ r ∈ pinnedA64, m'.regs r = ms.m.regs r := P ms.func ops ms.m m' fn mstep
  have keep : ∀ r, r = 31 ∨ r = 26 ∨ r = 28 → m'.regs r = ms.m.regs r := by
    rintro r (rfl | rfl | rfl) <;> exact keepAll _ (by simp [pinnedA64])
  have top' : TopRetA64 mabi dep prog { ms with m := m' } := top.keepSp (keep 31 (.inl rfl)) depth
  have facts' : TopFactsA64 dep prog { ms with m := m' } :=
    facts.keep mstep.env_eq (keep 31 (.inl rfl)) depth
  rcases local_planA64 (tbl := tbl) (runtime := runtime) (ret := ret) (world := world) quiet pcOf
      running pending hw rel fn layout owned mstep top' facts' (allStart _ _) zone keep
      (heapLimit_of_guardA64 guard fn hop nl mstep) with
    h | ⟨⟨-, runs | ⟨w, returned, -⟩ | ⟨faulted, -⟩⟩, -⟩
  · exact h
  · exact absurd (runs.2.2.1.match_.1.symm.trans rel.match_.1) moves
  · simp only at returned; rw [running] at returned; cases returned
  · simp only at faulted; rw [running] at faulted; cases faulted

end BeamcProofs.Top
