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

/-- **A block of one native instruction** (AArch64). -/
theorem single_exitA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {x y : A64St} {ms ms' : State W} {k : Nat} {world : W} (inText : x.pc < code.length)
    (noSite : costs x.pc = none)
    (det : ∀ e₁ e₂ u₁ u₂, (a64LTSR code relocs).step x e₁ u₁ →
      (a64LTSR code relocs).step x e₂ u₂ → u₁ = u₂)
    (step : (a64LTSR code relocs).step x none y) (pos : 0 < k)
    (path : RelSeg (MachEvStep Arch.a64 mabi prog tbl runtime) ms k [] ms')
    (block : A64Block code mabi prog ret dep start ⟨y, world⟩ ms' []) :
    A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms ⟨x, world⟩ := by
  obtain ⟨noBif, noGc, noOther, noExit, noReturn, -⟩ := quiet x inText
  have here : QuietPoint (a64LTSR code relocs) abi reds costs x :=
    ⟨by rw [pcOf]; exact noSite, noBif, noGc, noOther, noExit, noReturn, det⟩
  exact (exit_of_quiet (I := a64LTSR code relocs) (abi := abi) (reds := reds) (costs := costs)
    (runtime := runtime)
    (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.a64 mabi prog tbl))
    (Block := A64Block code mabi prog ret dep start) (.zero x) here step pos path rfl world block).2

/-- **`Trap`** (AArch64): the `MachEv` edge to `.fault`, the `brk #0` block. -/
theorem trap_planA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (trapNoSite : ∀ p, CodeAt code p [encode.aarch64.BRK0.bv] → costs p = none)
    {t : EventState A64St W} {ms : State W} (running : ms.outcome = .running)
    (hop : prog.opAt ms.func ms.m.pc = some .Trap)
    (brk : CodeAt code t.cpu.pc [encode.aarch64.BRK0.bv]) :
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u :=
  ⟨0, t, .zero t, BlockExit.prefix
    (RelSeg.cons (MachEvStep.trap (arch := Arch.a64) (abi := mabi) (tbl := tbl)
      (runtime := runtime) running hop) (.nil _)) rfl
    (fault_exitA64 (ms := { ms with outcome := .fault }) quiet pcOf trapNoSite rfl brk)⟩

/-- **`Ret` of the entry activation** (AArch64): `ret` to `x30`, the boot landing. -/
theorem retTop_planA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState A64St W} {ms : State W} (running : ms.outcome = .running)
    (pending : ms.proc.pendingExit = none) (rel : A64Rel mabi prog ms t.cpu)
    (ra : raOf Arch.a64 ms.m = prog.entryRet) (hop : prog.opAt ms.func ms.m.pc = some .Ret)
    (frames : ms.frames = []) (landing : prog.entryRet.toNat = ret)
    (hc : CodeAt code t.cpu.pc [encode.aarch64.RET.bv])
    (notExtern : ¬ A64ExternAt code relocs t.cpu.pc) (noReloc : NoRelocIn relocs t.cpu.pc 4)
    (noSite : costs t.cpu.pc = none) :
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  simp only at rel hc notExtern noReloc noSite
  have regs := rel.match_.2
  have h30 : x.x 30 = ms.m.regs 30 := regs.tracked 30 lr_tracked
  have h0 : x.x 0 = ms.m.regs 0 := regs.tracked 0 (.inl ⟨by decide, by decide, by decide⟩)
  let x' : A64St := { x with pc := (x.x 30).toNat }
  have step : (a64LTSR code relocs).step x none x' :=
    a64LTSR_step_of notExtern noReloc (a64_step (codeAt_head hc) ret_spec ExecA64.ret)
  have det := a64LTSR_det_of (relocs := relocs) notExtern (by
    rintro ⟨w, i, hf, hd, d, a, rfl, -⟩
    rw [codeAt_head hc] at hf; cases hf
    rw [ret_spec] at hd; cases hd)
  have edge : MachEvStep Arch.a64 mabi prog tbl runtime ms []
      { ms with outcome := .returned (ms.m.regs Arch.a64.retReg) } :=
    MachEvStep.retTop running hop frames ra
  refine ⟨0, ⟨x, world⟩, .zero _, single_exitA64 quiet pcOf hc.lt_length noSite det step
    (k := 1) (by omega) (RelSeg.cons edge (.nil _)) ⟨rfl, Or.inr (Or.inl
      ⟨ms.m.regs Arch.a64.retReg, rfl, pending, ?_, h0, regs.mem⟩)⟩⟩
  show (x.x 30).toNat = ret
  rw [h30, ← landing]
  exact congrArg BitVec.toNat ra

end BeamcProofs.Top
