import BeamcProofs.Sim.MachToIsa.X86SitePlan
import BeamcProofs.Sim.F0.FinishMach
import BeamcProofs.Top.NativeFrameDepth

/-!
# The running blocks of any program on x86-64 (`nativeMachEv`, milestone 1)

The generic first hop (`x86FirstHop`) takes a `RunningPlan`: from every running block start, a
lane and an exit. F0 gave it by evaluation over its tables; here it comes from facts about any
program of the narrow certified build:

* the local layout of each function (`X86LocalLayout`, ENC-IN), with no relocation and no
  reductions site on a local op's bytes (`LocalPlain`, ENC-IN);
* the frame depth table (`FrameDepth`) and the pinned registers (`PinnedSafe`), from the linear
  check (owner V2);
* `Guard` at the block start: `StoreKept` gives the heap-limit word kept by a store.

Every op but a `Label` starts a block (the narrow build's steps are one op each, #1323's plain
encoding with `count = 1`); a `Label` is merged into the next op's block (`runningPlan_of`).

This file: the local ops (`localOp_plan`, `localStraight_plan`).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top (Lane BlockExit RelSeg)

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI X86St W}
  {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}
  {start : Nat → Nat → Bool}

/-- `TopRet` after a step that keeps SP and the depth (the memory may change: `TopRet` keeps the
boot SP only). -/
theorem _root_.BeamcProofs.Sim.TopRet.keepSp {ms : State W} {m' : MState} (top : TopRet mabi dep prog ms)
    (sp : m'.regs 4 = ms.m.regs 4) (depth : dep ms.func m'.pc = dep ms.func ms.m.pc) :
    TopRet mabi dep prog { ms with m := m' } := by
  obtain ⟨b, lo, hi, hsp⟩ := top
  exact ⟨b, lo, hi,
    by show m'.regs 4 = if dep ms.func m'.pc then _ else _; rw [sp, depth]; exact hsp⟩

/-- **A local step keeps the heap-limit word**: a `Store` / `DivRem` by `Guard`'s `StoreKept`
(the op at the pc is the next non-label op), any other by `MachStep.mem_eq_of_not_write`. -/
theorem heapLimit_of_guard {ms : State W} {ops : List mach.MachOp} {op : mach.MachOp}
    {m' : MState} (guard : Guard Arch.x86 mabi prog tbl ms)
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

/-- **A local op starts a block whose exit is its successor's block** (any `MachStep`: straight
ops, `Jmp`, `Jcc`), given the successor's depth and that its address moves. -/
theorem localOp_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {ops : List mach.MachOp} {op : mach.MachOp}
    {m' : MState} (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (frames : ms.frames = []) (rel : IsaMachEvRelX86 mabi prog ms t.cpu)
    (top : TopRet mabi dep prog ms) (facts : TopFacts dep prog ms)
    (guard : Guard Arch.x86 mabi prog tbl ms)
    (fn : prog.funcs[ms.func]? = some ops)
    (layout : X86LocalLayout ops code (opAddrOf prog ms.func) (fun _ => True))
    (P : PinnedSafe pinnedX86 prog) (allStart : ∀ f k, start f k = true)
    (hop : ops[ms.m.pc]? = some op) (nl : ∀ l, op ≠ .Label l)
    (mstep : MachStep ops ms.m m') (depth : dep ms.func m'.pc = dep ms.func ms.m.pc)
    (zone : X86PlainZone code relocs costs (opAddrOf prog ms.func ms.m.pc)
      (localEnd (opAddrOf prog ms.func) ms.m.pc))
    (moves : opAddrOf prog ms.func m'.pc ≠ opAddrOf prog ms.func ms.m.pc) :
    ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  have keepAll : ∀ r ∈ pinnedX86, m'.regs r = ms.m.regs r := P ms.func ops ms.m m' fn mstep
  have keep : ∀ r, r = 4 ∨ r = 13 ∨ r = 15 → m'.regs r = ms.m.regs r := by
    rintro r (rfl | rfl | rfl) <;> exact keepAll _ (by simp [pinnedX86])
  have top' : TopRet mabi dep prog { ms with m := m' } := top.keepSp (keep 4 (.inl rfl)) depth
  have facts' : TopFacts dep prog { ms with m := m' } :=
    facts.keep mstep.env_eq (keep 4 (.inl rfl)) depth
  exact owned_plan (tbl := tbl) quiet pcOf running pending frames rel fn layout trivial mstep top'
    facts' (allStart _ _) zone keep (heapLimit_of_guard guard fn hop nl mstep) moves

/-- **A local straight op starts a block whose exit is the next op's block**, for any program:
the layout gives the bytes, `LocalPlain` the zone, `PinnedSafe` the pinned registers,
`FrameDepth` the depth, `Guard` the heap-limit word. -/
theorem localStraight_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {ops : List mach.MachOp} {op : mach.MachOp}
    {m' : MState} (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (frames : ms.frames = []) (rel : IsaMachEvRelX86 mabi prog ms t.cpu)
    (top : TopRet mabi dep prog ms) (facts : TopFacts dep prog ms)
    (guard : Guard Arch.x86 mabi prog tbl ms)
    (fn : prog.funcs[ms.func]? = some ops)
    (layout : X86LocalLayout ops code (opAddrOf prog ms.func) (fun _ => True))
    (D : FrameDepth prog dep) (P : PinnedSafe pinnedX86 prog)
    (allStart : ∀ f k, start f k = true)
    (hop : ops[ms.m.pc]? = some op) (keeping : DepthKeeping op) (nl : ∀ l, op ≠ .Label l)
    (mstep : MachStep ops ms.m m') (next : m'.pc = ms.m.pc + 1)
    (zone : X86PlainZone code relocs costs (opAddrOf prog ms.func ms.m.pc)
      (localEnd (opAddrOf prog ms.func) ms.m.pc))
    (moves : opAddrOf prog ms.func (ms.m.pc + 1) ≠ opAddrOf prog ms.func ms.m.pc) :
    ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  have hopAt : prog.opAt ms.func ms.m.pc = some op := by
    simp only [Prog.opAt, fn, Option.bind_eq_bind, Option.bind_some]; exact hop
  exact localOp_plan quiet pcOf running pending frames rel top facts guard fn layout P allStart hop nl
    mstep (by rw [next]; exact D.next ms.func ms.m.pc op hopAt keeping) zone (by rw [next]; exact moves)

end BeamcProofs.Top
