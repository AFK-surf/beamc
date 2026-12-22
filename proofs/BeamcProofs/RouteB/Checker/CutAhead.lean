import BeamcProofs.RouteB.Checker.CutCompose
import BeamcProofs.CertCheck.HeapBump

/-!
# A guard ahead of a Route B boot state (CUT-HEAP-BUMP / CUT-AHEAD, P3 12-19)

The first hop's invariants on a CUT run are `GuardAhead (MachEvStep …) g s0`: every `MachEv` path
from the boot state `s0` ends in a state satisfying `g` (`X86Ahead` with `g := Guard`,
`X86HeapAhead` with `g := HeapRegOk`). On the cut hop they come from the checker's relation: the
certificate's obligations simulate every machine step from a related state into a related state
(`certSimM_of_obligations`), so every state a path from a related boot state reaches is related
and reachable from `s0`; a `g` that holds at every such state (`hg`, the `GuardOb` shape) then holds
ahead (`guardAhead_of_relI`).

`HeapOb` is that shape for the heap register's bound (`CUT-HEAP-BUMP`), stated over an arbitrary
per-state predicate so that this file does not depend on the first hop's x86 definitions.
-/

namespace BeamcProofs.RouteB.Checker.CutAhead

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top
open BeamcProofs.RouteB.Checker

variable {World : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
  {tbl : MachEv.AbiTable World} {runtime : Runtime World} {code : FullSsa.Program}

/-- **`g` at the related states reachable from a boot state** (the shape of
`CutCompose.GuardOb`, for any per-state predicate `g`). -/
def RelGuardOb (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (tbl : MachEv.AbiTable World) (runtime : Runtime World) (code : FullSsa.Program)
    (C : Checked (machSem arch abi prog tbl runtime code)) (g : MachEv.State World → Prop) : Prop :=
  ∀ s0 t σs x, ReachFromM arch abi prog tbl runtime s0 t → RelI C x σs t → g t

/-- Every state a machine path from a related state reaches is related (the obligations'
simulation, `certSimM_of_obligations`). -/
theorem relI_of_relSeg {C : Checked (machSem arch abi prog tbl runtime code)} (ob : Obligations C)
    {k : Nat} {trace : Trace} {t t' : MachEv.State World}
    (path : RelSeg (MachEvStep arch abi prog tbl runtime) t k trace t') :
    ∀ {x σs}, RelI C x σs t → ∃ x' σs', RelI C x' σs' t' := by
  have sim := certSimM_of_obligations C ob
  induction path with
  | nil m => exact fun hx => ⟨_, _, hx⟩
  | cons step _ ih =>
    intro x σs hx
    obtain ⟨x', σs', -, -, hrel', -⟩ := sim x σs _ _ _ hx step
    exact ih hrel'

/-- **The guard ahead of a related boot state**: with the obligations, a predicate that holds at
every related state reachable from `s0` holds at the end of every machine path from `s0`. -/
theorem guardAhead_of_relI {C : Checked (machSem arch abi prog tbl runtime code)}
    (ob : Obligations C) {g : MachEv.State World → Prop}
    (hg : RelGuardOb arch abi prog tbl runtime code C g) {s0 : MachEv.State World}
    {σs : State World} {x : Idx} (h0 : RelI C x σs s0) :
    GuardAhead (MachEvStep arch abi prog tbl runtime) g s0 := by
  intro k trace m' path
  obtain ⟨x', σs', hx'⟩ := relI_of_relSeg ob path h0
  exact hg s0 m' σs' x' ⟨k, trace, path⟩ hx'

/-- **`GuardAhead` at every state the boot obligation relates** (`CutCompose.BootOb`'s boot
states): from the obligations, the boot and `g` at related reachable states. -/
theorem guardAhead_of_boot {cert : MachRel.Cert}
    {C : Checked (machSem arch abi prog tbl runtime code)} (ob : Obligations C)
    (boot : CutCompose.BootOb arch abi prog tbl runtime code cert C)
    {g : MachEv.State World → Prop} (hg : RelGuardOb arch abi prog tbl runtime code C g)
    {s0 : MachEv.State World} {f : Nat} (init : MachEv.Init arch abi prog f s0)
    {fc : MachRel.FuncCert} (hfc : cert.funcs s0.func = some fc) {process : Process World}
    {args : List FullVal} (bootOk : Sim.F0.BootOk arch abi prog runtime s0 fc process args)
    (safe : SafeFrom (FullSsa.step runtime code) (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    GuardAhead (MachEvStep arch abi prog tbl runtime) g s0 := by
  obtain ⟨x0, hx0⟩ := boot s0 f fc process args init hfc bootOk safe
  exact guardAhead_of_relI ob hg hx0

/-! ## The heap register's bound (`CUT-HEAP-BUMP`) -/

/-- **The heap register after a local step** (register `hr`; r13 on x86-64): kept, or between
`youngLo` and the `ctx` heap limit. The first hop's `HeapStep` (`Sim/MachToIsa/X86FirstHop.lean`, #1992) is this at
`hr = 13`. -/
def HeapStepAt (abi : MachEv.Abi) (hr : Nat) (ms : MachEv.State World) (m' : MState) : Prop :=
  m'.regs hr = ms.m.regs hr ∨
    (ms.proc.youngLo.toNat ≤ (m'.regs hr).toNat ∧
      (m'.regs hr).toNat ≤ (MachEv.ctxWord abi ms .heapLimit).toNat)

/-- `HeapStepAt` at every local step from `ms` (the first hop's `HeapRegOk` at `hr = 13`). -/
def HeapRegOkAt (abi : MachEv.Abi) (prog : MachEv.Prog) (hr : Nat) (ms : MachEv.State World) :
    Prop :=
  ∀ ops m', prog.funcs[ms.func]? = some ops → MachStep ops ms.m m' → HeapStepAt abi hr ms m'

/-- **`HeapOb`**: the heap register's bound at every related reachable state (`RelGuardOb` at
`HeapRegOkAt`); `guardAhead_of_relI` turns it into the first hop's `X86HeapAhead`. -/
abbrev HeapOb (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (tbl : MachEv.AbiTable World) (runtime : Runtime World) (code : FullSsa.Program)
    (C : Checked (machSem arch abi prog tbl runtime code)) (hr : Nat) : Prop :=
  RelGuardOb arch abi prog tbl runtime code C (HeapRegOkAt abi prog hr)

/-- **What one local step's heap-register write is**, at a related reachable state: the register
is kept, or the step is the machine hop of a walk write of the heap register accepted by
`heap_bump_ok`, whose machine word is the written node's value (input (i), `CUT-P-STEP-HOP`:
`StepHop` / `StepPrem.eff`), at a walk state whose region facts hold (`Coh`), and
whose allocation zone lies between the machine's `youngLo` and heap limit (input (ii),
`ZONE-ALLOC` (1): `zonesOf_alloc_mem` at a collection, kept by `ZN-KEEP` and `STORE-REGION`, LV at the path start). -/
def HeapWriteOb (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (tbl : MachEv.AbiTable World) (runtime : Runtime World) (code : FullSsa.Program)
    (C : Checked (machSem arch abi prog tbl runtime code)) (hr : Nat) : Prop :=
  ∀ s0 t σs x, ReachFromM arch abi prog tbl runtime s0 t → RelI C x σs t →
    ∀ ops m', prog.funcs[t.func]? = some ops → MachStep ops t.m m' →
      m'.regs hr = t.m.regs hr ∨
      ∃ (Zn : BeamcProofs.CertCheck.Region.Zones) (E : BeamcProofs.SsaSym.W.WEnv)
        (ρ : Nat → BitVec 64) (st : BeamcCore.CertCheck.certcheck_mach.MState)
        (ar : BeamcProofs.CertCheck.HeapBump.Arena) (v : Aeneas.Std.U32),
        BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st ∧
        BeamcProofs.CertCheck.MemReadSem.AddrVal (fun u => ρ u.val) ar ∧
        BeamcCore.CertCheck.certcheck_mach.heap_bump_ok ar st v = .ok true ∧
        m'.regs hr = ρ v.val ∧
        ∀ a w, Zn.alloc a w → t.proc.youngLo.toNat ≤ a ∧
          a + w ≤ (MachEv.ctxWord abi t .heapLimit).toNat

/-- **`HeapOb` from the step's write** (`bump_mem_of_region`). -/
theorem heapOb_of_write {C : Checked (machSem arch abi prog tbl runtime code)} {hr : Nat}
    (hw : HeapWriteOb arch abi prog tbl runtime code C hr) :
    HeapOb arch abi prog tbl runtime code C hr := by
  intro s0 t σs x reach rel ops m' hops step
  rcases hw s0 t σs x reach rel ops m' hops step with keep | ⟨Zn, E, ρ, st, ar, v, rf, val, h, hreg, inside⟩
  · exact .inl keep
  · refine .inr ?_
    rw [hreg]
    exact BeamcProofs.CertCheck.HeapBump.bump_mem_of_region rf
      (MachEv.ctxWord abi t .heapLimit).isLt inside val h

/-- **The heap register's bound ahead of a CUT boot state**: from the obligations, the boot and
`HeapWriteOb`, every machine path from a boot state ends where each local step keeps the heap
register or leaves it between `youngLo` and the heap limit (the first hop's `X86HeapAhead` at `hr = 13`). -/
theorem heapAhead_of_boot {cert : MachRel.Cert}
    {C : Checked (machSem arch abi prog tbl runtime code)} (ob : Obligations C)
    (boot : CutCompose.BootOb arch abi prog tbl runtime code cert C) {hr : Nat}
    (hw : HeapWriteOb arch abi prog tbl runtime code C hr)
    {s0 : MachEv.State World} {f : Nat} (init : MachEv.Init arch abi prog f s0)
    {fc : MachRel.FuncCert} (hfc : cert.funcs s0.func = some fc) {process : Process World}
    {args : List FullVal} (bootOk : Sim.F0.BootOk arch abi prog runtime s0 fc process args)
    (safe : SafeFrom (FullSsa.step runtime code) (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    GuardAhead (MachEvStep arch abi prog tbl runtime) (HeapRegOkAt abi prog hr) s0 :=
  guardAhead_of_boot ob boot (heapOb_of_write hw) init hfc bootOk safe

end BeamcProofs.RouteB.Checker.CutAhead
