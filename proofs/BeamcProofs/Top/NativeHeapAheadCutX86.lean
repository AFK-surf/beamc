import BeamcProofs.Top.NativeFirstHopX86
import BeamcProofs.RouteB.Checker.CutAhead

/-!
# The heap register's bound on a CUT run (`CUT-HEAP-BUMP`, P3 12-20)

The first hop's `HeapStep` / `HeapRegOk` (`Sim/MachToIsa/X86FirstHop.lean`, #1992) and Route B's
`HeapStepAt` / `HeapRegOkAt` at `hr = 13` (`RouteB/Checker/CutAhead.lean`, #2018) are one
definition (`heapStep_eq` / `heapRegOk_eq`, by `rfl`; Fable 12-20 10:41 P2). So Route B's
`heapAhead_of_boot` at r13 is the first hop's `X86HeapAhead` (`x86HeapAhead_of_boot`): the
`HeapAheadX86` premise of `nativeMachEv_x86_cut` for a CUT build, from the certificate's
obligations, the boot relation (`BootOb`) and `HeapWriteOb` (its inputs under `CUT-P-STEP-HOP` and
`ZONE-ALLOC` (1)). `HeapAheadX86`'s `MachBoot` boot state is a followed run's boot by
`CutFollowBoot.boot_of_machBoot`; what that still asks of the composition is in `RULES.md`,
CUT-HEAP-BUMP (c) (`CUT-P-BOOT` / `CUT-SELHOP`).
-/

namespace BeamcProofs.Top.NativeHeapAheadCutX86

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CutAhead (HeapStepAt HeapRegOkAt HeapWriteOb heapAhead_of_boot)

variable {World : Type}

/-- The first hop's `HeapStep` is Route B's `HeapStepAt` at r13. -/
theorem heapStep_eq (mabi : MachEv.Abi) (ms : MachEv.State World) (m' : _) :
    HeapStep mabi ms m' = HeapStepAt mabi 13 ms m' := rfl

/-- The first hop's `HeapRegOk` is Route B's `HeapRegOkAt` at r13. -/
theorem heapRegOk_eq (mabi : MachEv.Abi) (prog : MachEv.Prog) (ms : MachEv.State World) :
    HeapRegOk mabi prog ms = HeapRegOkAt mabi prog 13 ms := rfl

/-- **`X86HeapAhead` from Route B** at r13. -/
theorem x86HeapAhead_of_guard {mabi : MachEv.Abi} {prog : MachEv.Prog}
    {tbl : MachEv.AbiTable World} {runtime : Runtime World} {s0 : MachEv.State World}
    (h : GuardAhead (MachEvStep MachEv.Arch.x86 mabi prog tbl runtime)
      (HeapRegOkAt mabi prog 13) s0) :
    X86HeapAhead mabi prog tbl runtime s0 := h

/-- **`X86HeapAhead` at a CUT boot state** (`heapAhead_of_boot` at r13). -/
theorem x86HeapAhead_of_boot {mabi : MachEv.Abi} {prog : MachEv.Prog}
    {tbl : MachEv.AbiTable World} {runtime : Runtime World} {code : FullSsa.Program}
    {cert : MachRel.Cert}
    {C : Checked (machSem MachEv.Arch.x86 mabi prog tbl runtime code)} (ob : Obligations C)
    (boot : CutCompose.BootOb MachEv.Arch.x86 mabi prog tbl runtime code cert C)
    (hw : HeapWriteOb MachEv.Arch.x86 mabi prog tbl runtime code C 13)
    {s0 : MachEv.State World} {f : Nat} (init : MachEv.Init MachEv.Arch.x86 mabi prog f s0)
    {fc : MachRel.FuncCert} (hfc : cert.funcs s0.func = some fc) {process : Process World}
    {args : List FullVal} (bootOk : Sim.F0.BootOk MachEv.Arch.x86 mabi prog runtime s0 fc process args)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    X86HeapAhead mabi prog tbl runtime s0 :=
  x86HeapAhead_of_guard (heapAhead_of_boot ob boot hw init hfc bootOk safe)

end BeamcProofs.Top.NativeHeapAheadCutX86
