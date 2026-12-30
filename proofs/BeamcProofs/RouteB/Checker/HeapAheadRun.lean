import BeamcProofs.RouteB.Checker.FollowStub
import BeamcProofs.RouteB.Checker.HeapStepRun
import BeamcProofs.Top.NativeHeapAheadCutX86

/-!
# The heap register's bound along every run from the boot (CUT-HEAP-BUMP; P3)

* `heapAhead_of_memOwe`: the first hop's bound along every run, out of what the steps of a run write and how they move
  the heap register (`FollowStub.MemOwe`). `HeapStepRun.heapMoves_of_invBody`, a part of the proof of `MemOwe`, does
  not use it.
* `heapAhead_run`: the same at a boot state (`FollowRun.Boot`) over the premises of `FollowStub.memOwe_all`: `RunsOwe`
  and the program's facts. Nothing is asked for this bound alone.
* `x86HeapAhead_run`: on x86-64, in the first hop's form (`X86HeapAhead`), what `HeapAheadX86` asks at a boot state.
-/

namespace BeamcProofs.RouteB.Checker.HeapAheadRun

open BeamcProofs.RouteB.Checker.CutAhead (HeapRegOkAt)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBoot (BootX)
open BeamcProofs.RouteB.Checker.CutWholeBootRun (withProph)
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.HeapStepRun (heapRegOkAt_of_here heapAhead_of_running)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top

variable {World : Type}

/-- **CUT-HEAP-BUMP along every run from the boot**, from what the steps of the followed run owe of the memory and the
heap register (`FollowStub.MemOwe`): nothing is asked for this bound alone. -/
theorem heapAhead_of_memOwe {P : CutWhole.WProg World} {mabi : MachEv.Abi} {cert : MachRel.Cert}
    {s0 : MachEv.State World} {σ0 : FullMachine.State World} (b : FollowRun.Boot P mabi cert s0 σ0)
    (O : FollowStub.MemOwe P mabi s0) :
    GuardAhead (MachEvStep P.arch mabi P.prog P.tbl P.runtime) (HeapRegOkAt mabi P.prog P.arch.heapReg) s0 := by
  have mem : ∀ u, ReachFromM P.arch mabi P.prog P.tbl P.runtime s0 u →
      Separated P.arch mabi u ∧ (u.outcome = .running → LocalWritesKeep mabi P.prog u) := by
    rintro u ⟨n, tr, seg⟩
    obtain ⟨τ, hl, rfl, -⟩ := exists_traj seg
    have hin : InLen τ.len n := fun m e => by rw [hl] at e; cases e; exact Nat.le_refl _
    obtain ⟨h1, h2, h3, h4⟩ := FollowStub.memAll_run b n hin (O.run τ hin)
    exact ⟨h1.sep, fun run => (O.writes _ _ _ seg run h2.2 h3.2 h4).1⟩
  have run0 : s0.outcome = .running := by
    obtain ⟨_, _, _, _, init, -⟩ := b.boot
    exact init.2.2.2.1
  exact heapAhead_of_running run0 fun t reach run =>
    heapRegOkAt_of_here reach run ((mem t reach).2 run) fun u ru => (mem u ru).1

section Runs
variable {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World} {σ0 : FullMachine.State World}
  (R0 : Reads) {row : MachEv.AbiRow} {sigs : Sigs}
  (S : ∀ cm ma pw, ProgStat (withProph P cm ma pw) mabi row sigs) (ulens : ∀ L ∈ P.ulens, 0 < L)
  (hne : ∃ L, L ∈ P.ulens) {cert : MachRel.Cert} (hX : BootX P mabi cert)
  (hcert : ∀ g fc, cert.funcs g = some fc → g < P.nfun) (b : Boot P mabi cert s0 σ0) (O : RunsOwe P mabi row σ0 s0)

include R0 S ulens hne hX hcert b O in
/-- **CUT-HEAP-BUMP along every run from a boot state**, over what the followed run owes. -/
theorem heapAhead_run :
    GuardAhead (MachEvStep P.arch mabi P.prog P.tbl P.runtime) (HeapRegOkAt mabi P.prog P.arch.heapReg) s0 :=
  heapAhead_of_memOwe b (memOwe_all R0 S ulens hne hX hcert b O)

include R0 S ulens hne hX hcert b O in
/-- **`X86HeapAhead` at a boot state of the whole program** (the conclusion of `HeapAheadX86`). -/
theorem x86HeapAhead_run (x86 : P.arch = MachEv.Arch.x86) : X86HeapAhead mabi P.prog P.tbl P.runtime s0 := by
  have h := heapAhead_run R0 S ulens hne hX hcert b O
  rw [x86] at h
  exact NativeHeapAheadCutX86.x86HeapAhead_of_guard h

end Runs

end BeamcProofs.RouteB.Checker.HeapAheadRun
