import BeamcProofs.RouteB.Checker.FollowStub
import BeamcProofs.RouteB.Checker.HeapStepRun

/-!
# The heap register's bound along every run from the boot (CUT-HEAP-BUMP; P3)

`heapAhead_of_memOwe`: the first hop's bound, along every run, out of what the followed run owes already
(`FollowStub.MemOwe`). It is for the native hop, after `MemOwe` is proved: `HeapStepRun.heapMoves_of_invBody`, a part
of that proof, does not use it.
-/

namespace BeamcProofs.RouteB.Checker.HeapAheadRun

open BeamcProofs.RouteB.Checker.CutAhead (HeapRegOkAt)
open BeamcProofs.RouteB.Checker.HeapStepRun (heapRegOkAt_of_here heapAhead_of_running)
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

end BeamcProofs.RouteB.Checker.HeapAheadRun
