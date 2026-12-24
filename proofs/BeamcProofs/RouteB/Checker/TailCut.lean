import BeamcProofs.CertCheck.TailLandOf
import BeamcProofs.RouteB.Checker.CutWholeRuns
import BeamcProofs.RouteB.Checker.WalkPos

/-!
# A tail resolver's `FrameExit` comes to no cut (TAIL-LAND, EMPTY-STEPS; P4)

With the walk at a tail resolver call's `Float` the machine is at the call's `FrameExit` (`TailAt`), and the macro step
is that op alone (`bnd`, as in `TailLandOf.tailLand_of`). It comes to the `TailJmpInd`, and a cut past op 0 is at a
`Label` (`tail_notCut`). At the call's `End Return` this fails: the `TailJmpInd` ends the activation, and the caller may
go on at a cut.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.TailCut

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns (edgeW)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.WalkPos
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- **The macro step at a tail resolver's `Float`** is its `FrameExit`: the machine is at the `TailJmpInd`. -/
theorem tail_exit {τ : Traj (edgeW P mabi) s0} {g : Nat} (F : FnFacts P g) {k k' : Nat} (hlt : k < k')
    (hin : InLen τ.len k') (nB : ∀ j, k < j → j < k' → ¬ B P τ.st j) (hf : (τ.st k).func = g)
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {d : I64} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    (h : TailAt (P.W g) cl (τ.st k) d y) (fl : y.2.2.1.step.val = cl.pB.steps.val.length + 1)
    (bnd : (τ.st k).m.pc = cl.pos.val + 3 → B P τ.st (k + 1)) :
    k' = k + 1 ∧ (τ.st k').func = g ∧ (τ.st k').m.pc = cl.pos.val + 4 := by
  obtain ⟨⟨-, _, _, _, n, -, -, -, -, o3, -⟩, pos⟩ := h
  have hpc : (τ.st k).m.pc = cl.pos.val + 3 := by
    rcases pos with ⟨-, h, -⟩ | ⟨h, -⟩
    · exact h
    · omega
  have hk : k' = k + 1 := by
    rcases Nat.lt_or_ge (k + 1) k' with h | h
    · exact absurd (bnd hpc) (nB _ (by omega) h)
    · omega
  subst hk
  have hop : P.prog.opAt (τ.st k).func (τ.st k).m.pc = some (.FrameExit n) := by
    rw [hf, hpc]
    unfold MachEv.Prog.opAt
    rw [F.code]
    exact o3
  obtain ⟨h1, h2, -⟩ := BeamcProofs.CertCheck.SegprodLand.mev_frameExit_pins (τ.step k hin) hop
  exact ⟨rfl, h1.trans hf, by rw [h2, hpc]⟩

/-- **It is at no cut** (`EmptyWire.step_macro`'s `tail`, the walk at the call's `Float`). -/
theorem tail_notCut {τ : Traj (edgeW P mabi) s0} {g : Nat} (F : FnFacts P g) {k k' : Nat} (hlt : k < k')
    (hin : InLen τ.len k') (nB : ∀ j, k < j → j < k' → ¬ B P τ.st j) (hf : (τ.st k).func = g)
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {d : I64} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    (h : TailAt (P.W g) cl (τ.st k) d y) (fl : y.2.2.1.step.val = cl.pB.steps.val.length + 1)
    (bnd : (τ.st k).m.pc = cl.pos.val + 3 → B P τ.st (k + 1)) : ¬ AtCut P (τ.st k') := by
  obtain ⟨-, hf', hpc⟩ := tail_exit F hlt hin nB hf h fl bnd
  obtain ⟨⟨-, _, _, _, _, -, -, -, -, -, o4⟩, -⟩ := h
  unfold AtCut
  rw [hf', hpc]
  rintro ⟨-, e, he, hp⟩
  obtain ⟨l, hl, -⟩ := F.cutAt e he (by omega)
  rw [← hp, o4] at hl
  cases hl

end BeamcProofs.RouteB.Checker.TailCut
