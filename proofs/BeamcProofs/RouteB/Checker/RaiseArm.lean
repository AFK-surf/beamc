import BeamcProofs.RouteB.Checker.LeftArm
import BeamcProofs.RouteB.Checker.UnwindArm

/-!
# A step that raises, from where the source stands (UNW-BOUNDARY; LV)

`UnwindArm`'s arms speak of the source at the row that raises. An index's `Inv` lets the source be behind it: silent
rows since the last pair are not run yet. `raiseTo_of` gives `StepW`'s raising clauses (`RaiseTo`) from the source's
silent run to that row (`BarrierStop.barrier_stop` at a builtin's call, `EndReady.end_ready` at a `Raise`) and the arm
there.
-/

namespace BeamcProofs.RouteB.Checker.RaiseArm

open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.LeftArm (left_move)
open BeamcProofs.SsaSym.Ext (ResVia)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}
  {Stack : List (Kont World) → State World → MachEv.State World → Prop}

/-- **A raising step from a source that is behind**: it runs silently to `σ1`, the row that raises. `arm`:
`UnwindArm.raise_arm`, `bif_arm` or `resolver_arm` there. -/
theorem raiseTo_of {Q : State World → Prop} {σs σ1 : State World} {tr : Trace} {k k' : Nat × Nat} {ev : Trace}
    (run : ResVia Q P.runtime P.code σs tr σ1) (er : eraseInternalEvents tr = [])
    (arm : eraseInternalEvents ev = eraseInternalEvents (preOf P σ1) ∧ wdepthT R k' ≤ wdepthT R k ∧
      ∃ L, (wholeChecked P mabi R Stack).Contract (wc (.unwind L)) σ1 k') : RaiseTo P mabi R Stack σs k ev k' := by
  obtain ⟨h, hd, hC⟩ := arm
  obtain ⟨b, evs, hmv, he⟩ := left_move (mabi := mabi) (R := R) run er hd
  refine ⟨b, σ1, evs, hmv, ?_, hC⟩
  have e : ∀ x y : Trace, eraseInternalEvents x = [] → eraseInternalEvents (x ++ y) = eraseInternalEvents y :=
    fun x y hx => by rw [eraseInternalEvents_append, hx, List.nil_append]
  exact h.trans (e evs (preOf P σ1) he).symm

end BeamcProofs.RouteB.Checker.RaiseArm
