import BeamcProofs.RouteB.Checker.ViewMem
import BeamcProofs.CertCheck.Collect

/-!
# `ViewMem` at the collection's epoch opening (`gc_sound`, V2; LV's `DERIVE-VIEW-AGREE`)

LV's `ViewMem Ew` (`RouteB/Checker/ViewMem.lean`) is established where an epoch opens from three
inputs (`viewMem_of_heapView`). At a collection they are all at hand:

* `E0.view.Le (heapView s')`: `GcMachPin`'s `E0.view.Le hv'` (from `GcSite.move`), the composition
  taking `hv' := heapView s'`;
* `E0.memAt ep = some s'.m.mem`: `GcMachPin`'s `E0.memAt st'.epoch = some R'.mem`, with `R'` the
  reads of `s'` (with P1's memAt prophecy: the opening check `E.memAt st'.epoch = some R'.mem`);
* `OffInMem prog s'`: the machine run invariant (`MachEv.Init`, kept by every row, `RowSat`).

`viewMem_gc` assembles them; `viewMem_collectEnv` moves the fact to the environment the walk
carries after the collection (`collectEnv`, which keeps `E0`'s view, epoch and memory).
-/

namespace BeamcProofs.CertCheck.ViewMemGc

open BeamcProofs.SsaSym.W
open BeamcProofs.Sim
open BeamcProofs.RouteB.Cut.Word (ViewMem viewMem_of_heapView viewMem_keep)

/-- **`ViewMem` at the collection opening.** -/
theorem viewMem_gc {W : Type} {arch : MachEv.Arch} {prog : MachEv.Prog} {s' : MachEv.State W}
    {E0 : WEnv} {ep : Nat} (vle : E0.view.Le (MachEv.heapView arch prog s'))
    (hm : E0.memAt ep = some s'.m.mem) (hep : E0.epoch = ep) (hoff : MachEv.OffInMem prog s') :
    ViewMem E0 :=
  viewMem_of_heapView vle (hep ▸ hm) hoff

/-- The walk's environment after the collection keeps `ViewMem`. -/
theorem viewMem_collectEnv {A : WArena} {E0 : WEnv} {ρ : Nat → BitVec 64}
    {φ : Nat → BeamcProofs.RouteB.Checker.MachInv.FlagState} {fv : Nat → BitVec 64} {live' : Nat → Prop} (h : ViewMem E0) :
    ViewMem (BeamcProofs.CertCheck.Collect.collectEnv A E0 ρ φ fv live') :=
  viewMem_keep h rfl rfl rfl

end BeamcProofs.CertCheck.ViewMemGc
