import BeamcProofs.RouteB.Checker.JustifiesWord
import BeamcProofs.Sim.MachEv

/-!
# `DERIVE-VIEW-AGREE` (owner LV)

`ViewAgrees T Ew ρ` (`JustifiesWord`) asks only about the addresses of the epoch's `Load`s. The
walk keeps a stronger, arena-free fact, **`ViewMem Ew`**: every stable word of `Ew.view` is the
word of the epoch's entry memory `Ew.memAt Ew.epoch`. It is

* **established where an epoch opens**, since each opening (path start, collection, barrier)
  takes `Ew.view` at most the machine's `heapView` of the opening state `s` (VIEW-PIN) and
  `Ew.memAt ep := s.m.mem`. `heapView` reads the young generation from `s.m.mem` and the rest from
  `proc.off` / the constant area, which `OffInMem` puts in `s.m.mem`
  (`viewMem_of_heapView`);
* **kept by every step inside an epoch**: a segment step keeps `view`, `epoch` and `memAt`
  (`SegStep`, `CohGrow`, `CutStartOb`: `E'.view = E.view`, `E'.memAt = E.memAt`), so an object
  the epoch allocates never enters `Ew.view` before the next opening (`viewMem_keep`).

So the in-epoch allocation the per-load form was written for cannot falsify `ViewMem`: it is in
the machine's view, never in `Ew.view`.
-/

namespace BeamcProofs.RouteB.Cut.Word

open BeamcProofs.SsaSym.W
open BeamcProofs.Sim
open BeamcProofs.RouteB.Checker.MachInv (wArena)

/-- **`ViewMem Ew`**: the epoch's entry memory holds every stable word of `Ew.view`. -/
def ViewMem (Ew : WEnv) : Prop :=
  ∃ m, Ew.memAt Ew.epoch = some m ∧
    ∀ a x, Ew.view.stable a = some x → Memory.words m a = some x

/-- `ViewMem` gives `DERIVE-VIEW-AGREE` for every arena and valuation. -/
theorem viewAgrees_of_viewMem {T : BeamcCore.Opt.ssa_sym.sym.Arena} {Ew : WEnv}
    {ρ : Nat → BitVec 64} (h : ViewMem Ew) : ViewAgrees T Ew ρ := by
  obtain ⟨m, hm, hw⟩ := h
  exact ⟨m, hm, fun _ a _ _ _ x hx => hw _ x hx⟩

/-- `ViewMem` gives the whole-view pair `ViewAgreesYoung` / `ViewAgreesOld` for every split. -/
theorem viewAgreesYoung_of_viewMem {Ew : WEnv} (h : ViewMem Ew) (lo top : Nat) :
    Ew.ViewAgreesYoung lo top := by
  obtain ⟨m, hm, hw⟩ := h
  exact ⟨m, hm, fun a x _ _ hx => hw a x hx⟩

theorem viewAgreesOld_of_viewMem {Ew : WEnv} (h : ViewMem Ew) (lo top : Nat) :
    Ew.ViewAgreesOld lo top := by
  obtain ⟨m, hm, hw⟩ := h
  exact ⟨m, hm, fun a x _ hx => hw a x hx⟩

/-- **The machine's heap view is in its memory**: the young generation by `heapView`'s definition,
the rest by `OffInMem`. -/
theorem heapView_in_mem {W : Type} {arch : MachEv.Arch} {prog : MachEv.Prog} {s : MachEv.State W}
    (hoff : MachEv.OffInMem prog s) :
    ∀ a x, (MachEv.heapView arch prog s).stable a = some x → Memory.words s.m.mem a = some x := by
  intro a x hx
  simp only [MachEv.heapView] at hx
  split at hx
  · exact hx
  · exact hoff a x hx

/-- **`ViewMem` where an epoch opens**: the view is at most the opening state's `heapView`
(VIEW-PIN) and the epoch's entry memory is that state's memory. -/
theorem viewMem_of_heapView {W : Type} {arch : MachEv.Arch} {prog : MachEv.Prog} {s : MachEv.State W} {Ew : WEnv}
    (vle : Ew.view.Le (MachEv.heapView arch prog s)) (hm : Ew.memAt Ew.epoch = some s.m.mem)
    (hoff : MachEv.OffInMem prog s) : ViewMem Ew :=
  ⟨s.m.mem, hm, fun a x hx => heapView_in_mem hoff a x (vle.1 a x hx)⟩

/-- **`ViewMem` is kept inside an epoch**: by every step that keeps `view`, `epoch` and `memAt`. -/
theorem viewMem_keep {E E' : WEnv} (h : ViewMem E) (hv : E'.view = E.view)
    (he : E'.epoch = E.epoch) (hm : E'.memAt = E.memAt) : ViewMem E' := by
  obtain ⟨m, hm0, hw⟩ := h
  exact ⟨m, by rw [hm, he]; exact hm0, fun a x hx => hw a x (hv ▸ hx)⟩

end BeamcProofs.RouteB.Cut.Word
