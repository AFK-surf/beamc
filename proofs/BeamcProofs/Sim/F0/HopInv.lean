/-
# The heap-side invariant of the hop's boundaries (`HopInv`)

`OffInMem ∧ OffSeparated ∧ BinsInMem ∧ BinsSeparated ∧ CtxApart`: what `MachEv.reach_mem` keeps
along a run from boot, as a fact of each boundary of the hop (lead 12-20 06:25: carried by the
hop's boundary relation, not by `MachRel`). `LitWords` reads its `OffSeparated` (B3's
`heapView_sees_literals`, LIT-AREA-VISIBLE).

Every `MachEv` edge keeps it from a state that writes only writable bytes when separated
(`WKAt`, carried by every in-flight state of a template and by every step of a determined run,
`Det`): `machEvStep_off`, `machEvStep_bins`, and no edge moves `ctx` or the stack bounds. So a
flight whose start satisfies it completes at boundaries that satisfy it (`Flight.liftInv`), and no
row's template changes.
-/
import BeamcProofs.Sim.F0.FinishMach
import BeamcProofs.Sim.BinsKeep

open Aeneas Aeneas.Std

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (StepFn Segment eraseInternalEvents eraseInternalEvents_append)

namespace Flight

variable {M S : Type} {midEdge : M → Trace → M → Prop} {midEnds : M → Trace → Final → Prop}
  {low : StepFn S} {R : M → S → Prop} {stop : M → Prop} {inv : M → Prop}

/-- **A flight keeps an invariant every middle step keeps**: started where `I` holds, it is a
flight whose completions also satisfy `I`. -/
theorem liftInv {I : M → Prop} (keep : ∀ m tr m', inv m → I m → midEdge m tr m' → I m')
    {r : Nat × Nat} {m : M} {s : S} {owed : Trace}
    (h : Flight midEdge midEnds low R stop inv r m s owed) (hI : I m) :
    Flight midEdge midEnds low (fun u t => R u t ∧ I u) stop inv r m s owed := by
  revert hI
  induction h with
  | @intro r m s owed next lt step en re lv hi ih =>
    intro hI
    have lift : ∀ {tr m'}, midEdge m tr m' → Completes low R s (owed ++ tr) m' →
        Completes low (fun u t => R u t ∧ I u) s (owed ++ tr) m' := by
      intro tr m' e ⟨n, st, s', h0, seg, er, hR⟩
      exact ⟨n, st, s', h0, seg, er, hR, keep _ _ _ hi hI e⟩
    refine .intro next (fun tr m' e nc => lt tr m' e (fun c => nc (lift e c)))
      (fun tr m' e nc => ih tr m' e (fun c => nc (lift e c)) (keep _ _ _ hi hI e))
      en re lv hi

/-- **Dropping the invariant from the boundary relation** gives back a flight over the weaker one. -/
theorem dropInv {I : M → Prop} {r : Nat × Nat} {m : M} {s : S} {owed : Trace}
    (h : Flight midEdge midEnds low (fun u t => R u t ∧ I u) stop inv r m s owed) :
    Flight midEdge midEnds low R stop inv r m s owed := by
  induction h with
  | @intro r m s owed next lt step en re lv hi ih =>
    have weaken : ∀ {tr m'}, ¬ Completes low R s (owed ++ tr) m' →
        ¬ Completes low (fun u t => R u t ∧ I u) s (owed ++ tr) m' := by
      intro tr m' nc c
      obtain ⟨n, st, s', h0, seg, er, hR, _⟩ := c
      exact nc ⟨n, st, s', h0, seg, er, hR⟩
    exact .intro next (fun tr m' e nc => lt tr m' e (weaken nc))
      (fun tr m' e nc => ih tr m' e (weaken nc)) en re lv hi

end Flight

end BeamcProofs.Top

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec MachEv BeamcProofs.Top
open BeamcProofs.Opt.FullPassSound (StepFn)

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
  {runtime : Runtime W}

/-- **The heap-side invariant of a boundary**: the heap outside the young generation and the
off-heap binaries are in memory and separated, the `ctx` words lie apart from the stack, and the
`x_extra` buffer is separated (`XExtraSep`, what a runtime row's heap clauses are guarded by). -/
def HopInv (abi : Abi) (prog : Prog) (s : MachEv.State W) : Prop :=
  OffInMem prog s ∧ OffSeparated abi prog s ∧ BinsInMem s ∧ BinsSeparated abi s ∧ CtxApart abi s ∧
    XExtraSep abi prog s

/-- `Init` gives it. -/
theorem HopInv.of_init {f : Nat} {s : MachEv.State W} (init : Init arch abi prog f s) :
    HopInv abi prog s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sep, om, os, bm, bsp, xs⟩ := init
  exact ⟨om, os, bm, bsp, sep.ctxApart, xs⟩

/-- Every `MachEv` edge keeps `CtxApart`: none moves `ctx` or the stack bounds (a runtime row by
`RowSat`). -/
theorem ctxApart_keep {s s' : MachEv.State W} {tr : Trace}
    (e : MachEvStep arch abi prog tbl runtime s tr s') (h : CtxApart abi s) : CtxApart abi s' := by
  cases e with
  | rtCall _ _ _ sat =>
    obtain ⟨-, -, top, lo, -, -, -, -, addr, -⟩ := sat
    intro f hf
    rw [addr, top, lo]
    exact h f hf
  | _ => exact h

/-- **A step from a state with `WKAt` keeps `HopInv`.** -/
theorem HopInv.step {s s' : MachEv.State W} {tr : Trace}
    (e : MachEvStep arch abi prog tbl runtime s tr s') (wk : WKAt arch abi prog s)
    (h : HopInv abi prog s) : HopInv abi prog s' := by
  obtain ⟨om, os, bm, bsp, ca, xs⟩ := h
  have k := wk.1 ca os bsp xs
  obtain ⟨om', os'⟩ := machEvStep_off e k ⟨om, os⟩ xs
  obtain ⟨bm', bsp'⟩ := machEvStep_bins e k ⟨bm, bsp⟩ xs
  exact ⟨om', os', bm', bsp', ctxApart_keep e ca, machEvStep_xsep e k bsp xs⟩

/-- **A determined run keeps `HopInv`** (each step's `Det` carries `WKAt`). -/
theorem HopInv.run {s s' : MachEv.State W} {tr : Trace}
    (r : Run arch abi prog tbl runtime s tr s') (h : HopInv abi prog s) : HopInv abi prog s' := by
  induction r with
  | refl => exact h
  | step e d _ ih => exact ih (HopInv.step e d.2.2.2.1 h)

variable {S : Type} {low : StepFn S} {R : MachEv.State W → S → Prop} {stop : MachEv.State W → Prop}

/-- **An `MFlight` from a state with `HopInv` completes at boundaries with `HopInv`.** -/
theorem MFlight.liftInv {r : Nat × Nat} {m : MachEv.State W} {s : S} {owed : Trace}
    (h : MFlight arch abi prog tbl runtime low R stop r m s owed) (hI : HopInv abi prog m) :
    MFlight arch abi prog tbl runtime low (fun u t => R u t ∧ HopInv abi prog u) stop r m s owed :=
  Flight.liftInv (fun _ _ _ i hI e => HopInv.step e i.2.1 hI) h hI

end BeamcProofs.Sim.F0
