import BeamcProofs.CertCheck.CutInv

/-! # CALLEE-REAL-WITNESS `pre`: the cut walk at a call site, packaged as the callee's `Pre` (LV)

#1734's `CalleeObligations` (P1, `RouteB/Checker/Callee.lean`) is stated for a caller predicate
`Pre` on machine states and a walk predicate `WalkAt s t` (the callee `t` is a state of its
function's checked walk). Its `pre` field asks that the callee's walk at each of its own call sites
meets `Pre`; `frameInv_of_obligations` asks `Pre s → s.entered = true`.

The source of both is the cut walk invariant `CutWalk.Inv` (`CertCheck/CutInv.lean`) of the
function the state runs (`X.func = t.func`), at some cut `c`, choice prefix `π`, trace index `i` and
src state `σs`. Here:

* `CallerPre site t` (the `Pre`): `t`'s frame is entered and `t` is a walk state of its function;
* `WalkAtOf site s t` (the `WalkAt`): `t` is a walk state of its function, entered when it is at a
  call site (`site t`);
* `pre_of_walkAt`: `WalkAtOf site s t → site t → CallerPre t` (the `pre` field, given `CalleeInv`'s
  `WalkAt` conjunct);
* `preEn`: `CallerPre t → t.entered = true`.

`site` stands for `Callee.CallSite prog tbl` (on #1734, not on this branch); the join instantiates
it. That a walk state at a call site is entered is a conjunct of `WalkAtOf`, so it is owed where
`WalkAt` is established and kept (`entry`: the call edge; `own`: the callee's own steps).
-/

namespace BeamcProofs.CertCheck.CalleePre

open BeamcProofs.CertCheck.CutWalk

variable {World : Type}

/-- `t` is a state of its function's checked cut walk. -/
def InWalk (t : BeamcProofs.Sim.MachEv.State World) : Prop :=
  ∃ (X : CutCtx World) (entryCsr : Nat → BitVec 64) (pin : EntryPin) (c : Nat) (π : Nat → Nat)
    (i : Nat) (σs : BeamcProofs.Spec.FullMachine.State World)
    (cm : Aeneas.Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory)
    (ma : Aeneas.Std.Usize → Nat → Option BeamcProofs.Sim.Memory)
    (pw : Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (W : SegCalls), X.func = t.func ∧
    Inv X entryCsr pin cm ma pw W c π i σs t

/-- **The caller's `Pre`**: its frame entered, and a state of its function's checked walk. -/
def CallerPre (t : BeamcProofs.Sim.MachEv.State World) : Prop :=
  t.entered = true ∧ InWalk t

/-- **The callee's `WalkAt`**: a state of its function's checked walk, entered at a call site. -/
def WalkAtOf (site : BeamcProofs.Sim.MachEv.State World → Prop)
    (_s t : BeamcProofs.Sim.MachEv.State World) : Prop :=
  InWalk t ∧ (site t → t.entered = true)

/-- **`CalleeObligations.pre`**: the callee's walk at its own call site meets `Pre`. -/
theorem pre_of_walkAt {site : BeamcProofs.Sim.MachEv.State World → Prop}
    {s t : BeamcProofs.Sim.MachEv.State World} (w : WalkAtOf site s t) (hs : site t) :
    CallerPre t :=
  ⟨w.2 hs, w.1⟩

/-- **`frameInv_of_obligations`'s `preEn`.** -/
theorem preEn (t : BeamcProofs.Sim.MachEv.State World) (h : CallerPre t) : t.entered = true := h.1

end BeamcProofs.CertCheck.CalleePre
