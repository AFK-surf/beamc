import BeamcCore.CertCheck.Types
import BeamcProofs.CertCheck.LiveWalk

/-! # Pending paired results and their pins (LV, BAR-RES-REPR)

A paired barrier result is the source value's `Val` node the pairing interned at the path start
(`bar_res`, `pair_results`). Until the tgt walk passes that barrier it is **pending**: no state
node holds it yet. P1's re-pin scheme (#1988) pins every pending result from the path start to the
word its call returns, a prophecy of the trajectory `pw` (like `cm` / `ma`), and keeps the pin
through collections (`GcMachAt.toK`, `*_keepPend`). At the barrier, the pin is the returned word the
barrier lemmas read (`pairRepr`, `regsOld`).

* `Pend ps y`: `y` is a paired result of a `bar_res` entry whose step the walk record `ps` has not
  yet passed (no `Bar` of that step in `ps.bars`).
* `PendPinned pw ps npin`: every pending result is pinned to its prophecy word.
* `PendFree ps lits a`: no node the walk state `a` names, nor any literal, reaches a pending result
  (LV; P1's `PendOK` at a collection follows from it, a `Val` leaf not being a state node).
-/

namespace BeamcProofs.CertCheck.PendPin

open Aeneas Aeneas.Std
open BeamcCore.CertCheck

/-- `y` is a paired result of a barrier the walk record `ps` has not passed yet. -/
def Pend (ps : certcheck_mach.path_check.P) (y : Nat) : Prop :=
  ∃ e ∈ ps.bar_res.val, (∀ b ∈ ps.bars.val, b.step ≠ e.1) ∧ ∃ v ∈ e.2.val, v.val = y

/-- Every pending result is pinned to the word its call returns (`pw`, a prophecy of the run). -/
def PendPinned (pw : Nat → Option (BitVec 64)) (ps : certcheck_mach.path_check.P)
    (npin : Nat → Option (BitVec 64)) : Prop :=
  ∀ y, Pend ps y → ∃ w, pw y = some w ∧ npin y = some w

/-- Passing a barrier (a `Bar` pushed onto `bars`, `bar_res` unchanged) only shrinks `Pend`. -/
theorem Pend.of_push {ps ps' : certcheck_mach.path_check.P} (hr : ps'.bar_res = ps.bar_res)
    (hb : ∀ b ∈ ps.bars.val, b ∈ ps'.bars.val) {y : Nat} (h : Pend ps' y) : Pend ps y := by
  obtain ⟨e, he, hn, v, hv, rfl⟩ := h
  exact ⟨e, by rw [← hr]; exact he, fun b hb' => hn b (hb b hb'), v, hv, rfl⟩

/-- **No state node or literal reaches a pending result** (LV, for P1's `PendOK`): `LiveWalk`'s
cover and literal reach for the value-node predicate `¬ Pend ps`. -/
def PendFree (ps : certcheck_mach.path_check.P) (lits : certcheck_word.Lits)
    (a : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState) : Prop :=
  LiveWalk.Cov (fun i => ¬ Pend ps i) a.1 a.2 ∧ LiveWalk.LitsRL (fun i => ¬ Pend ps i) a.1 lits

/-- `PendPinned` survives passing a barrier, for a pin that agrees on the still-pending results. -/
theorem PendPinned.of_push {pw : Nat → Option (BitVec 64)} {ps ps' : certcheck_mach.path_check.P}
    {npin npin' : Nat → Option (BitVec 64)} (h : PendPinned pw ps npin)
    (hr : ps'.bar_res = ps.bar_res) (hb : ∀ b ∈ ps.bars.val, b ∈ ps'.bars.val)
    (keep : ∀ y, Pend ps' y → npin' y = npin y) : PendPinned pw ps' npin' := fun y hy => by
  obtain ⟨w, h1, h2⟩ := h y (Pend.of_push hr hb hy)
  exact ⟨w, h1, by rw [keep y hy]; exact h2⟩

end BeamcProofs.CertCheck.PendPin
