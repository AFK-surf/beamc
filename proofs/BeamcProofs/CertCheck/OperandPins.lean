import BeamcProofs.CertCheck.TermCmpWalk

/-!
# `TERMCMP-OPERAND-WORDS`, the composer's pin sets (LV)

P1's mechanism (`Walk.Pinned`, `StepPrem.pins`, `CohAt.repin`, `TermCmpWalk.cohAt_termCmp_dec`)
needs one pin set per walk state, each pin either an old pin kept by a step without a collection,
or a word every coherent valuation after the step has (`Walk.Forced`). The composer's choice
(`pinNext`): **pin every register's node to the register's word, cumulatively**:

* after a step without a collection, the old pins stay, and every node a register now holds that
  is not pinned yet is pinned to that register's word (`RegHolds st' r x`, `HoldsM.regs`);
* after a collection, only the registers' nodes (the collection keeps no old pin).

`pins_pinNext` is `StepPrem.pins` for it. At a `CallRt BifCmp` (a non-collecting barrier) the
argument registers hold the operand nodes `a`, `b` in the state before the call, so `a ↦ arg 1`,
`b ↦ arg 2` are pinned there, and every later step up to the decision's point keeps them:
non-collecting steps keep every pin, and no collection lies between the call and the decision
(RULES `TERMCMP-OPERAND-WORDS`: `gc_stable` refuses `Opaque`). These are the `ha` / `hb` of
`cohAt_termCmp_dec`.
-/

namespace BeamcProofs.CertCheck.OperandPins

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Walk

/-- The registers' nodes in state `st`, pinned to the words of the reads `R`. -/
noncomputable def regPin (st : MState) (R : Reads) : Nat → Option (BitVec 64) :=
  open Classical in
  fun x => if h : ∃ r, RegHolds st r x then some (R.reg (Classical.choose h)) else none

/-- **The composer's pin set after a step.** -/
noncomputable def pinNext (gc : Bool) (pin : Nat → Option (BitVec 64)) (st' : MState) (R' : Reads) :
    Nat → Option (BitVec 64) :=
  fun x => if gc then regPin st' R' x else (pin x).orElse fun _ => regPin st' R' x

/-- A register pin is forced: every coherent valuation gives the node the register's word. -/
theorem regPin_forced {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads} {a : Arena × MState}
    (sia : InArena a) {x : Nat} {w : BitVec 64} (h : regPin a.2 R x = some w) : Forced Zn R a x w := by
  classical
  unfold regPin at h
  split at h
  · rename_i hex
    cases h
    have hr := Classical.choose_spec hex
    exact ⟨sia.1.2.1 _ x hr, fun _ ρ _ hc => (hc.hm.regs _ x hr).symm⟩
  · cases h

/-- **`StepPrem.pins` for the composer's pin sets.** `gc` says whether the step is a collection. -/
theorem pins_pinNext {Zn' : BeamcProofs.CertCheck.Region.Zones} {R' : Reads}
    {pin : Nat → Option (BitVec 64)} {a' : Arena × MState} (sia : InArena a') {gc : Bool}
    {nogc : Prop} (hgc : gc = false → nogc) :
    ∀ x w, pinNext gc pin a'.2 R' x = some w →
      (nogc ∧ pin x = some w) ∨ Forced Zn' R' a' x w := by
  intro x w h
  unfold pinNext at h
  cases gc
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hp : pin x with
    | some v =>
      rw [hp] at h
      simp only [Option.orElse] at h
      exact .inl ⟨hgc rfl, h⟩
    | none =>
      rw [hp] at h
      simp only [Option.orElse] at h
      exact .inr (regPin_forced sia h)
  · simp only [↓reduceIte] at h
    exact .inr (regPin_forced sia h)

/-- **The call's operands are pinned at the call**: if the argument registers hold `a` and `b` and
neither was pinned before, the pin set after the step pins them to the argument registers' words
(when a node was already pinned, its old pin is that same word in every coherent valuation). -/
theorem pinNext_reg {pin : Nat → Option (BitVec 64)} {st' : MState} {R' : Reads} {gc : Bool}
    {r x : Nat} (hr : RegHolds st' r x) (hnone : gc = true ∨ pin x = none) :
    ∃ r', RegHolds st' r' x ∧ pinNext gc pin st' R' x = some (R'.reg r') := by
  classical
  have hex : ∃ r, RegHolds st' r x := ⟨r, hr⟩
  refine ⟨Classical.choose hex, Classical.choose_spec hex, ?_⟩
  unfold pinNext regPin
  rcases hnone with rfl | hp
  · simp only [↓reduceIte, dif_pos hex]
  · cases gc
    · simp only [Bool.false_eq_true, ↓reduceIte, hp, Option.orElse, dif_pos hex]
    · simp only [↓reduceIte, dif_pos hex]

end BeamcProofs.CertCheck.OperandPins
