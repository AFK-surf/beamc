/- Finite byte execution with explicit function exits and scheduler edges. -/
import BeamcProofs.Spec.MachSpec

namespace BeamcProofs.Sim.EndToEnd

open Spec (Outcome)
open Spec.Mach (Obs LTS Star)

/-- Marks report the scheduler transfer on a decoded transition from one byte
address to another. The exit convention is a function of architectural state. -/
structure Convention (I : LTS) where
  pc : I.St → Nat
  result : I.St → Option Outcome
  mark : Nat → Nat → Option Obs

def observed (I : LTS) (k : Convention I) : LTS where
  St := I.St
  step s event t :=
    k.result s = none ∧ I.step s none t ∧ event = k.mark (k.pc s) (k.pc t)
  final s o := k.result s = some o

/-- Stop at the specified return address and interpret register zero as a signed
integer. Non-return addresses are executable. -/
def integerReturn {I : LTS} (pc : I.St → Nat) (value : I.St → BitVec 64)
    (exit : Nat) (mark : Nat → Nat → Option Obs) : Convention I :=
  ⟨pc, fun s => if pc s = exit then some (.val (.int (value s).toInt)) else none, mark⟩

/-- Raw bytes for a run, annotated by their byte-address edges. -/
inductive BytePath (I : LTS) (k : Convention I) :
    I.St → List Obs → I.St → Prop where
  | nil (s) : BytePath I k s [] s
  | cons {s t u tr} : k.result s = none → I.step s none t →
    BytePath I k t tr u →
    BytePath I k s ((k.mark (k.pc s) (k.pc t)).toList ++ tr) u

theorem BytePath.observed {I k s tr t} (h : BytePath I k s tr t) :
    Star (observed I k) s tr t := by
  induction h with
  | nil => exact .refl _
  | cons hrun hstep _ ih => exact .step ⟨hrun, hstep, rfl⟩ ih

theorem observed_raw {I k s tr t} (h : Star (observed I k) s tr t) :
    Star I s [] t := by
  induction h with
  | refl => exact .refl _
  | step hstep _ ih =>
    exact Star.step (e := none) hstep.2.1 ih

/-- A previously proved raw run is also a silent observed run when its edges
remain in an executable region and carry no scheduler mark. -/
theorem raw_in_region {I k s t} {good : I.St → Prop}
    (h : Star I s [] t) (hs : good s)
    (hedge : ∀ a b, good a → I.step a none b →
      k.result a = none ∧ k.mark (k.pc a) (k.pc b) = none ∧ good b) :
    BytePath I k s [] t := by
  have lift : ∀ {a u tr}, Star I a tr u → tr = [] → good a → BytePath I k a [] u := by
    intro a u tr hr
    induction hr with
    | refl => exact fun _ _ => .nil _
    | @step a b u ev events hstep _ ih =>
      intro ht ha
      have hp := List.append_eq_nil_iff.mp ht
      cases ev with
      | some ev => simp at hp
      | none =>
        obtain ⟨hr, hm, hb⟩ := hedge a b ha hstep
        simpa only [hm, Option.toList_none, List.nil_append] using BytePath.cons hr hstep (ih hp.2 hb)
  exact lift h rfl hs

def yieldMark (edges : Nat → Nat → Bool) (src dst : Nat) : Option Obs :=
  if edges src dst then some .yield else none

/-- For a decoded debit/conditional branch pair, record exactly the branch into
the slow path. Execution after that edge must be silent up to the resume point. -/
theorem debit_branch_resume {I k s mid slow t} (ha : I.step s none mid)
    (hb : I.step mid none slow) (hs : k.result s = none) (hm : k.result mid = none)
    (hq : k.mark (k.pc s) (k.pc mid) = none)
    (hy : k.mark (k.pc mid) (k.pc slow) = some .yield)
    (resume : BytePath I k slow [] t) : BytePath I k s [.yield] t := by
  have hb' := BytePath.cons hm hb resume
  rw [hy] at hb'
  have ha' := BytePath.cons hs ha hb'
  simpa only [hq, Option.toList_none, Option.toList_some, List.nil_append, List.append_nil] using ha'

end BeamcProofs.Sim.EndToEnd
