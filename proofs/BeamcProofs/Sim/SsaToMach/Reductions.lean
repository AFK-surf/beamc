/- Exact quiet-step accounting and a reduction contract for machine executions. -/
import BeamcProofs.Sim.SsaToMach.Machine
import Mathlib.Data.Nat.Pairing

namespace BeamcProofs.Sim.SsaToMach

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (RedsMachine RedsContract Obs)

def Control.cost? {α : Type} : Control α → Option Nat
  | .run (.charge k) => some k
  | _ => none

def chargeAt (p : Program) (pt : Point) : Option Nat := (p.code pt).bind Control.cost?

def resultCost {α : Type} : Except Nat (Action α) → Nat
  | .error cost => cost
  | .ok _ => 0

@[simp] theorem cost_map {α β : Type} (c : Control α) (l : α → β) :
    (c.map l).cost? = c.cost? := by
  cases c with
  | run pk => cases pk <;> rfl
  | branch c t e => cases t; cases e; rfl
  | switch c cs e => cases e; rfl
  | jump => rfl

theorem eval_cost {α : Type} (c : Control α) (m : Bank α) :
    resultCost (eval m c) = c.cost?.getD 0 := by
  cases c with
  | run pk => cases pk <;> rfl
  | branch | switch | jump => rfl

private theorem jump_shape {p : Program} {s s' : State} {b vs localStep tag ev}
    (h : jump p s b vs localStep = .next tag ev s') :
    tag = localStep ∧ ev = none ∧ s'.point = ⟨s.point.func, b, 0⟩ ∧ s'.redsLeft = s.redsLeft := by
  unfold jump at h
  split at h
  · cases h
  · cases h
    exact ⟨rfl, rfl, rfl, rfl⟩

private theorem enter_shape {p : Program} {s s' : State} {f vs resume tag ev}
    (h : enter p s f vs resume = .next tag ev s') : tag = false ∧ ev = none ∧ s'.redsLeft = s.redsLeft := by
  unfold enter at h
  split at h
  · cases h
  · cases h
    exact ⟨rfl, rfl, rfl⟩

private theorem leave_shape {s s' : State} {vs tag ev}
    (h : leave s vs = .next tag ev s') : tag = false ∧ ev = none ∧ s'.redsLeft = s.redsLeft := by
  unfold leave at h
  split at h
  · split at h <;> cases h
  · split at h
    · cases h
    · cases h
      exact ⟨rfl, rfl, rfl⟩

private theorem unwind_shape {p : Program} {reds : Nat} {cls : ExcClass} {v : Val}
    {fs : List Frame} {s' : State} {tag ev}
    (h : unwind p reds cls v fs = .next tag ev s') : tag = false ∧ ev = none ∧ s'.redsLeft = reds := by
  induction fs with
  | nil => cases h
  | cons f fs ih =>
    simp only [unwind] at h
    cases he : f.exc with
    | none => exact ih (by simpa only [he] using h)
    | some b =>
      have hj := jump_shape (by simpa only [he] using h :
        jump p ⟨f.resume, f.bank, fs, reds⟩ b [.atom cls.code, v] false = .next tag ev s')
      exact ⟨hj.1, hj.2.1, hj.2.2.2⟩

theorem execute_quiet {p : Program} {s s' : State} {e : Except Nat (Action Mach.Loc)} {tag}
    (h : execute p s e = .next tag none s') : s'.redsLeft = s.redsLeft - resultCost e := by
  cases e with
  | error cost =>
    simp only [execute] at h
    split at h <;> cases h
    rfl
  | ok action =>
    cases action with
    | write ds vs =>
      simp only [execute] at h
      split at h <;> cases h
      rfl
    | jump b vs => exact (jump_shape h).2.2.2
    | call f vs r => exact (enter_shape h).2.2
    | ret vs => exact (leave_shape h).2.2
    | raise cls v => exact (unwind_shape h).2.2
    | stuck => cases h

theorem step_quiet {p : Program} {s s' : State} {tag}
    (h : stepMach p s = .next tag none s') :
    s'.redsLeft = s.redsLeft - (chargeAt p s.point).getD 0 := by
  cases hc : p.code s.point with
  | none => simp [stepMach, hc] at h
  | some c =>
    have hh : execute p s (eval s.bank c) = .next tag none s' := by simpa [stepMach, hc] using h
    simpa [eval_cost, chargeAt, hc] using execute_quiet hh

/-- A local step either advances the current group or transfers to a block of the same function. -/
theorem execute_local {p : Program} {s s' : State} {e : Except Nat (Action Mach.Loc)} {ev}
    (h : execute p s e = .next true ev s') :
    (s'.point = s.point.next ∧ (∃ k, e = .error k) ∨
      s'.point = s.point.next ∧ (∃ ds vs, e = .ok (.write ds vs))) ∨
      ∃ b vs, e = .ok (.jump b vs) ∧ s'.point = ⟨s.point.func, b, 0⟩ := by
  cases e with
  | error k =>
    simp only [execute] at h
    split at h <;> cases h <;> exact Or.inl (Or.inl ⟨rfl, k, rfl⟩)
  | ok action =>
    cases action with
    | write ds vs =>
      simp only [execute] at h
      split at h
      · cases h
      · cases h
        exact Or.inl (Or.inr ⟨rfl, ds, vs, rfl⟩)
    | jump b vs => exact Or.inr ⟨b, vs, rfl, (jump_shape h).2.2.1⟩
    | call f vs r => cases (enter_shape h).1
    | ret vs => cases (leave_shape h).1
    | raise cls v => cases (unwind_shape h).1
    | stuck => cases h

def Point.encode (pt : Point) : Nat := Nat.pair pt.func (Nat.pair pt.block pt.ip)

def Point.decode (n : Nat) : Point := ⟨n.unpair.1, n.unpair.2.unpair.1, n.unpair.2.unpair.2⟩

@[simp] theorem Point.decode_encode (pt : Point) : Point.decode pt.encode = pt := by
  cases pt
  simp [Point.encode, Point.decode, Nat.unpair_pair]

/-- The step relation can be restricted to a scope, for example the intraprocedural
part of the machine LTS. The graph records the possible program-point transfers. -/
def scopedStep (p : Program) (scope : State → Bool → State → Prop) (s : State)
    (e : Option Obs) (s' : State) : Prop :=
  ∃ tag ev, stepMach p s = .next tag ev s' ∧ e = toObs ev ∧ scope s tag s'

def redsView (p : Program) (index : Point → Nat) (point : Nat → Point)
    (scope : State → Bool → State → Prop) : RedsMachine where
  St := State
  step := scopedStep p scope
  pc := fun s => index s.point
  reds := State.redsLeft
  edge := fun u v => ∃ s e s', scopedStep p scope s e s' ∧ index s.point = u ∧ index s'.point = v
  isRedsNode := fun u => 0 < (chargeAt p (point u)).getD 0

theorem redsView_contract (p : Program) (index : Point → Nat) (point : Nat → Point)
    (scope : State → Bool → State → Prop)
    (hinv : ∀ s tag s', scope s tag s' → point (index s.point) = s.point) :
    RedsContract (redsView p index point scope) := by
  refine ⟨fun s e s' h => ⟨s, e, s', h, rfl, rfl⟩, ?_, ?_⟩
  · rintro s s' ⟨tag, ev, hs, he, hc⟩ hr
    have he' : ev = none := by cases ev <;> simp [toObs] at he ⊢
    subst ev
    have hred := step_quiet hs
    change 0 < (chargeAt p (point (index s.point))).getD 0 at hr
    rw [hinv s tag s' hc] at hr
    change s'.redsLeft < s.redsLeft
    -- A quiet positive charge must have enough reductions remaining to execute.
    have hbudget : (chargeAt p s.point).getD 0 ≤ s.redsLeft := by
      cases hp : p.code s.point with
      | none => simp [chargeAt, hp]
      | some c =>
        have hg : execute p s (eval s.bank c) = .next tag none s' := by simpa [stepMach, hp] using hs
        rw [show (chargeAt p s.point).getD 0 = resultCost (eval s.bank c) by simp [chargeAt, hp, eval_cost]]
        cases hev : eval s.bank c with
        | ok a => exact Nat.zero_le _
        | error k =>
          rw [hev] at hg
          simp only [execute] at hg
          split at hg
          · cases hg
          · simp only [resultCost]; omega
    omega
  · rintro s s' ⟨tag, ev, hs, he, hc⟩ hr
    have he' : ev = none := by cases ev <;> simp [toObs] at he ⊢
    subst ev
    have hred := step_quiet hs
    change ¬ 0 < (chargeAt p (point (index s.point))).getD 0 at hr
    rw [hinv s tag s' hc] at hr
    change s'.redsLeft = s.redsLeft
    omega

def redsMachine (p : Program) : RedsMachine :=
  redsView p Point.encode Point.decode (fun _ _ _ => True)

theorem mach_redsContract (p : Program) : RedsContract (redsMachine p) :=
  redsView_contract p _ _ _ (fun s _ _ _ => s.point.decode_encode)

theorem redsMachine_step (p : Program) (s : State) (e : Option Obs) (s' : State) :
    (redsMachine p).step s e s' ↔ (machLTS p).step s e s' := by
  simp [redsMachine, redsView, scopedStep, machLTS]

end BeamcProofs.Sim.SsaToMach
