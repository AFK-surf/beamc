module
public import Mathlib.Data.Nat.Basic

@[expose] public section

namespace BeamcProofs.Ssa

/-- Numeric event times and parent links for the numbered segments. -/
structure EulerLayout where
  numbered : Nat → Prop
  pre : Nat → Nat
  post : Nat → Nat
  parent : Nat → Nat
  entry_numbered : numbered 0
  entry_pre : pre 0 = 0
  opens_before_exit : ∀ v, numbered v → pre v < post v
  unique_open : ∀ a b, numbered a → numbered b → pre a = pre b → a = b
  unique_exit : ∀ a b, numbered a → numbered b → post a = post b → a = b
  distinct_events : ∀ a b, numbered a → numbered b → pre a ≠ post b

/-- Half-open in scan time. At `t` the event at `t` has yet to be processed. -/
def EulerLayout.Active (s : EulerLayout) (t v : Nat) : Prop :=
  s.numbered v ∧ s.pre v < t ∧ t ≤ s.post v

def EulerLayout.Encloses (s : EulerLayout) (a b : Nat) : Prop :=
  s.numbered a ∧ s.numbered b ∧ s.pre a < s.pre b ∧ s.post b < s.post a

/-- The event scanner has one active pointer. At a close, the valid parent interval
extends beyond the current event, so restoring the parent cannot leave the active tree. -/
inductive EulerStep (s : EulerLayout) (t : Nat) (top next : Option Nat) : Prop where
  | idle (h : ∀ v, s.numbered v → s.pre v ≠ t ∧ s.post v ≠ t) (hnext : next = top)
  | enter (v) (h : s.numbered v) (ht : s.pre v = t)
      (hparent : top = if v = 0 then none else some (s.parent v)) (hnext : next = some v)
  | leave (v) (h : s.numbered v) (ht : s.post v = t) (htop : top = some v)
      (hparent : v ≠ 0 → t < s.post (s.parent v))
      (hnext : next = if v = 0 then none else some (s.parent v))

structure EulerReplay (s : EulerLayout) (limit : Nat) where
  topAt : Nat → Option Nat
  empty : topAt 0 = none
  times : ∀ v, s.numbered v → s.post v < limit
  step : ∀ t, t < limit → EulerStep s t (topAt t) (topAt (t + 1))

def EulerLayout.Latest (s : EulerLayout) (t : Nat) (top : Option Nat) : Prop :=
  match top with
  | none => ∀ v, ¬ s.Active t v
  | some p => s.Active t p ∧ ∀ v, s.Active t v → s.pre v ≤ s.pre p

theorem EulerReplay.at_open {s : EulerLayout} {limit : Nat} (r : EulerReplay s limit)
    {v : Nat} (hv : s.numbered v) :
    r.topAt (s.pre v) = (if v = 0 then none else some (s.parent v)) := by
  have hvp := s.opens_before_exit v hv
  have hlim := r.times v hv
  cases r.step (s.pre v) (by omega) with
  | idle h _ => exact ((h v hv).1 rfl).elim
  | enter w hw htime hparent _ =>
    have he := s.unique_open w v hw hv htime
    subst w
    exact hparent
  | leave w hw htime _ _ _ => exact ((s.distinct_events v w hv hw) htime.symm).elim

theorem EulerReplay.at_exit {s : EulerLayout} {limit : Nat} (r : EulerReplay s limit)
    {v : Nat} (hv : s.numbered v) : r.topAt (s.post v) = some v := by
  cases r.step (s.post v) (r.times v hv) with
  | idle h _ => exact ((h v hv).2 rfl).elim
  | enter w hw htime _ _ => exact ((s.distinct_events w v hw hv) htime).elim
  | leave w hw htime htop _ _ =>
    have he := s.unique_exit w v hw hv htime
    subst w
    exact htop

theorem EulerReplay.latest {s : EulerLayout} {limit : Nat} (r : EulerReplay s limit)
    (t : Nat) (ht : t ≤ limit) : s.Latest t (r.topAt t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      rw [r.empty]
      intro v h
      exact (Nat.not_lt_zero _ h.2.1)
    | succ t =>
      have hbefore := ih t (by omega) (by omega)
      cases r.step t (by omega) with
      | idle hidle hnext =>
        rw [hnext]
        have heq (v : Nat) : s.Active (t + 1) v ↔ s.Active t v := by
          constructor <;> rintro ⟨hv, hp, hq⟩
          · have := (hidle v hv).1
            exact ⟨hv, by omega, by omega⟩
          · have := (hidle v hv).2
            exact ⟨hv, by omega, by omega⟩
        cases htop : r.topAt t with
        | none =>
          simp only [htop, EulerLayout.Latest] at hbefore
          exact fun v hv => hbefore v ((heq v).1 hv)
        | some p =>
          simp only [htop, EulerLayout.Latest] at hbefore
          exact ⟨(heq p).2 hbefore.1, fun v hv => hbefore.2 v ((heq v).1 hv)⟩
      | enter v hv he hparent hnext =>
        rw [hnext]
        have hproper := s.opens_before_exit v hv
        refine ⟨⟨hv, by omega, by omega⟩, fun w hw => ?_⟩
        have := hw.2.1
        omega
      | leave v hv he htop hparent hnext =>
        rw [htop] at hbefore
        have hb (w : Nat) (hw : s.Active (t + 1) w) : s.pre w < s.pre v := by
          have hne := s.distinct_events w v hw.1 hv
          have hwold : s.Active t w := ⟨hw.1, by have := hw.2.1; omega, by have := hw.2.2; omega⟩
          have hle := hbefore.2 w hwold
          have hc : s.pre w ≠ s.pre v := by
            intro hsame
            have := s.unique_open w v hw.1 hv hsame
            subst w
            have := hw.2.2
            omega
          omega
        by_cases hroot : v = 0
        · rw [hnext, ite_eq_left hroot]
          intro w hw
          have hlt := hb w hw
          rw [hroot, s.entry_pre] at hlt
          omega
        · rw [hnext, ite_eq_right hroot]
          have hproper := s.opens_before_exit v hv
          have hold := ih (s.pre v) (by omega) (by omega)
          rw [r.at_open hv, ite_eq_right hroot] at hold
          have hp := hold.1
          refine ⟨⟨hp.1, by have := hp.2.1; omega, by have := hparent hroot; omega⟩, ?_⟩
          intro w hw
          exact hold.2 w ⟨hw.1, hb w hw, by have := hw.2.2; omega⟩

theorem EulerReplay.parent_encloses {s : EulerLayout} {limit : Nat} (r : EulerReplay s limit)
    {v : Nat} (hv : s.numbered v) (hroot : v ≠ 0) : s.Encloses (s.parent v) v := by
  have hproper := s.opens_before_exit v hv
  have hlim := r.times v hv
  have hopen := r.latest (s.pre v) (by omega)
  rw [r.at_open hv, ite_eq_right hroot] at hopen
  have hp := hopen.1
  have hpost : s.post v < s.post (s.parent v) := by
    cases r.step (s.post v) hlim with
    | idle h _ => exact ((h v hv).2 rfl).elim
    | enter w hw ht _ _ => exact ((s.distinct_events w v hw hv) ht).elim
    | leave w hw ht _ hparent _ =>
      have he := s.unique_exit w v hw hv ht
      subst w
      exact hparent hroot
  exact ⟨hp.1, hv, hp.2.1, hpost⟩

/-- At an exit, an interval which starts inside the closing interval has also closed. -/
theorem EulerReplay.no_crossing {s : EulerLayout} {limit : Nat} (r : EulerReplay s limit)
    {a b : Nat} (ha : s.numbered a) (hb : s.numbered b) (hpre : s.pre a < s.pre b)
    (hinside : s.pre b < s.post a) : s.post b < s.post a := by
  have htop := r.latest (s.post a) (by have := r.times a ha; omega)
  rw [r.at_exit ha] at htop
  by_contra hn
  have hge := Nat.le_of_not_gt hn
  have := htop.2 b ⟨hb, hinside, hge⟩
  omega

/-- Strict enclosing intervals contain the immediate parent, possibly as its own boundary. -/
theorem EulerReplay.encloses_parent {s : EulerLayout} {limit : Nat} (r : EulerReplay s limit)
    {a v : Nat} (h : s.Encloses a v) :
    v ≠ 0 ∧ (a = s.parent v ∨ s.Encloses a (s.parent v)) := by
  obtain ⟨ha, hv, hpre, hpost⟩ := h
  have hroot : v ≠ 0 := by
    intro he
    rw [he, s.entry_pre] at hpre
    omega
  refine ⟨hroot, ?_⟩
  have hproper := s.opens_before_exit v hv
  have hlim := r.times v hv
  have htop := r.latest (s.pre v) (by omega)
  rw [r.at_open hv, ite_eq_right hroot] at htop
  have hp := htop.1
  have hle := htop.2 a ⟨ha, hpre, by omega⟩
  by_cases heq : s.pre a = s.pre (s.parent v)
  · exact Or.inl (s.unique_open a _ ha hp.1 heq)
  · have hlt : s.pre a < s.pre (s.parent v) := by omega
    exact Or.inr ⟨ha, hp.1, hlt, r.no_crossing ha hp.1 hlt (by have := hp.2.1; omega)⟩

end BeamcProofs.Ssa
