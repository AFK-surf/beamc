/-
Walking a quiet block one instruction at a time (block B4 of the F0 native hop).

The local-op lemmas (`MachEvLocal`) give, for one Mach op, a quiet run `Star I x [] x'` of the
native code from the block's start to its end. The first hop's ranked simulation is stated per
native instruction, so the states inside the block have to be related too. On a deterministic ISA
the run is the only one: a state on it with `n + 1` silent steps left takes its next step to a
state with `n` left (`SilentN.next`). That `n` is the rank while `MachEv` stays put.
-/
import BeamcProofs.Spec.MachSpec

namespace BeamcProofs.Sim

open BeamcProofs.Spec.Mach

/-- `n` silent steps from `s` to `t`. -/
inductive SilentN (L : LTS) : Nat → L.St → L.St → Prop where
  | zero (s : L.St) : SilentN L 0 s s
  | succ {n : Nat} {s s' t : L.St} : L.step s none s' → SilentN L n s' t → SilentN L (n + 1) s t

namespace SilentN

variable {L : LTS}

/-- A quiet run is a counted silent run. -/
theorem of_star {s t : L.St} {tr : List Obs} (run : Star L s tr t) (quiet : tr = []) :
    ∃ n, SilentN L n s t := by
  induction run with
  | refl u => exact ⟨0, .zero u⟩
  | @step u u' v e tr' first _ ih =>
    cases e with
    | none =>
      obtain ⟨n, rest⟩ := ih (by simpa using quiet)
      exact ⟨n + 1, .succ first rest⟩
    | some _ => simp at quiet

/-- A counted silent run is a quiet run. -/
theorem star {n : Nat} {s t : L.St} (run : SilentN L n s t) : Star L s [] t := by
  induction run with
  | zero u => exact .refl u
  | succ first _ ih => simpa using Star.step first ih

/-- From a state with `n + 1` silent steps left, where the ISA steps deterministically, any step
reaches the run's next state, `n` steps from the end. -/
theorem next {n : Nat} {s t s' : L.St} {e : Option Obs}
    (det : ∀ e₁ e₂ u₁ u₂, L.step s e₁ u₁ → L.step s e₂ u₂ → u₁ = u₂)
    (run : SilentN L (n + 1) s t) (taken : L.step s e s') : SilentN L n s' t := by
  cases run with
  | @succ _ _ mid _ first rest =>
    have same : mid = s' := det _ _ _ _ first taken
    exact same ▸ rest

/-- A run of length zero ends where it starts. -/
theorem eq_of_zero {s t : L.St} (run : SilentN L 0 s t) : s = t := by
  cases run
  rfl

/-- The last step of a run of `n + 1` silent steps. -/
theorem split_last {n : Nat} {s t : L.St} (run : SilentN L (n + 1) s t) :
    ∃ u, SilentN L n s u ∧ L.step u none t := by
  induction n generalizing s with
  | zero =>
    cases run with
    | @succ _ _ mid _ first rest => exact ⟨s, .zero s, (eq_of_zero rest) ▸ first⟩
  | succ k ih =>
    cases run with
    | @succ _ _ mid _ first rest =>
      obtain ⟨u, init, last⟩ := ih rest
      exact ⟨u, .succ first init, last⟩

/-- One more silent step at the end. -/
theorem snoc {n : Nat} {s u t : L.St} (run : SilentN L n s u) (last : L.step u none t) :
    SilentN L (n + 1) s t := by
  induction run with
  | zero v => exact .succ last (.zero t)
  | succ first _ ih => exact .succ first (ih last)

end SilentN

end BeamcProofs.Sim
