import BeamcProofs.RouteB.BlockDefs

/-!
# Route B: both sides of a segment leave through the same side exit

A floating segment runs its rows in order and leaves through the exit of the first fallible
row whose failure predicate holds. The validator only compares the side exits `(fails, exit)`
of the two sides as same-exit runs (`ExitRunsRel`, Rust `same_exit_runs`): within a run the
rows may be permuted. That is enough: the first failing row of either side lies in the first
run containing a true predicate, and that run, hence its exit, is the same on both sides
(`firstExit_eq`). The failing rows themselves may differ.
-/

namespace BeamcProofs.RouteB

/-- The exit of the first side exit whose predicate `t` holds. -/
def firstExit (t : Nat → Bool) (xs : List (Nat × Nat)) : Option Nat :=
  (xs.find? fun p => t p.1).map Prod.snd

/-- The exit of the first run containing a predicate `t` makes true. -/
def firstRunExit (t : Nat → Bool) (runs : List (Nat × List Nat)) : Option Nat :=
  (runs.find? fun r => r.2.any t).map Prod.fst

/-- Splitting into same-exit runs does not change the first failing exit. -/
theorem firstExit_runs (t : Nat → Bool) :
    ∀ xs : List (Nat × Nat), firstExit t xs = firstRunExit t (exitRuns xs)
  | [] => rfl
  | (s, e) :: rest => by
    have ih := firstExit_runs t rest
    unfold firstExit firstRunExit at ih ⊢
    rcases h : exitRuns rest with _ | ⟨⟨e', ss⟩, runs⟩ <;> rw [h] at ih
    · have none : rest.find? (fun p => t p.1) = none := by simpa using ih
      cases hs : t s <;> simp [exitRuns, h, List.find?_cons, hs, none]
    · by_cases same : e = e'
      · subst same
        cases hs : t s <;> cases hss : ss.any t <;> simp_all [exitRuns, List.find?_cons]
      · cases hs : t s <;> cases hss : ss.any t <;> simp_all [exitRuns, List.find?_cons]

/-- Related run sequences have the same first failing run exit. -/
theorem firstRunExit_rel (t : Nat → Bool) {a b : List (Nat × List Nat)} (h : ExitRunsRel a b) :
    firstRunExit t a = firstRunExit t b := by
  unfold firstRunExit
  induction h with
  | nil => rfl
  | @cons x y xs ys hxy _ ih =>
    obtain ⟨exit, perm⟩ := hxy
    have any : x.2.any t = y.2.any t := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      exact ⟨fun ⟨c, hc, hc'⟩ => ⟨c, perm.mem_iff.mp hc, hc'⟩,
        fun ⟨c, hc, hc'⟩ => ⟨c, perm.mem_iff.mpr hc, hc'⟩⟩
    simp only [List.find?_cons, any]
    cases y.2.any t
    · exact ih
    · simp [exit]

/-- **Both sides of a segment leave through the same side exit**, whatever the truth values
of the failure predicates: the validator's run comparison is enough. -/
theorem firstExit_eq (t : Nat → Bool) {a b : List (Nat × Nat)}
    (h : ExitRunsRel (exitRuns a) (exitRuns b)) : firstExit t a = firstExit t b := by
  rw [firstExit_runs, firstExit_runs, firstRunExit_rel t h]

end BeamcProofs.RouteB
