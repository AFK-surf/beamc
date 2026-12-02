import BeamcProofs.Opt.FullPassSound.Fold.EdgeFacts

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Spec
open FactsProofs (gamma)

/-- The separate interval calculation occurring in each generated Lt arm. -/
def orderedEdgeInterval (strict : Bool) (a b c d : I64) : Result (I64 × I64 × I64 × I64) :=
  if strict then
    Std.bind (d - 1#i64) (fun before =>
      Std.bind (if b < before then ok b else ok before) (fun hi =>
        Std.bind (a + 1#i64) (fun after =>
          Std.bind (if c > after then ok c else ok after) (fun lo =>
            ok (a, hi, lo, d)))))
  else
    Std.bind (if a > c then ok a else ok c) (fun lo =>
      Std.bind (if d < b then ok d else ok b) (fun hi =>
        ok (lo, b, c, hi)))

private theorem successor_value {x y : I64} (run : x + 1#i64 = ok y) : y.val = x.val + 1 := by
  have spec := IScalar.add_equiv x 1#i64
  rw [run] at spec
  simp only [Result.match.ok] at spec
  scalar_tac

private theorem predecessor_value {x y : I64} (run : x - 1#i64 = ok y) : y.val = x.val - 1 := by
  have spec := IScalar.sub_equiv x 1#i64
  rw [run] at spec
  simp only [Result.match.ok] at spec
  scalar_tac

/-- For either comparison arm the exact tightened intervals contain the
runtime operands which actually satisfy that relation. -/
theorem orderedEdgeInterval_sound {strict : Bool} {a b c d na nb nc nd : I64}
    {x y : Int} (left : a.val ≤ x ∧ x ≤ b.val) (right : c.val ≤ y ∧ y ≤ d.val)
    (relation : if strict then x < y else y ≤ x)
    (run : orderedEdgeInterval strict a b c d = ok (na, nb, nc, nd)) :
    (na.val ≤ x ∧ x ≤ nb.val) ∧ (nc.val ≤ y ∧ y ≤ nd.val) := by
  unfold orderedEdgeInterval at run
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte] at relation run
    rw [bind_eq_ok] at run
    obtain ⟨lo, lower, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨hi, upper, run⟩ := run
    cases Result.ok_injective run
    refine ⟨⟨?_, left.2⟩, ⟨right.1, ?_⟩⟩
    · split at lower
      · cases Result.ok_injective lower
        exact left.1
      · cases Result.ok_injective lower
        omega
    · split at upper
      · cases Result.ok_injective upper
        exact right.2
      · cases Result.ok_injective upper
        omega
  · simp only [ite_true] at relation run
    rw [bind_eq_ok] at run
    obtain ⟨previous, pred, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨hi, upper, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨next, succ, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨lo, lower, run⟩ := run
    have beforeVal := predecessor_value pred
    have afterVal := successor_value succ
    cases Result.ok_injective run
    refine ⟨⟨left.1, ?_⟩, ⟨?_, right.2⟩⟩
    · split at upper
      · cases Result.ok_injective upper
        exact left.2
      · cases Result.ok_injective upper
        omega
    · split at lower
      · cases Result.ok_injective lower
        exact right.1
      · cases Result.ok_injective lower
        omega

end BeamcProofs.Opt.FullPassSound.Fold
