import BeamcProofs.RouteB.CutRow

/-!
# Cut checker: decisions of the source walk (LV ②)

The checker justifies every decision of the source walk (a branch condition, a fallible row's
outcome, a switch arm) by a constant, by a target literal, or by a contract fact
(`Decision::FromTgt` / `Const` / `FromFact`). A target literal is true on the run being
simulated: the target took that decision. A `FromTgt` justification compares *normalized* nodes;
normalization keeps the value of every node that has one and may define more
(`normalize_sound`, P1's G3), so a source condition that has a value on the run (its row runs, its
operands are defined: ①) has the target literal's value.

The lemmas take normalization as a parameter `norm` with its soundness as a premise, so they do
not depend on the rule set.
-/

namespace BeamcProofs.RouteB.Cut

open BeamcProofs.SsaSym
open BeamcProofs.Spec FullMachine

/-- Normalization keeps every defined value (G3 `normalize_sound`, P1 r1 A1). -/
def NormSound (ar : Arena) (E : Env) (norm : Nat → Nat) : Prop :=
  ∀ n v, denote ar E n = some v → denote ar E (norm n) = some v

/-- **`FromTgt` on a condition**: a source condition with a value, normalized to the same node as a
true target literal, has the literal's value. -/
theorem fromTgt_value {ar : Arena} {E : Env} {norm : Nat → Nat} (sound : NormSound ar E norm)
    {src tgt : Nat} {v : FullVal} (lit : denote ar E tgt = some v)
    (defined : (denote ar E src).isSome) (same : norm src = norm tgt) :
    denote ar E src = some v := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp defined
  have a := sound src w hw
  have b := sound tgt v lit
  rw [same, b] at a
  cases a
  exact hw

/-- Failure predicates normalize the same way (`Fails` nodes). -/
def FailsNormSound (ar : Arena) (E : Env) (norm : Nat → Nat) : Prop :=
  ∀ n b, denoteFails ar E n = some b → denoteFails ar E (norm n) = some b

/-- **`FromTgt` on a fallible outcome**: a source failure predicate with a value, normalized to
the same node as a target outcome literal, has the target's outcome. -/
theorem fromTgt_fails {ar : Arena} {E : Env} {norm : Nat → Nat} (sound : FailsNormSound ar E norm)
    {src tgt : Nat} {b : Bool} (lit : denoteFails ar E tgt = some b)
    (defined : (denoteFails ar E src).isSome) (same : norm src = norm tgt) :
    denoteFails ar E src = some b := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp defined
  have x := sound src w hw
  have y := sound tgt b lit
  rw [same, y] at x
  cases x
  exact hw

/-- **`FromTgt` with `negated`**: the complementary comparison of the same operands has the
opposite truth value (G3 rule `cmp_negate`, taken as the premise `negate`). -/
theorem fromTgt_negated {ar : Arena} {E : Env} {norm : Nat → Nat} (sound : NormSound ar E norm)
    {src tgt tgt' : Nat} {c : Bool} (lit : denote ar E tgt = some (.bool c))
    (negate : ∀ x, denote ar E tgt = some (.bool x) → denote ar E tgt' = some (.bool !x))
    (defined : (denote ar E src).isSome) (same : norm src = norm tgt') :
    denote ar E src = some (.bool !c) :=
  fromTgt_value sound (negate c lit) defined same

/-- **`Const`**: a condition node that is a Boolean constant denotes it. -/
theorem const_value {ar : Arena} {E : Env} {n : Nat} {c : Bool}
    (node : ar[n]? = some (.boolC c)) : denote ar E n = some (.bool c) := by
  simp [denote, node]

end BeamcProofs.RouteB.Cut
