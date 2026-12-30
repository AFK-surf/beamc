/-
The source facts of F0 row 4 that `LIFT-HOP` on the F0 run (`Top/F0/LiftHop.lean`) takes, kept
apart from the hop so that row 4 (E1, `Top/F0/SourceWitness.lean`) can state its result as
`F0RunSource f0Link` without importing the hop: the shape of `f0.beam`'s projection (`F0Shape`),
its exports naming the three functions and only those, and `erlang:get_module_info/1,2` as
builtins. `f0Source_facts` is the witness on the reference projection `f0Source` (R10).
-/
import BeamcProofs.Top.F0SafeWitness
import BeamcProofs.Sim.BeamToSsa.LiftSourceNames
import BeamcCore.Lift.Funs

namespace BeamcProofs.Top.F0.SourceFacts

open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftGuard (SourceProgram)
open BeamcProofs.Top.F0.RunData (stF0)
open BeamcProofs.Top.F0Safe (F0Shape f0Source f0Source_exports f0Source_shape)

/-- What the hop needs of the source: the shape of `f0.beam`'s projection (`F0Shape`, as for
row 25), its exports naming the three functions, and `erlang:get_module_info/1,2` as builtins
(`linkExternal f0Link` has exactly these two arities). F0 row 4 (E1) gives them for the run's
source (`F0RunSource`); `f0Source_facts` gives them for the reference projection `f0Source`. -/
structure F0SourceFacts (src : SourceProgram) : Prop where
  shape : F0Shape src 31 25 34
  exportsAgree : ∀ n a pc, src.tables.exports 31 n a = .function pc →
    (pc = 3 ∧ n = 32) ∨ (pc = 9 ∧ n = 33) ∨ (pc = 15 ∧ n = 33)
  builtin1 : src.tables.exports 25 34 1 = .builtin
  builtin2 : src.tables.exports 25 34 2 = .builtin

/-- **F0 row 4 in the quantifiers of the `liftHop` field**: the source of every projection of
the run's plan has the F0 source facts. This is the instance premise the F0 headline counts
(owner E1); row 4 discharges it for `link := f0Link`. -/
def F0RunSource (link : Frontend.Linkage) : Prop :=
  ∀ plan raw names, BeamcCore.Lift.ssa.program.lift_prepare stF0.beam = Aeneas.Std.Result.ok (.Ok plan) →
    LiftSourceNames.projectModules link plan (moduleLiterals link stF0.beam.modules.val) =
      some (raw, names) →
    F0SourceFacts (LiftSourceNames.canonicalModules names raw)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
/-- The reference projection `f0Source` has the F0 source facts, for every closure renaming: so
row 4 is left with identifying the run's `raw` with `f0Source`. -/
theorem f0Source_facts (names : LiftSourceNames.ModuleNames) :
    F0SourceFacts (LiftSourceNames.canonicalModules names f0Source) where
  shape := f0Source_shape.canonical names
  exportsAgree := by
    intro n a pc h
    rw [LiftSourceNames.canonical_exports, f0Source_exports] at h
    simp only [↓reduceIte] at h
    by_cases e1 : (33, 1) = (n, a)
    · simp [e1] at h; cases e1; simp_all
    by_cases e2 : (33, 0) = (n, a)
    · simp [e1, e2] at h; cases e2; simp_all
    by_cases e3 : (32, 0) = (n, a)
    · simp [e1, e2, e3] at h; cases e3; simp_all
    simp [e1, e2, e3] at h
    split at h <;> cases h
  builtin1 := by rw [LiftSourceNames.canonical_exports, f0Source_exports]; rfl
  builtin2 := by rw [LiftSourceNames.canonical_exports, f0Source_exports]; rfl

end BeamcProofs.Top.F0.SourceFacts
