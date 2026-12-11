/-
R10 witness on the F0 run (`F0-RUN-TRACE`, `Top/F0/RunData.lean`) for the field `literalsTotal` of
`OpenObligations` (`DECODE-LIT-TOTAL`, F0 closure table row 3'): every literal of every decoded
module converts to a value. `f0`'s literal table is empty, so `literalValues` returns `[]` for it
under every linkage.

This is an instance: the row stays open until its `∀ program of the fragment` lemma exists (E1).
-/
import BeamcProofs.Top.F0.RunData

namespace BeamcProofs.Top.F0.LiteralsWitness

open BeamcProofs.Top BeamcProofs.Top.F0.RunData

/-- The run's decoded modules are `f0` alone, and its literal table is empty. -/
theorem stF0_literals : ∀ m ∈ stF0.beam.modules.val, m.literals.val = [] := by
  intro m hm
  rw [stF0_program] at hm
  simp only [stF0, List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  rfl

/-- **`literalsTotal` on the F0 run** (`F0/closure.md` row 3'): the field holds for `st := stF0`
under every linkage, in particular `model.link := f0Link`. -/
theorem f0_literalsTotal (link : Frontend.Linkage) : ∀ m ∈ stF0.beam.modules.val, ∀ values,
    Frontend.literalValues link m.literals.val = Aeneas.Std.Result.ok values →
      ∀ v ∈ values, v.isSome := by
  intro m hm values hvalues v hv
  rw [stF0_literals m hm] at hvalues
  simp only [Frontend.literalValues] at hvalues
  cases Aeneas.Std.Result.ok_injective hvalues
  simp at hv

end BeamcProofs.Top.F0.LiteralsWitness
