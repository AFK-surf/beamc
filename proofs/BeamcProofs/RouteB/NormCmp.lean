import BeamcProofs.SsaSym.Denote
/-!
# Route B, N2: comparison polarity

`canon_cmps` rewrites `Ge` / `Ne` / `NeExact` whose only use is a `Branch` into
`Lt` / `Eq` / `EqExact` and swaps the branch arms; it never reorders operands. The normalizer
(`norm::canon_cmp`, planned for Front K's B1 Rust; today only `opt/fold.rs:1097` `canon_cmps` exists) does the same: it rewrites only polarity and keeps operand order. This file
states the two facts it relies on, in the spec:

* each negative comparison is the negation of its positive one (`ExtCmp.result_ge`,
  `result_ne`, `result_neExact`);
* a conditional branch on a condition reads the same as a branch with the arms swapped on the
  negated condition (`condBr_swap`).

The only operand-order fact used is the symmetry of raw `I64` equality (`evalOp_eq_i64_comm`);
`Term` equality is not reordered.
-/

namespace BeamcProofs.RouteB

open Spec FullMachine FullSsa
open BeamcProofs.SsaSym

/-! ## Polarity of the comparisons -/

theorem ExtCmp.result_ge (names : List String) (l r : FullVal) :
    ExtCmp.result names l r .ge = (ExtCmp.result names l r .lt).map (!·) := by
  simp only [ExtCmp.result, Comparison.test]
  cases l.compareTerm names r with
  | none => rfl
  | some o => cases o <;> rfl

theorem ExtCmp.result_ne (names : List String) (l r : FullVal) :
    ExtCmp.result names l r .ne = (ExtCmp.result names l r .eq).map (!·) := by
  simp only [ExtCmp.result, Comparison.test]
  cases l.compareTerm names r with
  | none => rfl
  | some o => cases o <;> rfl

theorem ExtCmp.result_neExact (names : List String) (l r : FullVal) :
    ExtCmp.result names l r .neExact = (ExtCmp.result names l r .eqExact).map (!·) := by
  simp [ExtCmp.result, Comparison.test]

/-! ## Swapping the arms of a conditional branch -/

/-- **Arm swap.** If `c'` reads the negation of `c`'s boolean (and neither reads a boolean
otherwise), `condBr c yes no` and `condBr c' no yes` take the same step. -/
theorem condBr_swap (runtime : Runtime World) (p : Program) (s : State World)
    (c c' : Operand) (yes no : Edge)
    (neg : ∀ v, c.read s.frame.regs = some (.bool v) ↔ c'.read s.frame.regs = some (.bool (!v))) :
    execTerm runtime p s (.condBr c yes no) = execTerm runtime p s (.condBr c' no yes) := by
  by_cases hb : ∃ v, c.read s.frame.regs = some (.bool v)
  · obtain ⟨v, hv⟩ := hb
    have hv' := (neg v).mp hv
    simp only [execTerm, hv, hv']
    cases v <;> rfl
  · have hn : ¬ ∃ w, c'.read s.frame.regs = some (.bool w) := by
      rintro ⟨w, hw⟩
      exact hb ⟨!w, (neg (!w)).mpr (by simpa using hw)⟩
    simp only [execTerm]
    split
    · next v hv => exact absurd ⟨v, hv⟩ hb
    · split
      · next w hw => exact absurd ⟨w, hw⟩ hn
      · rfl

/-! ## The one operand swap: raw `I64` equality -/

theorem evalOp_eq_i64_comm (a b : Int64) :
    evalOp 5 (.i64 a) (some (.i64 b)) = evalOp 5 (.i64 b) (some (.i64 a)) := by
  have : (a == b) = (b == a) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩
  simp [evalOp, opRow, pureEval, this]

end BeamcProofs.RouteB
