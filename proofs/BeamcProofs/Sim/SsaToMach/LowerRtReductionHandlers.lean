import BeamcProofs.Sim.SsaToMach.LowerRtReductionLinkExt

/-!
# Stripping reduction checks keeps the handler landings

`handlerAt` decodes a landing from the first row after every leading reduction check
(`afterReductionHeader`, a `dropWhile`). A strip policy that removes only reduction checks
therefore keeps `handlerAt` (`handlerAt_strip`): this discharges the premises
`handlersSource` / `handlersTarget` of `compactExt_eq_of_layout` for the reduction pass
(`handlerAt_strip_reductions`).
-/

namespace BeamcProofs.Sim.SsaToMach.LowerRtReductionLink

open Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open Opt.Extracted
open Opt.Extracted.CoreToFullSsa (handlerAt afterReductionHeader isReductionCheck)
open LowerRtPlacement (RuntimeCheck)

/-- Removing rows that are reduction checks commutes with skipping the leading ones. -/
theorem afterReductionHeader_filter {keep : ssa.SsaInstr → Bool}
    (onlyChecks : ∀ i, keep i = false → isReductionCheck i = true) (body : List ssa.SsaInstr) :
    afterReductionHeader (body.filter keep) = (afterReductionHeader body).filter keep := by
  unfold afterReductionHeader
  induction body with
  | nil => rfl
  | cons x rest ih =>
    by_cases check : isReductionCheck x = true
    · rw [List.dropWhile_cons_of_pos check]
      by_cases kept : keep x = true
      · rw [List.filter_cons_of_pos kept, List.dropWhile_cons_of_pos check, ih]
      · rw [List.filter_cons_of_neg kept, ih]
    · have kept : keep x = true := by
        cases h : keep x
        · exact absurd (onlyChecks x h) check
        · rfl
      rw [List.dropWhile_cons_of_neg check, List.filter_cons_of_pos kept,
        List.dropWhile_cons_of_neg check]

/-- The first row after the header is not a reduction check. -/
theorem afterReductionHeader_head {body rest : List ssa.SsaInstr} {x : ssa.SsaInstr}
    (h : afterReductionHeader body = x :: rest) : isReductionCheck x = false := by
  unfold afterReductionHeader at h
  induction body with
  | nil => cases h
  | cons y ys ih =>
    by_cases check : isReductionCheck y = true
    · rw [List.dropWhile_cons_of_pos check] at h
      exact ih h
    · rw [List.dropWhile_cons_of_neg check] at h
      cases h
      simpa using check

/-- Filtering keeps the decoded shape: the header-free rows are empty exactly when the filtered
ones are, and they start with the same row. -/
private theorem header_filter_shape {keep : ssa.SsaInstr → Bool}
    (onlyChecks : ∀ i, keep i = false → isReductionCheck i = true) (body : List ssa.SsaInstr) :
    (afterReductionHeader body = [] ∧ afterReductionHeader (body.filter keep) = []) ∨
      ∃ x rest rest', afterReductionHeader body = x :: rest ∧
        afterReductionHeader (body.filter keep) = x :: rest' := by
  rw [afterReductionHeader_filter onlyChecks]
  cases h : afterReductionHeader body with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons x rest =>
    have kept : keep x = true := by
      cases k : keep x
      · have := onlyChecks x k
        rw [afterReductionHeader_head h] at this
        cases this
      · rfl
    exact .inr ⟨x, rest, rest.filter keep, rfl, List.filter_cons_of_pos kept⟩

/-- A strip policy that removes only reduction checks keeps every handler landing. -/
theorem handlerAt_strip (policy : RowFilter)
    (onlyChecks : ∀ i, policy.keepInstruction i = false → isReductionCheck i = true)
    (g : ssa.SsaFunction) (e : ssa.BlockId) :
    handlerAt (strip policy g) e = handlerAt g e := by
  unfold handlerAt
  rw [strip_rows]
  simp only [List.getElem?_map]
  cases found : g.blocks.val[e.val]? with
  | none => rfl
  | some row =>
    have term : (stripBlock policy row).term = row.term := rfl
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, strip_instrs, term]
    rcases header_filter_shape onlyChecks row.instrs.val with
      ⟨empty, empty'⟩ | ⟨x, rest, rest', shape, shape'⟩
    · rw [empty, empty']
      cases row.term <;> try rfl
      all_goals
        rename_i dst _
        cases pad : g.blocks.val[dst.val]? with
        | none => simp only [pad, Option.map_none, Option.bind_none]
        | some landing =>
          simp only [pad, Option.map_some, Option.bind_some, strip_instrs]
          rcases header_filter_shape onlyChecks landing.instrs.val with
            ⟨padEmpty, padEmpty'⟩ | ⟨y, more, more', padShape, padShape'⟩
          · rw [padEmpty, padEmpty']
          · rw [padShape, padShape']
            cases y <;> try rfl
            all_goals
              rename_i _ op _ failure
              cases op <;> cases failure <;> rfl
    · rw [shape, shape']
      cases x <;> try rfl
      all_goals
        rename_i _ op _ failure
        cases op <;> cases failure <;> rfl

/-- The reduction pass's strip policy removes only reduction checks. -/
theorem reductions_only :
    ∀ i, (checkFilter .reductions).keepInstruction i = false → isReductionCheck i = true := by
  intro i h
  cases i <;> simp_all [checkFilter, RuntimeCheck.keepInstruction]

/-- The premises `handlersSource` / `handlersTarget` of `compactExt_eq_of_layout` for the
reduction pass. -/
theorem handlerAt_strip_reductions (g : ssa.SsaFunction) (e : ssa.BlockId) :
    handlerAt (strip (checkFilter .reductions) g) e = handlerAt g e :=
  handlerAt_strip _ reductions_only g e

end BeamcProofs.Sim.SsaToMach.LowerRtReductionLink
