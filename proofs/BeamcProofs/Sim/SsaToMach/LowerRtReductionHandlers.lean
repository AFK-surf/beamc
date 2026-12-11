import BeamcProofs.Sim.SsaToMach.LowerRtReductionLinkExt
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtShape

/-!
# Stripping runtime checks keeps the handler landings

`handlerAt` decodes a landing from the first row after every leading runtime check
(`afterReductionHeader`, a `dropWhile` over `RedsCheck` and `HeapCheck`). A strip policy that
removes only runtime checks therefore keeps `handlerAt` (`handlerAt_strip`): this discharges the
premises `handlersSource` / `handlersTarget` of `compactExt_eq_of_layout` for the reduction pass
(`handlerAt_strip_reductions`) and the heap pass (`handlerAt_strip_heap`).

Stripping rows keeps the shape of a function and its rows up to checks
(`strip_sameShape`, `strip_rowsUpToChecks`), so a function that translates still
translates once its reduction or heap checks are removed (`functionExt_strip_reductions`,
`functionExt_strip_heap`): the instances of `SameShape.functionExt_some` for the two passes.
-/

namespace BeamcProofs.Sim.SsaToMach.LowerRtReductionLink

open Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open Opt.Extracted
open Opt.Extracted.CoreToFullSsa (handlerAt afterReductionHeader isRuntimeCheck functionExt
  SameShape RowsUpToChecks isWait functionExt_waits)
open LowerRtPlacement (RuntimeCheck)

/-- Removing rows that are runtime checks commutes with skipping the leading ones. -/
theorem afterReductionHeader_filter {keep : ssa.SsaInstr → Bool}
    (onlyChecks : ∀ i, keep i = false → isRuntimeCheck i = true) (body : List ssa.SsaInstr) :
    afterReductionHeader (body.filter keep) = (afterReductionHeader body).filter keep := by
  unfold afterReductionHeader
  induction body with
  | nil => rfl
  | cons x rest ih =>
    by_cases check : isRuntimeCheck x = true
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

/-- The first row after the header is not a runtime check. -/
theorem afterReductionHeader_head {body rest : List ssa.SsaInstr} {x : ssa.SsaInstr}
    (h : afterReductionHeader body = x :: rest) : isRuntimeCheck x = false := by
  unfold afterReductionHeader at h
  induction body with
  | nil => cases h
  | cons y ys ih =>
    by_cases check : isRuntimeCheck y = true
    · rw [List.dropWhile_cons_of_pos check] at h
      exact ih h
    · rw [List.dropWhile_cons_of_neg check] at h
      cases h
      simpa using check

/-- Filtering keeps the decoded shape: the header-free rows are empty exactly when the filtered
ones are, and they start with the same row. -/
private theorem header_filter_shape {keep : ssa.SsaInstr → Bool}
    (onlyChecks : ∀ i, keep i = false → isRuntimeCheck i = true) (body : List ssa.SsaInstr) :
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

/-- A strip policy that removes only runtime checks keeps every handler landing. -/
theorem handlerAt_strip (policy : RowFilter)
    (onlyChecks : ∀ i, policy.keepInstruction i = false → isRuntimeCheck i = true)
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

/-- Each check pass's strip policy removes only runtime checks. -/
theorem checks_only (check : RuntimeCheck) :
    ∀ i, (checkFilter check).keepInstruction i = false → isRuntimeCheck i = true := by
  intro i h
  cases check <;> cases i <;> simp_all [checkFilter, RuntimeCheck.keepInstruction]

/-- The reduction pass's strip policy removes only reduction checks, which are runtime checks. -/
theorem reductions_only :
    ∀ i, (checkFilter .reductions).keepInstruction i = false → isRuntimeCheck i = true :=
  checks_only .reductions

/-- The premises `handlersSource` / `handlersTarget` of `compactExt_eq_of_layout`, for either
check pass. -/
theorem handlerAt_strip_check (check : RuntimeCheck) (g : ssa.SsaFunction) (e : ssa.BlockId) :
    handlerAt (strip (checkFilter check) g) e = handlerAt g e :=
  handlerAt_strip _ (checks_only check) g e

/-- The premises `handlersSource` / `handlersTarget` of `compactExt_eq_of_layout` for the
reduction pass. -/
theorem handlerAt_strip_reductions (g : ssa.SsaFunction) (e : ssa.BlockId) :
    handlerAt (strip (checkFilter .reductions) g) e = handlerAt g e :=
  handlerAt_strip_check .reductions g e

/-- The premises `handlersSource` / `handlersTarget` of `compactExt_eq_of_layout` for the
heap pass (`lower_rt.rebuild_heap_checks`). -/
theorem handlerAt_strip_heap (g : ssa.SsaFunction) (e : ssa.BlockId) :
    handlerAt (strip (checkFilter .heap) g) e = handlerAt g e :=
  handlerAt_strip_check .heap g e

/-- Dropping rows and then the last row keeps only rows that had a later row. -/
theorem dropLast_filter_subset {α : Type} (p : α → Bool) :
    ∀ (l : List α), ∀ x ∈ (l.filter p).dropLast, x ∈ l.dropLast
  | [], x, member => by simp at member
  | [a], x, member => by by_cases h : p a = true <;> simp [List.filter_cons, h] at member
  | a :: b :: t, x, member => by
    rw [List.dropLast_cons₂]
    by_cases h : p a = true
    · rw [List.filter_cons_of_pos h] at member
      cases rest : (b :: t).filter p with
      | nil => rw [rest] at member; simp at member
      | cons y ys =>
        rw [rest, List.dropLast_cons₂] at member
        rcases List.mem_cons.mp member with rfl | member
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (dropLast_filter_subset p (b :: t) x (by rw [rest]; exact member))
    · rw [List.filter_cons_of_neg h] at member
      exact List.mem_cons_of_mem _ (dropLast_filter_subset p (b :: t) x member)

/-- Stripping rows keeps the shape of a function. -/
theorem strip_sameShape (policy : RowFilter) (f : ssa.SsaFunction) : SameShape f (strip policy f) where
  types _ := .inl rfl
  modAtom := rfl
  params j := by
    rw [strip_rows, List.getElem?_map]
    cases f.blocks.val[j]? <;> rfl

/-- The stripped function has the rows of the original up to checks, when the original's
waits end their blocks. -/
theorem strip_rowsUpToChecks (policy : RowFilter) (f : ssa.SsaFunction)
    (waits : ∀ (j : Nat) (b : ssa.SsaBlock), f.blocks.val[j]? = some b →
      ∀ i ∈ b.instrs.val.dropLast, isWait i = false) :
    RowsUpToChecks f (strip policy f) where
  rows j rg found := by
    rw [strip_rows, List.getElem?_map] at found
    cases original : f.blocks.val[j]? with
    | none => rw [original] at found; cases found
    | some rf =>
      rw [original, Option.map_some, Option.some.injEq] at found
      subst found
      refine ⟨rf, rfl, rfl, fun i member _ => ?_⟩
      rw [strip_instrs] at member
      exact (List.mem_filter.mp member).1
  entry rf head := by
    refine ⟨stripBlock policy rf, ?_, rfl⟩
    rw [strip_rows, List.head?_map, head, Option.map_some]
  waitsLast j rg found := by
    rw [strip_rows, List.getElem?_map] at found
    cases original : f.blocks.val[j]? with
    | none => rw [original] at found; cases found
    | some rf =>
      rw [original, Option.map_some, Option.some.injEq] at found
      subst found
      intro i member
      rw [strip_instrs] at member
      exact waits j rf original i (dropLast_filter_subset _ _ i member)

/-- **A function that translates still translates without its reduction checks**, at any
base and under any covering link: the instance of `SameShape.functionExt_some` for the
reduction pass. -/
theorem functionExt_strip_reductions {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base base' : Nat}
    {link next : CoreToFullSsa.Link} (cover : CoreToFullSsa.LinkCovers link next)
    {code : Array FullSsa.Block} (lowered : functionExt names f base link = some code) :
    ∃ code', functionExt names (strip (checkFilter .reductions) f) base' next = some code' :=
  (strip_sameShape _ f).functionExt_some (strip_rowsUpToChecks _ f (functionExt_waits lowered))
    (handlerAt_strip_reductions f) cover lowered

/-- The same for the heap pass: a function that translates still translates without its heap
checks. -/
theorem functionExt_strip_heap {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base base' : Nat}
    {link next : CoreToFullSsa.Link} (cover : CoreToFullSsa.LinkCovers link next)
    {code : Array FullSsa.Block} (lowered : functionExt names f base link = some code) :
    ∃ code', functionExt names (strip (checkFilter .heap) f) base' next = some code' :=
  (strip_sameShape _ f).functionExt_some (strip_rowsUpToChecks _ f (functionExt_waits lowered))
    (handlerAt_strip_heap f) cover lowered

end BeamcProofs.Sim.SsaToMach.LowerRtReductionLink
