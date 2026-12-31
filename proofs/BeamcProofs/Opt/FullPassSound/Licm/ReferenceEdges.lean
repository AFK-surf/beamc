import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceLowering

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted.CoreToFullSsa (Link blockPc edge operand slot term)
open Gvn (referenceContinuation)

private theorem mapped_zip {α β γ δ : Type} (left : List α) (right : List β)
    (f : α → γ) (g : β → δ) :
    (left.zip right).map (fun pair => (f pair.1, g pair.2)) =
      (left.map f).zip (right.map g) := by
  induction left generalizing right with
  | nil => rfl
  | cons h rest ih => cases right <;> simp [ih]

/-- The bridge places a normal edge at the actual target row and emits the
same argument list with that row's parameter binders. -/
theorem reference_edge_at {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dest : ssa.BlockId} {row : ssa.SsaBlock} {args : List ssa.ValId}
    (located : f.blocks.val[dest.val]? = some row) (width : row.params.val.length = args.length) :
    edge f base entry dest args = some
      ⟨blockPc f base dest.val, (row.params.val.map (slot entry)).zip (args.map (operand entry))⟩ := by
  unfold edge
  rw [located]
  change (if row.params.val.length = args.length then _ else _) = _
  rw [ite_eq_left width]
  congr 2
  exact mapped_zip row.params.val args (slot entry) (operand entry)

theorem reference_edge_exists {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dest : ssa.BlockId} {args : List ssa.ValId} {lowered : Edge}
    (ready : edge f base entry dest args = some lowered) :
    ∃ row, f.blocks.val[dest.val]? = some row ∧ row.params.val.length = args.length ∧
      lowered = ⟨blockPc f base dest.val, (row.params.val.map (slot entry)).zip (args.map (operand entry))⟩ := by
  cases found : f.blocks.val[dest.val]? with
  | none =>
    unfold edge at ready
    rw [found] at ready
    cases ready
  | some row =>
    by_cases width : row.params.val.length = args.length
    · exact ⟨row, rfl, width, Option.some.inj (ready.symm.trans (reference_edge_at found width))⟩
    · unfold edge at ready
      rw [found] at ready
      change (if row.params.val.length = args.length then _ else _) = _ at ready
      rw [ite_eq_right width] at ready
      cases ready

local elab "unfoldContinuation" : tactic => do
  let path := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  let impl := Lean.mkPrivateNameCore path (path.append `continuation)
  let decl := Lean.mkIdent impl
  Lean.Elab.Tactic.evalTactic (← `(tactic| simp only [referenceContinuation, $decl:ident]))

/-- Reference failure exits have no parameter binders, including a failure
redirected through a fresh preheader. -/
theorem reference_continuation_at {f : ssa.SsaFunction} {base : Nat}
    {dest : ssa.BlockId} {row : ssa.SsaBlock} (atRow : f.blocks.val[dest.val]? = some row)
    (empty : row.params.val = []) :
    referenceContinuation f base (some dest) = some (some (blockPc f base dest.val)) := by
  unfoldContinuation
  rw [atRow]
  change (if row.params.val.isEmpty then _ else _) = _
  simp [empty]

theorem reference_continuation_exists {f : ssa.SsaFunction} {base : Nat} {dest : ssa.BlockId}
    {pc : Option Nat} (ready : referenceContinuation f base (some dest) = some pc) :
    ∃ row, f.blocks.val[dest.val]? = some row ∧ row.params.val = [] ∧
      pc = some (blockPc f base dest.val) := by
  cases found : f.blocks.val[dest.val]? with
  | none =>
    have absent : referenceContinuation f base (some dest) = none := by
      unfoldContinuation
      rw [found]
      rfl
    rw [absent] at ready
    cases ready
  | some row =>
    by_cases empty : row.params.val = []
    · exact ⟨row, rfl, empty, Option.some.inj (ready.symm.trans (reference_continuation_at found empty))⟩
    · have absent : referenceContinuation f base (some dest) = none := by
        unfoldContinuation
        rw [found]
        change (if row.params.val.isEmpty then _ else _) = _
        simp [empty]
      rw [absent] at ready
      cases ready

end BeamcProofs.Opt.FullPassSound.Licm
