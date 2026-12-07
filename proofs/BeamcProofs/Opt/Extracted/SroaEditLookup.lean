import BeamcProofs.Opt.Extracted.SroaSubstTable
/-
  The resolved table of one call edit.

  The projection table fixes every value but the dropped destinations, each
  of which it maps to its projection's fresh result. A fresh result lies past
  the caller's values, so it is no dropped destination and the table fixes
  it. The production resolution then chases every value in at most one step:
  it maps a dropped destination to its result and fixes everything else
  (`CallEdit.lookup_cases`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open Specret (Values Blocks Functions Instructions)
open SinkLayout (UniqueDefs)

variable {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}

section Edit

variable (edit : CallEdit before after gi fi wid arity tuple)
include edit

/-- The replaced rows drop the caller's projections. -/
theorem CallEdit.dropped_replaced {d : ssa.ValId} {i : U32} :
    Dropped edit.replaced tuple d i ↔ Dropped edit.caller.blocks tuple d i := by
  constructor
  · rintro ⟨row, member, get⟩
    obtain ⟨j, atJ⟩ := List.getElem?_of_mem member
    obtain ⟨original, originalAt, _, members⟩ := edit.replaced_rows atJ
    rcases members _ get with old | new
    · exact ⟨original, List.mem_of_getElem? originalAt, old⟩
    · simp [CallEdit.newCall] at new
  · rintro ⟨row, member, get⟩
    obtain ⟨j, atJ⟩ := List.getElem?_of_mem member
    have blockInside := (List.getElem?_eq_some_iff.mp edit.oldAt).1
    by_cases atBlock : j = edit.block.val
    · subst atBlock
      rw [edit.oldAt] at atJ
      cases Option.some.inj atJ
      obtain ⟨k, atK⟩ := List.getElem?_of_mem get
      have notIndex : edit.index.val ≠ k := by
        intro same
        subst same
        obtain ⟨ids, callee, _, shape⟩ := edit.onlyResult
        rw [edit.originalAt, shape] at atK
        cases Option.some.inj atK
      refine ⟨{ edit.old with instrs := edit.old.instrs.set edit.index edit.newCall }, ?_, ?_⟩
      · rw [edit.replacedShape, alloc.vec.Vec.set_val_eq, edit.current_blocks]
        exact List.mem_of_getElem? (List.getElem?_set_self blockInside)
      · simp only [alloc.vec.Vec.set_val_eq]
        exact List.mem_of_getElem? ((List.getElem?_set_ne notIndex).trans atK)
    · refine ⟨row, ?_, get⟩
      rw [edit.replacedShape, alloc.vec.Vec.set_val_eq, edit.current_blocks]
      exact List.mem_of_getElem? ((List.getElem?_set_ne (Ne.symm atBlock)).trans atJ)

/-- The fresh results lie past the caller's values. -/
theorem CallEdit.results_fresh (room : Room after) {j : Nat} {w : ssa.ValId} (at_ : edit.results.val[j]? = some w) :
    edit.caller.val_types.val.length ≤ w.val ∧ w.val < edit.caller.val_types.val.length + arity.val := by
  obtain ⟨_, _, ids⟩ := edit.current_shape
  have idVal := ids j w at_
  have count := edit.allocations.count
  have jLt := (List.getElem?_eq_some_iff.mp at_).1
  have bound := edit.caller_room room
  rw [idVal, Nat.mod_eq_of_lt (by omega)]
  omega

theorem CallEdit.table_length :
    edit.substBefore.val.length = edit.caller.val_types.val.length + arity.val := by
  rw [identity_subst_length edit.initialSubst, alloc.vec.Vec.len_val]
  show edit.current.val_types.val.length = _
  rw [edit.current_shape.2.1]
  simp [edit.allocations.count]

/-- The projection table fixes every value but the dropped destinations. -/
theorem CallEdit.entries : Entries edit.caller.blocks tuple edit.results edit.substAfter := by
  obtain ⟨_, held⟩ := projection_rows_with (fun table _ => Entries edit.replaced tuple edit.results table)
    edit.projectionPass (identity_entries edit.initialSubst _ _ _)
    (fun _ row _ _ _ _ held at_ scan =>
      scan.entries (fun _ _ member => ⟨row, List.mem_of_getElem? at_, member⟩) held)
  intro v w entry
  rcases held v w entry with same | ⟨i, dropped, found⟩
  · exact .inl same
  · exact .inr ⟨i, edit.dropped_replaced.mp dropped, found⟩

/-- The projection table maps each dropped destination to its result. -/
theorem CallEdit.forwarded (unique : UniqueDefs edit.caller) (below : DefsBelow edit.caller) :
    Forwarded (Dropped edit.caller.blocks tuple) edit.results edit.substAfter := by
  obtain ⟨_, held⟩ := projection_forwarded edit.projectionPass
    (fun _ _ _ first second =>
      Dropped.unique unique (edit.dropped_replaced.mp first) (edit.dropped_replaced.mp second))
    (fun _ _ dropped => by
      rw [edit.table_length]
      have := below.get (edit.dropped_replaced.mp dropped)
      omega)
  exact fun d i dropped => held d i (edit.dropped_replaced.mpr dropped)

open Classical in
/-- **The resolved table is the projection table.** -/
theorem CallEdit.lookup (below : DefsBelow edit.caller) (room : Room after) (v : ssa.ValId) :
    edit.aliases.val[v.val]?.getD v = edit.substAfter.val[v.val]?.getD v := by
  obtain ⟨resolution, _⟩ := RewriteSubst.apply_subst_rows edit.substitute
  have entries := edit.entries
  have resultFixed : ∀ (w : ssa.ValId) (i : Nat), edit.results.val[i]? = some w → ∀ w', edit.substAfter.val[w.val]? = some w' →
      w' = w := by
    intro w i at_ w' entry
    rcases entries w w' entry with same | ⟨i', dropped, _⟩
    · exact same
    · have := below.get dropped
      have := (edit.results_fresh room at_).1
      omega
  let Moved : ssa.ValId → Prop := fun v => ∃ w : ssa.ValId, edit.substAfter.val[v.val]? = some w ∧ w ≠ v
  have resultStays : ∀ (w : ssa.ValId) (i : Nat), edit.results.val[i]? = some w → ¬ Moved w :=
    fun w i at_ ⟨w', entry, different⟩ => different (resultFixed w i at_ w' entry)
  obtain ⟨lengthEq, found⟩ := RewriteSubst.resolve_avoids (t := edit.substAfter.deref_mut.1)
    (Good := fun _ => True) (Moved := Moved) (rank := fun v => if Moved v then 1 else 0)
    (fun v w entry stays => by
      by_contra different
      exact stays ⟨w, entry, different⟩)
    (fun p _ moved => by
      obtain ⟨w, entry, different⟩ := moved
      refine ⟨w, entry, trivial, ?_⟩
      rcases entries p w entry with same | ⟨i, _, at_⟩
      · exact (different same).elim
      · simp [resultStays w _ at_, show Moved p from ⟨w, entry, different⟩])
    (fun v stays => by simp [stays])
    (fun p ⟨w, entry, _⟩ => (List.getElem?_eq_some_iff.mp entry).1)
    resolution
  let H : ssa.ValId → ssa.ValId := fun v => edit.substAfter.val[v.val]?.getD v
  have fixedH : ∀ u, ¬ Moved u → H u = u := by
    intro u stays
    simp only [H]
    cases e : edit.substAfter.val[u.val]? with
    | none => rfl
    | some x =>
      by_contra different
      exact stays ⟨x, e, different⟩
  have consistent : RewriteSubst.Consistent H edit.substAfter.deref_mut.1 := by
    intro v w entry
    have hv : H v = w := by
      simp only [H]
      rw [show edit.substAfter.val[v.val]? = some w from entry]
      rfl
    rw [hv]
    by_cases same : w = v
    · subst same
      exact hv.symm
    · rcases entries v w entry with same' | ⟨i, _, at_⟩
      · exact (same same').elim
      · exact (fixedH w (resultStays w _ at_)).symm
  have resolved := RewriteSubst.resolve_consistent H consistent resolution
  by_cases inside : v.val < edit.substAfter.val.length
  · obtain ⟨u, at_, _, stays⟩ := found v trivial inside
    rw [show edit.aliases.val[v.val]? = some u from at_, Option.getD_some]
    change u = H v
    rw [resolved v u at_, fixedH u stays]
  · have outside : edit.aliases.val.length ≤ v.val := by
      have : edit.aliases.val.length = edit.substAfter.val.length := lengthEq
      omega
    rw [List.getElem?_eq_none outside, List.getElem?_eq_none (by omega)]

/-- **A use is replaced by its projection's result exactly when it is a
dropped destination.** -/
theorem CallEdit.lookup_cases (unique : UniqueDefs edit.caller) (below : DefsBelow edit.caller)
    (room : Room after) (v : ssa.ValId) :
    (edit.aliases.val[v.val]?.getD v = v ∧ ∀ i, ¬ Dropped edit.caller.blocks tuple v i) ∨
      ∃ i w, Dropped edit.caller.blocks tuple v i ∧ edit.results.val[i.val]? = some w ∧
        edit.aliases.val[v.val]?.getD v = w := by
  rw [edit.lookup below room v]
  by_cases dropped : ∃ i, Dropped edit.caller.blocks tuple v i
  · obtain ⟨i, d⟩ := dropped
    obtain ⟨w, at_, entry⟩ := edit.forwarded unique below v i d
    exact .inr ⟨i, w, d, at_, by rw [entry]; rfl⟩
  · refine .inl ⟨?_, fun i d => dropped ⟨i, d⟩⟩
    cases e : edit.substAfter.val[v.val]? with
    | none => rfl
    | some w =>
      rcases edit.entries v w e with same | ⟨i, d, _⟩
      · exact same
      · exact (dropped ⟨i, d⟩).elim

end Edit

end BeamcProofs.Opt.Extracted.Sroa
