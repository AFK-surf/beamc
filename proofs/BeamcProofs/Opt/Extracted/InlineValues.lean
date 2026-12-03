import BeamcProofs.Opt.Extracted.InlineLayout

namespace BeamcProofs.Opt.Extracted.InlineValues

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

abbrev Functions := alloc.vec.Vec ssa.SsaFunction
abbrev Values := alloc.vec.Vec ssa.ValId

theorem allocate_shape {before after : ssa.SsaFunction} {facts updated : opt.facts.Facts}
    {caller : Usize} {ty : ssa.ValType} {inferred : witness.ValFact} {fresh : ssa.ValId}
    (run : opt.rewrite.new_val before facts caller ty inferred = ok (fresh, after, updated)) :
    fresh = UScalar.cast .U32 before.val_types.len ∧
      after.blocks = before.blocks ∧ after.val_types.val = before.val_types.val ++ [ty] := by
  unfold opt.rewrite.new_val at run
  obtain ⟨_, cast, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  exact ⟨(Result.ok_injective (by simpa only [lift] using cast)).symm, rfl, push_ok _ _ _ pushed⟩

/-- Fresh value allocation changes the caller's types and facts before any
block is split. Every real allocation appends its new value to the map. -/
inductive Allocations (start : Functions) (caller callee : Usize)
    (types : alloc.vec.Vec ssa.ValType) :
    Usize → Functions → opt.facts.Facts → Values → Prop where
  | initial {facts} : Allocations start caller callee types 0#usize start facts (alloc.vec.Vec.new _)
  | next {i j fs fs' facts facts' previous nextMap saved updated ty inferred fresh} :
      Allocations start caller callee types i fs facts previous →
      fs.val[caller.val]? = some saved →
      types.val[i.val]? = some ty →
      opt.facts.Facts.val facts callee (UScalar.cast .U32 i) = ok inferred →
      opt.rewrite.new_val saved facts caller ty inferred = ok (fresh, updated, facts') →
      fs' = fs.set caller updated →
      nextMap.val = previous.val ++ [fresh] → j.val = i.val + 1 →
      Allocations start caller callee types j fs' facts' nextMap

private theorem read_index {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (run : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ run
  exact List.getElem?_eq_getElem inside

theorem allocation_history {before after : Functions} {facts updated : opt.facts.Facts}
    {values : Values} {caller callee : Usize} {types : alloc.vec.Vec ssa.ValType}
    (run : opt.inline.inline_site_loop0 before facts caller callee types (alloc.vec.Vec.new _) 0#usize =
      ok (after, updated, values)) :
    Allocations before caller callee types types.len after updated values := by
  unfold opt.inline.inline_site_loop0 at run
  refine loop_partial _
    (fun (fs, fx, map, i) => i ≤ types.len ∧ Allocations before caller callee types i fs fx map)
    (fun (fs, fx, map) => Allocations before caller callee types types.len fs fx map)
    ?_ _ ⟨by scalar_tac, .initial⟩ _ run
  rintro ⟨fs, fx, map, i⟩ ⟨inside, prior⟩
  constructor
  · intro result exit
    simp only [opt.inline.inline_site_loop0.body] at exit
    split at exit
    · obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨⟨_, _⟩, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨⟨_, _, _⟩, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      simp [bind_eq_ok] at exit
    · rename_i done
      have indexEq : i = types.len := le_antisymm inside (le_of_not_gt done)
      cases Result.ok_injective exit
      simpa only [indexEq] using prior
  · rintro ⟨fs', fx', map', i'⟩ advance
    simp only [opt.inline.inline_site_loop0.body] at advance
    split at advance
    · obtain ⟨id, cast, advance⟩ := (bind_eq_ok _ _ _).mp advance
      have idEq : id = UScalar.cast .U32 i :=
        (Result.ok_injective (by simpa only [lift] using cast)).symm
      subst id
      obtain ⟨inferred, fact, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨saved, replace⟩, opened, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨ty, valueType, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨_, _, _⟩, allocated, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, pushed, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, incremented, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      obtain ⟨bound, savedRow, rfl⟩ := vidx_mut_ok _ _ _ _ opened
      have old := (List.getElem?_eq_getElem bound).trans (congrArg some savedRow.symm)
      have inc := add1_ok _ _ incremented
      exact ⟨by scalar_tac, prior.next old (read_index valueType) fact allocated rfl
        (push_ok _ _ _ pushed) inc⟩
    · cases Result.ok_injective advance

theorem Allocations.blocks {start fs : Functions} {caller callee i : Usize}
    {types : alloc.vec.Vec ssa.ValType} {facts : opt.facts.Facts} {map : Values}
    (history : Allocations start caller callee types i fs facts map) :
    fs.val.map ssa.SsaFunction.blocks = start.val.map ssa.SsaFunction.blocks ∧ map.val.length = i.val := by
  induction history with
  | initial => exact ⟨rfl, rfl⟩
  | @next _ i' before after facts facts' previous nextMap saved updated ty inferred fresh
      _ atCaller _ _ allocated set appended advance ih =>
    obtain ⟨blocks, length⟩ := ih
    constructor
    · rw [set, alloc.vec.Vec.set_val_eq, List.map_set, (allocate_shape allocated).2.1]
      obtain ⟨inside, found⟩ := List.getElem?_eq_some_iff.mp atCaller
      have mapped : caller.val < (before.val.map ssa.SsaFunction.blocks).length := by simpa using inside
      have value : (before.val.map ssa.SsaFunction.blocks)[caller.val] = saved.blocks := by
        rw [List.getElem_map, found]
      rw [← value, List.set_getElem_self, blocks]
    · simp [appended, length, advance]

/-- When the function entry can be targeted from within the callee, its
arguments remain a parallel edge. The acyclic-entry path instead updates
the callee parameter rows of this value map in original parameter order. -/
inductive AliasHistory (args params : Values) (initial : Values) :
    Usize → Values → Prop where
  | initial : AliasHistory args params initial 0#usize initial
  | next {i j map updated param arg} :
      AliasHistory args params initial i map →
      params.val[i.val]? = some param → args.val[i.val]? = some arg →
      updated = map.set (UScalar.cast .Usize param) arg →
      j.val = i.val + 1 → AliasHistory args params initial j updated

theorem alias_history {args params initial final : Values}
    (run : opt.inline.inline_site_loop6 args initial params 0#usize = ok final) :
    AliasHistory args params initial params.len final := by
  unfold opt.inline.inline_site_loop6 at run
  refine loop_partial _
    (fun (map, i) => i ≤ params.len ∧ AliasHistory args params initial i map)
    (fun map => AliasHistory args params initial params.len map) ?_ _
    ⟨by scalar_tac, .initial⟩ _ run
  rintro ⟨map, i⟩ ⟨bound, prior⟩
  constructor
  · intro output exit
    simp only [opt.inline.inline_site_loop6.body] at exit
    split at exit
    · obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨⟨_, _⟩, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      simp [bind_eq_ok] at exit
    · rename_i stop
      have eq : i = params.len := le_antisymm bound (le_of_not_gt stop)
      cases Result.ok_injective exit
      simpa only [eq] using prior
  · rintro ⟨map', j⟩ advance
    simp only [opt.inline.inline_site_loop6.body] at advance
    split at advance
    · rename_i inside
      obtain ⟨arg, argRow, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨param, paramRow, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨slot, cast, advance⟩ := (bind_eq_ok _ _ _).mp advance
      have slotEq : slot = UScalar.cast .Usize param :=
        (Result.ok_injective (by simpa only [lift] using cast)).symm
      subst slot
      obtain ⟨⟨_, replace⟩, opened, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, increment, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ opened
      have inc := add1_ok _ _ increment
      exact ⟨by scalar_tac, prior.next (read_index paramRow) (read_index argRow) rfl inc⟩
    · cases Result.ok_injective advance

end BeamcProofs.Opt.Extracted.InlineValues
