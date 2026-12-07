import BeamcProofs.Opt.Extracted.RewriteSubst
/-
  The production `resolve_subst` stops on kept values.

  Let a table move only the values of a set `M`, and let every move from a
  good value in `M` reach a good value of strictly lower rank. Then the
  in-place chase of `resolve_subst` maps every good value to a good value
  outside `M`: the rank bounds the chase before its step budget runs out,
  since the values it visits in `M` are distinct table indices.
-/

namespace BeamcProofs.Opt.Extracted.RewriteSubst

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok cast_usize add1_ok)

variable {Good Moved : ssa.ValId → Prop} {rank : ssa.ValId → Nat}

/-- A list of distinct values below `n` has at most `n` members. -/
private theorem distinct_below {values : List ssa.ValId} {n : Nat} (distinct : values.Nodup)
    (below : ∀ v ∈ values, v.val < n) : values.length ≤ n := by
  have mapped : (values.map (·.val)).Nodup :=
    distinct.map (fun _ _ same => UScalar.eq_of_val_eq same)
  have sub : values.map (·.val) ⊆ List.range n := by
    intro x member
    obtain ⟨v, inside, rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (below v inside)
  have := (mapped.subperm sub).length_le
  simpa using this

private theorem slice_at {current : Slice ssa.ValId} {cur u : ssa.ValId}
    (at_ : current.val[cur.val]? = some u) :
    Slice.index_usize current (UScalar.cast .Usize cur) = ok u := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, cast_usize, at_]

private theorem body_outside {current : Slice ssa.ValId} {n : Usize} {cur : ssa.ValId} {used : Usize}
    (outside : ¬ cur.val < n.val) :
    opt.rewrite.resolve_subst_loop0_loop0.body current n cur used = ok (done cur) := by
  simp only [opt.rewrite.resolve_subst_loop0_loop0.body, lift, bind_ok]
  rw [if_neg]
  intro inside
  exact outside (by simpa [cast_usize] using inside)

private theorem body_fixed {current : Slice ssa.ValId} {n : Usize} {cur : ssa.ValId} {used : Usize}
    (inside : cur.val < n.val) (at_ : current.val[cur.val]? = some cur) :
    opt.rewrite.resolve_subst_loop0_loop0.body current n cur used = ok (done cur) := by
  simp only [opt.rewrite.resolve_subst_loop0_loop0.body, lift, bind_ok]
  rw [if_pos (by simpa [cast_usize] using inside)]
  simp [slice_at at_, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    ssa.ValId.Insts.CoreCmpPartialEqValId.eq]

private theorem next_usize (k : Usize) (room : k.val + 1 ≤ Usize.max) :
    ∃ next : Usize, k + 1#usize = ok next ∧ next.val = k.val + 1 := by
  have := UScalar.add_equiv k 1#usize
  cases h : k + 1#usize <;> simp_all; scalar_tac

private theorem body_moves {current : Slice ssa.ValId} {n : Usize} {cur u : ssa.ValId} {used : Usize}
    (inside : cur.val < n.val) (at_ : current.val[cur.val]? = some u) (moves : u ≠ cur)
    (room : used.val < n.val) :
    ∃ next : Usize, next.val = used.val + 1 ∧
      opt.rewrite.resolve_subst_loop0_loop0.body current n cur used = ok (cont (u, next)) := by
  obtain ⟨next, incremented, nextVal⟩ := next_usize used (by scalar_tac)
  refine ⟨next, nextVal, ?_⟩
  simp only [opt.rewrite.resolve_subst_loop0_loop0.body, lift, bind_ok]
  rw [if_pos (by simpa [cast_usize] using inside)]
  simp [slice_at at_, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    ssa.ValId.Insts.CoreCmpPartialEqValId.eq, room, incremented,
    show ¬ u.val = cur.val from fun h => moves (UScalar.eq_of_val_eq h)]

/-- The table after processing the first `i` rows of the chase. -/
private structure Partial (t current : Slice ssa.ValId) (i : Nat) (Good Moved : ssa.ValId → Prop) : Prop where
  length : current.val.length = t.val.length
  ahead : ∀ j, i ≤ j → current.val[j]? = t.val[j]?
  behind : ∀ v, v.val < i → Good v → ∃ u, current.val[v.val]? = some u ∧ Good u ∧ ¬ Moved u ∧
    (¬ Moved v → u = v)

/-- One chase over a partially resolved table ends at a good kept value, and
at its start when the start is kept and not yet processed. -/
private theorem chase_avoids {t current : Slice ssa.ValId} {i : Nat}
    (fix : ∀ v w, t.val[v.val]? = some w → ¬ Moved v → w = v)
    (step : ∀ p, Good p → Moved p → ∃ w, t.val[p.val]? = some w ∧ Good w ∧ rank w < rank p)
    (zero : ∀ v, ¬ Moved v → rank v = 0)
    (range : ∀ p, Moved p → p.val < t.val.length)
    (held : Partial t current i Good Moved) {start finish : ssa.ValId}
    (good : Good start)
    (run : opt.rewrite.resolve_subst_loop0_loop0 current t.len start 0#usize = ok finish) :
    Good finish ∧ ¬ Moved finish ∧ (¬ Moved start → finish = start) := by
  unfold opt.rewrite.resolve_subst_loop0_loop0 at run
  let inv (state : ssa.ValId × Usize) : Prop :=
    Good state.1 ∧ (¬ Moved start → state.1 = start) ∧
      ∃ visited : List ssa.ValId, visited.length = state.2.val ∧ visited.Nodup ∧
        (∀ x ∈ visited, Moved x) ∧ (∀ x ∈ visited, rank state.1 < rank x)
  refine loop_partial _ inv (fun finish => Good finish ∧ ¬ Moved finish ∧ (¬ Moved start → finish = start))
    ?_ (start, 0#usize) ⟨good, fun _ => rfl, [], rfl, List.nodup_nil, by simp, by simp⟩ finish run
  rintro ⟨cur, used⟩ ⟨curGood, curStart, visited, visitedLength, visitedDistinct, visitedMoved, visitedRank⟩
  dsimp only at curGood curStart visitedLength visitedRank ⊢
  -- What the partial table holds at a good value.
  have lookup : cur.val < t.val.length → ∃ u, current.val[cur.val]? = some u ∧ Good u ∧
      (Moved cur → rank u < rank cur) ∧ (¬ Moved cur → u = cur) := by
    intro inside
    by_cases early : cur.val < i
    · obtain ⟨u, at_, uGood, uKept, uSame⟩ := held.behind cur early curGood
      refine ⟨u, at_, uGood, fun moved => ?_, uSame⟩
      obtain ⟨w, _, _, lower⟩ := step cur curGood moved
      rw [zero u uKept]
      omega
    · rw [held.ahead _ (Nat.le_of_not_lt early)]
      by_cases moved : Moved cur
      · obtain ⟨w, at_, wGood, lower⟩ := step cur curGood moved
        exact ⟨w, at_, wGood, fun _ => lower, fun kept => (kept moved).elim⟩
      · obtain ⟨w, at_⟩ : ∃ w, t.val[cur.val]? = some w := ⟨_, List.getElem?_eq_getElem inside⟩
        exact ⟨w, at_, fix cur w at_ moved ▸ curGood, fun m => (moved m).elim, fun _ => fix cur w at_ moved⟩
  have tLen : (t.len).val = t.val.length := by simp
  by_cases inside : cur.val < t.val.length
  · obtain ⟨u, at_, uGood, lower, same⟩ := lookup inside
    by_cases moved : Moved cur
    · have moves : u ≠ cur := by
        intro equal
        have := lower moved
        rw [equal] at this
        omega
      have fresh : cur ∉ visited := fun member => by
        have := visitedRank cur member
        omega
      have room : used.val < t.val.length := by
        have bound := distinct_below (List.nodup_cons.mpr ⟨fresh, visitedDistinct⟩) (by
          intro x member
          rcases List.mem_cons.mp member with rfl | inVisited
          · exact range x moved
          · exact range x (visitedMoved x inVisited))
        simp only [List.length_cons, visitedLength] at bound
        omega
      obtain ⟨next, nextVal, body⟩ := body_moves (n := t.len) (used := used) (by simpa using inside) at_ moves (by simpa using room)
      rw [body]
      refine ⟨fun _ impossible => (by cases Result.ok_injective impossible), fun x continued => ?_⟩
      cases ControlFlow.cont.inj (Result.ok_injective continued)
      refine ⟨uGood, fun kept => ((kept (curStart kept ▸ moved)).elim), cur :: visited, ?_,
        List.nodup_cons.mpr ⟨fresh, visitedDistinct⟩, ?_, ?_⟩
      · simp [visitedLength, nextVal]
      · intro x member
        rcases List.mem_cons.mp member with rfl | inVisited
        · exact moved
        · exact visitedMoved x inVisited
      · intro x member
        have below := lower moved
        rcases List.mem_cons.mp member with rfl | inVisited
        · exact below
        · have := visitedRank x inVisited
          show rank u < rank x
          omega
    · have fixed := same moved
      subst fixed
      rw [body_fixed (n := t.len) (used := used) (by simpa using inside) at_]
      refine ⟨fun x finished => ?_, fun _ impossible => (by cases Result.ok_injective impossible)⟩
      cases ControlFlow.done.inj (Result.ok_injective finished)
      exact ⟨curGood, moved, curStart⟩
  · rw [body_outside (current := current) (n := t.len) (used := used) (by simpa using inside)]
    refine ⟨fun x finished => ?_, fun _ impossible => (by cases Result.ok_injective impossible)⟩
    cases ControlFlow.done.inj (Result.ok_injective finished)
    exact ⟨curGood, fun moved => inside (range cur moved), curStart⟩

/-- **The chase avoids moved values.** If the table moves only values of
`Moved`, and each move from a good moved value reaches a good value of lower
rank, then `resolve_subst` maps every good value to a good value outside
`Moved`. -/
theorem resolve_avoids {t resolved : Slice ssa.ValId}
    (fix : ∀ v w, t.val[v.val]? = some w → ¬ Moved v → w = v)
    (step : ∀ p, Good p → Moved p → ∃ w, t.val[p.val]? = some w ∧ Good w ∧ rank w < rank p)
    (zero : ∀ v, ¬ Moved v → rank v = 0)
    (range : ∀ p, Moved p → p.val < t.val.length)
    (run : opt.rewrite.resolve_subst t = ok resolved) :
    resolved.val.length = t.val.length ∧
      ∀ v, Good v → v.val < t.val.length → ∃ u, resolved.val[v.val]? = some u ∧ Good u ∧ ¬ Moved u := by
  unfold opt.rewrite.resolve_subst opt.rewrite.resolve_subst_loop0 at run
  let inv (state : Slice ssa.ValId × Usize) : Prop :=
    Partial t state.1 state.2.val Good Moved ∧ state.2.val ≤ t.val.length
  refine loop_partial _ inv
    (fun resolved => resolved.val.length = t.val.length ∧ ∀ v, Good v → v.val < t.val.length →
      ∃ u, resolved.val[v.val]? = some u ∧ Good u ∧ ¬ Moved u) ?_ (t, 0#usize)
    ⟨⟨rfl, fun _ _ => rfl, fun _ below => by simp at below⟩, by simp⟩ resolved run
  rintro ⟨current, i⟩ ⟨held, within⟩
  dsimp only at held within ⊢
  have tLen : (Slice.len t).val = t.val.length := by simp
  constructor
  · intro result stopped
    simp only [opt.rewrite.resolve_subst_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i past
      cases ControlFlow.done.inj (Result.ok_injective stopped)
      have whole : i.val = t.val.length := by
        have : ¬ i.val < t.val.length := by simpa using past
        omega
      refine ⟨held.length, fun v good inside => ?_⟩
      obtain ⟨u, at_, uGood, uKept, _⟩ := held.behind v (by omega) good
      exact ⟨u, at_, uGood, uKept⟩
  · intro next advance
    simp only [opt.rewrite.resolve_subst_loop0.body] at advance
    split at advance
    · rename_i more
      have inside : i.val < t.val.length := by simpa using more
      obtain ⟨start, read, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨finish, follow, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨updated, update, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨later, incremented, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      obtain ⟨readInside, selected⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
      obtain ⟨newTable, stored, set⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
        (Slice.update_spec current i finish readInside)
      have sameTable : updated = current.set i finish :=
        (Result.ok_injective (update.symm.trans stored)).trans set
      have startAt : current.val[i.val]? = some start := by
        simp [List.getElem?_eq_getElem readInside, selected]
      have laterVal := add1_ok _ _ incremented
      show Partial t updated later.val Good Moved ∧ later.val ≤ t.val.length
      refine ⟨⟨?_, ?_, ?_⟩, by omega⟩
      · rw [sameTable, Slice.set_val_eq, List.length_set]; exact held.length
      · intro j beyond
        rw [sameTable, Slice.set_val_eq, List.getElem?_set_ne (by omega)]
        exact held.ahead j (by omega)
      · intro v below good
        rw [sameTable, Slice.set_val_eq]
        by_cases same : v.val = i.val
        · rw [same, List.getElem?_set_self readInside]
          rw [held.ahead i.val (le_refl _)] at startAt
          rw [← same] at startAt
          have startGood : Good start ∧ (¬ Moved v → start = v) := by
            by_cases moved : Moved v
            · obtain ⟨w, at_, wGood, _⟩ := step v good moved
              cases Option.some.inj (startAt.symm.trans at_)
              exact ⟨wGood, fun kept => (kept moved).elim⟩
            · have fixed := fix v start startAt moved
              subst fixed
              exact ⟨good, fun _ => rfl⟩
          obtain ⟨finishGood, finishKept, finishSame⟩ :=
            chase_avoids fix step zero range held startGood.1 follow
          refine ⟨finish, rfl, finishGood, finishKept, fun kept => ?_⟩
          rw [finishSame (startGood.2 kept ▸ kept), startGood.2 kept]
        · rw [List.getElem?_set_ne (Ne.symm same)]
          exact held.behind v (by omega) good
    · cases Result.ok_injective advance

end BeamcProofs.Opt.Extracted.RewriteSubst
