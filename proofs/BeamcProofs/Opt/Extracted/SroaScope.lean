import BeamcProofs.Opt.Extracted.SroaEditLookup
/-
  The rows of one call edit, position by position.

  Each row of the edited caller substitutes the uses of the caller's row
  with the call redirected, keeping exactly the instructions that are no
  projection of the tuple, in order (`CallEdit.row_shape`). So a kept
  instruction moves to the count of kept instructions before it
  (`CallEdit.updated_instr`, `CallEdit.kept_instr`), the edges of the edited
  caller are edges of the caller (`CallEdit.block_edge`), its values stay
  below its value count (`CallEdit.defs_below`), and a tuple used only by
  in-range projections in the caller still is (`CallEdit.recorded`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open Specret (Values Blocks Functions Instructions)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations verifierBlockDefinitions)
open MergeBlocksPreds (sideExit exitTargets armTargets blockTargets)
open SinkLayout (UniqueDefs BlockEdge Reach Dom)

variable {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}

/-- The caller's row with the call redirected. -/
def CallEdit.source (edit : CallEdit before after gi fi wid arity tuple) (j : Nat) (original : ssa.SsaBlock) :
    List ssa.SsaInstr :=
  if j = edit.block.val then original.instrs.val.set edit.index.val edit.newCall else original.instrs.val

theorem path_mono {r p : Nat → Nat → Prop} (lift : ∀ a b, r a b → p a b) {a b : Nat}
    (path : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (lift _ _ step)

section Edit

variable (edit : CallEdit before after gi fi wid arity tuple)
include edit

theorem CallEdit.source_member {j : Nat} {original : ssa.SsaBlock} {x : ssa.SsaInstr}
    (member : x ∈ edit.source j original) :
    x ∈ original.instrs.val ∨ (j = edit.block.val ∧ x = edit.newCall) := by
  unfold CallEdit.source at member
  split at member
  · rcases List.mem_or_eq_of_mem_set member with old | new
    · exact .inl old
    · exact .inr ⟨by assumption, new⟩
  · exact .inl member

/-- Away from the call, the row with the call redirected is the caller's. -/
theorem CallEdit.source_at {j k : Nat} {original : ssa.SsaBlock} {x : ssa.SsaInstr}
    (at_ : original.instrs.val[k]? = some x) (away : ¬ (j = edit.block.val ∧ k = edit.index.val)) :
    (edit.source j original)[k]? = some x := by
  unfold CallEdit.source
  split
  · rename_i atBlock
    rw [List.getElem?_set_ne (fun same => away ⟨atBlock, same.symm⟩)]
    exact at_
  · exact at_

theorem CallEdit.source_call :
    (edit.source edit.block.val edit.old)[edit.index.val]? = some edit.newCall := by
  simp only [CallEdit.source, ↓reduceIte]
  exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp edit.originalAt).1

theorem CallEdit.replaced_source {j : Nat} {r : ssa.SsaBlock} (at_ : edit.replaced.val[j]? = some r) :
    ∃ original, edit.caller.blocks.val[j]? = some original ∧ r = { original with instrs := r.instrs } ∧
      r.instrs.val = edit.source j original := by
  rw [edit.replacedShape, alloc.vec.Vec.set_val_eq, edit.current_blocks, List.getElem?_set] at at_
  split at at_
  · rename_i same
    split at at_
    · cases Option.some.inj at_
      have oldAt := edit.oldAt
      rw [same] at oldAt
      refine ⟨edit.old, oldAt, rfl, ?_⟩
      simp [CallEdit.source, ← same, alloc.vec.Vec.set_val_eq]
    · cases at_
  · rename_i other
    refine ⟨r, at_, rfl, ?_⟩
    simp [CallEdit.source, show j ≠ edit.block.val from fun h => other h.symm]

/-- **Each row of the edited caller substitutes the kept instructions of the
caller's row with the call redirected.** -/
theorem CallEdit.row_shape {j : Nat} {row : ssa.SsaBlock} (at_ : edit.updated.blocks.val[j]? = some row) :
    ∃ original, edit.caller.blocks.val[j]? = some original ∧ row.params = original.params ∧
      opt.ir.term_subst_uses original.term edit.aliases = ok row.term ∧
      ((edit.source j original).filter (KeptBy tuple)).length = row.instrs.val.length ∧
      ∀ (k : Nat) (x : ssa.SsaInstr), ((edit.source j original).filter (KeptBy tuple))[k]? = some x →
        ∃ x', row.instrs.val[k]? = some x' ∧ opt.ir.instr_subst_uses x edit.aliases = ok x' := by
  obtain ⟨_, _, lengths, rewritten⟩ := RewriteSubst.apply_subst_rows edit.substitute
  obtain ⟨filtered, _⟩ := projection_rows (fun _ => ()) edit.projectionPass (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)
  have inside : j < edit.replaced.val.length := by
    have := (List.getElem?_eq_some_iff.mp at_).1
    rw [← lengths] at this
    simp only at this
    rw [filtered.1] at this
    exact this
  obtain ⟨replacedRow, replacedAt⟩ : ∃ r, edit.replaced.val[j]? = some r := ⟨_, List.getElem?_eq_getElem inside⟩
  obtain ⟨filteredRow, filteredAt, kept, _⟩ := filtered.2 j replacedRow replacedAt
  obtain ⟨shape, instrs⟩ := kept inside
  obtain ⟨rewrittenRow, rewrittenAt, block⟩ := rewritten j filteredRow filteredAt
  rw [at_] at rewrittenAt
  cases Option.some.inj rewrittenAt
  obtain ⟨original, originalAt, rowShape, source⟩ := edit.replaced_source replacedAt
  obtain ⟨_, params, ⟨rowLength, pointwise⟩, term⟩ := block
  rw [instrs, source] at rowLength
  refine ⟨original, originalAt, ?_, ?_, rowLength, fun k x at' => ?_⟩
  · rw [params, shape, rowShape]
  · rw [shape, rowShape] at term
    exact term
  · rw [← source, ← instrs] at at'
    exact pointwise k x at'

/-- An instruction of the edited caller is a kept instruction of the caller's
row with the call redirected, at the count of kept ones before it. -/
theorem CallEdit.updated_instr {j : Nat} {row : ssa.SsaBlock} (at_ : edit.updated.blocks.val[j]? = some row)
    {k' : Nat} {x' : ssa.SsaInstr} (atK : row.instrs.val[k']? = some x') :
    ∃ original x k, edit.caller.blocks.val[j]? = some original ∧ (edit.source j original)[k]? = some x ∧
      KeptBy tuple x = true ∧ keptBefore (KeptBy tuple) (edit.source j original) k = k' ∧
      opt.ir.instr_subst_uses x edit.aliases = ok x' := by
  obtain ⟨original, originalAt, _, _, lengthEq, pointwise⟩ := edit.row_shape at_
  have inside : k' < ((edit.source j original).filter (KeptBy tuple)).length := by
    rw [lengthEq]; exact (List.getElem?_eq_some_iff.mp atK).1
  obtain ⟨x, xAt⟩ : ∃ x, ((edit.source j original).filter (KeptBy tuple))[k']? = some x :=
    ⟨_, List.getElem?_eq_getElem inside⟩
  obtain ⟨x'', x''At, subst⟩ := pointwise k' x xAt
  rw [atK] at x''At
  cases Option.some.inj x''At
  obtain ⟨k, srcAt, kept, count⟩ := filter_from (KeptBy tuple) xAt
  exact ⟨original, x, k, originalAt, srcAt, kept, count, subst⟩

/-- A kept instruction of the caller's row lands in the edited caller. -/
theorem CallEdit.kept_instr {j : Nat} {original : ssa.SsaBlock} (at_ : edit.caller.blocks.val[j]? = some original)
    {k : Nat} {x : ssa.SsaInstr} (atK : (edit.source j original)[k]? = some x) (kept : KeptBy tuple x = true) :
    ∃ row x', edit.updated.blocks.val[j]? = some row ∧
      row.instrs.val[keptBefore (KeptBy tuple) (edit.source j original) k]? = some x' ∧
      opt.ir.instr_subst_uses x edit.aliases = ok x' := by
  obtain ⟨length, _, _⟩ := edit.rows (values := fun _ => ()) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
  have inside : j < edit.updated.blocks.val.length := by
    rw [length]; exact (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨row, rowAt⟩ : ∃ row, edit.updated.blocks.val[j]? = some row := ⟨_, List.getElem?_eq_getElem inside⟩
  obtain ⟨original', originalAt', _, _, _, pointwise⟩ := edit.row_shape rowAt
  rw [at_] at originalAt'
  cases Option.some.inj originalAt'
  obtain ⟨x', at', subst⟩ := pointwise _ x (filter_at (KeptBy tuple) atK kept)
  exact ⟨row, x', rowAt, at', subst⟩

/-- **The edges of the edited caller are edges of the caller.** -/
theorem CallEdit.block_edge {x y : Nat} (edge : BlockEdge edit.updated x y) : BlockEdge edit.caller x y := by
  obtain ⟨row, at_, target⟩ := edge
  obtain ⟨original, originalAt, _, term, _, _⟩ := edit.row_shape at_
  refine ⟨original, originalAt, ?_⟩
  unfold blockTargets at target ⊢
  rcases List.mem_append.mp target with exit | arm
  · apply List.mem_append_left
    obtain ⟨x', member, found⟩ := List.mem_filterMap.mp exit
    obtain ⟨k', atK⟩ := List.getElem?_of_mem member
    obtain ⟨original', x, k, originalAt', srcAt, _, _, subst⟩ := edit.updated_instr at_ atK
    rw [originalAt] at originalAt'
    cases Option.some.inj originalAt'
    rw [(subst_shape subst).2] at found
    rcases edit.source_member (List.mem_of_getElem? srcAt) with inOriginal | ⟨atBlock, rfl⟩
    · exact List.mem_filterMap.mpr ⟨x, inOriginal, found⟩
    · have oldAt := edit.oldAt
      rw [← atBlock, originalAt] at oldAt
      cases Option.some.inj oldAt
      obtain ⟨ids, callee, _, shape⟩ := edit.onlyResult
      refine List.mem_filterMap.mpr ⟨edit.original, List.mem_of_getElem? edit.originalAt, ?_⟩
      rw [shape]
      exact found
  · apply List.mem_append_right
    rwa [armTargets_subst term] at arm

theorem CallEdit.reach {b : Nat} (reached : Reach edit.updated b) : Reach edit.caller b :=
  path_mono (fun _ _ edge => edit.block_edge edge) reached

theorem CallEdit.dom {a b : Nat} (dominates : Dom edit.caller a b) : Dom edit.updated a b := by
  rcases dominates with root | blocked
  · exact .inl root
  · exact .inr fun avoids => blocked
      (path_mono (fun _ _ step => ⟨edit.block_edge step.1, step.2⟩) avoids)

/-- The redirected call reads what the call read. -/
theorem CallEdit.new_call_uses :
    opt.ir.instr_uses edit.newCall (alloc.vec.Vec.new _) = opt.ir.instr_uses edit.original (alloc.vec.Vec.new _) := by
  obtain ⟨ids, callee, _, shape⟩ := edit.onlyResult
  rw [shape]
  rfl

/-- **The edited caller's values stay below its value count.** -/
theorem CallEdit.defs_below (below : DefsBelow edit.caller) (room : Room after) : DefsBelow edit.updated := by
  have types : edit.updated.val_types.val.length = edit.caller.val_types.val.length + arity.val := by
    rw [edit.updated_types, edit.current_shape.2.1]
    simp [edit.allocations.count]
  intro row member v defined
  obtain ⟨j, atJ⟩ := List.getElem?_of_mem member
  obtain ⟨original, originalAt, params, _, _, _⟩ := edit.row_shape atJ
  rw [types]
  have originalBelow := below original (List.mem_of_getElem? originalAt)
  rcases List.mem_append.mp defined with param | written
  · rw [params] at param
    have := originalBelow v (List.mem_append_left _ param)
    omega
  · obtain ⟨x', xMember, vIn⟩ := List.mem_flatMap.mp written
    obtain ⟨k', atK⟩ := List.getElem?_of_mem xMember
    obtain ⟨original', x, k, originalAt', srcAt, _, _, subst⟩ := edit.updated_instr atJ atK
    rw [originalAt] at originalAt'
    cases Option.some.inj originalAt'
    rw [(subst_shape subst).1] at vIn
    rcases edit.source_member (List.mem_of_getElem? srcAt) with inOriginal | ⟨_, rfl⟩
    · have := originalBelow v (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, inOriginal, vIn⟩))
      omega
    · simp only [verifierDestinations] at vIn
      obtain ⟨i, atI⟩ := List.getElem?_of_mem vIn
      have := (edit.results_fresh room atI).2
      omega

end Edit

/-- A projection reads its tuple. -/
theorem tuple_get_uses (d s : ssa.ValId) (i : U32) :
    ∃ us, opt.ir.instr_uses (.TupleGet d s i) (alloc.vec.Vec.new _) = ok us ∧ us.val = [s] := by
  obtain ⟨out, pushed, val⟩ := SubstReads.vec_push_of_lt (alloc.vec.Vec.new ssa.ValId) s (by simp [alloc.vec.Vec.new]; scalar_tac)
  exact ⟨out, pushed, by simpa [alloc.vec.Vec.new] using val⟩

/-- Substituting a projection's uses substitutes its tuple. -/
theorem subst_tuple_get_into {d s : ssa.ValId} {i : U32} {x' : ssa.SsaInstr} {table : Slice ssa.ValId}
    (rewrite : opt.ir.instr_subst_uses (.TupleGet d s i) table = ok x') :
    x' = .TupleGet d (table.val[s.val]?.getD s) i := by
  simp only [opt.ir.instr_subst_uses, RewriteSubst.lookup, bind_ok] at rewrite
  exact (Result.ok_injective rewrite).symm

/-- A recorded tuple: the reads of an instruction that is no projection of it
exist and miss it. -/
theorem Recorded.reads {g : ssa.SsaFunction} {t : ssa.ValId} {arity : U32} (recorded : Recorded g t arity)
    {row : ssa.SsaBlock} (rowMember : row ∈ g.blocks.val) {x : ssa.SsaInstr} (member : x ∈ row.instrs.val)
    (kept : KeptBy t x = true) :
    ∃ us, opt.ir.instr_uses x (alloc.vec.Vec.new _) = ok us ∧ t ∉ us.val := by
  have allowed := (recorded row rowMember).instructions x member
  unfold AllowedTupleUse at allowed
  split at allowed
  · rename_i d s i
    obtain ⟨us, listed, val⟩ := tuple_get_uses d s i
    refine ⟨us, listed, ?_⟩
    rw [val, List.mem_singleton]
    intro same
    subst same
    simp [KeptBy] at kept
  · obtain ⟨initial, collected, empty, listed, absent⟩ := allowed
    have : initial = alloc.vec.Vec.new ssa.ValId := alloc.vec.Vec.ext _ _ (by rw [empty]; rfl)
    subst this
    exact ⟨collected, listed, absent⟩

end BeamcProofs.Opt.Extracted.Sroa
