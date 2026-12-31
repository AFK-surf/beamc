import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.Extracted.MergeBlocksAlias
/-
  The production `merge_blocks` substitution table is a GVN alias table.

  Each splice records `p := x` for a parameter `p` of the successor and the
  matching argument `x` of the predecessor's `Jump`. The predecessor row may
  already hold earlier splices, so its terminator is the original terminator of
  some other block. The induction tracks that block (`RowsFaithful`), then
  `merge_value_alias` makes every recorded entry a `Gvn.ReferenceValueAlias`
  of the verified source function.
-/

namespace BeamcProofs.Opt.Extracted.MergeBlocksEntry

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok)
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open MergeBlocksPreds

variable {World : Type}

/-! ### 1. Rows during the scan -/

/-- A row that a splice emptied. -/
def Emptied (row : ssa.SsaBlock) : Prop :=
  row.params.val = [] ∧ row.term = .Unreachable

/-- Each row keeps its source parameters or none, and ends either in
`Unreachable` or in the original terminator of itself or of an emptied row. -/
def RowsFaithful (f : ssa.SsaFunction) (rows : alloc.vec.Vec ssa.SsaBlock) : Prop :=
  rows.val.length = f.blocks.val.length ∧
  ∀ (r : Nat) (row : ssa.SsaBlock), rows.val[r]? = some row →
    (row.params.val = [] ∨ ∃ blk : ssa.SsaBlock, f.blocks.val[r]? = some blk ∧ row.params = blk.params) ∧
    (row.term = .Unreachable ∨ ∃ (o : Nat) (blk : ssa.SsaBlock), f.blocks.val[o]? = some blk ∧
      row.term = blk.term ∧ (o = r ∨ ∃ gone : ssa.SsaBlock, rows.val[o]? = some gone ∧ Emptied gone))

theorem RowsFaithful.initial (f : ssa.SsaFunction) : RowsFaithful f f.blocks := by
  refine ⟨rfl, fun r row atRow => ⟨.inr ⟨row, atRow, rfl⟩, .inr ⟨r, row, atRow, rfl, .inl rfl⟩⟩⟩

private theorem same_length {before after : List ssa.SsaBlock} {a b : Nat}
    (aInside : a < before.length) (bInside : b < before.length)
    (aAfter : a < after.length) (bAfter : b < after.length)
    (other : ∀ j, a ≠ j → b ≠ j → after[j]? = before[j]?) : after.length = before.length := by
  apply Nat.le_antisymm
  · by_contra longer
    have outside : before[before.length]? = none := by simp
    have := other before.length (by omega) (by omega)
    rw [outside] at this
    exact absurd this (by rw [List.getElem?_eq_getElem (by omega)]; simp)
  · by_contra shorter
    have outside : after[after.length]? = none := by simp
    have := other after.length (by omega) (by omega)
    rw [outside] at this
    exact absurd this.symm (by rw [List.getElem?_eq_getElem (by omega)]; simp)

theorem RowsFaithful.join {f : ssa.SsaFunction} {before after : alloc.vec.Vec ssa.SsaBlock}
    {a : Usize} {oldTable newTable : alloc.vec.Vec ssa.ValId}
    (held : RowsFaithful f before) (edit : MergeBlocks.Join before after a oldTable newTable) :
    RowsFaithful f after := by
  obtain ⟨length, rows⟩ := held
  have aInside := (List.getElem?_eq_some_iff.mp edit.beforePred).1
  have bInside := (List.getElem?_eq_some_iff.mp edit.beforeSucc).1
  have aAfter := (List.getElem?_eq_some_iff.mp edit.afterPred).1
  have bAfter := (List.getElem?_eq_some_iff.mp edit.afterSucc).1
  have sameLength := same_length aInside bInside aAfter bAfter edit.other
  refine ⟨sameLength.trans length, fun r row atRow => ?_⟩
  -- Emptied rows of the earlier table stay emptied, or become the new `b`.
  have keepGone : ∀ o : Nat, (∃ gone : ssa.SsaBlock, before.val[o]? = some gone ∧ Emptied gone) →
      ∃ gone : ssa.SsaBlock, after.val[o]? = some gone ∧ Emptied gone := by
    rintro o ⟨gone, atGone, emptied⟩
    by_cases atB : o = edit.b.val
    · subst atB
      exact ⟨_, edit.afterSucc, rfl, rfl⟩
    by_cases atPred : o = a.val
    · subst atPred
      cases Option.some.inj (atGone.symm.trans edit.beforePred)
      have term := emptied.2
      rw [edit.jump] at term
      cases term
    · exact ⟨gone, (edit.other o (Ne.symm atPred) (Ne.symm atB)).trans atGone, emptied⟩
  by_cases rowB : r = edit.b.val
  · subst rowB
    cases Option.some.inj (atRow.symm.trans edit.afterSucc)
    exact ⟨.inl rfl, .inl rfl⟩
  by_cases rowA : r = a.val
  · subst rowA
    cases Option.some.inj (atRow.symm.trans edit.afterPred)
    obtain ⟨predParams, _⟩ := rows _ _ edit.beforePred
    obtain ⟨_, succTerm⟩ := rows _ _ edit.beforeSucc
    refine ⟨?_, ?_⟩
    · rw [edit.params]; exact predParams
    · rw [edit.terminator]
      rcases succTerm with unreachable | ⟨o, blk, atO, term, origin⟩
      · exact .inl unreachable
      · refine .inr ⟨o, blk, atO, term, .inr ?_⟩
        rcases origin with rfl | gone
        · exact ⟨_, edit.afterSucc, rfl, rfl⟩
        · exact keepGone o gone
  · have unchanged := (edit.other r (Ne.symm rowA) (Ne.symm rowB)).symm.trans atRow
    obtain ⟨params, term⟩ := rows r row unchanged
    refine ⟨params, ?_⟩
    rcases term with unreachable | ⟨o, blk, atO, term, origin⟩
    · exact .inl unreachable
    · refine .inr ⟨o, blk, atO, term, ?_⟩
      rcases origin with rfl | gone
      · exact .inl rfl
      · exact .inr (keepGone o gone)

/-! ### 2. The binding loop -/

/-- The binding loop of one splice keeps an alias table sound when every
parameter is an alias of its argument. -/
theorem binding_scoped {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World}
    {old new args params : alloc.vec.Vec ssa.ValId}
    (prior : ScopedAliases code runtime old.deref)
    (run : opt.rewrite.merge_blocks_loop0_loop0_loop0 old args params 0#usize = ok new)
    (each : ∀ (k : Nat) (p x : ssa.ValId), params.val[k]? = some p → args.val[k]? = some x →
      f.val_types.val[p.val]? = f.val_types.val[x.val]? ∧ ReferenceValueAlias code runtime p x) :
    ScopedAliases code runtime new.deref := by
  unfold opt.rewrite.merge_blocks_loop0_loop0_loop0 at run
  refine loop_success _
    (fun (s : alloc.vec.Vec ssa.ValId × Usize) => ScopedAliases code runtime s.1.deref)
    (fun (r : alloc.vec.Vec ssa.ValId) => ScopedAliases code runtime r.deref)
    ?_ ?_ _ _ prior run
  · rintro ⟨current, k⟩ next held step
    simp only [opt.rewrite.merge_blocks_loop0_loop0_loop0.body] at step
    change (if k < alloc.vec.Vec.len params then _ else _) = _ at step
    split at step
    · obtain ⟨x, readArg, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨argInside, rfl⟩ := vidx_ok _ _ _ readArg
      obtain ⟨p, readParam, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨paramInside, rfl⟩ := vidx_ok _ _ _ readParam
      simp only [lift, bind_ok] at step
      obtain ⟨⟨_, back⟩, opened, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ opened
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      obtain ⟨types, related⟩ := each k.val _ _ (List.getElem?_eq_getElem paramInside)
        (List.getElem?_eq_getElem argInside)
      exact held.set types related
    · cases Result.ok_injective step
  · rintro ⟨current, k⟩ out held done
    simp only [opt.rewrite.merge_blocks_loop0_loop0_loop0.body] at done
    change (if k < alloc.vec.Vec.len params then _ else _) = _ at done
    split at done
    · simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      exact held

/-! ### 3. The production table -/

/-- A verified `Jump` passes arguments of its parameters' value types. -/
private theorem jump_types {f : ssa.SsaFunction} (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f)
    {o : Nat} {blk dst : ssa.SsaBlock} {target : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (atO : f.blocks.val[o]? = some blk) (jump : blk.term = .Jump target args)
    (atDst : f.blocks.val[target.val]? = some dst) {k : Nat} {p x : ssa.ValId}
    (param : dst.params.val[k]? = some p) (arg : args.val[k]? = some x) :
    f.val_types.val[p.val]? = f.val_types.val[x.val]? := by
  obtain ⟨_, blocksOk⟩ := accepted.struct
  have oInside := (List.getElem?_eq_some_iff.mp atO).1
  have termOk := (blocksOk o oInside).1
  rw [(List.getElem?_eq_some_iff.mp atO).2, jump] at termOk
  obtain ⟨dstInside, lengths, types⟩ := termOk
  have dstEq : f.blocks.val[target.val] = dst := Option.some.inj
    ((List.getElem?_eq_getElem dstInside).symm.trans atDst)
  obtain ⟨kParam, rfl⟩ := List.getElem?_eq_some_iff.mp param
  obtain ⟨kArg, rfl⟩ := List.getElem?_eq_some_iff.mp arg
  obtain ⟨argSlot, paramSlot, same⟩ := types k kArg (by rw [dstEq]; exact kParam)
  simp only [dstEq] at paramSlot same
  rw [List.getElem?_eq_getElem paramSlot, List.getElem?_eq_getElem argSlot]
  exact congrArg some same.symm

/-- **Merge substitution table.** For an actual `opt.rewrite.merge_blocks` run
on a verified function, every entry of the production substitution table is a
GVN reference alias with the same value type. -/
theorem merge_scoped_aliases {program : Program} {f output : ssa.SsaFunction} {count : U32}
    {base : Nat} (code : ReferenceFunctionCode program f base)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (run : opt.rewrite.merge_blocks f = ok (count, output))
    (plan : MergeBlocks.Output f output count) (runtime : Runtime World) :
    ScopedAliases code runtime plan.table.deref := by
  suffices held : ∀ {rows : alloc.vec.Vec ssa.SsaBlock} {merged : U32} {table : alloc.vec.Vec ssa.ValId},
      MergeBlocks.History plan.preds (f.blocks, 0#u32, plan.initial) (rows, merged, table) →
      RowsFaithful f rows ∧ ScopedAliases code runtime table.deref from
    (held plan.history).2
  intro rows merged table history
  generalize hStart : ((f.blocks, 0#u32, plan.initial) : alloc.vec.Vec ssa.SsaBlock × U32 × alloc.vec.Vec ssa.ValId) = start at history
  generalize hFinish : ((rows, merged, table) : alloc.vec.Vec ssa.SsaBlock × U32 × alloc.vec.Vec ssa.ValId) = finish at history
  induction history generalizing rows merged table with
  | refl =>
    subst hStart
    cases hFinish
    exact ⟨RowsFaithful.initial f, ScopedAliases.initial plan.identity⟩
  | @join before after _ _ oldTable newTable a past edit nonEntry oneIncoming _ ih =>
    cases hFinish
    obtain ⟨faithful, aliases⟩ := ih rfl
    refine ⟨faithful.join edit, binding_scoped aliases edit.binding ?_⟩
    intro k p x param arg
    obtain ⟨_, rows⟩ := faithful
    obtain ⟨succParams, _⟩ := rows _ _ edit.beforeSucc
    obtain ⟨_, predTerm⟩ := rows _ _ edit.beforePred
    rcases succParams with empty | ⟨blkB, atB, sameParams⟩
    · rw [empty] at param; cases param
    rw [sameParams] at param
    rcases predTerm with unreachable | ⟨o, blkO, atO, term, origin⟩
    · rw [edit.jump] at unreachable; cases unreachable
    have jump : blkO.term = .Jump (UScalar.cast .U32 edit.b) edit.args := by
      rw [← term, edit.jump]
    have named : (UScalar.cast .U32 edit.b).val = edit.b.val := edit.indexVal
    have distinct : o ≠ edit.b.val := by
      rintro rfl
      rcases origin with same | ⟨gone, atGone, emptied⟩
      · exact edit.distinct same.symm
      · cases Option.some.inj (atGone.symm.trans edit.beforeSucc)
        have none_ := emptied.1
        rw [sameParams] at none_
        rw [none_] at param
        cases param
    have hb : edit.b.val < plan.preds.val.length := (List.getElem?_eq_some_iff.mp oneIncoming).1
    have one : (plan.preds.val[edit.b.val]'hb).val = 1 := by
      have := (List.getElem?_eq_some_iff.mp oneIncoming).2
      rw [this]; rfl
    have nonzero : edit.b.val ≠ 0 := fun zero => nonEntry (UScalar.eq_of_val_eq zero)
    have atTarget : f.blocks.val[(UScalar.cast .U32 edit.b).val]? = some blkB := named ▸ atB
    exact ⟨(jump_types accepted atO jump atTarget param arg),
      merge_value_alias code accepted fits edgesFit run plan.predCounts hb one nonzero atO jump named atB
        distinct param arg runtime⟩

end BeamcProofs.Opt.Extracted.MergeBlocksEntry
