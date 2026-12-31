import BeamcProofs.Opt.Extracted.UnboxKinds

namespace BeamcProofs.Opt.Extracted.Unbox

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize push_ok)
open Specret (Blocks read_row open_row written_row)
open BeamcCore.Opt.NothrowProofs (resize_ok resize_new_val)

theorem false_mask_row {blocks : Blocks} {b j n : Usize} {before after : Masks}
    (run : opt.unbox.unbox_floats_loop3.body blocks n b before = ok (.cont (j, after))) :
    ∃ row mask, blocks.val[b.val]? = some row ∧ mask.val = List.replicate row.params.val.length false ∧
      after.val = before.val ++ [mask] := by
  simp only [opt.unbox.unbox_floats_loop3.body] at run
  split at run
  · obtain ⟨row, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨mask, allocated, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    obtain ⟨other, resized, content⟩ := resize_ok core.clone.CloneBool
      (alloc.vec.Vec.new Bool) row.params.len false rfl
    have same := Result.ok_injective (allocated.symm.trans resized)
    subst other
    rw [resize_new_val, alloc.vec.Vec.len_val] at content
    exact ⟨row, mask, read_row indexed, content, push_ok _ _ _ pushed⟩
  · cases Result.ok_injective run

structure MaskWrite (i : Usize) (defs : alloc.vec.Vec opt.cfg.DefSite) (kinds : Kinds)
    (cf : opt.util.BitSet) (before after : Masks) where
  block : U32
  position : U32
  selected : opt.util.BitSet.contains cf i = ok true
  classified : kinds.val[i.val]? = some .Param
  definition : defs.val[i.val]? = some (.Param block position)
  old : alloc.vec.Vec Bool
  new : alloc.vec.Vec Bool
  oldAt : before.val[block.val]? = some old
  newAt : after.val[block.val]? = some new
  bits : new.val = old.val.set position.val true
  marked : new.val[position.val]? = some true
  rows : after.val = before.val.set block.val new

/-- A mask write is made at the destination block and parameter index
reported by the original definition table. Other entries are preserved. -/
theorem write_mask_row {n i j : Usize} {defs : alloc.vec.Vec opt.cfg.DefSite} {kinds : Kinds} {cf : opt.util.BitSet}
    {before after : Masks}
    (run : opt.unbox.unbox_floats_loop4.body n defs kinds cf i before = ok (.cont (j, after))) :
    after = before ∨ Nonempty (MaskWrite i defs kinds cf before after) := by
  simp only [opt.unbox.unbox_floats_loop4.body, lift, bind_ok] at run
  split at run
  · obtain ⟨member, selected, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, edit, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    cases member <;> simp only [Bool.false_eq_true, ↓reduceIte] at edit
    · exact .inl (Result.ok_injective edit).symm
    · obtain ⟨kind, classified, edit⟩ := (bind_eq_ok _ _ _).mp edit
      rw [kind_param_eq, bind_ok] at edit
      cases kind <;> simp only [Bool.false_eq_true, ↓reduceIte] at edit
      all_goals try solve | exact .inl (Result.ok_injective edit).symm
      obtain ⟨definition, read, edit⟩ := (bind_eq_ok _ _ _).mp edit
      cases definition
      all_goals try solve | exact .inl (Result.ok_injective edit).symm
      rename_i block position
      obtain ⟨⟨old, _⟩, opened, edit⟩ := (bind_eq_ok _ _ _).mp edit
      change (if UScalar.cast .Usize position < old.len then _ else _) = _ at edit
      split at edit
      · obtain ⟨⟨_, put⟩, set, edit⟩ := (bind_eq_ok _ _ _).mp edit
        cases Result.ok_injective edit
        have oldAt := (open_row opened).1
        have newAt := written_row (new := put true) opened
        have marked := written_row (new := true) set
        obtain ⟨_, rfl⟩ := open_row opened
        obtain ⟨_, rfl⟩ := open_row set
        refine .inr ⟨⟨block, position, selected, read_row classified, read_row read, old, _,
          by simpa only [cast_usize] using oldAt, by simpa only [cast_usize] using newAt, ?_,
          by simpa only [cast_usize] using marked, ?_⟩⟩
        · simp only [alloc.vec.Vec.set_val_eq, cast_usize]
        · simp only [alloc.vec.Vec.set_val_eq, cast_usize]
      · cases Result.ok_injective edit
        left
        obtain ⟨atOld, rfl⟩ := open_row opened
        apply alloc.vec.Vec.ext
        rw [alloc.vec.Vec.set_val_eq]
        obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp atOld
        rw [← same]
        exact List.set_getElem_self inside
  · cases Result.ok_injective run

end BeamcProofs.Opt.Extracted.Unbox
