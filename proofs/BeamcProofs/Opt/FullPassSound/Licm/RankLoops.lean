import BeamcProofs.Opt.FullPassSound.Licm.LoopCoupling

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open InterfProofs (spec_iff_ok)
open BeamcProofs.Ssa (bind_eq_ok)

private abbrev Words := alloc.vec.Vec U32
private abbrev WordIndex := core.slice.index.SliceIndexUsizeSlice U32

/-- An indexed read in the explicitly reversed block order is the same
as the reversed-index read used by the segmented solver. -/
theorem reverse_order_read {post order : Words} (reverse : order.val = post.val.reverse)
    {index : Usize} (inside : index < order.len) :
    ∃ last reversed : Usize,
      post.len - 1#usize = ok last ∧ last - index = ok reversed ∧
      alloc.vec.Vec.index WordIndex post reversed = alloc.vec.Vec.index WordIndex order index := by
  have width : order.val.length = post.val.length := by rw [reverse, List.length_reverse]
  have slot : index.val < post.val.length := by
    have atOrder : index.val < order.val.length := inside
    rwa [width] at atOrder
  obtain ⟨last, checked, _⟩ := (spec_iff_ok _ _).mp
    (Usize.sub_spec (x := post.len) (y := 1#usize) (by
      change 1 ≤ post.val.length
      omega))
  have positioned : post.val.length = last.val + 1 := by
    have arithmetic := UScalar.sub_equiv post.len 1#usize
    rw [checked] at arithmetic
    simp at arithmetic
    exact arithmetic.2.1
  obtain ⟨rev, read, _⟩ := (spec_iff_ok _ _).mp
    (Usize.sub_spec (x := last) (y := index) (by
      omega))
  have atRev : rev.val = post.val.length - 1 - index.val := by
    have arithmetic := UScalar.sub_equiv last index
    rw [read] at arithmetic
    simp at arithmetic
    omega
  refine ⟨last, rev, checked, read, ?_⟩
  have actual : post.val[rev.val]? = order.val[index.val]? := by
    rw [reverse, List.getElem?_reverse slot, atRev]
  have inRev : rev.val < post.val.length := by omega
  have inOrder : index.val < order.val.length := inside
  obtain ⟨old, oldRead, oldVal⟩ := (spec_iff_ok _ _).mp (alloc.vec.Vec.index_usize_spec post rev inRev)
  obtain ⟨new, newRead, newVal⟩ := (spec_iff_ok _ _).mp (alloc.vec.Vec.index_usize_spec order index inOrder)
  rw [List.getElem?_eq_getElem inRev, List.getElem?_eq_getElem inOrder] at actual
  have same : old = new := oldVal.trans ((Option.some.inj actual).trans newVal.symm)
  simp only [alloc.vec.Vec.index_slice_index, oldRead, newRead, same]

theorem production_block_reverse_indices {rpo initial output : Words} {begin : Usize}
    (unique : rpo.val.Nodup)
    (run : opt.cfg.build_graph_loop3 rpo initial begin = ok output) :
    output.val.length = initial.val.length ∧
    (∀ node : U32, node ∉ rpo.val → output.val[node.val]? = initial.val[node.val]?) ∧
    ∀ rank : Nat, begin.val ≤ rank → rank < rpo.val.length → ∀ node : U32,
      rpo.val[rank]? = some node →
      (output.val[node.val]?).map UScalar.val = some (rank % 2 ^ 32) := by
  let good (table : Words) (cursor : Nat) :=
    begin.val ≤ cursor ∧ table.val.length = initial.val.length ∧
    (∀ node : U32, node ∉ rpo.val → table.val[node.val]? = initial.val[node.val]?) ∧
    ∀ rank : Nat, begin.val ≤ rank → rank < cursor → ∀ node : U32,
      rpo.val[rank]? = some node →
      (table.val[node.val]?).map UScalar.val = some (rank % 2 ^ 32)
  unfold opt.cfg.build_graph_loop3 at run
  refine Extracted.loop_partial _
    (fun (table, i) => good table i.val)
    (fun out => out.val.length = initial.val.length ∧
      (∀ node : U32, node ∉ rpo.val → out.val[node.val]? = initial.val[node.val]?) ∧
      ∀ rank : Nat, begin.val ≤ rank → rank < rpo.val.length → ∀ node : U32,
        rpo.val[rank]? = some node →
        (out.val[node.val]?).map UScalar.val = some (rank % 2 ^ 32))
    ?_ _ ⟨le_rfl, rfl, fun _ _ => rfl, fun _ lo hi => (Nat.not_lt_of_ge lo hi).elim⟩ _ run
  rintro ⟨table, i⟩ ⟨began, sized, untouched, recorded⟩
  constructor
  · intro out done
    simp only [opt.cfg.build_graph_loop3.body] at done
    split at done
    · simp [bind_eq_ok, lift, bind_ok] at done
    · rename_i outside
      cases ControlFlow.done.inj (Result.ok_injective done)
      have closed : rpo.val.length ≤ i.val := by
        simpa only [alloc.vec.Vec.len_val] using Nat.le_of_not_gt outside
      exact ⟨sized, untouched, fun rank lo hi node atNode =>
        recorded rank lo (hi.trans_le closed) node atNode⟩
  · rintro ⟨nextTable, nextI⟩ step
    simp only [opt.cfg.build_graph_loop3.body] at step
    split at step
    · rename_i inside
      simp only [bind_eq_ok, lift, bind_ok] at step
      obtain ⟨node, nodeRead, ⟨_, put⟩, slot, step⟩ := step
      obtain ⟨later, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inTable, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ slot
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨inRpo, atNode⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ nodeRead
      have nodeAt : rpo.val[i.val]? = some node := by
        rw [List.getElem?_eq_getElem inRpo, ← atNode]
      have nextAt := BeamcProofs.Ssa.add1_ok _ _ advanced
      have tableIdx : (UScalar.cast .Usize node).val = node.val := BeamcProofs.Ssa.cast_usize node
      have nodeIn : node.val < table.val.length := tableIdx ▸ inTable
      have castVal : (UScalar.cast .U32 i).val = i.val % 2 ^ 32 := by
        rw [UScalar.cast_val_eq]; rfl
      refine ⟨by omega, by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using sized, ?_, ?_⟩
      · intro other missing
        have ne : node.val ≠ other.val := fun eq =>
          missing (UScalar.eq_of_val_eq eq ▸ List.mem_of_getElem? nodeAt)
        rw [alloc.vec.Vec.set_val_eq, tableIdx, List.getElem?_set_ne ne]
        exact untouched other missing
      · intro rank lo hi other otherAt
        by_cases same : rank = i.val
        · subst rank
          have eq := Option.some.inj (nodeAt.symm.trans otherAt)
          subst other
          rw [alloc.vec.Vec.set_val_eq, tableIdx, List.getElem?_set_self nodeIn, Option.map_some,
            castVal]
        · have otherNe : node.val ≠ other.val := by
            intro eq
            have sameNode : node = other := UScalar.eq_of_val_eq eq
            subst other
            have h1 := List.getElem?_eq_some_iff.mp nodeAt
            have h2 := List.getElem?_eq_some_iff.mp otherAt
            have finEq : (⟨i.val, h1.1⟩ : Fin rpo.val.length) = ⟨rank, h2.1⟩ := by
              apply List.nodup_iff_injective_getElem.mp unique
              exact h1.2.trans h2.2.symm
            exact same (congrArg Fin.val finEq).symm
          rw [alloc.vec.Vec.set_val_eq, tableIdx, List.getElem?_set_ne otherNe]
          exact recorded rank lo (by omega) other otherAt
    · simp at step

end BeamcProofs.Opt.FullPassSound.Licm
