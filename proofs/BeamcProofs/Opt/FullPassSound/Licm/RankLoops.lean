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

theorem block_child_count_shared {post reversed : Words} (reverse : reversed.val = post.val.reverse)
    (parents counts : Words) (rank : Usize) :
    opt.cfg.build_graph_loop5 reversed rank parents counts =
      opt.cfg.dom_intervals_loop6 post post.len rank parents counts := by
  unfold opt.cfg.build_graph_loop5 opt.cfg.dom_intervals_loop6
  congr 1
  funext ⟨index, counts⟩
  simp only [opt.cfg.build_graph_loop5.body, opt.cfg.dom_intervals_loop6.body]
  have sameLen : reversed.len = post.len := by
    apply UScalar.eq_of_val_eq
    change reversed.val.length = post.val.length
    rw [reverse, List.length_reverse]
  by_cases valid : index < reversed.len
  · have inPost : index < post.len := sameLen ▸ valid
    simp only [ite_eq_left valid, ite_eq_left inPost]
    obtain ⟨last, atIndex, ends, offset, agrees⟩ := reverse_order_read reverse valid
    rw [ends, bind_ok, offset, bind_ok, agrees]
  · have outside : ¬ index < post.len := sameLen ▸ valid
    simp only [ite_eq_right valid, ite_eq_right outside]

theorem block_rank_loop_shared {post reversed : Words} (reverse : reversed.val = post.val.reverse)
    (indices : Words) (rank : Usize) :
    opt.cfg.build_graph_loop3 reversed indices rank =
      opt.cfg.dom_intervals_loop1 post post.len indices rank := by
  unfold opt.cfg.build_graph_loop3 opt.cfg.dom_intervals_loop1
  congr 1
  funext ⟨indices, index⟩
  simp only [opt.cfg.build_graph_loop3.body, opt.cfg.dom_intervals_loop1.body]
  have sameLen : reversed.len = post.len := by
    apply UScalar.eq_of_val_eq
    change reversed.val.length = post.val.length
    rw [reverse, List.length_reverse]
  by_cases valid : index < reversed.len
  · have inPost : index < post.len := sameLen ▸ valid
    simp only [ite_eq_left valid, ite_eq_left inPost]
    obtain ⟨last, atIndex, ends, offset, agrees⟩ := reverse_order_read reverse valid
    rw [ends, bind_ok, offset, bind_ok, agrees]
  · have outside : ¬ index < post.len := sameLen ▸ valid
    simp only [ite_eq_right valid, ite_eq_right outside]

/-- Both solvers scan the same predecessor row, using different
representations of its cursor. This form places one row at offset zero. -/
theorem block_predecessor_row_shared
    {preds : alloc.vec.Vec Words} {row starts indices parents : Words}
    {block : Usize} {count : U32}
    (atRow : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Words) preds block = ok row)
    (readCount : alloc.vec.Vec.index WordIndex starts 1#usize = ok count)
    (size : count.val = row.val.length) (choice : U32) (cursor : Usize) :
    opt.cfg.build_graph_loop4_loop0_loop0 preds indices parents block choice cursor =
      opt.cfg.dom_intervals_loop5_loop0_loop0 indices starts row parents 0#usize choice cursor := by
  unfold opt.cfg.build_graph_loop4_loop0_loop0 opt.cfg.dom_intervals_loop5_loop0_loop0
  congr 1
  funext ⟨candidate, index⟩
  simp only [opt.cfg.build_graph_loop4_loop0_loop0.body, opt.cfg.dom_intervals_loop5_loop0_loop0.body,
    atRow, bind_ok]
  have next : (0#usize : Usize) + 1#usize = ok 1#usize := by
    obtain ⟨sum, ran, _⟩ := (spec_iff_ok _ _).mp
      (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have sumAt := BeamcProofs.Ssa.add1_ok _ _ ran
    have equal : sum = 1#usize := by
      apply UScalar.eq_of_val_eq
      simpa only [UScalar.ofNatCore_val_eq, Nat.zero_add] using sumAt
    exact ran.trans (congrArg Result.ok equal)
  rw [next, bind_ok, readCount, bind_ok]
  simp only [lift, bind_ok]
  have width : UScalar.cast .Usize count = row.len := by
    apply UScalar.eq_of_val_eq
    simpa only [BeamcProofs.Ssa.cast_usize, alloc.vec.Vec.len_val] using size
  rw [width]

end BeamcProofs.Opt.FullPassSound.Licm
