import BeamcProofs.Opt.FullPassSound.Licm.RankLoops
import BeamcProofs.Opt.FullPassSound.Gvn.Predecessors

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open Gvn (RowWidth)

private abbrev Words := alloc.vec.Vec U32

theorem block_child_fill_shared {post reversed : Words} (reverse : reversed.val = post.val.reverse)
    {parents cursors initial output : Words} {rank : Usize}
    (run : opt.cfg.build_graph_loop8 cursors reversed rank parents initial = ok output) :
    opt.cfg.dom_intervals_loop8 post post.len rank cursors parents initial = ok output := by
  unfold opt.cfg.build_graph_loop8 at run
  unfold opt.cfg.dom_intervals_loop8
  let agrees (block : Words × Usize × Words) (part : Usize × Words × Words) :=
    part = (block.2.1, block.1, block.2.2)
  have sameLen : reversed.len = post.len := by
    apply UScalar.eq_of_val_eq
    change reversed.val.length = post.val.length
    rw [reverse, List.length_reverse]
  refine loop_follows _ _ agrees ?_ ?_ rfl run
  · rintro ⟨cursor, i, children⟩ _ ⟨nextCursor, nextIndex, nextChildren⟩ rfl step
    simp only [opt.cfg.build_graph_loop8.body] at step
    simp only [opt.cfg.dom_intervals_loop8.body]
    split at step
    · rename_i valid
      have inPost : i < post.len := sameLen ▸ valid
      obtain ⟨last, index, endAt, backAt, lookup⟩ := reverse_order_read reverse valid
      simp only [ite_eq_left inPost, endAt, bind_ok, backAt, lookup]
      simp only [lift, bind_ok, bind_eq_ok] at step
      obtain ⟨node, nodeAt, parent, parentAt, ⟨fill, kids⟩, stored, step⟩ := step
      change Std.bind (i + 1#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨next, advanced, step⟩ := step
      have states := ControlFlow.cont.inj (Result.ok_injective step)
      refine ⟨(next, fill, kids), ?_, congrArg (fun v : Words × Usize × Words =>
        (v.2.1, v.1, v.2.2)) states⟩
      simp only [nodeAt, parentAt, lift, bind_ok, stored, advanced]; rfl
    · simp at step
  · rintro ⟨cursor, i, children⟩ _ out rfl step
    simp only [opt.cfg.build_graph_loop8.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i done
      have complete : ¬ i < post.len := sameLen ▸ done
      cases ControlFlow.done.inj (Result.ok_injective step)
      simp only [opt.cfg.dom_intervals_loop8.body, ite_eq_right complete]

private theorem read_word {words : Words} {i : Usize} {value : U32}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) words i = ok value) :
    words.val[i.val]? = some value := by
  obtain ⟨inside, atI⟩ := vidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem inside, ← atI]

private theorem add_word {x y sum : U32} (added : x + y = ok sum) :
    sum.val = x.val + y.val := by
  have spec := UScalar.add_equiv x y
  rw [added] at spec
  simpa using spec.2.1

theorem block_child_starts {total start : Usize} {counts starts : Words}
    (run : opt.cfg.build_graph_loop6 total start counts = ok starts) :
    starts.val.length = counts.val.length ∧
    ∀ row, start.val ≤ row → row < total.val → RowWidth counts starts row := by
  let good (cursor : Nat) (offsets : Words) :=
    start.val ≤ cursor ∧ offsets.val.length = counts.val.length ∧
    (∀ index, cursor < index → offsets.val[index]? = counts.val[index]?) ∧
    ∀ row, start.val ≤ row → row < cursor → RowWidth counts offsets row
  unfold opt.cfg.build_graph_loop6 at run
  refine Extracted.loop_partial _ (fun (i, offsets) => good i.val offsets)
    (fun out => out.val.length = counts.val.length ∧
      ∀ row, start.val ≤ row → row < total.val → RowWidth counts out row) ?_
    _ ⟨Nat.le_refl _, rfl, by simp, fun _ low high => (Nat.not_lt_of_ge low high).elim⟩ _ run
  rintro ⟨cursor, offsets⟩ ⟨beginAt, sized, untouched, complete⟩
  constructor
  · intro output done
    simp only [opt.cfg.build_graph_loop6.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i outside
      cases ControlFlow.done.inj (Result.ok_injective done)
      have finished : total.val ≤ cursor.val := Nat.le_of_not_gt outside
      exact ⟨sized, fun row low high => complete row low (high.trans_le finished)⟩
  · rintro ⟨later, output⟩ more
    simp only [opt.cfg.build_graph_loop6.body] at more
    split at more
    · simp only [bind_eq_ok] at more
      obtain ⟨first, firstRead, next, advanced, ⟨width, put⟩, widthRead, more⟩ := more
      change Std.bind (width + first) _ = _ at more
      rw [bind_eq_ok] at more
      obtain ⟨stop, added, more⟩ := more
      obtain ⟨slotValid, widthAt, rfl⟩ := vidx_mut_ok _ _ _ _ widthRead
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
      have nextAt := add1_ok _ _ advanced
      have offsetBefore := read_word firstRead
      have countAt : counts.val[next.val]? = some width := by
        rw [← untouched next.val (by omega), List.getElem?_eq_getElem slotValid, ← widthAt]
      have startUnchanged : (offsets.set next stop).val[cursor.val]? = some first := by
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : next.val ≠ cursor.val)]
        exact offsetBefore
      refine ⟨by omega, by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using sized, ?_, ?_⟩
      · intro index future
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : next.val ≠ index)]
        exact untouched index (by omega)
      · intro row lower upper count read
        by_cases current : row = cursor.val
        · subst row
          rw [← nextAt, countAt] at read
          obtain rfl := Option.some.inj read
          refine ⟨first, stop, startUnchanged, ?_, ?_⟩
          · rw [alloc.vec.Vec.set_val_eq, ← nextAt, List.getElem?_set_self slotValid]
          · simpa only [Nat.add_comm] using add_word added
        · obtain ⟨lo, hi, loAt, hiAt, correct⟩ := complete row lower (by omega) count read
          refine ⟨lo, hi, ?_, ?_, correct⟩
          · rwa [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : next.val ≠ row)]
          · rwa [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : next.val ≠ row + 1)]
    · simp at more

theorem block_child_cursors {total start : Usize} {starts initial output : Words}
    (run : opt.cfg.build_graph_loop7 total initial start starts = ok output) :
    ∀ row, start.val ≤ row → row < total.val → output.val[row]? = starts.val[row]? := by
  let good (cursor : Nat) (fill : Words) :=
    start.val ≤ cursor ∧ ∀ row, start.val ≤ row → row < cursor → fill.val[row]? = starts.val[row]?
  unfold opt.cfg.build_graph_loop7 at run
  refine Extracted.loop_partial _ (fun (fill, i) => good i.val fill)
    (fun out => ∀ row, start.val ≤ row → row < total.val → out.val[row]? = starts.val[row]?)
    ?_ _ ⟨Nat.le_refl _, fun _ low high => (Nat.not_lt_of_ge low high).elim⟩ _ run
  rintro ⟨fill, cursor⟩ ⟨began, known⟩
  constructor
  · intro out done
    simp only [opt.cfg.build_graph_loop7.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i outside
      cases ControlFlow.done.inj (Result.ok_injective done)
      have finished : total.val ≤ cursor.val := Nat.le_of_not_gt outside
      exact fun row low high => known row low (high.trans_le finished)
  · rintro ⟨out, next⟩ more
    simp only [opt.cfg.build_graph_loop7.body] at more
    split at more
    · rw [bind_eq_ok] at more
      obtain ⟨label, read, more⟩ := more
      rw [bind_eq_ok] at more
      obtain ⟨⟨_, put⟩, slot, more⟩ := more
      change Std.bind (cursor + 1#usize) _ = _ at more
      rw [bind_eq_ok] at more
      obtain ⟨later, advanced, more⟩ := more
      obtain ⟨inside, _, rfl⟩ := vidx_mut_ok _ _ _ _ slot
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
      have atNext := add1_ok _ _ advanced
      refine ⟨by omega, ?_⟩
      intro row lower upper
      rw [alloc.vec.Vec.set_val_eq]
      by_cases current : row = cursor.val
      · subst row
        rw [List.getElem?_set_self inside, read_word read]
      · rw [List.getElem?_set_ne (Ne.symm current)]
        exact known row lower (by omega)
    · simp at more

end BeamcProofs.Opt.FullPassSound.Licm
