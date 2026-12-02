import BeamcProofs.Opt.FullPassSound.Licm.LoopBody
import BeamcProofs.Opt.FullPassSound.Gvn.ScanOrder

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize push_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open Extracted (loop_partial)

private abbrev Rows := alloc.vec.Vec (alloc.vec.Vec U32)

private def appears (rows : Rows) (node : Nat) (value : U32) : Prop :=
  ∃ row, rows.val[node]? = some row ∧ value ∈ row.val

def targets (node : Nat) (row : List U32) : Prop :=
  ∃ target ∈ row, target.val = node

private theorem targets_snoc (node : Nat) (row : List U32) (last : U32) :
    targets node (row ++ [last]) ↔ targets node row ∨ last.val = node := by
  simp only [targets, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨v, mem | rfl, value⟩
    · exact Or.inl ⟨v, mem, value⟩
    · exact Or.inr value
  · rintro (⟨v, mem, value⟩ | lastAt)
    · exact ⟨v, Or.inl mem, value⟩
    · exact ⟨last, Or.inr rfl, lastAt⟩

private theorem append_predecessor {rows : Rows} {dest : U32}
    {row added : alloc.vec.Vec U32} {pred queried : U32} {node : Nat}
    (current : rows.val[dest.val]? = some row)
    (appended : added.val = row.val ++ [pred]) :
    appears (rows.set (UScalar.cast .Usize dest) added) node queried ↔
      appears rows node queried ∨ (queried = pred ∧ dest.val = node) := by
  have cast : (UScalar.cast .Usize dest).val = dest.val := cast_usize dest
  unfold appears
  rw [alloc.vec.Vec.set_val_eq, cast]
  by_cases atDestination : dest.val = node
  · subst node
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp current).1, current]
    simp [appended]
  · rw [List.getElem?_set_ne atDestination]
    simp only [atDestination, and_false, or_false]

private theorem transpose_one {succs before after : Rows} {block : Usize}
    {row : alloc.vec.Vec U32}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) succs block = ok row)
    (run : opt.cfg.build_graph_loop2_loop0 succs block before 0#usize = ok after) :
    ∀ node pred, appears after node pred ↔
      appears before node pred ∨ (pred = UScalar.cast .U32 block ∧ targets node row.val) := by
  unfold opt.cfg.build_graph_loop2_loop0 at run
  refine loop_partial _
    (fun (preds, cursor) => ∀ node pred, appears preds node pred ↔
      appears before node pred ∨
        (pred = UScalar.cast .U32 block ∧ targets node (row.val.take cursor.val)))
    (fun preds => ∀ node pred, appears preds node pred ↔
      appears before node pred ∨ (pred = UScalar.cast .U32 block ∧ targets node row.val))
    ?_ _ (by simp [targets]) _ run
  rintro ⟨preds, cursor⟩ inv
  constructor
  · intro output done
    simp only [opt.cfg.build_graph_loop2_loop0.body, read, bind_ok] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i past
      cases Result.ok_injective done
      have past' : row.val.length ≤ cursor.val := by simpa using past
      simpa only [List.take_of_length_le past'] using inv
  · rintro ⟨output, next⟩ step
    simp only [opt.cfg.build_graph_loop2_loop0.body, read, bind_ok] at step
    split at step
    swap
    · cases Result.ok_injective step
    simp only [lift, bind_ok, bind_eq_ok] at step
    obtain ⟨dest, looked, ⟨present, set⟩, focus, step⟩ := step
    change Std.bind (alloc.vec.Vec.push present (UScalar.cast .U32 block)) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨grown, appended, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨advance, increment, step⟩ := step
    obtain ⟨inside, atDestination⟩ := vidx_ok _ _ _ looked
    obtain ⟨valid, atRow, rfl⟩ := vidx_mut_ok _ _ _ _ focus
    cases Result.ok_injective step
    intro node pred
    have current : preds.val[dest.val]? = some present :=
      List.getElem?_eq_some_iff.mpr ⟨by simpa only [cast_usize] using valid, by
        simpa only [cast_usize] using atRow.symm⟩
    change appears (preds.set (UScalar.cast .Usize dest) grown) node pred ↔
      appears before node pred ∨
        (pred = UScalar.cast .U32 block ∧ targets node (row.val.take next.val))
    rw [append_predecessor current (push_ok _ _ _ appended), inv,
      add1_ok _ _ increment, List.take_succ_eq_append_getElem inside, ← atDestination, targets_snoc]
    tauto

/-- Each production predecessor entry is the index of a source row
whose successor list contains the queried destination. -/
theorem production_predecessors {f : ssa.SsaFunction} {graph : opt.cfg.Cfg}
    (built : opt.cfg.build f = ok graph) (node : Nat) (pred : U32) :
    hasPredecessor graph node pred ↔ ∃ block : Usize,
      block.val < graph.succs.val.length ∧ pred = UScalar.cast .U32 block ∧
      ∃ row, graph.succs.val[block.val]? = some row ∧ targets node row.val := by
  obtain ⟨_, _, initial, _, emptyRows, run, _, _⟩ := Gvn.production_cfg_arrays built
  let earlier (cursor : Nat) := ∃ block : Usize, block.val < cursor ∧
    pred = UScalar.cast .U32 block ∧
    ∃ row, graph.succs.val[block.val]? = some row ∧ targets node row.val
  unfold opt.cfg.build_graph_loop2 at run
  change appears graph.preds node pred ↔ earlier graph.succs.val.length
  refine loop_partial _
    (fun (i, rows) => i.val ≤ graph.succs.val.length ∧ (appears rows node pred ↔ earlier i.val))
    (fun rows => appears rows node pred ↔ earlier graph.succs.val.length) ?_ _ ?_ _ run
  · rintro ⟨i, rows⟩ ⟨bounded, inv⟩
    constructor
    · intro output done
      simp only [opt.cfg.build_graph_loop2.body] at done
      split at done
      · simp [bind_eq_ok] at done
      · rename_i past
        cases Result.ok_injective done
        have atEnd : i.val = graph.succs.val.length :=
          Nat.le_antisymm bounded (Nat.le_of_not_gt (by simpa using past))
        rw [← atEnd]
        exact inv
    · rintro ⟨next, output⟩ step
      simp only [opt.cfg.build_graph_loop2.body] at step
      split at step
      swap
      · cases Result.ok_injective step
      rename_i beforeEnd
      have inside : i.val < graph.succs.val.length := by simpa using beforeEnd
      rw [bind_eq_ok] at step
      obtain ⟨updated, rowScan, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨advanced, increment, step⟩ := step
      cases Result.ok_injective step
      let row := graph.succs.val[i.val]
      have looked : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) graph.succs i =
          ok row := by
        rw [alloc.vec.Vec.index_slice_index]
        simp [alloc.vec.Vec.index_usize, row, inside]
      have found : graph.succs.val[i.val]? = some row :=
        List.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩
      have advancing := add1_ok _ _ increment
      refine ⟨by omega, ?_⟩
      rw [transpose_one looked rowScan node pred, inv, advancing]
      constructor
      · rintro (⟨b, smaller, id, atRow⟩ | ⟨id, dest⟩)
        · exact ⟨b, by omega, id, atRow⟩
        · exact ⟨i, by omega, id, row, found, dest⟩
      · rintro ⟨b, smaller, id, destRow, atRow, dest⟩
        by_cases same : b.val = i.val
        · have bi : b = i := UScalar.eq_of_val_eq same
          subst b
          have sameRow : destRow = row := Option.some.inj (atRow.symm.trans found)
          exact Or.inr ⟨id, sameRow ▸ dest⟩
        · exact Or.inl ⟨b, by omega, id, destRow, atRow, dest⟩
  · refine ⟨by simp, ?_⟩
    constructor
    · rintro ⟨row, atRow, found⟩
      rw [emptyRows row (List.mem_of_getElem? atRow)] at found
      simp at found
    · rintro ⟨b, outside, _⟩
      simp at outside

end BeamcProofs.Opt.FullPassSound.Licm
