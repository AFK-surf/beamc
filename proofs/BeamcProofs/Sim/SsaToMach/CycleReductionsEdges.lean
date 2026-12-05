import BeamcProofs.Sim.SsaToMach.CycleReductionsCounting
import BeamcProofs.Sim.SsaToMach.CycleReductionsKahn

namespace BeamcProofs.Sim.SsaToMach.CycleReductions

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok cast_usize)
open BeamcProofs.Opt.Extracted (loop_partial)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

private abbrev Counts := alloc.vec.Vec U32

private theorem find_at {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨within, found⟩ := vidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem within, ← found]

private theorem add_value {a b out : U32} (run : a + b = ok out) :
    out.val = a.val + b.val := by
  have arithmetic := UScalar.add_equiv a b
  rw [run] at arithmetic
  simp at arithmetic
  omega

private theorem outgoing_append (l r : List EdgeRow) (n : Nat) :
    outgoing (l ++ r) n = outgoing l n ++ outgoing r n := by
  simp [outgoing, List.filter_append, List.map_append]

private theorem offsets_monotone (kept : List EdgeRow) : Monotone (rowStart kept) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [rowStart_next]
  omega

private theorem length_partialRow (rows : List EdgeRow) (marked : EdgeRow → Bool) (i n : Nat) :
    (outgoing ((rows.take i).filter marked) n).length ≤ (outgoing (rows.filter marked) n).length := by
  have equal : rows.filter marked =
      (rows.take i).filter marked ++ (rows.drop i).filter marked := by
    rw [← List.filter_append, List.take_append_drop]
  conv_rhs => rw [equal, outgoing_append, List.length_append]
  omega

private theorem degree_found {table : Counts} {index : Nat} {value : U32}
    (found : table.val[index]? = some value) : degree table index = value.val := by
  simp [degree, found]

/-- Every slot used by the final adjacency rows is written by the
extracted fill loop with the matching uncharged edge destination. -/
theorem fill_adjacency {size : Nat} {edges : lower_rt.EdgeList} {rows : List EdgeRow}
    {first starts fill initial adj : Counts} {keep : alloc.vec.Vec Bool}
    (zipped : EdgeRows edges rows) (mask : keep.val = rows.map (keepEdge first))
    (valid : ∀ e ∈ rows, e.source.val < size)
    (offsets : ∀ n ≤ size, degree starts n = rowStart (rows.filter (keepEdge first)) n)
    (zeroFill : ∀ n, degree fill n = 0)
    (run : lower_rt.verify_cycle_reductions_loop3 edges.from edges.to starts keep 0#usize fill initial = ok adj) :
    ∀ n j x, n < size → (outgoing (rows.filter (keepEdge first)) n)[j]? = some x →
      adj.val[rowStart (rows.filter (keepEdge first)) n + j]? = some x := by
  let marked := keepEdge first
  let kept := rows.filter marked
  let row (i n : Nat) := outgoing ((rows.take i).filter marked) n
  let records (a : Counts) (i : Nat) :=
    ∀ (n j : Nat) (x : U32), n < size → (row i n)[j]? = some x →
      a.val[rowStart kept n + j]? = some x
  let good (i : Nat) (f a : Counts) :=
    i ≤ rows.length ∧ (∀ n, degree f n = (row i n).length) ∧ records a i
  have columnLength : edges.from.val.length = rows.length := by rw [zipped.1, List.length_map]
  unfold lower_rt.verify_cycle_reductions_loop3 at run
  refine loop_partial _ (fun (i, f, a) => good i.val f a)
    (fun a => ∀ (n j : Nat) (x : U32), n < size → (outgoing kept n)[j]? = some x →
      a.val[rowStart kept n + j]? = some x)
    ?_ _ ⟨by simp, by simp [zeroFill, row, outgoing], by simp [records, row, outgoing]⟩ _ run
  rintro ⟨i, f, a⟩ ⟨bounded, consumed, written⟩
  constructor
  · intro result stopped
    simp only [lower_rt.verify_cycle_reductions_loop3.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i full
      change ¬i.val < edges.from.val.length at full
      have complete : i.val = rows.length := by omega
      cases Result.ok_injective stopped
      simpa only [records, row, complete, List.take_length] using written
  · rintro ⟨next, fNext, aNext⟩ stepped
    simp only [lower_rt.verify_cycle_reductions_loop3.body, lift, bind_ok] at stepped
    split at stepped
    · rename_i more
      have inside : i.val < rows.length := by change i.val < edges.from.val.length at more; omega
      let item := rows[i.val]
      have found : rows[i.val]? = some item := List.getElem?_eq_getElem inside
      have sourceValid : item.source.val < size := valid item (List.mem_iff_getElem?.mpr ⟨i.val, found⟩)
      obtain ⟨flag, readFlag, rest⟩ := (bind_eq_ok _ _ _).mp stepped
      have checked := find_at readFlag
      rw [mask, List.getElem?_map, found] at checked
      cases Option.some.inj checked
      obtain ⟨⟨fOut, aOut⟩, store, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨iOut, nextCursor, returned⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨sameI, pair⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective returned))
      obtain ⟨sameF, sameA⟩ := Prod.mk.inj pair
      subst next
      subst fNext
      subst aNext
      have index := add1_ok _ _ nextCursor
      have newPrefix : rows.take iOut.val = rows.take i.val ++ [item] := by
        rw [index, List.take_add_one, found, Option.toList_some]
      split at store
      · rename_i accepted
        obtain ⟨source, readSource, store⟩ := (bind_eq_ok _ _ _).mp store
        have sourceAt := find_at readSource
        rw [zipped.1, List.getElem?_map, found] at sourceAt
        cases Option.some.inj sourceAt
        obtain ⟨target, readTarget, store⟩ := (bind_eq_ok _ _ _).mp store
        have targetAt := find_at readTarget
        rw [zipped.2.1, List.getElem?_map, found] at targetAt
        cases Option.some.inj targetAt
        obtain ⟨base, readBase, store⟩ := (bind_eq_ok _ _ _).mp store
        obtain ⟨filled, readFill, store⟩ := (bind_eq_ok _ _ _).mp store
        obtain ⟨slot, addition, store⟩ := (bind_eq_ok _ _ _).mp store
        obtain ⟨⟨old, writeSlot⟩, assign, store⟩ := (bind_eq_ok _ _ _).mp store
        obtain ⟨⟨oldFill, writeFill⟩, readOldFill, store⟩ := (bind_eq_ok _ _ _).mp store
        obtain ⟨extra, addFill, stored⟩ := (bind_eq_ok _ _ _).mp store
        obtain ⟨resultF, resultA⟩ := Prod.mk.inj (Result.ok_injective stored)
        subst fOut
        subst aOut
        obtain ⟨inAdj, _, updateSlot⟩ := vidx_mut_ok _ _ _ _ assign
        obtain ⟨inFill, oldFillVal, updateFill⟩ := vidx_mut_ok _ _ _ _ readOldFill
        subst writeSlot
        subst writeFill
        have baseAt := find_at readBase
        rw [cast_usize] at baseAt
        have fillAt := find_at readFill
        rw [cast_usize] at fillAt
        have baseValue : base.val = rowStart kept item.source.val :=
          (degree_found baseAt).symm.trans (offsets _ (by omega))
        have used : filled.val = (row i.val item.source.val).length :=
          (degree_found fillAt).symm.trans (consumed _)
        have oldIsUsed : oldFill = filled := by
          rw [← cast_usize item.source, List.getElem?_eq_getElem inFill, ← oldFillVal] at fillAt
          exact Option.some.inj fillAt
        have newFill : extra.val = (row i.val item.source.val).length + 1 := by
          have amount := add_value addFill
          rw [oldIsUsed, used] at amount
          exact amount
        have slotValue : slot.val = rowStart kept item.source.val + (row i.val item.source.val).length := by
          rw [add_value addition, baseValue, used]
        have rowAppend (n : Nat) : row iOut.val n =
            row i.val n ++ (if n = item.source.val then [item.target] else []) := by
          simp only [row, newPrefix, List.filter_append, outgoing_append]
          by_cases same : n = item.source.val
          · subst n
            simp [accepted, marked, outgoing]
          · simp [accepted, marked, outgoing, same, Ne.symm same]
        have room : (row i.val item.source.val).length < (outgoing kept item.source.val).length := by
          have partialLen := length_partialRow rows marked iOut.val item.source.val
          change (row iOut.val item.source.val).length ≤ (outgoing kept item.source.val).length at partialLen
          rw [rowAppend, ite_eq_left rfl, List.length_append] at partialLen
          simp at partialLen
          omega
        have beforeEnd : slot.val < rowStart kept (item.source.val + 1) := by
          rw [slotValue, rowStart_next]
          omega
        refine ⟨by omega, ?_, ?_⟩
        · intro n
          rw [rowAppend, List.length_append]
          by_cases same : n = item.source.val
          · subst n
            simp only [degree, alloc.vec.Vec.set_val_eq, cast_usize, List.getElem?_set_self (by
              simpa only [cast_usize] using inFill), Option.map_some, Option.getD_some, ite_true,
              List.length_cons, List.length_nil]
            exact newFill
          · rw [ite_eq_right same, List.length_nil, Nat.add_zero, ← consumed]
            simp only [degree, alloc.vec.Vec.set_val_eq, cast_usize, List.getElem?_set_ne (Ne.symm same)]
        · intro n j x nodeValid lookup
          rw [rowAppend] at lookup
          by_cases earlier : j < (row i.val n).length
          · rw [List.getElem?_append_left earlier] at lookup
            have unchanged : slot.val ≠ rowStart kept n + j := by
              by_cases left : n < item.source.val
              · have gap := offsets_monotone kept (show n + 1 ≤ item.source.val by omega)
                have len := length_partialRow rows marked i.val n
                change (row i.val n).length ≤ (outgoing kept n).length at len
                rw [rowStart_next] at gap
                omega
              · by_cases right : item.source.val < n
                · have gap := offsets_monotone kept (show item.source.val + 1 ≤ n by omega)
                  omega
                · have same : n = item.source.val := by omega
                  subst n
                  omega
            simp only [alloc.vec.Vec.set_val_eq, cast_usize, List.getElem?_set_ne unchanged]
            exact written n j x nodeValid lookup
          · by_cases same : n = item.source.val
            · subst n
              rw [ite_eq_left rfl, List.getElem?_append_right (by omega)] at lookup
              have endpoint := (List.getElem?_eq_some_iff.mp lookup).1
              change j - (row i.val item.source.val).length < 1 at endpoint
              have last : j = (row i.val item.source.val).length := by omega
              rw [last, Nat.sub_self] at lookup
              change some item.target = some x at lookup
              cases Option.some.inj lookup
              rw [alloc.vec.Vec.set_val_eq, cast_usize, last, ← slotValue,
                List.getElem?_set_self (by simpa only [cast_usize] using inAdj)]
            · rw [ite_eq_right same, List.append_nil, List.getElem?_eq_none (by omega)] at lookup
              cases lookup
      · rename_i rejected
        cases Result.ok_injective store
        have same (n : Nat) : row iOut.val n = row i.val n := by
          simp [row, newPrefix, List.filter_append, rejected, marked]
        exact ⟨by omega, fun n => by rw [same]; exact consumed n,
          fun n j x bound lookup => written n j x bound (by rwa [same] at lookup)⟩
    · cases Result.ok_injective stepped

end BeamcProofs.Sim.SsaToMach.CycleReductions
