import BeamcProofs.Sim.SsaToMach.CycleReductionsQueue

namespace BeamcProofs.Sim.SsaToMach.CycleReductions

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok cast_usize)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Opt.Extracted (loop_partial)

private abbrev Counts := alloc.vec.Vec U32

/-- The entry positions supplied by the production edge collector. Preserve
multiplicity even when multiple exits share their source and destination. -/
structure EdgeRow where
  source : U32
  target : U32
  exit : U32

def EdgeRows (edges : lower_rt.EdgeList) (rows : List EdgeRow) : Prop :=
  edges.from.val = rows.map EdgeRow.source ∧ edges.to.val = rows.map EdgeRow.target ∧
    edges.exit.val = rows.map EdgeRow.exit

def keepEdge (first : Counts) (edge : EdgeRow) : Bool :=
  decide ((first.val[edge.source.val]?.getD core.num.U32.MAX).val ≥ edge.exit.val)

def incoming (rows : List EdgeRow) (node : Nat) : Nat :=
  rows.countP (fun e => e.target.val == node)

def outgoing (rows : List EdgeRow) (node : Nat) : List U32 :=
  (rows.filter (fun e => e.source.val == node)).map EdgeRow.target

private theorem read_at {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨within, found⟩ := vidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem within, ← found]

private theorem added_value {a b out : U32} (run : a + b = ok out) :
    out.val = a.val + b.val := by
  have arithmetic := UScalar.add_equiv a b
  rw [run] at arithmetic
  simp at arithmetic
  omega

private theorem added_one {before after : U32} (run : before + 1#u32 = ok after) :
    after.val = before.val + 1 := by
  have arithmetic := UScalar.add_equiv before 1#u32
  rw [run] at arithmetic
  simp at arithmetic
  omega

private theorem set_degree {v : Counts} {index : Usize} {before after : U32}
    {back : U32 → Counts}
    (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) v index =
      ok (before, back)) (added : before + 1#u32 = ok after) :
    (back after).val.length = v.val.length ∧
      ∀ pos, degree (back after) pos = degree v pos + (if pos = index.val then 1 else 0) := by
  obtain ⟨inside, found, update⟩ := vidx_mut_ok _ _ _ _ run
  subst back
  refine ⟨by simp [alloc.vec.Vec.set_val_eq], ?_⟩
  intro pos
  by_cases same : pos = index.val
  · subst pos
    simp only [degree, alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside,
      List.getElem?_eq_getElem inside, Option.map_some, Option.getD_some, ite_true]
    rw [← found]
    exact added_one added
  · simp only [degree, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm same),
      same, ite_false, Nat.add_zero]

/-- The counting stage preserves the edge columns, classifies each exit by
the first positive check, and counts every uncharged edge once at each end. -/
theorem classify_edges {edges : lower_rt.EdgeList} {rows : List EdgeRow}
    {first indeg outStart sources targets counts widths : Counts} {keep : alloc.vec.Vec Bool}
    (zipped : EdgeRows edges rows)
    (initIn : ∀ n, degree indeg n = 0) (initOut : ∀ n, degree outStart n = 0)
    (run : lower_rt.verify_cycle_reductions_loop0 first edges indeg outStart (alloc.vec.Vec.new Bool) 0#usize =
      ok (sources, targets, counts, widths, keep)) :
    sources = edges.from ∧ targets = edges.to ∧
    keep.val = rows.map (keepEdge first) ∧ counts.val.length = indeg.val.length ∧
    widths.val.length = outStart.val.length ∧
    (∀ n, degree counts n = incoming (rows.filter (keepEdge first)) n) ∧
    (∀ n, degree widths (n + 1) = (outgoing (rows.filter (keepEdge first)) n).length) ∧
    degree widths 0 = 0 ∧
    ∀ edge ∈ rows.filter (keepEdge first), edge.target.val < indeg.val.length := by
  let good (d w : Counts) (k : alloc.vec.Vec Bool) (cursor : Nat) :=
    cursor ≤ rows.length ∧ k.val = (rows.take cursor).map (keepEdge first) ∧
    d.val.length = indeg.val.length ∧ w.val.length = outStart.val.length ∧
    (∀ n, degree d n = incoming ((rows.take cursor).filter (keepEdge first)) n) ∧
    (∀ n, degree w (n + 1) = (outgoing ((rows.take cursor).filter (keepEdge first)) n).length) ∧
    degree w 0 = 0 ∧
    ∀ edge ∈ (rows.take cursor).filter (keepEdge first), edge.target.val < indeg.val.length
  have length : edges.from.val.length = rows.length := by rw [zipped.1, List.length_map]
  unfold lower_rt.verify_cycle_reductions_loop0 at run
  refine loop_partial _ (fun (d, w, k, i) => good d w k i.val)
    (fun (src, dst, d, w, k) => src = edges.from ∧ dst = edges.to ∧
      k.val = rows.map (keepEdge first) ∧ d.val.length = indeg.val.length ∧
      w.val.length = outStart.val.length ∧
      (∀ n, degree d n = incoming (rows.filter (keepEdge first)) n) ∧
      (∀ n, degree w (n + 1) = (outgoing (rows.filter (keepEdge first)) n).length) ∧
      degree w 0 = 0 ∧
      ∀ edge ∈ rows.filter (keepEdge first), edge.target.val < indeg.val.length)
    ?_ _ ⟨by simp, by simp [alloc.vec.Vec.new], rfl, rfl, by simp [initIn, incoming],
      by simp [initOut, outgoing], initOut _, by simp⟩ _ run
  rintro ⟨d, w, k, i⟩ ⟨inside, mask, indegLen, widthsLen, indegEq, widthsEq, zero, targetBounds⟩
  constructor
  · rintro ⟨sources, targets, d', w', k'⟩ stopped
    simp only [lower_rt.verify_cycle_reductions_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i final
      change ¬i.val < edges.from.val.length at final
      have all : i.val = rows.length := by omega
      rw [all, List.take_length] at mask indegEq widthsEq targetBounds
      cases Result.ok_injective stopped
      exact ⟨rfl, rfl, mask, indegLen, widthsLen, indegEq, widthsEq, zero, targetBounds⟩
  · rintro ⟨d', w', k', i'⟩ stepped
    simp only [lower_rt.verify_cycle_reductions_loop0.body, lift, bind_ok] at stepped
    split at stepped
    · rename_i more
      have rowBound : i.val < rows.length := by change i.val < edges.from.val.length at more; omega
      let edge := rows[i.val]
      have found : rows[i.val]? = some edge := List.getElem?_eq_getElem rowBound
      obtain ⟨source, sourceRead, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨check, checkRead, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨exit, exitRead, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      have sourceAt := read_at sourceRead
      rw [zipped.1, List.getElem?_map, found] at sourceAt
      cases Option.some.inj sourceAt
      have exitAt := read_at exitRead
      rw [zipped.2.2, List.getElem?_map, found] at exitAt
      cases Option.some.inj exitAt
      have checkAt := read_at checkRead
      rw [cast_usize] at checkAt
      have decision : keepEdge first edge = decide (¬check < edge.exit) := by
        simp only [keepEdge, checkAt, Option.getD_some]
        congr 1
        apply propext
        change check.val ≥ edge.exit.val ↔ ¬check.val < edge.exit.val
        omega
      obtain ⟨kept, keptRun, rest⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨⟨dNext, wNext⟩, countsRun, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨index, increment, continued⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨eqD, rest⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective continued))
      obtain ⟨eqW, rest⟩ := Prod.mk.inj rest
      obtain ⟨eqK, eqI⟩ := Prod.mk.inj rest
      subst d'
      subst w'
      subst k'
      subst i'
      have advanced := add1_ok _ _ increment
      have newPrefix : rows.take index.val = rows.take i.val ++ [edge] := by
        rw [advanced, List.take_add_one, found, Option.toList_some]
      have keptList : kept.val = (rows.take index.val).map (keepEdge first) := by
        rw [push_ok _ _ _ keptRun, newPrefix, List.map_append, mask]
        simp only [List.map_cons, List.map_nil, decision]
      split at countsRun
      · rename_i paid
        cases Result.ok_injective countsRun
        have drop : keepEdge first edge = false := by simp [decision, paid]
        have same : (rows.take index.val).filter (keepEdge first) =
            (rows.take i.val).filter (keepEdge first) := by
          rw [newPrefix, List.filter_append]
          simp [drop]
        exact ⟨by omega, keptList, indegLen, widthsLen,
          fun n => by rw [same]; exact indegEq n,
          fun n => by rw [same]; exact widthsEq n, zero,
          by rw [same]; exact targetBounds⟩
      · rename_i unpaid
        obtain ⟨target, targetRead, rest⟩ := (bind_eq_ok _ _ _).mp countsRun
        have targetAt := read_at targetRead
        rw [zipped.2.1, List.getElem?_map, found] at targetAt
        cases Option.some.inj targetAt
        obtain ⟨⟨oldD, setD⟩, readD, rest⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨newD, incD, rest⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨pos, addPos, rest⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨⟨oldW, setW⟩, readW, rest⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨newW, incW, returned⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨sameD, sameW⟩ := Prod.mk.inj (Result.ok_injective returned)
        subst dNext
        subst wNext
        have newPos : pos.val = edge.source.val + 1 := by
          rw [add1_ok _ _ addPos, cast_usize]
        obtain ⟨lengthD, countedD⟩ := set_degree readD incD
        obtain ⟨lengthW, countedW⟩ := set_degree readW incW
        have retained : keepEdge first edge = true := by simp [decision, unpaid]
        have edgesNext : (rows.take index.val).filter (keepEdge first) =
            (rows.take i.val).filter (keepEdge first) ++ [edge] := by
          rw [newPrefix, List.filter_append]
          simp [retained]
        refine ⟨by omega, keptList, lengthD.trans indegLen, lengthW.trans widthsLen, ?_, ?_, ?_, ?_⟩
        · intro n
          rw [countedD, cast_usize, indegEq, edgesNext]
          simp only [incoming, List.countP_append]
          by_cases same : n = edge.target.val
          · subst n
            simp
          · simp [same, Ne.symm same]
        · intro n
          rw [countedW, newPos, widthsEq, edgesNext]
          simp only [outgoing, List.filter_append, List.map_append, List.length_append]
          by_cases same : n = edge.source.val
          · subst n
            simp
          · simp [same, Ne.symm same]
        · rw [countedW, newPos, zero]
          simp
        · intro row member
          rw [edgesNext, List.mem_append, List.mem_singleton] at member
          rcases member with inPrefix | rfl
          · exact targetBounds _ inPrefix
          · obtain ⟨atTarget, _, _⟩ := vidx_mut_ok _ _ _ _ readD
            rwa [cast_usize, indegLen] at atTarget
    · cases Result.ok_injective stepped

/-- The offset of a CSR row is the number of kept edges from all earlier rows. -/
def rowStart (kept : List EdgeRow) (vertex : Nat) : Nat :=
  ((List.range vertex).map (fun n => (outgoing kept n).length)).sum

theorem rowStart_next (kept : List EdgeRow) (vertex : Nat) :
    rowStart kept (vertex + 1) = rowStart kept vertex + (outgoing kept vertex).length := by
  simp [rowStart, List.range_succ, List.map_append, List.sum_append]

/-- The prefix-sum stage turns per-source widths into CSR offsets. -/
theorem prefix_offsets {nb : Usize} {widths starts : Counts} {kept : List EdgeRow}
    (initial : degree widths 0 = 0)
    (width : ∀ n, degree widths (n + 1) = (outgoing kept n).length)
    (run : lower_rt.verify_cycle_reductions_loop1 nb widths 0#usize = ok starts) :
    starts.val.length = widths.val.length ∧ ∀ n ≤ nb.val, degree starts n = rowStart kept n := by
  let good (offsets : Counts) (cursor : Nat) :=
    cursor ≤ nb.val ∧ offsets.val.length = widths.val.length ∧
      (∀ n ≤ cursor, degree offsets n = rowStart kept n) ∧
      ∀ n, cursor < n → degree offsets n = degree widths n
  unfold lower_rt.verify_cycle_reductions_loop1 at run
  refine loop_partial _ (fun (offsets, cursor) => good offsets cursor.val)
    (fun offsets => offsets.val.length = widths.val.length ∧ ∀ n ≤ nb.val, degree offsets n = rowStart kept n)
    ?_ _ ?_ _ run
  · rintro ⟨offsets, i⟩ ⟨limit, size, summed, untouched⟩
    constructor
    · intro result stopped
      simp only [lower_rt.verify_cycle_reductions_loop1.body] at stopped
      split at stopped
      · simp [bind_eq_ok] at stopped
      · rename_i final
        change ¬i.val < nb.val at final
        cases Result.ok_injective stopped
        have same : i.val = nb.val := by omega
        rw [same] at summed
        exact ⟨size, summed⟩
    · rintro ⟨result, next⟩ stepped
      simp only [lower_rt.verify_cycle_reductions_loop1.body] at stepped
      split at stepped
      · rename_i inBounds
        change i.val < nb.val at inBounds
        obtain ⟨current, read, rest⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨index, advance, rest⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨⟨old, update⟩, readNext, rest⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨total, added, done⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨sameResult, sameIndex⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective done))
        subst result
        subst next
        obtain ⟨readable, oldVal, set⟩ := vidx_mut_ok _ _ _ _ readNext
        subst update
        have step := add1_ok _ _ advance
        have now := read_at read
        have succVal : total.val = rowStart kept index.val := by
          have source := summed i.val (Nat.le_refl _)
          have oldDegree := untouched index.val (by omega)
          rw [degree, now] at source
          simp only [Option.map_some, Option.getD_some] at source
          rw [degree, List.getElem?_eq_getElem readable, ← oldVal] at oldDegree
          simp only [Option.map_some, Option.getD_some] at oldDegree
          rw [added_value added, source, step, rowStart_next, ← width, ← step, oldDegree]
          omega
        refine ⟨by omega, by simp [alloc.vec.Vec.set_val_eq, size], ?_, ?_⟩
        · intro n nBound
          by_cases written : index.val = n
          · subst n
            simp [degree, alloc.vec.Vec.set_val_eq, List.getElem?_set_self readable, succVal]
          · simpa only [degree, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne written]
              using summed n (by omega)
        · intro n later
          have distinct : index.val ≠ n := by omega
          simpa only [degree, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne distinct]
            using untouched n (by omega)
      · cases Result.ok_injective stepped
  · refine ⟨by simp, rfl, ?_, fun _ _ => rfl⟩
    intro n atZero
    have isZero : n = 0 := by simpa using atZero
    subst n
    simpa [rowStart] using initial

end BeamcProofs.Sim.SsaToMach.CycleReductions
