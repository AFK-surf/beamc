import BeamcProofs.Sim.SsaToMach.CycleReductionsQueue
import BeamcProofs.Sim.SsaToMach.ReductionPlacement

namespace BeamcProofs.Sim.SsaToMach.CycleReductions

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok cast_usize)
open BeamcProofs.Opt.Extracted (loop_partial)

private abbrev Counts := alloc.vec.Vec U32

/-- The symbolic view of a successfully prepared compressed adjacency table.
Each row describes all outgoing uncharged edges of its vertex. -/
structure Adjacency (size : Nat) (starts adj : Counts) where
  targets : Nat → List U32
  span : ∀ n < size, ∃ lo hi : U32,
    starts.val[n]? = some lo ∧ starts.val[n + 1]? = some hi ∧ lo.val ≤ hi.val ∧
    targets n = (adj.val.drop lo.val).take (hi.val - lo.val)

def Adjacency.Edge {size starts adj} (graph : Adjacency size starts adj) (source target : Nat) : Prop :=
  source < size ∧ target < size ∧ ∃ id ∈ graph.targets source, id.val = target

def rowDegree (rows : Nat → List U32) (todo : List Nat) (v : Nat) : Nat :=
  (todo.map fun n => (rows n).countP (fun t => t.val == v)).sum

private def Ordered (edge : Nat → Nat → Prop) (queue : Counts) : Prop :=
  ∀ (i j : Nat) (a b : U32), queue.val[i]? = some a → queue.val[j]? = some b →
    edge a.val b.val → i < j

private theorem contribute {rows : Nat → List U32} {todo : List Nat} {n v : Nat}
    (pending : n ∈ todo) (edge : ∃ t ∈ rows n, t.val = v) :
    0 < rowDegree rows todo v :=
  List.sum_pos_iff_exists_pos_nat.mpr
    ⟨_, List.mem_map.mpr ⟨n, pending, rfl⟩,
      List.countP_pos_iff.mpr (by obtain ⟨t, ht, eq⟩ := edge; exact ⟨t, ht, by simp [eq]⟩)⟩

private theorem count_remove {rows : Nat → List U32} {todo : List Nat} {n : Nat}
    (pending : n ∈ todo) (v : Nat) :
    rowDegree rows todo v = rowDegree rows (todo.erase n) v + (rows n).countP (fun t => t.val == v) := by
  have perm := (List.perm_cons_erase pending).map (fun p => (rows p).countP (fun t => t.val == v))
  simpa only [rowDegree, List.map_cons, List.sum_cons, Nat.add_comm] using perm.sum_nat

private theorem read_at {v : Counts} {i : Usize} {x : U32}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨within, found⟩ := vidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem within, ← found]

private theorem rank_of_complete_queue {edge : Nat → Nat → Prop} {queue : Counts} {size : Nat}
    (width : queue.val.length = size) (ordered : Ordered edge queue)
    (bounds : ∀ v ∈ queue.val, v.val < size) (unique : queue.val.Nodup)
    (endpoints : ∀ {a b}, edge a b → a < size ∧ b < size) :
    ∃ rank : Nat → Nat, (∀ b, rank b ≤ size) ∧ (∀ {a b}, edge a b → rank a < rank b) := by
  let vertices := queue.val.map UScalar.val
  have uniqueValues : vertices.Nodup := unique.map (fun _ _ => UScalar.eq_of_val_eq)
  have size_eq : vertices.length = size := by simp [vertices, width]
  have inRange : vertices ⊆ List.range size := by
    intro v member
    obtain ⟨id, inQueue, rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (bounds _ inQueue)
  have covers {v} (inside : v < size) : v ∈ vertices := by
    by_contra missing
    have subset : vertices ⊆ (List.range size).erase v := by
      intro m hm
      exact (List.nodup_range.mem_erase_iff).mpr
        ⟨fun equal => missing (equal ▸ hm), inRange hm⟩
    have shorter := uniqueValues.length_le_of_subset subset
    rw [size_eq, List.length_erase_of_mem (List.mem_range.mpr inside), List.length_range] at shorter
    omega
  refine ⟨fun v => min size (vertices.idxOf v), fun _ => Nat.min_le_left _ _, ?_⟩
  intro a b edgeAB
  obtain ⟨ha, hb⟩ := endpoints edgeAB
  obtain ⟨idA, atQueueA, valA⟩ := List.mem_map.mp (covers ha)
  obtain ⟨idB, atQueueB, valB⟩ := List.mem_map.mp (covers hb)
  obtain ⟨i, lookupA⟩ := List.mem_iff_getElem?.mp atQueueA
  obtain ⟨j, lookupB⟩ := List.mem_iff_getElem?.mp atQueueB
  have indices := ordered i j idA idB lookupA lookupB (by rw [valA, valB]; exact edgeAB)
  have atValuesA : vertices[i]? = some a := by simp [vertices, List.getElem?_map, lookupA, valA]
  have atValuesB : vertices[j]? = some b := by simp [vertices, List.getElem?_map, lookupB, valB]
  obtain ⟨boundA, foundA⟩ := List.getElem?_eq_some_iff.mp atValuesA
  obtain ⟨boundB, foundB⟩ := List.getElem?_eq_some_iff.mp atValuesB
  change min size (vertices.idxOf a) < min size (vertices.idxOf b)
  rw [← foundA, ← foundB, uniqueValues.idxOf_getElem i boundA, uniqueValues.idxOf_getElem j boundB]
  rw [size_eq] at boundA boundB
  rw [Nat.min_eq_right boundA.le, Nat.min_eq_right boundB.le]
  exact indices

private theorem ready_bound {degreeTable queue : Counts} {size : Nat}
    (length : degreeTable.val.length = size) (ready : QueueReady degreeTable queue) {node : U32}
    (member : node ∈ queue.val) : node.val < size :=
  length ▸ (List.getElem?_eq_some_iff.mp (ready.2 _ member)).1

private theorem ready_count {degreeTable queue : Counts} (ready : QueueReady degreeTable queue)
    {node : U32} (member : node ∈ queue.val) : degree degreeTable node.val = 0 := by
  simp [degree, ready.2 _ member]

/-- A successful execution of the extracted Kahn queue has a strictly
increasing rank on its uncharged CSR graph if it visits the full vertex count.
Incidence multiplicity is accounted for by the degree table. -/
theorem kahn_rank {size : Nat} {starts adj indeg seeded final : Counts}
    (graph : Adjacency size starts adj) (length : indeg.val.length = size)
    (initial : ∀ v, degree indeg v = rowDegree graph.targets (List.range size) v)
    (seedReady : QueueReady indeg seeded)
    (run : lower_rt.verify_cycle_reductions_loop5 indeg starts adj seeded 0#usize = ok final)
    (complete : final.val.length = size) :
    ∃ rank : Nat → Nat, (∀ b, rank b ≤ size) ∧ (∀ {a b}, graph.Edge a b → rank a < rank b) := by
  let good (d q : Counts) (head : Nat) :=
    head ≤ q.val.length ∧ d.val.length = size ∧ QueueReady d q ∧ Ordered graph.Edge q ∧
      ∃ todo : List Nat, todo.Nodup ∧
        (∀ n, n ∈ todo ↔ n < size ∧ n ∉ (q.val.take head).map UScalar.val) ∧
        ∀ v, degree d v = rowDegree graph.targets todo v
  have seedOrder : Ordered graph.Edge seeded := by
    intro i j a b _ toQueue edge
    have member : b ∈ seeded.val := List.mem_iff_getElem?.mpr ⟨j, toQueue⟩
    have zero := ready_count seedReady member
    rw [initial] at zero
    have positive := contribute (List.mem_range.mpr edge.1) edge.2.2
    rw [zero] at positive
    omega
  unfold lower_rt.verify_cycle_reductions_loop5 at run
  refine loop_partial _ (fun (d, q, head) => good d q head.val)
    (fun q => q.val.length = size → ∃ rank : Nat → Nat,
      (∀ b, rank b ≤ size) ∧ (∀ {a b}, graph.Edge a b → rank a < rank b))
    ?_ _ ⟨by simp, length, seedReady, seedOrder, List.range size, List.nodup_range, by simp, initial⟩ _ run complete
  rintro ⟨d, q, h⟩ ⟨headBound, sizeEq, ready, order, todo, distinct, pending, remaining⟩
  constructor
  · intro out stopped completed
    simp only [lower_rt.verify_cycle_reductions_loop5.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact rank_of_complete_queue completed order
        (fun _ m => ready_bound sizeEq ready m) ready.1 (fun edge => ⟨edge.1, edge.2.1⟩)
  · rintro ⟨after, queued, k⟩ stepped
    simp only [lower_rt.verify_cycle_reductions_loop5.body] at stepped
    split at stepped
    · obtain ⟨node, nodeRead, rest⟩ := (bind_eq_ok _ _ _).mp stepped
      simp only [lift, bind_ok] at rest
      obtain ⟨advanced, increment, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨offset, offsetRead, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨⟨d', q'⟩, scan, returned⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨sameD, both⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective returned))
      obtain ⟨sameQ, sameK⟩ := Prod.mk.inj both
      subst after
      subst queued
      subst k
      have nodeAt := read_at nodeRead
      have nodeBelow := ready_bound sizeEq ready (List.mem_iff_getElem?.mpr ⟨h.val, nodeAt⟩)
      have notDone : node.val ∉ (q.val.take h.val).map UScalar.val := by
        intro member
        obtain ⟨old, inTake, value⟩ := List.mem_map.mp member
        obtain ⟨position, lookup⟩ := List.mem_iff_getElem?.mp inTake
        have less : position < h.val := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp lookup).1
          (by simp [List.length_take])
        rw [List.getElem?_take_of_lt less, UScalar.eq_of_val_eq value] at lookup
        have eq := ready.1.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp lookup).1 (lookup.trans nodeAt.symm)
        omega
      have inTodo := (pending _).mpr ⟨nodeBelow, notDone⟩
      obtain ⟨lo, hi, loAt, hiAt, span, targetRow⟩ := graph.span _ nodeBelow
      have offsetAt := read_at offsetRead
      rw [cast_usize, loAt] at offsetAt
      have sameOffset := Option.some.inj offsetAt
      subst offset
      obtain ⟨newReady, kept, dLength, consumed⟩ := adjacency_scan
        (node := UScalar.cast .Usize node) (start := UScalar.cast .Usize lo)
        (by simpa only [cast_usize] using hiAt) (by simpa only [cast_usize] using span) scan ready
      have kVal := add1_ok _ _ increment
      obtain ⟨suffix, extended⟩ := kept
      have oldBound := (List.getElem?_eq_some_iff.mp nodeAt).1
      have nextBound : advanced.val ≤ q.val.length := by omega
      have popped : (q'.val.take advanced.val).map UScalar.val =
          (q.val.take h.val).map UScalar.val ++ [node.val] := by
        rw [← extended, List.take_append_of_le_length nextBound, kVal, List.take_add_one,
          nodeAt, Option.toList_some, List.map_append, List.map_cons, List.map_nil]
      have stillPending (n : Nat) :
          n ∈ todo.erase node.val ↔ n < size ∧ n ∉ (q'.val.take advanced.val).map UScalar.val := by
        rw [distinct.mem_erase_iff, pending, popped]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
        tauto
      have updated (v : Nat) : degree d' v = rowDegree graph.targets (todo.erase node.val) v := by
        have before := remaining v
        have removed := count_remove (rows := graph.targets) inTodo v
        have countEq := consumed v
        rw [cast_usize, ← targetRow] at countEq
        omega
      refine ⟨by rw [← extended, List.length_append]; omega, dLength.trans sizeEq, newReady,
        ?_, todo.erase node.val, distinct.erase _, stillPending, updated⟩
      intro i j a b aAt bAt edge
      by_cases earlier : i < q.val.length
      · by_cases ahead : j < q.val.length
        · rw [← extended, List.getElem?_append_left earlier] at aAt
          rw [← extended, List.getElem?_append_left ahead] at bAt
          exact order i j a b aAt bAt edge
        · omega
      · have unprocessed : a.val ∈ todo.erase node.val := by
          apply (stillPending _).mpr
          refine ⟨edge.1, ?_⟩
          intro inTake
          obtain ⟨x, found, same⟩ := List.mem_map.mp inTake
          obtain ⟨j, lookup⟩ := List.mem_iff_getElem?.mp found
          have lt : j < advanced.val := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp lookup).1
            (by simp [List.length_take])
          rw [List.getElem?_take_of_lt lt, UScalar.eq_of_val_eq same] at lookup
          have eq := newReady.1.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp lookup).1 (lookup.trans aAt.symm)
          omega
        have zero := ready_count newReady (List.mem_iff_getElem?.mpr ⟨j, bAt⟩)
        have positive := contribute unprocessed edge.2.2
        rw [updated] at zero
        omega
    · cases Result.ok_injective stepped

end BeamcProofs.Sim.SsaToMach.CycleReductions
