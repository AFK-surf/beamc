import BeamcProofs.Sim.SsaToMach.CycleReductions

namespace BeamcProofs.Sim.SsaToMach.CycleReductions

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.LowerRt
open BeamcCore.Opt.NothrowProofs (cast_val)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok cast_usize)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Opt.Extracted (loop_partial)

private abbrev Counts := alloc.vec.Vec U32

private theorem read_at {v : Counts} {i : Usize} {x : U32}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨within, found⟩ := vidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem within, ← found]

private theorem sub_one {before after : U32} (ran : before - 1#u32 = ok after) :
    before.val = after.val + 1 := by
  have arithmetic := UScalar.sub_equiv before 1#u32
  rw [ran] at arithmetic
  simp at arithmetic
  omega

/-- One successful iteration of the extracted adjacency scan removes one
incoming edge and enqueues its destination exactly at zero. -/
theorem decrement_step {starts adj degrees queue nextDegrees nextQueue : Counts} {node cursor next : Usize}
    (step : lower_rt.verify_cycle_reductions_loop4_loop0.body starts adj node degrees queue cursor =
      ok (.cont (nextDegrees, nextQueue, next))) :
    ∃ target before after, adj.val[cursor.val]? = some target ∧ degrees.val[target.val]? = some before ∧
      before.val = after.val + 1 ∧ nextDegrees.val = degrees.val.set target.val after ∧
      nextQueue.val = (if after = 0#u32 then queue.val ++ [target] else queue.val) ∧ next.val = cursor.val + 1 := by
  simp only [lower_rt.verify_cycle_reductions_loop4_loop0.body] at step
  obtain ⟨_, _, input⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨stop, _, input⟩ := (bind_eq_ok _ _ _).mp input
  simp only [lift, bind_ok] at input
  split at input
  · obtain ⟨target, fromAdj, rest⟩ := (bind_eq_ok _ _ _).mp input
    obtain ⟨⟨before, set⟩, fromDegrees, rest⟩ := (bind_eq_ok _ _ _).mp rest
    obtain ⟨within, value, back⟩ := vidx_mut_ok _ _ _ _ fromDegrees
    obtain ⟨after, decreased, rest⟩ := (bind_eq_ok _ _ _).mp rest
    subst set
    have index := cast_usize target
    have old : degrees.val[target.val]? = some before := by
      rw [← index, List.getElem?_eq_getElem within, ← value]
    have rows : (degrees.set (UScalar.cast .Usize target) after).val =
        degrees.val.set target.val after := by
      rw [alloc.vec.Vec.set_val_eq, index]
    have stored : (degrees.set (UScalar.cast .Usize target) after).val[target.val]? = some after := by
      rw [rows, List.getElem?_set_self (by rw [index] at within; exact within)]
    obtain ⟨valueAtTarget, reread, rest⟩ := (bind_eq_ok _ _ _).mp rest
    have actual := read_at reread
    rw [index, stored] at actual
    cases Option.some.inj actual
    obtain ⟨appended, appendRun, rest⟩ := (bind_eq_ok _ _ _).mp rest
    obtain ⟨advanced, increment, continued⟩ := (bind_eq_ok _ _ _).mp rest
    obtain ⟨sameDegrees, rest⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective continued))
    obtain ⟨sameQueue, sameIndex⟩ := Prod.mk.inj rest
    subst nextDegrees
    subst nextQueue
    subst next
    refine ⟨target, before, after, read_at fromAdj, old, sub_one decreased, rows, ?_, add1_ok _ _ increment⟩
    split at appendRun
    · rename_i zero
      have targetCast : UScalar.cast .U32 (UScalar.cast .Usize target) = target := by
        apply UScalar.eq_of_val_eq
        rw [cast_val .U32 _ (by rw [index]; simpa [U32.max, U32.numBits] using target.le_max), index]
      rw [targetCast] at appendRun
      simpa only [zero, ite_true] using push_ok _ _ _ appendRun
    · rename_i nonzero
      cases Result.ok_injective appendRun
      simp only [nonzero, ite_false]
  · cases Result.ok_injective input

/-- Missing entries do not contribute to the degree count. Successful
reads of the mutable table always occur in bounds. -/
def degree (table : Counts) (node : Nat) : Nat :=
  (table.val[node]?.map UScalar.val).getD 0

def QueueReady (table queue : Counts) : Prop :=
  queue.val.Nodup ∧ ∀ target ∈ queue.val, table.val[target.val]? = some 0#u32

private theorem decrement_ready {starts adj degrees queue nextDegrees nextQueue : Counts} {node cursor next : Usize}
    (step : lower_rt.verify_cycle_reductions_loop4_loop0.body starts adj node degrees queue cursor =
      ok (.cont (nextDegrees, nextQueue, next)))
    (ready : QueueReady degrees queue) :
    QueueReady nextDegrees nextQueue ∧ queue.val <+: nextQueue.val ∧
      nextDegrees.val.length = degrees.val.length := by
  obtain ⟨target, before, after, _, old, fewer, changed, queued, _⟩ := decrement_step step
  have noMember : target ∉ queue.val := by
    intro member
    have zero := ready.2 _ member
    rw [old] at zero
    have zeroVal := congrArg UScalar.val (Option.some.inj zero)
    change before.val = 0 at zeroVal
    omega
  have unchanged {candidate : U32} (member : candidate ∈ queue.val) :
      nextDegrees.val[candidate.val]? = some 0#u32 := by
    have different : target.val ≠ candidate.val := by
      intro same
      exact noMember ((UScalar.eq_of_val_eq same).symm ▸ member)
    rw [changed, List.getElem?_set_ne different]
    exact ready.2 _ member
  have lengths : nextDegrees.val.length = degrees.val.length := by rw [changed, List.length_set]
  by_cases zero : after = 0#u32
  · simp only [zero, ite_true] at queued
    refine ⟨⟨?_, ?_⟩, ⟨[target], queued.symm⟩, lengths⟩
    · rw [queued, List.nodup_append]
      exact ⟨ready.1, by simp, fun x member y atEnd => by
        have eq : y = target := by simpa using atEnd
        subst y
        intro same
        exact noMember (same ▸ member)⟩
    · intro candidate member
      rw [queued, List.mem_append] at member
      rcases member with oldMember | newMember
      · exact unchanged oldMember
      · have same : candidate = target := by simpa using newMember
        subst candidate
        rw [changed, List.getElem?_set_self (List.getElem?_eq_some_iff.mp old).1, zero]
  · simp only [zero, ite_false] at queued
    refine ⟨⟨queued.symm ▸ ready.1, ?_⟩, ⟨[], by simp [queued]⟩, lengths⟩
    intro candidate member
    exact unchanged (queued ▸ member)

private theorem decrement_degree {starts adj degrees queue nextDegrees nextQueue : Counts} {node cursor next : Usize}
    (step : lower_rt.verify_cycle_reductions_loop4_loop0.body starts adj node degrees queue cursor =
      ok (.cont (nextDegrees, nextQueue, next))) :
    ∃ target, adj.val[cursor.val]? = some target ∧ next.val = cursor.val + 1 ∧
      ∀ v, degree degrees v = degree nextDegrees v + (if v = target.val then 1 else 0) := by
  obtain ⟨target, before, after, atAdj, old, fewer, changed, _, advanced⟩ := decrement_step step
  refine ⟨target, atAdj, advanced, ?_⟩
  intro v
  by_cases matchTarget : v = target.val
  · subst v
    simp only [degree, changed, List.getElem?_set_self (List.getElem?_eq_some_iff.mp old).1, old,
      Option.map_some, Option.getD_some, ite_true]
    exact fewer
  · simp only [degree, changed, List.getElem?_set_ne (Ne.symm matchTarget), matchTarget, ite_false, Nat.add_zero]

/-- Track adjacency entries consumed by a successful native Kahn scan. This
statement counts duplicates separately, as the generated decrement does. -/
theorem adjacency_scan {starts adj degrees queue nextDegrees nextQueue : Counts} {node start : Usize} {stop : U32}
    (stopAt : starts.val[node.val + 1]? = some stop)
    (ordered : start.val ≤ stop.val)
    (run : lower_rt.verify_cycle_reductions_loop4_loop0 degrees starts adj queue node start =
      ok (nextDegrees, nextQueue))
    (ready : QueueReady degrees queue) :
    QueueReady nextDegrees nextQueue ∧ queue.val <+: nextQueue.val ∧
      nextDegrees.val.length = degrees.val.length ∧
      ∀ v, degree degrees v = degree nextDegrees v +
        ((adj.val.drop start.val).take (stop.val - start.val)).countP (fun t => t.val == v) := by
  let good (current : Counts) (waiting : Counts) (cursor : Nat) :=
    start.val ≤ cursor ∧ cursor ≤ stop.val ∧ QueueReady current waiting ∧
    queue.val <+: waiting.val ∧ current.val.length = degrees.val.length ∧
    ∀ v, degree degrees v = degree current v +
      ((adj.val.drop start.val).take (cursor - start.val)).countP (fun t => t.val == v)
  unfold lower_rt.verify_cycle_reductions_loop4_loop0 at run
  refine loop_partial _ (fun (d, q, j) => good d q j.val) (fun (d, q) =>
    QueueReady d q ∧ queue.val <+: q.val ∧ d.val.length = degrees.val.length ∧
      ∀ v, degree degrees v = degree d v +
        ((adj.val.drop start.val).take (stop.val - start.val)).countP (fun t => t.val == v))
    ?_ _ ⟨Nat.le_refl _, ordered, ready, ⟨[], by simp⟩, rfl, by simp⟩ _ run
  rintro ⟨d, q, j⟩ ⟨low, high, waiting, retained, size, residual⟩
  have beforeStop {r} (executed : lower_rt.verify_cycle_reductions_loop4_loop0.body starts adj node d q j = ok r) :
      (∃ next, r = .cont next ∧ j.val < stop.val) ∨ (r = .done (d, q) ∧ j.val = stop.val) := by
    simp only [lower_rt.verify_cycle_reductions_loop4_loop0.body] at executed
    obtain ⟨index, added, rest⟩ := (bind_eq_ok _ _ _).mp executed
    obtain ⟨limit, looked, rest⟩ := (bind_eq_ok _ _ _).mp rest
    have indexVal := add1_ok _ _ added
    have bound := read_at looked
    rw [indexVal, stopAt] at bound
    cases Option.some.inj bound
    simp only [lift, bind_ok] at rest
    split at rest
    · rename_i inside
      change j.val < (UScalar.cast .Usize stop).val at inside
      have less : j.val < stop.val := by simpa only [cast_usize] using inside
      obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp rest
      exact Or.inl ⟨_, (Result.ok_injective done).symm, less⟩
    · rename_i outside
      change ¬j.val < (UScalar.cast .Usize stop).val at outside
      have enough : ¬j.val < stop.val := by simpa only [cast_usize] using outside
      exact Or.inr ⟨(Result.ok_injective rest).symm, by omega⟩
  constructor
  · rintro ⟨after, queued⟩ finished
    rcases beforeStop finished with ⟨_, impossible, _⟩ | ⟨h, complete⟩
    · cases impossible
    · have ⟨sameTable, sameQueue⟩ := Prod.mk.inj (ControlFlow.done.inj h)
      subst after
      subst queued
      rw [complete] at residual
      exact ⟨waiting, retained, size, residual⟩
  · rintro ⟨after, queued, k⟩ step
    rcases beforeStop step with ⟨_, _, inside⟩ | ⟨impossible, _⟩
    · obtain ⟨ready, keep, unchanged⟩ := decrement_ready step waiting
      obtain ⟨target, atAdj, index, update⟩ := decrement_degree step
      have address : start.val + (j.val - start.val) = j.val := by omega
      have nextRow : (adj.val.drop start.val)[j.val - start.val]? = some target := by
        rw [List.getElem?_drop, address]
        exact atAdj
      have nextLength : k.val - start.val = j.val - start.val + 1 := by omega
      refine ⟨by omega, by omega, ready, retained.trans keep, unchanged.trans size, ?_⟩
      intro v
      rw [nextLength, List.take_add_one, nextRow, Option.toList_some, List.countP_append]
      by_cases equal : v = target.val
      · subst v
        have charge := update target.val
        have equation := residual target.val
        simp at charge
        simp
        omega
      · have charge := update v
        have equation := residual v
        have diff : target.val ≠ v := Ne.symm equal
        simp [equal] at charge
        simp [diff]
        omega
    · cases impossible

/-- The seed phase lists only distinct vertices with degree zero. The
u32 range bound prevents wrapping an index when the queue stores it. -/
theorem seeds_ready {degrees queue : Counts} {nb : Usize}
    (fits : nb.val ≤ UScalar.max .U32 + 1)
    (run : lower_rt.verify_cycle_reductions_loop3 nb degrees (alloc.vec.Vec.new U32) 0#usize = ok queue) :
    QueueReady degrees queue := by
  let allBelow (list : Counts) (cursor : Nat) := ∀ node ∈ list.val, node.val < cursor
  unfold lower_rt.verify_cycle_reductions_loop3 at run
  refine loop_partial _ (fun (list, cursor) => QueueReady degrees list ∧ allBelow list cursor.val)
    (QueueReady degrees) ?_ _ ⟨by simp [QueueReady, alloc.vec.Vec.new], by simp [allBelow, alloc.vec.Vec.new]⟩ _ run
  rintro ⟨list, k⟩ ⟨ready, below⟩
  constructor
  · intro finished stopped
    simp only [lower_rt.verify_cycle_reductions_loop3.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact ready
  · rintro ⟨result, next⟩ step
    simp only [lower_rt.verify_cycle_reductions_loop3.body] at step
    split at step
    · rename_i within
      obtain ⟨value, read, rest⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨updated, appendRun, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨advanced, added, continued⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨sameQueue, sameIndex⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective continued))
      subst next
      subst result
      have newIndex := add1_ok _ _ added
      split at appendRun
      · rename_i zero
        simp only [lift, bind_ok] at appendRun
        have append := push_ok _ _ _ appendRun
        have cast : (UScalar.cast .U32 k).val = k.val := cast_val .U32 k (by
          change k.val < nb.val at within
          omega)
        have fresh : UScalar.cast .U32 k ∉ list.val := fun present => by
          have earlier := below _ present
          rw [cast] at earlier
          exact (Nat.lt_irrefl _ earlier)
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [append, List.nodup_append]
          exact ⟨ready.1, by simp, fun x member y atEnd => by
            have same : y = UScalar.cast .U32 k := by simpa using atEnd
            subst y
            intro equal
            exact fresh (equal ▸ member)⟩
        · intro node member
          rw [append, List.mem_append] at member
          rcases member with earlier | current
          · exact ready.2 node earlier
          · have same : node = UScalar.cast .U32 k := by simpa using current
            subst node
            rw [cast, read_at read, zero]
        · intro node member
          rw [append, List.mem_append] at member
          rcases member with earlier | current
          · have := below node earlier
            omega
          · have same : node = UScalar.cast .U32 k := by simpa using current
            subst node
            rw [cast, newIndex]
            omega
      · cases Result.ok_injective appendRun
        exact ⟨ready, fun n member => by have := below n member; omega⟩
    · cases Result.ok_injective step

end BeamcProofs.Sim.SsaToMach.CycleReductions
