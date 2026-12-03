import BeamcProofs.Opt.EscapeCommon
import BeamcProofs.Ssa.VerifyDomSlots

namespace BeamcProofs.Opt.Extracted.LiftReachability

open Aeneas Aeneas.Std BeamcCore.Opt Result ControlFlow
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize marked marked_in_range node_id_cast none_val
  push_ok slot slot_of_lt slot_set_other slot_set_self vidx_ok)

private abbrev Ids := alloc.vec.Vec U32
private abbrev Blocks := alloc.vec.Vec ssa.SsaBlock

/-- Edges enumerated by the actual verifier include both terminator
successors and the transfers embedded in instructions. -/
def Successor (blocks : Blocks) (origin target : Nat) : Prop :=
  ∃ block edges id, blocks.val[origin]? = some block ∧
    ssa.verify.block_succs block (alloc.vec.Vec.new U32) = ok edges ∧
    id ∈ edges.val ∧ id.val = target

inductive Reachable (blocks : Blocks) : Nat → Prop where
  | entry : Reachable blocks 0
  | edge {origin target} :
      Reachable blocks origin → Successor blocks origin target → Reachable blocks target

private structure Discovery (blocks : Blocks) (map queue : Ids) : Prop where
  size : map.val.length = blocks.val.length
  entry : map.val[0]? = some 0#u32
  unique : queue.val.Nodup
  queued : ∀ i, marked map.val i ↔ i ∈ queue.val.map UScalar.val
  sound : ∀ id ∈ queue.val, Reachable blocks id.val

private theorem entry_seen {map : Ids} (entry : map.val[0]? = some 0#u32) :
    marked map.val 0 := by
  unfold marked slot
  rw [entry]
  intro impossible
  have vals := congrArg UScalar.val impossible
  rw [none_val] at vals
  simp [U32.max, U32.numBits] at vals

private theorem Discovery.queue_length {blocks : Blocks} {map queue : Ids}
    (state : Discovery blocks map queue) : queue.val.length ≤ blocks.val.length := by
  have below : (queue.val.map UScalar.val) ⊆ List.range blocks.val.length := by
    intro i member
    have inside := marked_in_range ((state.queued i).mpr member)
    simpa [List.mem_range, state.size] using inside
  have distinct := state.unique.map (fun _ _ => UScalar.eq_of_val_eq)
  simpa using distinct.length_le_of_subset below

private theorem extend_discovery {blocks : Blocks} {map queue queue' : Ids} {t : Usize}
    {mark item : U32} (state : Discovery blocks map queue)
    (inside : t.val < map.val.length) (unseen : map.val[t.val] = ssa.verify.NONE)
    (used : mark ≠ ssa.verify.NONE) (index : item.val = t.val)
    (graph : Reachable blocks item.val) (append : queue'.val = queue.val ++ [item]) :
    Discovery blocks (map.set t mark) queue' ∧
      (∀ j, marked map.val j → marked (map.set t mark).val j) ∧
      marked (map.set t mark).val t.val := by
  have notSeen : ¬ marked map.val t.val := by
    simp [marked, slot_of_lt inside, unseen]
  have notIn : item ∉ queue.val := by
    intro mem
    exact notSeen ((state.queued t.val).mpr (List.mem_map.mpr ⟨item, mem, index⟩))
  have here : marked (map.set t mark).val t.val := by
    simpa [marked, alloc.vec.Vec.set_val_eq, slot_set_self inside] using used
  have stay (j : Nat) (other : t.val ≠ j) :
      marked (map.set t mark).val j ↔ marked map.val j := by
    simp [marked, alloc.vec.Vec.set_val_eq, slot_set_other other]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, here⟩
  · simpa [alloc.vec.Vec.set_val_eq] using state.size
  · have notEntry : t.val ≠ 0 := by
      intro h
      exact notSeen (h ▸ entry_seen state.entry)
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne notEntry]
    exact state.entry
  · simp [append, List.nodup_append, state.unique]
    intro id previously same
    exact notIn ((UScalar.eq_of_val_eq same) ▸ previously)
  · intro j
    by_cases equal : t.val = j
    · subst j
      exact ⟨fun _ => List.mem_map.mpr ⟨item, by simp [append], index⟩, fun _ => here⟩
    · rw [stay j equal, state.queued j]
      simp [append, index, Ne.symm equal]
  · intro id mem
    simp only [append, List.mem_append, List.mem_singleton] at mem
    rcases mem with prior | rfl
    · exact state.sound id prior
    · exact graph
  · intro j prior
    by_cases equal : t.val = j
    · exact equal ▸ here
    · exact (stay j equal).mpr prior

private structure Gathered (blocks : Blocks) (edges map queue current order : Ids)
    (cursor : Nat) (bad : Bool) : Prop where
  discovery : Discovery blocks current order
  preserves : ∀ i, marked map.val i → marked current.val i
  appended : ∃ added, order.val = queue.val ++ added
  bound : cursor ≤ edges.val.length
  markedPrefix : bad = false → ∀ i < cursor, ∀ id, edges.val[i]? = some id → marked current.val id.val

private theorem gather_successors {blocks : Blocks} {edges map queue finalMap finalQueue : Ids}
    {bad finalBad : Bool} (start : Discovery blocks map queue)
    (fits : blocks.val.length < ssa.verify.NONE.val)
    (reachable : ∀ id ∈ edges.val, Reachable blocks id.val)
    (run : ssa.verify.compact_and_mark_loops_core_loop0_loop0 (alloc.vec.Vec.len blocks)
      map queue bad edges 0#usize = ok (finalMap, finalQueue, finalBad)) :
    Gathered blocks edges map queue finalMap finalQueue edges.val.length finalBad := by
  unfold ssa.verify.compact_and_mark_loops_core_loop0_loop0 at run
  refine loop_success _
    (fun (current, order, bad, i) => Gathered blocks edges map queue current order i.val bad)
    (fun (current, order, bad) =>
      Gathered blocks edges map queue current order edges.val.length bad) ?_ ?_ _ _
    ⟨start, fun _ h => h, ⟨[], by simp⟩, by simp, by simp⟩ run
  · rintro ⟨current, order, dangling, i⟩ next inv step
    simp only [ssa.verify.compact_and_mark_loops_core_loop0_loop0.body, lift, bind_ok] at step
    split at step
    · obtain ⟨target, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨insideEdges, atTarget⟩ := vidx_ok _ _ _ indexed
      obtain ⟨⟨current', order', dangling'⟩, visit, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i', advanced, step⟩ := (bind_eq_ok _ _ _).mp step
      have same : (current', order', dangling', i') = next := by simpa using step
      subst next
      have atNext := add1_ok _ _ advanced
      have finish {updated pending : Ids} (state : Discovery blocks updated pending)
          (preserved : ∀ j, marked current.val j → marked updated.val j)
          (queueExt : ∃ added, pending.val = order.val ++ added)
          (seen : marked updated.val target.val) :
          Gathered blocks edges map queue updated pending i'.val dangling := by
        refine ⟨state, fun j was => preserved j (inv.preserves j was), ?_, by omega, ?_⟩
        · obtain ⟨first, hfirst⟩ := inv.appended
          obtain ⟨last, hlast⟩ := queueExt
          exact ⟨first ++ last, by rw [hlast, hfirst, List.append_assoc]⟩
        · intro okay j before id read
          by_cases prior : j < i.val
          · exact preserved _ (inv.markedPrefix okay j prior id read)
          · have here : j = i.val := by omega
            subst j
            have sameTarget : target = id := by
              simpa only [List.getElem?_eq_getElem insideEdges, ← atTarget, Option.some.injEq]
                using read
            exact sameTarget ▸ seen
      split at visit
      · cases (Result.ok_injective visit)
        exact ⟨inv.discovery, inv.preserves, inv.appended, by omega, by simp⟩
      · obtain ⟨old, read, visit⟩ := (bind_eq_ok _ _ _).mp visit
        obtain ⟨⟨updated, pending⟩, changed, done⟩ := (bind_eq_ok _ _ _).mp visit
        cases (Result.ok_injective done)
        let t := UScalar.cast .Usize target
        obtain ⟨oldInside, oldValue⟩ := vidx_ok _ _ _ read
        have index : t.val = target.val := cast_usize _
        split at changed
        · rename_i missing
          obtain ⟨⟨_, put⟩, indexedMut, changed⟩ := (bind_eq_ok _ _ _).mp changed
          obtain ⟨inside, _, rfl⟩ := vidx_mut_ok _ _ _ _ indexedMut
          obtain ⟨order'', pushed, changed⟩ := (bind_eq_ok _ _ _).mp changed
          cases (Result.ok_injective changed)
          have length := inv.discovery.queue_length
          have markFits : (alloc.vec.Vec.len order).val < ssa.verify.NONE.val := by
            simp only [alloc.vec.Vec.len] at ⊢
            simpa using Nat.lt_of_le_of_lt length fits
          have targetFits : t.val < ssa.verify.NONE.val := by
            have size := inv.discovery.size
            have original : t.val < blocks.val.length := size ▸ inside
            exact Nat.lt_trans original fits
          have key := (node_id_cast t targetFits).1
          have pushedContents := push_ok _ _ _ pushed
          have hit : target ∈ edges.val := by rw [atTarget]; exact List.getElem_mem _
          have reached := reachable target hit
          have graph : Reachable blocks (UScalar.cast .U32 t).val := by
            simpa only [key, index] using reached
          obtain ⟨state, preserves, now⟩ := extend_discovery inv.discovery inside
            (oldValue.symm.trans missing) (node_id_cast _ markFits).2 key graph pushedContents
          exact finish state preserves ⟨[UScalar.cast .U32 t], pushedContents⟩
            (by
              change marked (current.set t (UScalar.cast .U32 order.len)).val t.val at now
              rwa [index] at now)
        · rename_i existsAlready
          cases (Result.ok_injective changed)
          have now : marked current.val target.val := by
            rw [← index, marked, slot_of_lt oldInside, ← oldValue]
            exact existsAlready
          exact finish inv.discovery (fun _ h => h) ⟨[], by simp⟩ now
    · simp at step
  · rintro ⟨current, order, dangling, i⟩ result inv step
    simp only [ssa.verify.compact_and_mark_loops_core_loop0_loop0.body, lift, bind_ok] at step
    split at step
    · obtain ⟨target, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i', _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · rename_i complete
      have past : edges.val.length ≤ i.val := by simpa using complete
      have doneAt : i.val = edges.val.length := Nat.le_antisymm inv.bound past
      have same : (current, order, dangling) = result := by simpa using step
      subst result
      exact doneAt ▸ inv

private structure CheckedQueue (blocks : Blocks) (map queue : Ids) (cursor : Nat)
    (bad : Bool) : Prop where
  discovery : Discovery blocks map queue
  bound : cursor ≤ queue.val.length
  closed : bad = false → ∀ i < cursor, ∀ origin, queue.val[i]? = some origin →
    ∀ target, Successor blocks origin.val target → marked map.val target

private def ReachabilityMap (blocks : Blocks) (result : Ids × Bool) : Prop :=
  result.1.val.length = blocks.val.length ∧ result.1.val[0]? = some 0#u32 ∧
    (result.2 = false → ∀ i, marked result.1.val i ↔ Reachable blocks i)

private theorem finish_discovery {blocks : Blocks} {map queue : Ids}
    (state : CheckedQueue blocks map queue queue.val.length false) :
    ReachabilityMap blocks (map, false) := by
  refine ⟨state.discovery.size, state.discovery.entry, fun okay i => ?_⟩
  constructor
  · intro found
    obtain ⟨id, inQueue, rfl⟩ := List.mem_map.mp ((state.discovery.queued i).mp found)
    exact state.discovery.sound id inQueue
  · intro found
    induction found with
    | entry => exact entry_seen state.discovery.entry
    | edge earlier edge ih =>
      obtain ⟨id, inQueue, idVal⟩ := List.mem_map.mp ((state.discovery.queued _).mp ih)
      obtain ⟨j, inside, read⟩ := List.mem_iff_getElem.mp inQueue
      have readId : queue.val[j]? = some id := by
        rw [List.getElem?_eq_getElem inside, read]
      exact state.closed okay j inside id readId _ (idVal ▸ edge)

private theorem traverse {blocks : Blocks} {map queue visited : Ids} {bad : Bool}
    (start : Discovery blocks map queue) (fits : blocks.val.length < ssa.verify.NONE.val)
    (run : ssa.verify.compact_and_mark_loops_core_loop0 blocks (alloc.vec.Vec.len blocks)
      map queue 0#usize false = ok (visited, bad)) :
    ReachabilityMap blocks (visited, bad) := by
  unfold ssa.verify.compact_and_mark_loops_core_loop0 at run
  refine loop_success _
    (fun (current, order, wi, bad) => CheckedQueue blocks current order wi.val bad)
    (ReachabilityMap blocks) ?_ ?_ _ _ ⟨start, by simp, by simp⟩ run
  · rintro ⟨current, order, wi, dangling⟩ next inv step
    simp only [ssa.verify.compact_and_mark_loops_core_loop0.body, lift, bind_ok] at step
    split at step
    · rename_i pending
      have insideQueue : wi.val < order.val.length := by simpa using pending
      split at step
      · simp at step
      · rename_i clear
        have wasClear : dangling = false := by simpa using clear
        obtain ⟨b, readOrigin, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, originRead⟩ := vidx_ok _ _ _ readOrigin
        have atOrigin : order.val[wi.val]? = some b := by
          rw [List.getElem?_eq_getElem insideQueue, ← originRead]
        obtain ⟨wi', advance, step⟩ := (bind_eq_ok _ _ _).mp step
        have nextIndex := add1_ok _ _ advance
        split at step
        · have same : (current, order, wi', true) = next := by simpa using step
          subst next
          exact ⟨inv.discovery, by omega, by simp⟩
        · obtain ⟨block, readBlock, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨targets, succs, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨visited, queued, bad'⟩, added, step⟩ := (bind_eq_ok _ _ _).mp step
          have same : (visited, queued, wi', bad') = next := by simpa using step
          subst next
          obtain ⟨bInside, atB⟩ := vidx_ok _ _ _ readBlock
          have original : blocks.val[b.val]? = some block := by
            rw [← cast_usize b, List.getElem?_eq_getElem bInside, ← atB]
          have reachB : Reachable blocks b.val := by
            apply inv.discovery.sound
            rw [originRead]
            exact List.getElem_mem _
          have reachT : ∀ t ∈ targets.val, Reachable blocks t.val := fun t mem =>
            .edge reachB ⟨block, targets, t, original, succs, mem, rfl⟩
          have gathered := gather_successors inv.discovery fits reachT added
          obtain ⟨more, queueExt⟩ := gathered.appended
          have oldRead (j : Nat) (inside : j < order.val.length) :
              queued.val[j]? = order.val[j]? := by
            rw [queueExt, List.getElem?_append_left inside]
          refine ⟨gathered.discovery, ?_, ?_⟩
          · rw [queueExt, List.length_append, nextIndex]
            omega
          · intro okay j processed origin atRow target transfer
            have inPrefix : j < order.val.length := by omega
            rw [oldRead j inPrefix] at atRow
            by_cases earlier : j < wi.val
            · exact gathered.preserves _ (inv.closed wasClear j earlier origin atRow target transfer)
            · have here : j = wi.val := by omega
              subst j
              have eq : b = origin := Option.some.inj (atOrigin.symm.trans atRow)
              subst origin
              obtain ⟨originalBlock, out, id, blockAt, outRun, inOut, targetVal⟩ := transfer
              have eq : block = originalBlock := Option.some.inj (original.symm.trans blockAt)
              subst originalBlock
              have eq : targets = out := Result.ok_injective (succs.symm.trans outRun)
              subst out
              obtain ⟨j, inside, read⟩ := List.mem_iff_getElem.mp inOut
              have atTarget : targets.val[j]? = some id := by
                rw [List.getElem?_eq_getElem inside, read]
              exact targetVal ▸ gathered.markedPrefix okay j inside id atTarget
    · simp at step
  · rintro ⟨current, order, wi, dangling⟩ result inv step
    simp only [ssa.verify.compact_and_mark_loops_core_loop0.body, lift, bind_ok] at step
    split at step
    · split at step
      · rename_i failed
        have same : (current, dangling) = result := by simpa using step
        subst result
        refine ⟨inv.discovery.size, inv.discovery.entry, fun h => ?_⟩
        change dangling = false at h
        rw [h] at failed
        contradiction
      · obtain ⟨b, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨wi', _, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · simp at step
        · obtain ⟨block, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨targets, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨_, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
          simp at step
    · rename_i exhausted
      have pastEnd : order.val.length ≤ wi.val := by simpa using exhausted
      have doneAt : wi.val = order.val.length := Nat.le_antisymm inv.bound pastEnd
      have same : (current, dangling) = result := by simpa using step
      subst result
      refine ⟨inv.discovery.size, inv.discovery.entry, fun h => ?_⟩
      change dangling = false at h
      subst dangling
      change CheckedQueue blocks current order wi.val false at inv
      rw [doneAt] at inv
      exact (finish_discovery inv).2.2 rfl

/-- On a successful traversal with no dangling edge, a block is marked
exactly when reachable from the original entry. The input length fits below
the sentinel reserved by the production discovery table. -/
theorem visit_reachable {blocks : Blocks} {map queue visited : Ids}
    (fits : blocks.val.length < ssa.verify.NONE.val)
    (size : map.val.length = blocks.val.length) (entry : map.val[0]? = some 0#u32)
    (alone : ∀ i, marked map.val i → i = 0)
    (seed : queue.val = [0#u32])
    (run : ssa.verify.compact_and_mark_loops_core_loop0 blocks (alloc.vec.Vec.len blocks)
      map queue 0#usize false = ok (visited, false)) :
    visited.val.length = blocks.val.length ∧ visited.val[0]? = some 0#u32 ∧
      ∀ i, marked visited.val i ↔ Reachable blocks i := by
  have start : Discovery blocks map queue := by
    refine ⟨size, entry, by simp [seed], ?_, ?_⟩
    · intro i
      simp only [seed, List.map_cons, List.map_nil, List.mem_singleton]
      exact ⟨alone i, fun a => a.symm ▸ entry_seen entry⟩
    · intro id member
      simp only [seed, List.mem_singleton] at member
      subst id
      exact .entry
  obtain ⟨size, entry, correct⟩ := traverse start fits run
  exact ⟨size, entry, correct rfl⟩

end BeamcProofs.Opt.Extracted.LiftReachability
