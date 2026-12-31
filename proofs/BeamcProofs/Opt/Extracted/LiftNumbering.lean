import BeamcProofs.Opt.Extracted.LiftCompaction

namespace BeamcProofs.Opt.Extracted.LiftNumbering

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open BeamcProofs.Ssa (add1_ok bind_eq_ok none_val sidx_ok)

private abbrev Ids := alloc.vec.Vec U32

/-- The rank of an original block among non-sentinel entries strictly before it. -/
def reachableRank (map : List U32) (i : Nat) : Nat :=
  ((map.take i).filter (· != ssa.verify.NONE)).length

def compactId (map : List U32) (i : Nat) : Nat :=
  if map[i]? = some ssa.verify.NONE then ssa.verify.NONE.val else reachableRank map i

theorem rank_step (map : List U32) (i : Nat) (inside : i < map.length) :
    reachableRank map (i + 1) =
      reachableRank map i + if map[i] = ssa.verify.NONE then 0 else 1 := by
  rw [reachableRank, List.take_succ_eq_append_getElem inside, List.filter_append,
    List.length_append, reachableRank]
  by_cases same : map[i] = ssa.verify.NONE <;> simp [same]

theorem rank_mono (map : List U32) {i j : Nat} (order : i ≤ j) :
    reachableRank map i ≤ reachableRank map j :=
  ((List.take_sublist_take_left (l := map) order).filter (· != ssa.verify.NONE)).length_le

/-- Each dense position comes from a non-sentinel entry in the scanned prefix. -/
theorem rank_origin (map : List U32) (i : Nat) (bounded : i ≤ map.length)
    (j : Nat) (inside : j < reachableRank map i) :
    ∃ k, k < i ∧ k < map.length ∧
      map[k]?.any (· != ssa.verify.NONE) = true ∧ reachableRank map k = j := by
  induction i with
  | zero => simp [reachableRank] at inside
  | succ i prior =>
    have atI : i < map.length := by omega
    have step := rank_step map i atI
    by_cases earlier : j < reachableRank map i
    · obtain ⟨k, below, inMap, present, rank⟩ := prior (by omega) earlier
      exact ⟨k, by omega, inMap, present, rank⟩
    · by_cases absent : map[i] = ssa.verify.NONE
      · simp only [ite_eq_left absent, Nat.add_zero] at step
        omega
      · rw [ite_eq_right absent] at step
        refine ⟨i, Nat.lt_succ_self _, atI, ?_, ?_⟩
        · simp [List.getElem?_eq_getElem atI, absent]
        · omega

private def Numbered (map : List U32) (ids : Ids) (next : U32) (i : Nat) : Prop :=
  ids.val.length = map.length ∧ i ≤ map.length ∧ next.val = reachableRank map i ∧
    (∀ j < i, ids.val[j]?.map UScalar.val = some (compactId map j)) ∧
    (∀ j, i ≤ j → j < map.length → ids.val[j]? = some ssa.verify.NONE)

private theorem extend_numbering {map : List U32} {ids : Ids} {next : U32}
    {i : Usize} (invariant : Numbered map ids next i.val)
    (inside : i.val < map.length) (absent : map[i.val] = ssa.verify.NONE) :
    Numbered map ids next (i.val + 1) := by
  obtain ⟨size, _, count, assigned, pending⟩ := invariant
  refine ⟨size, by omega, ?_, ?_, ?_⟩
  · rw [rank_step map i.val inside, ite_eq_left absent, Nat.add_zero, count]
  · intro j earlier
    by_cases here : j = i.val
    · subst j
      simp [pending _ (Nat.le_refl _) inside, compactId, List.getElem?_eq_getElem inside, absent]
    · exact assigned j (by omega)
  · intro j after within
    exact pending j (by omega) within

private theorem extend_visited {map : List U32} {ids : Ids} {next next' : U32}
    {i : Usize} (invariant : Numbered map ids next i.val)
    (inside : i.val < map.length) (present : map[i.val] ≠ ssa.verify.NONE)
    (advanced : next + 1#u32 = ok next') :
    Numbered map (ids.set i next) next' (i.val + 1) := by
  obtain ⟨size, _, count, assigned, pending⟩ := invariant
  have nextVal : next'.val = next.val + 1 := by
    have h := UScalar.add_equiv next 1#u32
    rw [advanced] at h
    simp at h
    simpa using h.2.1
  refine ⟨by rw [alloc.vec.Vec.set_val_eq, List.length_set, size], by omega, ?_, ?_, ?_⟩
  · rw [rank_step map i.val inside, ite_eq_right present, nextVal, count]
  · intro j earlier
    rw [alloc.vec.Vec.set_val_eq]
    by_cases here : j = i.val
    · subst j
      have idInside : i.val < ids.val.length := by omega
      rw [List.getElem?_set_self idInside]
      simp [compactId, List.getElem?_eq_getElem inside, present, count]
    · rw [List.getElem?_set_ne (Ne.symm here)]
      exact assigned j (by omega)
  · intro j after within
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : i.val ≠ j)]
    exact pending j (by omega) within

/-- Compaction preserves original block order. Each reachable block gets the number
of reachable blocks before it, and each unvisited slot keeps the sentinel. -/
theorem compact_ids_rank {map : Slice U32} {ids : Ids} {count : U32}
    (run : ssa.verify.compact_ids map = ok (ids, count)) :
    ids.val.length = map.val.length ∧ count.val = reachableRank map.val map.val.length ∧
    ∀ i < map.val.length, ids.val[i]?.map UScalar.val = some (compactId map.val i) := by
  unfold ssa.verify.compact_ids at run
  obtain ⟨initial, resized, run⟩ := (bind_eq_ok _ _ _).mp run
  have resizeSpec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
    (Slice.len map) ssa.verify.NONE rfl
  rw [resized] at resizeSpec
  have contents : initial.val = List.replicate map.val.length ssa.verify.NONE := by
    simpa [List.resize, Slice.len] using (WP.spec_ok initial).mp resizeSpec
  have start : Numbered map.val initial 0#u32 0 := by
    refine ⟨by simp [contents], by simp, by simp [reachableRank], ?_, ?_⟩
    · intro j impossible
      omega
    · intro j _ within
      simp [contents, within]
  unfold ssa.verify.compact_ids_loop at run
  refine loop_success _
    (fun (s : Ids × U32 × Usize) => Numbered map.val s.1 s.2.1 s.2.2.val)
    (fun (res : Ids × U32) => res.1.val.length = map.val.length ∧
      res.2.val = reachableRank map.val map.val.length ∧
      ∀ i < map.val.length, res.1.val[i]?.map UScalar.val = some (compactId map.val i))
    ?_ ?_ _ _ start run
  · rintro ⟨current, next, i⟩ state invariant step
    simp only [ssa.verify.compact_ids_loop.body] at step
    split at step
    · obtain ⟨tag, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, tagEq⟩ := sidx_ok _ _ _ indexed
      by_cases absent : tag = ssa.verify.NONE
      · simp only [absent, bne_self_eq_false, Bool.false_eq_true, ite_false, bind_ok] at step
        obtain ⟨i', advanced, step⟩ := (bind_eq_ok _ _ _).mp step
        have same : (current, next, i') = state := by simpa using step
        subst state
        rw [show i'.val = i.val + 1 from add1_ok _ _ advanced]
        exact extend_numbering invariant inside (tagEq ▸ absent)
      · have present : (tag != ssa.verify.NONE) = true := by simp [absent]
        simp only [present, ite_true] at step
        obtain ⟨⟨updated, next'⟩, update, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨old, back⟩, indexed, update⟩ := (bind_eq_ok _ _ _).mp update
        obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ indexed
        obtain ⟨incremented, advanced, update⟩ := (bind_eq_ok _ _ _).mp update
        have sameUpdate : (current.set i next, incremented) = (updated, next') :=
          Result.ok_injective update
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj sameUpdate
        obtain ⟨i', cursor, step⟩ := (bind_eq_ok _ _ _).mp step
        have same : (current.set i next, incremented, i') = state := by simpa using step
        subst state
        rw [show i'.val = i.val + 1 from add1_ok _ _ cursor]
        exact extend_visited invariant inside (tagEq ▸ absent) advanced
    · simp at step
  · rintro ⟨current, next, i⟩ res invariant step
    change Numbered map.val current next i.val at invariant
    simp only [ssa.verify.compact_ids_loop.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i done
      have endReached : map.val.length ≤ i.val := by simpa [Slice.len] using done
      obtain ⟨size, bounded, ranked, assigned, _⟩ := invariant
      have atEnd : i.val = map.val.length := by omega
      have same : (current, next) = res := by simpa using step
      subst res
      exact ⟨size, atEnd ▸ ranked, atEnd ▸ assigned⟩

/-- For every original reachable block the production map gives a valid dense ID.
In particular, the sentinel cannot be mistaken for a new block. -/
theorem compact_ids_reachable {map : Slice U32} {ids : Ids} {count : U32}
    (run : ssa.verify.compact_ids map = ok (ids, count))
    {i : Nat} (inside : i < map.val.length) (visited : map.val[i] ≠ ssa.verify.NONE) :
    ids.val[i]?.map UScalar.val = some (reachableRank map.val i) ∧ reachableRank map.val i < count.val := by
  obtain ⟨_, total, assigned⟩ := compact_ids_rank run
  have strict := rank_step map.val i inside
  rw [ite_eq_right visited] at strict
  have bound := rank_mono map.val (show i + 1 ≤ map.val.length by omega)
  refine ⟨?_, by omega⟩
  simpa [compactId, List.getElem?_eq_getElem inside, visited] using assigned i inside

/-- The dense IDs have exactly the same set of non-sentinel positions as the
reachability map, so using either array to compute a retained block's rank
gives the same position. -/
theorem compact_ids_same_rank {map : Slice U32} {ids : Ids} {count : U32}
    (run : ssa.verify.compact_ids map = ok (ids, count)) :
    ∀ i, i ≤ map.val.length → reachableRank ids.val i = reachableRank map.val i := by
  obtain ⟨size, _, assigned⟩ := compact_ids_rank run
  intro i
  induction i with
  | zero => simp [reachableRank]
  | succ i prior =>
    intro bound
    have inside : i < map.val.length := by omega
    have idInside : i < ids.val.length := by omega
    have atId := assigned i inside
    rw [List.getElem?_eq_getElem idInside] at atId
    have idVal : ids.val[i].val = compactId map.val i := by simpa using atId
    have same : ids.val[i] = ssa.verify.NONE ↔ map.val[i] = ssa.verify.NONE := by
      by_cases absent : map.val[i] = ssa.verify.NONE
      · simp only [compactId, List.getElem?_eq_getElem inside, absent, ite_true] at idVal
        have eq : ids.val[i] = ssa.verify.NONE := by scalar_tac
        simp [eq, absent]
      · have rank := (compact_ids_reachable run inside absent).2
        have finite : count.val ≤ ssa.verify.NONE.val := by
          rw [none_val]
          scalar_tac
        simp only [compactId, List.getElem?_eq_getElem inside, Option.some.injEq, absent,
          ite_false] at idVal
        have ne : ids.val[i] ≠ ssa.verify.NONE := by
          intro eq
          rw [eq] at idVal
          omega
        simp [ne, absent]
    rw [rank_step _ _ idInside, rank_step _ _ inside, prior (by omega)]
    simp [same]

end BeamcProofs.Opt.Extracted.LiftNumbering
