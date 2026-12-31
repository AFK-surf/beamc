import BeamcProofs.Top.LiftHopF0NameIds

/-! **`name_ids` gives equal ids only to equal names** (Front C, `EXPORT-ENTRY-F0`). -/

namespace BeamcProofs.Frontend.NameIds

open Aeneas Aeneas.Std Result beamc_core beam
open BeamcProofs.Lift.AtomTable (bind_ok_iff add_one_val slice_index_ok vec_index_ok vec_index_mut_ok
  cast_u32_usize)

/-- Every position listed before `k` holds an id naming a position with the same name. -/
def IdsInv (names : Slice String) (order : alloc.vec.Vec U32) (ids : alloc.vec.Vec U32) (k : Nat) : Prop :=
  ids.val.length = names.val.length ∧
  ∀ j < k, ∀ a, order.val[j]? = some a →
    ∃ w : U32, ids.val[a.val]? = some w ∧ names.val[w.val]? = names.val[a.val]?

theorem name_ids_loop1_inv {names : Slice String} {order : alloc.vec.Vec U32}
    (distinct : (order.val.map (·.val)).Nodup)
    (below : ∀ v ∈ order.val.map (·.val), v < names.val.length) :
    ∀ (K : Nat) (ids : alloc.vec.Vec U32) (k : Usize) (out : alloc.vec.Vec U32),
      order.val.length - k.val = K →
      beam.keys.name_ids_loop1 names order ids k = ok out →
      IdsInv names order ids k.val → IdsInv names order out order.val.length := by
  intro K
  induction K with
  | zero =>
    intro ids k out hK h inv
    have hge : ¬ k < alloc.vec.Vec.len order := by
      intro lt
      have : k.val < (alloc.vec.Vec.len order).val := lt
      rw [alloc.vec.Vec.len_val] at this; simp only [alloc.vec.Vec.length] at this; omega
    unfold beam.keys.name_ids_loop1 at h
    simp only [hge, ↓reduceIte] at h
    obtain rfl := Result.ok_injective h
    exact ⟨inv.1, fun j hj a at' => inv.2 j (by omega) a at'⟩
  | succ K ih =>
    intro ids k out hK h inv
    have hlt : k < alloc.vec.Vec.len order := by
      show k.val < (alloc.vec.Vec.len order).val
      rw [alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length]; omega
    unfold beam.keys.name_ids_loop1 at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨a, ha, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨hka, rfl⟩ := vec_index_ok ha
    obtain ⟨same, hsame, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨ids1, hids1, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨k1, hk1, h⟩ := (bind_ok_iff _ _ _).mp h
    have nk := add_one_val hk1
    have aAt : order.val[k.val]? = some order.val[k.val] := List.getElem?_eq_getElem hka
    -- the position `a` gets an id naming a position with its name
    have written : ∃ w : U32, ids1.val = ids.val.set order.val[k.val].val w ∧
        names.val[w.val]? = names.val[order.val[k.val].val]? := by
      cases same with
      | true =>
        split at hsame
        · rename_i pos
          obtain ⟨i1, hi1, hsame⟩ := (bind_ok_iff _ _ _).mp hsame
          obtain ⟨pr, hpr, hsame⟩ := (bind_ok_iff _ _ _).mp hsame
          obtain ⟨hpi, rfl⟩ := vec_index_ok hpr
          obtain ⟨i2, hi2, hsame⟩ := (bind_ok_iff _ _ _).mp hsame
          obtain ⟨s, hs, hsame⟩ := (bind_ok_iff _ _ _).mp hsame
          obtain ⟨x, hx, hsame⟩ := (bind_ok_iff _ _ _).mp hsame
          obtain ⟨i3, hi3, hsame⟩ := (bind_ok_iff _ _ _).mp hsame
          obtain ⟨s1, hs1, hsame⟩ := (bind_ok_iff _ _ _).mp hsame
          obtain ⟨y, hy, hsame⟩ := (bind_ok_iff _ _ _).mp hsame
          obtain ⟨s2, hs2, hsame⟩ := (bind_ok_iff _ _ _).mp hsame
          obtain ⟨s3, hs3, hsame⟩ := (bind_ok_iff _ _ _).mp hsame
          obtain ⟨i4, hi4, hsame⟩ := (bind_ok_iff _ _ _).mp hsame
          split at hsame
          · rename_i zero
            subst zero
            have eqNames := names_cmp_eq hx hy hs2 hs3 hi4
            obtain ⟨hsi, rfl⟩ := slice_index_ok hs
            obtain ⟨hs1i, rfl⟩ := slice_index_ok hs1
            have i2v : i2.val = (order.val[i1.val]).val := by
              rw [← Result.ok_injective hi2]; exact cast_u32_usize _
            have i3v : i3.val = (order.val[k.val]).val := by
              rw [← Result.ok_injective hi3]; exact cast_u32_usize _
            -- the id written is the predecessor's
            have i1v : i1.val = k.val - 1 := by
              have := UScalar.sub_equiv k 1#usize
              rw [hi1] at this; simp at this; omega
            have kpos : 0 < k.val := pos
            obtain ⟨j1, hj1, hA⟩ := (bind_ok_iff _ _ _).mp hids1
            obtain ⟨q, hq, hB⟩ := (bind_ok_iff _ _ _).mp hA
            obtain ⟨hqi, rfl⟩ := vec_index_ok hq
            obtain ⟨j3, hj3, hC⟩ := (bind_ok_iff _ _ _).mp hB
            obtain ⟨w, hw, hD⟩ := (bind_ok_iff _ _ _).mp hC
            obtain ⟨hwi, rfl⟩ := vec_index_ok hw
            obtain ⟨j5, hj5, hE⟩ := (bind_ok_iff _ _ _).mp hD
            obtain ⟨⟨_, back⟩, hback, hfin⟩ := (bind_ok_iff _ _ _).mp hE
            obtain ⟨_, backEq⟩ := vec_index_mut_ok hback
            have j1v : i1 = j1 := by
              apply UScalar.eq_of_val_eq
              have := UScalar.sub_equiv k 1#usize
              rw [hj1] at this; simp at this; omega
            subst j1v
            have j3v : j3.val = (order.val[i1.val]).val := by
              rw [← Result.ok_injective hj3]; exact cast_u32_usize _
            have j5v : j5.val = (order.val[k.val]).val := by
              rw [← Result.ok_injective hj5]; exact cast_u32_usize _
            obtain ⟨w', w'At, w'Name⟩ := inv.2 i1.val (by omega) order.val[i1.val]
              (List.getElem?_eq_getElem hpi)
            have wEq : ids.val[j3.val] = w' := by
              have e : ids.val[j3.val]? = some w' := by rw [j3v]; exact w'At
              exact Option.some.inj ((List.getElem?_eq_getElem hwi).symm.trans e)
            refine ⟨ids.val[j3.val], ?_, ?_⟩
            · rw [← Result.ok_injective hfin, backEq, j5v]
            · rw [wEq, w'Name, ← i2v, ← i3v]
              rw [List.getElem?_eq_getElem hsi, List.getElem?_eq_getElem hs1i]
              exact congrArg some eqNames
          · simp at hsame
        · simp at hsame
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hids1
        obtain ⟨j1, hj1, hids1⟩ := (bind_ok_iff _ _ _).mp hids1
        obtain ⟨⟨_, back⟩, hback, hids1⟩ := (bind_ok_iff _ _ _).mp hids1
        obtain ⟨_, backEq⟩ := vec_index_mut_ok hback
        have j1v : j1.val = (order.val[k.val]).val := by
          rw [← Result.ok_injective hj1]; exact cast_u32_usize _
        exact ⟨order.val[k.val], by rw [← Result.ok_injective hids1, backEq, j1v], rfl⟩
    obtain ⟨w, idsEq, wName⟩ := written
    refine ih ids1 k1 out (by omega) h ⟨?_, ?_⟩
    · rw [idsEq, List.length_set]; exact inv.1
    · intro j hj b at'
      rcases Nat.lt_or_ge j k.val with old | new
      · obtain ⟨w2, w2At, w2Name⟩ := inv.2 j old b at'
        refine ⟨w2, ?_, w2Name⟩
        rw [idsEq, List.getElem?_set_ne]
        · exact w2At
        · intro same
          have jLen : j < order.val.length := (List.getElem?_eq_some_iff.mp at').1
          have := (List.Nodup.getElem_inj_iff distinct (i := j) (j := k.val)
            (hi := by simpa using jLen) (hj := by simpa using hka)).mp (by
              simp only [List.getElem_map]
              rw [Option.some.inj ((List.getElem?_eq_getElem jLen).symm.trans at')]
              exact same.symm)
          omega
      · have jk : j = k.val := by omega
        subst jk
        rw [aAt] at at'
        obtain rfl := Option.some.inj at'
        refine ⟨w, ?_, wName⟩
        rw [idsEq, List.getElem?_set_self (by
          rw [inv.1]; exact below _ (List.mem_map.mpr ⟨_, List.getElem_mem hka, rfl⟩))]

/-- **`name_ids` gives two positions the same id only if they hold the same name.** -/
theorem name_ids_same {names : Slice String} {ids : alloc.vec.Vec U32}
    (h : beam.keys.name_ids names = ok (some ids)) :
    ∀ (x y : Nat) (v : U32), ids.val[x]? = some v → ids.val[y]? = some v → names.val[x]? = names.val[y]? := by
  unfold beam.keys.name_ids at h
  obtain ⟨order1, _, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨⟨sl, back⟩, _, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨s1, _, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_ok_iff _ _ _).mp h
  split at h
  · rename_i bTrue
    subst bTrue
    obtain ⟨ids0, hids0, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨ids1, hloop, h⟩ := (bind_ok_iff _ _ _).mp h
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    -- the order is a permutation of the positions
    unfold beam.keys.is_name_order at hb
    obtain ⟨seen, hseen, hb⟩ := (bind_ok_iff _ _ _).mp hb
    have seenVal : seen.val = List.replicate names.val.length false := by
      have := BeamcProofs.Frontend.of_spec (alloc.vec.Vec.resize_spec _ _ _ _ rfl) hseen
      simpa [alloc.vec.Vec.new, List.resize, Slice.len_val] using this
    let order := alloc.vec.Vec.deref (back s1)
    by_cases hlenP : Slice.len order = Slice.len names
    · simp only [order, hlenP, decide_true] at hb
      have lenEq : order.val.length = names.val.length := by
        have e := congrArg UScalar.val hlenP
        simpa [Slice.len_val] using e
      obtain ⟨seen', ⟨_, _, nodup, below⟩⟩ := name_order_loop _ seen 0#usize rfl hb
        ⟨by rw [seenVal]; simp,
         fun q b at' => by
           rw [seenVal, List.getElem?_replicate] at at'
           split at at'
           · obtain rfl := Option.some.inj at'; simp
           · simp at at',
         by simp, by simp⟩
      rw [List.take_length] at nodup below
      have ids0Len : ids0.val.length = names.val.length := by
        have := BeamcProofs.Frontend.of_spec (alloc.vec.Vec.resize_spec _ _ _ _ rfl) hids0
        simpa [alloc.vec.Vec.new, List.resize, Slice.len_val] using congrArg List.length this
      have inv := name_ids_loop1_inv (names := names) (order := back s1)
        (by simpa [order] using nodup) (by simpa [order] using below) _ ids0 0#usize ids1 rfl hloop
        ⟨ids0Len, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      have cover : ∀ x, x < names.val.length → ∃ (j : Nat) (a : U32), (back s1).val[j]? = some a ∧ a.val = x := by
        intro x xLt
        have nd : ((back s1).val.map (·.val)).Nodup := by simpa [order] using nodup
        have bl : ∀ v ∈ (back s1).val.map (·.val), v < names.val.length := by simpa [order] using below
        have sub := nd.subperm (l₂ := List.range names.val.length) (fun v hv => List.mem_range.mpr (bl v hv))
        have perm := sub.perm_of_length_le (by simp; simpa [order] using lenEq.ge)
        obtain ⟨a, am, ax⟩ : ∃ a : U32, a ∈ (back s1).val ∧ a.val = x :=
          List.mem_map.mp (perm.mem_iff.mpr (List.mem_range.mpr xLt))
        obtain ⟨j, jAt⟩ := List.mem_iff_getElem?.mp am
        exact ⟨j, a, jAt, ax⟩
      intro x y v hx hy
      have named : ∀ z : Nat, ids1.val[z]? = some v → names.val[z]? = names.val[v.val]? := by
        intro z hz
        have zLt : z < names.val.length := by
          rw [← inv.1]; exact (List.getElem?_eq_some_iff.mp hz).1
        obtain ⟨j, a, jAt, az⟩ := cover z zLt
        obtain ⟨w, wAt, wName⟩ := inv.2 j (List.getElem?_eq_some_iff.mp jAt).1 a jAt
        rw [az] at wAt wName
        rw [hz] at wAt
        obtain rfl := Option.some.inj wAt
        exact wName.symm
      rw [named x hx, named y hy]
    · simp only [order, hlenP, decide_false] at hb
      exact absurd (name_order_false hb) (by simp)
  · simp at h

end BeamcProofs.Frontend.NameIds
