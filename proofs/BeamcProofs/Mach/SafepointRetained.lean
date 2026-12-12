/- The owner table that `select_function` publishes (`mach::retained_safepoint_owners`) and
the safepoint maps that `mach::omit_safepoints` compacts drop the same skipped indices and keep
the rest in order, so `PhysMachFunction.safepoint_owners[j]` is the owner of
`PhysMachFunction.safepoints[j]`. -/
import BeamcCore.Mach.Funs
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.ScalarEval

namespace BeamcProofs.Mach

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Ssa (bind_eq_ok)

/-- Whether `skipped` names index `i` (entries out of range name nothing). -/
def skippedBy (skipped : List U32) (i : Nat) : Bool := skipped.any (fun s => s.val == i)

/-- `l` without the indices `skip` names, in order. -/
def keepUnskipped {α : Type} (skip : Nat → Bool) (l : List α) : List α :=
  (List.range l.length).filterMap (fun i => if skip i then none else l[i]?)

/-- Nothing skipped keeps the whole list. -/
theorem keepUnskipped_none {α : Type} (l : List α) : keepUnskipped (fun _ => false) l = l := by
  unfold keepUnskipped
  simp only [Bool.false_eq_true, ite_false]
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
    have pre : (List.range l.length).filterMap (fun i => (l ++ [x])[i]?) =
        (List.range l.length).filterMap (fun i => l[i]?) := by
      apply List.filterMap_congr
      intro i hi
      rw [List.mem_range] at hi
      rw [List.getElem?_append_left hi]
    rw [pre, ih]
    simp

/-- One more index of the scan: the prefix result grows by that element unless it is skipped. -/
private theorem keep_range_succ {α : Type} (skip : Nat → Bool) (l : List α) (i : Nat)
    (hi : i < l.length) :
    (List.range (i + 1)).filterMap (fun j => if skip j then none else l[j]?) =
      (List.range i).filterMap (fun j => if skip j then none else l[j]?) ++
        (if skip i then [] else [l[i]]) := by
  rw [List.range_succ, List.filterMap_append]
  congr 1
  by_cases h : skip i
  · simp [h]
  · simp [h, List.getElem?_eq_getElem hi]

private theorem skippedBy_take_succ (skipped : List U32) (k : Nat) (hk : k < skipped.length)
    (j : Nat) :
    skippedBy (skipped.take (k + 1)) j =
      (skippedBy (skipped.take k) j || skipped[k].val == j) := by
  unfold skippedBy
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.any_append]
  simp

private theorem clone_bool (b : Bool) : core.clone.CloneBool.clone b = ok b := rfl

/-- The mask loop: `keep[j]` ends up `false` exactly at the skipped indices. -/
private theorem retained_loop0_spec (skipped : Slice U32) (keep : alloc.vec.Vec Bool)
    (hkeep : ∀ j < keep.val.length, keep.val[j]? = some true) :
    mach.retained_safepoint_owners_loop0 skipped keep 0#usize ⦃ keep' =>
      keep'.val.length = keep.val.length ∧
      ∀ j < keep.val.length, keep'.val[j]? = some (!skippedBy skipped.val j) ⦄ := by
  unfold mach.retained_safepoint_owners_loop0
  apply loop.spec_decr_nat (fun (x : alloc.vec.Vec Bool × Usize) => skipped.val.length - x.2.val)
    (fun x => x.2.val ≤ skipped.val.length ∧ x.1.val.length = keep.val.length ∧
      ∀ j < keep.val.length, x.1.val[j]? = some (!skippedBy (skipped.val.take x.2.val) j))
  · rintro ⟨kp, k⟩ ⟨hk, hlen, hinv⟩
    simp only at hk hlen hinv
    simp only [mach.retained_safepoint_owners_loop0.body]
    split
    · step*
      have ks : k.val < skipped.val.length := by scalar_tac
      have iv : index.val = skipped.val[k.val].val := by rw [index_post, i1_post]; scalar_tac
      split
      · step*
        obtain ⟨_, back⟩ := x
        simp only at x_post1
        subst x_post1
        step*
        refine ⟨by scalar_tac, by simp [alloc.vec.Vec.set_val_eq, hlen], ?_, by scalar_tac⟩
        intro j hj
        rw [k1_post, skippedBy_take_succ _ _ ks, alloc.vec.Vec.set_val_eq, List.getElem?_set, iv,
          hinv j hj]
        by_cases same : skipped.val[k.val].val = j
        · have jl : j < kp.val.length := by rw [hlen]; exact hj
          simp [same, jl]
        · simp [same]
      · step*
        have outr : kp.val.length ≤ skipped.val[k.val].val := by rw [← iv]; scalar_tac
        refine ⟨by scalar_tac, hlen, ?_, by scalar_tac⟩
        intro j hj
        rw [k1_post, skippedBy_take_succ _ _ ks, hinv j hj]
        have : (skipped.val[k.val].val == j) = false := by
          simp only [beq_eq_false_iff_ne]; omega
        simp [this]
    · simp only [spec_ok]
      have : skipped.val.length ≤ k.val := by scalar_tac
      refine ⟨hlen, fun j hj => ?_⟩
      rw [hinv j hj, List.take_of_length_le this]
  · refine ⟨by simp, rfl, fun j hj => ?_⟩
    simp [skippedBy, hkeep j hj]

/-- The copy loop keeps `owners[i]` exactly when `keep[i]`. -/
private theorem retained_loop1_spec (owners : Slice U64) (keep : alloc.vec.Vec Bool)
    (skipped : List U32) (n : Usize) (hlen : keep.val.length = owners.val.length)
    (hkeep : ∀ j < owners.val.length, keep.val[j]? = some (!skippedBy skipped j)) :
    mach.retained_safepoint_owners_loop1 owners keep (alloc.vec.Vec.with_capacity U64 n) 0#usize
      ⦃ out => out.val = keepUnskipped (skippedBy skipped) owners.val ⦄ := by
  unfold mach.retained_safepoint_owners_loop1
  apply loop.spec_decr_nat (fun (x : alloc.vec.Vec U64 × Usize) => owners.val.length - x.2.val)
    (fun x => x.2.val ≤ owners.val.length ∧ x.1.val = (List.range x.2.val).filterMap
      (fun j => if skippedBy skipped j then none else owners.val[j]?))
  · rintro ⟨o, i⟩ ⟨h1, h3⟩
    simp only at h1 h3
    simp only [mach.retained_safepoint_owners_loop1.body]
    split
    · have hi : i.val < owners.val.length := by scalar_tac
      have hol : o.val.length ≤ i.val := by
        rw [h3]; exact (List.length_filterMap_le _ _).trans (by simp)
      step*
      have hb : b = !skippedBy skipped i.val := by
        have := hkeep i.val hi
        rw [List.getElem?_eq_getElem (by scalar_tac)] at this
        rw [b_post]; simpa using this
      split
      · rename_i hbt
        step*
        have ns : skippedBy skipped i.val = false := by
          cases h : skippedBy skipped i.val <;> simp_all
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [i2_post, keep_range_succ _ _ _ hi, ns, out1_post, h3, x_post]
        simp
      · rename_i hbf
        step*
        have ns : skippedBy skipped i.val = true := by
          cases h : skippedBy skipped i.val <;> simp_all
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [i2_post, keep_range_succ _ _ _ hi, ns, h3]
        simp
    · simp only [spec_ok]
      have : i.val = owners.val.length := by scalar_tac
      rw [h3, this]; rfl
  · exact ⟨by simp, by simp [alloc.vec.Vec.with_capacity]⟩

/-- `retained_safepoint_owners owners skipped` is `owners` without the indices in `skipped`. -/
theorem retained_safepoint_owners_spec' (owners : Slice U64) (skipped : Slice U32) :
    mach.retained_safepoint_owners owners skipped ⦃ out =>
      out.val = keepUnskipped (skippedBy skipped.val) owners.val ⦄ := by
  unfold mach.retained_safepoint_owners
  apply spec_bind (alloc.vec.from_elem_global_spec core.clone.CloneBool true _ (clone_bool true))
  rintro keep ⟨hk1, hk2⟩
  have lk : keep.val.length = owners.val.length := by rw [hk1]; simp [Slice.len]
  apply spec_bind (retained_loop0_spec skipped keep (by
    intro j hj; rw [hk1, List.getElem?_replicate]; simp_all))
  rintro keep1 ⟨h1, h2⟩
  exact retained_loop1_spec owners keep1 skipped.val _ (by omega) (fun j hj => h2 j (by omega))

theorem retained_safepoint_owners_spec {owners : Slice U64} {skipped : Slice U32}
    {out : alloc.vec.Vec U64}
    (run : mach.retained_safepoint_owners owners skipped = ok out) :
    out.val = keepUnskipped (skippedBy skipped.val) owners.val := by
  have h := retained_safepoint_owners_spec' owners skipped
  rw [run, spec_ok] at h
  exact h

/-- A successful `index_mut` was in range. -/
private theorem index_mut_usize_ok {α : Type} {v : alloc.vec.Vec α} {i : Usize} {p : α × (α → alloc.vec.Vec α)}
    (h : alloc.vec.Vec.index_mut_usize v i = ok p) : i.val < v.val.length ∧ p.2 = v.set i := by
  unfold alloc.vec.Vec.index_mut_usize alloc.vec.Vec.index_usize at h
  split at h
  · simp only [bind_tc_fail] at h
    exact absurd h fail_not_ok
  · rename_i x hx
    simp only [bind_tc_ok] at h
    cases Result.ok_injective h
    exact ⟨(List.getElem?_eq_some_iff.mp hx).1, rfl⟩

/-- `omit_safepoints` only succeeds when every skipped index names a safepoint. -/
theorem omit_loop0_in_range {skipped : Slice U32} {remap r1 : alloc.vec.Vec U32}
    (run : mach.omit_safepoints_loop0 skipped remap 0#usize = ok r1) :
    ∀ s ∈ skipped.val, s.val < remap.val.length := by
  unfold mach.omit_safepoints_loop0 at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (r, k) => r.val.length = remap.val.length ∧
      ∀ m (hm : m < k.val) (hs : m < skipped.val.length), skipped.val[m].val < remap.val.length)
    (fun _ => ∀ s ∈ skipped.val, s.val < remap.val.length)
    ?_ ?_ _ _ ?_ run
  · rintro ⟨r, k⟩ ⟨r', k'⟩ ⟨len, inv⟩ step
    unfold mach.omit_safepoints_loop0.body at step
    dsimp only at step
    by_cases inside : k < Slice.len skipped
    · simp only [inside, ite_true] at step
      have ks : k.val < skipped.val.length := by simpa [Slice.len] using inside
      rw [Slice.index_usize, show skipped[k]? = skipped.val[k.val]? from rfl,
        List.getElem?_eq_getElem ks, bind_ok] at step
      obtain ⟨k1, k1Run, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok, alloc.vec.Vec.index_mut_slice_index] at step
      obtain ⟨p, pRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨bound, back⟩ := index_mut_usize_ok pRun
      obtain ⟨_, b⟩ := p
      simp only at back step
      subst back
      have k1val : k1.val = k.val + 1 := by
        obtain ⟨z, hz, hzv⟩ := BeamcProofs.uadd_ok k 1#usize (by have := skipped.property; scalar_tac)
        rw [hz] at k1Run; cases Result.ok_injective k1Run; simpa using hzv
      cases Result.ok_injective step
      have castVal : (UScalar.cast .Usize skipped.val[k.val]).val = skipped.val[k.val].val := by
        scalar_tac
      refine ⟨by rw [alloc.vec.Vec.set_val_eq, List.length_set, len], ?_⟩
      intro m hm hs
      by_cases last : m = k.val
      · subst last; rw [← castVal, ← len]; exact bound
      · exact inv m (by omega) hs
    · simp only [inside, ite_false] at step
      cases Result.ok_injective step
  · rintro ⟨r, k⟩ y ⟨len, inv⟩ step
    unfold mach.omit_safepoints_loop0.body at step
    dsimp only at step
    by_cases inside : k < Slice.len skipped
    · simp only [inside, ite_true] at step
      have ks : k.val < skipped.val.length := by simpa [Slice.len] using inside
      rw [Slice.index_usize, show skipped[k]? = skipped.val[k.val]? from rfl,
        List.getElem?_eq_getElem ks, bind_ok] at step
      obtain ⟨k1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok, alloc.vec.Vec.index_mut_slice_index] at step
      obtain ⟨p, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, b⟩ := p
      try simp only at step
      cases Result.ok_injective step
    · simp only [inside, ite_false] at step
      cases Result.ok_injective step
      have done : skipped.val.length ≤ k.val := by
        have : ¬ k.val < skipped.val.length := by simpa [Slice.len] using inside
        omega
      intro s hs
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hs
      exact inv m (by omega) hm
  · exact ⟨rfl, fun m hm _ => absurd hm (by simp)⟩

private theorem omit_loop0_spec (skipped : Slice U32) (remap : alloc.vec.Vec U32)
    (hs : ∀ s ∈ skipped.val, s.val < remap.val.length)
    (init : ∀ j < remap.val.length, remap.val[j]? ≠ some mach.NO_SAFEPOINT) :
    mach.omit_safepoints_loop0 skipped remap 0#usize ⦃ r =>
      r.val.length = remap.val.length ∧
      ∀ j < remap.val.length,
        (r.val[j]? = some mach.NO_SAFEPOINT ↔ skippedBy skipped.val j = true) ⦄ := by
  unfold mach.omit_safepoints_loop0
  apply loop.spec_decr_nat (fun (x : alloc.vec.Vec U32 × Usize) => skipped.val.length - x.2.val)
    (fun x => x.2.val ≤ skipped.val.length ∧ x.1.val.length = remap.val.length ∧
      ∀ j < remap.val.length, (x.1.val[j]? = some mach.NO_SAFEPOINT ↔
        skippedBy (skipped.val.take x.2.val) j = true))
  · rintro ⟨r, k⟩ ⟨hk, hlen, hinv⟩
    simp only at hk hlen hinv
    simp only [mach.omit_safepoints_loop0.body]
    split
    · have ks : k.val < skipped.val.length := by scalar_tac
      have hin : skipped.val[k.val].val < r.val.length := by
        rw [hlen]; exact hs _ (List.getElem_mem ks)
      step*
      subst index_mut_back_post
      have iv : i1.val = skipped.val[k.val].val := by rw [i1_post, index_post]; scalar_tac
      refine ⟨by scalar_tac, by simp [alloc.vec.Vec.set_val_eq, hlen], ?_, by scalar_tac⟩
      intro j hj
      rw [skip_index1_post, skippedBy_take_succ _ _ ks, alloc.vec.Vec.set_val_eq,
        List.getElem?_set, iv]
      by_cases same : skipped.val[k.val].val = j
      · have jl : j < r.val.length := by rw [hlen]; exact hj
        simp [same, jl]
      · simp only [same, ite_false, hinv j hj]
        simp [same]
    · simp only [spec_ok]
      have : skipped.val.length ≤ k.val := by scalar_tac
      refine ⟨hlen, fun j hj => ?_⟩
      rw [hinv j hj, List.take_of_length_le this]
  · refine ⟨by simp, rfl, fun j hj => ?_⟩
    simpa [skippedBy] using init j hj

private theorem zero_ne_no : (0#u32 : U32) ≠ mach.NO_SAFEPOINT := by
  intro h
  have := congrArg UScalar.val h
  simp [mach.NO_SAFEPOINT] at this
  revert this
  decide

private instance : Inhabited mach.MachSafepoint := ⟨{ line := 0#u32, roots := alloc.vec.Vec.new _ }⟩

private theorem getElem!_of_lt {α : Type} [Inhabited α] (m : List α) (i : Nat) (h : i < m.length) :
    m[i]! = m[i] := by simp [h]

/-- After swapping `ret ≤ idx`, the first `ret + 1` entries are the old first `ret` followed
by the old `idx` entry, and everything past `idx` is unchanged. -/
private theorem swap_take {α : Type} [Inhabited α] (l l' : List α) (ret idx : Nat) (hr : ret ≤ idx)
    (hi : idx < l.length) (hl : l'.length = l.length) (hA : l'[ret]! = l[idx]!)
    (hC : ∀ i, i ≠ ret → i ≠ idx → l'[i]! = l[i]!) :
    l'.take (ret + 1) = l.take ret ++ [l[idx]] ∧
      (∀ j, idx < j → j < l.length → l'[j]? = l[j]?) := by
  constructor
  · apply List.ext_getElem
    · simp [List.length_take, hl] <;> omega
    · intro p h1 h2
      rw [List.getElem_take]
      by_cases hp : p < ret
      · rw [List.getElem_append_left (by simp <;> omega), List.getElem_take]
        have := hC p (by omega) (by omega)
        rwa [getElem!_of_lt _ _ (by omega), getElem!_of_lt _ _ (by omega)] at this
      · have : p = ret := by simp [List.length_take] at h1; omega
        subst this
        rw [List.getElem_append_right (by simp <;> omega)]
        simp only [List.length_take, Nat.min_eq_left (show p ≤ l.length by omega), Nat.sub_self,
          List.getElem_cons_zero]
        rwa [getElem!_of_lt _ _ (by omega), getElem!_of_lt _ _ (by omega)] at hA
  · intro j hj hjl
    have := hC j (by omega) (by omega)
    rw [getElem!_of_lt _ _ (by omega), getElem!_of_lt _ _ (by omega)] at this
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hjl, this]

private theorem omit_loop1_spec (sps : alloc.vec.Vec mach.MachSafepoint) (remap : alloc.vec.Vec U32)
    (skip : Nat → Bool) (rl : remap.val.length = sps.val.length)
    (hr : ∀ j < sps.val.length, (remap.val[j]? = some mach.NO_SAFEPOINT ↔ skip j = true)) :
    mach.omit_safepoints_loop1 sps remap 0#usize 0#usize ⦃ res =>
      res.2.2.val ≤ sps.val.length ∧ res.1.val.length = sps.val.length ∧
      res.1.val.take res.2.2.val = keepUnskipped skip sps.val ⦄ := by
  unfold mach.omit_safepoints_loop1
  apply loop.spec_decr_nat
    (fun (x : alloc.vec.Vec mach.MachSafepoint × alloc.vec.Vec U32 × Usize × Usize) =>
      sps.val.length - x.2.2.1.val)
    (fun x => x.1.val.length = sps.val.length ∧ x.2.1.val.length = sps.val.length ∧
      x.2.2.2.val ≤ x.2.2.1.val ∧ x.2.2.1.val ≤ sps.val.length ∧
      x.1.val.take x.2.2.2.val = (List.range x.2.2.1.val).filterMap
        (fun j => if skip j then none else sps.val[j]?) ∧
      (∀ j, x.2.2.1.val ≤ j → j < sps.val.length → x.1.val[j]? = sps.val[j]?) ∧
      (∀ j, x.2.2.1.val ≤ j → j < sps.val.length →
        (x.2.1.val[j]? = some mach.NO_SAFEPOINT ↔ skip j = true)))
  · rintro ⟨s, r, idx, ret⟩ ⟨h1, h2, h3, h4, hkept, hrest, hmarks⟩
    simp only at h1 h2 h3 h4 hkept hrest hmarks
    simp only [mach.omit_safepoints_loop1.body]
    split
    · have hidx : idx.val < sps.val.length := by scalar_tac
      step*
      have mark := hmarks idx.val (le_refl _) hidx
      rw [List.getElem?_eq_getElem (by omega), ← i1_post, Option.some.injEq] at mark
      have orig : s.val[idx.val]? = sps.val[idx.val]? := hrest idx.val (le_refl _) hidx
      split
      · rename_i keptHere
        have ns : skip idx.val = false := by
          cases h : skip idx.val
          · rfl
          · exfalso; have := mark.mpr h; simp_all
        step*
        obtain ⟨_, back⟩ := x
        simp only at x_post1
        subst x_post1
        have hr1 : ret.val < s.slice.val.length := by change ret.val < s.val.length; omega
        have hi1 : idx.val < s.slice.val.length := by change idx.val < s.val.length; omega
        simp only [lift, alloc.vec.Vec.deref_mut]
        step*
        have hlen' := (‹_ = s.slice.length› : _)
        simp only [Slice.length] at hlen'
        have hidxS : idx.val < s.slice.val.length := hi1
        obtain ⟨tk, rest⟩ := swap_take s.slice.val _ ret.val idx.val h3 hidxS hlen' x_post1 x_post3
        have h1' : s.slice.val.length = sps.val.length := h1
        have orig' : s.slice.val[idx.val]? = sps.val[idx.val]? := orig
        have hkept' : s.slice.val.take ret.val = _ := hkept
        have hrest' : ∀ j, idx.val ≤ j → j < sps.val.length → s.slice.val[j]? = sps.val[j]? := hrest
        refine ⟨?_, ?_, by omega, by omega, ?_, ?_, ?_, by omega⟩
        · show (Slice.val _).length = _
          rw [hlen', h1']
        · rw [alloc.vec.Vec.set_val_eq, List.length_set, h2]
        · show List.take _ (Slice.val _) = _
          rw [x_post, tk, index1_post, keep_range_succ _ _ _ hidx, ns, hkept']
          simp only [Bool.false_eq_true, ite_false, List.append_cancel_left_eq, List.cons.injEq,
            and_true]
          rw [List.getElem?_eq_getElem hidxS, List.getElem?_eq_getElem hidx] at orig'
          exact Option.some.inj orig'
        · intro j hj hjl
          show (Slice.val _)[j]? = _
          rw [rest j (by omega) (by omega)]
          exact hrest' j (by omega) hjl
        · intro j hj hjl
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega)]
          exact hmarks j (by omega) hjl
      · rename_i skippedHere
        have isSkip : skip idx.val = true := by
          apply mark.mp; by_contra hne; exact skippedHere (by simp [bne_iff_ne, hne])
        step*
        refine ⟨h1, h2, by omega, by omega, ?_, ?_, ?_, by omega⟩
        · rw [index1_post, keep_range_succ _ _ _ hidx, isSkip, hkept]; simp
        · intro j hj hjl; exact hrest j (by omega) hjl
        · intro j hj hjl; exact hmarks j (by omega) hjl
    · simp only [spec_ok]
      have : idx.val = sps.val.length := by scalar_tac
      refine ⟨by omega, h1, ?_⟩
      rw [hkept, this]; rfl
  · refine ⟨rfl, rl, by simp, by simp, by simp, fun j _ _ => rfl, fun j _ hj => hr j hj⟩

/-- `omit_safepoints` compacts the safepoint maps to the entries whose index is not skipped,
in order. -/
theorem omit_safepoints_spec {ops ops' : Slice mach.MachOp}
    {sps sps' : alloc.vec.Vec mach.MachSafepoint} {skipped : Slice U32}
    (run : mach.omit_safepoints ops sps skipped = ok (ops', sps')) :
    sps'.val = keepUnskipped (skippedBy skipped.val) sps.val := by
  unfold mach.omit_safepoints at run
  simp only [core.slice.Slice.is_empty, bind_ok] at run
  split at run
  · rename_i empty
    cases Result.ok_injective run
    have nil : skipped.val = [] := by
      simpa [Slice.length] using empty
    rw [nil]
    have : skippedBy [] = fun _ => false := by funext i; rfl
    rw [this, keepUnskipped_none]
  · try dsimp only at run
    obtain ⟨remap, remapRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨remap1, loop0Run, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨res1, loop1Run, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨s1, r2, ret⟩ := res1
    try dsimp only at run
    obtain ⟨sps2, resizeRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨ops1, -, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    have remapSpec := alloc.vec.from_elem_global_spec core.clone.CloneU32 0#u32
      (alloc.vec.Vec.len sps) rfl
    rw [remapRun, spec_ok] at remapSpec
    have rl : remap.val.length = sps.val.length := by rw [remapSpec.1]; simp
    have inR := omit_loop0_in_range loop0Run
    have l0 := omit_loop0_spec skipped remap inR (by
      intro j hj
      rw [remapSpec.1, List.getElem?_replicate]
      split
      · intro h; exact zero_ne_no (Option.some.inj h)
      · simp)
    rw [loop0Run, spec_ok] at l0
    have l1 := omit_loop1_spec sps remap1 (skippedBy skipped.val) (by rw [l0.1, rl])
      (fun j hj => l0.2 j (by omega))
    rw [loop1Run, spec_ok] at l1
    obtain ⟨retLe, s1len, s1take⟩ := l1
    simp only at retLe s1len s1take
    unfold alloc.vec.Vec.resize at resizeRun
    split at resizeRun
    · rename_i lt
      have hle : ret.val ≤ s1.val.length := Nat.le_of_lt lt
      cases Result.ok_injective resizeRun
      rw [alloc.vec.Vec.from_val, List.resize, if_pos (Nat.zero_le _),
        Nat.sub_eq_zero_of_le hle, List.replicate_zero, List.append_nil, s1take]
    · rename_i notLess
      have nl : ¬ ret.val < s1.val.length := notLess
      have hle : ret.val ≤ s1.val.length := by omega
      rw [bind_tc_eq] at resizeRun
      obtain ⟨v, -, resizeRun⟩ := (bind_eq_ok _ _ _).mp resizeRun
      cases Result.ok_injective resizeRun
      rw [alloc.vec.Vec.from_val, List.resize, if_pos (Nat.zero_le _),
        Nat.sub_eq_zero_of_le hle, List.replicate_zero, List.append_nil, s1take]

def keptIndices (skip : Nat → Bool) (n : Nat) : List Nat := (List.range n).filter (fun i => !skip i)

theorem keepUnskipped_eq_indices {α : Type} (skip : Nat → Bool) (l : List α) :
    keepUnskipped skip l = (keptIndices skip l.length).filterMap (fun i => l[i]?) := by
  unfold keepUnskipped keptIndices
  rw [List.filterMap_filter]
  apply List.filterMap_congr
  intro i _
  cases skip i <;> simp


/-- **Owner table and safepoint maps stay aligned.** When the owner table has one entry per
allocated safepoint index, `retained_safepoint_owners` and `omit_safepoints` keep the same
list of indices `K` (the unskipped ones, in order): `out = K.map owners` and
`sps' = K.map sps`. -/
theorem retained_safepoint_owners_aligned {owners : Slice U64} {skipped : Slice U32}
    {out : alloc.vec.Vec U64} {ops ops' : Slice mach.MachOp}
    {sps sps' : alloc.vec.Vec mach.MachSafepoint}
    (lengths : owners.val.length = sps.val.length)
    (retainedRun : mach.retained_safepoint_owners owners skipped = ok out)
    (omitRun : mach.omit_safepoints ops sps skipped = ok (ops', sps')) :
    (∀ i ∈ keptIndices (skippedBy skipped.val) sps.val.length,
        i < sps.val.length ∧ skippedBy skipped.val i = false) ∧
      out.val = (keptIndices (skippedBy skipped.val) sps.val.length).filterMap
        (fun i => owners.val[i]?) ∧
      sps'.val = (keptIndices (skippedBy skipped.val) sps.val.length).filterMap
        (fun i => sps.val[i]?) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have := List.mem_filter.mp hi
    refine ⟨List.mem_range.mp this.1, ?_⟩
    simpa using this.2
  · rw [retained_safepoint_owners_spec retainedRun, keepUnskipped_eq_indices, lengths]
  · rw [omit_safepoints_spec omitRun, keepUnskipped_eq_indices]

end BeamcProofs.Mach
