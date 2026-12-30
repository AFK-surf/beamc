import BeamcCore.Orch.Funs
import BeamcProofs.Opt.EscapeLoop

/-!
# `opt::util::sort_u64` permutes its input

The heapsort `check_linked_keys_unique` sorts its keys with (`closure_rows.rs`) only swaps elements,
so its result is a permutation of the keys. That is all the check needs: it then tests that neighbours
strictly increase itself, so nothing here says the result is sorted.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top.SortU64

open BeamcCore.Orch
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (loop_success)

private theorem sidx_lt {α} {s : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize s i = ok x) :
    i.val < s.val.length := by
  unfold Slice.index_usize at h
  by_contra c
  have : s[i]? = none := by
    show s.val[i.val]? = none
    exact List.getElem?_eq_none (by omega)
  rw [this] at h
  simp at h

private theorem sub_val {a b c : Std.Usize} (h : a - b = ok c) : c.val + b.val = a.val := by
  have := UScalar.sub_equiv a b
  rw [h] at this; simp at this; omega

/-- A swap inside the slice permutes it. -/
theorem swap_perm {v w : Slice Std.U64} {i j : Std.Usize} (hi : i.val < v.val.length)
    (hj : j.val < v.val.length) (h : core.slice.Slice.swap v i j = ok w) : w.val.Perm v.val := by
  have spec := core.slice.Slice.swap_spec v i j hi hj
  rw [h] at spec
  obtain ⟨len, atI, atJ, others⟩ := (WP.spec_ok w).mp spec
  change w.val.length = v.val.length at len
  have e : w.val = (v.val.set i.val v.val[j.val]).set j.val v.val[i.val] := by
    apply List.ext_getElem (by simp [len])
    intro k hk hk'
    have hkv : k < v.val.length := by omega
    by_cases kj : k = j.val
    · subst kj
      rw [List.getElem_set_self]
      simpa only [getElem!_pos w.val j.val hk, getElem!_pos v.val i.val hi] using atJ
    · rw [List.getElem_set_ne (Ne.symm kj)]
      by_cases ki : k = i.val
      · subst ki
        rw [List.getElem_set_self]
        simpa only [getElem!_pos w.val i.val hk, getElem!_pos v.val j.val hj] using atI
      · rw [List.getElem_set_ne (Ne.symm ki)]
        simpa only [getElem!_pos w.val k hk, getElem!_pos v.val k hkv] using others k ki kj
  rw [e]
  exact List.set_set_perm hi hj

theorem sift_down_perm {v w : Slice Std.U64} {start stop : Std.Usize}
    (h : opt.util.sift_down v start stop = ok w) : w.val.Perm v.val := by
  unfold opt.util.sift_down opt.util.sift_down_loop at h
  refine loop_success
    (fun (x : Slice Std.U64 × Std.Usize × Bool) => opt.util.sift_down_loop.body stop x.1 x.2.1 x.2.2)
    (fun x => x.1.val.Perm v.val) (fun y => y.val.Perm v.val) ?_ ?_ (v, start, false) w
    (List.Perm.refl _) h
  · rintro ⟨u, root, dn⟩ ⟨u', root', dn'⟩ I step
    dsimp only at I step ⊢
    unfold opt.util.sift_down_loop.body at step
    split at step
    · have e := Result.ok_injective step; simp at e
    obtain ⟨i, -, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨child, -, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      rw [← e.1]; exact I
    obtain ⟨i1, h1, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨i2, h2, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨sw, hsw, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨sw1, hsw1, step⟩ := (bind_eq_ok _ _ _).mp step
    have rootIn := sidx_lt h1
    have swIn : sw.val < u.val.length := by
      split at hsw
      · cases Result.ok_injective hsw; exact sidx_lt h2
      · cases Result.ok_injective hsw; exact rootIn
    have sw1In : sw1.val < u.val.length := by
      split at hsw1
      · obtain ⟨i4, -, hsw1⟩ := (bind_eq_ok _ _ _).mp hsw1
        obtain ⟨i5, h5, hsw1⟩ := (bind_eq_ok _ _ _).mp hsw1
        split at hsw1
        · cases Result.ok_injective hsw1; exact sidx_lt h5
        · cases Result.ok_injective hsw1; exact swIn
      · cases Result.ok_injective hsw1; exact swIn
    split at step
    · have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      rw [← e.1]; exact I
    obtain ⟨u1, hu1, step⟩ := (bind_eq_ok _ _ _).mp step
    have e := Result.ok_injective step
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    rw [← e.1]
    exact (swap_perm rootIn sw1In hu1).trans I
  · rintro ⟨u, root, dn⟩ y I step
    dsimp only at I step ⊢
    unfold opt.util.sift_down_loop.body at step
    split at step
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      rw [← e]; exact I
    exfalso
    obtain ⟨i, -, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨child, -, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · have e := Result.ok_injective step; simp at e
    obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨sw, -, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨sw1, -, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · have e := Result.ok_injective step; simp at e
    obtain ⟨u1, -, step⟩ := (bind_eq_ok _ _ _).mp step
    have e := Result.ok_injective step
    simp at e

theorem sort_u64_loop0_perm {v w : Slice Std.U64} {n start : Std.Usize}
    (h : opt.util.sort_u64_loop0 v n start = ok w) : w.val.Perm v.val := by
  unfold opt.util.sort_u64_loop0 at h
  refine loop_success
    (fun (x : Slice Std.U64 × Std.Usize) => opt.util.sort_u64_loop0.body n x.1 x.2)
    (fun x => x.1.val.Perm v.val) (fun y => y.val.Perm v.val) ?_ ?_ (v, start) w (List.Perm.refl _) h
  · rintro ⟨u, s⟩ ⟨u', s'⟩ I step
    dsimp only at I step ⊢
    unfold opt.util.sort_u64_loop0.body at step
    split at step
    · obtain ⟨s1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨u1, hu1, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      rw [← e.1]
      exact (sift_down_perm hu1).trans I
    · have e := Result.ok_injective step; simp at e
  · rintro ⟨u, s⟩ y I step
    dsimp only at I step ⊢
    unfold opt.util.sort_u64_loop0.body at step
    split at step
    · obtain ⟨s1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨u1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step; simp at e
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      rw [← e]; exact I

theorem sort_u64_loop1_perm {v w : Slice Std.U64} {n : Std.Usize} (hn : n.val ≤ v.val.length)
    (h : opt.util.sort_u64_loop1 v n = ok w) : w.val.Perm v.val := by
  unfold opt.util.sort_u64_loop1 at h
  refine loop_success
    (fun (x : Slice Std.U64 × Std.Usize) => opt.util.sort_u64_loop1.body x.1 x.2)
    (fun x => x.1.val.Perm v.val ∧ x.2.val ≤ v.val.length) (fun y => y.val.Perm v.val) ?_ ?_ (v, n) w
    ⟨List.Perm.refl _, hn⟩ h
  · rintro ⟨u, s⟩ ⟨u', s'⟩ ⟨I, le⟩ step
    dsimp only at I le step ⊢
    unfold opt.util.sort_u64_loop1.body at step
    split at step
    · rename_i gt
      have gt' : 1 < s.val := gt
      obtain ⟨s1, hs1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨u1, hu1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨u2, hu2, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      have s1v : s1.val + 1 = s.val := sub_val hs1
      have len := I.length_eq
      rw [← e.1, ← e.2]
      refine ⟨(sift_down_perm hu2).trans ((swap_perm ?_ ?_ hu1).trans I), by omega⟩
      · show 0 < u.val.length
        omega
      · omega
    · have e := Result.ok_injective step; simp at e
  · rintro ⟨u, s⟩ y ⟨I, -⟩ step
    dsimp only at I step ⊢
    unfold opt.util.sort_u64_loop1.body at step
    split at step
    · obtain ⟨s1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨u1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨u2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step; simp at e
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      rw [← e]; exact I

/-- **`sort_u64` permutes its input.** -/
theorem sort_u64_perm {v w : Slice Std.U64} (h : opt.util.sort_u64 v = ok w) : w.val.Perm v.val := by
  unfold opt.util.sort_u64 at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; exact List.Perm.refl _
  obtain ⟨start, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have p1 := sort_u64_loop0_perm h1
  have hn : (Slice.len v).val ≤ v1.val.length := by
    rw [p1.length_eq]; simp [Slice.len]
  exact (sort_u64_loop1_perm hn h).trans p1

end BeamcProofs.Top.SortU64
