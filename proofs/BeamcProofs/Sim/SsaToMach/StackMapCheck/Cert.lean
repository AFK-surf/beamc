/-
Shape of an accepted liveness certificate (`cert_shape_ok`): every block's list
`vals[start[b] .. start[b + 1]]` is strictly ascending, hence duplicate-free.
-/
import BeamcProofs.Sim.SsaToMach.StackMapCheck.Live

namespace BeamcProofs.Sim.SsaToMach.StackMapCheck

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok add1_ok)
open BeamcProofs.Opt.Escape (loop_success)

/-- Consecutive entries of `vals[lo .. hi]` are strictly ascending. -/
def Ascending (vals : List ssa.ValId) (lo hi : Nat) : Prop :=
  ∀ i (h : i < vals.length) j (hj : j < vals.length), j + 1 = i → lo < i → i < hi →
    vals[j].val < vals[i].val

theorem ascending_in_range_spec {vals : Slice ssa.ValId} {lo hi nv : Usize}
    (run : lower_rt.stackmap_check.ascending_in_range vals lo hi nv = ok true) :
    Ascending vals.val lo.val hi.val := by
  unfold lower_rt.stackmap_check.ascending_in_range lower_rt.stackmap_check.ascending_in_range_loop at run
  refine loop_success _
    (fun (p : Bool × Usize) => lo.val ≤ p.2.val ∧
      (p.1 = true → Ascending vals.val lo.val p.2.val))
    (fun r => r = true → Ascending vals.val lo.val hi.val)
    ?_ ?_ _ _ ⟨le_refl _, fun _ i h j hj e a b => by dsimp only at b; omega⟩ run rfl
  · rintro ⟨flag, i⟩ ⟨flag', i'⟩ ⟨low, inv⟩ step
    dsimp only at low inv ⊢
    simp only [lower_rt.stackmap_check.ascending_in_range_loop.body, lift, bind_ok] at step
    split at step
    · obtain ⟨x, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨insideX, rfl⟩ := sidx_ok _ _ _ read
      obtain ⟨ok2, flag2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨ok3, flag3, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, add, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := ControlFlow.cont.inj (Result.ok_injective step)
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have iVal := add1_ok _ _ add
      refine ⟨by omega, fun good => ?_⟩
      have ok2T : ok2 = true ∧ (∀ j (hj : j < vals.val.length), j + 1 = i.val → lo.val < i.val →
          vals.val[j].val < vals.val[i.val].val) := by
        split at flag3
        · rename_i pos
          obtain ⟨i3, sub, flag3⟩ := (bind_eq_ok _ _ _).mp flag3
          have subVal := usub_ok sub
          obtain ⟨prev, readPrev, flag3⟩ := (bind_eq_ok _ _ _).mp flag3
          obtain ⟨insidePrev, rfl⟩ := sidx_ok _ _ _ readPrev
          split at flag3
          · cases Result.ok_injective flag3; cases good
          · rename_i lt
            cases Result.ok_injective flag3
            refine ⟨good, fun j hj e _ => ?_⟩
            have one : (1#usize).val = 1 := rfl
            obtain rfl : j = i3.val := by omega
            scalar_tac
        · rename_i notPos
          cases Result.ok_injective flag3
          exact ⟨good, fun j hj e h => absurd h (by scalar_tac)⟩
      obtain ⟨ok2T, order⟩ := ok2T
      subst ok2T
      have flagT : flag = true := by
        split at flag2
        · cases Result.ok_injective flag2
        · exact Result.ok_injective flag2
      intro j h j' hj' e a b
      by_cases old : j < i.val
      · exact inv flagT j h j' hj' e a old
      · obtain rfl : j = i.val := by omega
        exact order j' hj' e a
    · simp at step
  · rintro ⟨flag, i⟩ r ⟨low, inv⟩ step
    dsimp only at low inv ⊢
    simp only [lower_rt.stackmap_check.ascending_in_range_loop.body, lift, bind_ok] at step
    split at step
    · exfalso
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · rename_i outside
      cases Result.ok_injective step
      intro good j h j' hj' e a b
      exact inv good j h j' hj' e a (by scalar_tac)

/-- A consecutively ascending window has duplicate-free ids. -/
theorem ascending_nodup {vals : List ssa.ValId} {lo hi : Nat} (asc : Ascending vals lo hi)
    (le : lo ≤ hi) (fits : hi ≤ vals.length) :
    ((vals.slice lo hi).map (·.val)).Nodup := by
  have pair : ∀ i j (hi' : i < vals.length) (hj : j < vals.length), lo ≤ i → i < j → j < hi →
      vals[i].val < vals[j].val := by
    intro i j hi' hj a lt b
    have le' : i + 1 ≤ j := lt
    induction j, le' using Nat.le_induction with
    | base => exact asc (i + 1) hj i hi' rfl (by omega) b
    | succ j le ih =>
      have s1 := ih (by omega) (by omega) (by omega)
      exact lt_trans s1 (asc (j + 1) hj j (by omega) rfl (by omega) b)
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi' hj lt
  simp only [List.length_map, List.slice, List.length_take, List.length_drop] at hi' hj
  simp only [List.getElem_map, List.slice, List.getElem_take, List.getElem_drop]
  exact Nat.ne_of_lt (pair _ _ (by omega) (by omega) (by omega) (by omega) (by omega))

theorem cert_shape_ok_spec {lv : lower_rt.Liveness} {nb nv : Usize}
    (run : lower_rt.stackmap_check.cert_shape_ok lv nb nv = ok true) :
    lv.start.val.length = nb.val + 1 ∧
    ∀ b b' (h0 : b < lv.start.val.length) (h : b' < lv.start.val.length), b' = b + 1 → b < nb.val →
      lv.start.val[b].val ≤ lv.start.val[b'].val ∧
      lv.start.val[b'].val ≤ lv.vals.val.length ∧
      Ascending lv.vals.val lv.start.val[b].val lv.start.val[b'].val := by
  unfold lower_rt.stackmap_check.cert_shape_ok at run
  obtain ⟨n1, add, run⟩ := (bind_eq_ok _ _ _).mp run
  have n1Val := add1_ok _ _ add
  split at run
  · cases Result.ok_injective run
  rename_i lenEq
  have len : lv.start.val.length = nb.val + 1 := by
    have : lv.start.val.length = n1.val := by simpa using lenEq
    omega
  refine ⟨len, ?_⟩
  obtain ⟨s0, read0, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · cases Result.ok_injective run
  obtain ⟨sn, readN, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  split at run
  · cases Result.ok_injective run
  unfold lower_rt.stackmap_check.cert_shape_ok_loop at run
  refine loop_success _
    (fun (p : Bool × Usize) => p.2.val ≤ nb.val ∧ (p.1 = true → ∀ b b' (h0 : b < lv.start.val.length) (h : b' < lv.start.val.length),
      b' = b + 1 → b < p.2.val → lv.start.val[b].val ≤ lv.start.val[b'].val ∧
        lv.start.val[b'].val ≤ lv.vals.val.length ∧
        Ascending lv.vals.val lv.start.val[b].val lv.start.val[b'].val))
    (fun r => r = true → ∀ b b' (h0 : b < lv.start.val.length) (h : b' < lv.start.val.length), b' = b + 1 → b < nb.val →
      lv.start.val[b].val ≤ lv.start.val[b'].val ∧
        lv.start.val[b'].val ≤ lv.vals.val.length ∧
        Ascending lv.vals.val lv.start.val[b].val lv.start.val[b'].val)
    ?_ ?_ _ _ ⟨Nat.zero_le _, fun _ b b' h0 h e lt => by simp at lt⟩ run rfl
  · rintro ⟨flag, b⟩ ⟨flag', b'⟩ ⟨bound, inv⟩ step
    dsimp only at bound inv ⊢
    simp only [lower_rt.stackmap_check.cert_shape_ok_loop.body, lift, bind_ok] at step
    split at step
    · rename_i inside
      have bLt : b.val < nb.val := by scalar_tac
      obtain ⟨x, readLo, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨insideLo, rfl⟩ := vidx_ok _ _ _ readLo
      obtain ⟨b1, add, step⟩ := (bind_eq_ok _ _ _).mp step
      have bVal := add1_ok _ _ add
      obtain ⟨y, readHi, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨insideHi, rfl⟩ := vidx_ok _ _ _ readHi
      obtain ⟨ok2, flag2, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := ControlFlow.cont.inj (Result.ok_injective step)
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨by omega, fun good => ?_⟩
      have cLo := BeamcProofs.Ssa.cast_usize lv.start.val[b.val]
      have cHi := BeamcProofs.Ssa.cast_usize lv.start.val[b1.val]
      have here : lv.start.val[b.val].val ≤ lv.start.val[b1.val].val ∧
          lv.start.val[b1.val].val ≤ lv.vals.val.length ∧
          Ascending lv.vals.val lv.start.val[b.val].val lv.start.val[b1.val].val ∧ flag = true := by
        split at flag2
        · cases Result.ok_injective flag2; cases good
        rename_i notGt
        split at flag2
        · cases Result.ok_injective flag2; cases good
        rename_i notBig
        obtain ⟨asc, ascRun, flag2⟩ := (bind_eq_ok _ _ _).mp flag2
        split at flag2
        · rename_i ascT
          subst ascT
          cases Result.ok_injective flag2
          have a := ascending_in_range_spec ascRun
          rw [cLo, cHi] at a
          refine ⟨by scalar_tac, by scalar_tac, by simpa using a, good⟩
        · cases Result.ok_injective flag2; cases good
      obtain ⟨h1, h2, h3, flagT⟩ := here
      intro c c' hc0 hc e lt
      by_cases old : c < b.val
      · exact inv flagT c c' hc0 hc e old
      · obtain rfl : c = b.val := by omega
        obtain rfl : c' = b1.val := by omega
        exact ⟨h1, h2, h3⟩
    · simp at step
  · rintro ⟨flag, b⟩ r ⟨bound, inv⟩ step
    dsimp only at bound inv ⊢
    simp only [lower_rt.stackmap_check.cert_shape_ok_loop.body, lift, bind_ok] at step
    split at step
    · exfalso
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · rename_i outside
      cases Result.ok_injective step
      intro good c c' hc0 hc e lt
      exact inv good c c' hc0 hc e (by scalar_tac)

/-- `Liveness::live_in` returns the block's window of `vals`. -/
theorem live_in_spec {lv : lower_rt.Liveness} {b : Usize} {s : Slice ssa.ValId}
    (run : lower_rt.Liveness.live_in lv b = ok s) :
    ∃ b1 : Usize, b1.val = b.val + 1 ∧
    ∃ (h0 : b.val < lv.start.val.length) (h1 : b1.val < lv.start.val.length),
      s.val = lv.vals.val.slice lv.start.val[b.val].val lv.start.val[b1.val].val := by
  unfold lower_rt.Liveness.live_in at run
  obtain ⟨x, readLo, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨insideLo, rfl⟩ := vidx_ok _ _ _ readLo
  simp only [lift, bind_ok] at run
  obtain ⟨b1, add, run⟩ := (bind_eq_ok _ _ _).mp run
  have bVal := add1_ok _ _ add
  obtain ⟨y, readHi, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨insideHi, rfl⟩ := vidx_ok _ _ _ readHi
  try simp only [lift, bind_ok] at run
  change core.slice.index.SliceIndexRangeUsizeSlice.index _ _ = ok s at run
  have bounds := run
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index at bounds
  split at bounds
  · rename_i hb
    have spec := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec _ _ hb.1 hb.2
    rw [run] at spec
    have val := ((WP.spec_ok s).mp spec).1
    refine ⟨b1, bVal, insideLo, insideHi, ?_⟩
    rw [val]
    simp only [BeamcProofs.Ssa.cast_usize]
    rfl
  · simp at bounds

theorem cert_nodup {lv : lower_rt.Liveness} {nb nv : Usize} {b : Usize} {s : Slice ssa.ValId}
    (shape : lower_rt.stackmap_check.cert_shape_ok lv nb nv = ok true) (hb : b.val < nb.val)
    (run : lower_rt.Liveness.live_in lv b = ok s) : (s.val.map (·.val)).Nodup := by
  obtain ⟨len, blocks⟩ := cert_shape_ok_spec shape
  obtain ⟨b1, b1Val, h0, h1, eq⟩ := live_in_spec run
  obtain ⟨le, fits, asc⟩ := blocks b.val b1.val h0 h1 b1Val hb
  rw [eq]
  exact ascending_nodup asc le fits

end BeamcProofs.Sim.SsaToMach.StackMapCheck
