/-
L1 (stage 101, Route B): **`prims_unaliased`**, the scan `lower_rt` runs before splitting, gives
every `Prim` of `f` distinct destinations, none of them an operand.
-/
import BeamcProofs.Ssa.VerifyCommon
import BeamcCore.LowerRt.StackMap

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Unaliased

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok loop_ind)

/-- The scan of `args` against destination `j`. -/
theorem args_loop {dsts args : alloc.vec.Vec ssa.ValId} {j : Std.Usize} {ok0 y : Bool}
    (h : lower_rt.prim_unaliased_loop0_loop0 dsts args ok0 j 0#usize = ok y) :
    y = true → ok0 = true ∧ ∀ a ∈ args.val, some a ≠ dsts.val[j.val]? := by
  unfold lower_rt.prim_unaliased_loop0_loop0 at h
  refine loop_ind _ (fun (z : Bool × Std.Usize) => args.val.length - z.2.val)
    (fun z => z.2.val ≤ args.val.length ∧
      (z.1 = true → ok0 = true ∧ ∀ i' < z.2.val, args.val[i']? ≠ dsts.val[j.val]?))
    (fun y => y = true → ok0 = true ∧ ∀ a ∈ args.val, some a ≠ dsts.val[j.val]?) ?_ _ _
    ⟨by simp, fun e => ⟨e, fun i' hi' => by simp at hi'⟩⟩ h
  rintro ⟨o, i⟩ ⟨hi, ho⟩
  simp only at hi ho
  constructor
  · intro y hy
    simp only [lower_rt.prim_unaliased_loop0_loop0.body] at hy
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hge
      simp at hy; subst hy
      intro e
      obtain ⟨e0, all⟩ := ho e
      refine ⟨e0, fun a ha => ?_⟩
      obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem ha
      have := all i' (by
        have : ¬ i.val < args.val.length := by simpa [alloc.vec.Vec.len] using hge
        omega)
      rw [List.getElem?_eq_getElem hi'] at this
      exact this
  · intro x' hx'
    simp only [lower_rt.prim_unaliased_loop0_loop0.body] at hx'
    split at hx'
    · rename_i hlt
      rw [bind_eq_ok] at hx'; obtain ⟨va, hva, hx'⟩ := hx'
      obtain ⟨hil, rfl⟩ := vidx_ok _ _ _ hva
      rw [bind_eq_ok] at hx'; obtain ⟨vd, hvd, hx'⟩ := hx'
      obtain ⟨hjl, rfl⟩ := vidx_ok _ _ _ hvd
      rw [bind_eq_ok] at hx'; obtain ⟨o2, ho2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨i2, hi2, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hi2v := add1_ok _ _ hi2
      refine ⟨⟨by simp only; omega, fun e => ?_⟩, by simp only; omega⟩
      simp only at e ⊢
      split at ho2
      · cases Result.ok_injective ho2; cases e
      · rename_i ne
        cases Result.ok_injective ho2
        obtain ⟨e0, all⟩ := ho e
        refine ⟨e0, fun i' hi' => ?_⟩
        rw [hi2v] at hi'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with lt | rfl
        · exact all i' lt
        · rw [List.getElem?_eq_getElem hil, List.getElem?_eq_getElem hjl]
          intro eq
          exact ne (Option.some.inj eq)
    · simp at hx'

/-- The scan of the earlier destinations against destination `j`. -/
theorem dsts_loop {dsts : alloc.vec.Vec ssa.ValId} {j : Std.Usize} {ok0 y : Bool}
    (h : lower_rt.prim_unaliased_loop0_loop1 dsts ok0 j 0#usize = ok y) :
    y = true → ok0 = true ∧ ∀ k < j.val, dsts.val[k]? ≠ dsts.val[j.val]? := by
  unfold lower_rt.prim_unaliased_loop0_loop1 at h
  refine loop_ind _ (fun (z : Bool × Std.Usize) => j.val - z.2.val)
    (fun z => z.2.val ≤ j.val ∧
      (z.1 = true → ok0 = true ∧ ∀ k < z.2.val, dsts.val[k]? ≠ dsts.val[j.val]?))
    (fun y => y = true → ok0 = true ∧ ∀ k < j.val, dsts.val[k]? ≠ dsts.val[j.val]?) ?_ _ _
    ⟨by simp, fun e => ⟨e, fun k hk => by simp at hk⟩⟩ h
  rintro ⟨o, k⟩ ⟨hk, ho⟩
  simp only at hk ho
  constructor
  · intro y hy
    simp only [lower_rt.prim_unaliased_loop0_loop1.body] at hy
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hge
      simp at hy; subst hy
      intro e
      obtain ⟨e0, all⟩ := ho e
      have : k.val = j.val := by
        have : ¬ k.val < j.val := by simpa using hge
        omega
      exact ⟨e0, fun k' hk' => all k' (by omega)⟩
  · intro x' hx'
    simp only [lower_rt.prim_unaliased_loop0_loop1.body] at hx'
    split at hx'
    · rename_i hlt
      rw [bind_eq_ok] at hx'; obtain ⟨va, hva, hx'⟩ := hx'
      obtain ⟨hkl, rfl⟩ := vidx_ok _ _ _ hva
      rw [bind_eq_ok] at hx'; obtain ⟨vd, hvd, hx'⟩ := hx'
      obtain ⟨hjl, rfl⟩ := vidx_ok _ _ _ hvd
      rw [bind_eq_ok] at hx'; obtain ⟨o2, ho2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k2, hk2, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hk2v := add1_ok _ _ hk2
      have hlt' : k.val < j.val := by simpa using hlt
      refine ⟨⟨by simp only; omega, fun e => ?_⟩, by simp only; omega⟩
      simp only at e ⊢
      split at ho2
      · cases Result.ok_injective ho2; cases e
      · rename_i ne
        cases Result.ok_injective ho2
        obtain ⟨e0, all⟩ := ho e
        refine ⟨e0, fun k' hk' => ?_⟩
        rw [hk2v] at hk'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with lt | rfl
        · exact all k' lt
        · rw [List.getElem?_eq_getElem hkl, List.getElem?_eq_getElem hjl]
          intro eq
          exact ne (Option.some.inj eq)
    · simp at hx'

/-- The scan of a `Prim`. -/
theorem prim_loop {dsts args : alloc.vec.Vec ssa.ValId} {y : Bool}
    (h : lower_rt.prim_unaliased_loop0 dsts args true 0#usize = ok y) (hy : y = true) :
    ∀ j < dsts.val.length, (∀ a ∈ args.val, some a ≠ dsts.val[j]?) ∧
      ∀ k < j, dsts.val[k]? ≠ dsts.val[j]? := by
  unfold lower_rt.prim_unaliased_loop0 at h
  refine loop_ind _ (fun (z : Bool × Std.Usize) => dsts.val.length - z.2.val)
    (fun z => z.2.val ≤ dsts.val.length ∧
      (z.1 = true → ∀ j < z.2.val, (∀ a ∈ args.val, some a ≠ dsts.val[j]?) ∧
        ∀ k < j, dsts.val[k]? ≠ dsts.val[j]?))
    (fun y => y = true → ∀ j < dsts.val.length, (∀ a ∈ args.val, some a ≠ dsts.val[j]?) ∧
      ∀ k < j, dsts.val[k]? ≠ dsts.val[j]?) ?_ _ _
    ⟨by simp, fun _ j hj => by simp at hj⟩ h hy
  rintro ⟨o, j⟩ ⟨hj, ho⟩
  simp only at hj ho
  constructor
  · intro y hy
    simp only [lower_rt.prim_unaliased_loop0.body] at hy
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hge
      simp at hy; subst hy
      intro e j' hj'
      have : ¬ j.val < dsts.val.length := by simpa [alloc.vec.Vec.len] using hge
      exact ho e j' (by omega)
  · intro x' hx'
    simp only [lower_rt.prim_unaliased_loop0.body] at hx'
    split at hx'
    · rename_i hlt
      rw [bind_eq_ok] at hx'; obtain ⟨o2, ho2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨o3, ho3, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨j2, hj2, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hj2v := add1_ok _ _ hj2
      have hlt' : j.val < dsts.val.length := by simpa [alloc.vec.Vec.len] using hlt
      refine ⟨⟨by simp only; omega, fun e => ?_⟩, by simp only; omega⟩
      simp only at e ⊢
      obtain ⟨e2, dd⟩ := dsts_loop ho3 e
      obtain ⟨e1, aa⟩ := args_loop ho2 e2
      intro j' hj'
      rw [hj2v] at hj'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with lt | rfl
      · exact ho e1 j' lt
      · exact ⟨aa, dd⟩
    · simp at hx'

/-- **A scanned `Prim`'s destinations are distinct and none is an operand.** -/
theorem prim_unaliased_spec {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp}
    {fail : Option ssa.BlockId}
    (h : lower_rt.prim_unaliased (.Prim dsts op args fail) = ok true) :
    dsts.val.Nodup ∧ ∀ v ∈ args.val, v ∉ dsts.val := by
  simp only [lower_rt.prim_unaliased] at h
  have all := prim_loop h rfl
  refine ⟨List.nodup_iff_eq_of_getElem_eq.mpr fun i j hi hj eq => ?_, fun v hv hd => ?_⟩
  · rcases Nat.lt_trichotomy i j with lt | rfl | gt
    · exact absurd (by rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, eq])
        ((all j hj).2 i lt)
    · rfl
    · exact absurd (by rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, eq])
        (Ne.symm ((all i hi).2 j gt))
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    exact (all j hj).1 _ hv (List.getElem?_eq_getElem hj).symm

/-- The scan of one block. -/
theorem block_loop {blocks : alloc.vec.Vec ssa.SsaBlock} {b : Std.Usize} {ok0 y : Bool}
    (h : lower_rt.prims_unaliased_loop0_loop0 blocks ok0 b 0#usize = ok y) :
    y = true → ok0 = true ∧ ∀ blk, blocks.val[b.val]? = some blk → ∀ i ∈ blk.instrs.val,
      lower_rt.prim_unaliased i = ok true := by
  unfold lower_rt.prims_unaliased_loop0_loop0 at h
  refine loop_ind _ (fun (z : Bool × Std.Usize) =>
      (blocks.val[b.val]?.map (·.instrs.val.length)).getD 0 - z.2.val)
    (fun z => (z.1 = true → ok0 = true ∧ ∀ blk, blocks.val[b.val]? = some blk →
      z.2.val ≤ blk.instrs.val.length ∧ ∀ k < z.2.val, ∀ i, blk.instrs.val[k]? = some i →
        lower_rt.prim_unaliased i = ok true))
    (fun y => y = true → ok0 = true ∧ ∀ blk, blocks.val[b.val]? = some blk → ∀ i ∈ blk.instrs.val,
      lower_rt.prim_unaliased i = ok true) ?_ _ _
    (fun e => ⟨e, fun blk _ => ⟨by simp, fun k hk => by simp at hk⟩⟩) h
  rintro ⟨o, k⟩ ho
  simp only at ho
  constructor
  · intro y hy
    simp only [lower_rt.prims_unaliased_loop0_loop0.body] at hy
    rw [bind_eq_ok] at hy; obtain ⟨sb, hsb, hy⟩ := hy
    obtain ⟨hbl, rfl⟩ := vidx_ok _ _ _ hsb
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hge
      simp at hy; subst hy
      intro e
      obtain ⟨e0, all⟩ := ho e
      refine ⟨e0, fun blk hblk i hi => ?_⟩
      rw [List.getElem?_eq_getElem hbl] at hblk
      cases Option.some.inj hblk
      obtain ⟨_, ak⟩ := all _ (List.getElem?_eq_getElem hbl)
      obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hi
      have : ¬ k.val < (blocks.val[b.val]'hbl).instrs.val.length := by
        simpa [alloc.vec.Vec.len] using hge
      exact ak k' (by omega) _ (List.getElem?_eq_getElem hk')
  · intro x' hx'
    simp only [lower_rt.prims_unaliased_loop0_loop0.body] at hx'
    rw [bind_eq_ok] at hx'; obtain ⟨sb, hsb, hx'⟩ := hx'
    obtain ⟨hbl, rfl⟩ := vidx_ok _ _ _ hsb
    split at hx'
    · rename_i hlt
      have hlt' : k.val < (blocks.val[b.val]'hbl).instrs.val.length := by
        simpa [alloc.vec.Vec.len] using hlt
      rw [bind_eq_ok] at hx'; obtain ⟨si, hsi, hx'⟩ := hx'
      obtain ⟨hil, rfl⟩ := vidx_ok _ _ _ hsi
      rw [bind_eq_ok] at hx'; obtain ⟨b1, hb1, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨o2, ho2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k2, hk2, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hk2v := add1_ok _ _ hk2
      refine ⟨fun e => ?_, ?_⟩
      · simp only at e ⊢
        split at ho2
        · rename_i t
          cases Result.ok_injective ho2
          obtain ⟨e0, all⟩ := ho e
          refine ⟨e0, fun blk hblk => ?_⟩
          rw [List.getElem?_eq_getElem hbl] at hblk
          cases Option.some.inj hblk
          obtain ⟨_, ak⟩ := all _ (List.getElem?_eq_getElem hbl)
          refine ⟨by omega, fun k' hk' i hi => ?_⟩
          rw [hk2v] at hk'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with lt | rfl
          · exact ak k' lt i hi
          · rw [List.getElem?_eq_getElem hil] at hi
            cases Option.some.inj hi
            rw [hb1, t]
        · cases Result.ok_injective ho2; cases e
      · simp only [List.getElem?_eq_getElem hbl, Option.map_some, Option.getD_some]
        omega
    · simp at hx'

/-- **The scan of a function.** -/
theorem prims_unaliased_spec {f : ssa.SsaFunction} (h : lower_rt.prims_unaliased f = ok true) :
    ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk → ∀ i ∈ blk.instrs.val,
      lower_rt.prim_unaliased i = ok true := by
  unfold lower_rt.prims_unaliased lower_rt.prims_unaliased_loop0 at h
  have := loop_ind _ (fun (z : Bool × Std.Usize) => f.blocks.val.length - z.2.val)
    (fun z => z.2.val ≤ f.blocks.val.length ∧ (z.1 = true → ∀ b < z.2.val, ∀ blk,
      f.blocks.val[b]? = some blk → ∀ i ∈ blk.instrs.val, lower_rt.prim_unaliased i = ok true))
    (fun y => y = true → ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
      ∀ i ∈ blk.instrs.val, lower_rt.prim_unaliased i = ok true) ?_ _ _
    ⟨by simp, fun _ b hb => by simp at hb⟩ h rfl
  · exact this
  rintro ⟨o, b⟩ ⟨hb, ho⟩
  simp only at hb ho
  constructor
  · intro y hy
    simp only [lower_rt.prims_unaliased_loop0.body] at hy
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hge
      simp at hy; subst hy
      intro e b' blk hblk
      have : ¬ b.val < f.blocks.val.length := by simpa [alloc.vec.Vec.len] using hge
      have hb' : b' < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
      exact ho e b' (by omega) blk hblk
  · intro x' hx'
    simp only [lower_rt.prims_unaliased_loop0.body] at hx'
    split at hx'
    · rename_i hlt
      rw [bind_eq_ok] at hx'; obtain ⟨o2, ho2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨b2, hb2, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hb2v := add1_ok _ _ hb2
      have hlt' : b.val < f.blocks.val.length := by simpa [alloc.vec.Vec.len] using hlt
      refine ⟨⟨by simp only; omega, fun e => ?_⟩, by simp only; omega⟩
      simp only at e ⊢
      obtain ⟨e1, here⟩ := block_loop ho2 e
      intro b' hb' blk hblk
      rw [hb2v] at hb'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with lt | rfl
      · exact ho e1 b' lt blk hblk
      · exact here blk hblk
    · simp at hx'

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Unaliased
