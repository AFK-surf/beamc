import BeamcProofs.CertCheck.SmfStepSound
import BeamcProofs.CertCheck.SmfSound
import BeamcProofs.SsaSym.SrcWalk
import BeamcProofs.SsaSym.Extracted
import BeamcProofs.SsaSym.Arena
import BeamcProofs.RouteB.Checker.JustifiesSound
import BeamcProofs.CertCheck.BranchFactsOf
import BeamcProofs.SsaSym.RawFlow

-- ===== SmfLoopSpecs.lean =====
/-!
# Generic specifications for the `read_uses`, `write_defs`, `gather_args`, and `write_params` loops
inside `advance_smf_after_branch_loop0`.

All even loops (`loop0`, `loop2`, ..., `loop56`) share the exact body of `loop0.body`;
all odd loops (`loop1`, `loop3`, ..., `loop57`) share the exact body of `loop1.body`.
Because Lean unfolds identical definitions by `rfl`, one spec covers all 58 instruction loops
plus `loop58` (`gather_args`) and `loop59` (`write_params`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfLoopSpecs

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa (ValId)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.CertCheck.SmfAt (env_get_spec)

private theorem add1_usize {i j : Std.Usize} (h : i + 1#usize = ok j) : j.val = i.val + 1 := by
  have e := UScalar.add_equiv i 1#usize
  rw [h] at e
  simpa using e.2.1

/-- Specification of `read_uses` (`advance_smf_after_branch_loop0_loop0`, and by `rfl` all even loops). -/
theorem read_uses_spec
    {v : alloc.vec.Vec Std.U32} {uses : alloc.vec.Vec ValId}
    {args args' : alloc.vec.Vec Std.U32} {missing : Bool} {ui : Std.Usize}
    (hlen0 : args.val.length = ui.val)
    (h0 : ∀ (j : Nat) (w : Std.U32), args.val[j]? = some w →
      w ≠ ssa_sym.sym.NONE ∧
      ∃ (u : ValId), uses.val[j]? = some u ∧ v.val[u.val]? = some w)
    (h : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop0 v uses args missing ui =
      ok (args', false)) :
    args'.val.length = uses.val.length ∧
    ∀ (j : Nat) (w : Std.U32), args'.val[j]? = some w →
      w ≠ ssa_sym.sym.NONE ∧
      ∃ (u : ValId), uses.val[j]? = some u ∧ v.val[u.val]? = some w := by
  unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × Bool × Std.Usize) =>
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop0.body v uses x.1 x.2.1 x.2.2)
    (fun x => x.2.1 = false →
      x.1.val.length = x.2.2.val ∧
      ∀ (j : Nat) (w : Std.U32), x.1.val[j]? = some w →
        w ≠ ssa_sym.sym.NONE ∧
        ∃ (u : ValId), uses.val[j]? = some u ∧ v.val[u.val]? = some w)
    (fun r => r.2 = false →
      r.1.val.length = uses.val.length ∧
      ∀ (j : Nat) (w : Std.U32), r.1.val[j]? = some w →
        w ≠ ssa_sym.sym.NONE ∧
        ∃ (u : ValId), uses.val[j]? = some u ∧ v.val[u.val]? = some w)
    ?_ ?_ (args, missing, ui) (args', false) (fun _ => ⟨hlen0, h0⟩) h rfl
  · rintro ⟨a1, m1, i1⟩ ⟨a2, m2, i2⟩ hinv step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop0.body at step
    dsimp only at hinv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨hlt, step⟩ | ⟨_, step⟩
    · cases hm : m1
      · rw [hm, if_neg Bool.false_ne_true] at step
        obtain ⟨hl1, hf1⟩ := hinv hm
        rw [bind_eq_ok] at step; obtain ⟨vi, hvi, step⟩ := step
        obtain ⟨hvi_lt, hvi_eq⟩ := vidx_ok _ _ _ hvi
        rw [bind_eq_ok] at step; obtain ⟨u, hu, step⟩ := step
        have hu_val : u.val = vi.val := by
          have := Result.ok_injective hu
          rw [← this]
          exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize vi
        rw [bind_eq_ok] at step; obtain ⟨w1, hw1, step⟩ := step
        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨hne, step⟩
        · have hr := ControlFlow.cont.inj (Result.ok_injective step)
          obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr
          intro hcf; cases hcf
        · rw [bind_eq_ok] at step; obtain ⟨a1', ha1', step⟩ := step
          rw [bind_eq_ok] at step; obtain ⟨i1', hi1', step⟩ := step
          have hr := ControlFlow.cont.inj (Result.ok_injective step)
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hr
          have ha_eq : a1'.val = a1.val ++ [w1] :=
            BeamcProofs.CertCheck.WalkRecord.push_val ha1'
          have hi_eq := add1_usize hi1'
          intro _
          refine ⟨by rw [ha_eq, List.length_append, List.length_singleton, hl1, hi_eq], fun j w hj => ?_⟩
          rw [ha_eq] at hj
          by_cases hltj : j < a1.val.length
          · rw [List.getElem?_append_left hltj] at hj
            exact hf1 j w hj
          · have hjeq : j = a1.val.length := by
              have hlen_j := (List.getElem?_eq_some_iff.mp hj).1
              rw [List.length_append, List.length_singleton] at hlen_j
              omega
            subst hjeq
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
            subst hj
            have hne' : w1 ≠ ssa_sym.sym.NONE := by simpa using hne
            have hget := env_get_spec hw1
            rcases hget with ⟨_, hvw⟩ | ⟨_, hwn⟩
            · refine ⟨hne', vi, ?_, ?_⟩
              · rw [hl1, List.getElem?_eq_getElem hvi_lt, ← hvi_eq]
              · simpa [hu_val] using hvw
            · exact absurd hwn hne'
      · rw [hm, if_pos rfl] at step; nomatch Result.ok_injective step
    · nomatch Result.ok_injective step
  · rintro ⟨a1, m1, i1⟩ r hinv step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop0.body at step
    dsimp only at hinv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨hge, step⟩
    · cases hm : m1
      · rw [hm, if_neg Bool.false_ne_true] at step
        rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
        rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
        rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
        · nomatch Result.ok_injective step
        · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
          rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
          nomatch Result.ok_injective step
      · rw [hm, if_pos rfl] at step
        have hr := ControlFlow.done.inj (Result.ok_injective step)
        subst hr
        intro hcf; cases hcf
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr
      intro hmf
      obtain ⟨hl1, hf1⟩ := hinv hmf
      have hlen_le : uses.val.length ≤ i1.val := by simpa [alloc.vec.Vec.len] using hge
      have hle_a : uses.val.length ≤ a1.val.length := by omega
      -- Since every index < a1.val.length is in bounds of uses, a1.val.length ≤ uses.val.length.
      have hle_u : a1.val.length ≤ uses.val.length := by
        by_contra hgt
        have hlt : uses.val.length < a1.val.length := by omega
        obtain ⟨_, u, hu, _⟩ := hf1 uses.val.length a1.val[uses.val.length] (List.getElem?_eq_getElem hlt)
        have := (List.getElem?_eq_some_iff.mp hu).1
        omega
      exact ⟨Nat.le_antisymm hle_u hle_a, hf1⟩

private theorem bind_ok_2 {α β γ} {x : Result (α × β)}
    {f : α → β → Result γ} {r : γ}
    (h : (do let (a, b) ← x; f a b) = ok r) :
    ∃ a b, x = ok (a, b) ∧ f a b = ok r := by
  rw [bind_eq_ok] at h; obtain ⟨⟨a, b⟩, hx, h⟩ := h; exact ⟨a, b, hx, h⟩

/-- Specification of `write_defs` (`advance_smf_after_branch_loop0_loop1`, and by `rfl` all odd loops). -/
theorem write_defs_spec
    {v v' : alloc.vec.Vec Std.U32} {defs : alloc.vec.Vec (ValId × Std.U32)} {di : Std.Usize}
    (h : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1 v defs di = ok v') :
    v'.val.length = v.val.length ∧
    ∀ (u : Nat) (w : Std.U32), v'.val[u]? = some w →
      v.val[u]? = some w ∨ ∃ (d : ValId), (d, w) ∈ defs.val ∧ d.val = u := by
  unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1.body defs x.1 x.2)
    (fun x => x.1.val.length = v.val.length ∧
      ∀ (u : Nat) (w : Std.U32), x.1.val[u]? = some w →
        v.val[u]? = some w ∨ ∃ (d : ValId), (d, w) ∈ defs.val ∧ d.val = u)
    (fun r => r.val.length = v.val.length ∧
      ∀ (u : Nat) (w : Std.U32), r.val[u]? = some w →
        v.val[u]? = some w ∨ ∃ (d : ValId), (d, w) ∈ defs.val ∧ d.val = u)
    ?_ ?_ (v, di) v' ⟨rfl, fun _ _ hu => .inl hu⟩ h
  · rintro ⟨v1, i1⟩ ⟨v2, i2⟩ ⟨hlen1, hinv1⟩ step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1.body at step
    dsimp only at hlen1 hinv1 step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · obtain ⟨d, node, hd_idx, step⟩ := bind_ok_2 step
      obtain ⟨hd_lt, hd_eq⟩ := vidx_ok _ _ _ hd_idx
      rw [bind_eq_ok] at step; obtain ⟨i1u, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨v1', hv1', step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨i2', -, step⟩ := step
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
      rw [ite_eq_iff] at hv1'; rcases hv1' with ⟨_, hv1'⟩ | ⟨_, hv1'⟩
      · rw [bind_eq_ok] at hv1'; obtain ⟨i3u, hi3u, hv1'⟩ := hv1'
        have hi3u_val : i3u.val = d.val := by
          have := Result.ok_injective hi3u
          rw [← this]
          exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize d
        rw [bind_eq_ok] at hv1'; obtain ⟨⟨_, back⟩, hmut, hv1'⟩ := hv1'
        have hback := Result.ok_injective hv1'
        subst hback
        have hset : (back node).val = v1.val.set i3u.val node :=
          (BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hmut).2.2 node
        have hlt3 : i3u.val < v1.val.length :=
          (BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hmut).1
        refine ⟨by rw [hset, List.length_set, hlen1], fun u w hu => ?_⟩
        rw [hset] at hu
        by_cases heq : i3u.val = u
        · rw [heq, List.getElem?_set_self (by omega)] at hu
          have hnw : node = w := Option.some.inj hu
          subst hnw
          refine .inr ⟨d, ?_, by omega⟩
          rw [hd_eq]; exact List.getElem_mem hd_lt
        · rw [List.getElem?_set_ne heq] at hu
          exact hinv1 u w hu
      · have := Result.ok_injective hv1'; subst this
        exact ⟨hlen1, hinv1⟩
    · nomatch Result.ok_injective step
  · rintro ⟨v1, i1⟩ r hinv step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1.body at step
    dsimp only at hinv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · obtain ⟨_, _, -, step⟩ := bind_ok_2 step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr; exact hinv

/-- Specification of `gather_args` (`advance_smf_after_branch_loop0_loop58`). -/
theorem gather_args_spec
    {v : alloc.vec.Vec Std.U32} {args : alloc.vec.Vec ValId}
    {vals vals' : alloc.vec.Vec Std.U32} {ai : Std.Usize}
    (hlen0 : vals.val.length = ai.val)
    (hle0 : ai.val ≤ args.val.length)
    (h0 : ∀ (j : Nat) (w : Std.U32), vals.val[j]? = some w → w ≠ ssa_sym.sym.NONE →
      ∃ (u : ValId), args.val[j]? = some u ∧ v.val[u.val]? = some w)
    (h : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop58 v args vals ai = ok vals') :
    vals'.val.length = args.val.length ∧
    ∀ (j : Nat) (w : Std.U32), vals'.val[j]? = some w → w ≠ ssa_sym.sym.NONE →
      ∃ (u : ValId), args.val[j]? = some u ∧ v.val[u.val]? = some w := by
  unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop58 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop58.body v args x.1 x.2)
    (fun x => x.1.val.length = x.2.val ∧ x.2.val ≤ args.val.length ∧
      ∀ (j : Nat) (w : Std.U32), x.1.val[j]? = some w → w ≠ ssa_sym.sym.NONE →
        ∃ (u : ValId), args.val[j]? = some u ∧ v.val[u.val]? = some w)
    (fun r => r.val.length = args.val.length ∧
      ∀ (j : Nat) (w : Std.U32), r.val[j]? = some w → w ≠ ssa_sym.sym.NONE →
        ∃ (u : ValId), args.val[j]? = some u ∧ v.val[u.val]? = some w)
    ?_ ?_ (vals, ai) vals' ⟨hlen0, hle0, h0⟩ h
  · rintro ⟨a1, i1⟩ ⟨a2, i2⟩ ⟨hl1, hle1, hf1⟩ step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop58.body at step
    dsimp only at hl1 hle1 hf1 step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨hlt, step⟩ | ⟨_, step⟩
    · rw [bind_eq_ok] at step; obtain ⟨vi, hvi, step⟩ := step
      obtain ⟨hvi_lt, hvi_eq⟩ := vidx_ok _ _ _ hvi
      rw [bind_eq_ok] at step; obtain ⟨u, hu, step⟩ := step
      have hu_val : u.val = vi.val := by
        have := Result.ok_injective hu
        rw [← this]
        exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize vi
      rw [bind_eq_ok] at step; obtain ⟨w1, hw1, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨a1', ha1', step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨i1', hi1', step⟩ := step
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
      have ha_eq : a1'.val = a1.val ++ [w1] :=
        BeamcProofs.CertCheck.WalkRecord.push_val ha1'
      have hi_eq := add1_usize hi1'
      have hlt_a : i1.val < args.val.length := by simpa [alloc.vec.Vec.len] using hlt
      refine ⟨by rw [ha_eq, List.length_append, List.length_singleton, hl1, hi_eq], by omega, fun j w hj hne => ?_⟩
      rw [ha_eq] at hj
      by_cases hltj : j < a1.val.length
      · rw [List.getElem?_append_left hltj] at hj
        exact hf1 j w hj hne
      · have hjeq : j = a1.val.length := by
          have hlen_j := (List.getElem?_eq_some_iff.mp hj).1
          rw [List.length_append, List.length_singleton] at hlen_j
          omega
        subst hjeq
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        rcases env_get_spec hw1 with ⟨_, hvw⟩ | ⟨_, hwn⟩
        · exact ⟨vi, by rw [hl1, List.getElem?_eq_getElem hvi_lt, ← hvi_eq], by simpa [hu_val] using hvw⟩
        · exact absurd hwn hne
    · nomatch Result.ok_injective step
  · rintro ⟨a1, i1⟩ r ⟨hl1, hle1, hf1⟩ step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop58.body at step
    dsimp only at hl1 hle1 hf1 step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨hge, step⟩
    · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr
      have hlen_le : args.val.length ≤ i1.val := by simpa [alloc.vec.Vec.len] using hge
      refine ⟨by omega, hf1⟩

/-- Specification of `write_params` (`advance_smf_after_branch_loop0_loop59`). -/
theorem write_params_spec
    {v v' : alloc.vec.Vec Std.U32} {prm : alloc.vec.Vec ValId}
    {vals : alloc.vec.Vec Std.U32} {pi : Std.Usize}
    (h : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59 v prm vals pi = ok v') :
    v'.val.length = v.val.length ∧
    ∀ (u : Nat) (w : Std.U32), v'.val[u]? = some w →
      v.val[u]? = some w ∨
      ∃ (k : Nat) (d : ValId), prm.val[k]? = some d ∧ d.val = u ∧ vals.val[k]? = some w := by
  unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59.body prm vals x.1 x.2)
    (fun x => x.1.val.length = v.val.length ∧
      ∀ (u : Nat) (w : Std.U32), x.1.val[u]? = some w →
        v.val[u]? = some w ∨
        ∃ (k : Nat) (d : ValId), prm.val[k]? = some d ∧ d.val = u ∧ vals.val[k]? = some w)
    (fun r => r.val.length = v.val.length ∧
      ∀ (u : Nat) (w : Std.U32), r.val[u]? = some w →
        v.val[u]? = some w ∨
        ∃ (k : Nat) (d : ValId), prm.val[k]? = some d ∧ d.val = u ∧ vals.val[k]? = some w)
    ?_ ?_ (v, pi) v' ⟨rfl, fun _ _ hu => .inl hu⟩ h
  · rintro ⟨v1, i1⟩ ⟨v2, i2⟩ ⟨hlen1, hinv1⟩ step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59.body at step
    dsimp only at hlen1 hinv1 step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [bind_eq_ok] at step; obtain ⟨vi, hvi, step⟩ := step
      obtain ⟨hvi_lt, hvi_eq⟩ := vidx_ok _ _ _ hvi
      rw [bind_eq_ok] at step; obtain ⟨i1u, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨v1', hv1', step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨i2', -, step⟩ := step
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
      rw [ite_eq_iff] at hv1'; rcases hv1' with ⟨_, hv1'⟩ | ⟨_, hv1'⟩
      · rw [bind_eq_ok] at hv1'; obtain ⟨w0, hw0, hv1'⟩ := hv1'
        obtain ⟨hw0_lt, hw0_eq⟩ := vidx_ok _ _ _ hw0
        rw [bind_eq_ok] at hv1'; obtain ⟨i4u, hi4u, hv1'⟩ := hv1'
        have hi4u_val : i4u.val = vi.val := by
          have := Result.ok_injective hi4u
          rw [← this]
          exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize vi
        rw [bind_eq_ok] at hv1'; obtain ⟨⟨_, back⟩, hmut, hv1'⟩ := hv1'
        have hback := Result.ok_injective hv1'
        subst hback
        have hset : (back w0).val = v1.val.set i4u.val w0 :=
          (BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hmut).2.2 w0
        have hlt4 : i4u.val < v1.val.length :=
          (BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hmut).1
        refine ⟨by rw [hset, List.length_set, hlen1], fun u w hu => ?_⟩
        rw [hset] at hu
        by_cases heq : i4u.val = u
        · rw [heq, List.getElem?_set_self (by omega)] at hu
          have hnw : w0 = w := Option.some.inj hu
          subst hnw
          refine .inr ⟨i1.val, vi, ?_, by omega, ?_⟩
          · rw [List.getElem?_eq_getElem hvi_lt, ← hvi_eq]
          · rw [List.getElem?_eq_getElem hw0_lt, ← hw0_eq]
        · rw [List.getElem?_set_ne heq] at hu
          exact hinv1 u w hu
      · have := Result.ok_injective hv1'; subst this
        exact ⟨hlen1, hinv1⟩
    · nomatch Result.ok_injective step
  · rintro ⟨v1, i1⟩ r hinv step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59.body at step
    dsimp only at hinv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr; exact hinv

end BeamcProofs.CertCheck.SmfLoopSpecs
-- ===== SmfExecSound.lean =====
/-!
# Concrete source execution invariant (`SmfExecAt`) for `advance_smf_after_branch`

Bridges `SmfLoopSpecs` (`read_uses`, `write_defs`, `gather_args`, `write_params`),
`SmfEnvSound` (`EnvInArena`, `nodeOrig_of_prefix`), and `SmfStepSound` (`RegsAgreeSmf`)
so that `SmfCur` tracks a concrete `SafeFrom` source state `(σ, blk, idx)`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfExecSound

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa (SsaFunction SsaBlock ValId)
open BeamcProofs.Spec
open BeamcProofs.Spec.FullMachine (State RegFile)
open BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot slot_injective blockPc)
open BeamcProofs.Top (SafeFrom)
open BeamcProofs.CertCheck.SmfCurSound (nodeOrig)
open BeamcProofs.CertCheck.SmfEnvSound (EnvInArena nodeOrig_of_prefix)
open BeamcProofs.CertCheck.SmfStepSound (RegsAgreeSmf)
open BeamcProofs.CertCheck.SmfLoopSpecs (write_defs_spec write_params_spec)
open BeamcProofs.Ssa (bind_eq_ok)

private theorem bind_ok_2 {α β γ} {x : Result (α × β)}
    {f : α → β → Result γ} {r : γ}
    (h : (do let (a, b) ← x; f a b) = ok r) :
    ∃ a b, x = ok (a, b) ∧ f a b = ok r := by
  rw [bind_eq_ok] at h; obtain ⟨⟨a, b⟩, hx, h⟩ := h; exact ⟨a, b, hx, h⟩

/-- `RegsAgreeSmf` is stable under arena prefix growth whenever `EnvInArena` holds. -/
theorem RegsAgreeSmf.mono_prefix
    {entry : List ValId} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ev : Std.U32 → Option FullVal} {sm : certcheck_mach.path_check.SmfCur}
    {regs : RegFile}
    (hpre : ar.nodes.val <+: ar'.nodes.val)
    (hin : EnvInArena ar sm)
    (hagree : RegsAgreeSmf entry ar ev sm.env.val regs) :
    RegsAgreeSmf entry ar' ev sm.env.val regs := by
  intro u w hw hne v hv
  have hwne : w ≠ ssa_sym.sym.NONE := fun heq => by
    subst heq; simp [nodeOrig] at hne
  have hlt := hin u.val w hw hwne
  rw [nodeOrig_of_prefix hpre hlt] at hne hv
  exact hagree u w hw hne v hv

/-- Clearing any entry to `NONE` (as `maybe_advance_smf_loop` does) preserves `RegsAgreeSmf`. -/
theorem RegsAgreeSmf.clear_entry
    {entry : List ValId} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ev : Std.U32 → Option FullVal} {env env' : List Std.U32}
    {regs : RegFile}
    (hsub : ∀ (u : Nat) (w : Std.U32), env'[u]? = some w → w ≠ ssa_sym.sym.NONE → env[u]? = some w)
    (hagree : RegsAgreeSmf entry ar ev env regs) :
    RegsAgreeSmf entry ar ev env' regs := by
  intro u w hw hne v hv
  have hwne : w ≠ ssa_sym.sym.NONE := fun heq => by
    subst heq; simp [nodeOrig] at hne
  exact hagree u w (hsub u.val w hw hwne) hne v hv

/-- Writing a single pure definition `(dst, node)` into `env` preserves `RegsAgreeSmf`
when `regs` is updated at `slot entry dst` with `val` matching `ev (nodeOrig ar node)`. -/
theorem RegsAgreeSmf.write_single_def
    {entry : List ValId} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ev : Std.U32 → Option FullVal}
    {env env' : alloc.vec.Vec Std.U32} {defs : alloc.vec.Vec (ValId × Std.U32)}
    {di : Std.Usize} {dst : ValId} {node : Std.U32} {regs : RegFile} {val : FullVal}
    (hdefs : defs.val = [(dst, node)])
    (hloop : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1 env defs di = ok env')
    (hagree : RegsAgreeSmf entry ar ev env.val regs)
    (hnew : ∀ w, env'.val[dst.val]? = some w → w = node)
    (hval : nodeOrig ar node ≠ ssa_sym.sym.NONE →
      ∀ v, ev (nodeOrig ar node) = some v → v = val)
    (hslot : ∀ u, slot entry u = slot entry dst → u = dst) :
    RegsAgreeSmf entry ar ev env'.val (regs.write (slot entry dst) val) := by
  have ⟨_, hspec⟩ := write_defs_spec hloop
  intro u w hw hne v hv
  by_cases hud : u = dst
  · subst hud
    have hwn := hnew w hw
    subst hwn
    simp [RegFile.write]
    exact (hval hne v hv).symm
  · rcases hspec u.val w hw with hold | ⟨d, hmem, hdu⟩
    · have hsne : slot entry dst ≠ slot entry u := fun heq => hud (hslot u heq.symm)
      simp [RegFile.write, hsne]
      exact hagree u w hold hne v hv
    · rw [hdefs, List.mem_singleton] at hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem
      exact absurd (UScalar.eq_of_val_eq hdu.symm) hud

/-- Concrete source execution invariant carried across `advance_smf_after_branch`. -/
structure SmfExecAt {World : Type} (runtime : Runtime World) (p : Program) (m : Nat)
    (f : SsaFunction) (base : Nat) (entry : List ValId)
    (pc : BeamcCore.Opt.opt_verify.cut.PathCert)
    (ev : Std.U32 → Option FullVal)
    (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (sm : certcheck_mach.path_check.SmfCur) : Prop where
  envIn : EnvInArena ar sm
  atDone : sm.done = false →
    ∃ (blk : Std.U32) (b : SsaBlock) (σ : State World),
      pc.f_blocks.val[sm.bi.val]? = some blk ∧
      f.blocks.val[blk.val]? = some b ∧
      σ.currentModule = m ∧
      σ.frame.point.pc = blockPc f base blk.val + sm.idx.val ∧
      SafeFrom (FullSsa.step runtime p) σ ∧
      RegsAgreeSmf entry ar ev sm.env.val σ.frame.regs

/-- Setting `done := true` always preserves `SmfExecAt`. -/
theorem SmfExecAt.done_true {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {ev : Std.U32 → Option FullVal}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {sm : certcheck_mach.path_check.SmfCur}
    (h : SmfExecAt runtime p m f base entry pc ev ar sm) :
    SmfExecAt runtime p m f base entry pc ev ar { sm with done := true } where
  envIn := h.envIn
  atDone hd := by cases hd

/-- Growing the arena by prefix preserves `SmfExecAt`. -/
theorem SmfExecAt.mono_prefix {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {ev : Std.U32 → Option FullVal}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {sm : certcheck_mach.path_check.SmfCur}
    (hpre : ar.nodes.val <+: ar'.nodes.val)
    (h : SmfExecAt runtime p m f base entry pc ev ar sm) :
    SmfExecAt runtime p m f base entry pc ev ar' sm where
  envIn := h.envIn.mono hpre
  atDone hd := by
    obtain ⟨blk, b, σ, h1, h2, h3, h4, h5, h6⟩ := h.atDone hd
    exact ⟨blk, b, σ, h1, h2, h3, h4, h5, RegsAgreeSmf.mono_prefix hpre h.envIn h6⟩

/-- `smf_cur_init` establishes `SmfExecAt` when the cut block entry state `σ0` satisfies `SafeFrom`
and agrees with `ev` on all values in `entry`. -/
theorem smf_cur_init_execAt {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {ev : Std.U32 → Option FullVal}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState}
    {start_blk : Std.Usize}
    {smf : certcheck_mach.path_check.SmfCur}
    {σ0 : State World}
    (hterms : ∀ w ∈ st.terms.val, w.val < ar.nodes.val.length)
    (hinit : certcheck_mach.path_check.smf_cur_init ar f st start_blk pc = ok smf)
    (hat : smf.done = false →
      ∃ (blk : Std.U32) (b : SsaBlock),
        pc.f_blocks.val[smf.bi.val]? = some blk ∧
        f.blocks.val[blk.val]? = some b ∧
        σ0.currentModule = m ∧
        σ0.frame.point.pc = blockPc f base blk.val + smf.idx.val ∧
        SafeFrom (FullSsa.step runtime p) σ0 ∧
        (∀ (u : Std.U32) v, ev u = some v → σ0.frame.regs (slot entry u) = some v)) :
    SmfExecAt runtime p m f base entry pc ev ar smf where
  envIn := BeamcProofs.CertCheck.SmfEnvSound.smf_cur_init_envInArena hterms hinit
  atDone hd := by
    obtain ⟨blk, b, h1, h2, h3, h4, h5, hregs⟩ := hat hd
    refine ⟨blk, b, σ0, h1, h2, h3, h4, h5, ?_⟩
    intro u w hw hne v hv
    have hwne : w ≠ ssa_sym.sym.NONE := fun heq => by
      subst heq; simp [nodeOrig] at hne
    obtain ⟨_, ov, hnd, hovu⟩ := BeamcProofs.CertCheck.SmfAt.smf_cur_init_spec hinit u.val w hw hwne
    have hno : nodeOrig ar w = ov := by
      unfold nodeOrig; simp [hwne, hnd]
    rw [hno] at hv
    have hov_eq : ov = u := UScalar.eq_of_val_eq hovu
    subst hov_eq
    exact hregs ov v hv

/-- `maybe_advance_smf_loop` preserves `SmfExecAt` back in the original arena `ar`
(it only clears entries `>= ar.nodes.len` back to `NONE`). -/
theorem maybe_advance_smf_loop_preserves_execAt
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {ev : Std.U32 → Option FullVal}
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {smf1 : certcheck_mach.path_check.SmfCur}
    {n bi idx dec : Std.Usize} {dn : Bool} {env' : alloc.vec.Vec Std.U32}
    (hpre : ar.nodes.val <+: ar1.nodes.val)
    (hn : n.val = ar.nodes.val.length)
    (h1 : SmfExecAt runtime p m f base entry pc ev ar1 smf1)
    (hlp : certcheck_mach.path_check.maybe_advance_smf_loop smf1 n 0#usize = ok (bi, idx, dec, dn, env')) :
    SmfExecAt runtime p m f base entry pc ev ar { bi := bi, idx := idx, dec := dec, done := dn, env := env' } := by
  obtain ⟨rfl, rfl, rfl, rfl, hspec⟩ := BeamcProofs.CertCheck.SmfAt.maybe_advance_smf_loop_spec hlp
  refine ⟨fun u w hw hwne => by rw [← hn]; exact (hspec u w hw hwne).2, fun hd => ?_⟩
  obtain ⟨blk, b, σ, hb1, hb2, hm, hpc, hsafe, hagree⟩ := h1.atDone hd
  refine ⟨blk, b, σ, hb1, hb2, hm, hpc, hsafe, ?_⟩
  intro u w hw hne v hv
  have hwne : w ≠ ssa_sym.sym.NONE := fun heq => by
    subst heq; simp [nodeOrig] at hne
  obtain ⟨hmem, hlt⟩ := hspec u.val w hw hwne
  rw [hn] at hlt
  have hno := nodeOrig_of_prefix hpre hlt
  rw [← hno] at hne hv
  exact hagree u w hmem hne v hv

/-- `write_params` (`loop59`) after `gather_args` (`loop58`) preserves `RegsAgreeSmf`
when the concrete `Jump` step updates each parameter slot `slot entry prm[k]` to `regs (slot entry args[k])`
and leaves non-parameter slots unchanged. -/
theorem RegsAgreeSmf.write_params
    {entry : List ValId} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ev : Std.U32 → Option FullVal}
    {env env' : alloc.vec.Vec Std.U32}
    {args prm : alloc.vec.Vec ValId}
    {vals : alloc.vec.Vec Std.U32}
    {regs regs' : RegFile}
    (hgather : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop58 env args (alloc.vec.Vec.new Std.U32) 0#usize =
      ok vals)
    (hwrite : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59 env prm vals 0#usize =
      ok env')
    (hagree : RegsAgreeSmf entry ar ev env.val regs)
    (hother : ∀ (u : Std.U32), (∀ (k : Nat) (d : ValId), prm.val[k]? = some d → d ≠ u) →
      regs' (slot entry u) = regs (slot entry u))
    (hparam : ∀ (k : Nat) (d a : ValId) (w : Std.U32),
      prm.val[k]? = some d → args.val[k]? = some a →
      env'.val[d.val]? = some w → vals.val[k]? = some w →
      env.val[a.val]? = some w →
      regs' (slot entry d) = regs (slot entry a))
    (hwrite_hit : ∀ (k : Nat) (d : ValId) (w : Std.U32),
      prm.val[k]? = some d → env'.val[d.val]? = some w → vals.val[k]? = some w) :
    RegsAgreeSmf entry ar ev env'.val regs' := by
  have ⟨_, hgs⟩ := BeamcProofs.CertCheck.SmfLoopSpecs.gather_args_spec rfl (Nat.zero_le _)
    (fun _ _ hj _ => by simp [alloc.vec.Vec.new] at hj) hgather
  have ⟨_, hws⟩ := write_params_spec hwrite
  intro u w hw hne v hv
  have hwne : w ≠ ssa_sym.sym.NONE := fun heq => by
    subst heq; simp [nodeOrig] at hne
  by_cases hp : ∀ (k : Nat) (d : ValId), prm.val[k]? = some d → d ≠ u
  · rcases hws u.val w hw with hold | ⟨k, d, hd, hdu, _⟩
    · rw [hother u hp]
      exact hagree u w hold hne v hv
    · exact absurd (UScalar.eq_of_val_eq hdu) (hp k d hd)
  · push_neg at hp
    obtain ⟨k, d, hd, hdeq⟩ := hp
    subst hdeq
    have hval := hwrite_hit k d w hd hw
    obtain ⟨a, ha, henva⟩ := hgs k w hval hwne
    rw [hparam k d a w hd ha hw hval henva]
    exact hagree a w henva hne v hv

/-- When `defs = [(dst, node)]` and `dst < env.len`, `write_defs` (`loop1`) sets `env'[dst] = node`. -/
theorem write_single_def_hit
    {env env' : alloc.vec.Vec Std.U32} {defs : alloc.vec.Vec (ValId × Std.U32)}
    {dst : ValId} {node : Std.U32}
    (hdefs : defs.val = [(dst, node)])
    (hlt : dst.val < env.val.length)
    (hloop : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1 env defs 0#usize = ok env') :
    ∀ w, env'.val[dst.val]? = some w → w = node := by
  unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1 at hloop
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1.body defs x.1 x.2)
    (fun x => x.1.val.length = env.val.length ∧
      (x.2.val ≥ 1 → ∀ w, x.1.val[dst.val]? = some w → w = node))
    (fun r => ∀ w, r.val[dst.val]? = some w → w = node)
    ?_ ?_ (env, 0#usize) env' ⟨rfl, fun h => by simp at h⟩ hloop
  · rintro ⟨v1, i1⟩ ⟨v2, i2⟩ ⟨hlen1, hinv1⟩ step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1.body at step
    dsimp only at hlen1 hinv1 step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨hilt, step⟩ | ⟨_, step⟩
    · have hi0 : i1.val = 0 := by
        have hlen_d : defs.val.length = 1 := by rw [hdefs]; rfl
        have : i1.val < defs.val.length := by simpa [alloc.vec.Vec.len] using hilt
        omega
      obtain ⟨d, nd, hd_idx, step⟩ := bind_ok_2 step
      have hd_ok := BeamcProofs.Ssa.vidx_ok _ _ _ hd_idx
      have hdeq : d = dst ∧ nd = node := by
        have := hd_ok.2
        simp [hi0, hdefs] at this
        exact this
      obtain ⟨hd_eq, hnd_eq⟩ := hdeq
      subst hd_eq hnd_eq
      rw [bind_eq_ok] at step; obtain ⟨i1u, hi1u, step⟩ := step
      have hi1u_val : i1u.val = d.val := by
        have := Result.ok_injective hi1u
        rw [← this]
        exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize d
      rw [bind_eq_ok] at step; obtain ⟨v1', hv1', step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨i2', hi2', step⟩ := step
      have hi2_val : i2'.val = i1.val + 1 := by
        have e := UScalar.add_equiv i1 1#usize
        rw [hi2'] at e; simp at e; exact e.2.1
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
      rw [ite_eq_iff] at hv1'; rcases hv1' with ⟨_, hv1'⟩ | ⟨hge, hv1'⟩
      · rw [bind_eq_ok] at hv1'; obtain ⟨i3u, hi3u, hv1'⟩ := hv1'
        have hi3u_val : i3u.val = d.val := by
          have := Result.ok_injective hi3u
          rw [← this]
          exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize d
        rw [bind_eq_ok] at hv1'; obtain ⟨⟨_, back⟩, hmut, hv1'⟩ := hv1'
        have hback := Result.ok_injective hv1'
        subst hback
        have hset : (back nd).val = v1.val.set i3u.val nd :=
          (BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hmut).2.2 nd
        refine ⟨by rw [hset, List.length_set, hlen1], fun _ w hw => ?_⟩
        rw [hset, hi3u_val, List.getElem?_set_self (by omega)] at hw
        exact (Option.some.inj hw).symm
      · exfalso
        have : v1.val.length ≤ i1u.val := by simpa [alloc.vec.Vec.len] using hge
        omega
    · nomatch Result.ok_injective step
  · rintro ⟨v1, i1⟩ r ⟨_, hinv1⟩ step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1.body at step
    dsimp only at hinv1 step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨hge, step⟩
    · obtain ⟨_, _, -, step⟩ := bind_ok_2 step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr
      have hlen_d : defs.val.length = 1 := by rw [hdefs]; rfl
      have : defs.val.length ≤ i1.val := by simpa [alloc.vec.Vec.len] using hge
      exact hinv1 (by omega)

/-- Single pure instruction step preserving `SmfExecAt`.
Combines `write_defs_spec`, `write_single_def_hit`, and `RegsAgreeSmf.write_single_def`. -/
theorem SmfExecAt.step_pure_def
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {ev : Std.U32 → Option FullVal}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {sm : certcheck_mach.path_check.SmfCur}
    {defs : alloc.vec.Vec (ValId × Std.U32)}
    {env' : alloc.vec.Vec Std.U32}
    {dst : ValId} {node : Std.U32} {idx' : Std.Usize} {val : FullVal}
    (hpre : ar.nodes.val <+: ar'.nodes.val)
    (h : SmfExecAt runtime p m f base entry pc ev ar sm)
    (hdn : sm.done = false)
    (hdefs : defs.val = [(dst, node)])
    (hlt : dst.val < sm.env.val.length)
    (hnode_lt : node.val < ar'.nodes.val.length)
    (hloop : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1 sm.env defs 0#usize = ok env')
    (hidx : idx'.val = sm.idx.val + 1)
    (hval : nodeOrig ar' node ≠ ssa_sym.sym.NONE →
      ∀ v, ev (nodeOrig ar' node) = some v → v = val)
    (hslot : ∀ u, slot entry u = slot entry dst → u = dst)
    (hstep : ∀ (σ : State World),
      σ.currentModule = m →
      σ.frame.point.pc = blockPc f base (pc.f_blocks.val[sm.bi.val]!.val) + sm.idx.val →
      SafeFrom (FullSsa.step runtime p) σ →
      RegsAgreeSmf entry ar' ev sm.env.val σ.frame.regs →
      ∃ σ',
        σ'.currentModule = m ∧
        σ'.frame.point.pc = blockPc f base (pc.f_blocks.val[sm.bi.val]!.val) + sm.idx.val + 1 ∧
        SafeFrom (FullSsa.step runtime p) σ' ∧
        σ'.frame.regs = σ.frame.regs.write (slot entry dst) val) :
    SmfExecAt runtime p m f base entry pc ev ar' { sm with idx := idx', env := env' } where
  envIn := by
    have ⟨_, hspec⟩ := write_defs_spec hloop
    intro u w hw hwne
    rcases hspec u w hw with hold | ⟨d, hmem, _⟩
    · exact h.envIn.mono hpre u w hold hwne
    · rw [hdefs, List.mem_singleton] at hmem
      obtain ⟨-, rfl⟩ := Prod.mk.inj hmem
      exact hnode_lt
  atDone _ := by
    obtain ⟨blk, b, σ, hb1, hb2, hm, hpc, hsafe, hagree⟩ := h.atDone hdn
    have hagree' := RegsAgreeSmf.mono_prefix hpre h.envIn hagree
    have hblk_bang : pc.f_blocks.val[sm.bi.val]! = blk := by
      have hlt_bi : sm.bi.val < pc.f_blocks.val.length := (List.getElem?_eq_some_iff.mp hb1).1
      rw [List.getElem!_eq_getElem?_getD, hb1]; rfl
    obtain ⟨σ', hm', hpc', hsafe', hregs'⟩ := hstep σ hm (by rwa [hblk_bang]) hsafe hagree'
    refine ⟨blk, b, σ', hb1, hb2, hm', ?_, hsafe', ?_⟩
    · rw [hidx]; rwa [hblk_bang] at hpc'
    · rw [hregs']
      exact RegsAgreeSmf.write_single_def hdefs hloop hagree'
        (write_single_def_hit hdefs hlt hloop) hval hslot

/-- Unconditional `Jump` step preserving `SmfExecAt`.
Combines `gather_args_spec`, `write_params_spec`, and `RegsAgreeSmf.write_params`. -/
theorem SmfExecAt.step_jump
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {ev : Std.U32 → Option FullVal}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {sm : certcheck_mach.path_check.SmfCur}
    {next_blk : Std.U32} {sb : SsaBlock}
    {args prm : alloc.vec.Vec ValId}
    {vals env' : alloc.vec.Vec Std.U32}
    {bi' : Std.Usize}
    (h : SmfExecAt runtime p m f base entry pc ev ar sm)
    (hdn : sm.done = false)
    (hnb : pc.f_blocks.val[bi'.val]? = some next_blk)
    (hsb : f.blocks.val[next_blk.val]? = some sb)
    (hprm : sb.params = prm)
    (hgather : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop58 sm.env args (alloc.vec.Vec.new Std.U32) 0#usize =
      ok vals)
    (hwrite : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59 sm.env prm vals 0#usize =
      ok env')
    (hwrite_hit : ∀ (k : Nat) (d : ValId) (w : Std.U32),
      prm.val[k]? = some d → env'.val[d.val]? = some w → vals.val[k]? = some w)
    (hstep : ∀ (σ : State World),
      σ.currentModule = m →
      SafeFrom (FullSsa.step runtime p) σ →
      RegsAgreeSmf entry ar ev sm.env.val σ.frame.regs →
      ∃ σ',
        σ'.currentModule = m ∧
        σ'.frame.point.pc = blockPc f base next_blk.val ∧
        SafeFrom (FullSsa.step runtime p) σ' ∧
        (∀ (u : Std.U32), (∀ (k : Nat) (d : ValId), prm.val[k]? = some d → d ≠ u) →
          σ'.frame.regs (slot entry u) = σ.frame.regs (slot entry u)) ∧
        (∀ (k : Nat) (d a : ValId) (w : Std.U32),
          prm.val[k]? = some d → args.val[k]? = some a →
          env'.val[d.val]? = some w → vals.val[k]? = some w →
          sm.env.val[a.val]? = some w →
          σ'.frame.regs (slot entry d) = σ.frame.regs (slot entry a))) :
    SmfExecAt runtime p m f base entry pc ev ar { sm with bi := bi', idx := 0#usize, env := env' } where
  envIn := by
    have ⟨_, hgs⟩ := BeamcProofs.CertCheck.SmfLoopSpecs.gather_args_spec rfl (Nat.zero_le _)
      (fun _ _ hj _ => by simp [alloc.vec.Vec.new] at hj) hgather
    have ⟨_, hws⟩ := write_params_spec hwrite
    intro u w hw hwne
    rcases hws u w hw with hold | ⟨k, d, -, -, hval⟩
    · exact h.envIn u w hold hwne
    · obtain ⟨a, -, henva⟩ := hgs k w hval hwne
      exact h.envIn a.val w henva hwne
  atDone _ := by
    obtain ⟨_, _, σ, _, _, hm, _, hsafe, hagree⟩ := h.atDone hdn
    obtain ⟨σ', hm', hpc', hsafe', hother, hparam⟩ := hstep σ hm hsafe hagree
    exact ⟨next_blk, sb, σ', hnb, hsb, hm', by simpa using hpc', hsafe',
      RegsAgreeSmf.write_params hgather hwrite hagree hother hparam hwrite_hit⟩

/-- `smf_take_branch` preserves `SmfExecAt` when `next_blk` is reached with a concrete
`SafeFrom` source state `σ'` satisfying `RegsAgreeSmf` for `smf'.env`. -/
theorem SmfExecAt.take_branch
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {ev : Std.U32 → Option FullVal}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {sm sm' : certcheck_mach.path_check.SmfCur}
    {next_blk : Std.U32} {sb : SsaBlock}
    {σ' : State World}
    (henvIn : EnvInArena ar sm')
    (hat : sm'.done = false →
      pc.f_blocks.val[sm'.bi.val]? = some next_blk ∧
      f.blocks.val[next_blk.val]? = some sb ∧
      σ'.currentModule = m ∧
      σ'.frame.point.pc = blockPc f base next_blk.val + sm'.idx.val ∧
      SafeFrom (FullSsa.step runtime p) σ' ∧
      RegsAgreeSmf entry ar ev sm'.env.val σ'.frame.regs) :
    SmfExecAt runtime p m f base entry pc ev ar sm' where
  envIn := henvIn
  atDone hd := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hat hd
    exact ⟨next_blk, sb, σ', h1, h2, h3, h4, h5, h6⟩

end BeamcProofs.CertCheck.SmfExecSound

-- ===== SmfExecAdvance.lean =====
/-!
# Denotation-preserving source execution invariant (`SmfDenoteAt`) for `advance_smf_after_branch`

Strengthens `SmfExecAt` / `RegsAgreeSmf` from `nodeOrig` (which only sees `.Val ov` nodes) to full
`denote (absArena ar) E w.val = regs (slot entry u)` (`EnvDenoteSmf`), which:
1. implies `RegsAgreeSmf` in 3 lines (for `smf_take_branch` / `PrefixAt`),
2. is monotone under arena prefix growth via `SsaSym.Arena.denote_prefix`,
3. feeds `JustifiesSound.justifiesFails_ok` on the `Branch` condition node `cond_node`, and
4. closes every pure instruction arm via `SsaSym.Extracted.instr_sym_realizes` and `SsaSym.SrcWalk.rel_pure`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfExecAdvance

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa (SsaFunction SsaBlock ValId)
open BeamcProofs.Spec
open BeamcProofs.Spec.FullMachine (State RegFile)
open BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot slot_injective blockPc)
open BeamcProofs.Top (SafeFrom)
open BeamcProofs.SsaSym (denote denote_prefix)
open BeamcProofs.SsaSym.Ext (absArena absNode)
open BeamcProofs.CertCheck.SmfCurSound (nodeOrig)
open BeamcProofs.CertCheck.SmfEnvSound (EnvInArena)
open BeamcProofs.CertCheck.SmfStepSound (RegsAgreeSmf)
open BeamcProofs.CertCheck.SmfLoopSpecs (write_defs_spec gather_args_spec write_params_spec)
open BeamcProofs.CertCheck.SmfExecSound (write_single_def_hit)
open BeamcProofs.Ssa (bind_eq_ok)

/-- Prefix on raw Rust arena nodes lifts to prefix on `absArena`. -/
theorem absArena_prefix {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (hpre : ar.nodes.val <+: ar'.nodes.val) :
    absArena ar <+: absArena ar' := by
  obtain ⟨t, ht⟩ := hpre
  refine ⟨t.map absNode, ?_⟩
  simp only [absArena, ← ht, List.map_append]

/-- Full denotation agreement between `smf.env` and `σ.frame.regs` under `E : SsaSym.Env`
(for non-raw SSA values, since `RawId` holds the memory tuple in `E` and `.rawStacktrace` in `regs`). -/
def EnvDenoteSmf (f : SsaFunction) (entry : List ValId)
    (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (E : BeamcProofs.SsaSym.Env)
    (env : List Std.U32)
    (regs : RegFile) : Prop :=
  ∀ (u : Std.U32) (w : Std.U32), env[u.val]? = some w → w ≠ ssa_sym.sym.NONE →
    w.val < ar.nodes.val.length ∧
    (¬ BeamcProofs.SsaSym.Ext.RawId f u →
      denote (absArena ar) E w.val = regs (slot entry u))

/-- `EnvDenoteSmf` immediately implies `RegsAgreeSmf` when `ev ov = E.val ov.val` on non-raw ids. -/
theorem EnvDenoteSmf.to_regsAgreeSmf {f : SsaFunction} {entry : List ValId}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {E : BeamcProofs.SsaSym.Env}
    {ev : Std.U32 → Option FullVal}
    {env : List Std.U32}
    {regs : RegFile}
    (hev : ∀ u w ov v, env[u.val]? = some w → ar.nodes.val[w.val]? = some (.Val ov) →
      ev ov = some v → ¬ BeamcProofs.SsaSym.Ext.RawId f u ∧ E.val ov.val = some v)
    (h : EnvDenoteSmf f entry ar E env regs) :
    RegsAgreeSmf entry ar ev env regs := by
  intro u w hw hne v hv
  have hwne : w ≠ ssa_sym.sym.NONE := fun heq => by
    subst heq; simp [nodeOrig] at hne
  have ⟨_, hden⟩ := h u w hw hwne
  have hnd : ∃ ov, ar.nodes.val[w.val]? = some (.Val ov) ∧ ov = nodeOrig ar w := by
    cases hget : ar.nodes.val[w.val]? with
    | none => simp [nodeOrig, hwne, hget] at hne
    | some n =>
      cases n with
      | Val ov => exact ⟨ov, rfl, by simp [nodeOrig, hwne, hget]⟩
      | _ => simp [nodeOrig, hwne, hget] at hne
  obtain ⟨ov, hget, hno⟩ := hnd
  rw [← hno] at hv
  obtain ⟨hnr, hev_val⟩ := hev u w ov v hw hget hv
  have hden := hden hnr
  rw [denote.eq_def] at hden
  have haget : (absArena ar)[w.val]? = some (.val ov.val) := by
    simp [absArena, List.getElem?_map, hget, absNode]
  rw [haget] at hden
  dsimp only at hden
  rw [hev_val] at hden
  exact hden.symm

/-- `EnvDenoteSmf` is preserved under arena prefix growth. -/
theorem EnvDenoteSmf.mono_prefix {f : SsaFunction} {entry : List ValId}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {E : BeamcProofs.SsaSym.Env}
    {env : List Std.U32}
    {regs : RegFile}
    (hpre : ar.nodes.val <+: ar'.nodes.val)
    (h : EnvDenoteSmf f entry ar E env regs) :
    EnvDenoteSmf f entry ar' E env regs := by
  intro u w hw hwne
  obtain ⟨hlt, hden⟩ := h u w hw hwne
  have hlen : ar.nodes.val.length ≤ ar'.nodes.val.length := hpre.length_le
  have hlt_abs : w.val < (absArena ar).length := by simp [absArena, hlt]
  refine ⟨Nat.lt_of_lt_of_le hlt hlen, fun hnr => ?_⟩
  rw [denote_prefix E (absArena_prefix hpre) w.val hlt_abs]
  exact hden hnr

/-- Clearing entries back to `NONE` (as `maybe_advance_smf_loop` does) preserves `EnvDenoteSmf`. -/
theorem EnvDenoteSmf.clear_entry {f : SsaFunction} {entry : List ValId}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {E : BeamcProofs.SsaSym.Env}
    {env env' : List Std.U32}
    {regs : RegFile}
    (hsub : ∀ (u : Nat) (w : Std.U32), env'[u]? = some w → w ≠ ssa_sym.sym.NONE → env[u]? = some w)
    (h : EnvDenoteSmf f entry ar E env regs) :
    EnvDenoteSmf f entry ar E env' regs := by
  intro u w hw hwne
  exact h u w (hsub u.val w hw hwne) hwne

/-- Writing a single pure definition `(dst, node)` preserves `EnvDenoteSmf`. -/
theorem EnvDenoteSmf.write_single_def {f : SsaFunction} {entry : List ValId}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {E : BeamcProofs.SsaSym.Env}
    {env env' : alloc.vec.Vec Std.U32} {defs : alloc.vec.Vec (ValId × Std.U32)}
    {di : Std.Usize} {dst : ValId} {node : Std.U32} {regs : RegFile} {val : FullVal}
    (hdefs : defs.val = [(dst, node)])
    (hloop : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1 env defs di = ok env')
    (hagree : EnvDenoteSmf f entry ar E env.val regs)
    (hnew : ∀ w, env'.val[dst.val]? = some w → w = node)
    (hnode_lt : node.val < ar.nodes.val.length)
    (hval : denote (absArena ar) E node.val = some val)
    (hslot : ∀ u, slot entry u = slot entry dst → u = dst) :
    EnvDenoteSmf f entry ar E env'.val (regs.write (slot entry dst) val) := by
  have ⟨_, hspec⟩ := write_defs_spec hloop
  intro u w hw hwne
  by_cases hud : u = dst
  · subst hud
    have hwn := hnew w hw
    subst hwn
    refine ⟨hnode_lt, fun _ => ?_⟩
    simpa [RegFile.write] using hval
  · rcases hspec u.val w hw with hold | ⟨d, hmem, hdu⟩
    · have hsne : slot entry dst ≠ slot entry u := fun heq => hud (hslot u heq.symm)
      obtain ⟨hlt, hden⟩ := hagree u w hold hwne
      refine ⟨hlt, fun hnr => ?_⟩
      simpa [RegFile.write, hsne] using hden hnr
    · rw [hdefs, List.mem_singleton] at hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem
      exact absurd (UScalar.eq_of_val_eq hdu.symm) hud

/-- `write_params` (`loop59`) after `gather_args` (`loop58`) preserves `EnvDenoteSmf`. -/
theorem EnvDenoteSmf.write_params {f : SsaFunction} {entry : List ValId}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {E : BeamcProofs.SsaSym.Env}
    {env env' : alloc.vec.Vec Std.U32}
    {args prm : alloc.vec.Vec ValId}
    {vals : alloc.vec.Vec Std.U32}
    {regs regs' : RegFile}
    (hgather : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop58 env args (alloc.vec.Vec.new Std.U32) 0#usize =
      ok vals)
    (hwrite : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59 env prm vals 0#usize =
      ok env')
    (hagree : EnvDenoteSmf f entry ar E env.val regs)
    (hother : ∀ (u : Std.U32), (∀ (k : Nat) (d : ValId), prm.val[k]? = some d → d ≠ u) →
      regs' (slot entry u) = regs (slot entry u))
    (hparam : ∀ (k : Nat) (d a : ValId) (w : Std.U32),
      prm.val[k]? = some d → args.val[k]? = some a →
      env'.val[d.val]? = some w → vals.val[k]? = some w →
      env.val[a.val]? = some w →
      regs' (slot entry d) = regs (slot entry a))
    (hwrite_hit : ∀ (k : Nat) (d : ValId) (w : Std.U32),
      prm.val[k]? = some d → env'.val[d.val]? = some w → vals.val[k]? = some w)
    (hraw_edge : ∀ (k : Nat) (d a : ValId),
      prm.val[k]? = some d → args.val[k]? = some a →
      (BeamcProofs.SsaSym.Ext.RawId f a ↔ BeamcProofs.SsaSym.Ext.RawId f d)) :
    EnvDenoteSmf f entry ar E env'.val regs' := by
  have ⟨_, hgs⟩ := gather_args_spec rfl (Nat.zero_le _)
    (fun _ _ hj _ => by simp [alloc.vec.Vec.new] at hj) hgather
  have ⟨_, hws⟩ := write_params_spec hwrite
  intro u w hw hwne
  by_cases hp : ∀ (k : Nat) (d : ValId), prm.val[k]? = some d → d ≠ u
  · rcases hws u.val w hw with hold | ⟨k, d, hd, hdu, _⟩
    · obtain ⟨hlt, hden⟩ := hagree u w hold hwne
      refine ⟨hlt, fun hnr => ?_⟩
      rw [hother u hp]; exact hden hnr
    · exact absurd (UScalar.eq_of_val_eq hdu) (hp k d hd)
  · push_neg at hp
    obtain ⟨k, d, hd, hdeq⟩ := hp
    subst hdeq
    have hval := hwrite_hit k d w hd hw
    obtain ⟨a, ha, henva⟩ := hgs k w hval hwne
    obtain ⟨hlt, hden⟩ := hagree a w henva hwne
    refine ⟨hlt, fun hnr => ?_⟩
    rw [hparam k d a w hd ha hw hval henva]
    exact hden (fun ha_raw => hnr ((hraw_edge k d a hd ha).mp ha_raw))

/-- Concrete denotation-preserving execution invariant carried across `advance_smf_after_branch`. -/
structure SmfDenoteAt {World : Type} (runtime : Runtime World) (p : Program) (m : Nat)
    (f : SsaFunction) (base : Nat) (entry : List ValId)
    (pc : BeamcCore.Opt.opt_verify.cut.PathCert)
    (E : BeamcProofs.SsaSym.Env)
    (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (sm : certcheck_mach.path_check.SmfCur) : Prop where
  envIn : EnvInArena ar sm
  atDone : sm.done = false →
    ∃ (blk : Std.U32) (b : SsaBlock) (σ : State World),
      pc.f_blocks.val[sm.bi.val]? = some blk ∧
      f.blocks.val[blk.val]? = some b ∧
      σ.currentModule = m ∧
      σ.frame.point.pc = blockPc f base blk.val + sm.idx.val ∧
      SafeFrom (FullSsa.step runtime p) σ ∧
      EnvDenoteSmf f entry ar E sm.env.val σ.frame.regs

/-- Setting `done := true` always preserves `SmfDenoteAt`. -/
theorem SmfDenoteAt.done_true {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {E : BeamcProofs.SsaSym.Env}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {sm : certcheck_mach.path_check.SmfCur}
    (h : SmfDenoteAt runtime p m f base entry pc E ar sm) :
    SmfDenoteAt runtime p m f base entry pc E ar { sm with done := true } where
  envIn := h.envIn
  atDone hd := by cases hd

/-- Growing the arena by prefix preserves `SmfDenoteAt`. -/
theorem SmfDenoteAt.mono_prefix {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {E : BeamcProofs.SsaSym.Env}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {sm : certcheck_mach.path_check.SmfCur}
    (hpre : ar.nodes.val <+: ar'.nodes.val)
    (h : SmfDenoteAt runtime p m f base entry pc E ar sm) :
    SmfDenoteAt runtime p m f base entry pc E ar' sm where
  envIn := h.envIn.mono hpre
  atDone hd := by
    obtain ⟨blk, b, σ, h1, h2, h3, h4, h5, h6⟩ := h.atDone hd
    exact ⟨blk, b, σ, h1, h2, h3, h4, h5, h6.mono_prefix hpre⟩

/-- `smf_cur_init` establishes `SmfDenoteAt` when the cut block entry state `σ0` satisfies
`SafeFrom` and agrees with `E.val` on every value in `entry`. -/
theorem smf_cur_init_denoteAt {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {E : BeamcProofs.SsaSym.Env}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState}
    {start_blk : Std.Usize}
    {smf : certcheck_mach.path_check.SmfCur}
    {σ0 : State World}
    (hterms : ∀ w ∈ st.terms.val, w.val < ar.nodes.val.length)
    (hinit : certcheck_mach.path_check.smf_cur_init ar f st start_blk pc = ok smf)
    (hat : smf.done = false →
      ∃ (blk : Std.U32) (b : SsaBlock),
        pc.f_blocks.val[smf.bi.val]? = some blk ∧
        f.blocks.val[blk.val]? = some b ∧
        σ0.currentModule = m ∧
        σ0.frame.point.pc = blockPc f base blk.val + smf.idx.val ∧
        SafeFrom (FullSsa.step runtime p) σ0 ∧
        (∀ (u : Std.U32), ¬ BeamcProofs.SsaSym.Ext.RawId f u → E.val u.val = σ0.frame.regs (slot entry u))) :
    SmfDenoteAt runtime p m f base entry pc E ar smf where
  envIn := BeamcProofs.CertCheck.SmfEnvSound.smf_cur_init_envInArena hterms hinit
  atDone hd := by
    obtain ⟨blk, b, h1, h2, h3, h4, h5, hregs⟩ := hat hd
    refine ⟨blk, b, σ0, h1, h2, h3, h4, h5, ?_⟩
    intro u w hw hwne
    obtain ⟨hmem, ov, hnd, hovu⟩ := BeamcProofs.CertCheck.SmfAt.smf_cur_init_spec hinit u.val w hw hwne
    refine ⟨hterms w hmem, fun hnr => ?_⟩
    rw [denote.eq_def]
    have haget : (absArena ar)[w.val]? = some (.val ov.val) := by
      simp [absArena, List.getElem?_map, hnd, absNode]
    rw [haget]
    dsimp only
    have hov_eq : ov = u := UScalar.eq_of_val_eq hovu
    subst hov_eq
    exact hregs ov hnr

/-- `maybe_advance_smf_loop` preserves `SmfDenoteAt` back in the original arena `ar`. -/
theorem maybe_advance_smf_loop_preserves_denoteAt
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {E : BeamcProofs.SsaSym.Env}
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {smf1 : certcheck_mach.path_check.SmfCur}
    {n bi idx dec : Std.Usize} {dn : Bool} {env' : alloc.vec.Vec Std.U32}
    (hpre : ar.nodes.val <+: ar1.nodes.val)
    (hn : n.val = ar.nodes.val.length)
    (h1 : SmfDenoteAt runtime p m f base entry pc E ar1 smf1)
    (hlp : certcheck_mach.path_check.maybe_advance_smf_loop smf1 n 0#usize = ok (bi, idx, dec, dn, env')) :
    SmfDenoteAt runtime p m f base entry pc E ar { bi := bi, idx := idx, dec := dec, done := dn, env := env' } := by
  obtain ⟨rfl, rfl, rfl, rfl, hspec⟩ := BeamcProofs.CertCheck.SmfAt.maybe_advance_smf_loop_spec hlp
  refine ⟨fun u w hw hwne => by rw [← hn]; exact (hspec u w hw hwne).2, fun hd => ?_⟩
  obtain ⟨blk, b, σ, hb1, hb2, hm, hpc, hsafe, hagree⟩ := h1.atDone hd
  refine ⟨blk, b, σ, hb1, hb2, hm, hpc, hsafe, ?_⟩
  intro u w hw hwne
  obtain ⟨hmem, hlt⟩ := hspec u.val w hw hwne
  rw [hn] at hlt
  have hlt_abs : w.val < (absArena ar).length := by simp [absArena, hlt]
  refine ⟨hlt, ?_⟩
  rw [← denote_prefix E (absArena_prefix hpre) w.val hlt_abs]
  exact (hagree u w hmem hwne).2

/-- Looking up `cond` in `sm.env` via `env_get` gives `denote (absArena ar1) E cond_node.val = σ.frame.regs (slot entry cond)`. -/
theorem env_get_denote {entry : List ValId}
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {E : BeamcProofs.SsaSym.Env}
    {sm : certcheck_mach.path_check.SmfCur}
    {regs : RegFile} {cond : ValId} {i6 : Std.Usize} {cond_node : Std.U32}
    (hpre : ar.nodes.val <+: ar1.nodes.val)
    (hagree : EnvDenoteSmf f entry ar E sm.env.val regs)
    (hi6 : i6.val = cond.val)
    (hget : certcheck_mach.path_check.env_get (alloc.vec.Vec.deref sm.env) i6 = ok cond_node)
    (hne : cond_node ≠ ssa_sym.sym.NONE)
    (hnr : ¬ BeamcProofs.SsaSym.Ext.RawId f cond) :
    denote (absArena ar1) E cond_node.val = regs (slot entry cond) := by
  rcases BeamcProofs.CertCheck.SmfAt.env_get_spec hget with ⟨_, hmem⟩ | ⟨_, hwn⟩
  · have hmem' : sm.env.val[cond.val]? = some cond_node := by
      rw [hi6, BeamcProofs.Ssa.deref_val] at hmem
      exact hmem
    exact (hagree.mono_prefix hpre cond cond_node hmem' hne).2 hnr
  · exact absurd hwn hne

end BeamcProofs.CertCheck.SmfExecAdvance

-- ===== SmfExecLoop.lean =====
/-!
# Loop induction for `advance_smf_after_branch` with `SmfDenoteAt`

Unlike `SmfStepSound.advance_smf_after_branch_loop0_sound_inv` (which hides `ins`, `isym`, `args`,
`env'`, `cond_node`), this loop induction exposes the exact `loop0`/`loop1`/`loop58`/`loop59`
evidence and `env_get` result to the three step obligations (`hpure`, `hjump`, `htake`).
All 29 instruction arms collapse to one `hpure` call by `rfl`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfExecLoop

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa (SsaFunction SsaBlock ValId)
open BeamcProofs.Spec
open BeamcProofs.Spec.FullSsa
open BeamcProofs.CertCheck.SrcMustFacts (TagsSound SizesSound)
open BeamcProofs.CertCheck.SmfExecAdvance (SmfDenoteAt absArena_prefix)
open BeamcProofs.CertCheck.SmfAdvanceSound (arena_snapshot_eq tagsSound_of_prefix_terms sizesSound_of_prefix_terms)
open BeamcProofs.Ssa (bind_eq_ok)

private theorem bind_ok_2 {α β γ} {x : Result (α × β)}
    {f : α → β → Result γ} {r : γ}
    (h : (do let (a, b) ← x; f a b) = ok r) :
    ∃ a b, x = ok (a, b) ∧ f a b = ok r := by
  rw [bind_eq_ok] at h; obtain ⟨⟨a, b⟩, hx, h⟩ := h; exact ⟨a, b, hx, h⟩

private theorem bind_ok_3 {α β γ δ} {x : Result (α × β × γ)}
    {f : α → β → γ → Result δ} {r : δ}
    (h : (do let (a, b, c) ← x; f a b c) = ok r) :
    ∃ a b c, x = ok (a, b, c) ∧ f a b c = ok r := by
  rw [bind_eq_ok] at h; obtain ⟨⟨a, b, c⟩, hx, h⟩ := h; exact ⟨a, b, c, hx, h⟩

private theorem bind_ok_4 {α β γ δ ε} {x : Result (α × β × γ × δ)}
    {f : α → β → γ → δ → Result ε} {r : ε}
    (h : (do let (a, b, c, d) ← x; f a b c d) = ok r) :
    ∃ a b c d, x = ok (a, b, c, d) ∧ f a b c d = ok r := by
  rw [bind_eq_ok] at h; obtain ⟨⟨a, b, c, d⟩, hx, h⟩ := h; exact ⟨a, b, c, d, hx, h⟩

private theorem uadd1_val {x z : Std.Usize} (h : x + 1#usize = ok z) : z.val = x.val + 1 := by
  have e := UScalar.add_equiv x 1#usize
  rw [h] at e; simp at e; exact e.2.1

private theorem kind_eq_pure {k : BeamcCore.Opt.ssa_sym.ssa.Kind} {b1 : Bool}
    (hb1 : ssa_sym.ssa.Kind.Insts.CoreCmpPartialEqKind.eq k BeamcCore.Opt.ssa_sym.ssa.Kind.Pure = ok b1)
    (hpk : b1 = true) : k = .Pure := by
  subst hpk
  cases k <;> simp [ssa_sym.ssa.Kind.Insts.CoreCmpPartialEqKind.eq,
    read_discriminant, BeamcCore.Opt.ssa_sym.ssa.Kind.read_discriminant] at hb1 ⊢

private theorem is_none_eq_none {α} {o : Option α}
    (hex : core.option.Option.is_none o = true) : o = none := by
  cases o <;> simp [core.option.Option.is_none] at hex ⊢

/-- `FrW` adds only machine-word (non-value) nodes, so it preserves `absArena.WF`. -/
private theorem absArena_wf_of_frW {a b : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : BeamcProofs.RouteB.Checker.JustifiesFrame.FrW a b)
    (hwf : (BeamcProofs.SsaSym.Ext.absArena a).WF) :
    (BeamcProofs.SsaSym.Ext.absArena b).WF := by
  intro j o x y hj
  have hget : ∃ n, b.nodes.val[j]? = some n ∧
      (BeamcProofs.SsaSym.Ext.absNode n = .op o x y ∨
        BeamcProofs.SsaSym.Ext.absNode n = .fails o x y) := by
    simp only [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map] at hj
    rcases hj with hj | hj
    · cases hb : b.nodes.val[j]? with
      | none => simp [hb] at hj
      | some n => exact ⟨n, rfl, .inl (by simpa [hb] using hj)⟩
    · cases hb : b.nodes.val[j]? with
      | none => simp [hb] at hj
      | some n => exact ⟨n, rfl, .inr (by simpa [hb] using hj)⟩
  obtain ⟨n, hnb, habs⟩ := hget
  by_cases hlt : j < a.nodes.val.length
  · have hna : a.nodes.val[j]? = some n := by
      obtain ⟨tail, ht⟩ := h.1.1
      rw [← ht, List.getElem?_append_left hlt] at hnb
      exact hnb
    apply hwf j o x y
    simp only [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, hna, Option.map_some]
    exact habs.imp (congrArg some) (congrArg some)
  · have hnw := h.2.1 j n (by omega) hnb
    exfalso
    cases n <;> simp [BeamcProofs.SsaSym.Ext.absNode,
      BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
      BeamcProofs.RouteB.Checker.MachInv.decodeLeaf,
      BeamcProofs.SsaSym.W.ofExtracted,
      BeamcProofs.SsaSym.W.isValueNode] at habs hnw

/-- Block-local index bound: when not done, `sm.idx` never runs past the current block's terminator. -/
def IdxInBlock (f : SsaFunction) (pc : BeamcCore.Opt.opt_verify.cut.PathCert)
    (sm : certcheck_mach.path_check.SmfCur) : Prop :=
  sm.done = false → ∀ blk b,
    pc.f_blocks.val[sm.bi.val]? = some blk → f.blocks.val[blk.val]? = some b →
    sm.idx.val ≤ b.instrs.val.length

/-- `smf_take_branch` always establishes `IdxInBlock` (either `done = true` or `idx = 0`). -/
theorem smf_take_branch_idxInBlock
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {s s' : certcheck_mach.MState} {sm sm' : certcheck_mach.path_check.SmfCur}
    {next_blk : Std.Usize} {next_args : Slice ValId} {took : Bool}
    (h : certcheck_mach.path_check.smf_take_branch ar f pc s sm next_blk next_args =
      ok (took, ar', s', sm')) :
    IdxInBlock f pc sm' := by
  unfold certcheck_mach.path_check.smf_take_branch at h
  rw [bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
  dsimp only at h
  split at h
  · have hr := Result.ok_injective h; obtain ⟨-, -, -, rfl⟩ := Prod.mk.inj hr; intro hd; cases hd
  · rw [bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
    split at h
    · have hr := Result.ok_injective h; obtain ⟨-, -, -, rfl⟩ := Prod.mk.inj hr; intro hd; cases hd
    · split at h
      · have hr := Result.ok_injective h; obtain ⟨-, -, -, rfl⟩ := Prod.mk.inj hr; intro hd; cases hd
      · rw [bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
        split at h
        · have hr := Result.ok_injective h; obtain ⟨-, -, -, rfl⟩ := Prod.mk.inj hr; intro hd; cases hd
        · rw [bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨ia0, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨⟨v, ia1⟩, -, h⟩ := h
          change (do
            let i7 ← sm.dec + 1#usize
            let i8 ← sm.bi + 1#usize
            let st1 ← certcheck_mach.path_check.src_must_facts_from ar f s next_blk ia1
            ok (true, ar, st1, { sm with bi := i8, idx := 0#usize, dec := i7, env := v })) = ok _ at h
          rw [bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
          have hr := Result.ok_injective h; obtain ⟨-, -, -, rfl⟩ := Prod.mk.inj hr
          intro _ _ _ _ _; exact Nat.zero_le _

/-- Loop induction for `advance_smf_after_branch_loop0` carrying `SmfDenoteAt` and exposing the
exact instruction / jump / branch step evidence. -/
private theorem loop1_env_len
    {v v' : alloc.vec.Vec Std.U32}
    {defs : alloc.vec.Vec (BeamcCore.Opt.ssa.ValId × Std.U32)} {di : Std.Usize}
    (h : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1 v defs di = ok v') :
    v'.val.length = v.val.length := by
  unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1.body defs x.1 x.2)
    (fun x => x.1.val.length = v.val.length)
    (fun r => r.val.length = v.val.length)
    ?_ ?_ (v, di) v' rfl h
  · rintro ⟨e1, i1⟩ ⟨e2, i2⟩ he step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1.body at step
    dsimp only at he step ⊢
    split at step
    · obtain ⟨d, node, -, step⟩ := bind_ok_2 step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨e1', he1', step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, -⟩ := Prod.mk.inj hr
      rw [ite_eq_iff] at he1'; rcases he1' with ⟨_, he1'⟩ | ⟨_, he1'⟩
      · rw [bind_eq_ok] at he1'; obtain ⟨_, -, he1'⟩ := he1'
        rw [bind_eq_ok] at he1'; obtain ⟨⟨_, back⟩, hb, he1'⟩ := he1'
        have := Result.ok_injective he1'; subst this
        obtain ⟨_, -, hback⟩ := BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hb
        dsimp only at hback
        rw [hback, List.length_set, he]
      · have := Result.ok_injective he1'; subst this; exact he
    · nomatch Result.ok_injective step
  · rintro ⟨e1, i1⟩ r he step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1.body at step
    dsimp only at he step ⊢
    split at step
    · obtain ⟨_, _, -, step⟩ := bind_ok_2 step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact he

private theorem loop59_env_len
    {v v' : alloc.vec.Vec Std.U32}
    {prm : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {vals : alloc.vec.Vec Std.U32} {pi : Std.Usize}
    (h : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59 v prm vals pi = ok v') :
    v'.val.length = v.val.length := by
  unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59.body prm vals x.1 x.2)
    (fun x => x.1.val.length = v.val.length)
    (fun r => r.val.length = v.val.length)
    ?_ ?_ (v, pi) v' rfl h
  · rintro ⟨e1, i1⟩ ⟨e2, i2⟩ he step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59.body at step
    dsimp only at he step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨e1', he1', step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, -⟩ := Prod.mk.inj hr
      rw [ite_eq_iff] at he1'; rcases he1' with ⟨_, he1'⟩ | ⟨_, he1'⟩
      · rw [bind_eq_ok] at he1'; obtain ⟨_, -, he1'⟩ := he1'
        rw [bind_eq_ok] at he1'; obtain ⟨_, -, he1'⟩ := he1'
        rw [bind_eq_ok] at he1'; obtain ⟨⟨_, back⟩, hb, he1'⟩ := he1'
        have := Result.ok_injective he1'; subst this
        obtain ⟨_, -, hback⟩ := BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hb
        dsimp only at hback
        rw [hback, List.length_set, he]
      · have := Result.ok_injective he1'; subst this; exact he
    · nomatch Result.ok_injective step
  · rintro ⟨e1, i1⟩ r he step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59.body at step
    dsimp only at he step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact he

set_option maxHeartbeats 800000 in
theorem advance_smf_after_branch_loop0_denote
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P}
    {st0 st : certcheck_mach.MState}
    {smf : certcheck_mach.path_check.SmfCur} {work : Std.U64}
    {n0 hops steps : Std.Usize} {pause : Bool}
    {E : BeamcProofs.SsaSym.Env} {ev : Std.U32 → Option FullVal}
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {st1 : certcheck_mach.MState}
    {bi idx dec : Std.Usize} {done1 : Bool} {env : alloc.vec.Vec Std.U32} {work1 : Std.U64}
    (hinv0 : SmfDenoteAt runtime p m f base entry pc E ar smf)
    (hidx0 : IdxInBlock f pc smf)
    (hsw0 : ar.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena ar).WF)
    (htm0 : st.terms = st0.terms) (hraw0 : st.raw = st0.raw)
    (ht0 : TagsSound ar st0 ev st.tags.val)
    (hz0 : SizesSound ar st0 ev st.sizes.val)
    (hpure : ∀ a a' sm (blk : Std.U32) b ins uses args isym env' (idx' : Std.Usize),
      ar.nodes.val <+: a'.nodes.val →
      a.nodes.val.length ≤ 2 ^ 20 →
      (BeamcProofs.SsaSym.Ext.absArena a).WF →
      SmfDenoteAt runtime p m f base entry pc E a sm →
      sm.done = false →
      pc.f_blocks.val[sm.bi.val]? = some blk →
      f.blocks.val[blk.val]? = some b →
      b.instrs.val[sm.idx.val]? = some ins →
      ssa.verify.instr_uses ins (alloc.vec.Vec.new ValId) = ok uses →
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop0
        sm.env uses (alloc.vec.Vec.new Std.U32) false 0#usize = ok (args, false) →
      certcheck_mach.path_check.instr_sym a f ins (alloc.vec.Vec.deref args) = ok (isym, a') →
      a'.overflow = false →
      isym.kind = .Pure →
      isym.fails = ssa_sym.sym.NONE →
      isym.exit = none →
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1
        sm.env isym.defs 0#usize = ok env' →
      idx'.val = sm.idx.val + 1 →
      SmfDenoteAt runtime p m f base entry pc E a' { sm with idx := idx', env := env' } ∧
        a'.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena a').WF)
    (hmarker : ∀ a sm (blk : Std.U32) b ins (idx' : Std.Usize),
      SmfDenoteAt runtime p m f base entry pc E a sm →
      sm.done = false →
      pc.f_blocks.val[sm.bi.val]? = some blk →
      f.blocks.val[blk.val]? = some b →
      b.instrs.val[sm.idx.val]? = some ins →
      idx'.val = sm.idx.val + 1 →
      (match ins with | .Line _ | .HeapCheck _ | .RedsCheck _ => True | _ => False) →
      SmfDenoteAt runtime p m f base entry pc E a { sm with idx := idx' })
    (hjump : ∀ a sm (blk next_blk : Std.U32) b sb target args vals env' (bi' : Std.Usize),
      SmfDenoteAt runtime p m f base entry pc E a sm →
      sm.done = false →
      pc.f_blocks.val[sm.bi.val]? = some blk →
      f.blocks.val[blk.val]? = some b →
      b.term = .Jump target args →
      sm.idx.val = b.instrs.val.length →
      pc.f_blocks.val[bi'.val]? = some next_blk →
      f.blocks.val[next_blk.val]? = some sb →
      next_blk.val = target.val →
      sb.params.val.length = args.val.length →
      bi'.val = sm.bi.val + 1 →
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop58
        sm.env args (alloc.vec.Vec.new Std.U32) 0#usize = ok vals →
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59
        sm.env sb.params vals 0#usize = ok env' →
      SmfDenoteAt runtime p m f base entry pc E a { sm with bi := bi', idx := 0#usize, env := env' })
    (htake : ∀ ar0 a s sm (blk : Std.U32) b cond then_bb then_args else_bb else_args
        (arm : Std.U32) (i6 : Std.Usize) cond_node i7 s1 d w w' took a' s' sm',
      ar.nodes.val <+: a.nodes.val →
      ar0.nodes.val.length ≤ 2 ^ 20 →
      (BeamcProofs.SsaSym.Ext.absArena a).WF →
      SmfDenoteAt runtime p m f base entry pc E ar0 sm →
      sm.done = false →
      pc.f_blocks.val[sm.bi.val]? = some blk →
      f.blocks.val[blk.val]? = some b →
      b.term = .Branch cond then_bb then_args else_bb else_args →
      sm.idx.val = b.instrs.val.length →
      (arm = 0#u32 ∨ arm = 1#u32) →
      i6.val = cond.val →
      certcheck_mach.path_check.env_get (alloc.vec.Vec.deref sm.env) i6 = ok cond_node →
      cond_node ≠ ssa_sym.sym.NONE →
      certcheck_mach.path_check.justifies ar0 ps px d cond_node (decide (arm = 0#u32)) w = ok (true, a, w') →
      a.overflow = false →
      certcheck_mach.smf_tail_ok a f n0 = ok true →
      (if arm = 0#u32 then i7.val = then_bb.val ∧ s1 = alloc.vec.Vec.deref then_args
        else i7.val = else_bb.val ∧ s1 = alloc.vec.Vec.deref else_args) →
      s.terms = st0.terms → s.raw = st0.raw →
      TagsSound a st0 ev s.tags.val → SizesSound a st0 ev s.sizes.val →
      sm.env.val.length = smf.env.val.length →
      certcheck_mach.path_check.smf_take_branch a f pc s sm i7 s1 = ok (took, a', s', sm') →
      a.nodes.val <+: a'.nodes.val ∧ s'.terms = st0.terms ∧ s'.raw = st0.raw ∧
        TagsSound a' st0 ev s'.tags.val ∧ SizesSound a' st0 ev s'.sizes.val ∧
        SmfDenoteAt runtime p m f base entry pc E a' sm' ∧
        (sm'.done = false → a'.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena a').WF) ∧
        sm'.env.val.length = sm.env.val.length)
    (h : certcheck_mach.path_check.advance_smf_after_branch_loop0 ar f pc px ps st smf work n0 hops steps pause =
      ok (ar1, st1, bi, idx, dec, done1, env, work1)) :
    ar.nodes.val <+: ar1.nodes.val ∧ st1.terms = st0.terms ∧ st1.raw = st0.raw ∧
      TagsSound ar1 st0 ev st1.tags.val ∧ SizesSound ar1 st0 ev st1.sizes.val ∧
      SmfDenoteAt runtime p m f base entry pc E ar1
        { bi := bi, idx := idx, dec := dec, done := done1, env := env } := by
  unfold certcheck_mach.path_check.advance_smf_after_branch_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState ×
        certcheck_mach.path_check.SmfCur × Std.U64 × Std.Usize × Std.Usize × Bool) =>
      certcheck_mach.path_check.advance_smf_after_branch_loop0.body f pc px ps n0
        x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (fun x => ar.nodes.val <+: x.1.nodes.val ∧ x.2.1.terms = st0.terms ∧ x.2.1.raw = st0.raw ∧
      TagsSound x.1 st0 ev x.2.1.tags.val ∧ SizesSound x.1 st0 ev x.2.1.sizes.val ∧
      SmfDenoteAt runtime p m f base entry pc E x.1 x.2.2.1 ∧ IdxInBlock f pc x.2.2.1 ∧
      (x.2.2.1.done = false → x.2.2.2.2.2.2 = false →
        x.1.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena x.1).WF) ∧
      x.2.2.1.env.val.length = smf.env.val.length)
    (fun r => ar.nodes.val <+: r.1.nodes.val ∧ r.2.1.terms = st0.terms ∧ r.2.1.raw = st0.raw ∧
      TagsSound r.1 st0 ev r.2.1.tags.val ∧ SizesSound r.1 st0 ev r.2.1.sizes.val ∧
      SmfDenoteAt runtime p m f base entry pc E r.1
        { bi := r.2.2.1, idx := r.2.2.2.1, dec := r.2.2.2.2.1, done := r.2.2.2.2.2.1, env := r.2.2.2.2.2.2.1 })
    ?_ ?_ (ar, st, smf, work, hops, steps, pause) (ar1, st1, bi, idx, dec, done1, env, work1)
    ⟨List.prefix_refl _, htm0, hraw0, ht0, hz0, hinv0, hidx0, fun _ _ => hsw0, rfl⟩ h
  · rintro ⟨a1, s1, sm1, w1, h1, sp1, p1⟩ ⟨a2, s2, sm2, w2, h2, sp2, p2⟩ ⟨hpre, htm, hraw, ht, hz, hinv, hidx, hsw, henl⟩ step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0.body at step
    dsimp only at hpre htm hraw ht hz hinv hidx hsw henl step ⊢
    cases hdn : sm1.done
    · rw [hdn, if_neg Bool.false_ne_true] at step
      cases hp : p1
      · rw [hp, if_neg Bool.false_ne_true] at step
        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
        · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
          · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
            · have hr := ControlFlow.cont.inj (Result.ok_injective step)
              obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
              exact ⟨hpre, htm, hraw, ht, hz, hinv.done_true, (fun hd => by cases hd), (fun hd _ => by cases hd), henl⟩
            · rw [bind_eq_ok] at step; obtain ⟨i1, hi1, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨blk, hblk, step⟩ := step
              rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
              · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                exact ⟨hpre, htm, hraw, ht, hz, hinv.done_true, (fun hd => by cases hd), (fun hd _ => by cases hd), henl⟩
              · rw [bind_eq_ok] at step; obtain ⟨b, hb, step⟩ := step
                have hi1_get : pc.f_blocks.val[sm1.bi.val]? = some i1 := by
                  have ⟨hlt, heq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi1
                  rw [List.getElem?_eq_getElem hlt, heq]
                have hblk_val : blk.val = i1.val := by
                  simp [lift] at hblk; subst hblk; simp
                have hb_get : f.blocks.val[i1.val]? = some b := by
                  have ⟨hlt, heq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb
                  rw [← hblk_val, List.getElem?_eq_getElem hlt, heq]
                rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨hidx_ge, step⟩
                · rw [bind_eq_ok] at step; obtain ⟨steps1, -, step⟩ := step
                  rw [bind_eq_ok] at step; obtain ⟨ins, hins, step⟩ := step
                  have hins_get : b.instrs.val[sm1.idx.val]? = some ins := by
                    have ⟨hlt, heq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hins
                    rw [List.getElem?_eq_getElem hlt, heq]
                  cases ins <;>
                    first
                    | (have hr := ControlFlow.cont.inj (Result.ok_injective step);
                       obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr;
                       exact ⟨hpre, htm, hraw, ht, hz, hinv.done_true, (fun hd => by cases hd), (fun hd _ => by cases hd), henl⟩)
                    | (rw [bind_eq_ok] at step; obtain ⟨idx', hidx', step⟩ := step;
                       have hr := ControlFlow.cont.inj (Result.ok_injective step);
                       obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr;
                       exact ⟨hpre, htm, hraw, ht, hz, by
                         simpa [hdn] using
                           hmarker a1 sm1 i1 b _ idx' hinv hdn hi1_get hb_get hins_get
                             (uadd1_val hidx') (by trivial),
                         fun _ blk' b' hbi' hb' => by
                           simp only [hi1_get, Option.some.injEq] at hbi'; subst blk'
                           simp only [hb_get, Option.some.injEq] at hb'; subst b'
                           have hlt := (List.getElem?_eq_some_iff.mp hins_get).1
                           have heq := uadd1_val hidx'
                           dsimp only at *; omega,
                         fun _ _ => hsw hdn hp, henl⟩)
                    | (rw [bind_eq_ok] at step; obtain ⟨uses, huses, step⟩ := step;
                       obtain ⟨args, missing, hread, step⟩ := bind_ok_2 step;
                       rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨hmiss, step⟩;
                       · have hr := ControlFlow.cont.inj (Result.ok_injective step);
                         obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr;
                         exact ⟨hpre, htm, hraw, ht, hz, hinv.done_true, (fun hd => by cases hd), (fun hd _ => by cases hd), henl⟩
                       · have hmf : missing = false := by simpa using hmiss;
                         subst hmf;
                         try dsimp only at step
                         obtain ⟨isym, a', his, step⟩ := bind_ok_2 step;
                         have hp' := (BeamcProofs.CertCheck.StartGrows.instrSym_grows his).1;
                         have hpre := hpre.trans hp';
                         have ht := BeamcProofs.CertCheck.SmfSound.TagsSound.mono_prefix hp' ht;
                         have hz := BeamcProofs.CertCheck.SmfSound.SizesSound.mono_prefix hp' hz;
                         rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨hnov, step⟩;
                         · have hr := ControlFlow.cont.inj (Result.ok_injective step);
                           obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr;
                           exact ⟨hpre, htm, hraw, ht, hz, (hinv.mono_prefix hp').done_true, (fun hd => by cases hd), (fun hd _ => by cases hd), henl⟩
                         · rw [bind_eq_ok] at step; obtain ⟨b1, hb1, step⟩ := step;
                           rw [ite_eq_iff] at step; rcases step with ⟨hpk, step⟩ | ⟨_, step⟩;
                           · rw [ite_eq_iff] at step; rcases step with ⟨hfl, step⟩ | ⟨_, step⟩;
                             · rw [ite_eq_iff] at step; rcases step with ⟨hex, step⟩ | ⟨_, step⟩;
                               · rw [bind_eq_ok] at step; obtain ⟨env', henv', step⟩ := step;
                                 rw [bind_eq_ok] at step; obtain ⟨idx', hidx', step⟩ := step;
                                 have hr := ControlFlow.cont.inj (Result.ok_injective step);
                                 obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr;
                                 have hnov' : a'.overflow = false := Bool.eq_false_iff.mpr hnov;
                                 have hkind' : isym.kind = .Pure := kind_eq_pure hb1 hpk;
                                 have hex' : isym.exit = none := is_none_eq_none hex;
                                 obtain ⟨hden_p, hsm_p, hwf_p⟩ := hpure a1 a' sm1 i1 b _ uses args isym env' idx'
                                   hpre (hsw hdn hp).1 (hsw hdn hp).2 hinv hdn hi1_get hb_get hins_get huses hread his
                                   hnov' hkind' hfl hex' henv' (uadd1_val hidx');
                                 exact ⟨hpre, htm, hraw, ht, hz, by simpa [hdn] using hden_p,
                                   fun _ blk' b' hbi' hb' => by
                                     simp only [hi1_get, Option.some.injEq] at hbi'; subst blk'
                                     simp only [hb_get, Option.some.injEq] at hb'; subst b'
                                     have hlt := (List.getElem?_eq_some_iff.mp hins_get).1
                                     have heq := uadd1_val hidx'
                                     dsimp only at *; omega,
                                   fun _ _ => ⟨hsm_p, hwf_p⟩,
                                   (loop1_env_len henv').trans henl⟩
                               · have hr := ControlFlow.cont.inj (Result.ok_injective step);
                                 obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr;
                                 exact ⟨hpre, htm, hraw, ht, hz, (hinv.mono_prefix hp').done_true, (fun hd => by cases hd), (fun hd _ => by cases hd), henl⟩
                             · have hr := ControlFlow.cont.inj (Result.ok_injective step);
                               obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr;
                               exact ⟨hpre, htm, hraw, ht, hz, (hinv.mono_prefix hp').done_true, (fun hd => by cases hd), (fun hd _ => by cases hd), henl⟩
                           · have hr := ControlFlow.cont.inj (Result.ok_injective step);
                             obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr;
                             exact ⟨hpre, htm, hraw, ht, hz, (hinv.mono_prefix hp').done_true, (fun hd => by cases hd), (fun hd _ => by cases hd), henl⟩)
                · generalize htm_eq : b.term = tm at step
                  cases tm
                  case Jump target args =>
                    rw [bind_eq_ok] at step; obtain ⟨next_blk, hnb_cast, step⟩ := step
                    rw [bind_eq_ok] at step; obtain ⟨i4, hi4, step⟩ := step
                    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                    · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                      obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                      exact ⟨hpre, htm, hraw, ht, hz, hinv.done_true, (fun hd => by cases hd), (fun hd _ => by cases hd), henl⟩
                    · rw [bind_eq_ok] at step; obtain ⟨i6, hi6, step⟩ := step
                      rw [bind_eq_ok] at step; obtain ⟨i7, hi7, step⟩ := step
                      rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨heq_nb, step⟩
                      · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                        obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                        exact ⟨hpre, htm, hraw, ht, hz, hinv.done_true, (fun hd => by cases hd), (fun hd _ => by cases hd), henl⟩
                      · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                        · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                          obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                          exact ⟨hpre, htm, hraw, ht, hz, hinv.done_true, (fun hd => by cases hd), (fun hd _ => by cases hd), henl⟩
                        · rw [bind_eq_ok] at step; obtain ⟨sb, hsb, step⟩ := step
                          rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨heq_len, step⟩
                          · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                            obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                            exact ⟨hpre, htm, hraw, ht, hz, hinv.done_true, (fun hd => by cases hd), (fun hd _ => by cases hd), henl⟩
                          · rw [bind_eq_ok] at step; obtain ⟨vals, hvals, step⟩ := step
                            rw [bind_eq_ok] at step; obtain ⟨v, hv, step⟩ := step
                            rw [bind_eq_ok] at step; obtain ⟨i11, hi11, step⟩ := step
                            rw [bind_eq_ok] at step; obtain ⟨hops1, -, step⟩ := step
                            have hr := ControlFlow.cont.inj (Result.ok_injective step)
                            obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                            have hi4_eq : i4.val = sm1.bi.val + 1 := uadd1_val hi4
                            have hbi_eq : i11.val = sm1.bi.val + 1 := uadd1_val hi11
                            have hi4_i11 : i11 = i4 := UScalar.eq_of_val_eq (by omega)
                            have hnb_get : pc.f_blocks.val[i11.val]? = some i6 := by
                              rw [hi4_i11]
                              have ⟨hlt, heq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi6
                              rw [List.getElem?_eq_getElem hlt, heq]
                            have hnb_val : next_blk.val = target.val := by
                              have := Result.ok_injective hnb_cast
                              rw [← this]; exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize target
                            have hi7_val : i7.val = i6.val := by
                              have := Result.ok_injective hi7
                              rw [← this]; exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize i6
                            have hi6_nb : i6.val = next_blk.val := by
                              have h1 : i7.val = next_blk.val := by simpa using heq_nb
                              omega
                            have hsb_get : f.blocks.val[i6.val]? = some sb := by
                              have ⟨hlt, heq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
                              rw [hi6_nb, List.getElem?_eq_getElem hlt, heq]
                            have hlen_eq : sb.params.val.length = args.val.length := by
                              simpa [bne_iff_ne, alloc.vec.Vec.len] using heq_len
                            have hidx_eq : sm1.idx.val = b.instrs.val.length :=
                              Nat.le_antisymm (hidx hdn i1 b hi1_get hb_get)
                                (by simp [alloc.vec.Vec.len] at hidx_ge; omega)
                            exact ⟨hpre, htm, hraw, ht, hz, by
                              simpa [hdn] using
                                hjump a1 sm1 i1 i6 b sb target args vals v i11
                                  hinv hdn hi1_get hb_get htm_eq hidx_eq hnb_get hsb_get
                                  (by omega) hlen_eq hbi_eq hvals hv,
                              fun _ _ _ _ _ => Nat.zero_le _, fun _ _ => hsw hdn hp,
                              (loop59_env_len hv).trans henl⟩
                  case Branch cond then_bb then_args else_bb else_args =>
                    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                    · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                      obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                      exact ⟨hpre, htm, hraw, ht, hz, hinv.done_true, (fun hd => by cases hd), (fun hd _ => by cases hd), henl⟩
                    · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                      · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                        obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                        exact ⟨hpre, htm, hraw, ht, hz, hinv.done_true, (fun hd => by cases hd), (fun hd _ => by cases hd), henl⟩
                      · rw [bind_eq_ok] at step; obtain ⟨arm, -, step⟩ := step
                        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨harm_le, step⟩
                        · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                          obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                          exact ⟨hpre, htm, hraw, ht, hz, hinv.done_true, (fun hd => by cases hd), (fun hd _ => by cases hd), henl⟩
                        · rw [bind_eq_ok] at step; obtain ⟨i6, hi6_cast, step⟩ := step
                          rw [bind_eq_ok] at step; obtain ⟨cond_node, hcond, step⟩ := step
                          rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨hcne, step⟩
                          · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                            obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                            exact ⟨hpre, htm, hraw, ht, hz, hinv.done_true, (fun hd => by cases hd), (fun hd _ => by cases hd), henl⟩
                          · rw [bind_eq_ok] at step; obtain ⟨d, -, step⟩ := step
                            obtain ⟨b1, ar1', work1', hj, step⟩ := bind_ok_3 step
                            have hjp := BeamcProofs.CertCheck.SmfBridge.justifies_grows hj
                            have hpre := hpre.trans hjp
                            have ht := BeamcProofs.CertCheck.SmfSound.TagsSound.mono_prefix hjp ht
                            have hz := BeamcProofs.CertCheck.SmfSound.SizesSound.mono_prefix hjp hz
                            rw [ite_eq_iff] at step; rcases step with ⟨hjtrue, step⟩ | ⟨_, step⟩
                            · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨hnov, step⟩
                              · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                                exact ⟨hpre, htm, hraw, ht, hz, (hinv.mono_prefix hjp).done_true, (fun hd => by cases hd), (fun hd _ => by cases hd), henl⟩
                              · rw [bind_eq_ok] at step; obtain ⟨b2, hb2, step⟩ := step
                                rw [ite_eq_iff] at step; rcases step with ⟨hb2t, step⟩ | ⟨_, step⟩
                                · have htail_ok : certcheck_mach.smf_tail_ok ar1' f n0 = ok true := by
                                    have : b2 = true := by simpa using hb2t
                                    rwa [this] at hb2
                                  obtain ⟨ar2', st1', smf1', took, hbr, step⟩ := bind_ok_4 step
                                  have hjt : certcheck_mach.path_check.justifies a1 ps px d cond_node (decide (arm = 0#u32)) w1 =
                                      ok (true, ar1', work1') := by
                                    have hb1 : b1 = true := by simpa using hjtrue
                                    rw [hb1] at hj; exact hj
                                  have hwf_j : (BeamcProofs.SsaSym.Ext.absArena ar1').WF :=
                                    absArena_wf_of_frW
                                      (BeamcProofs.RouteB.Checker.JustifiesFrame.wordGrow_justifies
                                        BeamcProofs.RouteB.Checker.JustifiesFrame.gtw_derive_decision hjt)
                                      (hsw hdn hp).2
                                  have harm01 : arm = 0#u32 ∨ arm = 1#u32 := by
                                    have : arm.val ≤ 1 := by
                                      have hnot : ¬ (1 < arm.val) := by simpa using harm_le
                                      omega
                                    have : arm.val = 0 ∨ arm.val = 1 := by omega
                                    rcases this with h0 | h1
                                    · exact .inl (UScalar.eq_of_val_eq h0)
                                    · exact .inr (UScalar.eq_of_val_eq h1)
                                  have hi6_val : i6.val = cond.val := by
                                    have := Result.ok_injective hi6_cast
                                    rw [← this]; exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize cond
                                  have hnov' : ar1'.overflow = false := by simpa using hnov
                                  have hidx_eq : sm1.idx.val = b.instrs.val.length :=
                                    Nat.le_antisymm (hidx hdn i1 b hi1_get hb_get)
                                      (by simp [alloc.vec.Vec.len] at hidx_ge; omega)
                                  have hinv' : ar.nodes.val <+: ar2'.nodes.val ∧ st1'.terms = st0.terms ∧
                                      st1'.raw = st0.raw ∧ TagsSound ar2' st0 ev st1'.tags.val ∧
                                      SizesSound ar2' st0 ev st1'.sizes.val ∧
                                      SmfDenoteAt runtime p m f base entry pc E ar2' smf1' ∧
                                      IdxInBlock f pc smf1' ∧
                                      (smf1'.done = false → p1 = false → ar2'.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena ar2').WF) ∧
                                      smf1'.env.val.length = smf.env.val.length := by
                                    rw [ite_eq_iff] at hbr
                                    rcases hbr with ⟨ha0, hbr⟩ | ⟨ha1, hbr⟩
                                    · rw [bind_eq_ok] at hbr; obtain ⟨i7, hi7c, hbr⟩ := hbr
                                      obtain ⟨t1, a3, s2m, sm2m, htb, hbr⟩ := bind_ok_4 hbr
                                      have hr := Result.ok_injective hbr
                                      obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                                      have hi7v : i7.val = then_bb.val := by
                                        have := Result.ok_injective hi7c
                                        rw [← this]; exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize then_bb
                                      obtain ⟨hp', htm', hraw', ht', hz', hinv_sm, hsw', henl'⟩ :=
                                        htake a1 ar1' s1 sm1 i1 b cond then_bb then_args else_bb else_args
                                          arm i6 cond_node i7 _ d w1 work1' _ _ _ _
                                          hpre (hsw hdn hp).1 hwf_j hinv hdn hi1_get hb_get htm_eq hidx_eq harm01 hi6_val hcond hcne hjt hnov' htail_ok
                                          (by rw [if_pos ha0]; exact ⟨hi7v, rfl⟩)
                                          htm hraw ht hz henl htb
                                      exact ⟨hpre.trans hp', htm', hraw', ht', hz', hinv_sm, smf_take_branch_idxInBlock htb, fun hd _ => hsw' hd, henl'.trans henl⟩
                                    · rw [bind_eq_ok] at hbr; obtain ⟨i7, hi7c, hbr⟩ := hbr
                                      obtain ⟨t1, a3, s2m, sm2m, htb, hbr⟩ := bind_ok_4 hbr
                                      have hr := Result.ok_injective hbr
                                      obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                                      have hi7v : i7.val = else_bb.val := by
                                        have := Result.ok_injective hi7c
                                        rw [← this]; exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize else_bb
                                      obtain ⟨hp', htm', hraw', ht', hz', hinv_sm, hsw', henl'⟩ :=
                                        htake a1 ar1' s1 sm1 i1 b cond then_bb then_args else_bb else_args
                                          arm i6 cond_node i7 _ d w1 work1' _ _ _ _
                                          hpre (hsw hdn hp).1 hwf_j hinv hdn hi1_get hb_get htm_eq hidx_eq harm01 hi6_val hcond hcne hjt hnov' htail_ok
                                          (by rw [if_neg ha1]; exact ⟨hi7v, rfl⟩)
                                          htm hraw ht hz henl htb
                                      exact ⟨hpre.trans hp', htm', hraw', ht', hz', hinv_sm, smf_take_branch_idxInBlock htb, fun hd _ => hsw' hd, henl'.trans henl⟩
                                  rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                                  · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                                    have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                    obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr; simpa [hp] using hinv'
                                  · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                    obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr; simpa [hp] using hinv'
                                · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                  obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                                  exact ⟨hpre, htm, hraw, ht, hz, (hinv.mono_prefix hjp).done_true, (fun hd => by cases hd), (fun hd _ => by cases hd), henl⟩
                            · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                              obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                              exact ⟨hpre, htm, hraw, ht, hz, hinv.mono_prefix hjp, hidx, (fun _ hp' => by cases hp'), henl⟩
                  all_goals
                    have hr := ControlFlow.cont.inj (Result.ok_injective step)
                    obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                    exact ⟨hpre, htm, hraw, ht, hz, hinv.done_true, (fun hd => by cases hd), (fun hd _ => by cases hd), henl⟩
          · nomatch Result.ok_injective step
        · nomatch Result.ok_injective step
      · rw [hp, if_pos rfl] at step; nomatch Result.ok_injective step
    · rw [hdn, if_pos rfl] at step; nomatch Result.ok_injective step
  · rintro ⟨a1, s1, sm1, w1, h1, sp1, p1⟩ r ⟨hpre, htm, hraw, ht, hz, hinv, -⟩ step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0.body at step
    dsimp only at hpre htm hraw ht hz hinv step ⊢
    cases hdn : sm1.done
    · rw [hdn, if_neg Bool.false_ne_true] at step
      cases hp : p1
      · rw [hp, if_neg Bool.false_ne_true] at step
        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
        · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
          · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
            · nomatch Result.ok_injective step
            · rw [bind_eq_ok] at step; obtain ⟨i1, -, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨blk, -, step⟩ := step
              rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
              · nomatch Result.ok_injective step
              · rw [bind_eq_ok] at step; obtain ⟨b, -, step⟩ := step
                rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                · rw [bind_eq_ok] at step; obtain ⟨steps1, -, step⟩ := step
                  rw [bind_eq_ok] at step; obtain ⟨ins, -, step⟩ := step
                  cases ins <;>
                    (repeat' first
                      | (cases (Result.ok_injective step))
                      | (rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩)
                      | (obtain ⟨_, _, -, step⟩ := bind_ok_2 step)
                      | (rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step))
                · generalize b.term = tm at step
                  cases tm <;>
                    (repeat' first
                      | (cases (Result.ok_injective step))
                      | (rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩)
                      | (obtain ⟨_, _, _, _, -, step⟩ := bind_ok_4 step)
                      | (obtain ⟨_, _, _, -, step⟩ := bind_ok_3 step)
                      | (obtain ⟨_, _, -, step⟩ := bind_ok_2 step)
                      | (rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step))
          · have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr
            exact ⟨hpre, htm, hraw, ht, hz, by cases sm1; simp only at hdn; subst hdn; exact hinv⟩
        · have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr
          exact ⟨hpre, htm, hraw, ht, hz, by cases sm1; simp only at hdn; subst hdn; exact hinv⟩
      · rw [hp, if_pos rfl] at step
        have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr
        exact ⟨hpre, htm, hraw, ht, hz, by cases sm1; simp only at hdn; subst hdn; exact hinv⟩
    · rw [hdn, if_pos rfl] at step
      have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr
      exact ⟨hpre, htm, hraw, ht, hz, by cases sm1; simp only at hdn; subst hdn; exact hinv⟩

end BeamcProofs.CertCheck.SmfExecLoop
