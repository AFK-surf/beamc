/-
`facts::check_function`, part 4: the refined normal edges of a block (`check_edges`).
-/
import BeamcProofs.Opt.FactsCheck.Base

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcCore.Opt.FactsCheckProofs
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bind_eq_ok bmem contains_eq vidx_ok sidx_ok add1_ok cast_usize loop_ind)

/-- The arguments arm `arm` of terminator `t` passes (`ir::arm_args`, empty when none). -/
def armArgs (t : ssa.SsaTerm) (arm : Std.U32) : List ssa.ValId :=
  match t with
  | .Jump _ args => if arm = opt.ir.ARM_JUMP then args.val else []
  | .Branch _ _ ta _ ea => if arm = opt.ir.ARM_THEN then ta.val else if arm = opt.ir.ARM_ELSE then ea.val else []
  | .Switch _ _ cases _ da =>
    if arm = opt.ir.ARM_DEFAULT then da.val
    else if opt.ir.ARM_CASE0 ≤ arm then ((cases.val[arm.val - opt.ir.ARM_CASE0.val]?).map (·.args.val)).getD []
    else []
  | _ => []

theorem no_args_true (f : ssa.SsaFunction) (target : Std.Usize) (rf : opt.facts.EdgeRefine) (vals : Slice VF)
    (h : opt.facts.no_args_edge_ok f target rf vals = ok true) : EdgeOK f target.val [] (some rf) vals := by
  unfold opt.facts.no_args_edge_ok at h
  have := edge_ok_true _ _ _ _ _ h
  simpa [alloc.vec.Vec.new] using this

theorem arm_edge_ok_true (f : ssa.SsaFunction) (t : ssa.SsaTerm) (arm : Std.U32) (target : Std.Usize)
    (rf : opt.facts.EdgeRefine) (vals : Slice VF) (h : opt.facts.arm_edge_ok f t arm target rf vals = ok true) :
    EdgeOK f target.val (armArgs t arm) (some rf) vals := by
  unfold opt.facts.arm_edge_ok at h
  unfold armArgs
  split at h
  all_goals try (simp only; exact no_args_true _ _ _ _ h)
  · split at h
    · rename_i e; simp only [e, ite_true]; simpa using edge_ok_true _ _ _ _ _ h
    · rename_i e; simp only [e, ite_false]; exact no_args_true _ _ _ _ h
  · split at h
    · rename_i e; simp only [e, ite_true]; simpa using edge_ok_true _ _ _ _ _ h
    · rename_i e; simp only [e, ite_false]
      split at h
      · rename_i e2; simp only [e2, ite_true]; simpa using edge_ok_true _ _ _ _ _ h
      · rename_i e2; simp only [e2, ite_false]; exact no_args_true _ _ _ _ h
  · rename_i c0 c1 cases c3 da
    split at h
    · rename_i e; simp only [e, ite_true]; simpa using edge_ok_true _ _ _ _ _ h
    · rename_i e; simp only [e, ite_false]
      split at h
      · rename_i e2
        have e2' : opt.ir.ARM_CASE0 ≤ arm := by simpa using e2
        simp only [e2', ite_true]
        rw [bind_eq_ok] at h; obtain ⟨i, hi, h⟩ := h
        have hiv : i.val = arm.val - opt.ir.ARM_CASE0.val := by
          have := UScalar.sub_equiv arm opt.ir.ARM_CASE0
          rw [hi] at this; simp at this; omega
        simp only [lift, bind_ok] at h
        split at h
        · rename_i hlt
          rw [bind_eq_ok] at h; obtain ⟨sc, hsc, h⟩ := h
          obtain ⟨hl, rfl⟩ := vidx_ok _ _ _ hsc
          simp only [cast_usize] at hl ⊢
          rw [← hiv, List.getElem?_eq_getElem (by simpa using hl)]
          simpa using edge_ok_true _ _ _ _ _ h
        · rename_i hge
          have : cases.val.length ≤ arm.val - opt.ir.ARM_CASE0.val := by simp at hge; omega
          rw [List.getElem?_eq_none this]; exact no_args_true _ _ _ _ h
      · rename_i e2
        have e2' : ¬ opt.ir.ARM_CASE0 ≤ arm := by simpa using e2
        simp only [e2', ite_false]; exact no_args_true _ _ _ _ h

/-- What `check_edges` answering `false` guarantees for terminator `t` of function `f`:
every arm whose refinement is feasible passes, refined, facts within the target's
parameter claims. -/
def EdgesOK (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite) (vals : Slice VF) (t : ssa.SsaTerm) : Prop :=
  ∃ arms, opt.ir.term_arms t (alloc.vec.Vec.new (Std.U32 × ssa.BlockId)) = ok arms ∧
    ∀ k (hk : k < arms.val.length), ∃ rf, opt.facts.refine_arm f defs vals t arms.val[k].1 = ok rf ∧
      (rf.feasible = true → EdgeOK f arms.val[k].2.val (armArgs t arms.val[k].1) (some rf) vals)

theorem edges_false (f : ssa.SsaFunction) (fi : Std.Usize) (t : ssa.SsaTerm) (defs : Slice opt.cfg.DefSite)
    (vals : Slice VF) (bad bad' : opt.facts.Marks)
    (h : opt.facts.check_edges f fi t defs vals bad = ok (false, bad')) : EdgesOK f defs vals t := by
  unfold opt.facts.check_edges at h
  rw [bind_eq_ok] at h; obtain ⟨arms, harms, h⟩ := h
  refine ⟨arms, harms, ?_⟩
  unfold opt.facts.check_edges_loop at h
  have key := mloop _ (fun (s : opt.facts.Marks × Bool × Std.Usize) => s.2.2.val) (fun s => s.2.1)
    (fun (y : Bool × opt.facts.Marks) => y.1) arms.val.length
    (fun j => ∀ (hj : j < arms.val.length), ∃ rf, opt.facts.refine_arm f defs vals t arms.val[j].1 = ok rf ∧
      (rf.feasible = true → EdgeOK f arms.val[j].2.val (armArgs t arms.val[j].1) (some rf) vals))
    ?_ ?_ _ _ h rfl
  · intro k hk; exact key.2 k (by simp) hk hk
  · rintro ⟨b0, m0, k0⟩ y hy
    simp only [opt.facts.check_edges_loop.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy; simp at hge ⊢; omega
  · rintro ⟨b0, m0, k0⟩ s' hs
    simp only [opt.facts.check_edges_loop.body] at hs
    split at hs
    · rename_i hlt
      rw [bind_eq_ok] at hs; obtain ⟨⟨arm, tb⟩, ha, hs⟩ := hs
      obtain ⟨hkl, ha'⟩ := vidx_ok _ _ _ ha
      simp only [uncurry_apply_pair] at hs
      rw [bind_eq_ok] at hs; obtain ⟨rf, hrf, hs⟩ := hs
      rw [bind_eq_ok] at hs; obtain ⟨⟨b1, m1⟩, hbm, hs⟩ := hs
      simp only [uncurry_apply_pair] at hs
      rw [bind_eq_ok] at hs; obtain ⟨k1, hk1, hs⟩ := hs
      simp at hs; subst hs
      have hk1v := add1_ok _ _ hk1
      refine ⟨by simp [hk1v], hkl, fun hm => ?_⟩
      simp only at hm ⊢
      have e1 : arms.val[k0.val].1 = arm := by rw [← ha']
      have e2 : arms.val[k0.val].2 = tb := by rw [← ha']
      split at hbm
      · rename_i hfe
        simp only [lift, bind_ok] at hbm
        rw [bind_eq_ok] at hbm; obtain ⟨b, hb, hbm⟩ := hbm
        split at hbm
        · rename_i hbt; simp at hbm; obtain ⟨rfl, rfl⟩ := hbm
          refine ⟨hm, fun _ => ⟨rf, e1 ▸ hrf, fun _ => ?_⟩⟩
          rw [e1, e2]
          have := arm_edge_ok_true _ _ _ _ _ _ (hbt ▸ hb)
          simpa [cast_usize] using this
        · rw [bind_eq_ok] at hbm; obtain ⟨_, _, hbm⟩ := hbm; simp at hbm; obtain ⟨-, rfl⟩ := hbm; simp at hm
      · rename_i hfe; simp at hbm; obtain ⟨rfl, rfl⟩ := hbm
        exact ⟨hm, fun _ => ⟨rf, e1 ▸ hrf, fun e => absurd e hfe⟩⟩
    · simp at hs

end BeamcCore.Opt.FactsCheckProofs
