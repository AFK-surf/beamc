/-
`facts::check_function`, part 3: the terminator's return claims (`check_term_facts`).
-/
import BeamcProofs.Opt.FactsCheck.Instr

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcCore.Opt.FactsCheckProofs
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bind_eq_ok bmem contains_eq vidx_ok sidx_ok add1_ok cast_usize loop_ind)

theorem rets_idx (facts : opt.facts.Facts) (i : Std.Usize) (v : alloc.vec.Vec VF)
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec VF)) facts.rets i = ok v) :
    v.val = retsOf facts i.val := by
  obtain ⟨hi, rfl⟩ := vidx_ok _ _ _ h
  simp [retsOf, List.getElem?_eq_getElem hi]

theorem all_any_true (s : Slice VF) (h : opt.facts.all_any s = ok true) : ∀ x ∈ s.val, x = .Any := by
  unfold opt.facts.all_any opt.facts.all_any_loop at h
  have key := loop_ind _ (fun (z : Bool × Std.Usize) => s.val.length - z.2.val)
    (fun z => z.1 = true → ∀ j (hj : j < s.val.length), j < z.2.val → s.val[j] = .Any)
    (fun y => y = true → ∀ j (hj : j < s.val.length), s.val[j] = .Any)
    ?_ _ _ (fun _ j _ hj => by simp at hj) h rfl
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact key j hj
  rintro ⟨ok1, k⟩ hi
  simp only at hi
  constructor
  · intro y hy
    simp only [opt.facts.all_any_loop.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      intro e j hj; exact hi e j hj (by simp at hge; omega)
  · intro x' hx'
    simp only [opt.facts.all_any_loop.body] at hx'
    split at hx'
    · rename_i hlt
      rw [bind_eq_ok] at hx'; obtain ⟨vf, hvf, hx'⟩ := hx'
      obtain ⟨hkl, rfl⟩ := sidx_ok _ _ _ hvf
      rw [bind_eq_ok] at hx'; obtain ⟨b, hb, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨ok2, hok2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hk1v := add1_ok _ _ hk1
      refine ⟨fun e j hj hjk => ?_, by simp; omega⟩
      simp only at e hjk
      split at hok2 <;> simp at hok2 <;> subst hok2
      · rename_i hbt
        by_cases ej : j = k.val
        · subst ej
          split at hb <;> simp_all
        · exact hi e j hj (by omega)
      · simp at e
    · simp at hx'

/-- What `check_term_facts` answering `false` guarantees for terminator `t` of function `fi`. -/
def TermOK (p : ssa.SsaProgram) (fi : Nat) (t : ssa.SsaTerm) (facts : opt.facts.Facts) : Prop :=
  match t with
  | .Return vs => ∀ k (hk : k < vs.val.length) (hr : k < (retsOf facts fi).length),
      FactsProofs.leqP (getP (valsOf facts fi) vs.val[k]) (retsOf facts fi)[k] = true
  | .TailCallDirect callee args => callee.val < p.functions.val.length →
      (bmem facts.accepted callee.val = true → ParamsOK p callee.val args.val (valsOf facts fi) facts) ∧
      ∀ k (hr : k < (retsOf facts fi).length),
        FactsProofs.leqP ((retsOf facts callee.val).getD k .Any) (retsOf facts fi)[k] = true
  | .TailCallApply .. | .TailCallFun .. | .TailCallBif .. => ∀ x ∈ retsOf facts fi, x = .Any
  | _ => True

theorem ret_loop_false (fi : Std.Usize) (vs : alloc.vec.Vec ssa.ValId) (facts : opt.facts.Facts)
    (vals : alloc.vec.Vec VF) (bad bad' : opt.facts.Marks)
    (h : opt.facts.check_term_facts_loop0 fi vs facts.rets bad vals false 0#usize = ok (false, bad')) :
    ∀ k (hk : k < vs.val.length) (hr : k < (retsOf facts fi.val).length),
      FactsProofs.leqP (getP vals.val vs.val[k]) (retsOf facts fi.val)[k] = true := by
  unfold opt.facts.check_term_facts_loop0 at h
  have key := mloop _ (fun (s : opt.facts.Marks × Bool × Std.Usize) => s.2.2.val) (fun s => s.2.1)
    (fun (y : Bool × opt.facts.Marks) => y.1) vs.val.length
    (fun j => ∀ (hj : j < vs.val.length) (hr : j < (retsOf facts fi.val).length),
      FactsProofs.leqP (getP vals.val vs.val[j]) (retsOf facts fi.val)[j] = true)
    ?_ ?_ _ _ h rfl
  · intro k hk hr; exact key.2 k (by simp) hk hk hr
  · rintro ⟨b0, m0, k0⟩ y hy
    simp only [opt.facts.check_term_facts_loop0.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy; simp at hge ⊢; omega
  · rintro ⟨b0, m0, k0⟩ s' hs
    simp only [opt.facts.check_term_facts_loop0.body] at hs
    split at hs
    · rename_i hlt
      rw [bind_eq_ok] at hs; obtain ⟨v1, hv1, hs⟩ := hs
      have hv1' := rets_idx _ _ _ hv1
      rw [bind_eq_ok] at hs; obtain ⟨⟨b1, m1⟩, hbm, hs⟩ := hs
      simp only [uncurry_apply_pair] at hs
      rw [bind_eq_ok] at hs; obtain ⟨k1, hk1, hs⟩ := hs
      simp at hs; subst hs
      have hk1v := add1_ok _ _ hk1
      refine ⟨by simp [hk1v], by simpa using hlt, fun hm => ?_⟩
      simp only at hm ⊢
      split at hbm
      · rename_i hlt1
        rw [bind_eq_ok] at hbm; obtain ⟨vi, hvi, hbm⟩ := hbm
        obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hvi
        rw [get_eq, bind_ok] at hbm
        rw [bind_eq_ok] at hbm; obtain ⟨vf1, hvf1, hbm⟩ := hbm
        obtain ⟨hl1, rfl⟩ := vidx_ok _ _ _ hvf1
        rw [FactsProofs.leq_eq, bind_ok] at hbm
        split at hbm
        · rename_i hle; simp at hbm; obtain ⟨rfl, rfl⟩ := hbm
          refine ⟨hm, fun _ hr => ?_⟩
          simp only [deref_val] at hle
          have : (retsOf facts fi.val)[k0.val] = v1.val[k0.val] := by simp [← hv1']
          rw [this]; exact hle
        · rw [bind_eq_ok] at hbm; obtain ⟨_, _, hbm⟩ := hbm; simp at hbm; obtain ⟨-, rfl⟩ := hbm; simp at hm
      · rename_i hge; simp at hbm; obtain ⟨rfl, rfl⟩ := hbm
        refine ⟨hm, fun _ hr => absurd hr ?_⟩
        rw [← hv1']; simpa using hge
    · simp at hs

theorem tail_loop_false (fi c : Std.Usize) (facts : opt.facts.Facts) (m : Bool) (bad bad' : opt.facts.Marks)
    (h : opt.facts.check_term_facts_loop1 fi facts.rets bad m c 0#usize = ok (false, bad')) :
    m = false ∧ ∀ k (hr : k < (retsOf facts fi.val).length),
      FactsProofs.leqP ((retsOf facts c.val).getD k .Any) (retsOf facts fi.val)[k] = true := by
  unfold opt.facts.check_term_facts_loop1 at h
  have key := mloop _ (fun (s : opt.facts.Marks × Bool × Std.Usize) => s.2.2.val) (fun s => s.2.1)
    (fun (y : Bool × opt.facts.Marks) => y.1) (retsOf facts fi.val).length
    (fun j => ∀ (hr : j < (retsOf facts fi.val).length),
      FactsProofs.leqP ((retsOf facts c.val).getD j .Any) (retsOf facts fi.val)[j] = true)
    ?_ ?_ _ _ h rfl
  · exact ⟨key.1, fun k hr => key.2 k (by simp) hr hr⟩
  · rintro ⟨b0, m0, k0⟩ y hy
    simp only [opt.facts.check_term_facts_loop1.body] at hy
    rw [bind_eq_ok] at hy; obtain ⟨v1, hv1, hy⟩ := hy
    have hv1' := rets_idx _ _ _ hv1
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy; simp at hge ⊢; rw [← hv1']; omega
  · rintro ⟨b0, m0, k0⟩ s' hs
    simp only [opt.facts.check_term_facts_loop1.body] at hs
    rw [bind_eq_ok] at hs; obtain ⟨v1, hv1, hs⟩ := hs
    have hv1' := rets_idx _ _ _ hv1
    split at hs
    · rename_i hlt
      rw [bind_eq_ok] at hs; obtain ⟨v2, hv2, hs⟩ := hs
      have hv2' := rets_idx _ _ _ hv2
      rw [bind_eq_ok] at hs; obtain ⟨hv, hhv, hs⟩ := hs
      have hhv' := have_ok _ _ _ hhv
      rw [bind_eq_ok] at hs; obtain ⟨vf, hvf, hs⟩ := hs
      obtain ⟨hl1, rfl⟩ := vidx_ok _ _ _ hvf
      rw [FactsProofs.leq_eq, bind_ok] at hs
      rw [bind_eq_ok] at hs; obtain ⟨⟨b1, m1⟩, hbm, hs⟩ := hs
      simp only [uncurry_apply_pair] at hs
      rw [bind_eq_ok] at hs; obtain ⟨k1, hk1, hs⟩ := hs
      simp at hs; subst hs
      have hk1v := add1_ok _ _ hk1
      refine ⟨by simp [hk1v], by simp; rw [← hv1']; simpa using hlt, fun hm => ?_⟩
      simp only at hm ⊢
      split at hbm
      · rename_i hle; simp at hbm; obtain ⟨rfl, rfl⟩ := hbm
        refine ⟨hm, fun hr => ?_⟩
        have e1 : (retsOf facts fi.val)[k0.val] = v1.val[k0.val] := by simp [← hv1']
        rw [e1, ← hv2', ← hhv']; exact hle
      · rw [bind_eq_ok] at hbm; obtain ⟨_, _, hbm⟩ := hbm; simp at hbm; obtain ⟨-, rfl⟩ := hbm; simp at hm
    · simp at hs

theorem term_false (p : ssa.SsaProgram) (fi : Std.Usize) (t : ssa.SsaTerm) (facts : opt.facts.Facts)
    (bad bad' : opt.facts.Marks) (h : opt.facts.check_term_facts p fi t facts bad = ok (false, bad')) :
    TermOK p fi.val t facts := by
  unfold opt.facts.check_term_facts at h
  rw [bind_eq_ok] at h; obtain ⟨vals, hvals, h⟩ := h
  have hv := vals_idx _ _ _ hvals
  unfold TermOK
  split at h
  · rename_i vs
    have := ret_loop_false _ _ _ _ _ _ h
    rw [hv] at this; exact this
  · trivial
  · trivial
  · rename_i callee args
    simp only [lift, bind_ok, cast_usize] at h
    intro hc
    split at h
    · rw [contains_eq, bind_ok] at h
      rw [bind_eq_ok] at h; obtain ⟨⟨b1, m1⟩, hbm, h⟩ := h
      simp only [uncurry_apply_pair] at h
      obtain ⟨hm, hrets⟩ := tail_loop_false _ _ _ _ _ _ h
      subst hm
      refine ⟨fun hacc => ?_, by simpa using hrets⟩
      simp only [cast_usize, hacc, ite_true] at hbm
      rw [bind_eq_ok] at hbm; obtain ⟨b2, hb2, hbm⟩ := hbm
      split at hbm
      · rename_i hp
        have := params_ok_true _ _ _ _ _ (hp ▸ hb2)
        simp only [deref_val, cast_usize] at this; rw [hv] at this; exact this
      · rw [bind_eq_ok] at hbm; obtain ⟨_, _, hbm⟩ := hbm; simp at hbm
    · rename_i hge; simp at hge; omega
  · trivial
  · trivial
  · trivial
  all_goals
    rw [bind_eq_ok] at h; obtain ⟨rv, hrv, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨b, hb, h⟩ := h
    split at h
    · rename_i hbt
      have := all_any_true _ (hbt ▸ hb)
      simp only [deref_val] at this; rw [rets_idx _ _ _ hrv] at this; exact this
    · rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h; simp at h

end BeamcCore.Opt.FactsCheckProofs
