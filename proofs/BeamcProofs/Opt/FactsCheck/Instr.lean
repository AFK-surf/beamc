/-
`facts::check_function`, part 2: one instruction (`check_instr_facts`).
-/
import BeamcProofs.Opt.FactsCheck.Base

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcCore.Opt.FactsCheckProofs
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bind_eq_ok bmem contains_eq vidx_ok sidx_ok add1_ok cast_usize loop_ind)

/-- The claimed facts of function `i` (empty when out of range). -/
def valsOf (facts : opt.facts.Facts) (i : Nat) : List VF := (facts.vals.val[i]?.map (·.val)).getD []
/-- The claimed return facts of function `i` (empty when out of range). -/
def retsOf (facts : opt.facts.Facts) (i : Nat) : List VF := (facts.rets.val[i]?.map (·.val)).getD []

theorem vals_idx (facts : opt.facts.Facts) (i : Std.Usize) (v : alloc.vec.Vec VF)
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec VF)) facts.vals i = ok v) :
    v.val = valsOf facts i.val := by
  obtain ⟨hi, rfl⟩ := vidx_ok _ _ _ h
  simp [valsOf, List.getElem?_eq_getElem hi]

theorem have_ok (out : alloc.vec.Vec VF) (k : Std.Usize) (x : VF)
    (h : (if k < out.len then alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice VF) out k
      else ok witness.ValFact.Any) = ok x) : x = out.val.getD k.val .Any := by
  split at h
  · obtain ⟨hi, rfl⟩ := vidx_ok _ _ _ h
    simp [List.getD, List.getElem?_eq_getElem hi]
  · rename_i hk
    simp at h hk; subst h
    simp [List.getD, List.getElem?_eq_none hk]

/-- What `check_instr_facts` answering `false` guarantees for instruction `ins` of function
`fi`: the facts `transfer` computes for its definitions are below their claims (when `fi`
is accepted), and a direct call to an accepted function passes arguments within the
callee's parameter claims. -/
def InstrOK (p : ssa.SsaProgram) (fi : Nat) (ins : ssa.SsaInstr) (facts : opt.facts.Facts) : Prop :=
  ∃ f vals out ds, p.functions.val[fi]? = some f ∧ facts.vals.val[fi]? = some vals ∧
    opt.facts.transfer f (alloc.vec.Vec.deref p.literals) ins (alloc.vec.Vec.deref vals)
      (alloc.vec.Vec.deref facts.rets) (alloc.vec.Vec.new VF) = ok out ∧
    opt.ir.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok ds ∧
    (bmem facts.accepted fi → ∀ k (hk : k < ds.val.length),
      FactsProofs.leqP (out.val.getD k .Any) (getP vals.val ds.val[k]) = true) ∧
    (∀ dsts callee args x, ins = .CallDirect dsts callee args x →
      callee.val < p.functions.val.length → bmem facts.accepted callee.val = true →
      ParamsOK p callee.val args.val vals.val facts)

theorem instr_loop_false (fi : Std.Usize) (bs : opt.util.BitSet) (vals out : alloc.vec.Vec VF)
    (ds : alloc.vec.Vec ssa.ValId) (bad bad' : opt.facts.Marks)
    (h : opt.facts.check_instr_facts_loop fi bs bad vals false out ds 0#usize = ok (bad', false)) :
    bmem bs fi.val → ∀ k (hk : k < ds.val.length),
      FactsProofs.leqP (out.val.getD k .Any) (getP vals.val ds.val[k]) = true := by
  unfold opt.facts.check_instr_facts_loop at h
  have key := mloop _ (fun (s : opt.facts.Marks × Bool × Std.Usize) => s.2.2.val) (fun s => s.2.1)
    (fun (y : opt.facts.Marks × Bool) => y.2) ds.val.length
    (fun j => ∀ hj : j < ds.val.length, bmem bs fi.val →
      FactsProofs.leqP (out.val.getD j .Any) (getP vals.val ds.val[j]) = true)
    ?_ ?_ _ _ h rfl
  · intro hb k hk; exact key.2 k (by simp) hk hk hb
  · rintro ⟨b0, m0, k0⟩ y hy
    simp only [opt.facts.check_instr_facts_loop.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy; simp at hge ⊢; omega
  · rintro ⟨b0, m0, k0⟩ s' hs
    simp only [opt.facts.check_instr_facts_loop.body] at hs
    split at hs
    · rename_i hlt
      rw [bind_eq_ok] at hs; obtain ⟨hv, hhv, hs⟩ := hs
      have hhv' := have_ok _ _ _ hhv
      rw [bind_eq_ok] at hs; obtain ⟨vi, hvi, hs⟩ := hs
      obtain ⟨hkl, rfl⟩ := vidx_ok _ _ _ hvi
      rw [get_eq, bind_ok, FactsProofs.leq_eq, bind_ok] at hs
      rw [bind_eq_ok] at hs; obtain ⟨⟨b1, m1⟩, hbm, hs⟩ := hs
      simp only [deref_val] at hbm
      simp only [uncurry_apply_pair] at hs
      rw [bind_eq_ok] at hs; obtain ⟨k1, hk1, hs⟩ := hs
      simp at hs; subst hs
      have hk1v := add1_ok _ _ hk1
      refine ⟨by simp [hk1v], by simpa using hkl, fun hm => ?_⟩
      simp only at hm ⊢
      split at hbm
      · rename_i hle; simp at hbm; obtain ⟨rfl, rfl⟩ := hbm
        exact ⟨hm, fun _ _ => hhv' ▸ hle⟩
      · rename_i hle
        rw [contains_eq, bind_ok] at hbm
        split at hbm
        · rename_i hb; rw [bind_eq_ok] at hbm; obtain ⟨_, _, hbm⟩ := hbm; simp at hbm; simp [hbm.2] at hm
        · rename_i hb; simp at hbm; obtain ⟨rfl, rfl⟩ := hbm
          exact ⟨hm, fun _ hb' => absurd hb' (by simpa using hb)⟩
    · simp at hs

theorem instr_false (p : ssa.SsaProgram) (fi : Std.Usize) (ins : ssa.SsaInstr) (facts : opt.facts.Facts)
    (bad bad' : opt.facts.Marks) (h : opt.facts.check_instr_facts p fi ins facts bad = ok (false, bad')) :
    InstrOK p fi.val ins facts := by
  unfold opt.facts.check_instr_facts at h
  rw [bind_eq_ok] at h; obtain ⟨f, hf, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨vals, hvals, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨out, hout, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨ds, hds, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨⟨bad1, marked⟩, hl, h⟩ := h
  simp only [uncurry_apply_pair] at h
  obtain ⟨hfl, rfl⟩ := vidx_ok _ _ _ hf
  obtain ⟨hvl, rfl⟩ := vidx_ok _ _ _ hvals
  have hm : marked = false ∧ (∀ dsts callee args x, ins = .CallDirect dsts callee args x →
      callee.val < p.functions.val.length → bmem facts.accepted callee.val = true →
      ParamsOK p callee.val args.val (facts.vals.val[fi.val]).val facts) := by
    split at h
    all_goals try (simp at h; exact ⟨h.1, fun _ _ _ _ e => by cases e⟩)
    rename_i dsts callee args x
    simp only [lift, bind_ok, cast_usize] at h
    split at h
    · rename_i hc
      rw [contains_eq, bind_ok] at h
      split at h
      · rename_i hb
        rw [bind_eq_ok] at h; obtain ⟨b1, hb1, h⟩ := h
        split at h
        · rename_i hp; simp at h
          refine ⟨h.1, fun d c a y e _ hacc => ?_⟩
          cases e
          have := params_ok_true _ _ _ _ _ (hp ▸ hb1)
          simpa using this
        · rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h; simp at h
      · rename_i hb; simp at h
        refine ⟨h.1, fun d c a y e _ hacc => ?_⟩
        cases e; simp at hb; simp [hb] at hacc
    · rename_i hc; simp at h
      refine ⟨h.1, fun d c a y e hlt _ => ?_⟩
      cases e; simp at hc; omega
  obtain ⟨rfl, hcall⟩ := hm
  exact ⟨_, _, out, ds, List.getElem?_eq_getElem hfl, List.getElem?_eq_getElem hvl, hout, hds,
    instr_loop_false _ _ _ _ _ _ _ hl, hcall⟩

end BeamcCore.Opt.FactsCheckProofs
