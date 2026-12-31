/-
  Edge checks of `ssa::verify` on the Aeneas extraction: `check_args_types`,
  `check_edge_args`, `check_switch_edges`, `check_term_edges`.
-/
import BeamcProofs.Ssa.VerifyCommon

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcProofs.Ssa
open BeamcCore.Opt

theorem same_type_true (a b : ssa.ValType) (h : ssa.verify.same_type a b = ok true) : a = b := by
  cases a <;> cases b <;> simp [ssa.verify.same_type, ssa.same_val_type] at h ⊢

/-- An edge to block `t` passing `args`: the block exists, takes as many parameters, and each
argument has its parameter's type. -/
def EdgeOK (f : ssa.SsaFunction) (t : ssa.BlockId) (args : List ssa.ValId) : Prop :=
  ∃ ht : t.val < f.blocks.val.length,
    f.blocks.val[t.val].params.val.length = args.length ∧
    ∀ k (hk : k < args.length) (hk' : k < f.blocks.val[t.val].params.val.length),
      ∃ (ha : args[k].val < f.val_types.val.length)
        (hp : (f.blocks.val[t.val].params.val[k]).val < f.val_types.val.length),
        f.val_types.val[args[k].val] = f.val_types.val[(f.blocks.val[t.val].params.val[k]).val]

/-- Terminator edges are well-formed and a `Branch` condition is a `Bool`. -/
def TermOK (f : ssa.SsaFunction) : ssa.SsaTerm → Prop
  | .Jump t args => EdgeOK f t args.val
  | .Branch c a aa b ba =>
    (∃ hc : c.val < f.val_types.val.length, f.val_types.val[c.val] = .Bool) ∧
      EdgeOK f a aa.val ∧ EdgeOK f b ba.val
  | .Switch _ _ cases d da => (∀ c ∈ cases.val, EdgeOK f c.target c.args.val) ∧ EdgeOK f d da.val
  | _ => True

theorem check_args_types_ok (vt : Slice ssa.ValType) (params args : Slice ssa.ValId)
    (h : ssa.verify.check_args_types vt params args = ok 0#u8) :
    params.val.length = args.val.length ∧
      ∀ k (hk : k < args.val.length) (hk' : k < params.val.length),
        ∃ (ha : args.val[k].val < vt.val.length) (hp : params.val[k].val < vt.val.length),
          vt.val[args.val[k].val] = vt.val[params.val[k].val] := by
  unfold ssa.verify.check_args_types at h
  dsimp only at h
  split at h
  · simp at h; unfold ssa.verify.VERIFY_EDGE_ARITY at h; simp at h
  · rename_i hlen
    have hl : params.val.length = args.val.length := by
      simp at hlen; scalar_tac
    refine ⟨hl, ?_⟩
    unfold ssa.verify.check_args_types_loop at h
    rw [c_ok] at h
    refine loop_ind _ (fun (z : Std.U8 × Std.Usize) => args.val.length - z.2.val)
      (fun z => z.1 = 0#u8 → ∀ k (hk : k < args.val.length) (hk' : k < params.val.length),
        k < z.2.val → ∃ (ha : args.val[k].val < vt.val.length) (hp : params.val[k].val < vt.val.length),
          vt.val[args.val[k].val] = vt.val[params.val[k].val])
      (fun e => e = 0#u8 → ∀ k (hk : k < args.val.length) (hk' : k < params.val.length),
        ∃ (ha : args.val[k].val < vt.val.length) (hp : params.val[k].val < vt.val.length),
          vt.val[args.val[k].val] = vt.val[params.val[k].val]) ?_ _ _
      (fun _ k _ _ hk => by simp at hk) h rfl
    rintro ⟨e1, k⟩ hinv
    simp only at hinv
    constructor
    · intro y hy
      simp only [ssa.verify.check_args_types_loop.body] at hy
      split at hy
      · simp [bind_eq_ok] at hy
      · rename_i hge; simp at hy; subst hy
        intro h0 j hj hj'
        exact hinv h0 j hj hj' (by have := hge; simp at this; omega)
    · intro x' hx'
      simp only [ssa.verify.check_args_types_loop.body] at hx'
      split at hx'
      · rename_i hlt
        rw [bind_eq_ok] at hx'; obtain ⟨va, hva, hx'⟩ := hx'
        obtain ⟨hka, rfl⟩ := sidx_ok _ _ _ hva
        simp only [lift, bind_ok] at hx'
        rw [bind_eq_ok] at hx'; obtain ⟨vp, hvp, hx'⟩ := hx'
        obtain ⟨hkp, rfl⟩ := sidx_ok _ _ _ hvp
        try simp only [lift, bind_ok] at hx'
        rw [bind_eq_ok] at hx'; obtain ⟨e2, he2, hx'⟩ := hx'
        rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
        simp at hx'; subst hx'
        have hk1v := add1_ok _ _ hk1
        refine ⟨fun h0 => ?_, by simp only; omega⟩
        simp only at h0 ⊢
        have step : e1 = 0#u8 ∧ ∃ (ha : args.val[k.val].val < vt.val.length)
            (hp : params.val[k.val].val < vt.val.length),
            vt.val[args.val[k.val].val] = vt.val[params.val[k.val].val] := by
          split at he2
          · simp at he2; subst he2; unfold ssa.verify.VERIFY_EDGE_TYPE at h0; simp at h0
          · rename_i ha
            split at he2
            · simp at he2; subst he2; unfold ssa.verify.VERIFY_EDGE_TYPE at h0; simp at h0
            · rename_i hp
              rw [bind_eq_ok] at he2; obtain ⟨t1, ht1, he2⟩ := he2
              rw [bind_eq_ok] at he2; obtain ⟨t2, ht2, he2⟩ := he2
              obtain ⟨hia, rfl⟩ := sidx_ok _ _ _ ht1
              obtain ⟨hip, rfl⟩ := sidx_ok _ _ _ ht2
              rw [bind_eq_ok] at he2; obtain ⟨bb, hbb, he2⟩ := he2
              cases bb
              · simp at he2; subst he2; unfold ssa.verify.VERIFY_EDGE_TYPE at h0; simp at h0
              · simp at he2; subst he2
                exact ⟨h0, by simpa using hia, by simpa using hip, by simpa using same_type_true _ _ hbb⟩
        refine fun j hj hj' hjk => ?_
        by_cases e : j = k.val
        · subst e; exact step.2
        · exact hinv step.1 j hj hj' (by omega)
      · simp at hx'

theorem check_edge_args_ok (f : ssa.SsaFunction) (t : ssa.BlockId) (args : Slice ssa.ValId)
    (h : ssa.verify.check_edge_args f t args = ok 0#u8) : EdgeOK f t args.val := by
  unfold ssa.verify.check_edge_args at h
  simp only [lift, bind_ok] at h
  split at h
  · simp at h; unfold ssa.verify.VERIFY_EDGE_TARGET at h; simp at h
  · rename_i hlt
    have ht : t.val < f.blocks.val.length := by simp at hlt; scalar_tac
    rw [bind_eq_ok] at h; obtain ⟨sb, hsb, h⟩ := h
    obtain ⟨hsbl, hsbv⟩ := vidx_ok _ _ _ hsb
    subst hsbv
    obtain ⟨hl, hk⟩ := check_args_types_ok _ _ _ h
    simp only [deref_val, cast_usize] at hl hk
    exact ⟨ht, hl, fun k hk1 hk2 => hk k hk1 hk2⟩

theorem check_switch_edges_ok (f : ssa.SsaFunction) (cases : Slice ssa.SwitchCase)
    (h : ssa.verify.check_switch_edges f cases = ok 0#u8) :
    ∀ c ∈ cases.val, EdgeOK f c.target c.args.val := by
  unfold ssa.verify.check_switch_edges ssa.verify.check_switch_edges_loop at h
  rw [c_ok] at h
  refine loop_ind _ (fun (z : Std.U8 × Std.Usize) => cases.val.length - z.2.val)
    (fun z => z.1 = 0#u8 → ∀ j (hj : j < cases.val.length), j < z.2.val →
      EdgeOK f cases.val[j].target cases.val[j].args.val)
    (fun e => e = 0#u8 → ∀ c ∈ cases.val, EdgeOK f c.target c.args.val) ?_ _ _
    (fun _ j _ hj => by simp at hj) h rfl
  rintro ⟨e1, k⟩ hinv
  simp only at hinv
  constructor
  · intro y hy
    simp only [ssa.verify.check_switch_edges_loop.body] at hy
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      intro h0 c hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      exact hinv h0 j hj (by have := hge; simp [Slice.len] at this; scalar_tac)
  · intro x' hx'
    simp only [ssa.verify.check_switch_edges_loop.body] at hx'
    split at hx'
    · rename_i hlt
      have hkl : k.val < cases.val.length := by have := hlt; simp [Slice.len] at this; scalar_tac
      rw [bind_eq_ok] at hx'; obtain ⟨e2, he2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hk1v := add1_ok _ _ hk1
      refine ⟨fun h0 => ?_, by simp only; omega⟩
      simp only at h0 ⊢
      have step : e1 = 0#u8 ∧ ∀ hk : k.val < cases.val.length,
          EdgeOK f cases.val[k.val].target cases.val[k.val].args.val := by
        split at he2
        · rename_i he1
          rw [bind_eq_ok] at he2; obtain ⟨sc, hsc, he2⟩ := he2
          obtain ⟨hkc, rfl⟩ := sidx_ok _ _ _ hsc
          rw [h0] at he2
          exact ⟨by rw [he1, c_ok], fun _ => by simpa only [deref_val] using check_edge_args_ok f _ (alloc.vec.Vec.deref _) he2⟩
        · rename_i he1; simp at he2; subst he2; exact absurd (h0.trans c_ok.symm) he1
      intro j hj hjk
      by_cases e : j = k.val
      · subst e; exact step.2 hj
      · exact hinv step.1 j hj (by omega)
    · simp at hx'

theorem check_term_edges_ok (f : ssa.SsaFunction) (t : ssa.SsaTerm)
    (h : ssa.verify.check_term_edges f t = ok 0#u8) : TermOK f t := by
  cases t with
  | Jump tg args =>
    simp only [ssa.verify.check_term_edges] at h
    simpa only [TermOK, deref_val] using check_edge_args_ok f tg (alloc.vec.Vec.deref _) h
  | Branch c a aa b ba =>
    simp only [ssa.verify.check_term_edges, lift, bind_ok] at h
    split at h
    · simp at h; unfold ssa.verify.VERIFY_BRANCH_COND at h; simp at h
    · rename_i hlt
      have hc : c.val < f.val_types.val.length := by simp at hlt; scalar_tac
      rw [bind_eq_ok] at h; obtain ⟨vt, hvt, h⟩ := h
      obtain ⟨hvtl, rfl⟩ := vidx_ok _ _ _ hvt
      rw [bind_eq_ok] at h; obtain ⟨bb, hbb, h⟩ := h
      cases bb
      · simp at h; unfold ssa.verify.VERIFY_BRANCH_COND at h; simp at h
      · simp only [↓reduceIte] at h
        rw [bind_eq_ok] at h; obtain ⟨e, he, h⟩ := h
        split at h
        · rename_i hne; simp at h; subst h; simp [c_ok] at hne
        · rename_i heq
          have he0 : e = 0#u8 := UScalar.eq_of_val_eq (by simpa [c_ok] using heq)
          subst he0
          exact ⟨⟨hc, by simpa using same_type_true _ _ hbb⟩,
            by simpa only [deref_val] using check_edge_args_ok f _ (alloc.vec.Vec.deref _) he,
            by simpa only [deref_val] using check_edge_args_ok f _ (alloc.vec.Vec.deref _) h⟩
  | Switch v kd cases d da =>
    simp only [ssa.verify.check_term_edges] at h
    rw [bind_eq_ok] at h; obtain ⟨e, he, h⟩ := h
    split at h
    · rename_i hne; simp at h; subst h; simp [c_ok] at hne
    · rename_i heq
      have he0 : e = 0#u8 := UScalar.eq_of_val_eq (by simpa [c_ok] using heq)
      subst he0
      exact ⟨by simpa only [deref_val] using check_switch_edges_ok f (alloc.vec.Vec.deref _) he,
        by simpa only [deref_val] using check_edge_args_ok f _ (alloc.vec.Vec.deref _) h⟩
  | _ => trivial

end BeamcProofs.Ssa
