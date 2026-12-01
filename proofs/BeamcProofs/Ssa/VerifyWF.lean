/-
  **Structural soundness of `ssa::verify`.** If `verify_function` accepts a CoreSSA function
  (`verify_code f = ok VERIFY_OK`, extracted by Aeneas), then
  * it has blocks, and block `b` has id `b`;
  * the entry block's parameters are the function arguments, with the declared types;
  * every terminator edge targets an existing block with exactly as many parameters as
    arguments, each argument typed like its parameter, and a `Branch` condition is a `Bool`
    (`TermOK`);
  * every mid-block (exceptional / failure / overflow / timeout) edge targets an existing block
    without parameters (`ExcOK`).
-/
import BeamcProofs.Ssa.VerifyEdges

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcProofs.Ssa
open BeamcCore.Opt

/-- A mid-block edge of `ins` targets an existing block without parameters. -/
def ExcOK (f : ssa.SsaFunction) (ins : ssa.SsaInstr) : Prop :=
  ∀ t, edgeOf ins = some t → ∃ ht : t.val < f.blocks.val.length, f.blocks.val[t.val].params.val = []

/-- Header: blocks exist, ids are dense, entry parameters are the typed arguments. -/
def HeaderOK (f : ssa.SsaFunction) : Prop :=
  ∃ h0 : 0 < f.blocks.val.length,
    (∀ b (hb : b < f.blocks.val.length), f.blocks.val[b].id.val = b) ∧
    f.blocks.val[0].params.val.length = f.arity.val ∧ f.param_types.val.length = f.arity.val ∧
    ∀ k (hk : k < f.blocks.val[0].params.val.length) (hk' : k < f.param_types.val.length),
      ∃ hv : (f.blocks.val[0].params.val[k]).val < f.val_types.val.length,
        f.val_types.val[(f.blocks.val[0].params.val[k]).val] = f.param_types.val[k]

/-- Everything `verify_function` guarantees structurally. -/
def StructOK (f : ssa.SsaFunction) : Prop :=
  HeaderOK f ∧ ∀ b (hb : b < f.blocks.val.length),
    TermOK f f.blocks.val[b].term ∧
    ∀ i (hi : i < f.blocks.val[b].instrs.val.length), ExcOK f f.blocks.val[b].instrs.val[i]

theorem ne_ok_false {e : Std.U8} (h : (e != ssa.verify.VERIFY_OK) = true) (h0 : e = 0#u8) : False := by
  subst h0; simp [c_ok] at h

theorem eq_of_not_ne {e : Std.U8} (h : ¬ (e != ssa.verify.VERIFY_OK) = true) : e = 0#u8 :=
  UScalar.eq_of_val_eq (by simpa [c_ok] using h)

theorem check_instr_uses_ok (f : ssa.SsaFunction) (g : ssa.verify.SegGraph) (d : ssa.verify.DomInfo)
    (b i : Std.Usize) (h : ssa.verify.check_instr_uses f g d b i = ok 0#u8) :
    ∃ (hb : b.val < f.blocks.val.length) (hi : i.val < f.blocks.val[b.val].instrs.val.length),
      ExcOK f f.blocks.val[b.val].instrs.val[i.val] := by
  unfold ssa.verify.check_instr_uses at h
  rw [bind_eq_ok] at h; obtain ⟨sb, hsb, h⟩ := h
  obtain ⟨hb, rfl⟩ := vidx_ok _ _ _ hsb
  rw [bind_eq_ok] at h; obtain ⟨ins, hins, h⟩ := h
  obtain ⟨hi, rfl⟩ := vidx_ok _ _ _ hins
  refine ⟨hb, hi, ?_⟩
  rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨e, -, h⟩ := h
  split at h
  · simp at h; subst h; rename_i hne; exact (ne_ok_false hne rfl).elim
  · rw [instr_edge_eq, bind_ok] at h
    intro t ht
    rw [ht] at h
    simp only [lift, bind_ok] at h
    split at h
    · simp at h; unfold ssa.verify.VERIFY_EXC_EDGE_PARAMS at h; simp at h
    · rename_i hlt
      have htl : t.val < f.blocks.val.length := by simp at hlt; scalar_tac
      rw [bind_eq_ok] at h; obtain ⟨sb1, hsb1, h⟩ := h
      obtain ⟨hsl, rfl⟩ := vidx_ok _ _ _ hsb1
      simp only [alloc.vec.Vec.is_empty, bind_ok] at h
      split at h
      · rename_i hemp
        refine ⟨htl, ?_⟩
        have : (f.blocks.val[t.val].params.val).length = 0 := by simpa using hemp
        exact List.eq_nil_of_length_eq_zero this
      · simp at h; unfold ssa.verify.VERIFY_EXC_EDGE_PARAMS at h; simp at h

theorem check_block_uses_ok (f : ssa.SsaFunction) (g : ssa.verify.SegGraph) (d : ssa.verify.DomInfo)
    (b : Std.Usize) (hb : b.val < f.blocks.val.length)
    (h : ssa.verify.check_block_uses f g d b = ok 0#u8) :
    TermOK f f.blocks.val[b.val].term ∧
      ∀ i (hi : i < f.blocks.val[b.val].instrs.val.length), ExcOK f f.blocks.val[b.val].instrs.val[i] := by
  unfold ssa.verify.check_block_uses at h
  rw [bind_eq_ok] at h; obtain ⟨r, hr, h⟩ := h
  -- the loop returns the fields of `f` and its error code
  have hloop : r = (f.id, f.mod_atom, f.fun_atom, f.arity, f.conv, f.param_types, f.ret_types,
      f.blocks, f.val_types, r.2.2.2.2.2.2.2.2.2) ∧ (r.2.2.2.2.2.2.2.2.2 = 0#u8 →
      ∀ i (hi : i < f.blocks.val[b.val].instrs.val.length), ExcOK f f.blocks.val[b.val].instrs.val[i]) := by
    unfold ssa.verify.check_block_uses_loop at hr
    rw [c_ok] at hr
    refine loop_ind _ (fun (z : Std.U8 × Std.Usize) => f.blocks.val[b.val].instrs.val.length - z.2.val)
      (fun z => z.1 = 0#u8 → ∀ i (hi : i < f.blocks.val[b.val].instrs.val.length), i < z.2.val →
        ExcOK f f.blocks.val[b.val].instrs.val[i])
      (fun r => r = (f.id, f.mod_atom, f.fun_atom, f.arity, f.conv, f.param_types, f.ret_types,
        f.blocks, f.val_types, r.2.2.2.2.2.2.2.2.2) ∧ (r.2.2.2.2.2.2.2.2.2 = 0#u8 →
        ∀ i (hi : i < f.blocks.val[b.val].instrs.val.length), ExcOK f f.blocks.val[b.val].instrs.val[i]))
      ?_ _ _ (fun _ i _ hi => by simp at hi) hr
    rintro ⟨e1, k⟩ hinv
    simp only at hinv
    constructor
    · intro y hy
      simp only [ssa.verify.check_block_uses_loop.body] at hy
      rw [bind_eq_ok] at hy; obtain ⟨sb, hsb, hy⟩ := hy
      obtain ⟨hbl, rfl⟩ := vidx_ok _ _ _ hsb
      split at hy
      · simp [bind_eq_ok] at hy
      · rename_i hge; simp at hy; subst hy
        refine ⟨rfl, fun h0 i hi => hinv h0 i hi ?_⟩
        have := hge; simp at this; scalar_tac
    · intro x' hx'
      simp only [ssa.verify.check_block_uses_loop.body] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨sb, hsb, hx'⟩ := hx'
      obtain ⟨hbl, rfl⟩ := vidx_ok _ _ _ hsb
      split at hx'
      · rename_i hlt
        have hkl : k.val < f.blocks.val[b.val].instrs.val.length := by
          have := hlt; simp at this; scalar_tac
        rw [bind_eq_ok] at hx'; obtain ⟨e2, he2, hx'⟩ := hx'
        rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
        simp at hx'; subst hx'
        have hk1v := add1_ok _ _ hk1
        refine ⟨fun h0 => ?_, by simp only; omega⟩
        simp only at h0 ⊢
        have step : e1 = 0#u8 ∧ ExcOK f f.blocks.val[b.val].instrs.val[k.val] := by
          split at he2
          · rename_i he1
            rw [h0] at he2
            obtain ⟨_, _, hx⟩ := check_instr_uses_ok _ _ _ _ _ he2
            exact ⟨by rw [he1, c_ok], hx⟩
          · rename_i he1; simp at he2; subst he2; exact absurd (h0.trans c_ok.symm) he1
        intro i hi hik
        by_cases e : i = k.val
        · subst e; exact step.2
        · exact hinv step.1 i hi (by omega)
      · simp at hx'
  obtain ⟨hreq, hexc⟩ := hloop
  obtain ⟨fi, mi, fa, ar, cc, pt, rt, bl, vt, e⟩ := r
  simp only [Prod.mk.injEq] at hreq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := hreq
  simp only at hexc
  change (if (e != ssa.verify.VERIFY_OK) = true then ok e else _) = ok 0#u8 at h
  split at h
  · rename_i hne; simp at h; subst h; exact (ne_ok_false hne rfl).elim
  · rename_i heq
    have he0 := eq_of_not_ne heq
    refine ⟨?_, hexc he0⟩
    rw [bind_eq_ok] at h; obtain ⟨blk, hblk, h⟩ := h
    obtain ⟨hbl, rfl⟩ := vidx_ok _ _ _ hblk
    rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨e1, -, h⟩ := h
    split at h
    · rename_i hne; simp at h; subst h; exact (ne_ok_false hne rfl).elim
    · exact check_term_edges_ok f _ h

theorem check_all_uses_ok (f : ssa.SsaFunction) (g : ssa.verify.SegGraph) (d : ssa.verify.DomInfo)
    (h : ssa.verify.check_all_uses f g d = ok 0#u8) :
    ∀ b (hb : b < f.blocks.val.length), TermOK f f.blocks.val[b].term ∧
      ∀ i (hi : i < f.blocks.val[b].instrs.val.length), ExcOK f f.blocks.val[b].instrs.val[i] := by
  unfold ssa.verify.check_all_uses ssa.verify.check_all_uses_loop at h
  rw [c_ok] at h
  refine loop_ind _ (fun (z : Std.U8 × Std.Usize) => f.blocks.val.length - z.2.val)
    (fun z => z.1 = 0#u8 → ∀ b (hb : b < f.blocks.val.length), b < z.2.val →
      TermOK f f.blocks.val[b].term ∧
      ∀ i (hi : i < f.blocks.val[b].instrs.val.length), ExcOK f f.blocks.val[b].instrs.val[i])
    (fun e => e = 0#u8 → ∀ b (hb : b < f.blocks.val.length), TermOK f f.blocks.val[b].term ∧
      ∀ i (hi : i < f.blocks.val[b].instrs.val.length), ExcOK f f.blocks.val[b].instrs.val[i])
    ?_ _ _ (fun _ b _ hb => by simp at hb) h rfl
  rintro ⟨e1, k⟩ hinv
  simp only at hinv
  constructor
  · intro y hy
    simp only [ssa.verify.check_all_uses_loop.body] at hy
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      exact fun h0 b hb => hinv h0 b hb (by have := hge; simp at this; scalar_tac)
  · intro x' hx'
    simp only [ssa.verify.check_all_uses_loop.body] at hx'
    split at hx'
    · rename_i hlt
      have hkl : k.val < f.blocks.val.length := by have := hlt; simp at this; scalar_tac
      rw [bind_eq_ok] at hx'; obtain ⟨e2, he2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hk1v := add1_ok _ _ hk1
      refine ⟨fun h0 => ?_, by simp only; omega⟩
      simp only at h0 ⊢
      have step : e1 = 0#u8 ∧ TermOK f f.blocks.val[k.val].term ∧
          ∀ i (hi : i < f.blocks.val[k.val].instrs.val.length), ExcOK f f.blocks.val[k.val].instrs.val[i] := by
        split at he2
        · rename_i he1
          rw [h0] at he2
          exact ⟨by rw [he1, c_ok], check_block_uses_ok _ _ _ _ hkl he2⟩
        · rename_i he1; simp at he2; subst he2; exact absurd (h0.trans c_ok.symm) he1
      intro b hb hbk
      by_cases e : b = k.val
      · subst e; exact step.2
      · exact hinv step.1 b hb (by omega)
    · simp at hx'

theorem check_entry_types_ok (vt pt : Slice ssa.ValType) (params : Slice ssa.ValId)
    (h : ssa.verify.check_entry_types vt pt params = ok 0#u8) :
    ∀ k (hk : k < params.val.length) (hk' : k < pt.val.length),
      ∃ hv : params.val[k].val < vt.val.length, vt.val[params.val[k].val] = pt.val[k] := by
  unfold ssa.verify.check_entry_types ssa.verify.check_entry_types_loop at h
  rw [c_ok] at h
  refine loop_ind _ (fun (z : Std.U8 × Std.Usize) => params.val.length - z.2.val)
    (fun z => z.1 = 0#u8 → ∀ k (hk : k < params.val.length) (hk' : k < pt.val.length), k < z.2.val →
      ∃ hv : params.val[k].val < vt.val.length, vt.val[params.val[k].val] = pt.val[k])
    (fun e => e = 0#u8 → ∀ k (hk : k < params.val.length) (hk' : k < pt.val.length),
      ∃ hv : params.val[k].val < vt.val.length, vt.val[params.val[k].val] = pt.val[k]) ?_ _ _
    (fun _ k _ _ hk => by simp at hk) h rfl
  rintro ⟨e1, k⟩ hinv
  simp only at hinv
  constructor
  · intro y hy
    simp only [ssa.verify.check_entry_types_loop.body] at hy
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      exact fun h0 j hj hj' => hinv h0 j hj hj' (by have := hge; simp [Slice.len] at this; scalar_tac)
  · intro x' hx'
    simp only [ssa.verify.check_entry_types_loop.body] at hx'
    split at hx'
    · rename_i hlt
      have hkl : k.val < params.val.length := by have := hlt; simp [Slice.len] at this; scalar_tac
      rw [bind_eq_ok] at hx'; obtain ⟨vi, hvi, hx'⟩ := hx'
      obtain ⟨hki, rfl⟩ := sidx_ok _ _ _ hvi
      simp only [lift, bind_ok] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨e2, he2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hk1v := add1_ok _ _ hk1
      refine ⟨fun h0 => ?_, by simp only; omega⟩
      simp only at h0 ⊢
      have step : e1 = 0#u8 ∧ ∀ hk' : k.val < pt.val.length,
          ∃ hv : params.val[k.val].val < vt.val.length, vt.val[params.val[k.val].val] = pt.val[k.val] := by
        split at he2
        · simp at he2; subst he2; unfold ssa.verify.VERIFY_ENTRY_TYPE at h0; simp at h0
        · rename_i hv
          rw [bind_eq_ok] at he2; obtain ⟨t1, ht1, he2⟩ := he2
          rw [bind_eq_ok] at he2; obtain ⟨t2, ht2, he2⟩ := he2
          obtain ⟨hia, rfl⟩ := sidx_ok _ _ _ ht1
          obtain ⟨hip, rfl⟩ := sidx_ok _ _ _ ht2
          rw [bind_eq_ok] at he2; obtain ⟨bb, hbb, he2⟩ := he2
          cases bb
          · simp at he2; subst he2; unfold ssa.verify.VERIFY_ENTRY_TYPE at h0; simp at h0
          · simp at he2; subst he2
            exact ⟨h0, fun _ => ⟨by simpa using hia, by simpa using same_type_true _ _ hbb⟩⟩
      intro j hj hj' hjk
      by_cases e : j = k.val
      · subst e; exact step.2 hj'
      · exact hinv step.1 j hj hj' (by omega)
    · simp at hx'

theorem check_header_ok (f : ssa.SsaFunction) (h : ssa.verify.check_header f = ok 0#u8) :
    HeaderOK f := by
  unfold ssa.verify.check_header at h
  simp only [alloc.vec.Vec.is_empty, bind_ok] at h
  split at h
  · simp at h; unfold ssa.verify.VERIFY_NO_BLOCKS at h; simp at h
  · rename_i hne
    have h0 : 0 < f.blocks.val.length := by
      have : f.blocks.val.length ≠ 0 := by simpa using hne
      omega
    rw [bind_eq_ok] at h; obtain ⟨e, he, h⟩ := h
    split at h
    · rename_i hne; simp at h; subst h; exact (ne_ok_false hne rfl).elim
    · rename_i heq
      have he0 := eq_of_not_ne heq
      -- block ids
      have hids : ∀ b (hb : b < f.blocks.val.length), f.blocks.val[b].id.val = b := by
        unfold ssa.verify.check_header_loop at he
        rw [c_ok] at he
        refine loop_ind _ (fun (z : Std.U8 × Std.Usize) => f.blocks.val.length - z.2.val)
          (fun z => z.1 = 0#u8 → ∀ b (hb : b < f.blocks.val.length), b < z.2.val →
            f.blocks.val[b].id.val = b)
          (fun e => e = 0#u8 → ∀ b (hb : b < f.blocks.val.length), f.blocks.val[b].id.val = b)
          ?_ _ _ (fun _ b _ hb => by simp at hb) he he0
        rintro ⟨e1, k⟩ hinv
        simp only at hinv
        constructor
        · intro y hy
          simp only [ssa.verify.check_header_loop.body] at hy
          split at hy
          · simp [bind_eq_ok] at hy
          · rename_i hge; simp at hy; subst hy
            exact fun h0 b hb => hinv h0 b hb (by have := hge; simp at this; scalar_tac)
        · intro x' hx'
          simp only [ssa.verify.check_header_loop.body] at hx'
          split at hx'
          · rename_i hlt
            rw [bind_eq_ok] at hx'; obtain ⟨sb, hsb, hx'⟩ := hx'
            obtain ⟨hkl, rfl⟩ := vidx_ok _ _ _ hsb
            simp only [lift, bind_ok] at hx'
            rw [bind_eq_ok] at hx'; obtain ⟨e2, he2, hx'⟩ := hx'
            rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
            simp at hx'; subst hx'
            have hk1v := add1_ok _ _ hk1
            refine ⟨fun h0 => ?_, by simp only; omega⟩
            simp only at h0 ⊢
            have step : e1 = 0#u8 ∧ f.blocks.val[k.val].id.val = k.val := by
              split at he2
              · simp at he2; subst he2; unfold ssa.verify.VERIFY_BLOCK_ID at h0; simp at h0
              · rename_i hid; simp at he2; subst he2
                refine ⟨h0, ?_⟩
                have : ¬ (UScalar.cast .Usize f.blocks.val[k.val].id ≠ k) := by simpa using hid
                have := not_not.mp this
                have := congrArg UScalar.val this
                simpa using this
            intro b hb hbk
            by_cases e : b = k.val
            · subst e; exact step.2
            · exact hinv step.1 b hb (by omega)
          · simp at hx'
      rw [bind_eq_ok] at h; obtain ⟨sb, hsb, h⟩ := h
      obtain ⟨hsbl, rfl⟩ := vidx_ok _ _ _ hsb
      simp only [lift, bind_ok] at h
      split at h
      · simp at h; unfold ssa.verify.VERIFY_ENTRY_ARITY at h; simp at h
      · rename_i ha1
        split at h
        · simp at h; unfold ssa.verify.VERIFY_ENTRY_ARITY at h; simp at h
        · rename_i ha2
          have hp : f.blocks.val[0].params.val.length = f.arity.val := by
            have := ha1; simp at this; scalar_tac
          have hpt : f.param_types.val.length = f.arity.val := by
            have := ha2; simp at this; scalar_tac
          refine ⟨h0, hids, hp, hpt, ?_⟩
          -- entry parameter types
          have := check_entry_types_ok (alloc.vec.Vec.deref _) (alloc.vec.Vec.deref _)
            (alloc.vec.Vec.deref _) h
          simpa using this

/-- **Structural soundness of `verify_function`.** -/
theorem verify_struct (f : ssa.SsaFunction) (h : ssa.verify.verify_code f = ok 0#u8) :
    StructOK f := by
  unfold ssa.verify.verify_code at h
  rw [bind_eq_ok] at h; obtain ⟨e, he, h⟩ := h
  split at h
  · rename_i hne; simp at h; subst h; exact (ne_ok_false hne rfl).elim
  · rename_i heq
    have he0 := eq_of_not_ne heq
    subst he0
    refine ⟨check_header_ok f he, ?_⟩
    rw [bind_eq_ok] at h; obtain ⟨g, hg, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨o, ho, h⟩ := h
    split at h
    · simp at h; unfold ssa.verify.VERIFY_DEF_TWICE at h; simp at h
    · rw [bind_eq_ok] at h; obtain ⟨⟨idom, rpo⟩, hd, h⟩ := h
      change Std.bind (ssa.verify.dom_intervals _) _ = ok 0#u8 at h
      rw [bind_eq_ok] at h; obtain ⟨⟨pre, post⟩, hi, h⟩ := h
      change Std.bind (ssa.verify.check_all_uses _ _ _) _ = ok 0#u8 at h
      rw [bind_eq_ok] at h; obtain ⟨e1, he1, h⟩ := h
      split at h
      · rename_i hne; simp at h; subst h; exact (ne_ok_false hne rfl).elim
      · rename_i heq1
        rw [eq_of_not_ne heq1] at he1
        exact check_all_uses_ok f g _ he1

end BeamcProofs.Ssa
