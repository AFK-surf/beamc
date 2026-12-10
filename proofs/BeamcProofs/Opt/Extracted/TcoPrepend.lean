/-
  Front A-26: Zero-Callback Concrete Bridge for `opt.tco.tco` on `CoreToFullSsa.program`

  Part 1a (`TcoPrepend.lean`):
  - Exact loop specifications for `opt.tco.tco_loop1`, `opt.rewrite.prepend_entry_loop0`,
    `opt.rewrite.prepend_entry_loop1_loop0`, and `opt.rewrite.prepend_entry_loop1`.
  - `TcoConcreteEdit` & `tco_concrete_output`: complete structural record of a
    transforming `opt.tco.tco p fi fx = ok (count, q, fx')` run.
-/
import BeamcProofs.Opt.Extracted.TcoLayout

namespace BeamcProofs.Opt.Extracted.TcoConcrete

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok loop_ind add1_ok vidx_ok push_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Opt.Extracted (TailRewrite tco_rewrite_blocks EntryCharges entry_charges_all_edges_sound)

private theorem vec_eq {α : Type} {a b : alloc.vec.Vec α} (h : a.val = b.val) : a = b := by
  apply alloc.vec.Vec.ext; exact h

private theorem new_val_spec {f f' : ssa.SsaFunction} {facts facts' : opt.facts.Facts}
    {fi : Usize} {ty : ssa.ValType} {fact : witness.ValFact} {v : ssa.ValId}
    (h : opt.rewrite.new_val f facts fi ty fact = ok (v, f', facts')) :
    v = UScalar.cast .U32 f.val_types.len ∧
    f'.val_types.val = f.val_types.val ++ [ty] ∧
    f' = { f with val_types := f'.val_types } := by
  simp only [opt.rewrite.new_val, lift, bind_ok] at h
  rw [bind_eq_ok] at h; obtain ⟨vt', hpush, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, _⟩ := h
  exact ⟨rfl, push_ok _ _ _ hpush, rfl⟩

private theorem tco_loop1_spec (functions grown : alloc.vec.Vec ssa.SsaFunction)
    (fi : Usize) (orig : ssa.SsaFunction)
    (horig : functions.val[fi.val]? = some orig)
    (facts grownFacts : opt.facts.Facts)
    (oldParams newParams : alloc.vec.Vec ssa.ValId)
    (hvtBound : orig.val_types.val.length + oldParams.val.length ≤ U32.max)
    (h : opt.tco.tco_loop1 functions fi facts oldParams
      (alloc.vec.Vec.with_capacity _ oldParams.len) 0#usize = ok (grown, grownFacts, newParams)) :
    ∃ allocated : ssa.SsaFunction,
      grown = functions.set fi allocated ∧
      allocated = { orig with val_types := allocated.val_types } ∧
      orig.val_types.val.length ≤ allocated.val_types.val.length ∧
      (∀ v, v < orig.val_types.val.length →
        allocated.val_types.val[v]? = orig.val_types.val[v]?) ∧
      newParams.val.length = oldParams.val.length ∧
      newParams.val.Nodup ∧
      (∀ v ∈ newParams.val, orig.val_types.val.length ≤ v.val) ∧
      (∀ (i : Nat) (v p : ssa.ValId), newParams.val[i]? = some v → oldParams.val[i]? = some p →
        p.val < orig.val_types.val.length →
        allocated.val_types.val[v.val]? = orig.val_types.val[p.val]?) := by
  have hfiLt : fi.val < functions.val.length := (List.getElem?_eq_some_iff.mp horig).1
  unfold opt.tco.tco_loop1 at h
  let Inv (st : alloc.vec.Vec ssa.SsaFunction × opt.facts.Facts × alloc.vec.Vec ssa.ValId × Usize) : Prop :=
    let (fs, _, np, k) := st
    ∃ cur : ssa.SsaFunction,
      fs = functions.set fi cur ∧
      cur = { orig with val_types := cur.val_types } ∧
      cur.val_types.val.length = orig.val_types.val.length + k.val ∧
      (∀ v, v < orig.val_types.val.length → cur.val_types.val[v]? = orig.val_types.val[v]?) ∧
      np.val.length = k.val ∧
      k.val ≤ oldParams.val.length ∧
      np.val.Nodup ∧
      (∀ v ∈ np.val, orig.val_types.val.length ≤ v.val ∧ v.val < cur.val_types.val.length) ∧
      (∀ (i : Nat) (v p : ssa.ValId), np.val[i]? = some v → oldParams.val[i]? = some p →
        p.val < orig.val_types.val.length →
        cur.val_types.val[v.val]? = orig.val_types.val[p.val]?)
  have hinit : Inv (functions, facts, alloc.vec.Vec.with_capacity _ oldParams.len, 0#usize) := by
    refine ⟨orig, ?_, rfl, by simp, fun _ _ => rfl, by simp [alloc.vec.Vec.with_capacity],
      Nat.zero_le _, by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity],
      fun i v p h => by simp [alloc.vec.Vec.with_capacity] at h⟩
    apply vec_eq
    rw [alloc.vec.Vec.set_val_eq]
    have hget : functions.val[fi.val] = orig :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans horig)
    exact (hget ▸ List.set_getElem_self hfiLt).symm
  refine loop_ind _ (fun (_, _, _, k) => oldParams.val.length - k.val) Inv
    (fun (fs, _, np) => ∃ allocated : ssa.SsaFunction,
      fs = functions.set fi allocated ∧
      allocated = { orig with val_types := allocated.val_types } ∧
      orig.val_types.val.length ≤ allocated.val_types.val.length ∧
      (∀ v, v < orig.val_types.val.length → allocated.val_types.val[v]? = orig.val_types.val[v]?) ∧
      np.val.length = oldParams.val.length ∧
      np.val.Nodup ∧
      (∀ v ∈ np.val, orig.val_types.val.length ≤ v.val) ∧
      (∀ (i : Nat) (v p : ssa.ValId), np.val[i]? = some v → oldParams.val[i]? = some p →
        p.val < orig.val_types.val.length →
        allocated.val_types.val[v.val]? = orig.val_types.val[p.val]?)) ?_ _ _ hinit h
  rintro ⟨fs, fx, np, k⟩
    ⟨cur, hfsEq, hcurMeta, hcurLen, hcurPref, hnpLen, hkLe, hnpNodup, hnpRange, hnpTypes⟩
  constructor
  · intro out hdone
    simp only [opt.tco.tco_loop1.body] at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · rename_i hge
      have hkEq : k.val = oldParams.val.length := by
        have : ¬ (k.val < oldParams.val.length) := by simpa using hge
        omega
      simp only [Result.ok.injEq, ControlFlow.done.injEq] at hdone; subst out
      exact ⟨cur, hfsEq, hcurMeta, by omega, hcurPref, by omega, hnpNodup, fun v hv => (hnpRange v hv).1,
        hnpTypes⟩
  · intro next hn
    simp only [opt.tco.tco_loop1.body] at hn
    split at hn
    · rename_i hlt
      have hkLt : k.val < oldParams.val.length := by simpa using hlt
      rw [bind_eq_ok] at hn; obtain ⟨sf, hsf, hn⟩ := hn
      rw [bind_eq_ok] at hn; obtain ⟨vi, hvi, hn⟩ := hn
      rw [bind_eq_ok] at hn; obtain ⟨i1, hi1, hn⟩ := hn
      rw [bind_eq_ok] at hn; obtain ⟨ty, hty, hn⟩ := hn
      rw [bind_eq_ok] at hn; obtain ⟨_, _, hn⟩ := hn
      rw [bind_eq_ok] at hn
      obtain ⟨⟨f, put⟩, hf, hn⟩ := hn
      obtain ⟨hfi', hfAt, rfl⟩ := vidx_mut_ok _ _ _ _ hf
      have hfEq : fs.val[fi.val] = cur := by
        have h1 : fs.val[fi.val]? = some fs.val[fi.val] := List.getElem?_eq_getElem hfi'
        have h2 : fs.val[fi.val]? = some cur := by
          rw [hfsEq, alloc.vec.Vec.set_val_eq, List.getElem?_set_self hfiLt]
        exact Option.some.inj (h1.symm.trans h2)
      change Std.bind (opt.rewrite.new_val _ fx fi _ _) _ = ok (cont next) at hn
      rw [bind_eq_ok] at hn; obtain ⟨⟨v, f', fx'⟩, hnew, hn⟩ := hn
      rw [hfAt, hfEq] at hnew
      obtain ⟨hvEq, hf'Vt, hf'Meta⟩ := new_val_spec hnew
      change Std.bind (alloc.vec.Vec.push np v) _ = ok (cont next) at hn
      rw [bind_eq_ok] at hn; obtain ⟨np', hnpPush, hn⟩ := hn
      have hnp'Val := push_ok _ _ _ hnpPush
      rw [bind_eq_ok] at hn; obtain ⟨k', hsucc, hn⟩ := hn
      have hk' := add1_ok _ _ hsucc
      simp only [Result.ok.injEq, ControlFlow.cont.injEq] at hn; subst next
      have hvVal : v.val = cur.val_types.val.length := by
        rw [hvEq, UScalar.cast_val_eq]
        have hlt32 : cur.val_types.val.length < 2 ^ 32 := by have := U32.max_eq; omega
        simpa [UScalar.size, UScalarTy.numBits] using Nat.mod_eq_of_lt hlt32
      have hsetEq : fs.set fi f' = functions.set fi f' := by
        apply vec_eq
        rw [hfsEq, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, List.set_set]
      refine ⟨⟨f', hsetEq, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_⟩,
        by change oldParams.val.length - k'.val < oldParams.val.length - k.val; omega⟩
      · rw [hf'Meta, hcurMeta]
      · simp [hf'Vt, hcurLen, hk']; omega
      · intro w hw
        rw [hf'Vt, List.getElem?_append_left (by omega)]
        exact hcurPref w hw
      · simp [hnp'Val, hnpLen, hk']
      · rw [hnp'Val, List.nodup_append]
        refine ⟨hnpNodup, List.nodup_singleton _, fun a ha b hb hab => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb; subst hab
        have := (hnpRange a ha).2; omega
      · intro w hw
        rw [hnp'Val, List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · have hr := hnpRange w hw
          exact ⟨hr.1, by simp [hf'Vt]; omega⟩
        · exact ⟨by omega, by simp [hf'Vt]; omega⟩
      · -- the fresh parameter has the type of the old one
        obtain ⟨_, hsfEq⟩ := vidx_ok _ _ _ hsf
        obtain ⟨hviLt, hviEq⟩ := vidx_ok _ _ _ hvi
        have hi1Eq : i1 = UScalar.cast .Usize vi := (Result.ok_injective hi1).symm
        obtain ⟨htyLt, htyEq⟩ := vidx_ok _ _ _ hty
        have hsfCur : sf = cur := by rw [hsfEq, hfEq]
        intro i w pp hw hp hpLt
        rw [hnp'Val] at hw
        by_cases hi : i < np.val.length
        · rw [List.getElem?_append_left hi] at hw
          have hwr := (hnpRange w (List.mem_of_getElem? hw)).2
          rw [hf'Vt, List.getElem?_append_left hwr]
          exact hnpTypes i w pp hw hp hpLt
        · have hiEq : i = np.val.length := by
            have := (List.getElem?_eq_some_iff.mp hw).1; simp at this; omega
          subst hiEq
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hw
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hw
          subst hw
          have hpEq : pp = vi := by
            rw [hnpLen] at hp
            rw [List.getElem?_eq_getElem hviLt] at hp
            rw [hviEq]; exact (Option.some.inj hp).symm
          subst hpEq
          rw [hf'Vt, hvVal, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          simp only [List.getElem?_cons_zero]
          have hget : sf.val_types.val[i1.val]? = some ty := by
            rw [List.getElem?_eq_getElem htyLt, htyEq]
          rw [hi1Eq, BeamcProofs.Ssa.cast_usize, hsfCur] at hget
          rw [← hcurPref _ hpLt, hget]
    · simp at hn

private theorem prepend_entry_loop0_spec (n : Usize) (moved : U32) (mapOut : alloc.vec.Vec U32)
    (hnBound : n.val ≤ U32.max)
    (h : opt.rewrite.prepend_entry_loop0 n moved (alloc.vec.Vec.with_capacity U32 n) 0#usize = ok mapOut) :
    mapOut.val.length = n.val ∧
    ∀ b, b < n.val → ∃ u, mapOut.val[b]? = some u ∧ u.val = if b = 0 then moved.val else b := by
  unfold opt.rewrite.prepend_entry_loop0 at h
  let Inv (st : alloc.vec.Vec U32 × Usize) : Prop :=
    let (m, k) := st
    m.val.length = k.val ∧ k.val ≤ n.val ∧
    ∀ b, b < k.val → ∃ u, m.val[b]? = some u ∧ u.val = if b = 0 then moved.val else b
  refine loop_ind _ (fun (_, k) => n.val - k.val) Inv
    (fun m => m.val.length = n.val ∧
      ∀ b, b < n.val → ∃ u, m.val[b]? = some u ∧ u.val = if b = 0 then moved.val else b)
    ?_ _ _ ⟨by simp [alloc.vec.Vec.with_capacity], Nat.zero_le _, fun _ hb => by simp at hb⟩ h
  rintro ⟨m, k⟩ ⟨hmLen, hkLe, hmAt⟩
  constructor
  · intro out hdone
    simp only [opt.rewrite.prepend_entry_loop0.body] at hdone
    split at hdone
    · split at hdone <;> simp [bind_eq_ok] at hdone
    · rename_i hge
      have hge' : ¬ (k.val < n.val) := by simpa using hge
      have hkEq : k.val = n.val := by omega
      simp only [Result.ok.injEq, ControlFlow.done.injEq] at hdone; subst out
      exact ⟨by omega, fun b hb => hmAt b (by omega)⟩
  · intro next hn
    simp only [opt.rewrite.prepend_entry_loop0.body] at hn
    split at hn
    · rename_i hlt
      have hkLt : k.val < n.val := by simpa using hlt
      split at hn
      · rename_i hk0
        have hk0v : k.val = 0 := by simpa using congrArg UScalar.val hk0
        rw [bind_eq_ok] at hn; obtain ⟨m1, hpush, hn⟩ := hn
        rw [bind_eq_ok] at hn; obtain ⟨k1, hadd, hn⟩ := hn
        simp only [Result.ok.injEq, ControlFlow.cont.injEq] at hn; subst next
        have hm1 := push_ok _ _ _ hpush
        have hk1 := add1_ok _ _ hadd
        refine ⟨⟨by simp [hm1, hmLen, hk1], by omega, fun b hb => ?_⟩,
          by change n.val - k1.val < n.val - k.val; omega⟩
        by_cases hbk : b < k.val
        · obtain ⟨u, hu, huv⟩ := hmAt b hbk
          exact ⟨u, by rw [hm1, List.getElem?_append_left (by omega)]; exact hu, huv⟩
        · have hb0 : b = 0 := by omega
          subst hb0
          exact ⟨moved, by rw [hm1, List.getElem?_append_right (by omega)]; simp [hmLen, hk0v], by simp⟩
      · rename_i hkne
        have hkne' : k.val ≠ 0 := fun h0 => hkne (UScalar.eq_of_val_eq h0)
        simp only [lift, bind_ok] at hn
        rw [bind_eq_ok] at hn; obtain ⟨m1, hpush, hn⟩ := hn
        rw [bind_eq_ok] at hn; obtain ⟨k1, hadd, hn⟩ := hn
        simp only [Result.ok.injEq, ControlFlow.cont.injEq] at hn; subst next
        have hm1 := push_ok _ _ _ hpush
        have hk1 := add1_ok _ _ hadd
        refine ⟨⟨by simp [hm1, hmLen, hk1], by omega, fun b hb => ?_⟩,
          by change n.val - k1.val < n.val - k.val; omega⟩
        by_cases hbk : b < k.val
        · obtain ⟨u, hu, huv⟩ := hmAt b hbk
          exact ⟨u, by rw [hm1, List.getElem?_append_left (by omega)]; exact hu, huv⟩
        · have hbe : b = k.val := by omega
          subst hbe
          refine ⟨UScalar.cast .U32 k, by rw [hm1, List.getElem?_append_right (by omega)]; simp [hmLen], ?_⟩
          simp only [hkne', ↓reduceIte]
          have : k.val ≤ U32.max := by omega
          scalar_tac
    · simp at hn

private theorem prepend_entry_loop1_loop0_spec (map : alloc.vec.Vec U32) (blk : ssa.SsaBlock)
    {id : ssa.BlockId} {params : alloc.vec.Vec ssa.ValId}
    {instrs : alloc.vec.Vec ssa.SsaInstr} {term : ssa.SsaTerm}
    (h : opt.rewrite.prepend_entry_loop1_loop0 map blk 0#usize = ok (id, params, instrs, term)) :
    id = blk.id ∧ params = blk.params ∧ term = blk.term ∧
    instrs.val.length = blk.instrs.val.length ∧
    ∀ k, k < blk.instrs.val.length →
      ∃ oi ri, blk.instrs.val[k]? = some oi ∧ instrs.val[k]? = some ri ∧
        opt.ir.instr_remap_blocks oi map.deref = ok ri := by
  unfold opt.rewrite.prepend_entry_loop1_loop0 at h
  let Inv (st : ssa.SsaBlock × Usize) : Prop :=
    let (cur, i) := st
    cur.id = blk.id ∧ cur.params = blk.params ∧ cur.term = blk.term ∧
    cur.instrs.val.length = blk.instrs.val.length ∧ i.val ≤ blk.instrs.val.length ∧
    (∀ k, k < i.val → ∃ oi ri, blk.instrs.val[k]? = some oi ∧ cur.instrs.val[k]? = some ri ∧
      opt.ir.instr_remap_blocks oi map.deref = ok ri) ∧
    (∀ k, i.val ≤ k → cur.instrs.val[k]? = blk.instrs.val[k]?)
  refine loop_ind _ (fun (cur, i) => cur.instrs.val.length - i.val) Inv
    (fun (id, params, instrs, term) =>
      id = blk.id ∧ params = blk.params ∧ term = blk.term ∧
      instrs.val.length = blk.instrs.val.length ∧
      ∀ k, k < blk.instrs.val.length →
        ∃ oi ri, blk.instrs.val[k]? = some oi ∧ instrs.val[k]? = some ri ∧
          opt.ir.instr_remap_blocks oi map.deref = ok ri)
    ?_ _ _ ⟨rfl, rfl, rfl, rfl, Nat.zero_le _, fun _ hk => by simp at hk, fun _ _ => rfl⟩ h
  rintro ⟨cur, i⟩ ⟨hid, hpar, htm, hlen, hiLe, hdoneK, hrestK⟩
  constructor
  · intro out hdone
    simp only [opt.rewrite.prepend_entry_loop1_loop0.body] at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · rename_i hge
      have hge' : ¬ (i.val < cur.instrs.val.length) := by simpa using hge
      have hiEq : i.val = blk.instrs.val.length := by omega
      simp only [Result.ok.injEq, ControlFlow.done.injEq] at hdone; subst out
      exact ⟨hid, hpar, htm, hlen, fun k hk => hdoneK k (by omega)⟩
  · intro next hn
    simp only [opt.rewrite.prepend_entry_loop1_loop0.body] at hn
    split at hn
    · rename_i hlt
      have hiLt : i.val < cur.instrs.val.length := by simpa using hlt
      rw [bind_eq_ok] at hn; obtain ⟨⟨si, put⟩, hidx, hn⟩ := hn
      obtain ⟨hbound, hsi, rfl⟩ := vidx_mut_ok _ _ _ _ hidx
      change Std.bind (opt.ir.instr_remap_blocks si map.deref) _ = _ at hn
      rw [bind_eq_ok] at hn; obtain ⟨si1, hremap, hn⟩ := hn
      rw [bind_eq_ok] at hn; obtain ⟨i2, hadd, hn⟩ := hn
      simp only [Result.ok.injEq, ControlFlow.cont.injEq] at hn; subst next
      have hi2 := add1_ok _ _ hadd
      have hsiOrig : blk.instrs.val[i.val]? = some si := by
        rw [← hrestK i.val (Nat.le_refl _), List.getElem?_eq_getElem hiLt, hsi]
      refine ⟨⟨hid, hpar, htm, by simp [alloc.vec.Vec.set_val_eq, hlen], by omega, ?_, ?_⟩,
        by change (cur.instrs.set i si1).val.length - i2.val < cur.instrs.val.length - i.val
           simp [alloc.vec.Vec.set_val_eq]; omega⟩
      · intro k hk
        by_cases hki : k < i.val
        · obtain ⟨oi, ri, hoi, hri, hrm⟩ := hdoneK k hki
          exact ⟨oi, ri, hoi, by rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega)]; exact hri, hrm⟩
        · have hke : k = i.val := by omega
          subst hke
          exact ⟨si, si1, hsiOrig, by rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hiLt], hremap⟩
      · intro k hk
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega)]
        exact hrestK k (by omega)
    · simp at hn

private theorem prepend_entry_loop1_spec (blocks out : alloc.vec.Vec ssa.SsaBlock)
    (map : alloc.vec.Vec U32)
    (h : opt.rewrite.prepend_entry_loop1 blocks blocks.len map 0#usize = ok out) :
    out.val.length = blocks.val.length ∧
    ∀ (b : Nat) (origBlk : ssa.SsaBlock), blocks.val[b]? = some origBlk →
      ∃ relBlk : ssa.SsaBlock, out.val[b]? = some relBlk ∧
        relBlk.id = origBlk.id ∧ relBlk.params = origBlk.params ∧
        relBlk.instrs.val.length = origBlk.instrs.val.length ∧
        (∀ k, k < origBlk.instrs.val.length →
          ∃ oi ri, origBlk.instrs.val[k]? = some oi ∧ relBlk.instrs.val[k]? = some ri ∧
            opt.ir.instr_remap_blocks oi map.deref = ok ri) ∧
        opt.ir.term_remap_blocks origBlk.term map.deref = ok relBlk.term := by
  unfold opt.rewrite.prepend_entry_loop1 at h
  let Inv (st : alloc.vec.Vec ssa.SsaBlock × Usize) : Prop :=
    let (cur, i) := st
    cur.val.length = blocks.val.length ∧ i.val ≤ blocks.val.length ∧
    (∀ (b : Nat) (origBlk : ssa.SsaBlock), b < i.val → blocks.val[b]? = some origBlk →
      ∃ relBlk : ssa.SsaBlock, cur.val[b]? = some relBlk ∧
        relBlk.id = origBlk.id ∧ relBlk.params = origBlk.params ∧
        relBlk.instrs.val.length = origBlk.instrs.val.length ∧
        (∀ k, k < origBlk.instrs.val.length →
          ∃ oi ri, origBlk.instrs.val[k]? = some oi ∧ relBlk.instrs.val[k]? = some ri ∧
            opt.ir.instr_remap_blocks oi map.deref = ok ri) ∧
        opt.ir.term_remap_blocks origBlk.term map.deref = ok relBlk.term) ∧
    (∀ b : Nat, i.val ≤ b → cur.val[b]? = blocks.val[b]?)
  refine loop_ind _ (fun (_, i) => blocks.val.length - i.val) Inv
    (fun res => res.val.length = blocks.val.length ∧
      ∀ (b : Nat) (origBlk : ssa.SsaBlock), blocks.val[b]? = some origBlk →
        ∃ relBlk : ssa.SsaBlock, res.val[b]? = some relBlk ∧
          relBlk.id = origBlk.id ∧ relBlk.params = origBlk.params ∧
          relBlk.instrs.val.length = origBlk.instrs.val.length ∧
          (∀ k, k < origBlk.instrs.val.length →
            ∃ oi ri, origBlk.instrs.val[k]? = some oi ∧ relBlk.instrs.val[k]? = some ri ∧
              opt.ir.instr_remap_blocks oi map.deref = ok ri) ∧
          opt.ir.term_remap_blocks origBlk.term map.deref = ok relBlk.term)
    ?_ _ _ ⟨rfl, Nat.zero_le _, fun _ _ hb _ => by simp at hb, fun _ _ => rfl⟩ h
  rintro ⟨cur, i⟩ ⟨hlen, hiLe, hdoneB, hrestB⟩
  constructor
  · intro res hdone
    simp only [opt.rewrite.prepend_entry_loop1.body] at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · rename_i hge
      have hge' : ¬ (i.val < blocks.val.length) := by simpa using hge
      have hiEq : i.val = blocks.val.length := by omega
      simp only [Result.ok.injEq, ControlFlow.done.injEq] at hdone; subst res
      exact ⟨hlen, fun b origBlk hb => hdoneB b origBlk (by have := (List.getElem?_eq_some_iff.mp hb).1; omega) hb⟩
  · intro next hn
    simp only [opt.rewrite.prepend_entry_loop1.body] at hn
    split at hn
    · rename_i hlt
      have hiLt : i.val < blocks.val.length := by simpa using hlt
      rw [bind_eq_ok] at hn; obtain ⟨⟨blk, put⟩, hidx, hn⟩ := hn
      obtain ⟨hbound, hblk, rfl⟩ := vidx_mut_ok _ _ _ _ hidx
      change Std.bind (opt.rewrite.prepend_entry_loop1_loop0 map blk 0#usize) _ = _ at hn
      rw [bind_eq_ok] at hn; obtain ⟨⟨bi, v1, v2, st⟩, hloop0, hn⟩ := hn
      obtain ⟨hbi, hv1, hst, hv2Len, hv2At⟩ := prepend_entry_loop1_loop0_spec map blk hloop0
      change Std.bind (opt.ir.term_remap_blocks st map.deref) _ = _ at hn
      rw [bind_eq_ok] at hn; obtain ⟨st1, hterm, hn⟩ := hn
      rw [bind_eq_ok] at hn; obtain ⟨i1, hadd, hn⟩ := hn
      simp only [Result.ok.injEq, ControlFlow.cont.injEq] at hn; subst next
      have hi1 := add1_ok _ _ hadd
      have hblkOrig : blocks.val[i.val]? = some blk := by
        rw [← hrestB i.val (Nat.le_refl _), List.getElem?_eq_getElem hbound, hblk]
      refine ⟨⟨by simp [alloc.vec.Vec.set_val_eq, hlen], by omega, ?_, ?_⟩,
        by change blocks.val.length - i1.val < blocks.val.length - i.val; omega⟩
      · intro b origBlk hbLt hbAt
        by_cases hbi' : b < i.val
        · obtain ⟨relBlk, hrelAt, hrest⟩ := hdoneB b origBlk hbi' hbAt
          exact ⟨relBlk, by rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega)]; exact hrelAt, hrest⟩
        · have hbe : b = i.val := by omega
          subst hbe
          cases Option.some.inj (hbAt.symm.trans hblkOrig)
          exact ⟨⟨bi, v1, v2, st1⟩, by rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hbound],
            hbi, hv1, hv2Len, hv2At, hst ▸ hterm⟩
      · intro b hb
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega)]
        exact hrestB b (by omega)
    · simp at hn

/-- Complete concrete structural record of a transforming `opt.tco.tco` run. -/
structure TcoConcreteEdit (p q : ssa.SsaProgram) (fi : Usize) where
  original : ssa.SsaFunction
  allocated : ssa.SsaFunction
  relocated : ssa.SsaFunction
  rewritten : ssa.SsaFunction
  header : ssa.BlockId
  charges : Bool
  params : alloc.vec.Vec ssa.ValId
  map : alloc.vec.Vec U32
  origEntry : ssa.SsaBlock
  sourceFn : p.functions.val[fi.val]? = some original
  origEntryAt : original.blocks.val[0]? = some origEntry
  qEq : q = { p with functions := p.functions.set fi rewritten }
  paramsLen : params.val.length = origEntry.params.val.length
  paramsNodup : params.val.Nodup
  paramsFresh : ∀ v ∈ params.val, original.val_types.val.length ≤ v.val
  vtLenLe : original.val_types.val.length ≤ rewritten.val_types.val.length
  vtPrefix : ∀ v, v < original.val_types.val.length →
    rewritten.val_types.val[v]? = original.val_types.val[v]?
  metaId : rewritten.id = original.id
  metaMod : rewritten.mod_atom = original.mod_atom
  metaFun : rewritten.fun_atom = original.fun_atom
  metaArity : rewritten.arity = original.arity
  metaConv : rewritten.conv = original.conv
  metaParamTypes : rewritten.param_types = original.param_types
  metaRetTypes : rewritten.ret_types = original.ret_types
  headerVal : header.val = original.blocks.val.length
  mapLen : map.val.length = original.blocks.val.length
  mapAt : ∀ b, b < original.blocks.val.length →
    ∃ u, map.val[b]? = some u ∧ u.val = if b = 0 then original.blocks.val.length else b
  relocatedLen : relocated.blocks.val.length = original.blocks.val.length + 1
  rewrittenLen : rewritten.blocks.val.length = relocated.blocks.val.length
  trampolineRel : relocated.blocks.val[0]? =
    some ⟨0#u32, params, alloc.vec.Vec.new _, .Jump header params⟩
  blockRel : ∀ (b : Nat) (origBlk : ssa.SsaBlock), original.blocks.val[b]? = some origBlk →
    ∃ relBlk : ssa.SsaBlock, relocated.blocks.val[if b = 0 then original.blocks.val.length else b]? = some relBlk ∧
      relBlk.params = origBlk.params ∧
      relBlk.instrs.val.length = origBlk.instrs.val.length ∧
      (∀ k, k < origBlk.instrs.val.length →
        ∃ oi ri, origBlk.instrs.val[k]? = some oi ∧ relBlk.instrs.val[k]? = some ri ∧
          opt.ir.instr_remap_blocks oi map.deref = ok ri) ∧
      opt.ir.term_remap_blocks origBlk.term map.deref = ok relBlk.term
  blockRewrite : ∀ (j : Nat) (relBlk : ssa.SsaBlock), relocated.blocks.val[j]? = some relBlk →
    ∃ cnt rewBlk, rewritten.blocks.val[j]? = some rewBlk ∧
      TailRewrite relBlk original.id header charges cnt rewBlk
  /-- The relocated old entry takes id `n`; every other block keeps its id. -/
  relIds : ∀ (b : Nat) (origBlk relBlk : ssa.SsaBlock), original.blocks.val[b]? = some origBlk →
    relocated.blocks.val[if b = 0 then original.blocks.val.length else b]? = some relBlk →
    relBlk.id.val = if b = 0 then original.blocks.val.length else origBlk.id.val
  /-- Each fresh parameter has the type of the entry parameter it replaces. -/
  npTypes : ∀ (k : Nat) (v w : ssa.ValId), params.val[k]? = some v → origEntry.params.val[k]? = some w →
    w.val < original.val_types.val.length →
    rewritten.val_types.val[v.val]? = original.val_types.val[w.val]?
  /-- Without an appended charge, the old entry charges before any edge. -/
  chargesOk : charges = true → EntryCharges origEntry.instrs.val

theorem tco_concrete_output {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {count : U32}
    (hblksBound : ∀ f, p.functions.val[fi.val]? = some f → f.blocks.val.length ≤ U32.max)
    (hvtBound : ∀ f eb, p.functions.val[fi.val]? = some f → f.blocks.val[0]? = some eb →
      f.val_types.val.length + eb.params.val.length ≤ U32.max)
    (h : opt.tco.tco p fi fx = ok (count, q, fx')) :
    (count = 0#u32 ∧ q = p ∧ fx' = fx) ∨ Nonempty (TcoConcreteEdit p q fi) := by
  unfold opt.tco.tco at h
  rw [bind_eq_ok] at h; obtain ⟨src, hsrc, h⟩ := h
  obtain ⟨hia, hsrcEq⟩ := vidx_ok _ _ _ hsrc
  have hsrcAt : p.functions.val[fi.val]? = some src :=
    (List.getElem?_eq_getElem hia).trans (congrArg some hsrcEq.symm)
  rw [bind_eq_ok] at h; obtain ⟨nif, _, h⟩ := h
  split at h
  · exact .inl (by simpa using h.symm)
  · rw [bind_eq_ok] at h; obtain ⟨has, _, h⟩ := h
    split at h
    swap
    · exact .inl (by simpa using h.symm)
    rw [hsrc, bind_ok] at h
    rw [bind_eq_ok] at h; obtain ⟨entry, hentry, h⟩ := h
    obtain ⟨he0, hentryEq⟩ := vidx_ok _ _ _ hentry
    have hentryAt : src.blocks.val[0]? = some entry :=
      (List.getElem?_eq_getElem (by simpa using he0)).trans (congrArg some hentryEq.symm)
    rw [bind_eq_ok] at h; obtain ⟨oldParams, holdP, h⟩ := h
    have holdPEq : oldParams = entry.params :=
      Result.ok_injective (holdP.symm.trans (val_ids_clone entry.params))
    subst holdPEq
    rw [bind_eq_ok] at h; obtain ⟨⟨grown, grownFacts, params⟩, halloc, h⟩ := h
    obtain ⟨allocated, hgrownEq, hallocMeta, hvtLe, hvtPref, hparLen, hparNodup, hparFresh, hparTypes⟩ :=
      tco_loop1_spec p.functions grown fi src hsrcAt fx grownFacts entry.params params
        (hvtBound src entry hsrcAt hentryAt) halloc
    change Std.bind (alloc.vec.Vec.index_mut _ grown fi) _ = ok (count, q, fx') at h
    rw [bind_eq_ok] at h; obtain ⟨⟨allocated', put⟩, hput, h⟩ := h
    obtain ⟨hib, ha', rfl⟩ := vidx_mut_ok _ _ _ _ hput
    have hallocEq : allocated' = allocated := by
      have h1 : grown.val[fi.val]? = some allocated' :=
        (List.getElem?_eq_getElem hib).trans (congrArg some ha'.symm)
      have h2 : grown.val[fi.val]? = some allocated := by
        rw [hgrownEq, alloc.vec.Vec.set_val_eq, List.getElem?_set_self hia]
      exact Option.some.inj (h1.symm.trans h2)
    dsimp only at h
    rw [hallocEq] at h
    change Std.bind (alloc.vec.Vec.index _ allocated.blocks 0#usize) _ = ok (count, q, fx') at h
    rw [bind_eq_ok] at h; obtain ⟨allocatedEntry, hallocEntry, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨charges, hcharges, h⟩ := h
    rw [val_ids_clone, bind_ok] at h
    rw [bind_eq_ok] at h; obtain ⟨⟨header, relocated⟩, hloc, h⟩ := h
    change Std.bind (opt.tco.tco_loop2 src.id 0#usize relocated charges header 0#u32) _ = ok (count, q, fx') at h
    rw [bind_eq_ok] at h
    obtain ⟨⟨id, m, fn, ar, conv, pt, rt, blocks, types, n⟩, htail, h⟩ := h
    let final : ssa.SsaFunction := ⟨id, m, fn, ar, conv, pt, rt, blocks, types⟩
    have hqVal : q = { p with functions := grown.set fi final } :=
      (congrArg (fun r : U32 × ssa.SsaProgram × opt.facts.Facts => r.2.1) (Result.ok_injective h)).symm
    have hqEq : q = { p with functions := p.functions.set fi final } := by
      rw [hqVal]; congr 1; apply vec_eq
      rw [hgrownEq, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, List.set_set]
    have hpieces := tco_rewrite_blocks _ _ _ _ _ _ _ _ _ _ _ _ _ _ htail
    have htailMeta : id = relocated.id ∧ m = relocated.mod_atom ∧ fn = relocated.fun_atom ∧
        ar = relocated.arity ∧ conv = relocated.conv ∧ pt = relocated.param_types ∧
        rt = relocated.ret_types ∧ types = relocated.val_types := by
      unfold opt.tco.tco_loop2 at htail
      refine loop_ind _ (fun (k, cur, _) => cur.blocks.val.length - k.val)
        (fun (_, cur, _) => cur.id = relocated.id ∧ cur.mod_atom = relocated.mod_atom ∧
          cur.fun_atom = relocated.fun_atom ∧ cur.arity = relocated.arity ∧
          cur.conv = relocated.conv ∧ cur.param_types = relocated.param_types ∧
          cur.ret_types = relocated.ret_types ∧ cur.val_types = relocated.val_types)
        (fun (id', m', fn', ar', conv', pt', rt', _, types', _) =>
          id' = relocated.id ∧ m' = relocated.mod_atom ∧ fn' = relocated.fun_atom ∧
          ar' = relocated.arity ∧ conv' = relocated.conv ∧ pt' = relocated.param_types ∧
          rt' = relocated.ret_types ∧ types' = relocated.val_types)
        ?_ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ htail
      rintro ⟨k, cur, cnt⟩ hinv
      constructor
      · intro out hdone
        simp only [opt.tco.tco_loop2.body] at hdone
        split at hdone
        · simp [bind_eq_ok] at hdone
        · simp only [Result.ok.injEq, ControlFlow.done.injEq] at hdone; subst out; exact hinv
      · intro next hn
        simp only [opt.tco.tco_loop2.body] at hn
        split at hn
        · rename_i hlt
          rw [bind_eq_ok] at hn; obtain ⟨⟨blk, put⟩, hr, hn⟩ := hn
          obtain ⟨hkl, _, rfl⟩ := vidx_mut_ok _ _ _ _ hr
          change Std.bind (opt.tco.rewrite_tail _ _ _ _) _ = _ at hn
          rw [bind_eq_ok] at hn; obtain ⟨⟨_, _⟩, _, hn⟩ := hn
          change Std.bind (_ + _) _ = _ at hn
          rw [bind_eq_ok] at hn; obtain ⟨_, _, hn⟩ := hn
          rw [bind_eq_ok] at hn; obtain ⟨k1, hk1, hn⟩ := hn
          have hk1v := add1_ok _ _ hk1
          simp only [Result.ok.injEq, ControlFlow.cont.injEq] at hn; subst next
          exact ⟨hinv, by simp [alloc.vec.Vec.set_val_eq]; omega⟩
        · simp at hn
    have hloc' := hloc
    unfold opt.rewrite.prepend_entry at hloc'
    simp only [lift, bind_ok] at hloc'
    rw [bind_eq_ok] at hloc'; obtain ⟨map, hmap, hloc'⟩ := hloc'
    rw [bind_eq_ok] at hloc'; obtain ⟨v, hv, hloc'⟩ := hloc'
    rw [bind_eq_ok] at hloc'; obtain ⟨⟨sb, put⟩, hsb, hloc'⟩ := hloc'
    obtain ⟨hzero, hsbAt, rfl⟩ := vidx_mut_ok _ _ _ _ hsb
    change Std.bind (alloc.vec.Vec.push _ _) _ = _ at hloc'
    rw [bind_eq_ok] at hloc'; obtain ⟨v2, hv2, hloc'⟩ := hloc'
    simp only [Result.ok.injEq, Prod.mk.injEq] at hloc'
    obtain ⟨hheaderEq, hrelEq⟩ := hloc'
    have hblocksEq : allocated.blocks = src.blocks := by rw [hallocMeta]
    have hblksB : src.blocks.val.length ≤ U32.max := hblksBound src hsrcAt
    have hheaderVal : header.val = src.blocks.val.length := by
      rw [← hheaderEq, hblocksEq, UScalar.cast_val_eq]
      change src.blocks.val.length % 2 ^ 32 = src.blocks.val.length
      exact Nat.mod_eq_of_lt (by have := U32.max_eq; omega)
    have hmapSpec := prepend_entry_loop0_spec allocated.blocks.len (UScalar.cast .U32 allocated.blocks.len)
      map (by simpa [hblocksEq] using hblksB) hmap
    have hvSpec := prepend_entry_loop1_spec allocated.blocks v map hv
    have hv2Val := push_ok _ _ _ hv2
    have hrelMeta : relocated = { allocated with blocks := v2 } := hrelEq.symm
    have hrelBlocks : relocated.blocks = v2 := by rw [hrelMeta]
    have htramp : relocated.blocks.val[0]? = some ⟨0#u32, params, alloc.vec.Vec.new _, .Jump header params⟩ := by
      rw [hrelBlocks, hv2Val, List.getElem?_append_left (by simp [alloc.vec.Vec.set_val_eq]; exact hzero),
        alloc.vec.Vec.set_val_eq]
      have h0 : (0#usize).val = 0 := rfl
      rw [h0, List.getElem?_set_self (by simpa using hzero), hheaderEq]
    refine .inr ⟨{
      original := src, allocated := allocated, relocated := relocated, rewritten := final,
      header := header, charges := charges, params := params, map := map, origEntry := entry,
      sourceFn := hsrcAt, origEntryAt := hentryAt, qEq := hqEq,
      paramsLen := hparLen, paramsNodup := hparNodup, paramsFresh := hparFresh,
      vtLenLe := by dsimp only [final]; rw [htailMeta.2.2.2.2.2.2.2, hrelMeta]; exact hvtLe,
      vtPrefix := fun w hw => by dsimp only [final]; rw [htailMeta.2.2.2.2.2.2.2, hrelMeta]; exact hvtPref w hw,
      metaId := by dsimp only [final]; rw [htailMeta.1, hrelMeta, hallocMeta],
      metaMod := by dsimp only [final]; rw [htailMeta.2.1, hrelMeta, hallocMeta],
      metaFun := by dsimp only [final]; rw [htailMeta.2.2.1, hrelMeta, hallocMeta],
      metaArity := by dsimp only [final]; rw [htailMeta.2.2.2.1, hrelMeta, hallocMeta],
      metaConv := by dsimp only [final]; rw [htailMeta.2.2.2.2.1, hrelMeta, hallocMeta],
      metaParamTypes := by dsimp only [final]; rw [htailMeta.2.2.2.2.2.1, hrelMeta, hallocMeta],
      metaRetTypes := by dsimp only [final]; rw [htailMeta.2.2.2.2.2.2.1, hrelMeta, hallocMeta],
      headerVal := hheaderVal,
      mapLen := by simpa [hblocksEq] using hmapSpec.1,
      mapAt := fun b hb => by
        obtain ⟨u, hu, huv⟩ := hmapSpec.2 b (by simpa [hblocksEq] using hb)
        refine ⟨u, hu, ?_⟩
        rw [huv, hheaderEq, hheaderVal]
      relocatedLen := by
        rw [hrelBlocks, hv2Val]; simp [alloc.vec.Vec.set_val_eq, hvSpec.1, hblocksEq],
      rewrittenLen := hpieces.1,
      trampolineRel := htramp,
      blockRel := fun b origBlk hbAt => by
        obtain ⟨relBlk, hvAt, _, hrelPar, hrelILen, hrelIAt, hrelT⟩ :=
          hvSpec.2 b origBlk (by simpa [hblocksEq] using hbAt)
        by_cases hb0 : b = 0
        · subst hb0
          have hsbEq : sb = relBlk := by
            have h1 : v.val[0]? = some sb := (List.getElem?_eq_getElem hzero).trans (congrArg some hsbAt.symm)
            exact Option.some.inj (h1.symm.trans hvAt)
          refine ⟨{ sb with id := UScalar.cast .U32 allocated.blocks.len }, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hrelBlocks, hv2Val, List.getElem?_append_right (by simp [alloc.vec.Vec.set_val_eq, hvSpec.1, hblocksEq])]
            simp [alloc.vec.Vec.set_val_eq, hvSpec.1, hblocksEq]
          · simpa [hsbEq] using hrelPar
          · simpa [hsbEq] using hrelILen
          · simpa [hsbEq] using hrelIAt
          · simpa [hsbEq] using hrelT
        · have hbLt : b < v.val.length := (List.getElem?_eq_some_iff.mp hvAt).1
          refine ⟨relBlk, ?_, hrelPar, hrelILen, hrelIAt, hrelT⟩
          simp only [hb0, ↓reduceIte]
          rw [hrelBlocks, hv2Val, List.getElem?_append_left (by simp [alloc.vec.Vec.set_val_eq]; exact hbLt),
            alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by simp; omega)]
          exact hvAt,
      blockRewrite := hpieces.2
      relIds := fun b origBlk relBlk hbAt hrelAt => by
        obtain ⟨relBlk', hvAt, hrelId, _⟩ := hvSpec.2 b origBlk (by simpa [hblocksEq] using hbAt)
        by_cases hb0 : b = 0
        · subst hb0
          simp only [↓reduceIte] at hrelAt ⊢
          rw [hrelBlocks, hv2Val, List.getElem?_append_right
            (by simp [alloc.vec.Vec.set_val_eq, hvSpec.1, hblocksEq])] at hrelAt
          simp [alloc.vec.Vec.set_val_eq, hvSpec.1, hblocksEq] at hrelAt
          rw [← hrelAt]
          show (UScalar.cast .U32 _ : U32).val = _
          rw [UScalar.cast_val_eq]
          change src.blocks.val.length % 2 ^ 32 = src.blocks.val.length
          exact Nat.mod_eq_of_lt (by have := U32.max_eq; omega)
        · have hbLt : b < v.val.length := (List.getElem?_eq_some_iff.mp hvAt).1
          simp only [hb0, ↓reduceIte] at hrelAt ⊢
          rw [hrelBlocks, hv2Val, List.getElem?_append_left (by simp [alloc.vec.Vec.set_val_eq]; exact hbLt),
            alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by simp; omega), hvAt] at hrelAt
          cases Option.some.inj hrelAt
          rw [hrelId]
      npTypes := fun k v w hv hw hwLt => by
        dsimp only [final]
        rw [htailMeta.2.2.2.2.2.2.2, hrelMeta]
        exact hparTypes k v w hv hw hwLt
      chargesOk := fun hc => by
        obtain ⟨he0', hAE⟩ := vidx_ok _ _ _ hallocEntry
        have hAEq : allocatedEntry = entry := by
          rw [hAE]
          have : allocated.blocks.val[0]? = some entry := by rw [hblocksEq]; exact hentryAt
          exact Option.some.inj ((List.getElem?_eq_getElem he0').symm.trans this)
        rw [hc] at hcharges
        have := entry_charges_all_edges_sound _ hcharges
        rw [hAEq] at this
        simpa using this
    }⟩

end BeamcProofs.Opt.Extracted.TcoConcrete
