/-
  `ssa::verify::check_reductions` on the Aeneas extraction: if it accepts a function, then
  every block has a topological position `pos[b]` and every **uncharged** edge `b → t` (an edge
  that leaves `b` before any `RedsCheck` with `cost > 0` of `b` has executed) goes strictly
  forward in `pos`. `VerifyCert.lean` turns this into a `ReductionCertificate`.
-/
import BeamcProofs.Ssa.VerifyCommon

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcProofs.Ssa
open BeamcCore.Opt

/-- `instrs[i]` is a charging `RedsCheck` (`cost > 0`). -/
def IsCharge (ins : ssa.SsaInstr) : Prop := ∃ c : Std.U32, ins = .RedsCheck c ∧ 0 < c.val

/-! ## `first_charge` -/

theorem first_charge_ok (blk : ssa.SsaBlock) (r : Std.Usize)
    (h : ssa.verify.first_charge blk = ok r) :
    r.val ≤ blk.instrs.val.length ∧
      ∀ hr : r.val < blk.instrs.val.length, IsCharge blk.instrs.val[r.val] := by
  unfold ssa.verify.first_charge ssa.verify.first_charge_loop at h
  refine loop_ind _ (fun (z : Std.Usize × Std.Usize) => blk.instrs.val.length - z.2.val)
    (fun z => z.2.val ≤ blk.instrs.val.length ∧ (z.1.val = blk.instrs.val.length ∨
      ∃ hr : z.1.val < blk.instrs.val.length, IsCharge blk.instrs.val[z.1.val]))
    (fun r => r.val ≤ blk.instrs.val.length ∧
      ∀ hr : r.val < blk.instrs.val.length, IsCharge blk.instrs.val[r.val]) ?_ _ _
    ⟨by simp, Or.inl (by simp)⟩ h
  rintro ⟨fd, k⟩ ⟨hk, hfd⟩
  simp only at hk hfd
  constructor
  · intro y hy
    simp only [ssa.verify.first_charge_loop.body] at hy
    split at hy
    · simp [bind_eq_ok] at hy
    · simp at hy; subst hy
      rcases hfd with h1 | ⟨hr, hc⟩
      · exact ⟨by omega, fun hr => absurd hr (by omega)⟩
      · exact ⟨by omega, fun _ => hc⟩
  · intro x' hx'
    simp only [ssa.verify.first_charge_loop.body] at hx'
    split at hx'
    · rename_i hlt
      have hkl : k.val < blk.instrs.val.length := by simpa using hlt
      rw [bind_eq_ok] at hx'; obtain ⟨f1, hf1, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hk1v := add1_ok _ _ hk1
      refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
      simp only
      split at hf1
      · rw [bind_eq_ok] at hf1; obtain ⟨si, hsi, hf1⟩ := hf1
        obtain ⟨hix, rfl⟩ := vidx_ok _ _ _ hsi
        generalize hins : blk.instrs.val[k.val] = si at hf1
        cases si with
        | RedsCheck c =>
          simp only at hf1
          split at hf1
          · rename_i hc; simp at hf1; subst hf1
            right; refine ⟨hkl, ?_⟩; rw [hins]; exact ⟨c, rfl, by simpa using hc⟩
          · simp at hf1; subst hf1; exact hfd
        | _ => simp at hf1; subst hf1; exact hfd
      · simp at hf1; subst hf1; exact hfd
    · simp at hx'

/-! ## `uncharged_succs` -/

theorem uncharged_loop0_ok (b : ssa.SsaBlock) (first : Std.Usize) (out : alloc.vec.Vec Std.U32)
    (v : alloc.vec.Vec ssa.SsaInstr) (st : ssa.SsaTerm) (o : alloc.vec.Vec Std.U32)
    (h : ssa.verify.uncharged_succs_loop0 b out first 0#usize = ok (v, st, o)) :
    v = b.instrs ∧ st = b.term ∧ (∀ x ∈ out.val, x ∈ o.val) ∧
      ∀ j (hj : j < b.instrs.val.length), j ≤ first.val →
        ∀ t, edgeOf b.instrs.val[j] = some t → t ∈ o.val := by
  unfold ssa.verify.uncharged_succs_loop0 at h
  refine loop_ind _ (fun (z : alloc.vec.Vec Std.U32 × Std.Usize) => b.instrs.val.length - z.2.val)
    (fun z => (∀ x ∈ out.val, x ∈ z.1.val) ∧ ∀ j (hj : j < b.instrs.val.length), j < z.2.val →
      j ≤ first.val → ∀ t, edgeOf b.instrs.val[j] = some t → t ∈ z.1.val)
    (fun r => r.1 = b.instrs ∧ r.2.1 = b.term ∧ (∀ x ∈ out.val, x ∈ r.2.2.val) ∧
      ∀ j (hj : j < b.instrs.val.length), j ≤ first.val →
        ∀ t, edgeOf b.instrs.val[j] = some t → t ∈ r.2.2.val) ?_ _ _
    ⟨fun x hx => hx, fun j _ hj => by simp at hj⟩ h
  rintro ⟨o1, k⟩ ⟨ho, hj⟩
  simp only at ho hj
  constructor
  · intro y hy
    simp only [ssa.verify.uncharged_succs_loop0.body] at hy
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      have : b.instrs.val.length ≤ k.val := by have := hge; simp at this; omega
      exact ⟨rfl, rfl, ho, fun j hjl hf t ht => hj j hjl (by omega) hf t ht⟩
  · intro x' hx'
    simp only [ssa.verify.uncharged_succs_loop0.body] at hx'
    split at hx'
    · rename_i hlt
      rw [bind_eq_ok] at hx'; obtain ⟨o2, ho2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hk1v := add1_ok _ _ hk1
      have hkl : k.val < b.instrs.val.length := by simpa using hlt
      -- `o2` extends `o1` and holds the edge of instruction `k` when uncharged.
      have hext : (∀ x ∈ o1.val, x ∈ o2.val) ∧
          (k.val ≤ first.val → ∀ t, edgeOf b.instrs.val[k.val] = some t → t ∈ o2.val) := by
        split at ho2
        · rename_i hf
          rw [bind_eq_ok] at ho2; obtain ⟨si, hsi, ho2⟩ := ho2
          obtain ⟨hix, rfl⟩ := vidx_ok _ _ _ hsi
          rw [instr_edge_eq, bind_ok] at ho2
          generalize he : edgeOf b.instrs.val[k.val] = eo at ho2
          cases eo with
          | none =>
            simp at ho2; subst ho2
            exact ⟨fun x hx => hx, fun _ t ht => by simp at ht⟩
          | some t0 =>
            simp only at ho2
            rw [push_ok _ _ _ ho2]
            exact ⟨fun x hx => List.mem_append_left _ hx,
              fun _ t ht => by simp at ht; subst ht; simp⟩
        · rename_i hf; simp at ho2; subst ho2
          exact ⟨fun x hx => hx, fun h' => absurd (by scalar_tac) hf⟩
      refine ⟨⟨fun x hx => hext.1 x (ho x hx), fun j hjl hjk hf t ht => ?_⟩, by simp only; omega⟩
      simp only at hjk
      by_cases e : j = k.val
      · subst e; exact hext.2 hf t ht
      · exact hext.1 t (hj j hjl (by omega) hf t ht)
    · simp at hx'

theorem uncharged_loop1_ok (ts : alloc.vec.Vec (ssa.BlockId × Std.Usize))
    (out o : alloc.vec.Vec Std.U32) (h : ssa.verify.uncharged_succs_loop1 out 0#usize ts = ok o) :
    (∀ x ∈ out.val, x ∈ o.val) ∧ ∀ p ∈ ts.val, p.1 ∈ o.val := by
  unfold ssa.verify.uncharged_succs_loop1 at h
  refine loop_ind _ (fun (z : alloc.vec.Vec Std.U32 × Std.Usize) => ts.val.length - z.2.val)
    (fun z => (∀ x ∈ out.val, x ∈ z.1.val) ∧ ∀ j (hj : j < ts.val.length), j < z.2.val →
      ts.val[j].1 ∈ z.1.val)
    (fun o => (∀ x ∈ out.val, x ∈ o.val) ∧ ∀ p ∈ ts.val, p.1 ∈ o.val) ?_ _ _
    ⟨fun x hx => hx, fun j _ hj => by simp at hj⟩ h
  rintro ⟨o1, k⟩ ⟨ho, hj⟩
  simp only at ho hj
  constructor
  · intro y hy
    simp only [ssa.verify.uncharged_succs_loop1.body] at hy
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      have : ts.val.length ≤ k.val := by have := hge; simp at this; omega
      refine ⟨ho, fun p hp => ?_⟩
      obtain ⟨j, hjl, rfl⟩ := List.getElem_of_mem hp
      exact hj j hjl (by omega)
  · intro x' hx'
    simp only [ssa.verify.uncharged_succs_loop1.body] at hx'
    split at hx'
    · rename_i hlt
      rw [bind_eq_ok] at hx'; obtain ⟨pr, hpr, hx'⟩ := hx'
      obtain ⟨hkl, rfl⟩ := vidx_ok _ _ _ hpr
      generalize hp : ts.val[k.val] = p at hx'
      obtain ⟨bi, bn⟩ := p
      replace hx' : (do
          let out1 ← alloc.vec.Vec.push o1 bi
          let k1 ← k + 1#usize
          ok (cont (out1, k1)) :
            Result (ControlFlow (alloc.vec.Vec Std.U32 × Std.Usize) (alloc.vec.Vec Std.U32))) =
          ok (cont x') := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨o2, ho2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hk1v := add1_ok _ _ hk1
      rw [push_ok _ _ _ ho2]
      refine ⟨⟨fun x hx => List.mem_append_left _ (ho x hx), fun j hjl hjk => ?_⟩,
        by simp only; omega⟩
      simp only at hjk
      by_cases e : j = k.val
      · subst e; rw [hp]; simp
      · exact List.mem_append_left _ (hj j hjl (by omega))
    · simp at hx'

/-- What `uncharged_succs` lists: every mid-block edge leaving at or before the first
charging `RedsCheck`, and every terminator edge of a block without one. -/
def UnchargedComplete (blk : ssa.SsaBlock) (s : List Std.U32) : Prop :=
  ∃ first : Nat, first ≤ blk.instrs.val.length ∧
    (∀ hr : first < blk.instrs.val.length, IsCharge blk.instrs.val[first]) ∧
    (∀ j (hj : j < blk.instrs.val.length), j ≤ first →
      ∀ t, edgeOf blk.instrs.val[j] = some t → t ∈ s) ∧
    (first = blk.instrs.val.length → ∀ t ∈ termTargets blk.term, t ∈ s)

theorem uncharged_succs_ok (blk : ssa.SsaBlock) (s : alloc.vec.Vec Std.U32)
    (h : ssa.verify.uncharged_succs blk (alloc.vec.Vec.new Std.U32) = ok s) :
    UnchargedComplete blk s.val := by
  unfold ssa.verify.uncharged_succs at h
  rw [bind_eq_ok] at h; obtain ⟨first, hfirst, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨⟨v, st, o⟩, hl0, h⟩ := h
  obtain ⟨rfl, rfl, -, hedges⟩ := uncharged_loop0_ok _ _ _ _ _ _ hl0
  obtain ⟨hle, hch⟩ := first_charge_ok _ _ hfirst
  replace h : (if first ≥ alloc.vec.Vec.len blk.instrs then do
      let ts ← ssa.verify.term_succs blk.term (alloc.vec.Vec.new (ssa.BlockId × Std.Usize))
      ssa.verify.uncharged_succs_loop1 o 0#usize ts
    else ok o) = ok s := h
  refine ⟨first.val, hle, hch, ?_, ?_⟩
  · split at h
    · rw [bind_eq_ok] at h; obtain ⟨ts, hts, h⟩ := h
      have := (uncharged_loop1_ok _ _ _ h).1
      exact fun j hj hf t ht => this t (hedges j hj hf t ht)
    · simp at h; subst h; exact hedges
  · intro heq t ht
    split at h
    · rw [bind_eq_ok] at h; obtain ⟨ts, hts, h⟩ := h
      obtain ⟨m, hm⟩ := term_succs_eq _ _ hts t ht
      exact (uncharged_loop1_ok _ _ _ h).2 _ hm
    · rename_i hn; exact absurd (by scalar_tac) hn

/-! ## `check_positions`, `check_reductions`, `verify_code` -/

theorem check_positions_inner_ok (pos : Slice Std.U32) (n : Std.Usize) (b : Std.Usize)
    (s : alloc.vec.Vec Std.U32) (e e' : Std.U8)
    (h : ssa.verify.check_positions_loop0_loop0 pos n e b s 0#usize = ok e') (he : e' = 0#u8) :
    e = 0#u8 ∧ ∀ t ∈ s.val, t.val < n.val →
      ∃ (hb : b.val < pos.val.length) (ht : t.val < pos.val.length),
        pos.val[b.val].val < pos.val[t.val].val := by
  unfold ssa.verify.check_positions_loop0_loop0 at h
  refine loop_ind _ (fun (z : Std.U8 × Std.Usize) => s.val.length - z.2.val)
    (fun z => z.1 = 0#u8 → e = 0#u8 ∧ ∀ j (hj : j < s.val.length), j < z.2.val →
      s.val[j].val < n.val → ∃ (hb : b.val < pos.val.length) (ht : s.val[j].val < pos.val.length),
        pos.val[b.val].val < pos.val[s.val[j].val].val)
    (fun e2 => e2 = 0#u8 → e = 0#u8 ∧ ∀ t ∈ s.val, t.val < n.val →
      ∃ (hb : b.val < pos.val.length) (ht : t.val < pos.val.length),
        pos.val[b.val].val < pos.val[t.val].val) ?_ _ _
    (fun h0 => ⟨h0, fun j _ hj => by simp at hj⟩) h he
  rintro ⟨e1, k⟩ hinv
  simp only at hinv
  constructor
  · intro y hy
    simp only [ssa.verify.check_positions_loop0_loop0.body] at hy
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      intro h0
      obtain ⟨a, c⟩ := hinv h0
      refine ⟨a, fun t ht hn => ?_⟩
      obtain ⟨j, hjl, rfl⟩ := List.getElem_of_mem ht
      exact c j hjl (by have := hge; simp at this; omega) hn
  · intro x' hx'
    simp only [ssa.verify.check_positions_loop0_loop0.body] at hx'
    split at hx'
    · rename_i hlt
      rw [bind_eq_ok] at hx'; obtain ⟨i1, hi1, hx'⟩ := hx'
      obtain ⟨hkl, rfl⟩ := vidx_ok _ _ _ hi1
      simp only [lift, bind_ok] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨e2, he2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hk1v := add1_ok _ _ hk1
      refine ⟨fun h0 => ?_, by simp only; omega⟩
      simp only at h0 ⊢
      -- this step kept `e2 = 0`
      have step : e1 = 0#u8 ∧ (s.val[k.val].val < n.val → ∃ (hb : b.val < pos.val.length)
          (ht : s.val[k.val].val < pos.val.length), pos.val[b.val].val < pos.val[s.val[k.val].val].val) := by
        split at he2
        · rename_i htn
          rw [bind_eq_ok] at he2; obtain ⟨i2, hi2, he2⟩ := he2
          rw [bind_eq_ok] at he2; obtain ⟨i3, hi3, he2⟩ := he2
          obtain ⟨hb, rfl⟩ := sidx_ok _ _ _ hi2
          obtain ⟨ht, rfl⟩ := sidx_ok _ _ _ hi3
          split at he2
          · simp at he2; subst he2; rw [c_cycle] at h0; simp at h0
          · rename_i hlt2; simp at he2; subst he2
            refine ⟨h0, fun _ => ⟨hb, by simpa using ht, ?_⟩⟩
            have := hlt2; simp at this; simpa using this
        · rename_i htn; simp at he2; subst he2
          exact ⟨h0, fun hn => absurd (by simpa using hn) htn⟩
      obtain ⟨a, c⟩ := hinv step.1
      refine ⟨a, fun j hj hjk hn => ?_⟩
      by_cases e : j = k.val
      · subst e; exact step.2 hn
      · exact c j hj (by omega) hn
    · simp at hx'

/-- The certificate that `check_positions` accepted: positions of all blocks, strictly
increasing along every uncharged edge between existing blocks. -/
def PosCert (f : ssa.SsaFunction) (pos : List Std.U32) : Prop :=
  ∀ b (hb : b < f.blocks.val.length), ∃ hp : b < pos.length, pos[b].val ≠ U32.max ∧
    ∃ s : List Std.U32, UnchargedComplete f.blocks.val[b] s ∧
      ∀ t ∈ s, t.val < f.blocks.val.length → ∃ ht : t.val < pos.length, pos[b].val < pos[t.val].val

theorem check_positions_ok (f : ssa.SsaFunction) (pos : Slice Std.U32)
    (h : ssa.verify.check_positions f pos = ok 0#u8) : PosCert f pos.val := by
  unfold ssa.verify.check_positions ssa.verify.check_positions_loop0 at h
  rw [c_ok] at h
  refine loop_ind _ (fun (z : Std.U8 × Std.Usize) => f.blocks.val.length - z.2.val)
    (fun z => z.1 = 0#u8 → ∀ b (hb : b < f.blocks.val.length), b < z.2.val →
      ∃ hp : b < pos.val.length, pos.val[b].val ≠ U32.max ∧
      ∃ s : List Std.U32, UnchargedComplete f.blocks.val[b] s ∧
        ∀ t ∈ s, t.val < f.blocks.val.length → ∃ ht : t.val < pos.val.length,
          pos.val[b].val < pos.val[t.val].val)
    (fun e => e = 0#u8 → PosCert f pos.val) ?_ _ _
    (fun _ b _ hb => by simp at hb) h rfl
  rintro ⟨e1, b⟩ hinv
  simp only at hinv
  constructor
  · intro y hy
    simp only [ssa.verify.check_positions_loop0.body] at hy
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      intro h0 b' hb'
      exact hinv h0 b' hb' (by have := hge; simp at this; omega)
  · intro x' hx'
    simp only [ssa.verify.check_positions_loop0.body] at hx'
    split at hx'
    · rename_i hlt
      have hbl : b.val < f.blocks.val.length := by simpa using hlt
      rw [bind_eq_ok] at hx'; obtain ⟨i, hi, hx'⟩ := hx'
      obtain ⟨hbp, rfl⟩ := sidx_ok _ _ _ hi
      rw [bind_eq_ok] at hx'; obtain ⟨e1', he1, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨sb, hsb, hx'⟩ := hx'
      obtain ⟨hbl', rfl⟩ := vidx_ok _ _ _ hsb
      rw [bind_eq_ok] at hx'; obtain ⟨s, hs, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨e2, he2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨b1, hb1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hb1v := add1_ok _ _ hb1
      refine ⟨fun h0 => ?_, by simp only; omega⟩
      simp only at h0 ⊢
      obtain ⟨he1z, hedges⟩ := check_positions_inner_ok _ _ _ _ _ _ he2 h0
      have hnone : pos.val[b.val].val ≠ U32.max ∧ e1 = 0#u8 := by
        split at he1
        · simp at he1; subst he1; rw [c_cycle] at he1z; simp at he1z
        · rename_i hne; simp at he1; subst he1
          refine ⟨fun heq => hne ?_, he1z⟩
          apply UScalar.eq_of_val_eq; rw [heq, none_val]
      intro b' hb' hlt'
      by_cases e : b' = b.val
      · subst e
        refine ⟨hbp, hnone.1, s.val, uncharged_succs_ok _ _ hs, fun t ht hn => ?_⟩
        obtain ⟨_, ht', hlt3⟩ := hedges t ht (by simpa using hn)
        exact ⟨ht', hlt3⟩
      · exact hinv hnone.2 b' hb' (by omega)
    · simp at hx'

theorem check_reductions_ok (f : ssa.SsaFunction) (h : ssa.verify.check_reductions f = ok 0#u8) :
    ∃ pos : List Std.U32, PosCert f pos := by
  unfold ssa.verify.check_reductions at h
  rw [bind_eq_ok] at h; obtain ⟨indeg, -, h⟩ := h
  change Std.bind (ssa.verify.check_reductions_loop0 _ _ _ _ _) _ = ok 0#u8 at h
  rw [bind_eq_ok] at h; obtain ⟨⟨i1, s1⟩, -, h⟩ := h
  change Std.bind (alloc.vec.Vec.resize _ _ _ _) _ = ok 0#u8 at h
  rw [bind_eq_ok] at h; obtain ⟨pos, -, h⟩ := h
  change Std.bind (ssa.verify.check_reductions_loop1 _ _ _ _ _) _ = ok 0#u8 at h
  rw [bind_eq_ok] at h; obtain ⟨⟨qu, p1⟩, -, h⟩ := h
  change Std.bind (ssa.verify.check_reductions_loop2 _ _ _ _ _ _) _ = ok 0#u8 at h
  rw [bind_eq_ok] at h; obtain ⟨p2, -, h⟩ := h
  exact ⟨_, check_positions_ok f _ h⟩

theorem verify_code_reds (f : ssa.SsaFunction) (h : ssa.verify.verify_code f = ok 0#u8) :
    ∃ pos : List Std.U32, PosCert f pos := by
  unfold ssa.verify.verify_code at h
  rw [bind_eq_ok] at h; obtain ⟨e, he, h⟩ := h
  split at h
  · rename_i hne; simp at h; subst h; simp [c_ok] at hne
  · rw [bind_eq_ok] at h; obtain ⟨g, hg, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨o, ho, h⟩ := h
    split at h
    · simp at h; unfold ssa.verify.VERIFY_DEF_TWICE at h; simp at h
    · rw [bind_eq_ok] at h; obtain ⟨⟨idom, rpo⟩, hd, h⟩ := h
      change Std.bind (ssa.verify.dom_intervals _) _ = ok 0#u8 at h
      rw [bind_eq_ok] at h; obtain ⟨⟨pre, post⟩, hi, h⟩ := h
      change Std.bind (ssa.verify.check_all_uses _ _ _) _ = ok 0#u8 at h
      rw [bind_eq_ok] at h; obtain ⟨e1, he1, h⟩ := h
      split at h
      · rename_i hne; simp at h; subst h; simp [c_ok] at hne
      · change Std.bind (ssa.verify.check_dom_certificate _ _ _ _) _ = ok 0#u8 at h
        rw [bind_eq_ok] at h; obtain ⟨valid, _, h⟩ := h
        cases valid
        · simp [ssa.verify.VERIFY_DOM_CERTIFICATE] at h
        · exact check_reductions_ok f h

end BeamcProofs.Ssa
