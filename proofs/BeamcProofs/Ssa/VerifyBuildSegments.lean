/-
  Structural soundness of `ssa.verify.build_segments` (`BeamcCore.Opt.ssa.verify.build_segments`).

  Given `ssa.verify.build_segments f = ok g` (and the single U32 instruction-index bound
  `(f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32` matching the `as u32`
  cast on `ibase`), this module proves the exact segment layout and successor-edge completeness
  of `g`:
  1. `base_len` & `base_val`: `g.base[b].val = blockBase f b` (in particular `g.base[0] = 0#u32`).
  2. `seg_of_val`: `SegGraph.seg_of g b i = ok s → s.val = segOffset blk.instrs i`.
  3. `term_node_val`: `term_node g blk b = ok node → node.val = blockBase f b + segOffset blk.instrs blk.instrs.length`.
  4. `intra_edge`: every intra-block segment step `blockBase f b + s → blockBase f b + s + 1`
     is a `SegmentEdge g`.
  5. `fail_edge`: every mid-block edge `edgeOf blk.instrs[k] = some t` (with `t < nb`)
     produces `SegmentEdge g (blockBase f b + segOffset blk.instrs k) (blockBase f t)`.
  6. `term_edge`: every terminator target `t ∈ termTargets blk.term` (with `t < nb`)
     produces `SegmentEdge g (blockBase f b + segOffset blk.instrs blk.instrs.length) (blockBase f t)`.
-/
import BeamcProofs.Ssa.VerifyDomPaths
import BeamcProofs.Opt.EscapeClaimIndex

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Ssa
open BeamcCore.Opt
open BeamcProofs.Opt.Escape (vidx_mut_ok)

/-! ## Pure segment-offset and block-base arithmetic -/

def segEdgeCount (ins : ssa.SsaInstr) : Nat :=
  if (edgeOf ins).isSome then 1 else 0

def segOffset (instrs : List ssa.SsaInstr) (k : Nat) : Nat :=
  ((instrs.take k).map segEdgeCount).sum

def blockSegCount (blk : ssa.SsaBlock) : Nat :=
  segOffset blk.instrs.val blk.instrs.val.length + 1

def blockBase (f : ssa.SsaFunction) (b : Nat) : Nat :=
  ((f.blocks.val.take b).map blockSegCount).sum

def instrOffset (f : ssa.SsaFunction) (b : Nat) : Nat :=
  ((f.blocks.val.take b).map (fun blk => blk.instrs.val.length)).sum

theorem segOffset_zero (instrs : List ssa.SsaInstr) : segOffset instrs 0 = 0 := by
  simp [segOffset]

theorem segOffset_succ {instrs : List ssa.SsaInstr} {k : Nat} (hk : k < instrs.length) :
    segOffset instrs (k + 1) = segOffset instrs k + segEdgeCount (instrs[k]'hk) := by
  rw [segOffset, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.map_append, List.sum_append]
  simp [segOffset]

theorem segOffset_mono {instrs : List ssa.SsaInstr} {k1 k2 : Nat} (h : k1 ≤ k2) :
    segOffset instrs k1 ≤ segOffset instrs k2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m hle ih =>
    by_cases hm : m < instrs.length
    · rw [segOffset_succ hm]; omega
    · have h1 : instrs.take (m + 1) = instrs := List.take_of_length_le (by omega)
      have h2 : instrs.take m = instrs := List.take_of_length_le (by omega)
      simp only [segOffset, h1, h2] at ih ⊢; exact ih

theorem segOffset_exists_edge {instrs : List ssa.SsaInstr} :
    ∀ {n s : Nat} (hn : n ≤ instrs.length), s < segOffset instrs n →
      ∃ (k : Nat) (hk : k < n),
        segOffset instrs k = s ∧ (edgeOf (instrs[k]'(Nat.lt_of_lt_of_le hk hn))).isSome := by
  intro n
  induction n with
  | zero => intro s _ hs; simp [segOffset_zero] at hs
  | succ m ih =>
    intro s hm hs
    have hmLt : m < instrs.length := by omega
    rw [segOffset_succ hmLt] at hs
    by_cases hsm : s < segOffset instrs m
    · obtain ⟨k, hk, hEq, hsome⟩ := ih (by omega) hsm
      exact ⟨k, Nat.lt_succ_of_lt hk, hEq, hsome⟩
    · have hge : segOffset instrs m ≤ s := Nat.le_of_not_lt hsm
      have hec : segEdgeCount (instrs[m]'hmLt) = 1 := by
        unfold segEdgeCount at hs ⊢
        split at hs <;> simp_all; omega
      have hsome : (edgeOf (instrs[m]'hmLt)).isSome = true := by
        unfold segEdgeCount at hec
        split at hec
        · assumption
        · omega
      exact ⟨m, Nat.lt_succ_self m, by omega, hsome⟩

theorem blockBase_zero (f : ssa.SsaFunction) : blockBase f 0 = 0 := by
  simp [blockBase]

theorem blockBase_succ {f : ssa.SsaFunction} {b : Nat} (hb : b < f.blocks.val.length) :
    blockBase f (b + 1) = blockBase f b + blockSegCount (f.blocks.val[b]'hb) := by
  rw [blockBase, List.take_add_one, List.getElem?_eq_getElem hb, Option.toList_some,
    List.map_append, List.sum_append]
  simp [blockBase]

theorem blockBase_mono {f : ssa.SsaFunction} {b1 b2 : Nat} (h : b1 ≤ b2) :
    blockBase f b1 ≤ blockBase f b2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m hle ih =>
    by_cases hm : m < f.blocks.val.length
    · rw [blockBase_succ hm]; unfold blockSegCount; omega
    · have h1 : f.blocks.val.take (m + 1) = f.blocks.val := List.take_of_length_le (by omega)
      have h2 : f.blocks.val.take m = f.blocks.val := List.take_of_length_le (by omega)
      simp only [blockBase, h1, h2] at ih ⊢; exact ih

theorem blockBase_disjoint {f : ssa.SsaFunction} {b1 b2 u : Nat}
    (_hb1 : b1 < f.blocks.val.length) (_hb2 : b2 < f.blocks.val.length)
    (hu1 : blockBase f b1 ≤ u) (hu1' : u < blockBase f (b1 + 1))
    (hu2 : blockBase f b2 ≤ u) (hu2' : u < blockBase f (b2 + 1)) :
    b1 = b2 := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : blockBase f (b1 + 1) ≤ blockBase f b2 := blockBase_mono (Nat.succ_le_of_lt hlt)
    omega
  · have hle : blockBase f (b2 + 1) ≤ blockBase f b1 := blockBase_mono (Nat.succ_le_of_lt hgt)
    omega

theorem instrOffset_zero (f : ssa.SsaFunction) : instrOffset f 0 = 0 := by
  simp [instrOffset]

theorem instrOffset_succ {f : ssa.SsaFunction} {b : Nat} (hb : b < f.blocks.val.length) :
    instrOffset f (b + 1) = instrOffset f b + (f.blocks.val[b]'hb).instrs.val.length := by
  rw [instrOffset, List.take_add_one, List.getElem?_eq_getElem hb, Option.toList_some,
    List.map_append, List.sum_append]
  simp [instrOffset]

theorem instrOffset_mono {f : ssa.SsaFunction} {b1 b2 : Nat} (h : b1 ≤ b2) :
    instrOffset f b1 ≤ instrOffset f b2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m hle ih =>
    by_cases hm : m < f.blocks.val.length
    · rw [instrOffset_succ hm]; omega
    · have h1 : f.blocks.val.take (m + 1) = f.blocks.val := List.take_of_length_le (by omega)
      have h2 : f.blocks.val.take m = f.blocks.val := List.take_of_length_le (by omega)
      simp only [instrOffset, h1, h2] at ih ⊢; exact ih

private theorem edge_count_eq (ins : ssa.SsaInstr) :
    ssa.verify.edge_count ins = ok (if (edgeOf ins).isSome then 1#u32 else 0#u32) := by
  unfold ssa.verify.edge_count
  rw [instr_edge_eq, bind_ok]
  cases edgeOf ins <;> rfl

private theorem u32_add_ok (a b c : Std.U32) (h : a + b = ok c) : c.val = a.val + b.val := by
  have := UScalar.add_equiv a b
  rw [h] at this; simp at this; simpa using this.2.1

private theorem list_sum_map_set_add {l : List Std.U32} {idx : Nat} {v : Std.U32}
    (hidx : idx < l.length) (hv : v.val = (l[idx]'hidx).val + 1) :
    ((l.set idx v).map UScalar.val).sum = (l.map UScalar.val).sum + 1 := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons a tl ih =>
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons, List.getElem_cons_zero] at hv ⊢
      omega
    | succ j =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ] at hv ⊢
      have htl := ih (Nat.lt_of_succ_lt_succ hidx) hv
      omega

private theorem list_sum_map_replicate_zero (n : Nat) :
    ((List.replicate n (0#u32)).map UScalar.val).sum = 0 := by
  induction n with
  | zero => rfl
  | succ _ _ => simp [List.replicate_succ]

private theorem resize_new_u32_ok (n : Std.Usize) (v : alloc.vec.Vec Std.U32)
    (h : alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) n 0#u32 = ok v) :
    v.val = List.replicate n.val 0#u32 := by
  have hs := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) n 0#u32 rfl
  rw [h] at hs
  simpa [List.resize] using (WP.spec_ok v).mp hs

/-! ## Loop 1: `base`, `ibase`, `seg`, `total` -/

private theorem build_segments_loop1_loop0_spec
    (blocks : alloc.vec.Vec ssa.SsaBlock) (b : Std.Usize) (hb : b.val < blocks.val.length)
    (seg0 : alloc.vec.Vec Std.U32) (seg1 : alloc.vec.Vec Std.U32) (s1 : Std.U32)
    (hrun : ssa.verify.build_segments_loop1_loop0 blocks b seg0 0#u32 0#usize = ok (seg1, s1)) :
    let blk := blocks.val[b.val]'hb
    seg1.val.length = seg0.val.length + blk.instrs.val.length ∧
    (∀ i < seg0.val.length, seg1.val[i]? = seg0.val[i]?) ∧
    (∀ k, k < blk.instrs.val.length →
      ∃ v, seg1.val[seg0.val.length + k]? = some v ∧ v.val = segOffset blk.instrs.val k) ∧
    s1.val = segOffset blk.instrs.val blk.instrs.val.length := by
  intro blk
  unfold ssa.verify.build_segments_loop1_loop0 at hrun
  refine loop_ind _
    (fun (z : alloc.vec.Vec Std.U32 × Std.U32 × Std.Usize) => blk.instrs.val.length - z.2.2.val)
    (fun z =>
      z.2.2.val ≤ blk.instrs.val.length ∧
      z.1.val.length = seg0.val.length + z.2.2.val ∧
      (∀ i < seg0.val.length, z.1.val[i]? = seg0.val[i]?) ∧
      (∀ k < z.2.2.val, ∃ v, z.1.val[seg0.val.length + k]? = some v ∧ v.val = segOffset blk.instrs.val k) ∧
      z.2.1.val = segOffset blk.instrs.val z.2.2.val)
    (fun res =>
      res.1.val.length = seg0.val.length + blk.instrs.val.length ∧
      (∀ i < seg0.val.length, res.1.val[i]? = seg0.val[i]?) ∧
      (∀ k (hk : k < blk.instrs.val.length),
        ∃ v, res.1.val[seg0.val.length + k]? = some v ∧ v.val = segOffset blk.instrs.val k) ∧
      res.2.val = segOffset blk.instrs.val blk.instrs.val.length)
    ?_ _ _
    ⟨Nat.zero_le _, by simp, fun _ _ => rfl, fun _ hk => (Nat.not_lt_zero _ hk).elim, by simp [segOffset_zero]⟩
    hrun
  rintro ⟨seg, s, k⟩ ⟨hkLe, hlen, hpre, hnew, hsEq⟩
  simp only at hkLe hlen hpre hnew hsEq
  constructor
  · intro y hy
    simp only [ssa.verify.build_segments_loop1_loop0.body] at hy
    rw [bind_eq_ok] at hy; obtain ⟨sb, hsb, hy⟩ := hy
    obtain ⟨_, hsbEq⟩ := vidx_ok _ _ _ hsb
    have hsbBlk : sb = blk := hsbEq
    subst hsbBlk
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hge
      have hkEq : k.val = blk.instrs.val.length := by
        have : ¬ k.val < blk.instrs.val.length := by simpa using hge
        omega
      cases Result.ok_injective hy
      exact ⟨hkEq ▸ hlen, hpre, fun j hj => hnew j (hkEq.symm ▸ hj), hkEq ▸ hsEq⟩
  · intro x' hx'
    simp only [ssa.verify.build_segments_loop1_loop0.body] at hx'
    rw [bind_eq_ok] at hx'; obtain ⟨sb, hsb, hx'⟩ := hx'
    obtain ⟨_, hsbEq⟩ := vidx_ok _ _ _ hsb
    have hsbBlk : sb = blk := hsbEq
    subst hsbBlk
    split at hx'
    · rename_i hlt
      have hkLt : k.val < blk.instrs.val.length := by simpa using hlt
      rw [bind_eq_ok] at hx'; obtain ⟨seg', hpush, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨si, hsi, hx'⟩ := hx'
      obtain ⟨_, hsiEq⟩ := vidx_ok _ _ _ hsi
      rw [bind_eq_ok] at hx'; obtain ⟨ec, hec, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨s', hs', hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k', hk', hx'⟩ := hx'
      cases Result.ok_injective hx'
      have hpushVal := push_ok _ _ _ hpush
      have hk'Val := add1_ok _ _ hk'
      have hs'Val := u32_add_ok _ _ _ hs'
      have hecVal : ec.val = segEdgeCount (blk.instrs.val[k.val]'hkLt) := by
        rw [hsiEq, edge_count_eq] at hec
        cases Result.ok_injective hec
        unfold segEdgeCount; split <;> rfl
      refine ⟨⟨by simp only; omega, ?_, ?_, ?_, ?_⟩, by simp only; omega⟩
      · simp only [hpushVal, List.length_append, List.length_singleton]; omega
      · intro i hi
        simp only [hpushVal, List.getElem?_append_left (by omega : i < seg.val.length)]
        exact hpre i hi
      · intro j hj
        simp only at hj
        by_cases hjk : j = k.val
        · subst hjk
          refine ⟨s, ?_, hsEq⟩
          simp only [hpushVal, ← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        · obtain ⟨v, hv, hvEq⟩ := hnew j (by omega)
          refine ⟨v, ?_, hvEq⟩
          simp only [hpushVal, List.getElem?_append_left (by omega : seg0.val.length + j < seg.val.length)]
          exact hv
      · simp only [hs'Val, hsEq, hecVal, hk'Val, segOffset_succ hkLt]
    · simp at hx'

private theorem build_segments_loop1_spec (f : ssa.SsaFunction)
    (hinstrBound : (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (base0 ibase0 seg0 : alloc.vec.Vec Std.U32)
    (hb0 : base0.val = []) (hib0 : ibase0.val = []) (hs0 : seg0.val = [])
    (base1 ibase1 seg1 : alloc.vec.Vec Std.U32) (total : Std.U32)
    (hrun : ssa.verify.build_segments_loop1 f.blocks (alloc.vec.Vec.len f.blocks)
      base0 ibase0 0#usize seg0 0#u32 = ok (base1, ibase1, seg1, total)) :
    base1.val.length = f.blocks.val.length ∧
    ibase1.val.length = f.blocks.val.length ∧
    (∀ b (hb : b < base1.val.length), (base1.val[b]'hb).val = blockBase f b) ∧
    (∀ b (hb : b < ibase1.val.length), (ibase1.val[b]'hb).val = instrOffset f b) ∧
    (∀ b (hb : b < f.blocks.val.length) k, k < (f.blocks.val[b]'hb).instrs.val.length →
      ∃ v, seg1.val[instrOffset f b + k]? = some v ∧ v.val = segOffset (f.blocks.val[b]'hb).instrs.val k) ∧
    total.val = blockBase f f.blocks.val.length := by
  unfold ssa.verify.build_segments_loop1 at hrun
  refine loop_ind _
    (fun (z : alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × Std.Usize × alloc.vec.Vec Std.U32 × Std.U32) =>
      f.blocks.val.length - z.2.2.1.val)
    (fun z =>
      z.2.2.1.val ≤ f.blocks.val.length ∧
      z.1.val.length = z.2.2.1.val ∧
      z.2.1.val.length = z.2.2.1.val ∧
      z.2.2.2.1.val.length = instrOffset f z.2.2.1.val ∧
      (∀ b (hb : b < z.1.val.length), (z.1.val[b]'hb).val = blockBase f b) ∧
      (∀ b (hb : b < z.2.1.val.length), (z.2.1.val[b]'hb).val = instrOffset f b) ∧
      (∀ b (hb : b < z.2.2.1.val) (hb' : b < f.blocks.val.length)
         k (hk : k < (f.blocks.val[b]'hb').instrs.val.length),
        ∃ v, z.2.2.2.1.val[instrOffset f b + k]? = some v ∧
          v.val = segOffset (f.blocks.val[b]'hb').instrs.val k) ∧
      z.2.2.2.2.val = blockBase f z.2.2.1.val)
    (fun res =>
      res.1.val.length = f.blocks.val.length ∧
      res.2.1.val.length = f.blocks.val.length ∧
      (∀ b (hb : b < res.1.val.length), (res.1.val[b]'hb).val = blockBase f b) ∧
      (∀ b (hb : b < res.2.1.val.length), (res.2.1.val[b]'hb).val = instrOffset f b) ∧
      (∀ b (hb : b < f.blocks.val.length) k (hk : k < (f.blocks.val[b]'hb).instrs.val.length),
        ∃ v, res.2.2.1.val[instrOffset f b + k]? = some v ∧
          v.val = segOffset (f.blocks.val[b]'hb).instrs.val k) ∧
      res.2.2.2.val = blockBase f f.blocks.val.length)
    ?_ _ _
    ⟨Nat.zero_le _, by simp [hb0], by simp [hib0], by simp [hs0, instrOffset_zero],
      fun _ hb => by simp [hb0] at hb, fun _ hb => by simp [hib0] at hb,
      fun _ hb => (Nat.not_lt_zero _ hb).elim, by simp [blockBase_zero]⟩
    hrun
  rintro ⟨base, ibase, b, seg, tot⟩ ⟨hbLe, hblen, hiblen, hslen, hbase, hibase, hseg, htot⟩
  simp only at hbLe hblen hiblen hslen hbase hibase hseg htot
  constructor
  · intro y hy
    simp only [ssa.verify.build_segments_loop1.body] at hy
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hge
      have hbEq : b.val = f.blocks.val.length := by
        have : ¬ b.val < f.blocks.val.length := by simpa using hge
        omega
      cases Result.ok_injective hy
      exact ⟨hbEq ▸ hblen, hbEq ▸ hiblen, hbase, hibase,
        fun j hj => hseg j (hbEq.symm ▸ hj) hj, hbEq ▸ htot⟩
  · intro x' hx'
    simp only [ssa.verify.build_segments_loop1.body] at hx'
    split at hx'
    · rename_i hlt
      have hbLt : b.val < f.blocks.val.length := by simpa using hlt
      obtain ⟨base', hpushB, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      simp only [lift, bind_ok] at hx'
      obtain ⟨ibase', hpushIB, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      obtain ⟨⟨seg', s⟩, hloop0, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      obtain ⟨i2, hi2, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      obtain ⟨tot', htot', hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      obtain ⟨b', hb', hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      cases Result.ok_injective hx'
      have hpushBVal := push_ok _ _ _ hpushB
      have hpushIBVal := push_ok _ _ _ hpushIB
      obtain ⟨hseg'Len, hseg'Pre, hseg'New, hsVal⟩ :=
        build_segments_loop1_loop0_spec f.blocks b hbLt seg seg' s hloop0
      have hi2Val := u32_add_ok _ _ _ hi2
      have htot'Val := u32_add_ok _ _ _ htot'
      have hb'Val := add1_ok _ _ hb'
      have hsegLenLt32 : seg.val.length < 2 ^ 32 := by
        have hle := instrOffset_mono (f := f) hbLe
        have hfull : instrOffset f f.blocks.val.length =
            (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum := by
          simp [instrOffset, List.take_length]
        omega
      have hcastSeg : (UScalar.cast .U32 (alloc.vec.Vec.len seg) : Std.U32).val = seg.val.length := by
        simpa [UScalar.size, UScalarTy.numBits] using Nat.mod_eq_of_lt hsegLenLt32
      refine ⟨⟨by simp only; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp only; omega⟩
      · simp only [hpushBVal, List.length_append, List.length_singleton]; omega
      · simp only [hpushIBVal, List.length_append, List.length_singleton]; omega
      · simp only [hseg'Len, hslen, hb'Val, instrOffset_succ hbLt]
      · intro j hj
        simp only at hj
        by_cases hjb : j = b.val
        · subst hjb
          have : base'.val[b.val]'(by simp [hpushBVal]; omega) = tot := by
            simp [hpushBVal, List.getElem_append_right (by omega : base.val.length ≤ b.val), hblen]
          rw [this, htot]
        · have hjLt : j < base.val.length := by rw [hpushBVal, List.length_append, List.length_singleton] at hj; omega
          have : base'.val[j]'hj = base.val[j]'hjLt := by
            simp [hpushBVal, List.getElem_append_left hjLt]
          rw [this]; exact hbase j hjLt
      · intro j hj
        simp only at hj
        by_cases hjb : j = b.val
        · subst hjb
          have : ibase'.val[b.val]'hj = UScalar.cast .U32 (alloc.vec.Vec.len seg) := by
            simp [hpushIBVal, List.getElem_append_right (by omega : ibase.val.length ≤ b.val), hiblen]
          rw [this, hcastSeg, hslen]
        · have hjLt : j < ibase.val.length := by rw [hpushIBVal, List.length_append, List.length_singleton] at hj; omega
          have : ibase'.val[j]'hj = ibase.val[j]'hjLt := by
            simp [hpushIBVal, List.getElem_append_left hjLt]
          rw [this]; exact hibase j hjLt
      · intro j hj hj' k hk
        simp only at hj
        by_cases hjb : j = b.val
        · subst hjb
          rw [← hslen]
          exact hseg'New k hk
        · obtain ⟨v, hv, hvEq⟩ := hseg j (by omega) hj' k hk
          have hltSeg : instrOffset f j + k < seg.val.length :=
            (List.getElem?_eq_some_iff.mp hv).1
          exact ⟨v, by rw [hseg'Pre _ hltSeg]; exact hv, hvEq⟩
      · simp [htot'Val, htot, hi2Val, hsVal, hb'Val, blockBase_succ hbLt, blockSegCount]
    · simp at hx'

/-! ## Loops 3 & 4: automatic `slist.val.length < 2 ^ 32` -/

private theorem build_segments_loop3_sum (slist : alloc.vec.Vec Std.U32)
    (pstart0 pstart1 : alloc.vec.Vec Std.U32) (n : Nat)
    (hlen0 : pstart0.val.length = n + 1)
    (hsum0 : (pstart0.val.map UScalar.val).sum = 0)
    (hrun : ssa.verify.build_segments_loop3 slist pstart0 0#usize = ok pstart1) :
    pstart1.val.length = n + 1 ∧ (pstart1.val.map UScalar.val).sum = slist.val.length := by
  unfold ssa.verify.build_segments_loop3 at hrun
  refine loop_ind _
    (fun (z : alloc.vec.Vec Std.U32 × Std.Usize) => slist.val.length - z.2.val)
    (fun z => z.2.val ≤ slist.val.length ∧ z.1.val.length = n + 1 ∧
      (z.1.val.map UScalar.val).sum = z.2.val)
    (fun res => res.val.length = n + 1 ∧ (res.val.map UScalar.val).sum = slist.val.length)
    ?_ _ _ ⟨Nat.zero_le _, hlen0, hsum0⟩ hrun
  rintro ⟨ps, k⟩ ⟨hkLe, hlen, hsum⟩
  simp only at hkLe hlen hsum
  constructor
  · intro y hy
    simp only [ssa.verify.build_segments_loop3.body] at hy
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hge
      have hkEq : k.val = slist.val.length := by
        have : ¬ k.val < slist.val.length := by simpa using hge
        omega
      cases Result.ok_injective hy
      exact ⟨hlen, hkEq ▸ hsum⟩
  · intro x' hx'
    simp only [ssa.verify.build_segments_loop3.body] at hx'
    split at hx'
    · rename_i hlt
      have hkLt : k.val < slist.val.length := by simpa using hlt
      obtain ⟨i1, _, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      simp only [lift, bind_ok] at hx'
      obtain ⟨i3, _, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      obtain ⟨⟨i4, back⟩, hmut, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      obtain ⟨hi3Lt, hi4Eq, hbackEq⟩ := vidx_mut_ok _ _ _ _ hmut
      obtain ⟨i5, hi5, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      obtain ⟨k1, hk1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      cases Result.ok_injective hx'
      have hi5Val := u32_add_ok _ _ _ hi5
      have hk1Val := add1_ok _ _ hk1
      refine ⟨⟨by simp only; omega, ?_, ?_⟩, by simp only; omega⟩
      · simp only [hbackEq, alloc.vec.Vec.set_val_eq, List.length_set, hlen]
      · simp only [hbackEq, alloc.vec.Vec.set_val_eq]
        rw [list_sum_map_set_add hi3Lt (by rw [hi5Val, hi4Eq]; rfl), hsum, hk1Val]
    · simp at hx'

private theorem build_segments_loop4_sum (n : Std.Usize)
    (pstart1 pstart2 : alloc.vec.Vec Std.U32)
    (hlen1 : pstart1.val.length = n.val + 1)
    (hrun : ssa.verify.build_segments_loop4 n pstart1 0#usize = ok pstart2) :
    (pstart1.val.map UScalar.val).sum < 2 ^ 32 := by
  have hgen : ∃ (hnLt : n.val < pstart2.val.length),
      (pstart2.val[n.val]'hnLt).val = (pstart1.val.map UScalar.val).sum := by
    unfold ssa.verify.build_segments_loop4 at hrun
    refine loop_ind _
      (fun (z : alloc.vec.Vec Std.U32 × Std.Usize) => n.val - z.2.val)
      (fun z =>
        z.2.val ≤ n.val ∧
        z.1.val.length = n.val + 1 ∧
        (∀ hvLt : z.2.val < z.1.val.length,
          (z.1.val[z.2.val]'hvLt).val = ((pstart1.val.take (z.2.val + 1)).map UScalar.val).sum) ∧
        (∀ j (hj1 : j < z.1.val.length) (hj2 : j < pstart1.val.length),
          z.2.val < j → z.1.val[j]'hj1 = pstart1.val[j]'hj2))
      (fun res =>
        ∃ (hnLt : n.val < res.val.length),
          (res.val[n.val]'hnLt).val = (pstart1.val.map UScalar.val).sum)
      ?_ _ _
      ⟨Nat.zero_le _, hlen1, fun hvLt => by
        rw [List.take_add_one, List.getElem?_eq_getElem hvLt, Option.toList_some]; simp,
        fun _ _ _ _ => rfl⟩
      hrun
    rintro ⟨ps, v⟩ ⟨hvLe, hlen, hcur, htail⟩
    simp only at hvLe hlen hcur htail
    constructor
    · intro y hy
      simp only [ssa.verify.build_segments_loop4.body] at hy
      split at hy
      · simp [bind_eq_ok] at hy
      · rename_i hge
        have hvEq : v.val = n.val := by
          have : ¬ v.val < n.val := by simpa using hge
          omega
        cases Result.ok_injective hy
        refine ⟨by omega, ?_⟩
        have h1 := hcur (by omega)
        simpa [hvEq, ← hlen1, List.take_length] using h1
    · intro x' hx'
      simp only [ssa.verify.build_segments_loop4.body] at hx'
      split at hx'
      · rename_i hlt
        have hvLt : v.val < n.val := by simpa using hlt
        obtain ⟨i, hi, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨_, hiEq⟩ := vidx_ok _ _ _ hi
        obtain ⟨v1, hv1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨⟨i2, back⟩, hmut, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨hv1Lt, hi2Eq, hbackEq⟩ := vidx_mut_ok _ _ _ _ hmut
        obtain ⟨i3, hi3, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        cases Result.ok_injective hx'
        have hv1Val := add1_ok _ _ hv1
        have hi3Val := u32_add_ok _ _ _ hi3
        refine ⟨⟨by simp only; omega, ?_, ?_, ?_⟩, by simp only; omega⟩
        · simp only [hbackEq, alloc.vec.Vec.set_val_eq, List.length_set, hlen]
        · intro hv1In
          have hv1In1 : v1.val < pstart1.val.length := by omega
          have hsetAt : (back i3).val[v1.val]'hv1In = i3 := by
            simp [hbackEq, alloc.vec.Vec.set_val_eq]
          have htake : ((pstart1.val.take (v1.val + 1)).map UScalar.val).sum =
              ((pstart1.val.take (v.val + 1)).map UScalar.val).sum + (pstart1.val[v1.val]'hv1In1).val := by
            have h1 : pstart1.val[v.val + 1]'(by omega) = pstart1.val[v1.val]'hv1In1 := by
              congr 1; exact hv1Val.symm
            have h2 : ((pstart1.val.take (v.val + 1 + 1)).map UScalar.val).sum =
                ((pstart1.val.take (v.val + 1)).map UScalar.val).sum + (pstart1.val[v.val + 1]'(by omega)).val := by
              rw [List.take_add_one, List.getElem?_eq_getElem (by omega : v.val + 1 < pstart1.val.length),
                Option.toList_some, List.map_append, List.sum_append]
              simp
            calc ((pstart1.val.take (v1.val + 1)).map UScalar.val).sum
                = ((pstart1.val.take (v.val + 1 + 1)).map UScalar.val).sum := by rw [hv1Val]
              _ = ((pstart1.val.take (v.val + 1)).map UScalar.val).sum + (pstart1.val[v.val + 1]'(by omega)).val := h2
              _ = ((pstart1.val.take (v.val + 1)).map UScalar.val).sum + (pstart1.val[v1.val]'hv1In1).val := by rw [h1]
          rw [hsetAt, hi3Val, hi2Eq, hiEq, htail v1.val hv1Lt hv1In1 (by omega), hcur (by omega), htake]
          omega
        · intro j hj1 hj2 hjGt
          simp only at hjGt
          have hne : v1.val ≠ j := by omega
          have hjPs : j < ps.val.length := by simp [hbackEq, alloc.vec.Vec.set_val_eq] at hj1; exact hj1
          have hsetNe : (back i3).val[j]'hj1 = ps.val[j]'hjPs := by
            simp only [hbackEq, alloc.vec.Vec.set_val_eq, List.getElem_set_ne hne]
          rw [hsetNe]
          exact htail j hjPs hj2 (by omega)
      · simp at hx'
  obtain ⟨hnLt, hsumEq⟩ := hgen
  have hlt32 : (pstart2.val[n.val]'hnLt).val < 2 ^ 32 := (pstart2.val[n.val]'hnLt).hBounds
  omega

/-! ## Loop 2: `sstart` and `slist` edge completeness -/

private def EdgeRecorded (sstart slist : alloc.vec.Vec Std.U32) (src dst : Nat) : Prop :=
  ∃ (hsrc : src < sstart.val.length) (hend : src + 1 < sstart.val.length)
    (k : Nat) (hk : k < slist.val.length),
    (sstart.val[src]'hsrc).val ≤ k ∧ k < (sstart.val[src + 1]'hend).val ∧
    (slist.val[k]'hk).val = dst

private theorem edgeRecorded_mono {sstart slist sstart' slist' : alloc.vec.Vec Std.U32} {src dst : Nat}
    (hrec : EdgeRecorded sstart slist src dst)
    (hsstartPre : ∀ i < sstart.val.length, sstart'.val[i]? = sstart.val[i]?)
    (hslistPre : ∀ i < slist.val.length, slist'.val[i]? = slist.val[i]?) :
    EdgeRecorded sstart' slist' src dst := by
  obtain ⟨hsrc, hend, k, hk, hlo, hhi, hdst⟩ := hrec
  have h1 := hsstartPre src hsrc
  rw [List.getElem?_eq_getElem hsrc] at h1
  have hsrc' : src < sstart'.val.length := (List.getElem?_eq_some_iff.mp h1).1
  have hsrcEq : sstart'.val[src]'hsrc' = sstart.val[src]'hsrc :=
    Option.some.inj ((List.getElem?_eq_getElem hsrc').symm.trans h1)
  have h2 := hsstartPre (src + 1) hend
  rw [List.getElem?_eq_getElem hend] at h2
  have hend' : src + 1 < sstart'.val.length := (List.getElem?_eq_some_iff.mp h2).1
  have hendEq : sstart'.val[src + 1]'hend' = sstart.val[src + 1]'hend :=
    Option.some.inj ((List.getElem?_eq_getElem hend').symm.trans h2)
  have h3 := hslistPre k hk
  rw [List.getElem?_eq_getElem hk] at h3
  have hk' : k < slist'.val.length := (List.getElem?_eq_some_iff.mp h3).1
  have hkEq : slist'.val[k]'hk' = slist.val[k]'hk :=
    Option.some.inj ((List.getElem?_eq_getElem hk').symm.trans h3)
  exact ⟨hsrc', hend', k, hk', hsrcEq.symm ▸ hlo, hendEq.symm ▸ hhi, hkEq.symm ▸ hdst⟩

private theorem build_segments_loop2_loop0_spec (f : ssa.SsaFunction)
    (base : alloc.vec.Vec Std.U32)
    (hbaseLen : base.val.length = f.blocks.val.length)
    (hbaseVal : ∀ j (hj : j < f.blocks.val.length), (base.val[j]'(by omega)).val = blockBase f j)
    (b : Std.Usize) (hb : b.val < f.blocks.val.length)
    (sstart0 slist0 sstart1 slist1 : alloc.vec.Vec Std.U32) (st : ssa.SsaTerm)
    (hsstart0Len : sstart0.val.length = blockBase f b.val + 1)
    (hsstart0Last : (sstart0.val[blockBase f b.val]'(by omega)).val = slist0.val.length)
    (hslistBound : slist1.val.length < 2 ^ 32)
    (hrun : ssa.verify.build_segments_loop2_loop0 (alloc.vec.Vec.len f.blocks) base b
      sstart0 slist0 (f.blocks.val[b.val]'hb) 0#u32 0#usize = ok (sstart1, slist1, st)) :
    let blk := f.blocks.val[b.val]'hb
    st = blk.term ∧
    sstart1.val.length = blockBase f b.val + segOffset blk.instrs.val blk.instrs.val.length + 1 ∧
    slist0.val.length ≤ slist1.val.length ∧
    (∀ i < sstart0.val.length, sstart1.val[i]? = sstart0.val[i]?) ∧
    (∀ i < slist0.val.length, slist1.val[i]? = slist0.val[i]?) ∧
    (∀ hlast : blockBase f b.val + segOffset blk.instrs.val blk.instrs.val.length < sstart1.val.length,
      (sstart1.val[blockBase f b.val + segOffset blk.instrs.val blk.instrs.val.length]'hlast).val =
        slist1.val.length) ∧
    (∀ k (hk : k < blk.instrs.val.length) t,
      edgeOf (blk.instrs.val[k]'hk) = some t →
      EdgeRecorded sstart1 slist1 (blockBase f b.val + segOffset blk.instrs.val k)
        (blockBase f b.val + segOffset blk.instrs.val k + 1) ∧
      (t.val < f.blocks.val.length →
        EdgeRecorded sstart1 slist1 (blockBase f b.val + segOffset blk.instrs.val k)
          (blockBase f t.val))) := by
  intro blk
  -- First prove monotonicity of `slist.val.length` along `loop2_loop0`
  have hmono : ∀ (ss sl : alloc.vec.Vec Std.U32) (s : Std.U32) (k : Std.Usize)
      (ss' sl' : alloc.vec.Vec Std.U32) (st' : ssa.SsaTerm),
      ssa.verify.build_segments_loop2_loop0 (alloc.vec.Vec.len f.blocks) base b ss sl blk s k =
        ok (ss', sl', st') →
      sl.val.length ≤ sl'.val.length := by
    intro ss sl s k ss' sl' st' h
    unfold ssa.verify.build_segments_loop2_loop0 at h
    refine loop_ind _
      (fun (z : alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × Std.U32 × Std.Usize) =>
        blk.instrs.val.length - z.2.2.2.val)
      (fun z => sl.val.length ≤ z.2.1.val.length)
      (fun res => sl.val.length ≤ res.2.1.val.length)
      ?_ _ _ (Nat.le_refl _) h
    rintro ⟨ssC, slC, sC, kC⟩ hle
    simp only at hle
    constructor
    · intro y hy
      simp only [ssa.verify.build_segments_loop2_loop0.body] at hy
      split at hy
      · simp [bind_eq_ok] at hy
      · cases Result.ok_injective hy; exact hle
    · intro x' hx'
      simp only [ssa.verify.build_segments_loop2_loop0.body] at hx'
      split at hx'
      · rename_i hlt
        have hkLt : kC.val < blk.instrs.val.length := by simpa using hlt
        obtain ⟨si, _, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨o, _, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨⟨ss1, sl1, s1⟩, hmatch, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨k1, hk1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        cases Result.ok_injective hx'
        have hk1Val := add1_ok _ _ hk1
        have hslLe : slC.val.length ≤ sl1.val.length := by
          cases o with
          | none => cases Result.ok_injective hmatch; exact Nat.le_refl _
          | some t =>
            rw [bind_eq_ok] at hmatch; obtain ⟨_, _, hmatch⟩ := hmatch
            rw [bind_eq_ok] at hmatch; obtain ⟨_, _, hmatch⟩ := hmatch
            simp only [lift, bind_ok] at hmatch
            rw [bind_eq_ok] at hmatch; obtain ⟨sl2, hsl2, hmatch⟩ := hmatch
            have hle2 : slC.val.length ≤ sl2.val.length := by
              split at hsl2
              · rw [bind_eq_ok] at hsl2; obtain ⟨_, _, hsl2⟩ := hsl2
                rw [push_ok _ _ _ hsl2, List.length_append, List.length_singleton]; omega
              · cases Result.ok_injective hsl2; exact Nat.le_refl _
            rw [bind_eq_ok] at hmatch; obtain ⟨_, _, hmatch⟩ := hmatch
            rw [bind_eq_ok] at hmatch; obtain ⟨sl3, hsl3, hmatch⟩ := hmatch
            rw [bind_eq_ok] at hmatch; obtain ⟨_, _, hmatch⟩ := hmatch
            rw [bind_eq_ok] at hmatch; obtain ⟨_, _, hmatch⟩ := hmatch
            cases Result.ok_injective hmatch
            rw [push_ok _ _ _ hsl3, List.length_append, List.length_singleton]; omega
        exact ⟨Nat.le_trans hle hslLe, by simp only; omega⟩
      · simp at hx'
  -- Main induction with `slist` upper-bounded by `slist1.val.length < 2 ^ 32`
  have hmain : ∀ (ss sl : alloc.vec.Vec Std.U32) (s : Std.U32) (k : Std.Usize),
      (k.val ≤ blk.instrs.val.length ∧
       s.val = segOffset blk.instrs.val k.val ∧
       ss.val.length = blockBase f b.val + s.val + 1 ∧
       slist0.val.length ≤ sl.val.length ∧
       (∀ i < sstart0.val.length, ss.val[i]? = sstart0.val[i]?) ∧
       (∀ i < slist0.val.length, sl.val[i]? = slist0.val[i]?) ∧
       (∀ hlast : blockBase f b.val + s.val < ss.val.length,
         (ss.val[blockBase f b.val + s.val]'hlast).val = sl.val.length) ∧
       (∀ j (hj : j < k.val) (hj' : j < blk.instrs.val.length) t,
         edgeOf (blk.instrs.val[j]'hj') = some t →
         EdgeRecorded ss sl (blockBase f b.val + segOffset blk.instrs.val j)
           (blockBase f b.val + segOffset blk.instrs.val j + 1) ∧
         (t.val < f.blocks.val.length →
           EdgeRecorded ss sl (blockBase f b.val + segOffset blk.instrs.val j)
             (blockBase f t.val)))) →
      ssa.verify.build_segments_loop2_loop0 (alloc.vec.Vec.len f.blocks) base b ss sl blk s k =
        ok (sstart1, slist1, st) →
      st = blk.term ∧
      sstart1.val.length = blockBase f b.val + segOffset blk.instrs.val blk.instrs.val.length + 1 ∧
      slist0.val.length ≤ slist1.val.length ∧
      (∀ i < sstart0.val.length, sstart1.val[i]? = sstart0.val[i]?) ∧
      (∀ i < slist0.val.length, slist1.val[i]? = slist0.val[i]?) ∧
      (∀ hlast : blockBase f b.val + segOffset blk.instrs.val blk.instrs.val.length < sstart1.val.length,
        (sstart1.val[blockBase f b.val + segOffset blk.instrs.val blk.instrs.val.length]'hlast).val =
          slist1.val.length) ∧
      (∀ j (hj : j < blk.instrs.val.length) t,
        edgeOf (blk.instrs.val[j]'hj) = some t →
        EdgeRecorded sstart1 slist1 (blockBase f b.val + segOffset blk.instrs.val j)
          (blockBase f b.val + segOffset blk.instrs.val j + 1) ∧
        (t.val < f.blocks.val.length →
          EdgeRecorded sstart1 slist1 (blockBase f b.val + segOffset blk.instrs.val j)
            (blockBase f t.val))) := by
    intro ss sl s k hinv hcur
    induction hn : blk.instrs.val.length - k.val using Nat.strong_induction_on generalizing ss sl s k with
    | _ m ih =>
      obtain ⟨hkLe, hsEq, hssLen, hslLe, hssPre, hslPre, hssLast, hrec⟩ := hinv
      unfold ssa.verify.build_segments_loop2_loop0 at hcur
      rw [loop.eq_1, bind_eq_ok] at hcur
      obtain ⟨cf, hcf, hcont⟩ := hcur
      simp only [ssa.verify.build_segments_loop2_loop0.body] at hcf
      split at hcf
      · rename_i hlt
        have hkLt : k.val < blk.instrs.val.length := by simpa using hlt
        obtain ⟨si, hsi, hcf⟩ := (bind_eq_ok _ _ _).mp hcf
        obtain ⟨_, hsiEq⟩ := vidx_ok _ _ _ hsi
        obtain ⟨o, ho, hcf⟩ := (bind_eq_ok _ _ _).mp hcf
        rw [hsiEq, instr_edge_eq] at ho
        have hoEq : o = edgeOf (blk.instrs.val[k.val]'hkLt) := (Result.ok_injective ho).symm
        subst hoEq
        obtain ⟨⟨ss1, sl1, s1⟩, hmatch, hcf⟩ := (bind_eq_ok _ _ _).mp hcf
        obtain ⟨k1, hk1, hcf⟩ := (bind_eq_ok _ _ _).mp hcf
        cases Result.ok_injective hcf
        simp only at hcont
        have hk1Val := add1_ok _ _ hk1
        have hrem : ssa.verify.build_segments_loop2_loop0 (alloc.vec.Vec.len f.blocks) base b ss1 sl1 blk s1 k1 =
            ok (sstart1, slist1, st) := hcont
        have hsl1Bound : sl1.val.length ≤ slist1.val.length := hmono ss1 sl1 s1 k1 sstart1 slist1 st hrem
        cases hedgeK : edgeOf (blk.instrs.val[k.val]'hkLt) with
        | none =>
          rw [hedgeK] at hmatch
          cases Result.ok_injective hmatch
          have hsNext : s.val = segOffset blk.instrs.val k1.val := by
            rw [hk1Val, segOffset_succ hkLt, ← hsEq]; simp [segEdgeCount, hedgeK]
          refine ih (blk.instrs.val.length - k1.val) (by omega) ss sl s k1 ?_ hrem rfl
          refine ⟨by omega, hsNext, hssLen, hslLe, hssPre, hslPre, hssLast, ?_⟩
          intro j hj hj' t ht
          by_cases hjk : j = k.val
          · subst hjk; rw [hedgeK] at ht; cases ht
          · exact hrec j (by omega) hj' t ht
        | some t =>
          rw [hedgeK] at hmatch
          rw [bind_eq_ok] at hmatch; obtain ⟨i1, hi1, hmatch⟩ := hmatch
          obtain ⟨_, hi1Eq⟩ := vidx_ok _ _ _ hi1
          rw [bind_eq_ok] at hmatch; obtain ⟨fromN, hfrom, hmatch⟩ := hmatch
          simp only [lift, bind_ok] at hmatch
          rw [bind_eq_ok] at hmatch; obtain ⟨sl2, hsl2, hmatch⟩ := hmatch
          rw [bind_eq_ok] at hmatch; obtain ⟨i3, hi3, hmatch⟩ := hmatch
          rw [bind_eq_ok] at hmatch; obtain ⟨sl3, hsl3, hmatch⟩ := hmatch
          rw [bind_eq_ok] at hmatch; obtain ⟨s2, hs2, hmatch⟩ := hmatch
          rw [bind_eq_ok] at hmatch; obtain ⟨ss2, hss2, hmatch⟩ := hmatch
          cases Result.ok_injective hmatch
          have hfromVal : fromN.val = blockBase f b.val + s.val := by
            rw [u32_add_ok _ _ _ hfrom, hi1Eq, hbaseVal b.val hb]
          have hi3Val : i3.val = blockBase f b.val + s.val + 1 := by
            simp [u32_add_ok _ _ _ hi3, hfromVal]
          have hs2Val : s1.val = s.val + 1 := by simpa using u32_add_ok _ _ _ hs2
          have hsl3Val := push_ok _ _ _ hsl3
          have hss2Val := push_ok _ _ _ hss2
          have hsl2Info : sl.val.length ≤ sl2.val.length ∧
              (∀ i < sl.val.length, sl2.val[i]? = sl.val[i]?) ∧
              (t.val < f.blocks.val.length →
                ∃ (idx : Nat) (hidx : idx < sl2.val.length), sl.val.length ≤ idx ∧ (sl2.val[idx]'hidx).val = blockBase f t.val) := by
            split at hsl2
            · rename_i htLt
              have htLt' : t.val < f.blocks.val.length := by simpa [cast_usize] using htLt
              rw [bind_eq_ok] at hsl2; obtain ⟨i4, hi4, hsl2⟩ := hsl2
              obtain ⟨_, hi4Eq⟩ := vidx_ok _ _ _ hi4
              have hp2 := push_ok _ _ _ hsl2
              refine ⟨by simp [hp2], fun i hi => by simp [hp2, List.getElem?_append_left hi], fun _ => ?_⟩
              refine ⟨sl.val.length, by simp [hp2], Nat.le_refl _, ?_⟩
              have : sl2.val[sl.val.length]'(by simp [hp2]) = i4 := by
                simp [hp2, List.getElem_append_right (Nat.le_refl _)]
              rw [this, hi4Eq]; simpa [cast_usize] using hbaseVal t.val htLt'
            · rename_i htGe
              have htGe' : ¬ t.val < f.blocks.val.length := by simpa [cast_usize] using htGe
              cases Result.ok_injective hsl2
              exact ⟨Nat.le_refl _, fun _ _ => rfl, fun h => (htGe' h).elim⟩
          have hsl3Pre : ∀ i < sl.val.length, sl1.val[i]? = sl.val[i]? := by
            intro i hi
            rw [hsl3Val, List.getElem?_append_left (by omega : i < sl2.val.length)]
            exact hsl2Info.2.1 i hi
          have hss2Pre : ∀ i < ss.val.length, ss1.val[i]? = ss.val[i]? := by
            intro i hi
            rw [hss2Val, List.getElem?_append_left hi]
          have hsl3Lt32 : sl1.val.length < 2 ^ 32 := Nat.lt_of_le_of_lt hsl1Bound hslistBound
          have hcastSl3 : (UScalar.cast .U32 (alloc.vec.Vec.len sl1) : Std.U32).val = sl1.val.length := by
            simpa [UScalar.size, UScalarTy.numBits] using Nat.mod_eq_of_lt hsl3Lt32
          have hss2Len : ss1.val.length = blockBase f b.val + s1.val + 1 := by
            rw [hss2Val, List.length_append, List.length_singleton, hssLen, hs2Val]; omega
          have hss2AtFrom : (ss1.val[blockBase f b.val + s.val]'(by omega)).val = sl.val.length := by
            have : ss1.val[blockBase f b.val + s.val]'(by omega) = ss.val[blockBase f b.val + s.val]'(by omega) := by
              simp [hss2Val, List.getElem_append_left (by omega : blockBase f b.val + s.val < ss.val.length)]
            rw [this, hssLast (by omega)]
          have hss2AtNext : (ss1.val[blockBase f b.val + s1.val]'(by omega)).val = sl1.val.length := by
            have : ss1.val[blockBase f b.val + s1.val]'(by omega) = UScalar.cast .U32 (alloc.vec.Vec.len sl1) := by
              have hEq : blockBase f b.val + s1.val = ss.val.length := by omega
              simp [hss2Val, hEq, List.getElem_append_right (Nat.le_refl _)]
            rw [this, hcastSl3]
          have hsNext : s1.val = segOffset blk.instrs.val k1.val := by
            rw [hk1Val, segOffset_succ hkLt, ← hsEq, hs2Val]; simp [segEdgeCount, hedgeK]
          refine ih (blk.instrs.val.length - k1.val) (by omega) ss1 sl1 s1 k1 ?_ hrem rfl
          refine ⟨by omega, hsNext, hss2Len, by rw [hsl3Val, List.length_append, List.length_singleton]; omega,
            fun i hi => by rw [hss2Pre i (by omega)]; exact hssPre i hi,
            fun i hi => by rw [hsl3Pre i (by omega)]; exact hslPre i hi,
            fun _ => hss2AtNext, ?_⟩
          intro j hj hj' t' ht'
          by_cases hjk : j = k.val
          · subst hjk
            rw [hedgeK, Option.some.injEq] at ht'; subst ht'
            rw [← hsEq]
            have hEqAt : ss1.val[blockBase f b.val + s.val + 1]'(by omega) =
                ss1.val[blockBase f b.val + s1.val]'(by omega) := by congr 1; omega
            constructor
            · refine ⟨by omega, by omega, sl2.val.length, by simp [hsl3Val], ?_, ?_, ?_⟩
              · rw [hss2AtFrom]; exact hsl2Info.1
              · rw [hEqAt, hss2AtNext]; simp [hsl3Val]
              · have : sl1.val[sl2.val.length]'(by simp [hsl3Val]) = i3 := by
                  simp [hsl3Val, List.getElem_append_right (Nat.le_refl _)]
                rw [this, hi3Val]
            · intro htLt
              obtain ⟨idx, hidxLt, hidxGe, hidxVal⟩ := hsl2Info.2.2 htLt
              refine ⟨by omega, by omega, idx, by simp [hsl3Val]; omega, ?_, ?_, ?_⟩
              · rw [hss2AtFrom]; exact hidxGe
              · rw [hEqAt, hss2AtNext]; simp [hsl3Val]; omega
              · have : sl1.val[idx]'(by simp [hsl3Val]; omega) = sl2.val[idx]'hidxLt := by
                  simp [hsl3Val, List.getElem_append_left hidxLt]
                rw [this, hidxVal]
          · have ⟨hr1, hr2⟩ := hrec j (by omega) hj' t' ht'
            exact ⟨edgeRecorded_mono hr1 hss2Pre hsl3Pre,
              fun htLt => edgeRecorded_mono (hr2 htLt) hss2Pre hsl3Pre⟩
      · rename_i hge
        have hkEq : k.val = blk.instrs.val.length := by
          have : ¬ k.val < blk.instrs.val.length := by simpa using hge
          omega
        cases Result.ok_injective hcf
        simp only at hcont
        cases Result.ok_injective hcont
        exact ⟨rfl, by rw [hssLen, hsEq, hkEq], hslLe, hssPre, hslPre,
          by simpa [hsEq, hkEq] using hssLast,
          fun j hj t ht => hrec j (hkEq.symm ▸ hj) hj t ht⟩
  exact hmain sstart0 slist0 0#u32 0#usize
    ⟨Nat.zero_le _, by simp [segOffset_zero], hsstart0Len, Nat.le_refl _,
      fun _ _ => rfl, fun _ _ => rfl, fun _ => by simpa using hsstart0Last,
      fun _ hj => (Nat.not_lt_zero _ hj).elim⟩ hrun

private theorem build_segments_loop2_loop1_spec (f : ssa.SsaFunction)
    (base : alloc.vec.Vec Std.U32)
    (hbaseLen : base.val.length = f.blocks.val.length)
    (hbaseVal : ∀ j (hj : j < f.blocks.val.length), (base.val[j]'(by omega)).val = blockBase f j)
    (ts : alloc.vec.Vec (ssa.BlockId × Std.Usize))
    (slist0 slist1 : alloc.vec.Vec Std.U32)
    (hrun : ssa.verify.build_segments_loop2_loop1 (alloc.vec.Vec.len f.blocks) base slist0 0#usize ts = ok slist1) :
    slist0.val.length ≤ slist1.val.length ∧
    (∀ i < slist0.val.length, slist1.val[i]? = slist0.val[i]?) ∧
    (∀ bi m, (bi, m) ∈ ts.val → bi.val < f.blocks.val.length →
      ∃ (idx : Nat) (hidx : idx < slist1.val.length),
        slist0.val.length ≤ idx ∧ (slist1.val[idx]'hidx).val = blockBase f bi.val) := by
  unfold ssa.verify.build_segments_loop2_loop1 at hrun
  refine loop_ind _
    (fun (z : alloc.vec.Vec Std.U32 × Std.Usize) => ts.val.length - z.2.val)
    (fun z =>
      z.2.val ≤ ts.val.length ∧
      slist0.val.length ≤ z.1.val.length ∧
      (∀ i < slist0.val.length, z.1.val[i]? = slist0.val[i]?) ∧
      (∀ j (hj : j < z.2.val) (hj' : j < ts.val.length),
        (ts.val[j]'hj').1.val < f.blocks.val.length →
        ∃ (idx : Nat) (hidx : idx < z.1.val.length),
          slist0.val.length ≤ idx ∧ (z.1.val[idx]'hidx).val = blockBase f (ts.val[j]'hj').1.val))
    (fun res =>
      slist0.val.length ≤ res.val.length ∧
      (∀ i < slist0.val.length, res.val[i]? = slist0.val[i]?) ∧
      (∀ bi m, (bi, m) ∈ ts.val → bi.val < f.blocks.val.length →
        ∃ (idx : Nat) (hidx : idx < res.val.length),
          slist0.val.length ≤ idx ∧ (res.val[idx]'hidx).val = blockBase f bi.val))
    ?_ _ _ ⟨Nat.zero_le _, Nat.le_refl _, fun _ _ => rfl, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩ hrun
  rintro ⟨sl, k⟩ ⟨hkLe, hslLe, hslPre, hrec⟩
  simp only at hkLe hslLe hslPre hrec
  constructor
  · intro y hy
    simp only [ssa.verify.build_segments_loop2_loop1.body] at hy
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hge
      have hkEq : k.val = ts.val.length := by
        have : ¬ k.val < ts.val.length := by simpa using hge
        omega
      cases Result.ok_injective hy
      refine ⟨hslLe, hslPre, fun bi m hmem hbiLt => ?_⟩
      obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hmem
      have h1 := hrec j (hkEq.symm ▸ hj) hj (by rw [hjEq]; exact hbiLt)
      simpa [hjEq] using h1
  · intro x' hx'
    simp only [ssa.verify.build_segments_loop2_loop1.body] at hx'
    split at hx'
    · rename_i hlt
      have hkLt : k.val < ts.val.length := by simpa using hlt
      obtain ⟨⟨bi, mm⟩, hbi, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      obtain ⟨_, hbiEq⟩ := vidx_ok _ _ _ hbi
      simp only [lift, bind_ok] at hx'
      obtain ⟨sl1, hsl1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      obtain ⟨k1, hk1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      cases Result.ok_injective hx'
      have hk1Val := add1_ok _ _ hk1
      have hsl1Info : sl.val.length ≤ sl1.val.length ∧
          (∀ i < sl.val.length, sl1.val[i]? = sl.val[i]?) ∧
          (bi.val < f.blocks.val.length →
            ∃ (idx : Nat) (hidx : idx < sl1.val.length),
              slist0.val.length ≤ idx ∧ (sl1.val[idx]'hidx).val = blockBase f bi.val) := by
        split at hsl1
        · rename_i hbiLt
          have hbiLt' : bi.val < f.blocks.val.length := by simpa [cast_usize] using hbiLt
          rw [bind_eq_ok] at hsl1; obtain ⟨i1, hi1, hsl1⟩ := hsl1
          obtain ⟨_, hi1Eq⟩ := vidx_ok _ _ _ hi1
          have hp := push_ok _ _ _ hsl1
          refine ⟨by simp [hp], fun i hi => by simp [hp, List.getElem?_append_left hi], fun _ => ?_⟩
          refine ⟨sl.val.length, by simp [hp], hslLe, ?_⟩
          have : sl1.val[sl.val.length]'(by simp [hp]) = i1 := by
            simp [hp, List.getElem_append_right (Nat.le_refl _)]
          rw [this, hi1Eq]; simpa [cast_usize] using hbaseVal bi.val hbiLt'
        · rename_i hbiGe
          have hbiGe' : ¬ bi.val < f.blocks.val.length := by simpa [cast_usize] using hbiGe
          cases Result.ok_injective hsl1
          exact ⟨Nat.le_refl _, fun _ _ => rfl, fun h => (hbiGe' h).elim⟩
      refine ⟨⟨by simp only; omega, Nat.le_trans hslLe hsl1Info.1,
        fun i hi => by rw [hsl1Info.2.1 i (by omega)]; exact hslPre i hi, ?_⟩, by simp only; omega⟩
      intro j hj hj' hltJ
      simp only at hj
      by_cases hjk : j = k.val
      · subst hjk
        have hbiFst : (ts.val[k.val]'hj').1 = bi := congrArg Prod.fst hbiEq.symm
        rw [hbiFst] at hltJ ⊢
        exact hsl1Info.2.2 hltJ
      · obtain ⟨idx, hidx, hidxGe, hidxVal⟩ := hrec j (by omega) hj' hltJ
        have hget := hsl1Info.2.1 idx hidx
        rw [List.getElem?_eq_getElem hidx] at hget
        have hidx' : idx < sl1.val.length := (List.getElem?_eq_some_iff.mp hget).1
        have hidxEq : sl1.val[idx]'hidx' = sl.val[idx]'hidx :=
          Option.some.inj ((List.getElem?_eq_getElem hidx').symm.trans hget)
        exact ⟨idx, hidx', hidxGe, hidxEq.symm ▸ hidxVal⟩
    · simp at hx'

private theorem build_segments_loop2_spec (f : ssa.SsaFunction)
    (base : alloc.vec.Vec Std.U32)
    (hbaseLen : base.val.length = f.blocks.val.length)
    (hbaseVal : ∀ j (hj : j < f.blocks.val.length), (base.val[j]'(by omega)).val = blockBase f j)
    (sstart0 slist0 sstart1 slist1 : alloc.vec.Vec Std.U32)
    (hss0 : sstart0.val = []) (_hsl0 : slist0.val = [])
    (hslistBound : slist1.val.length < 2 ^ 32)
    (hrun : ssa.verify.build_segments_loop2 f.blocks (alloc.vec.Vec.len f.blocks) base
      0#usize sstart0 slist0 = ok (sstart1, slist1)) :
    sstart1.val.length = blockBase f f.blocks.val.length ∧
    (∀ b (hb : b < f.blocks.val.length) k (hk : k < (f.blocks.val[b]'hb).instrs.val.length) t,
      edgeOf ((f.blocks.val[b]'hb).instrs.val[k]'hk) = some t →
      EdgeRecorded sstart1 slist1 (blockBase f b + segOffset (f.blocks.val[b]'hb).instrs.val k)
        (blockBase f b + segOffset (f.blocks.val[b]'hb).instrs.val k + 1) ∧
      (t.val < f.blocks.val.length →
        EdgeRecorded sstart1 slist1 (blockBase f b + segOffset (f.blocks.val[b]'hb).instrs.val k)
          (blockBase f t.val))) ∧
    (∀ b (hb : b < f.blocks.val.length) t,
      t ∈ termTargets (f.blocks.val[b]'hb).term →
      t.val < f.blocks.val.length →
      let lastNode := blockBase f b + segOffset (f.blocks.val[b]'hb).instrs.val (f.blocks.val[b]'hb).instrs.val.length
      ∃ (hlast : lastNode < sstart1.val.length) (idx : Nat) (hidx : idx < slist1.val.length),
        (sstart1.val[lastNode]'hlast).val ≤ idx ∧
        (∀ hnext : lastNode + 1 < sstart1.val.length, idx < (sstart1.val[lastNode + 1]'hnext).val) ∧
        (slist1.val[idx]'hidx).val = blockBase f t.val) := by
  -- Monotonicity of `slist.val.length` along `loop2`
  have hmono2 : ∀ (b : Std.Usize) (ss sl ss' sl' : alloc.vec.Vec Std.U32),
      ssa.verify.build_segments_loop2 f.blocks (alloc.vec.Vec.len f.blocks) base b ss sl = ok (ss', sl') →
      sl.val.length ≤ sl'.val.length := by
    intro b ss sl ss' sl' h
    unfold ssa.verify.build_segments_loop2 at h
    refine loop_ind _
      (fun (z : Std.Usize × alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32) => f.blocks.val.length - z.1.val)
      (fun z => sl.val.length ≤ z.2.2.val.length)
      (fun res => sl.val.length ≤ res.2.val.length)
      ?_ _ _ (Nat.le_refl _) h
    rintro ⟨bC, ssC, slC⟩ hle
    simp only at hle
    constructor
    · intro y hy
      simp only [ssa.verify.build_segments_loop2.body] at hy
      split at hy
      · simp [bind_eq_ok] at hy
      · cases Result.ok_injective hy; exact hle
    · intro x' hx'
      simp only [ssa.verify.build_segments_loop2.body] at hx'
      split at hx'
      · rename_i hlt
        have hbLt : bC.val < f.blocks.val.length := by simpa using hlt
        obtain ⟨blk, hblk, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨_, hblkEq⟩ := vidx_ok _ _ _ hblk
        simp only [lift, bind_ok] at hx'
        obtain ⟨ss1, _, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨⟨ss2, sl1, st⟩, hloop0, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨ts, _, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨sl2, hloop1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨b1, hb1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        cases Result.ok_injective hx'
        have hb1Val := add1_ok _ _ hb1
        have hle1 : slC.val.length ≤ sl1.val.length := by
          unfold ssa.verify.build_segments_loop2_loop0 at hloop0
          refine loop_ind _
            (fun (z : alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × Std.U32 × Std.Usize) =>
              blk.instrs.val.length - z.2.2.2.val)
            (fun z => slC.val.length ≤ z.2.1.val.length)
            (fun res => slC.val.length ≤ res.2.1.val.length)
            ?_ _ _ (Nat.le_refl _) hloop0
          rintro ⟨ssI, slI, sI, kI⟩ hleI
          simp only at hleI
          constructor
          · intro yI hyI
            simp only [ssa.verify.build_segments_loop2_loop0.body] at hyI
            split at hyI
            · simp [bind_eq_ok] at hyI
            · cases Result.ok_injective hyI; exact hleI
          · intro xI' hxI'
            simp only [ssa.verify.build_segments_loop2_loop0.body] at hxI'
            split at hxI'
            · rename_i hltI
              have hkLtI : kI.val < blk.instrs.val.length := by simpa using hltI
              obtain ⟨_, _, hxI'⟩ := (bind_eq_ok _ _ _).mp hxI'
              obtain ⟨oI, _, hxI'⟩ := (bind_eq_ok _ _ _).mp hxI'
              obtain ⟨⟨_, slI1, _⟩, hmI, hxI'⟩ := (bind_eq_ok _ _ _).mp hxI'
              obtain ⟨kI1, hkI1, hxI'⟩ := (bind_eq_ok _ _ _).mp hxI'
              cases Result.ok_injective hxI'
              have hkI1Val := add1_ok _ _ hkI1
              have hleI1 : slI.val.length ≤ slI1.val.length := by
                cases oI with
                | none => cases Result.ok_injective hmI; exact Nat.le_refl _
                | some _ =>
                  rw [bind_eq_ok] at hmI; obtain ⟨_, _, hmI⟩ := hmI
                  rw [bind_eq_ok] at hmI; obtain ⟨_, _, hmI⟩ := hmI
                  simp only [lift, bind_ok] at hmI
                  rw [bind_eq_ok] at hmI; obtain ⟨slI2, hslI2, hmI⟩ := hmI
                  have h2 : slI.val.length ≤ slI2.val.length := by
                    split at hslI2
                    · rw [bind_eq_ok] at hslI2; obtain ⟨_, _, hslI2⟩ := hslI2
                      rw [push_ok _ _ _ hslI2, List.length_append, List.length_singleton]; omega
                    · cases Result.ok_injective hslI2; exact Nat.le_refl _
                  rw [bind_eq_ok] at hmI; obtain ⟨_, _, hmI⟩ := hmI
                  rw [bind_eq_ok] at hmI; obtain ⟨slI3, hslI3, hmI⟩ := hmI
                  rw [bind_eq_ok] at hmI; obtain ⟨_, _, hmI⟩ := hmI
                  rw [bind_eq_ok] at hmI; obtain ⟨_, _, hmI⟩ := hmI
                  cases Result.ok_injective hmI
                  rw [push_ok _ _ _ hslI3, List.length_append, List.length_singleton]; omega
              exact ⟨Nat.le_trans hleI hleI1, by simp only; omega⟩
            · simp at hxI'
        have hle2 := (build_segments_loop2_loop1_spec f base hbaseLen hbaseVal ts sl1 sl2 hloop1).1
        exact ⟨Nat.le_trans hle (Nat.le_trans hle1 hle2), by simp only; omega⟩
      · simp at hx'
  -- Main induction on `f.blocks.val.length - b.val`
  have hmain : ∀ (b : Std.Usize) (ss sl : alloc.vec.Vec Std.U32),
      (b.val ≤ f.blocks.val.length ∧
       ss.val.length = blockBase f b.val ∧
       (∀ j (hj : j < b.val) (hj' : j < f.blocks.val.length)
          k (hk : k < (f.blocks.val[j]'hj').instrs.val.length) t,
         edgeOf ((f.blocks.val[j]'hj').instrs.val[k]'hk) = some t →
         EdgeRecorded ss sl (blockBase f j + segOffset (f.blocks.val[j]'hj').instrs.val k)
           (blockBase f j + segOffset (f.blocks.val[j]'hj').instrs.val k + 1) ∧
         (t.val < f.blocks.val.length →
           EdgeRecorded ss sl (blockBase f j + segOffset (f.blocks.val[j]'hj').instrs.val k)
             (blockBase f t.val))) ∧
       (∀ j (hj : j < b.val) (hj' : j < f.blocks.val.length) t,
         t ∈ termTargets (f.blocks.val[j]'hj').term →
         t.val < f.blocks.val.length →
         let lastNode := blockBase f j + segOffset (f.blocks.val[j]'hj').instrs.val (f.blocks.val[j]'hj').instrs.val.length
         ∃ (hlast : lastNode < ss.val.length) (idx : Nat) (hidx : idx < sl.val.length),
           (ss.val[lastNode]'hlast).val ≤ idx ∧
           (∀ hnext : lastNode + 1 < ss.val.length, idx < (ss.val[lastNode + 1]'hnext).val) ∧
           (sl.val[idx]'hidx).val = blockBase f t.val)) →
      ssa.verify.build_segments_loop2 f.blocks (alloc.vec.Vec.len f.blocks) base b ss sl = ok (sstart1, slist1) →
      sstart1.val.length = blockBase f f.blocks.val.length ∧
      (∀ j (hj : j < f.blocks.val.length) k (hk : k < (f.blocks.val[j]'hj).instrs.val.length) t,
        edgeOf ((f.blocks.val[j]'hj).instrs.val[k]'hk) = some t →
        EdgeRecorded sstart1 slist1 (blockBase f j + segOffset (f.blocks.val[j]'hj).instrs.val k)
          (blockBase f j + segOffset (f.blocks.val[j]'hj).instrs.val k + 1) ∧
        (t.val < f.blocks.val.length →
          EdgeRecorded sstart1 slist1 (blockBase f j + segOffset (f.blocks.val[j]'hj).instrs.val k)
            (blockBase f t.val))) ∧
      (∀ j (hj : j < f.blocks.val.length) t,
        t ∈ termTargets (f.blocks.val[j]'hj).term →
        t.val < f.blocks.val.length →
        let lastNode := blockBase f j + segOffset (f.blocks.val[j]'hj).instrs.val (f.blocks.val[j]'hj).instrs.val.length
        ∃ (hlast : lastNode < sstart1.val.length) (idx : Nat) (hidx : idx < slist1.val.length),
          (sstart1.val[lastNode]'hlast).val ≤ idx ∧
          (∀ hnext : lastNode + 1 < sstart1.val.length, idx < (sstart1.val[lastNode + 1]'hnext).val) ∧
          (slist1.val[idx]'hidx).val = blockBase f t.val) := by
    intro b ss sl hinv hcur
    induction hn : f.blocks.val.length - b.val using Nat.strong_induction_on generalizing b ss sl with
    | _ m ih =>
      obtain ⟨hbLe, hssLen, hrecFail, hrecTerm⟩ := hinv
      have hcurSave := hcur
      unfold ssa.verify.build_segments_loop2 at hcur
      rw [loop.eq_1, bind_eq_ok] at hcur
      obtain ⟨cf, hcf, hcont⟩ := hcur
      simp only [ssa.verify.build_segments_loop2.body] at hcf
      split at hcf
      · rename_i hlt
        have hbLt : b.val < f.blocks.val.length := by simpa using hlt
        obtain ⟨blk, hblk, hcf⟩ := (bind_eq_ok _ _ _).mp hcf
        obtain ⟨_, hblkEq⟩ := vidx_ok _ _ _ hblk
        subst hblkEq
        simp only [lift, bind_ok] at hcf
        obtain ⟨ss1, hss1, hcf⟩ := (bind_eq_ok _ _ _).mp hcf
        obtain ⟨⟨ss2, sl1, st⟩, hloop0, hcf⟩ := (bind_eq_ok _ _ _).mp hcf
        obtain ⟨ts, hts, hcf⟩ := (bind_eq_ok _ _ _).mp hcf
        obtain ⟨sl2, hloop1, hcf⟩ := (bind_eq_ok _ _ _).mp hcf
        obtain ⟨b1, hb1, hcf⟩ := (bind_eq_ok _ _ _).mp hcf
        cases Result.ok_injective hcf
        simp only at hcont
        have hb1Val := add1_ok _ _ hb1
        have hrem : ssa.verify.build_segments_loop2 f.blocks (alloc.vec.Vec.len f.blocks) base b1 ss2 sl2 =
            ok (sstart1, slist1) := hcont
        have hsl2Bound : sl2.val.length ≤ slist1.val.length := hmono2 b1 ss2 sl2 sstart1 slist1 hrem
        obtain ⟨hsl1Le2, hsl2Pre, htsRec⟩ :=
          build_segments_loop2_loop1_spec f base hbaseLen hbaseVal ts sl1 sl2 hloop1
        have hsl1Lt32 : sl1.val.length < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans hsl1Le2 hsl2Bound) hslistBound
        have hslLt32 : sl.val.length < 2 ^ 32 :=
          Nat.lt_of_le_of_lt (hmono2 b ss sl sstart1 slist1 hcurSave) hslistBound
        have hcastSl : (UScalar.cast .U32 (alloc.vec.Vec.len sl) : Std.U32).val = sl.val.length := by
          simpa [UScalar.size, UScalarTy.numBits] using Nat.mod_eq_of_lt hslLt32
        have hp1 := push_ok _ _ _ hss1
        have hss1Len : ss1.val.length = blockBase f b.val + 1 := by
          rw [hp1, List.length_append, List.length_singleton, hssLen]
        have hss1Last : (ss1.val[blockBase f b.val]'(by omega)).val = sl.val.length := by
          have : ss1.val[blockBase f b.val]'(by omega) = UScalar.cast .U32 (alloc.vec.Vec.len sl) := by
            simp [hp1, ← hssLen, List.getElem_append_right (Nat.le_refl _)]
          rw [this, hcastSl]
        obtain ⟨hstEq, hss2Len, hslLe1, hss2Pre1, hsl1Pre, hss2Last, hfailB⟩ :=
          build_segments_loop2_loop0_spec f base hbaseLen hbaseVal b hbLt ss1 sl ss2 sl1 st
            hss1Len hss1Last hsl1Lt32 hloop0
        have hss2Pre : ∀ i < ss.val.length, ss2.val[i]? = ss.val[i]? := by
          intro i hi
          rw [hss2Pre1 i (by omega), hp1, List.getElem?_append_left hi]
        have hsl2Pre0 : ∀ i < sl.val.length, sl2.val[i]? = sl.val[i]? := by
          intro i hi
          rw [hsl2Pre i (by omega), hsl1Pre i hi]
        have hss2AtB : (ss2.val[blockBase f b.val]'(by omega)).val = sl.val.length := by
          have hget := hss2Pre1 (blockBase f b.val) (by omega)
          rw [List.getElem?_eq_getElem (by omega : blockBase f b.val < ss1.val.length)] at hget
          have hEq := Option.some.inj ((List.getElem?_eq_getElem (by omega : blockBase f b.val < ss2.val.length)).symm.trans hget)
          rw [hEq, hss1Last]
        refine ih (f.blocks.val.length - b1.val) (by omega) b1 ss2 sl2 ?_ hrem rfl
        refine ⟨by omega, by rw [hss2Len, hb1Val, blockBase_succ hbLt, blockSegCount]; omega, ?_, ?_⟩
        · intro j hj hj' k hk t ht
          by_cases hjb : j = b.val
          · subst hjb
            have ⟨hf1, hf2⟩ := hfailB k hk t ht
            exact ⟨edgeRecorded_mono hf1 (fun _ _ => rfl) hsl2Pre,
              fun htLt => edgeRecorded_mono (hf2 htLt) (fun _ _ => rfl) hsl2Pre⟩
          · have ⟨hf1, hf2⟩ := hrecFail j (by omega) hj' k hk t ht
            exact ⟨edgeRecorded_mono hf1 hss2Pre hsl2Pre0,
              fun htLt => edgeRecorded_mono (hf2 htLt) hss2Pre hsl2Pre0⟩
        · intro j hj hj' t htMem htLt
          by_cases hjb : j = b.val
          · subst hjb
            obtain ⟨m, hmMem⟩ := term_succs_eq _ ts (hstEq ▸ hts) t htMem
            obtain ⟨idx, hidx, hidxGe, hidxVal⟩ := htsRec t m hmMem htLt
            refine ⟨by omega, idx, hidx, by rw [hss2Last]; exact hidxGe, ?_, hidxVal⟩
            intro hnext; omega
          · obtain ⟨hlast, idx, hidx, hlo, hhi, hval⟩ := hrecTerm j (by omega) hj' t htMem htLt
            have hgetL := hss2Pre _ hlast
            rw [List.getElem?_eq_getElem hlast] at hgetL
            have hlast' : blockBase f j + segOffset (f.blocks.val[j]'hj').instrs.val (f.blocks.val[j]'hj').instrs.val.length < ss2.val.length :=
              (List.getElem?_eq_some_iff.mp hgetL).1
            have hlastEq := Option.some.inj ((List.getElem?_eq_getElem hlast').symm.trans hgetL)
            have hgetI := hsl2Pre0 idx hidx
            rw [List.getElem?_eq_getElem hidx] at hgetI
            have hidx' : idx < sl2.val.length := (List.getElem?_eq_some_iff.mp hgetI).1
            have hidxEq := Option.some.inj ((List.getElem?_eq_getElem hidx').symm.trans hgetI)
            refine ⟨hlast', idx, hidx', hlastEq.symm ▸ hlo, ?_, hidxEq.symm ▸ hval⟩
            intro hnext'
            set lastNode := blockBase f j + segOffset (f.blocks.val[j]'hj').instrs.val (f.blocks.val[j]'hj').instrs.val.length
            have hlastSuccEq : lastNode + 1 = blockBase f (j + 1) := by
              rw [blockBase_succ hj', blockSegCount]; omega
            by_cases hltOld : lastNode + 1 < ss.val.length
            · have hgetN := hss2Pre (lastNode + 1) hltOld
              rw [List.getElem?_eq_getElem hltOld] at hgetN
              have hnextEq := Option.some.inj ((List.getElem?_eq_getElem hnext').symm.trans hgetN)
              rw [hnextEq]; exact hhi hltOld
            · have hleMono : blockBase f (j + 1) ≤ blockBase f b.val :=
                blockBase_mono (Nat.succ_le_of_lt (by omega : j < b.val))
              have heqB : lastNode + 1 = blockBase f b.val := by omega
              have hAtEq : ss2.val[lastNode + 1]'hnext' = ss2.val[blockBase f b.val]'(by omega) := by
                congr 1
              rw [hAtEq, hss2AtB]; exact hidx
      · rename_i hge
        have hbEq : b.val = f.blocks.val.length := by
          have : ¬ b.val < f.blocks.val.length := by simpa using hge
          omega
        cases Result.ok_injective hcf
        simp only at hcont
        cases Result.ok_injective hcont
        exact ⟨hbEq ▸ hssLen,
          fun j hj => hrecFail j (hbEq.symm ▸ hj) hj,
          fun j hj => hrecTerm j (hbEq.symm ▸ hj) hj⟩
  exact hmain 0#usize sstart0 slist0
    ⟨Nat.zero_le _, by simp [hss0, blockBase_zero],
      fun _ hj => (Nat.not_lt_zero _ hj).elim,
      fun _ hj => (Nat.not_lt_zero _ hj).elim⟩ hrun

/-! ## Top-level `BuildSegmentsSpec` and `build_segments_sound` -/

structure BuildSegmentsSpec (f : ssa.SsaFunction) (g : ssa.verify.SegGraph) : Prop where
  base_len : g.base.val.length = f.blocks.val.length
  base_val : ∀ b (hb : b < f.blocks.val.length), (g.base.val[b]'(by omega)).val = blockBase f b
  seg_of_val : ∀ (b i : Std.Usize) (hb : b.val < f.blocks.val.length),
      i.val < (f.blocks.val[b.val]'hb).instrs.val.length → ∀ s,
      ssa.verify.SegGraph.seg_of g b i = ok s →
      s.val = segOffset (f.blocks.val[b.val]'hb).instrs.val i.val
  term_node_val : ∀ (b : Std.Usize) (hb : b.val < f.blocks.val.length) node,
      ssa.verify.term_node g (f.blocks.val[b.val]'hb) b = ok node →
      node.val = blockBase f b.val + segOffset (f.blocks.val[b.val]'hb).instrs.val (f.blocks.val[b.val]'hb).instrs.val.length
  intra_edge : ∀ b (hb : b < f.blocks.val.length) s,
      s < segOffset (f.blocks.val[b]'hb).instrs.val (f.blocks.val[b]'hb).instrs.val.length →
      SegmentEdge g (blockBase f b + s) (blockBase f b + s + 1)
  fail_edge : ∀ b (hb : b < f.blocks.val.length) k (hk : k < (f.blocks.val[b]'hb).instrs.val.length) t,
      edgeOf ((f.blocks.val[b]'hb).instrs.val[k]'hk) = some t →
      t.val < f.blocks.val.length →
      SegmentEdge g (blockBase f b + segOffset (f.blocks.val[b]'hb).instrs.val k) (blockBase f t.val)
  term_edge : ∀ b (hb : b < f.blocks.val.length) t,
      t ∈ termTargets (f.blocks.val[b]'hb).term →
      t.val < f.blocks.val.length →
      SegmentEdge g (blockBase f b + segOffset (f.blocks.val[b]'hb).instrs.val (f.blocks.val[b]'hb).instrs.val.length)
        (blockBase f t.val)

theorem build_segments_sound {f : ssa.SsaFunction} {g : ssa.verify.SegGraph}
    (hinstrBound : (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (hrun : ssa.verify.build_segments f = ok g) :
    BuildSegmentsSpec f g := by
  unfold ssa.verify.build_segments at hrun
  obtain ⟨_, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  obtain ⟨_, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  obtain ⟨⟨base1, ibase1, seg1, total⟩, hloop1, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  simp only [lift, bind_ok] at hrun
  obtain ⟨ibase2, hpushIB2, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  obtain ⟨i3, hi3, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  obtain ⟨⟨sstart1, slist⟩, hloop2, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  obtain ⟨sstart2, hpushSS2, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  obtain ⟨i6, hi6, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  obtain ⟨pstart, hpstart, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  obtain ⟨pstart1, hloop3, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  obtain ⟨pstart2, hloop4, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  obtain ⟨_, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  obtain ⟨_, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  obtain ⟨plist1, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  cases Result.ok_injective hrun
  obtain ⟨hbaseLen, hibaseLen, hbaseVal, hibaseVal, hsegVal, htotalVal⟩ :=
    build_segments_loop1_spec f hinstrBound _ _ _ rfl rfl rfl base1 ibase1 seg1 total hloop1
  have hpstartEq := resize_new_u32_ok i6 pstart hpstart
  have hi6Val := add1_ok _ _ hi6
  have hnVal : (UScalar.cast .Usize total : Std.Usize).val = total.val := cast_usize total
  obtain ⟨hps1Len, hps1Sum⟩ := build_segments_loop3_sum slist pstart pstart1 total.val
    (by simp [hpstartEq, hi6Val, hnVal])
    (by rw [hpstartEq, list_sum_map_replicate_zero])
    hloop3
  have hslistLt32 : slist.val.length < 2 ^ 32 := by
    have hsumLt := build_segments_loop4_sum (UScalar.cast .Usize total) pstart1 pstart2
      (by simpa [hnVal] using hps1Len) hloop4
    omega
  obtain ⟨hss1Len, hfail1, hterm1⟩ :=
    build_segments_loop2_spec f base1 hbaseLen (fun j hj => hbaseVal j (by omega)) _ _ sstart1 slist rfl rfl hslistLt32 hloop2
  have hpushIB2Val := push_ok _ _ _ hpushIB2
  have hpushSS2Val := push_ok _ _ _ hpushSS2
  have hcastSlist : (UScalar.cast .U32 (alloc.vec.Vec.len slist) : Std.U32).val = slist.val.length := by
    simpa [UScalar.size, UScalarTy.numBits] using Nat.mod_eq_of_lt hslistLt32
  have hsegOf : ∀ (b i : Std.Usize) (hb : b.val < f.blocks.val.length)
      (hi : i.val < (f.blocks.val[b.val]'hb).instrs.val.length) s,
      ssa.verify.SegGraph.seg_of
        { base := base1, ibase := ibase2, seg := seg1, sstart := sstart2, slist, pstart := pstart2, plist := plist1 }
        b i = ok s →
      s.val = segOffset (f.blocks.val[b.val]'hb).instrs.val i.val := by
    intro b i hb hi s hs
    unfold ssa.verify.SegGraph.seg_of at hs
    rw [bind_eq_ok] at hs; obtain ⟨i1, hi1, hs⟩ := hs
    obtain ⟨_, hi1Eq⟩ := vidx_ok _ _ _ hi1
    simp only [lift, bind_ok] at hs
    rw [bind_eq_ok] at hs; obtain ⟨i3', hi3', hs⟩ := hs
    obtain ⟨_, hsEq⟩ := vidx_ok _ _ _ hs
    have hi1At : i1 = ibase1.val[b.val]'(by omega) := by
      rw [hi1Eq]; simp [hpushIB2Val, List.getElem_append_left (by omega : b.val < ibase1.val.length)]
    have hi3'Val : i3'.val = instrOffset f b.val + i.val := by
      have hadd := UScalar.add_equiv (UScalar.cast .Usize i1 : Std.Usize) i
      rw [hi3'] at hadd; simp at hadd
      rw [hadd.2.1, hi1At, hibaseVal b.val (by omega)]
    obtain ⟨v, hv, hvEq⟩ := hsegVal b.val hb i.val hi
    rw [← hi3'Val, List.getElem?_eq_getElem (by omega : i3'.val < seg1.val.length)] at hv
    have hvEqS : s = v := hsEq.trans (Option.some.inj hv)
    rw [hvEqS, hvEq]
  have hss2Pre : ∀ i < sstart1.val.length, sstart2.val[i]? = sstart1.val[i]? := by
    intro i hi; rw [hpushSS2Val, List.getElem?_append_left hi]
  refine ⟨hbaseLen, fun b hb => hbaseVal b (by omega), hsegOf, ?_, ?_, ?_, ?_⟩
  · -- term_node_val
    intro b hb node htn
    unfold ssa.verify.term_node at htn
    dsimp only at htn
    split at htn
    · rename_i hzero
      have hlen0 : (f.blocks.val[b.val]'hb).instrs.val.length = 0 := congrArg UScalar.val hzero
      obtain ⟨_, hnodeEq⟩ := vidx_ok _ _ _ htn
      rw [hnodeEq, hbaseVal b.val (by omega), hlen0, segOffset_zero, Nat.add_zero]
    · rename_i hne0
      have hlenPos : 0 < (f.blocks.val[b.val]'hb).instrs.val.length := by
        have : (f.blocks.val[b.val]'hb).instrs.val.length ≠ 0 := by
          intro hz; apply hne0; exact UScalar.eq_of_val_eq hz
        omega
      rw [bind_eq_ok] at htn; obtain ⟨idx, hidx, htn⟩ := htn
      have hidxVal : idx.val = (f.blocks.val[b.val]'hb).instrs.val.length - 1 := by
        have hsub := UScalar.sub_equiv (alloc.vec.Vec.len (f.blocks.val[b.val]'hb).instrs) 1#usize
        rw [hidx] at hsub; simp at hsub; omega
      have hidxLt : idx.val < (f.blocks.val[b.val]'hb).instrs.val.length := by omega
      rw [bind_eq_ok] at htn; obtain ⟨si, hsi, htn⟩ := htn
      obtain ⟨_, hsiEq⟩ := vidx_ok _ _ _ hsi
      rw [bind_eq_ok] at htn; obtain ⟨o, ho, htn⟩ := htn
      rw [hsiEq, instr_edge_eq] at ho
      have hoEq : o = edgeOf ((f.blocks.val[b.val]'hb).instrs.val[idx.val]'hidxLt) := (Result.ok_injective ho).symm
      subst hoEq
      have hsuccLen : idx.val + 1 = (f.blocks.val[b.val]'hb).instrs.val.length := by omega
      cases hedge : edgeOf ((f.blocks.val[b.val]'hb).instrs.val[idx.val]'hidxLt) with
      | none =>
        rw [hedge] at htn
        rw [bind_eq_ok] at htn; obtain ⟨i1, hi1, htn⟩ := htn
        obtain ⟨_, hi1Eq⟩ := vidx_ok _ _ _ hi1
        rw [bind_eq_ok] at htn; obtain ⟨i2, hi2, htn⟩ := htn
        have hnodeVal := u32_add_ok _ _ _ htn
        have hi2Val := hsegOf b idx hb hidxLt i2 hi2
        rw [hnodeVal, hi1Eq, hbaseVal b.val (by omega), hi2Val, ← hsuccLen, segOffset_succ hidxLt]
        simp [segEdgeCount, hedge]
      | some t =>
        rw [hedge] at htn
        rw [bind_eq_ok] at htn; obtain ⟨i1, hi1, htn⟩ := htn
        obtain ⟨_, hi1Eq⟩ := vidx_ok _ _ _ hi1
        rw [bind_eq_ok] at htn; obtain ⟨i2, hi2, htn⟩ := htn
        rw [bind_eq_ok] at htn; obtain ⟨i3', hi3', htn⟩ := htn
        have hnodeVal := u32_add_ok _ _ _ htn
        have hi3'Val := u32_add_ok _ _ _ hi3'
        have hi2Val := hsegOf b idx hb hidxLt i2 hi2
        rw [hnodeVal, hi3'Val, hi1Eq, hbaseVal b.val (by omega), hi2Val, ← hsuccLen, segOffset_succ hidxLt]
        simp [segEdgeCount, hedge]; omega
  · -- intra_edge
    intro b hb s hs
    obtain ⟨k, hk, hsegEq, hsome⟩ := segOffset_exists_edge (Nat.le_refl _) hs
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
    have hrec := (hfail1 b hb k hk t ht).1
    rw [hsegEq] at hrec
    exact edgeRecorded_mono hrec hss2Pre (fun _ _ => rfl)
  · -- fail_edge
    intro b hb k hk t ht htLt
    have hrec := (hfail1 b hb k hk t ht).2 htLt
    exact edgeRecorded_mono hrec hss2Pre (fun _ _ => rfl)
  · -- term_edge
    intro b hb t htMem htLt
    obtain ⟨hlast, idx, hidx, hlo, hhi, hval⟩ := hterm1 b hb t htMem htLt
    set lastNode := blockBase f b + segOffset (f.blocks.val[b]'hb).instrs.val (f.blocks.val[b]'hb).instrs.val.length
    have hlast2 : lastNode < sstart2.val.length := by rw [hpushSS2Val, List.length_append, List.length_singleton]; omega
    have hnext2 : lastNode + 1 < sstart2.val.length := by rw [hpushSS2Val, List.length_append, List.length_singleton]; omega
    have hlo2 : (sstart2.val[lastNode]'hlast2).val ≤ idx := by
      have : sstart2.val[lastNode]'hlast2 = sstart1.val[lastNode]'hlast := by
        simp [hpushSS2Val, List.getElem_append_left hlast]
      rw [this]; exact hlo
    have hhi2 : idx < (sstart2.val[lastNode + 1]'hnext2).val := by
      by_cases hlt1 : lastNode + 1 < sstart1.val.length
      · have : sstart2.val[lastNode + 1]'hnext2 = sstart1.val[lastNode + 1]'hlt1 := by
          simp [hpushSS2Val, List.getElem_append_left hlt1]
        rw [this]; exact hhi hlt1
      · have hEq : lastNode + 1 = sstart1.val.length := by omega
        have : sstart2.val[lastNode + 1]'hnext2 = UScalar.cast .U32 (alloc.vec.Vec.len slist) := by
          simp [hpushSS2Val, hEq, List.getElem_append_right (Nat.le_refl _)]
        rw [this, hcastSlist]; exact hidx
    exact ⟨hlast2, hnext2, idx, hidx, hlo2, hhi2, hval⟩

/-- Every block contributes at least 1 segment (`s + 1#u32 ≥ 1`) to `total : Std.U32` in
`ssa.verify.build_segments_loop1`, so `build_segments f = ok g` automatically guarantees
`f.blocks.val.length < 2 ^ 32` without any separate instruction-count bound. -/
theorem build_segments_blocks_bound {f : ssa.SsaFunction} {g : ssa.verify.SegGraph}
    (hrun : ssa.verify.build_segments f = ok g) :
    f.blocks.val.length < 2 ^ 32 := by
  unfold ssa.verify.build_segments at hrun
  obtain ⟨_, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  obtain ⟨_, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  obtain ⟨⟨_, _, _, total⟩, hloop1, _⟩ := (bind_eq_ok _ _ _).mp hrun
  have hle : f.blocks.val.length ≤ total.val := by
    unfold ssa.verify.build_segments_loop1 at hloop1
    refine loop_ind _
      (fun (z : alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × Std.Usize ×
          alloc.vec.Vec Std.U32 × Std.U32) => f.blocks.val.length - z.2.2.1.val)
      (fun z => z.2.2.1.val ≤ f.blocks.val.length ∧ z.2.2.1.val ≤ z.2.2.2.2.val)
      (fun res => f.blocks.val.length ≤ res.2.2.2.val)
      ?_ _ _ ⟨by simp, by simp⟩ hloop1
    rintro ⟨base, ibase, b, seg, tot⟩ ⟨hbLe, hbLeTot⟩
    simp only at hbLe hbLeTot
    constructor
    · intro y hy
      simp only [ssa.verify.build_segments_loop1.body] at hy
      split at hy
      · simp [bind_eq_ok] at hy
      · rename_i hge
        have hbEq : b.val = f.blocks.val.length := by
          have : ¬ b.val < f.blocks.val.length := by simpa using hge
          omega
        cases Result.ok_injective hy
        simpa [hbEq] using hbLeTot
    · intro x' hx'
      simp only [ssa.verify.build_segments_loop1.body] at hx'
      split at hx'
      · rename_i hlt
        have hbLt : b.val < f.blocks.val.length := by simpa using hlt
        obtain ⟨_, _, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        simp only [lift, bind_ok] at hx'
        obtain ⟨_, _, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨⟨_, s⟩, _, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨i2, hi2, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨tot', htot', hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨b', hb', hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        cases Result.ok_injective hx'
        have hi2Val : i2.val = s.val + 1 := u32_add_ok _ _ _ hi2
        have htot'Val : tot'.val = tot.val + i2.val := u32_add_ok _ _ _ htot'
        have hb'Val : b'.val = b.val + 1 := add1_ok _ _ hb'
        exact ⟨⟨by simp only; omega, by simp only; omega⟩, by simp only; omega⟩
      · simp at hx'
  have hbound : total.val < 2 ^ 32 := by scalar_tac
  omega

/-- Automatic `f.blocks.val.length < 2 ^ 32` directly from `ssa.verify.verify_code f = ok 0#u8`. -/
theorem verify_code_blocks_bound {f : ssa.SsaFunction}
    (hverify : ssa.verify.verify_code f = ok 0#u8) :
    f.blocks.val.length < 2 ^ 32 := by
  unfold ssa.verify.verify_code at hverify
  obtain ⟨e, _, hverify⟩ := (bind_eq_ok _ _ _).mp hverify
  split at hverify
  · cases Result.ok_injective hverify; rename_i hne; simp [ssa.verify.VERIFY_OK] at hne
  · obtain ⟨_, hg, _⟩ := (bind_eq_ok _ _ _).mp hverify
    exact build_segments_blocks_bound hg

end BeamcProofs.Ssa
