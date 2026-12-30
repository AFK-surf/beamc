import BeamcProofs.Opt.Preserve.Skeleton
/-
  Soundness of the segment edges built by `ssa.verify.build_segments`.

  `BeamcProofs.Ssa.build_segments_sound` shows that the expected edges exist. Here we show the
  converse: every `SegmentEdge` of the built graph is one of
  1. an intra-block fall-through `blockBase f b + s → blockBase f b + s + 1` (`s` below the
     block's edge count),
  2. a mid-block instruction edge from the segment ending with an edge-carrying instruction
     to the base of an in-range target block, or
  3. a terminator edge from the block's last segment to the base of an in-range target block.

  The proof tracks, over the edge loop, the invariant `EdgesOk`: every slot of `slist` inside a
  recorded out-edge range of `sstart` is one of the three edges above.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.Escape (vidx_mut_ok)

/-! ### Pure facts on segment offsets -/

theorem segOffset_cons_succ (a : ssa.SsaInstr) (l : List ssa.SsaInstr) (k : Nat) :
    segOffset (a :: l) (k + 1) = segEdgeCount a + segOffset l k := by
  simp [segOffset, List.take_succ_cons]

theorem segOffset_length_eq (l : List ssa.SsaInstr) :
    segOffset l l.length = (l.filterMap edgeOf).length := by
  induction l with
  | nil => simp [segOffset]
  | cons a l ih =>
    rw [List.length_cons, segOffset_cons_succ, ih]
    unfold segEdgeCount
    cases h : edgeOf a <;> simp [h]; omega

/-- The `j`-th mid-block edge target of a block comes from an edge-carrying instruction `k`
with `segOffset k = j`. -/
theorem filterMap_edge_idx (l : List ssa.SsaInstr) :
    ∀ j t, (l.filterMap edgeOf)[j]? = some t → ∃ k, ∃ hk : k < l.length,
      segOffset l k = j ∧ edgeOf (l[k]'hk) = some t := by
  induction l with
  | nil => intro j t h; simp at h
  | cons a l ih =>
    intro j t h
    cases ha : edgeOf a with
    | none =>
      simp only [List.filterMap_cons, ha] at h
      obtain ⟨k, hk, h1, h2⟩ := ih j t h
      refine ⟨k + 1, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · rw [segOffset_cons_succ, h1]; simp [segEdgeCount, ha]
      · simpa using h2
    | some x =>
      simp only [List.filterMap_cons, ha] at h
      cases j with
      | zero =>
        simp at h
        exact ⟨0, by simp, by simp [segOffset], by simp [ha, h]⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at h
        obtain ⟨k, hk, h1, h2⟩ := ih j t h
        refine ⟨k + 1, by simp only [List.length_cons]; omega, ?_, ?_⟩
        · rw [segOffset_cons_succ, h1]; simp [segEdgeCount, ha]; omega
        · simpa using h2

/-! ### The edge classification and its loop invariant -/

/-- The three kinds of segment edges of `f`. -/
def EdgeCase (f : ssa.SsaFunction) (src dst : Nat) : Prop :=
  ∃ b, ∃ hb : b < f.blocks.val.length,
    (∃ s, s < segOffset (f.blocks.val[b]'hb).instrs.val (f.blocks.val[b]'hb).instrs.val.length ∧
        src = blockBase f b + s ∧ dst = src + 1) ∨
    (∃ k, ∃ hk : k < (f.blocks.val[b]'hb).instrs.val.length, ∃ t,
        edgeOf ((f.blocks.val[b]'hb).instrs.val[k]'hk) = some t ∧ t.val < f.blocks.val.length ∧
        src = blockBase f b + segOffset (f.blocks.val[b]'hb).instrs.val k ∧ dst = blockBase f t.val) ∨
    (∃ t ∈ termTargets (f.blocks.val[b]'hb).term, t.val < f.blocks.val.length ∧
        src = blockBase f b +
          segOffset (f.blocks.val[b]'hb).instrs.val (f.blocks.val[b]'hb).instrs.val.length ∧
        dst = blockBase f t.val)

/-- Every `slist` slot inside a recorded range of `sstart` satisfies `P`; the range of the last
node runs to the end of `slist`. -/
def EdgesOk (P : Nat → Nat → Prop) (sstart slist : List Std.U32) : Prop :=
  (∀ i (hi : i < sstart.length), (sstart[i]'hi).val ≤ slist.length) ∧
  ∀ src k (hs : src < sstart.length) (hk : k < slist.length),
    (sstart[src]'hs).val ≤ k → (∀ h : src + 1 < sstart.length, k < (sstart[src + 1]'h).val) →
    P src (slist[k]'hk).val

theorem edgesOk_nil (P : Nat → Nat → Prop) (slist : List Std.U32) : EdgesOk P [] slist :=
  ⟨fun i hi => by simp at hi, fun src k hs => by simp at hs⟩

theorem edgesOk_push_slist {P : Nat → Nat → Prop} {sstart slist : List Std.U32} (x : Std.U32)
    (h : EdgesOk P sstart slist) (hne : 0 < sstart.length) (hp : P (sstart.length - 1) x.val) :
    EdgesOk P sstart (slist ++ [x]) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i hi => by have := h1 i hi; simp; omega, ?_⟩
  intro src k hs hk hlo hhi
  have hk' : k < slist.length + 1 := by simpa using hk
  by_cases hkl : k < slist.length
  · rw [List.getElem_append_left hkl]; exact h2 src k hs hkl hlo hhi
  · have hkeq : k = slist.length := by omega
    by_cases hsrc : src + 1 < sstart.length
    · have := hhi hsrc; have := h1 (src + 1) hsrc; omega
    · have hsrc' : src = sstart.length - 1 := by omega
      subst hkeq; subst hsrc'
      rw [List.getElem_append_right (Nat.le_refl _)]
      simpa using hp

theorem edgesOk_push_sstart {P : Nat → Nat → Prop} {sstart slist : List Std.U32} (y : Std.U32)
    (h : EdgesOk P sstart slist) (hy : y.val = slist.length) :
    EdgesOk P (sstart ++ [y]) slist := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i hi => ?_, ?_⟩
  · have hi' : i < sstart.length + 1 := by simpa using hi
    by_cases hil : i < sstart.length
    · rw [List.getElem_append_left hil]; exact h1 i hil
    · rw [List.getElem_append_right (by omega)]
      have : i - sstart.length = 0 := by omega
      simp [this, hy]
  · intro src k hs hk hlo hhi
    have hs' : src < sstart.length + 1 := by simpa using hs
    by_cases hsl : src < sstart.length
    · rw [List.getElem_append_left hsl] at hlo
      refine h2 src k hsl hk hlo (fun h => ?_)
      have := hhi (by simp; omega)
      rwa [List.getElem_append_left h] at this
    · exfalso
      rw [List.getElem_append_right (by omega)] at hlo
      have : src - sstart.length = 0 := by omega
      simp [this, hy] at hlo
      omega

/-! ### Small arithmetic facts -/

theorem u32_add_val (a b c : Std.U32) (h : a + b = ok c) : c.val = a.val + b.val := by
  have := UScalar.add_equiv a b
  rw [h] at this; simp at this; simpa using this.2.1

theorem cast_len_u32 {α : Type} (v : alloc.vec.Vec α) (h : v.val.length < 2 ^ 32) :
    (UScalar.cast .U32 (alloc.vec.Vec.len v) : Std.U32).val = v.val.length := by
  simpa [UScalar.size, UScalarTy.numBits] using Nat.mod_eq_of_lt h

/-! ### One block's mid-block edges -/

theorem edgeRun_edges {f : ssa.SsaFunction} {nb : Std.Usize} {base : alloc.vec.Vec Std.U32}
    (hnb : nb.val = f.blocks.val.length)
    (hbv : ∀ t (ht : t < base.val.length), (base.val[t]'ht).val = blockBase f t)
    (b : Std.Usize) (hb : b.val < f.blocks.val.length) (L : List ssa.BlockId)
    (hL : L = (f.blocks.val[b.val]'hb).instrs.val.filterMap edgeOf) :
    ∀ (ts : List ssa.BlockId) (j : Nat) (ss sl : alloc.vec.Vec Std.U32) (s : Std.U32) st',
      edgeRun nb base b (ss, sl, s) ts = ok st' →
      L.drop j = ts → j ≤ L.length →
      s.val = j → ss.val.length = blockBase f b.val + j + 1 →
      sl.val.length ≤ st'.2.1.val.length ∧
      st'.1.val.length = blockBase f b.val + L.length + 1 ∧
      (st'.2.1.val.length < 2 ^ 32 → EdgesOk (EdgeCase f) ss.val sl.val →
        EdgesOk (EdgeCase f) st'.1.val st'.2.1.val) := by
  intro ts
  induction ts with
  | nil =>
    intro j ss sl s st' h hd hj hs hss
    simp only [edgeRun] at h
    cases Result.ok_injective h
    have : L.length ≤ j := by simpa using hd
    exact ⟨le_refl _, by simp only; omega, fun _ h => h⟩
  | cons t rest ih =>
    intro j ss sl s st' h hd hj hs hss
    simp only [edgeRun] at h
    obtain ⟨st2, hstep, hrest⟩ := (bind_eq_ok _ _ _).mp h
    have hjt : L[j]? = some t := by
      have := congrArg (fun l => l[0]?) hd; simpa using this
    have hjlt : j < L.length := (List.getElem?_eq_some_iff.mp hjt).1
    have hrest' : L.drop (j + 1) = rest := by
      have := congrArg List.tail hd; simpa [List.tail_drop] using this
    rw [hL] at hjt
    obtain ⟨k, hk, hseg, hek⟩ := filterMap_edge_idx _ j t hjt
    simp only [edgeStep] at hstep
    obtain ⟨i1, hi1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
    obtain ⟨hbi, hi1e⟩ := vidx_ok _ _ _ hi1
    obtain ⟨fr, hfr, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
    simp only [lift, bind_ok] at hstep
    obtain ⟨sl2, hsl2, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
    obtain ⟨i3, hi3, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
    obtain ⟨sl3, hsl3, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
    obtain ⟨s2, hs2, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
    obtain ⟨ss2, hss2, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
    cases Result.ok_injective hstep
    have hi1v : i1.val = blockBase f b.val := by rw [hi1e]; exact hbv _ _
    have hfrv : fr.val = blockBase f b.val + j := by
      have := u32_add_val _ _ _ hfr; omega
    have hi3v : i3.val = blockBase f b.val + j + 1 := by
      have := u32_add_val _ _ _ hi3; simp at this; omega
    have hs2v : s2.val = j + 1 := by
      have := u32_add_val _ _ _ hs2; simp at this; omega
    have hsl3v := push_ok _ _ _ hsl3
    have hss2v := push_ok _ _ _ hss2
    have hsl2v : (t.val < f.blocks.val.length ∧ ∃ x : Std.U32, x.val = blockBase f t.val ∧
        sl2.val = sl.val ++ [x]) ∨ sl2 = sl := by
      split at hsl2
      · rename_i hlt
        obtain ⟨i4, hi4, hpush⟩ := (bind_eq_ok _ _ _).mp hsl2
        obtain ⟨_, hi4e⟩ := vidx_ok _ _ _ hi4
        have htv : t.val < nb.val := by simpa using hlt
        refine Or.inl ⟨by omega, i4, ?_, push_ok _ _ _ hpush⟩
        rw [hi4e, hbv, cast_usize]
      · exact Or.inr (Result.ok_injective hsl2).symm
    obtain ⟨hmono, hlen, hok⟩ := ih (j + 1) ss2 sl3 s2 st' hrest hrest' (by omega) hs2v
      (by rw [hss2v]; simp; omega)
    have hsl2len : sl.val.length ≤ sl2.val.length := by
      rcases hsl2v with ⟨_, x, _, h⟩ | h <;> simp [h]
    refine ⟨by rw [hsl3v] at hmono; simp at hmono; omega, hlen, fun hfin hE => hok hfin ?_⟩
    have hsl3lt : sl3.val.length < 2 ^ 32 := by omega
    have hE2 : EdgesOk (EdgeCase f) ss.val sl2.val := by
      rcases hsl2v with ⟨htv, x, hx, h⟩ | h
      · rw [h]
        apply edgesOk_push_slist x hE (by omega)
        rw [hx, hss]
        exact ⟨b.val, hb, Or.inr (Or.inl ⟨k, hk, t, hek, htv, by rw [hseg]; omega, rfl⟩)⟩
      · rw [h]; exact hE
    have hE3 : EdgesOk (EdgeCase f) ss.val sl3.val := by
      rw [hsl3v]
      apply edgesOk_push_slist i3 hE2 (by omega)
      rw [hi3v, hss]
      refine ⟨b.val, hb, Or.inl ⟨j, ?_, by omega, by omega⟩⟩
      rw [segOffset_length_eq, ← hL]; exact hjlt
    rw [hss2v]
    exact edgesOk_push_sstart _ hE3 (cast_len_u32 sl3 hsl3lt)

/-! ### One block's terminator edges -/

theorem termRun_edges {f : ssa.SsaFunction} {nb : Std.Usize} {base : alloc.vec.Vec Std.U32}
    (hnb : nb.val = f.blocks.val.length)
    (hbv : ∀ t (ht : t < base.val.length), (base.val[t]'ht).val = blockBase f t)
    (b : Nat) (hb : b < f.blocks.val.length) (ss : List Std.U32)
    (hss : ss.length = blockBase f b +
      segOffset (f.blocks.val[b]'hb).instrs.val (f.blocks.val[b]'hb).instrs.val.length + 1) :
    ∀ (ts : List ssa.BlockId) (sl sl' : alloc.vec.Vec Std.U32),
      termRun nb base sl ts = ok sl' → (∀ t ∈ ts, t ∈ termTargets (f.blocks.val[b]'hb).term) →
      sl.val.length ≤ sl'.val.length ∧
      (sl'.val.length < 2 ^ 32 → EdgesOk (EdgeCase f) ss sl.val → EdgesOk (EdgeCase f) ss sl'.val) := by
  intro ts
  induction ts with
  | nil =>
    intro sl sl' h _
    simp only [termRun] at h
    cases Result.ok_injective h
    exact ⟨le_refl _, fun _ h => h⟩
  | cons t rest ih =>
    intro sl sl' h hmem
    simp only [termRun] at h
    obtain ⟨sl2, hstep, hrest⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hm, hk⟩ := ih sl2 sl' hrest (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
    simp only [termStep, lift, bind_ok] at hstep
    split at hstep
    · rename_i hlt
      have htv : t.val < nb.val := by simpa using hlt
      obtain ⟨i1, hi1, hpush⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨_, hi1e⟩ := vidx_ok _ _ _ hi1
      have hsl2 := push_ok _ _ _ hpush
      refine ⟨by rw [hsl2] at hm; simp at hm; omega, fun hfin hE => hk hfin ?_⟩
      rw [hsl2]
      apply edgesOk_push_slist i1 hE (by omega)
      rw [hi1e, hbv, cast_usize, hss]
      exact ⟨b, hb, Or.inr (Or.inr ⟨t, hmem t (by simp), by omega, by omega, rfl⟩)⟩
    · cases Result.ok_injective hstep
      exact ⟨hm, hk⟩

/-! ### The edge loop over all blocks -/

theorem loop2_edges (f : ssa.SsaFunction) (nb : Std.Usize) (base : alloc.vec.Vec Std.U32)
    (hnb : nb.val = f.blocks.val.length)
    (hbv : ∀ t (ht : t < base.val.length), (base.val[t]'ht).val = blockBase f t)
    (b : Std.Usize) (ss sl ss' sl' : alloc.vec.Vec Std.U32)
    (hrun : ssa.verify.build_segments_loop2 f.blocks nb base b ss sl = ok (ss', sl'))
    (hble : b.val ≤ nb.val) (hss : ss.val.length = blockBase f b.val)
    (hE : sl.val.length < 2 ^ 32 → EdgesOk (EdgeCase f) ss.val sl.val) :
    ss'.val.length = blockBase f nb.val ∧
      (sl'.val.length < 2 ^ 32 → EdgesOk (EdgeCase f) ss'.val sl'.val) := by
  unfold ssa.verify.build_segments_loop2 at hrun
  refine loop_ind _
    (fun (z : Std.Usize × alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32) => nb.val - z.1.val)
    (fun z => z.1.val ≤ nb.val ∧ z.2.1.val.length = blockBase f z.1.val ∧
      (z.2.2.val.length < 2 ^ 32 → EdgesOk (EdgeCase f) z.2.1.val z.2.2.val))
    (fun res => res.1.val.length = blockBase f nb.val ∧
      (res.2.val.length < 2 ^ 32 → EdgesOk (EdgeCase f) res.1.val res.2.val))
    ?_ _ _ ⟨hble, hss, hE⟩ hrun
  rintro ⟨b, ss, sl⟩ ⟨hble, hss, hE⟩
  simp only at hble hss hE
  constructor
  · intro y hy
    simp only [ssa.verify.build_segments_loop2.body] at hy
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hge
      have hbEq : b.val = nb.val := by
        have : ¬ b.val < nb.val := by simpa using hge
        omega
      cases Result.ok_injective hy
      exact ⟨by rw [hss, hbEq], hE⟩
  · intro x' hx'
    simp only [ssa.verify.build_segments_loop2.body] at hx'
    split at hx'
    · rename_i hlt
      have hbLt : b.val < nb.val := by simpa using hlt
      have hb : b.val < f.blocks.val.length := by omega
      obtain ⟨blk, hblk, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      obtain ⟨_, hblke⟩ := vidx_ok _ _ _ hblk
      subst hblke
      simp only [lift, bind_ok] at hx'
      obtain ⟨ss1, hss1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      obtain ⟨r, hin, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      rw [loop2_inner_zero] at hin
      obtain ⟨st, hst, hin⟩ := (bind_eq_ok _ _ _).mp hin
      cases Result.ok_injective hin
      obtain ⟨ts, hts, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      obtain ⟨sl2, hsl2, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      obtain ⟨b1, hb1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      cases Result.ok_injective hx'
      have hb1v := add1_ok _ _ hb1
      have hss1v := push_ok _ _ _ hss1
      obtain ⟨hm1, hl1, hok1⟩ := edgeRun_edges hnb hbv b hb _ rfl _ 0 ss1 sl 0#u32 st hst
        (by simp) (by simp) (by simp) (by rw [hss1v]; simp [hss])
      rw [loop2_term_eq nb base ts _ st.2.1 0#usize rfl (by simp)] at hsl2
      simp only [show (0#usize).val = 0 from rfl, List.drop_zero,
        term_succs_targets_of_ok hts] at hsl2
      obtain ⟨hm2, hok2⟩ := termRun_edges hnb hbv b.val hb st.1.val
        (by rw [hl1, segOffset_length_eq]) _ st.2.1 sl2 hsl2 (fun t ht => ht)
      refine ⟨⟨by simp only; omega, ?_, ?_⟩, by simp only; omega⟩
      · simp only
        rw [hb1v, blockBase_succ hb, hl1]
        unfold blockSegCount
        rw [segOffset_length_eq]
        omega
      · intro hfin
        simp only at hfin ⊢
        refine hok2 hfin (hok1 (by omega) ?_)
        rw [hss1v]
        exact edgesOk_push_sstart _ (hE (by omega)) (cast_len_u32 sl (by omega))
    · simp at hx'

/-! ### `slist` fits in `u32` (copied from the private lemmas of `VerifyBuildSegments`) -/

theorem segE_u32_add_ok (a b c : Std.U32) (h : a + b = ok c) : c.val = a.val + b.val := by
  have := UScalar.add_equiv a b
  rw [h] at this; simp at this; simpa using this.2.1

theorem segE_list_sum_map_set_add {l : List Std.U32} {idx : Nat} {v : Std.U32}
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

theorem segE_list_sum_map_replicate_zero (n : Nat) :
    ((List.replicate n (0#u32)).map UScalar.val).sum = 0 := by
  induction n with
  | zero => rfl
  | succ _ _ => simp [List.replicate_succ]

theorem segE_resize_new_u32_ok (n : Std.Usize) (v : alloc.vec.Vec Std.U32)
    (h : alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) n 0#u32 = ok v) :
    v.val = List.replicate n.val 0#u32 := by
  have hs := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) n 0#u32 rfl
  rw [h] at hs
  simpa [List.resize] using (WP.spec_ok v).mp hs


theorem segE_build_segments_loop3_sum (slist : alloc.vec.Vec Std.U32)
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
      have hi5Val := segE_u32_add_ok _ _ _ hi5
      have hk1Val := add1_ok _ _ hk1
      refine ⟨⟨by simp only; omega, ?_, ?_⟩, by simp only; omega⟩
      · simp only [hbackEq, alloc.vec.Vec.set_val_eq, List.length_set, hlen]
      · simp only [hbackEq, alloc.vec.Vec.set_val_eq]
        rw [segE_list_sum_map_set_add hi3Lt (by rw [hi5Val, hi4Eq]; rfl), hsum, hk1Val]
    · simp at hx'

theorem segE_build_segments_loop4_sum (n : Std.Usize)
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
        have hi3Val := segE_u32_add_ok _ _ _ hi3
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


/-! ### Every segment edge is a fall-through, an instruction edge or a terminator edge -/

theorem rows_instr_bound {blocks : List ssa.SsaBlock} (rows : RowsFit blocks) :
    (blocks.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32 := by
  have : ∀ l : List ssa.SsaBlock, (l.map (fun blk => blk.instrs.val.length)).sum ≤
      (l.map fun blk => blk.instrs.val.length + 1).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons]; omega
  have := this blocks
  unfold RowsFit at rows
  omega

theorem segment_edge_edgeCase {f : ssa.SsaFunction} {G : ssa.verify.SegGraph}
    (run : ssa.verify.build_segments f = ok G) (rows : RowsFit f.blocks.val)
    {src dst : Nat} (he : SegmentEdge G src dst) : EdgeCase f src dst := by
  have spec := build_segments_sound (rows_instr_bound rows) run
  unfold ssa.verify.build_segments at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨base1, ibase1, seg1, total⟩, hloop1, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨ibase2, hpushIB2, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i3, hi3, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨sstart1, slist⟩, hloop2, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨sstart2, hpushSS2, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i6, hi6, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨pstart, hpstart, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨pstart1, hloop3, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨pstart2, hloop4, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨plist1, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  -- `slist` fits in `u32`
  have hpstartEq := segE_resize_new_u32_ok i6 pstart hpstart
  have hi6Val := add1_ok _ _ hi6
  have hnVal : (UScalar.cast .Usize total : Std.Usize).val = total.val := cast_usize total
  obtain ⟨hps1Len, hps1Sum⟩ := segE_build_segments_loop3_sum slist pstart pstart1 total.val
    (by simp [hpstartEq, hi6Val, hnVal])
    (by rw [hpstartEq, segE_list_sum_map_replicate_zero])
    hloop3
  have hslistLt32 : slist.val.length < 2 ^ 32 := by
    have hsumLt := segE_build_segments_loop4_sum (UScalar.cast .Usize total) pstart1 pstart2
      (by simpa [hnVal] using hps1Len) hloop4
    omega
  -- block bases
  have hbl : base1.val.length = f.blocks.val.length := spec.base_len
  have hbv : ∀ t (ht : t < base1.val.length), (base1.val[t]'ht).val = blockBase f t :=
    fun t ht => spec.base_val t (by omega)
  -- the edge loop
  obtain ⟨_, hok⟩ := loop2_edges f _ base1 (by simp) hbv 0#usize _ _ sstart1 slist hloop2
    (by simp) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, blockBase_zero])
    (fun _ => by
      simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using edgesOk_nil (EdgeCase f) [])
  have hfin : EdgesOk (EdgeCase f) sstart2.val slist.val := by
    rw [push_ok _ _ _ hpushSS2]
    exact edgesOk_push_sstart _ (hok hslistLt32) (cast_len_u32 slist hslistLt32)
  obtain ⟨hsrc, hend, k, hk, hlo, hhi, hdst⟩ := he
  rw [← hdst]
  exact hfin.2 src k hsrc hk hlo (fun _ => hhi)

/-- Soundness of the segment edges: every `SegmentEdge` is an intra-block fall-through, a
mid-block instruction edge or a terminator edge. -/
theorem segment_edge_cases {f : ssa.SsaFunction} {G : ssa.verify.SegGraph}
    (run : ssa.verify.build_segments f = ok G) (rows : RowsFit f.blocks.val)
    {src dst : Nat} (he : SegmentEdge G src dst) :
    ∃ b, ∃ hb : b < f.blocks.val.length,
      let instrs := (f.blocks.val[b]'hb).instrs.val
      (∃ s, s < segOffset instrs instrs.length ∧ src = blockBase f b + s ∧ dst = src + 1) ∨
      (∃ k, ∃ hk : k < instrs.length, ∃ t, edgeOf (instrs[k]'hk) = some t ∧
          t.val < f.blocks.val.length ∧
          src = blockBase f b + segOffset instrs k ∧ dst = blockBase f t.val) ∨
      (∃ t ∈ termTargets (f.blocks.val[b]'hb).term, t.val < f.blocks.val.length ∧
          src = blockBase f b + segOffset instrs instrs.length ∧ dst = blockBase f t.val) :=
  segment_edge_edgeCase run rows he

/-! ### Corollaries -/

/-- A node strictly inside block `b`'s segment range is not a block base. -/
theorem mid_ne_blockBase {f : ssa.SsaFunction} {b s t : Nat} (hb : b < f.blocks.val.length)
    (hs : s < segOffset (f.blocks.val[b]'hb).instrs.val (f.blocks.val[b]'hb).instrs.val.length)
    (_ht : t < f.blocks.val.length) :
    blockBase f b + s + 1 ≠ blockBase f t := by
  intro h
  have hsucc := blockBase_succ hb
  unfold blockSegCount at hsucc
  rcases Nat.lt_or_ge b t with hlt | hge
  · have := blockBase_mono (f := f) (show b + 1 ≤ t by omega); omega
  · have := blockBase_mono (f := f) hge; omega

/-- A node `blockBase f b + x` with `x` at most the block's edge count determines `b`. -/
theorem block_of_node {f : ssa.SsaFunction} {b b' x x' : Nat}
    (hb : b < f.blocks.val.length) (hb' : b' < f.blocks.val.length)
    (hx : x ≤ segOffset (f.blocks.val[b]'hb).instrs.val (f.blocks.val[b]'hb).instrs.val.length)
    (hx' : x' ≤ segOffset (f.blocks.val[b']'hb').instrs.val (f.blocks.val[b']'hb').instrs.val.length)
    (h : blockBase f b + x = blockBase f b' + x') : b = b' := by
  have h1 := blockBase_succ hb
  have h2 := blockBase_succ hb'
  unfold blockSegCount at h1 h2
  exact blockBase_disjoint (u := blockBase f b + x) hb hb' (Nat.le_add_right _ _) (by omega)
    (by omega) (by omega)

/-- A segment that starts after an edge-carrying instruction inside block `b` has the previous
segment as its only predecessor. -/
theorem segment_edge_into_mid {f : ssa.SsaFunction} {G : ssa.verify.SegGraph}
    (run : ssa.verify.build_segments f = ok G) (rows : RowsFit f.blocks.val)
    {src dst b s : Nat} (hb : b < f.blocks.val.length)
    (hs : s < segOffset (f.blocks.val[b]'hb).instrs.val (f.blocks.val[b]'hb).instrs.val.length)
    (he : SegmentEdge G src dst) (hdst : dst = blockBase f b + s + 1) :
    src = blockBase f b + s := by
  obtain ⟨b', hb', ⟨s', -, -, hd⟩ | ⟨k, hk, t, -, ht, -, hd⟩ | ⟨t, -, ht, -, hd⟩⟩ :=
    segment_edge_edgeCase run rows he
  · omega
  · exact absurd (hdst.symm.trans hd) (mid_ne_blockBase hb hs ht)
  · exact absurd (hdst.symm.trans hd) (mid_ne_blockBase hb hs ht)

/-- The segment ending with the edge-carrying instruction `k` of block `b` (target `t`) only
falls through to the next segment or jumps to the base of `t`. -/
theorem segment_edge_out_mid {f : ssa.SsaFunction} {G : ssa.verify.SegGraph}
    (run : ssa.verify.build_segments f = ok G) (rows : RowsFit f.blocks.val)
    {src dst b k : Nat} (hb : b < f.blocks.val.length)
    (hk : k < (f.blocks.val[b]'hb).instrs.val.length) {t : ssa.BlockId}
    (het : edgeOf ((f.blocks.val[b]'hb).instrs.val[k]'hk) = some t)
    (hsrc : src = blockBase f b + segOffset (f.blocks.val[b]'hb).instrs.val k)
    (he : SegmentEdge G src dst) :
    dst = src + 1 ∨ dst = blockBase f t.val := by
  -- the segment of `k` is followed by another one in the same block
  have hstep : segOffset (f.blocks.val[b]'hb).instrs.val (k + 1) =
      segOffset (f.blocks.val[b]'hb).instrs.val k + 1 := by
    rw [segOffset_succ hk]; simp [segEdgeCount, het]
  have hlast : segOffset (f.blocks.val[b]'hb).instrs.val (k + 1) ≤
      segOffset (f.blocks.val[b]'hb).instrs.val (f.blocks.val[b]'hb).instrs.val.length :=
    segOffset_mono (by omega)
  obtain ⟨b', hb', ⟨s', -, -, hd⟩ | ⟨k', hk', t', het', -, hs', hd⟩ | ⟨t', -, -, hs', -⟩⟩ :=
    segment_edge_edgeCase run rows he
  · exact Or.inl hd
  · have hbb : b = b' := block_of_node hb hb' (x := segOffset (f.blocks.val[b]'hb).instrs.val k)
      (x' := segOffset (f.blocks.val[b']'hb').instrs.val k') (by omega)
      (segOffset_mono (by omega)) (hsrc.symm.trans hs')
    subst hbb
    have hk2 : k' < (f.blocks.val[b]'hb).instrs.val.length := hk'
    have het2 : edgeOf ((f.blocks.val[b]'hb).instrs.val[k']'hk2) = some t' := het'
    have hs2 : src = blockBase f b + segOffset (f.blocks.val[b]'hb).instrs.val k' := hs'
    clear het' hs' hk'
    have hkk : k = k' := by
      have hstep' : segOffset (f.blocks.val[b]'hb).instrs.val (k' + 1) =
          segOffset (f.blocks.val[b]'hb).instrs.val k' + 1 := by
        rw [segOffset_succ hk2]; simp [segEdgeCount, het2]
      rcases Nat.lt_trichotomy k k' with hlt | heq | hgt
      · have := segOffset_mono (instrs := (f.blocks.val[b]'hb).instrs.val)
          (show k + 1 ≤ k' by omega)
        omega
      · exact heq
      · have := segOffset_mono (instrs := (f.blocks.val[b]'hb).instrs.val)
          (show k' + 1 ≤ k by omega)
        omega
    subst hkk
    rw [het] at het2
    cases het2
    exact Or.inr hd
  · have hbb : b = b' := block_of_node hb hb' (x := segOffset (f.blocks.val[b]'hb).instrs.val k)
      (by omega) (Nat.le_refl _) (hsrc.symm.trans hs')
    subst hbb
    have hs2 : src = blockBase f b +
        segOffset (f.blocks.val[b]'hb).instrs.val (f.blocks.val[b]'hb).instrs.val.length := hs'
    omega

/-! ### Packaged facts for the scheduling proofs -/

structure SegEdgeFacts (f : ssa.SsaFunction) (G : ssa.verify.SegGraph) : Prop where
  intoMid : ∀ b (hb : b < f.blocks.val.length) x,
    x < segOffset f.blocks.val[b].instrs.val f.blocks.val[b].instrs.val.length →
    ∀ src, SegmentEdge G src (blockBase f b + x + 1) → src = blockBase f b + x
  outMid : ∀ b (hb : b < f.blocks.val.length) k (hk : k < f.blocks.val[b].instrs.val.length) t,
    edgeOf f.blocks.val[b].instrs.val[k] = some t →
    ∀ dst, SegmentEdge G (blockBase f b + segOffset f.blocks.val[b].instrs.val k) dst →
      dst = blockBase f b + segOffset f.blocks.val[b].instrs.val k + 1 ∨ dst = blockBase f t.val

theorem seg_edge_facts {f : ssa.SsaFunction} {G : ssa.verify.SegGraph}
    (run : ssa.verify.build_segments f = ok G) (rows : RowsFit f.blocks.val) :
    SegEdgeFacts f G where
  intoMid := fun _ hb _ hx _ he => segment_edge_into_mid run rows hb hx he rfl
  outMid := fun _ hb _ hk _ het _ he => segment_edge_out_mid run rows hb hk het rfl he

end BeamcProofs.Opt.Preserve
