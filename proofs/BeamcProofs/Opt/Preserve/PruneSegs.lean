import BeamcProofs.Opt.Preserve.SegEdges
/-
  `ssa.verify.build_segments` succeeds on every function within the row budget whose edge
  list fits in `u32`.

  The edge list of a block has, per edge-carrying instruction, the fall-through slot and the
  slot of an in-range target, and per in-range terminator target one slot (`blockCount`).
  `build_segments_slist_count` reads the edge-list length of a successful run; the existence
  theorem `build_segments_exists` runs the edge loop forward and then the transposition
  (loops 3–5), a counting sort over the edge targets.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa

/-! ### Edge-list length -/

def edgeCost (nb : Nat) (t : ssa.BlockId) : Nat := if t.val < nb then 2 else 1

def termCost (nb : Nat) (t : ssa.BlockId) : Nat := if t.val < nb then 1 else 0

/-- The number of `slist` slots of a block. -/
def blockCount (nb : Nat) (blk : ssa.SsaBlock) : Nat :=
  ((blk.instrs.val.filterMap edgeOf).map (edgeCost nb)).sum +
    ((termTargets blk.term).map (termCost nb)).sum

def countPrefix (blocks : List ssa.SsaBlock) (nb b : Nat) : Nat :=
  ((blocks.take b).map (blockCount nb)).sum

/-- The length of the edge list of a function. -/
def slistCount (blocks : List ssa.SsaBlock) : Nat := countPrefix blocks blocks.length blocks.length

theorem countPrefix_succ {blocks : List ssa.SsaBlock} {nb b : Nat} (hb : b < blocks.length) :
    countPrefix blocks nb (b + 1) = countPrefix blocks nb b + blockCount nb blocks[b] :=
  take_succ_sum blocks (blockCount nb) hb

theorem countPrefix_mono {blocks : List ssa.SsaBlock} {nb b1 b2 : Nat} (h : b1 ≤ b2) :
    countPrefix blocks nb b1 ≤ countPrefix blocks nb b2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    by_cases hm : m < blocks.length
    · rw [countPrefix_succ hm]; omega
    · have h1 : blocks.take (m + 1) = blocks := List.take_of_length_le (by omega)
      have h2 : blocks.take m = blocks := List.take_of_length_le (by omega)
      simp only [countPrefix, h1, h2] at ih ⊢; exact ih

theorem edgeRun_count (nb : Std.Usize) (base : alloc.vec.Vec Std.U32) (b : Std.Usize) :
    ∀ (ts : List ssa.BlockId) st st', edgeRun nb base b st ts = ok st' →
      st'.2.1.val.length = st.2.1.val.length + (ts.map (edgeCost nb.val)).sum := by
  intro ts
  induction ts with
  | nil =>
    intro st st' h
    simp only [edgeRun] at h
    cases Result.ok_injective h
    simp
  | cons t rest ih =>
    intro st st' h
    simp only [edgeRun] at h
    obtain ⟨st2, hstep, hrest⟩ := (bind_eq_ok _ _ _).mp h
    have h1 := ih st2 st' hrest
    obtain ⟨ss, sl, s⟩ := st
    simp only [edgeStep] at hstep
    obtain ⟨i1, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
    obtain ⟨fr, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
    simp only [lift, bind_ok] at hstep
    obtain ⟨sl2, hsl2, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
    obtain ⟨i3, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
    obtain ⟨sl3, hsl3, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
    obtain ⟨s2, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
    obtain ⟨ss2, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
    cases Result.ok_injective hstep
    have hsl2v : sl2.val.length = sl.val.length + (if t.val < nb.val then 1 else 0) := by
      split at hsl2
      · rename_i hlt
        obtain ⟨i4, _, hpush⟩ := (bind_eq_ok _ _ _).mp hsl2
        have htv : t.val < nb.val := by simpa using hlt
        rw [push_ok _ _ _ hpush]; simp [htv]
      · rename_i hlt
        have htv : ¬ t.val < nb.val := by simpa using hlt
        cases Result.ok_injective hsl2; simp [htv]
    rw [h1]
    simp only [push_ok _ _ _ hsl3, List.length_append, List.length_singleton, hsl2v,
      List.map_cons, List.sum_cons, edgeCost]
    split_ifs <;> omega

theorem termRun_count (nb : Std.Usize) (base : alloc.vec.Vec Std.U32) :
    ∀ (ts : List ssa.BlockId) (sl sl' : alloc.vec.Vec Std.U32), termRun nb base sl ts = ok sl' →
      sl'.val.length = sl.val.length + (ts.map (termCost nb.val)).sum := by
  intro ts
  induction ts with
  | nil =>
    intro sl sl' h
    simp only [termRun] at h
    cases Result.ok_injective h
    simp
  | cons t rest ih =>
    intro sl sl' h
    simp only [termRun] at h
    obtain ⟨sl2, hstep, hrest⟩ := (bind_eq_ok _ _ _).mp h
    rw [ih sl2 sl' hrest]
    simp only [termStep, lift, bind_ok] at hstep
    split at hstep
    · rename_i hlt
      have htv : t.val < nb.val := by simpa using hlt
      obtain ⟨i1, _, hpush⟩ := (bind_eq_ok _ _ _).mp hstep
      rw [push_ok _ _ _ hpush]
      simp [termCost, htv]; omega
    · rename_i hlt
      have htv : ¬ t.val < nb.val := by simpa using hlt
      cases Result.ok_injective hstep
      simp [termCost, htv]

/-- The edge loop of a successful run lists `countPrefix` slots. -/
theorem loop2_count (v : alloc.vec.Vec ssa.SsaBlock) (nb : Std.Usize) (base : alloc.vec.Vec Std.U32)
    (hnb : nb.val ≤ v.val.length) (C : Nat) (b : Std.Usize) (ss sl ss' sl' : alloc.vec.Vec Std.U32)
    (hrun : ssa.verify.build_segments_loop2 v nb base b ss sl = ok (ss', sl'))
    (hble : b.val ≤ nb.val) (hsl : sl.val.length = C + countPrefix v.val nb.val b.val) :
    sl'.val.length = C + countPrefix v.val nb.val nb.val := by
  unfold ssa.verify.build_segments_loop2 at hrun
  refine loop_ind _
    (fun (z : Std.Usize × alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32) => nb.val - z.1.val)
    (fun z => z.1.val ≤ nb.val ∧ z.2.2.val.length = C + countPrefix v.val nb.val z.1.val)
    (fun res => res.2.val.length = C + countPrefix v.val nb.val nb.val)
    ?_ _ _ ⟨hble, hsl⟩ hrun
  rintro ⟨b, ss, sl⟩ ⟨hble, hsl⟩
  simp only at hble hsl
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
      simp only; rw [hsl, hbEq]
  · intro x' hx'
    simp only [ssa.verify.build_segments_loop2.body] at hx'
    split at hx'
    · rename_i hlt
      have hbLt : b.val < nb.val := by simpa using hlt
      have hb : b.val < v.val.length := by omega
      obtain ⟨blk, hblk, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      obtain ⟨_, hblke⟩ := vidx_ok _ _ _ hblk
      subst hblke
      simp only [lift, bind_ok] at hx'
      obtain ⟨ss1, _, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      obtain ⟨r, hin, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      rw [loop2_inner_zero] at hin
      obtain ⟨st, hst, hin⟩ := (bind_eq_ok _ _ _).mp hin
      cases Result.ok_injective hin
      obtain ⟨ts, hts, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      obtain ⟨sl2, hsl2, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      obtain ⟨b1, hb1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      cases Result.ok_injective hx'
      have hb1v := add1_ok _ _ hb1
      have e1 := edgeRun_count nb base b _ _ st hst
      rw [loop2_term_eq nb base ts _ st.2.1 0#usize rfl (by simp)] at hsl2
      simp only [show (0#usize).val = 0 from rfl, List.drop_zero,
        term_succs_targets_of_ok hts] at hsl2
      have e2 := termRun_count nb base _ _ sl2 hsl2
      refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
      simp only
      rw [e2, e1, hb1v, countPrefix_succ hb]
      simp only [blockCount]
      omega
    · simp at hx'

/-! ### The edge loop, forward -/

/-- What loops 3–5 need of `sstart` / `slist`: `sstart` is sorted, starts at `0` and stays
within `slist`; every `slist` entry is a node below `T`. -/
def EdgeLists (T : Nat) (ss sl : List Std.U32) : Prop :=
  ss.Pairwise (fun a b => a.val ≤ b.val) ∧ (∀ x ∈ ss, x.val ≤ sl.length) ∧
    (ss = [] → sl = []) ∧ (∀ h : 0 < ss.length, (ss[0]'h).val = 0) ∧ ∀ y ∈ sl, y.val < T

theorem edgeLists_nil (T : Nat) : EdgeLists T [] [] :=
  ⟨List.Pairwise.nil, by simp, fun _ => rfl, fun h => by simp at h, by simp⟩

theorem edgeLists_push_sl {T : Nat} {ss sl : List Std.U32} (y : Std.U32) (h : EdgeLists T ss sl)
    (hne : ss ≠ []) (hy : y.val < T) : EdgeLists T ss (sl ++ [y]) := by
  obtain ⟨h1, h2, _, h4, h5⟩ := h
  refine ⟨h1, fun x hx => by have := h2 x hx; simp; omega, fun e => absurd e hne, h4, ?_⟩
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact h5 z hz
  · simp at hz; subst hz; exact hy

theorem edgeLists_push_ss {T : Nat} {ss sl : List Std.U32} (y : Std.U32) (h : EdgeLists T ss sl)
    (hy : y.val = sl.length) : EdgeLists T (ss ++ [y]) sl := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, fun e => by simp at e, fun hl => ?_, h5⟩
  · rw [List.pairwise_append]
    refine ⟨h1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    simp at hb; subst hb; rw [hy]; exact h2 a ha
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h2 x hx
    · simp at hx; subst hx; omega
  · by_cases he : ss = []
    · subst he
      have := h3 rfl
      subst this
      simp [hy]
    · have hp : 0 < ss.length := List.length_pos_iff.mpr he
      rw [List.getElem_append_left hp]
      exact h4 hp

theorem cast_len_u32' {α : Type} (v : alloc.vec.Vec α) (h : v.val.length < 2 ^ 32) :
    (UScalar.cast .U32 (Usize.ofNatCore v.val.length (by have := v.property; scalar_tac)) :
      Std.U32).val = v.val.length := by
  have := cast_len_u32 v h
  simpa [alloc.vec.Vec.len] using this

theorem edgeRun_ok (nb : Std.Usize) (base : alloc.vec.Vec Std.U32) (b : Std.Usize) (T B : Nat)
    (hT : T ≤ 2 ^ 32) (hbl : nb.val ≤ base.val.length)
    (hbase : ∀ t (ht : t < base.val.length), (base.val[t]'ht).val < T)
    (hb : b.val < base.val.length) (hB : (base.val[b.val]'hb).val = B) :
    ∀ (ts : List ssa.BlockId) (ss sl : alloc.vec.Vec Std.U32) (s : Std.U32),
      B + s.val + ts.length < T →
      sl.val.length + (ts.map (edgeCost nb.val)).sum < 2 ^ 32 →
      ss.val.length + ts.length < 2 ^ 32 → ss.val ≠ [] →
      EdgeLists T ss.val sl.val →
      ∃ st', edgeRun nb base b (ss, sl, s) ts = ok st' ∧ EdgeLists T st'.1.val st'.2.1.val ∧
        st'.2.1.val.length = sl.val.length + (ts.map (edgeCost nb.val)).sum ∧
        st'.1.val.length = ss.val.length + ts.length := by
  have umax : U32.max = 4294967295 := by scalar_tac
  have uumax : 4294967295 ≤ Usize.max := by scalar_tac
  intro ts
  induction ts with
  | nil =>
    intro ss sl s _ _ _ _ hE
    exact ⟨(ss, sl, s), rfl, hE, by simp, by simp⟩
  | cons t rest ih =>
    intro ss sl s hs hsl hss hne hE
    simp only [List.length_cons, List.map_cons, List.sum_cons] at hs hsl hss
    have hcost : 1 ≤ edgeCost nb.val t := by unfold edgeCost; split <;> omega
    obtain ⟨fr, hfr, hfrv⟩ := add_u32_some (base.val[b.val]'hb) s (by rw [hB]; omega)
    obtain ⟨i3, hi3, hi3v⟩ := add_u32_some fr 1#u32 (by simp; omega)
    obtain ⟨s2, hs2, hs2v⟩ := add_u32_some s 1#u32 (by simp; omega)
    have hi3T : i3.val < T := by rw [hi3v, hfrv, hB]; simp; omega
    -- the in-range target slot
    obtain ⟨sl2, hsl2, hsl2v, hE2, hcount⟩ : ∃ sl2 : alloc.vec.Vec Std.U32,
        (if (UScalar.cast .Usize t : Std.Usize) < nb then do
            let i4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) base
              (UScalar.cast .Usize t)
            alloc.vec.Vec.push sl i4
          else ok sl) = ok sl2 ∧
        sl2.val.length + 1 = sl.val.length + edgeCost nb.val t ∧
        EdgeLists T ss.val sl2.val ∧ sl2.val.length < 2 ^ 32 - 1 := by
      by_cases htn : t.val < nb.val
      · have hc : (UScalar.cast .Usize t : Std.Usize) < nb := by
          simp only [UScalar.lt_equiv, cast_usize]; exact htn
        have hti : (UScalar.cast .Usize t : Std.Usize).val < base.val.length := by
          rw [cast_usize]; omega
        obtain ⟨sl2, hp, hpv⟩ := push_some sl (base.val[(UScalar.cast .Usize t : Std.Usize).val]'hti)
          (by omega)
        refine ⟨sl2, ?_, ?_, ?_, ?_⟩
        · rw [if_pos hc, vec_index_ok base _ hti, bind_ok]; exact hp
        · simp [hpv, edgeCost, htn]
        · rw [hpv]; exact edgeLists_push_sl _ hE hne (hbase _ _)
        · simp [hpv, edgeCost, htn] at hsl ⊢; omega
      · have hc : ¬ (UScalar.cast .Usize t : Std.Usize) < nb := by
          simp only [UScalar.lt_equiv, cast_usize]; exact htn
        refine ⟨sl, by simp [hc], by simp [edgeCost, htn], hE, ?_⟩
        simp [edgeCost, htn] at hsl; omega
    obtain ⟨sl3, hsl3, hsl3v⟩ := push_some sl2 i3 (by omega)
    have hsl3lt : sl3.val.length < 2 ^ 32 := by rw [hsl3v]; simp; omega
    obtain ⟨ss2, hss2, hss2v⟩ := push_some ss (UScalar.cast .U32 (alloc.vec.Vec.len sl3))
      (by omega)
    have hE3 : EdgeLists T ss.val sl3.val := by
      rw [hsl3v]; exact edgeLists_push_sl _ hE2 hne hi3T
    have hE4 : EdgeLists T ss2.val sl3.val := by
      rw [hss2v]; exact edgeLists_push_ss _ hE3 (cast_len_u32 sl3 hsl3lt)
    have hstep : edgeStep nb base b (ss, sl, s) t = ok (ss2, sl3, s2) := by
      simp only [edgeStep, vec_index_ok base b hb, bind_ok, hfr, lift]
      rw [hsl2]
      simp only [bind_ok, hi3, hsl3, hs2, hss2]
    obtain ⟨st', hrun, hE', hl1, hl2⟩ := ih ss2 sl3 s2 (by rw [hs2v]; simp; omega)
      (by rw [hsl3v]; simp; omega) (by rw [hss2v]; simp; omega)
      (by rw [hss2v]; simp) hE4
    refine ⟨st', ?_, hE', ?_, ?_⟩
    · simp only [edgeRun, hstep, bind_ok, hrun]
    · rw [hl1, hsl3v]; simp; omega
    · rw [hl2, hss2v]; simp; omega

theorem termRun_ok (nb : Std.Usize) (base : alloc.vec.Vec Std.U32) (T : Nat)
    (hbl : nb.val ≤ base.val.length)
    (hbase : ∀ t (ht : t < base.val.length), (base.val[t]'ht).val < T) (ss : List Std.U32)
    (hne : ss ≠ []) :
    ∀ (ts : List ssa.BlockId) (sl : alloc.vec.Vec Std.U32),
      sl.val.length + (ts.map (termCost nb.val)).sum < 2 ^ 32 → EdgeLists T ss sl.val →
      ∃ sl', termRun nb base sl ts = ok sl' ∧ EdgeLists T ss sl'.val ∧
        sl'.val.length = sl.val.length + (ts.map (termCost nb.val)).sum := by
  have uumax : 4294967295 ≤ Usize.max := by scalar_tac
  intro ts
  induction ts with
  | nil => intro sl _ hE; exact ⟨sl, rfl, hE, by simp⟩
  | cons t rest ih =>
    intro sl hsl hE
    simp only [List.map_cons, List.sum_cons] at hsl
    by_cases htn : t.val < nb.val
    · have hc : (UScalar.cast .Usize t : Std.Usize) < nb := by
        simp only [UScalar.lt_equiv, cast_usize]; exact htn
      have hti : (UScalar.cast .Usize t : Std.Usize).val < base.val.length := by
        rw [cast_usize]; omega
      obtain ⟨sl2, hp, hpv⟩ := push_some sl (base.val[(UScalar.cast .Usize t : Std.Usize).val]'hti)
        (by simp [termCost, htn] at hsl; omega)
      obtain ⟨sl', hrun, hE', hl⟩ := ih sl2 (by rw [hpv]; simp [termCost, htn] at hsl ⊢; omega)
        (by rw [hpv]; exact edgeLists_push_sl _ hE hne (hbase _ _))
      refine ⟨sl', ?_, hE', ?_⟩
      · simp only [termRun, termStep, lift, bind_ok, hc, ↓reduceIte, vec_index_ok base _ hti, hp,
          hrun]
      · rw [hl, hpv]; simp [termCost, htn]; omega
    · have hc : ¬ (UScalar.cast .Usize t : Std.Usize) < nb := by
        simp only [UScalar.lt_equiv, cast_usize]; exact htn
      obtain ⟨sl', hrun, hE', hl⟩ := ih sl (by simp [termCost, htn] at hsl; omega) hE
      refine ⟨sl', ?_, hE', ?_⟩
      · simp only [termRun, termStep, lift, bind_ok, hc, ↓reduceIte, hrun]
      · rw [hl]; simp [termCost, htn]

theorem segBase_mono {blocks : List ssa.SsaBlock} {b1 b2 : Nat} (h : b1 ≤ b2) :
    segBase blocks b1 ≤ segBase blocks b2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    by_cases hm : m < blocks.length
    · rw [segBase_succ hm]; omega
    · have h1 : blocks.take (m + 1) = blocks := List.take_of_length_le (by omega)
      have h2 : blocks.take m = blocks := List.take_of_length_le (by omega)
      simp only [segBase, h1, h2] at ih ⊢; exact ih

/-- The edge loop runs to the end. -/
theorem loop2_ok (v : alloc.vec.Vec ssa.SsaBlock) (nb : Std.Usize) (base : alloc.vec.Vec Std.U32)
    (hnb : nb.val = v.val.length) (hbl : base.val.length = nb.val)
    (hbv : ∀ t (ht : t < base.val.length), (base.val[t]'ht).val = segBase v.val t)
    (hT : segBase v.val nb.val < 2 ^ 32)
    (hsmall : ∀ i (hi : i < v.val.length), (termTargets v.val[i].term).length ≤ Usize.max)
    (hcount : countPrefix v.val nb.val nb.val < 2 ^ 32) :
    ∀ (n : Nat) (b : Std.Usize) (ss sl : alloc.vec.Vec Std.U32), nb.val - b.val = n →
      b.val ≤ nb.val → ss.val.length = segBase v.val b.val →
      sl.val.length = countPrefix v.val nb.val b.val → EdgeLists (segBase v.val nb.val) ss.val sl.val →
      ∃ ss' sl', ssa.verify.build_segments_loop2 v nb base b ss sl = ok (ss', sl') ∧
        ss'.val.length = segBase v.val nb.val ∧ sl'.val.length = countPrefix v.val nb.val nb.val ∧
        EdgeLists (segBase v.val nb.val) ss'.val sl'.val := by
  have uumax : 4294967295 ≤ Usize.max := by scalar_tac
  have hbaseT : ∀ t (ht : t < base.val.length), (base.val[t]'ht).val < segBase v.val nb.val := by
    intro t ht
    rw [hbv]
    have h1 := segBase_succ (blocks := v.val) (b := t) (by omega)
    have h2 := segBase_mono (blocks := v.val) (show t + 1 ≤ nb.val by omega)
    unfold segCount at h1; omega
  intro n
  induction n with
  | zero =>
    intro b ss sl hn hble hss hsl hE
    have hend : b.val = nb.val := by omega
    have : ¬ b < nb := by simp only [UScalar.lt_equiv]; omega
    refine ⟨ss, sl, ?_, by rw [hss, hend], by rw [hsl, hend], hE⟩
    rw [loop2_unfold]
    simp [ssa.verify.build_segments_loop2.body, this]
  | succ n ih =>
    intro b ss sl hn hble hss hsl hE
    have hvmax := v.property
    have hlt : b.val < nb.val := by omega
    have hbv' : b.val < v.val.length := by omega
    have hc : b < nb := by simp only [UScalar.lt_equiv]; omega
    obtain ⟨b1, hb1, hb1v⟩ := add_usize_some b 1#usize (by simp; omega)
    have hb1v' : b1.val = b.val + 1 := by simpa using hb1v
    have hS := segBase_succ (blocks := v.val) hbv'
    have hSn := segBase_mono (blocks := v.val) (show b.val + 1 ≤ nb.val by omega)
    have hC := countPrefix_succ (blocks := v.val) (nb := nb.val) hbv'
    have hCn := countPrefix_mono (blocks := v.val) (nb := nb.val) (show b.val + 1 ≤ nb.val by omega)
    unfold segCount at hS
    unfold blockCount at hC
    -- the block start
    obtain ⟨ss1, hss1, hss1v⟩ := push_some ss (UScalar.cast .U32 (alloc.vec.Vec.len sl)) (by omega)
    have hE1 : EdgeLists (segBase v.val nb.val) ss1.val sl.val := by
      rw [hss1v]; exact edgeLists_push_ss _ hE (cast_len_u32 sl (by omega))
    -- the instruction edges
    obtain ⟨st, hst, hE2, hl1, hl2⟩ := edgeRun_ok nb base b (segBase v.val nb.val)
      (segBase v.val b.val) (by omega) (by omega) hbaseT (by omega) (hbv _ _)
      (v.val[b.val].instrs.val.filterMap edgeOf) ss1 sl 0#u32 (by simp; omega)
      (by omega) (by rw [hss1v]; simp; omega) (by rw [hss1v]; simp) hE1
    -- the terminator edges
    obtain ⟨ts, hts⟩ := term_succs_exists v.val[b.val].term (hsmall _ hbv')
    have hterm := loop2_term_eq nb base ts _ st.2.1 0#usize rfl (by simp)
    simp only [show (0#usize).val = 0 from rfl, List.drop_zero,
      term_succs_targets_of_ok hts] at hterm
    have hne : st.1.val ≠ [] := by
      intro e
      have h1 := hl2
      rw [e, hss1v] at h1
      simp at h1
    obtain ⟨sl2, hsl2, hE3, hl3⟩ := termRun_ok nb base (segBase v.val nb.val) (by omega) hbaseT
      st.1.val hne (termTargets v.val[b.val].term) st.2.1 (by omega) hE2
    obtain ⟨ss', sl', hrun, h1, h2, h3⟩ := ih b1 st.1 sl2 (by omega) (by omega)
      (by rw [hl2, hb1v', hS, hss1v]; simp; omega) (by rw [hl3, hl1, hb1v', hC]; omega) hE3
    refine ⟨ss', sl', ?_, h1, h2, h3⟩
    rw [loop2_unfold]
    simp only [ssa.verify.build_segments_loop2.body, hc, ↓reduceIte, vec_index_ok v b hbv', bind_ok,
      lift]
    simp only [alloc.vec.Vec.len] at hss1
    rw [hss1, bind_ok, loop2_inner_zero, hst, bind_ok, bind_ok]
    simp [hts, hterm, hsl2, hb1, hrun]

/-! ### Loops 3–5: counting sort of the edge targets -/

theorem vidx_mut_some {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      ok (v.val[i.val], alloc.vec.Vec.set v i) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  unfold alloc.vec.Vec.index_mut_usize
  have := vec_index_ok v i h
  rw [alloc.vec.Vec.index_slice_index] at this
  simp [this]

/-- Occurrences of target `u` (shifted by one, as loop 3 counts them). -/
def cntSucc (i : Nat) (l : List Std.U32) : Nat := l.countP (fun y => y.val + 1 = i)

def cntEq (t : Nat) (l : List Std.U32) : Nat := l.countP (fun y => y.val = t)

def cntLt (i : Nat) (l : List Std.U32) : Nat := l.countP (fun y => y.val < i)

theorem cntLt_succ (i : Nat) (l : List Std.U32) :
    cntLt (i + 1) l = cntLt i l + cntSucc (i + 1) l := by
  induction l with
  | nil => simp [cntLt, cntSucc]
  | cons y l ih =>
    simp only [cntLt, cntSucc, List.countP_cons] at ih ⊢
    split_ifs <;> simp_all <;> omega

theorem cntSucc_eq (t : Nat) (l : List Std.U32) : cntSucc (t + 1) l = cntEq t l := by
  unfold cntSucc cntEq
  congr 1

theorem cntLt_le (i : Nat) (l : List Std.U32) : cntLt i l ≤ l.length := List.countP_le_length

theorem loop3_unfold (slist pstart : alloc.vec.Vec Std.U32) (k : Std.Usize) :
    ssa.verify.build_segments_loop3 slist pstart k =
      (do
        let r ← ssa.verify.build_segments_loop3.body slist pstart k
        match r with
        | cont (a, c) => ssa.verify.build_segments_loop3 slist a c
        | done z => ok z) := by
  conv_lhs => unfold ssa.verify.build_segments_loop3; rw [loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨a, c⟩ | z <;> rfl

theorem take_succ_concat {l : List Std.U32} {k : Nat} (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl

theorem loop3_ok (slist : alloc.vec.Vec Std.U32) (N : Nat)
    (hv : ∀ y ∈ slist.val, y.val < N) (hlen : slist.val.length < 2 ^ 32) :
    ∀ (n : Nat) (p : alloc.vec.Vec Std.U32) (k : Std.Usize), slist.val.length - k.val = n →
      k.val ≤ slist.val.length → p.val.length = N + 1 →
      (∀ i (hi : i < p.val.length), (p.val[i]'hi).val = cntSucc i (slist.val.take k.val)) →
      ∃ p', ssa.verify.build_segments_loop3 slist p k = ok p' ∧ p'.val.length = N + 1 ∧
        ∀ i (hi : i < p'.val.length), (p'.val[i]'hi).val = cntSucc i slist.val := by
  have umax : U32.max = 4294967295 := by scalar_tac
  have hlenmax := slist.property
  intro n
  induction n with
  | zero =>
    intro p k hn hk hp hpv
    have hend : k.val = slist.val.length := by omega
    have : ¬ k < alloc.vec.Vec.len slist := by
      simp only [alloc.vec.Vec.len, UScalar.lt_equiv]; scalar_tac
    refine ⟨p, ?_, hp, fun i hi => by rw [hpv i hi, hend, List.take_length]⟩
    rw [loop3_unfold]
    simp [ssa.verify.build_segments_loop3.body, this]
  | succ n ih =>
    intro p k hn hk hp hpv
    have hlt : k.val < slist.val.length := by omega
    have hc : k < alloc.vec.Vec.len slist := by
      simp only [alloc.vec.Vec.len, UScalar.lt_equiv]; scalar_tac
    have hx := hv _ (List.getElem_mem hlt)
    have hpmax := p.property
    obtain ⟨i3, hi3, hi3v⟩ := add_usize_some (UScalar.cast .Usize (slist.val[k.val]'hlt)) 1#usize
      (by rw [cast_usize]; simp; omega)
    have hi3v' : i3.val = (slist.val[k.val]'hlt).val + 1 := by rw [hi3v, cast_usize]; simp
    have hi3p : i3.val < p.val.length := by omega
    have hcnt : (p.val[i3.val]'hi3p).val ≤ k.val := by
      rw [hpv]; unfold cntSucc
      exact le_trans List.countP_le_length (by simp)
    obtain ⟨i5, hi5, hi5v⟩ := add_u32_some (p.val[i3.val]'hi3p) 1#u32 (by simp; omega)
    obtain ⟨k1, hk1, hk1v⟩ := add_usize_some k 1#usize (by simp; omega)
    have hk1v' : k1.val = k.val + 1 := by simpa using hk1v
    obtain ⟨p', hrun, hp', hp'v⟩ := ih (p.set i3 i5) k1 (by omega) (by omega)
      (by simp [hp]) (by
        intro i hi
        rw [hk1v', take_succ_concat hlt]
        simp only [alloc.vec.Vec.set_val_eq] at hi ⊢
        by_cases e : i = i3.val
        · subst e
          rw [List.getElem_set_self, hi5v, hpv i3.val hi3p]
          simp only [cntSucc, List.countP_append, List.countP_singleton]
          simp [hi3v']
        · rw [List.getElem_set_ne (Ne.symm e), hpv i (by simpa using hi)]
          simp only [cntSucc, List.countP_append, List.countP_singleton]
          have : ¬ ((slist.val[k.val]'hlt).val + 1 = i) := by omega
          simp only [this, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero])
    refine ⟨p', ?_, hp', hp'v⟩
    rw [loop3_unfold]
    simp only [ssa.verify.build_segments_loop3.body, hc, ↓reduceIte, vec_index_ok slist k hlt,
      bind_ok, lift, hi3, vidx_mut_some p i3 hi3p]
    simp [hi5, hk1, hrun]

theorem loop4_unfold (n : Std.Usize) (pstart : alloc.vec.Vec Std.U32) (v : Std.Usize) :
    ssa.verify.build_segments_loop4 n pstart v =
      (do
        let r ← ssa.verify.build_segments_loop4.body n pstart v
        match r with
        | cont (a, c) => ssa.verify.build_segments_loop4 n a c
        | done z => ok z) := by
  conv_lhs => unfold ssa.verify.build_segments_loop4; rw [loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨a, c⟩ | z <;> rfl

theorem loop4_ok (sl : List Std.U32) (N : Std.Usize) (hlen : sl.length < 2 ^ 32) :
    ∀ (n : Nat) (p : alloc.vec.Vec Std.U32) (v : Std.Usize), N.val - v.val = n → v.val ≤ N.val →
      p.val.length = N.val + 1 →
      (∀ i (hi : i < p.val.length), (p.val[i]'hi).val = if i ≤ v.val then cntLt i sl else cntSucc i sl) →
      ∃ p', ssa.verify.build_segments_loop4 N p v = ok p' ∧ p'.val.length = N.val + 1 ∧
        ∀ i (hi : i < p'.val.length), (p'.val[i]'hi).val = cntLt i sl := by
  have umax : U32.max = 4294967295 := by scalar_tac
  intro n
  induction n with
  | zero =>
    intro p v hn hv hp hpv
    have hend : v.val = N.val := by omega
    have : ¬ v < N := by simp only [UScalar.lt_equiv]; omega
    refine ⟨p, ?_, hp, fun i hi => by rw [hpv i hi, if_pos (by omega)]⟩
    rw [loop4_unfold]
    simp [ssa.verify.build_segments_loop4.body, this]
  | succ n ih =>
    intro p v hn hv hp hpv
    have hlt : v.val < N.val := by omega
    have hc : v < N := by simp only [UScalar.lt_equiv]; omega
    have hpmax := p.property
    have hvp : v.val < p.val.length := by omega
    obtain ⟨v1, hv1, hv1v⟩ := add_usize_some v 1#usize (by simp; omega)
    have hv1v' : v1.val = v.val + 1 := by simpa using hv1v
    have hv1p : v1.val < p.val.length := by omega
    have e0 := hpv v.val hvp
    have e1 := hpv v1.val hv1p
    rw [if_pos (le_refl _)] at e0
    rw [if_neg (by omega)] at e1
    have hsum := cntLt_succ v.val sl
    have hle := cntLt_le (v.val + 1) sl
    obtain ⟨i3, hi3, hi3v⟩ := add_u32_some (p.val[v1.val]'hv1p) (p.val[v.val]'hvp)
      (by rw [e0, e1, hv1v']; omega)
    obtain ⟨p', hrun, hp', hp'v⟩ := ih (p.set v1 i3) v1 (by omega) (by omega) (by simp [hp]) (by
      intro i hi
      simp only [alloc.vec.Vec.set_val_eq] at hi ⊢
      by_cases e : i = v1.val
      · subst e
        rw [List.getElem_set_self, hi3v, e0, e1, if_pos (le_refl _), hv1v']
        omega
      · rw [List.getElem_set_ne (Ne.symm e), hpv i (by simpa using hi)]
        by_cases hiv : i ≤ v.val
        · rw [if_pos hiv, if_pos (by omega)]
        · rw [if_neg hiv, if_neg (by omega)])
    refine ⟨p', ?_, hp', hp'v⟩
    rw [loop4_unfold]
    simp only [ssa.verify.build_segments_loop4.body, hc, ↓reduceIte, vec_index_ok p v hvp,
      bind_ok, hv1, vidx_mut_some p v1 hv1p]
    simp [hi3, hrun]

theorem loop5_inner_unfold (sstart slist pstart : alloc.vec.Vec Std.U32) (v : Std.Usize)
    (fill plist : alloc.vec.Vec Std.U32) (e : Std.Usize) :
    ssa.verify.build_segments_loop5_loop0 sstart slist pstart v fill plist e =
      (do
        let r ← ssa.verify.build_segments_loop5_loop0.body sstart slist pstart v fill plist e
        match r with
        | cont (a, c, d) => ssa.verify.build_segments_loop5_loop0 sstart slist pstart v a c d
        | done z => ok z) := by
  conv_lhs => unfold ssa.verify.build_segments_loop5_loop0; rw [loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨a, c, d⟩ | z <;> rfl

theorem loop5_unfold (n : Std.Usize) (sstart slist pstart : alloc.vec.Vec Std.U32) (v : Std.Usize)
    (fill plist : alloc.vec.Vec Std.U32) :
    ssa.verify.build_segments_loop5 n sstart slist pstart v fill plist =
      (do
        let r ← ssa.verify.build_segments_loop5.body n sstart slist pstart v fill plist
        match r with
        | cont (a, c, d) => ssa.verify.build_segments_loop5 n sstart slist pstart a c d
        | done z => ok z) := by
  conv_lhs => unfold ssa.verify.build_segments_loop5; rw [loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨a, c, d⟩ | z <;> rfl

theorem cntEq_take_lt {l : List Std.U32} {e : Nat} (he : e < l.length) :
    cntEq (l[e]'he).val (l.take e) < cntEq (l[e]'he).val l := by
  have h1 : cntEq (l[e]'he).val (l.take (e + 1)) = cntEq (l[e]'he).val (l.take e) + 1 := by
    rw [take_succ_concat he]
    simp only [cntEq, List.countP_append, List.countP_singleton]
    simp
  have h2 : cntEq (l[e]'he).val (l.take (e + 1)) ≤ cntEq (l[e]'he).val l :=
    (List.take_sublist _ _).countP_le
  omega

theorem loop5_inner_ok (sstart slist pstart : alloc.vec.Vec Std.U32) (N : Nat) (v : Std.Usize)
    (hlen : slist.val.length < 2 ^ 32) (hv : ∀ y ∈ slist.val, y.val < N)
    (hps : pstart.val.length = N + 1)
    (hpv : ∀ i (hi : i < pstart.val.length), (pstart.val[i]'hi).val = cntLt i slist.val)
    (hvs : v.val + 1 < sstart.val.length)
    (hend : (sstart.val[v.val + 1]'hvs).val ≤ slist.val.length) :
    ∀ (n : Nat) (fill plist : alloc.vec.Vec Std.U32) (e : Std.Usize),
      (sstart.val[v.val + 1]'hvs).val - e.val = n → e.val ≤ (sstart.val[v.val + 1]'hvs).val →
      fill.val.length = N → plist.val.length = slist.val.length →
      (∀ t (ht : t < fill.val.length), (fill.val[t]'ht).val = cntEq t (slist.val.take e.val)) →
      ∃ fill' plist', ssa.verify.build_segments_loop5_loop0 sstart slist pstart v fill plist e =
          ok (fill', plist') ∧ fill'.val.length = N ∧ plist'.val.length = slist.val.length ∧
        ∀ t (ht : t < fill'.val.length),
          (fill'.val[t]'ht).val = cntEq t (slist.val.take (sstart.val[v.val + 1]'hvs).val) := by
  have umax : U32.max = 4294967295 := by scalar_tac
  have uumax : 4294967295 ≤ Usize.max := by scalar_tac
  obtain ⟨v1, hv1, hv1v⟩ := add_usize_some v 1#usize (by
    have := sstart.property; simp; omega)
  have hv1v' : v1.val = v.val + 1 := by simpa using hv1v
  have hv1s : v1.val < sstart.val.length := by omega
  have hsv1 : sstart.val[v1.val]'hv1s = sstart.val[v.val + 1]'hvs := by simp only [hv1v']
  intro n
  induction n with
  | zero =>
    intro fill plist e hn he hf hp hfv
    have hend' : e.val = (sstart.val[v.val + 1]'hvs).val := by omega
    have : ¬ e < (UScalar.cast .Usize (sstart.val[v1.val]'hv1s) : Std.Usize) := by
      simp only [UScalar.lt_equiv, cast_usize, hsv1]; omega
    refine ⟨fill, plist, ?_, hf, hp, fun t ht => by rw [hfv t ht, hend']⟩
    rw [loop5_inner_unfold]
    simp only [ssa.verify.build_segments_loop5_loop0.body, hv1, bind_ok,
      vec_index_ok sstart v1 hv1s, lift, this, ↓reduceIte]
  | succ n ih =>
    intro fill plist e hn he hf hp hfv
    have helt : e.val < (sstart.val[v.val + 1]'hvs).val := by omega
    have hel : e.val < slist.val.length := by omega
    have hc : e < (UScalar.cast .Usize (sstart.val[v1.val]'hv1s) : Std.Usize) := by
      simp only [UScalar.lt_equiv, cast_usize, hsv1]; omega
    set x := slist.val[e.val]'hel with hx
    have hxN : x.val < N := hv x (List.getElem_mem hel)
    have htp : (UScalar.cast .Usize x : Std.Usize).val < pstart.val.length := by
      rw [cast_usize]; omega
    have htf : (UScalar.cast .Usize x : Std.Usize).val < fill.val.length := by
      rw [cast_usize]; omega
    have hcx : (UScalar.cast .Usize x : Std.Usize).val = x.val := cast_usize x
    have hP := hpv _ htp
    have hF := hfv _ htf
    have hsplit := cntLt_succ (UScalar.cast .Usize x : Std.Usize).val slist.val
    rw [cntSucc_eq] at hsplit
    have hlt1 : cntEq (UScalar.cast .Usize x : Std.Usize).val (slist.val.take e.val) <
        cntEq (UScalar.cast .Usize x : Std.Usize).val slist.val := by
      rw [hcx, hx]; exact cntEq_take_lt hel
    have hle := cntLt_le ((UScalar.cast .Usize x : Std.Usize).val + 1) slist.val
    obtain ⟨i6, hi6, hi6v⟩ := add_u32_some (pstart.val[(UScalar.cast .Usize x : Std.Usize).val]'htp)
      (fill.val[(UScalar.cast .Usize x : Std.Usize).val]'htf) (by rw [hP, hF]; omega)
    have hi6l : (UScalar.cast .Usize i6 : Std.Usize).val < plist.val.length := by
      rw [cast_usize, hi6v, hP, hF, hp]; omega
    have hcl : cntEq (UScalar.cast .Usize x : Std.Usize).val slist.val ≤ slist.val.length :=
      List.countP_le_length
    have h1v : (1#u32 : Std.U32).val = 1 := by simp
    have htf' : x.val < fill.val.length := by rw [← hcx]; exact htf
    have hFx : (fill.val[x.val]'htf').val = cntEq (UScalar.cast .Usize x : Std.Usize).val
        (slist.val.take e.val) := by
      rw [← hF]; simp only [hcx]
    obtain ⟨i10, hi10, hi10v⟩ := add_u32_some (fill.val[x.val]'htf') 1#u32 (by
      rw [hFx, h1v]; omega)
    obtain ⟨e1, he1, he1v⟩ := add_usize_some e 1#usize (by simp; omega)
    have he1v' : e1.val = e.val + 1 := by simpa using he1v
    obtain ⟨fill', plist', hrun, hf', hp', hfv'⟩ := ih
      (fill.set (UScalar.cast .Usize x) i10)
      (plist.set (UScalar.cast .Usize i6) (UScalar.cast .U32 v)) e1 (by omega) (by omega)
      (by simp [hf]) (by simp [hp]) (by
        intro t ht
        rw [he1v', take_succ_concat hel, ← hx]
        simp only [alloc.vec.Vec.set_val_eq] at ht ⊢
        by_cases et : t = (UScalar.cast .Usize x : Std.Usize).val
        · subst et
          rw [List.getElem_set_self, hi10v, hFx]
          simp only [cntEq, List.countP_append, List.countP_singleton]
          simp [hcx]
        · rw [List.getElem_set_ne (Ne.symm et), hfv t (by simpa using ht)]
          rw [hcx] at et
          simp only [cntEq, List.countP_append, List.countP_singleton]
          have : ¬ (x.val = t) := fun h => et h.symm
          simp only [this, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero])
    refine ⟨fill', plist', ?_, hf', hp', hfv'⟩
    rw [loop5_inner_unfold]
    simp only [ssa.verify.build_segments_loop5_loop0.body, hv1, bind_ok,
      vec_index_ok sstart v1 hv1s, lift, hc, ↓reduceIte, vec_index_ok slist e hel, ← hx,
      vec_index_ok pstart _ htp, vec_index_ok fill _ htf, hi6, vidx_mut_some plist _ hi6l,
      vidx_mut_some fill _ htf]
    simp [hi10, he1, hrun]

theorem loop5_ok (sstart slist pstart : alloc.vec.Vec Std.U32) (N : Std.Usize)
    (hlen : slist.val.length < 2 ^ 32) (hv : ∀ y ∈ slist.val, y.val < N.val)
    (hps : pstart.val.length = N.val + 1)
    (hpv : ∀ i (hi : i < pstart.val.length), (pstart.val[i]'hi).val = cntLt i slist.val)
    (hss : sstart.val.length = N.val + 1)
    (hsorted : sstart.val.Pairwise (fun a b => a.val ≤ b.val))
    (hle : ∀ x ∈ sstart.val, x.val ≤ slist.val.length)
    (hzero : ∀ h : 0 < sstart.val.length, (sstart.val[0]'h).val = 0) :
    ∀ (n : Nat) (v : Std.Usize) (fill plist : alloc.vec.Vec Std.U32) (_hn : N.val - v.val = n)
      (_hvN : v.val ≤ N.val), fill.val.length = N.val → plist.val.length = slist.val.length →
      (∀ t (ht : t < fill.val.length),
        (fill.val[t]'ht).val = cntEq t (slist.val.take (sstart.val[v.val]'(by omega)).val)) →
      ∃ plist', ssa.verify.build_segments_loop5 N sstart slist pstart v fill plist = ok plist' := by
  intro n
  induction n with
  | zero =>
    intro v fill plist hn hvN _ _ _
    have : ¬ v < N := by simp only [UScalar.lt_equiv]; omega
    refine ⟨plist, ?_⟩
    rw [loop5_unfold]
    simp [ssa.verify.build_segments_loop5.body, this]
  | succ n ih =>
    intro v fill plist hn hvN hf hp hfv
    have hlt : v.val < N.val := by omega
    have hc : v < N := by simp only [UScalar.lt_equiv]; omega
    have hvs : v.val < sstart.val.length := by omega
    have hvs1 : v.val + 1 < sstart.val.length := by omega
    have hmono : (sstart.val[v.val]'hvs).val ≤ (sstart.val[v.val + 1]'hvs1).val :=
      List.pairwise_iff_getElem.mp hsorted _ _ hvs hvs1 (by omega)
    have hend := hle _ (List.getElem_mem hvs1)
    obtain ⟨fill', plist', hin, hf', hp', hfv'⟩ := loop5_inner_ok sstart slist pstart N.val v hlen hv
      hps hpv hvs1 hend _ fill plist (UScalar.cast .Usize (sstart.val[v.val]'hvs)) rfl
      (by rw [cast_usize]; exact hmono) hf hp (by rw [cast_usize]; exact hfv)
    obtain ⟨v1, hv1, hv1v⟩ := add_usize_some v 1#usize (by
      have := sstart.property; simp; omega)
    have hv1v' : v1.val = v.val + 1 := by simpa using hv1v
    obtain ⟨plist'', hrun⟩ := ih v1 fill' plist' (by omega) (by omega) hf' hp' (by
      intro t ht; rw [hfv' t ht]; simp only [hv1v'])
    refine ⟨plist'', ?_⟩
    rw [loop5_unfold]
    simp only [ssa.verify.build_segments_loop5.body, hc, ↓reduceIte, vec_index_ok sstart v hvs,
      bind_ok, lift, hin]
    simp [hv1, hrun]

/-! ### The whole run -/

theorem segBase_eq_blockBase (f : ssa.SsaFunction) : segBase f.blocks.val = blockBase f := by
  funext b
  unfold segBase blockBase
  congr 2
  funext blk
  unfold segCount blockSegCount
  rw [segOffset_length_eq]

/-- The edge list of a successful run has `slistCount` slots. -/
theorem build_segments_slist_count {f : ssa.SsaFunction} {G : ssa.verify.SegGraph}
    (run : ssa.verify.build_segments f = ok G) : G.slist.val.length = slistCount f.blocks.val := by
  unfold ssa.verify.build_segments at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨base1, ibase1, seg1, total⟩, hloop1, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨sstart1, slist⟩, hloop2, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  have := loop2_count f.blocks _ base1 (by simp) 0 0#usize _ _ sstart1 slist hloop2 (by simp)
    (by simp [countPrefix])
  simpa [slistCount] using this

/-- **`build_segments` succeeds** on a function within the row budget whose terminators'
target lists and edge list fit. -/
theorem build_segments_exists {f : ssa.SsaFunction} (rows : RowsFit f.blocks.val)
    (hnb1 : f.blocks.val.length + 1 ≤ Usize.max)
    (htot1 : blockBase f f.blocks.val.length + 1 ≤ Usize.max)
    (small : ∀ i (hi : i < f.blocks.val.length), (termTargets f.blocks.val[i].term).length ≤ Usize.max)
    (fits : slistCount f.blocks.val < 2 ^ 32) :
    ∃ G, ssa.verify.build_segments f = ok G := by
  have u32max : U32.max = 4294967295 := by scalar_tac
  have umax : 4294967295 ≤ Usize.max := by scalar_tac
  have hN := length_le_rows f.blocks.val
  have rowsN : (f.blocks.val.map fun blk => blk.instrs.val.length + 1).sum < 2 ^ 32 := rows
  have hP := prefix_le f.blocks.val f.blocks.val.length (le_refl _)
  have hR := rowsPrefix_le f.blocks.val f.blocks.val.length
  obtain ⟨i0, hi0, hi0v⟩ := add_usize_some (alloc.vec.Vec.len f.blocks) 1#usize (by simp; omega)
  obtain ⟨ninstr, hninstr⟩ := loop0_ok f.blocks (alloc.vec.Vec.len f.blocks) (by simp) rows _
    0#usize 0#usize rfl (by simp) (by simp [instrRows])
  obtain ⟨B, I, S, T, hB1, hBv, hTv, hSv, hIv⟩ := loop1_spec f.blocks (alloc.vec.Vec.len f.blocks)
    (by simp) rows _ (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len f.blocks))
    (alloc.vec.Vec.with_capacity Std.U32 i0) 0#usize (alloc.vec.Vec.with_capacity Std.U32 ninstr)
    0#u32 rfl (by simp) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
    (by simp [segBase]) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, instrRows])
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hBv hTv hSv hIv
  have hTlt : segBase f.blocks.val f.blocks.val.length < 2 ^ 32 := by omega
  have hBl : B.val.length = f.blocks.val.length := by
    have := congrArg List.length hBv; simpa using this
  have hBval : ∀ t (ht : t < B.val.length), (B.val[t]'ht).val = segBase f.blocks.val t := by
    intro t ht
    have := List.getElem_of_eq hBv (i := t) (by simpa using ht)
    simpa using this
  have htot : segBase f.blocks.val f.blocks.val.length = blockBase f f.blocks.val.length := by
    rw [segBase_eq_blockBase]
  obtain ⟨ibase2, hibase2, _⟩ := push_some I (UScalar.cast .U32 (alloc.vec.Vec.len S))
    (by rw [hIv]; omega)
  have hnT : (UScalar.cast .Usize T : Std.Usize).val = T.val := cast_usize T
  obtain ⟨i3, hi3, hi3v⟩ := add_usize_some (UScalar.cast .Usize T) 1#usize (by rw [hnT]; simp; omega)
  have hi3v' : i3.val = T.val + 1 := by rw [hi3v, hnT]; simp
  -- the edge loop
  obtain ⟨ss1, sl, hloop2, hss1, hsl, hE⟩ := loop2_ok f.blocks (alloc.vec.Vec.len f.blocks) B
    (by simp) (by simp [hBl]) hBval (by simpa using hTlt) small
    (by simpa [slistCount] using fits) _ 0#usize (alloc.vec.Vec.with_capacity Std.U32 i3)
    (alloc.vec.Vec.new Std.U32) rfl (by simp)
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, segBase])
    (by simp [alloc.vec.Vec.new, countPrefix])
    (by simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using
      edgeLists_nil (segBase f.blocks.val (alloc.vec.Vec.len f.blocks).val))
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hss1 hsl hE
  have hslLt : sl.val.length < 2 ^ 32 := by rw [hsl]; simpa [slistCount] using fits
  obtain ⟨ss2, hss2, hss2v⟩ := push_some ss1 (UScalar.cast .U32 (alloc.vec.Vec.len sl))
    (by rw [hss1]; omega)
  have hE2 : EdgeLists (segBase f.blocks.val f.blocks.val.length) ss2.val sl.val := by
    rw [hss2v]; exact edgeLists_push_ss _ hE (cast_len_u32 sl hslLt)
  have hTseg : T.val = segBase f.blocks.val f.blocks.val.length := hTv
  -- pstart
  have hres1 := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) i3 0#u32 rfl
  obtain ⟨pstart, hpstart, hpstartv⟩ := (spec_iff_ok _ _).1 hres1
  simp only [alloc.vec.Vec.new] at hpstartv
  have hpl : pstart.val.length = T.val + 1 := by rw [hpstartv]; simp [hi3v', List.resize]
  obtain ⟨pstart1, hloop3, hp1l, hp1v⟩ := loop3_ok sl T.val (by
      intro y hy; rw [hTseg]; exact hE2.2.2.2.2 y hy) hslLt _ pstart 0#usize rfl (by simp) hpl
    (by
      intro i hi
      have : (pstart.val[i]'hi) = 0#u32 := by simp [hpstartv, List.resize]
      rw [this]; simp [cntSucc])
  obtain ⟨pstart2, hloop4, hp2l, hp2v⟩ := loop4_ok sl (UScalar.cast .Usize T) hslLt _ pstart1 0#usize
    rfl (by simp) (by rw [hp1l, hnT]) (by
      intro i hi
      rw [hp1v i hi]
      split
      · rename_i h0
        have : i = 0 := by simpa using h0
        subst this
        simp [cntLt, cntSucc]
      · rfl)
  -- fill and plist
  have hres2 := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
    (UScalar.cast .Usize T) 0#u32 rfl
  obtain ⟨fill, hfill, hfillv⟩ := (spec_iff_ok _ _).1 hres2
  simp only [alloc.vec.Vec.new] at hfillv
  have hres3 := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
    (alloc.vec.Vec.len sl) 0#u32 rfl
  obtain ⟨plist, hplist, hplistv⟩ := (spec_iff_ok _ _).1 hres3
  simp only [alloc.vec.Vec.new] at hplistv
  obtain ⟨plist1, hloop5⟩ := loop5_ok ss2 sl pstart2 (UScalar.cast .Usize T) hslLt
    (by intro y hy; rw [hnT, hTseg]; exact hE2.2.2.2.2 y hy) (by rw [hp2l])
    (fun i hi => by rw [hp2v i hi]) (by rw [hss2v, hnT, hTseg]; simp [hss1])
    hE2.1 hE2.2.1 hE2.2.2.2.1 _ 0#usize fill plist rfl (by simp)
    (by rw [hfillv]; simp [List.resize, hnT]) (by rw [hplistv]; simp [List.resize])
    (by
      intro t ht
      have h0 := hE2.2.2.2.1 (by rw [hss2v]; simp)
      have : (fill.val[t]'ht) = 0#u32 := by simp [hfillv, List.resize]
      rw [this]
      simp only [show (0#usize).val = 0 from rfl] at h0 ⊢
      rw [h0]; simp [cntEq])
  refine ⟨⟨B, ibase2, S, ss2, sl, pstart2, plist1⟩, ?_⟩
  unfold ssa.verify.build_segments
  simp only [alloc.vec.Vec.len] at hibase2 hss2 hplist
  simp [lift, hi0, hninstr, hB1, hibase2, hi3, hloop2, hss2, hpstart, hloop3, hloop4, hfill,
    hplist, hloop5]

/-- The `usize` headroom a successful run had. -/
theorem build_segments_run_bounds {f : ssa.SsaFunction} {G : ssa.verify.SegGraph}
    (run : ssa.verify.build_segments f = ok G) (rows : RowsFit f.blocks.val) :
    f.blocks.val.length + 1 ≤ Usize.max ∧ blockBase f f.blocks.val.length + 1 ≤ Usize.max := by
  unfold ssa.verify.build_segments at run
  obtain ⟨i0, hi0, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ninstr, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨base1, ibase1, seg1, total⟩, hloop1, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i3, hi3, _⟩ := (bind_eq_ok _ _ _).mp run
  have h0 := add1_ok _ _ hi0
  have h3 := add1_ok _ _ hi3
  have b0 : i0.val ≤ Usize.max := by scalar_tac
  have b3 : i3.val ≤ Usize.max := by scalar_tac
  obtain ⟨B, I, S, T, hB1, _, hTv, _, _⟩ := loop1_spec f.blocks (alloc.vec.Vec.len f.blocks)
    (by simp) rows _ (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len f.blocks))
    (alloc.vec.Vec.with_capacity Std.U32 i0) 0#usize (alloc.vec.Vec.with_capacity Std.U32 ninstr)
    0#u32 rfl (by simp) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
    (by simp [segBase]) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, instrRows])
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
  rw [hloop1] at hB1
  obtain ⟨-, -, -, htT⟩ : base1 = B ∧ ibase1 = I ∧ seg1 = S ∧ total = T := by
    simpa using Result.ok_injective hB1
  subst htT
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hTv h0
  rw [cast_usize] at h3
  rw [← segBase_eq_blockBase]
  have h1v : (1#usize : Std.Usize).val = 1 := by simp
  constructor
  · omega
  · omega

/-- The edge list of a successful run fits in `u32`. -/
theorem build_segments_slist_lt {f : ssa.SsaFunction} {G : ssa.verify.SegGraph}
    (run : ssa.verify.build_segments f = ok G) : G.slist.val.length < 2 ^ 32 := by
  unfold ssa.verify.build_segments at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨base1, ibase1, seg1, total⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨sstart1, slist⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i6, hi6, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨pstart, hpstart, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨pstart1, hloop3, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨pstart2, hloop4, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  have hpstartEq := segE_resize_new_u32_ok i6 pstart hpstart
  have hi6Val := add1_ok _ _ hi6
  have hnVal : (UScalar.cast .Usize total : Std.Usize).val = total.val := cast_usize total
  obtain ⟨hps1Len, hps1Sum⟩ := segE_build_segments_loop3_sum slist pstart pstart1 total.val
    (by simp [hpstartEq, hi6Val, hnVal])
    (by rw [hpstartEq, segE_list_sum_map_replicate_zero])
    hloop3
  have hsumLt := segE_build_segments_loop4_sum (UScalar.cast .Usize total) pstart1 pstart2
    (by simpa [hnVal] using hps1Len) hloop4
  show slist.val.length < 2 ^ 32
  omega

end BeamcProofs.Opt.Preserve
