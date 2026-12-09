import BeamcProofs.Ssa.VerifyBuildSegments
/-
  The verifier's segment graph depends only on the edge skeleton of a function.

  `ssa.verify.build_segments` reads, per block, the targets of the edge-carrying
  instructions (in order) and the terminator's targets. Two functions with the same
  number of blocks and the same skeleton get the same `base`, `sstart`, `slist`, `pstart`
  and `plist`; only `ibase` and `seg` (the instruction-to-segment table) differ.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa

theorem vec_index_ok {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  have hspec : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i
      ⦃ y => y = v.val[i.val] ⦄ := by
    step; exact ‹_›
  obtain ⟨y, hy, hyv⟩ := (spec_iff_ok _ _).1 hspec
  rw [hy, hyv]

/-! ### Mid-block edges of one block -/

/-- One mid-block edge of block `b`, recorded exactly as `build_segments` does. -/
def edgeStep (nb : Std.Usize) (base : alloc.vec.Vec Std.U32) (b : Std.Usize)
    (st : alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × Std.U32) (t : ssa.BlockId) :
    Result (alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × Std.U32) := do
  let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) base b
  let «from» ← i1 + st.2.2
  let i2 ← lift (UScalar.cast .Usize t)
  let slist2 ←
    if i2 < nb
    then
      do
      let i3 ← lift (UScalar.cast .Usize t)
      let i4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) base i3
      alloc.vec.Vec.push st.2.1 i4
    else ok st.2.1
  let i3 ← «from» + 1#u32
  let slist3 ← alloc.vec.Vec.push slist2 i3
  let s2 ← st.2.2 + 1#u32
  let i4 := alloc.vec.Vec.len slist3
  let i5 ← lift (UScalar.cast .U32 i4)
  let sstart2 ← alloc.vec.Vec.push st.1 i5
  ok (sstart2, slist3, s2)

def edgeRun (nb : Std.Usize) (base : alloc.vec.Vec Std.U32) (b : Std.Usize) :
    alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × Std.U32 → List ssa.BlockId →
      Result (alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × Std.U32)
  | st, [] => ok st
  | st, t :: ts => do
    let st' ← edgeStep nb base b st t
    edgeRun nb base b st' ts

theorem drop_filterMap_succ {instrs : List ssa.SsaInstr} {k : Nat} (hk : k < instrs.length) :
    (instrs.drop k).filterMap edgeOf =
      (edgeOf instrs[k]).toList ++ (instrs.drop (k + 1)).filterMap edgeOf := by
  rw [List.drop_eq_getElem_cons hk, List.filterMap_cons]
  cases edgeOf instrs[k] <;> simp

theorem loop2_inner_unfold (nb : Std.Usize) (base : alloc.vec.Vec Std.U32) (b : Std.Usize)
    (blk : ssa.SsaBlock) (sstart slist : alloc.vec.Vec Std.U32) (s : Std.U32) (k : Std.Usize) :
    ssa.verify.build_segments_loop2_loop0 nb base b sstart slist blk s k =
      (do
        let r ← ssa.verify.build_segments_loop2_loop0.body nb base b blk sstart slist s k
        match r with
        | cont (a, c, d, e) => ssa.verify.build_segments_loop2_loop0 nb base b a c blk d e
        | done z => ok z) := by
  conv_lhs => unfold ssa.verify.build_segments_loop2_loop0; rw [loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨a, c, d, e⟩ | z <;> rfl

/-- The inner loop of `build_segments` over the instructions of one block runs `edgeRun`
on the targets of its edge-carrying instructions. -/
theorem loop2_inner_eq (nb : Std.Usize) (base : alloc.vec.Vec Std.U32) (b : Std.Usize)
    (blk : ssa.SsaBlock) :
    ∀ (n : Nat) (sstart slist : alloc.vec.Vec Std.U32) (s : Std.U32) (k : Std.Usize),
      blk.instrs.val.length - k.val = n → k.val ≤ blk.instrs.val.length →
      ssa.verify.build_segments_loop2_loop0 nb base b sstart slist blk s k =
        (do
          let st ← edgeRun nb base b (sstart, slist, s)
            ((blk.instrs.val.drop k.val).filterMap edgeOf)
          ok (st.1, st.2.1, blk.term)) := by
  intro n
  induction n with
  | zero =>
    intro sstart slist s k hn hk
    have hend : k.val = blk.instrs.val.length := by omega
    unfold ssa.verify.build_segments_loop2_loop0
    rw [loop.eq_1]
    simp only [ssa.verify.build_segments_loop2_loop0.body, alloc.vec.Vec.len]
    have : ¬ k < blk.instrs.len := by
      simp only [alloc.vec.Vec.len, UScalar.lt_equiv]; scalar_tac
    simp [hend, edgeRun]
  | succ n ih =>
    intro sstart slist s k hn hk
    have hlt : k.val < blk.instrs.val.length := by omega
    obtain ⟨k1, hk1, hk1v⟩ : ∃ k1 : Std.Usize, k + 1#usize = ok k1 ∧ k1.val = k.val + 1 := by
      have : k + 1#usize ⦃ k1 => k1.val = k.val + 1 ⦄ := by step; scalar_tac
      obtain ⟨k1, h1, h2⟩ := (spec_iff_ok _ _).1 this
      exact ⟨k1, h1, h2⟩
    have ihk := fun sstart slist s => ih sstart slist s k1 (by omega) (by omega)
    simp only [hk1v] at ihk
    have hc : k < alloc.vec.Vec.len blk.instrs := by
      simp only [alloc.vec.Vec.len, UScalar.lt_equiv]; scalar_tac
    rw [loop2_inner_unfold, drop_filterMap_succ hlt]
    simp only [ssa.verify.build_segments_loop2_loop0.body, hc, ↓reduceIte,
      vec_index_ok blk.instrs k hlt, instr_edge_eq, bind_ok]
    cases e : edgeOf blk.instrs.val[k.val] with
    | none =>
      simp [hk1, ihk]
    | some t =>
      simp [hk1, ihk, edgeRun, edgeStep]

/-! ### Terminator targets of one block -/

/-- One terminator target, recorded exactly as `build_segments` does. -/
def termStep (nb : Std.Usize) (base : alloc.vec.Vec Std.U32) (slist : alloc.vec.Vec Std.U32)
    (bi : ssa.BlockId) : Result (alloc.vec.Vec Std.U32) := do
  let t ← lift (UScalar.cast .Usize bi)
  if t < nb
  then
    do
    let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) base t
    alloc.vec.Vec.push slist i1
  else ok slist

def termRun (nb : Std.Usize) (base : alloc.vec.Vec Std.U32) :
    alloc.vec.Vec Std.U32 → List ssa.BlockId → Result (alloc.vec.Vec Std.U32)
  | slist, [] => ok slist
  | slist, t :: ts => do
    let slist' ← termStep nb base slist t
    termRun nb base slist' ts

theorem loop2_term_unfold (nb : Std.Usize) (base : alloc.vec.Vec Std.U32)
    (slist : alloc.vec.Vec Std.U32) (k : Std.Usize) (ts : alloc.vec.Vec (ssa.BlockId × Std.Usize)) :
    ssa.verify.build_segments_loop2_loop1 nb base slist k ts =
      (do
        let r ← ssa.verify.build_segments_loop2_loop1.body nb base ts slist k
        match r with
        | cont (a, c) => ssa.verify.build_segments_loop2_loop1 nb base a c ts
        | done z => ok z) := by
  conv_lhs => unfold ssa.verify.build_segments_loop2_loop1; rw [loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨a, c⟩ | z <;> rfl

theorem loop2_term_eq (nb : Std.Usize) (base : alloc.vec.Vec Std.U32)
    (ts : alloc.vec.Vec (ssa.BlockId × Std.Usize)) :
    ∀ (n : Nat) (slist : alloc.vec.Vec Std.U32) (k : Std.Usize),
      ts.val.length - k.val = n → k.val ≤ ts.val.length →
      ssa.verify.build_segments_loop2_loop1 nb base slist k ts =
        termRun nb base slist ((ts.val.drop k.val).map Prod.fst) := by
  intro n
  induction n with
  | zero =>
    intro slist k hn hk
    have hend : k.val = ts.val.length := by omega
    rw [loop2_term_unfold]
    have : ¬ k < ts.len := by
      simp only [alloc.vec.Vec.len, UScalar.lt_equiv]; scalar_tac
    simp [ssa.verify.build_segments_loop2_loop1.body, this, hend, termRun]
  | succ n ih =>
    intro slist k hn hk
    have hlt : k.val < ts.val.length := by omega
    obtain ⟨k1, hk1, hk1v⟩ : ∃ k1 : Std.Usize, k + 1#usize = ok k1 ∧ k1.val = k.val + 1 := by
      have : k + 1#usize ⦃ k1 => k1.val = k.val + 1 ⦄ := by step; scalar_tac
      obtain ⟨k1, h1, h2⟩ := (spec_iff_ok _ _).1 this
      exact ⟨k1, h1, h2⟩
    have ihk := fun slist => ih slist k1 (by omega) (by omega)
    simp only [hk1v] at ihk
    have hc : k < alloc.vec.Vec.len ts := by
      simp only [alloc.vec.Vec.len, UScalar.lt_equiv]; scalar_tac
    rw [loop2_term_unfold, List.drop_eq_getElem_cons hlt, List.map_cons]
    simp only [ssa.verify.build_segments_loop2_loop1.body, hc, ↓reduceIte, vec_index_ok ts k hlt]
    generalize ts.val[k.val] = p
    obtain ⟨bi, m⟩ := p
    simp [hk1, ihk, termRun, termStep]

/-! ### `term_succs` -/

theorem term_succs_loop_unfold (cases : alloc.vec.Vec ssa.SwitchCase)
    (out : alloc.vec.Vec (ssa.BlockId × Std.Usize)) (k : Std.Usize) :
    ssa.verify.term_succs_loop cases out k =
      (do
        let r ← ssa.verify.term_succs_loop.body cases out k
        match r with
        | cont (a, c) => ssa.verify.term_succs_loop cases a c
        | done z => ok z) := by
  conv_lhs => unfold ssa.verify.term_succs_loop; rw [loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨a, c⟩ | z <;> rfl

theorem push_some {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Usize.max) :
    ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] :=
  (spec_iff_ok _ _).1 (alloc.vec.Vec.push_spec v x h)

theorem term_succs_loop_spec (cases : alloc.vec.Vec ssa.SwitchCase) :
    ∀ (n : Nat) (out : alloc.vec.Vec (ssa.BlockId × Std.Usize)) (k : Std.Usize),
      cases.val.length - k.val = n → k.val ≤ cases.val.length →
      out.val.length + n < Usize.max →
      ∃ r, ssa.verify.term_succs_loop cases out k = ok r ∧
        r.val = out.val ++ (cases.val.drop k.val).map succOfCase := by
  intro n
  induction n with
  | zero =>
    intro out k hn hk _
    have hend : k.val = cases.val.length := by omega
    rw [term_succs_loop_unfold]
    have : ¬ k < cases.len := by
      simp only [alloc.vec.Vec.len, UScalar.lt_equiv]; scalar_tac
    exact ⟨out, by simp [ssa.verify.term_succs_loop.body, this], by simp [hend]⟩
  | succ n ih =>
    intro out k hn hk hlen
    have hlt : k.val < cases.val.length := by omega
    obtain ⟨k1, hk1, hk1v⟩ : ∃ k1 : Std.Usize, k + 1#usize = ok k1 ∧ k1.val = k.val + 1 := by
      have : k + 1#usize ⦃ k1 => k1.val = k.val + 1 ⦄ := by step; scalar_tac
      obtain ⟨k1, h1, h2⟩ := (spec_iff_ok _ _).1 this
      exact ⟨k1, h1, h2⟩
    have hc : k < alloc.vec.Vec.len cases := by
      simp only [alloc.vec.Vec.len, UScalar.lt_equiv]; scalar_tac
    obtain ⟨out1, hpush, hout1⟩ := push_some out
      (cases.val[k.val].target, alloc.vec.Vec.len cases.val[k.val].args) (by omega)
    obtain ⟨r, hr, hrv⟩ := ih out1 k1 (by omega) (by omega) (by simp [hout1]; omega)
    refine ⟨r, ?_, ?_⟩
    · rw [term_succs_loop_unfold]
      simp only [ssa.verify.term_succs_loop.body, hc, ↓reduceIte, vec_index_ok cases k hlt]
      simp only [bind_tc_ok, hk1]
      simp
      change (do
          let x ← out.push (cases.val[k.val].target, alloc.vec.Vec.len cases.val[k.val].args)
          ssa.verify.term_succs_loop cases x k1) = ok r
      rw [hpush]
      simp [hr]
    · rw [hrv, hout1, hk1v, List.drop_eq_getElem_cons hlt, List.map_cons, List.append_assoc]
      rfl

theorem term_succs_targets_of_ok {t : ssa.SsaTerm} {ts : alloc.vec.Vec (ssa.BlockId × Std.Usize)}
    (h : ssa.verify.term_succs t (alloc.vec.Vec.new _) = ok ts) :
    ts.val.map Prod.fst = termTargets t := by
  cases t with
  | Jump tg args =>
    simp only [ssa.verify.term_succs] at h
    simp [push_ok _ _ _ h, termTargets, alloc.vec.Vec.new]
  | Branch c a aa b ba =>
    simp only [ssa.verify.term_succs] at h
    rw [bind_eq_ok] at h; obtain ⟨o1, h1, h2⟩ := h
    simp [push_ok _ _ _ h2, push_ok _ _ _ h1, termTargets, alloc.vec.Vec.new]
  | Switch v ty cases d da =>
    simp only [ssa.verify.term_succs] at h
    rw [bind_eq_ok] at h; obtain ⟨o1, h1, h2⟩ := h
    simp [push_ok _ _ _ h2, term_succs_loop_eq _ _ _ h1, termTargets, alloc.vec.Vec.new,
      succOfCase, Function.comp_def]
  | _ =>
    simp only [ssa.verify.term_succs] at h
    rw [← Result.ok_injective h]
    simp [termTargets, alloc.vec.Vec.new]

theorem term_succs_exists (t : ssa.SsaTerm) (h : (termTargets t).length ≤ Usize.max) :
    ∃ ts, ssa.verify.term_succs t (alloc.vec.Vec.new _) = ok ts := by
  cases t with
  | Jump tg args =>
    obtain ⟨w, hw, _⟩ := push_some (alloc.vec.Vec.new (ssa.BlockId × Std.Usize))
      (tg, alloc.vec.Vec.len args) (by simp [alloc.vec.Vec.new]; scalar_tac)
    exact ⟨w, by simp only [ssa.verify.term_succs]; exact hw⟩
  | Branch c a aa b ba =>
    obtain ⟨w, hw, hwv⟩ := push_some (alloc.vec.Vec.new (ssa.BlockId × Std.Usize))
      (a, alloc.vec.Vec.len aa) (by simp [alloc.vec.Vec.new]; scalar_tac)
    obtain ⟨w2, hw2, _⟩ := push_some w (b, alloc.vec.Vec.len ba)
      (by simp [hwv, alloc.vec.Vec.new]; scalar_tac)
    exact ⟨w2, by simp [ssa.verify.term_succs, hw, hw2]⟩
  | Switch v ty cases d da =>
    simp only [termTargets, List.length_append, List.length_map, List.length_singleton] at h
    obtain ⟨r, hr, hrv⟩ := term_succs_loop_spec cases cases.val.length
      (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) (by simp [alloc.vec.Vec.new]; omega)
    obtain ⟨w, hw, _⟩ := push_some r (d, alloc.vec.Vec.len da) (by simp [hrv, alloc.vec.Vec.new]; omega)
    exact ⟨w, by simp [ssa.verify.term_succs, hr, hw]⟩
  | _ => exact ⟨_, by simp [ssa.verify.term_succs]; rfl⟩

/-! ### One block's edges: instructions, then terminator -/

theorem loop2_inner_zero (nb : Std.Usize) (base : alloc.vec.Vec Std.U32) (b : Std.Usize)
    (blk : ssa.SsaBlock) (sstart slist : alloc.vec.Vec Std.U32) (s : Std.U32) :
    ssa.verify.build_segments_loop2_loop0 nb base b sstart slist blk s 0#usize =
      (do
        let st ← edgeRun nb base b (sstart, slist, s) (blk.instrs.val.filterMap edgeOf)
        ok (st.1, st.2.1, blk.term)) := by
  simpa using loop2_inner_eq nb base b blk _ sstart slist s 0#usize rfl (by simp)

theorem term_part_cont {β : Type} (nb : Std.Usize) (base slist : alloc.vec.Vec Std.U32)
    (t : ssa.SsaTerm) (small : (termTargets t).length ≤ Usize.max)
    (k : alloc.vec.Vec Std.U32 → Result β) :
    (do
      let ts ← ssa.verify.term_succs t (alloc.vec.Vec.new (ssa.BlockId × Std.Usize))
      let s2 ← ssa.verify.build_segments_loop2_loop1 nb base slist 0#usize ts
      k s2) =
      (do
        let s2 ← termRun nb base slist (termTargets t)
        k s2) := by
  obtain ⟨ts, hts⟩ := term_succs_exists t small
  rw [hts, bind_tc_ok, loop2_term_eq nb base ts _ slist 0#usize rfl (by simp),
    show (0#usize).val = 0 from rfl, List.drop_zero, term_succs_targets_of_ok hts]
  rfl

theorem bind_congr' {α β : Type} (x : Result α) {f g : α → Result β} (h : ∀ a, f a = g a) :
    (x >>= f) = (x >>= g) := by
  rw [funext h]

/-- What `build_segments` reads of a block to record its edges. -/
def blockSkeleton (blk : ssa.SsaBlock) : List ssa.BlockId × List ssa.BlockId :=
  (blk.instrs.val.filterMap edgeOf, termTargets blk.term)

theorem loop2_unfold (v : alloc.vec.Vec ssa.SsaBlock) (nb : Std.Usize)
    (base : alloc.vec.Vec Std.U32) (b : Std.Usize) (sstart slist : alloc.vec.Vec Std.U32) :
    ssa.verify.build_segments_loop2 v nb base b sstart slist =
      (do
        let r ← ssa.verify.build_segments_loop2.body v nb base b sstart slist
        match r with
        | cont (a, c, d) => ssa.verify.build_segments_loop2 v nb base a c d
        | done z => ok z) := by
  conv_lhs => unfold ssa.verify.build_segments_loop2; rw [loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨a, c, d⟩ | z <;> rfl

/-- The edge loop gives the same `sstart` and `slist` on two block vectors with the same
skeleton. -/
theorem loop2_skeleton (nb : Std.Usize) (base : alloc.vec.Vec Std.U32)
    (v w : alloc.vec.Vec ssa.SsaBlock) (hlen : w.val.length = v.val.length)
    (hskel : ∀ i (hv : i < v.val.length) (hw : i < w.val.length),
      blockSkeleton w.val[i] = blockSkeleton v.val[i])
    (hsmall : ∀ i (hv : i < v.val.length), (termTargets v.val[i].term).length ≤ Usize.max)
    (hnb : nb.val ≤ v.val.length) :
    ∀ (n : Nat) (b : Std.Usize) (sstart slist : alloc.vec.Vec Std.U32),
      nb.val - b.val = n →
      ssa.verify.build_segments_loop2 w nb base b sstart slist =
        ssa.verify.build_segments_loop2 v nb base b sstart slist := by
  intro n
  induction n with
  | zero =>
    intro b sstart slist hn
    rw [loop2_unfold, loop2_unfold]
    have : ¬ b < nb := by simp only [UScalar.lt_equiv]; omega
    simp [ssa.verify.build_segments_loop2.body, this]
  | succ n ih =>
    intro b sstart slist hn
    have hlt : b.val < nb.val := by omega
    have hbv : b.val < v.val.length := by omega
    have hbw : b.val < w.val.length := by omega
    have hc : b < nb := by simp only [UScalar.lt_equiv]; omega
    obtain ⟨b1, hb1, hb1v⟩ : ∃ b1 : Std.Usize, b + 1#usize = ok b1 ∧ b1.val = b.val + 1 := by
      have : b + 1#usize ⦃ b1 => b1.val = b.val + 1 ⦄ := by step; scalar_tac
      obtain ⟨b1, h1, h2⟩ := (spec_iff_ok _ _).1 this
      exact ⟨b1, h1, h2⟩
    have ihb := fun sstart slist => ih b1 sstart slist (by omega)
    have hsk := hskel b.val hbv hbw
    simp only [blockSkeleton, Prod.mk.injEq] at hsk
    have hsw : (termTargets w.val[b.val].term).length ≤ Usize.max := by
      rw [hsk.2]; exact hsmall b.val hbv
    have hsv := hsmall b.val hbv
    have hiw := vec_index_ok w b hbw
    have hiv := vec_index_ok v b hbv
    generalize w.val[b.val] = bw at hiw hsk hsw
    generalize v.val[b.val] = bv at hiv hsk hsv
    obtain ⟨hskI, hskT⟩ := hsk
    rw [loop2_unfold, loop2_unfold]
    simp only [ssa.verify.build_segments_loop2.body, hc, ↓reduceIte, hiw, hiv]
    simp [loop2_inner_zero, hskI, hb1, ihb]
    refine bind_congr' _ (fun x => ?_)
    refine bind_congr' _ (fun y => ?_)
    refine bind_congr' _ (fun z => ?_)
    obtain ⟨tw, htw⟩ := term_succs_exists bw.term hsw
    obtain ⟨tv, htv⟩ := term_succs_exists bv.term hsv
    have ew := fun sl => loop2_term_eq nb base tw _ sl 0#usize rfl (by simp)
    have ev := fun sl => loop2_term_eq nb base tv _ sl 0#usize rfl (by simp)
    simp only [show (0#usize).val = 0 from rfl, List.drop_zero, term_succs_targets_of_ok htw,
      term_succs_targets_of_ok htv, hskT] at ew ev
    simp [htw, htv, ew, ev]


/-! ### Block bases: the per-block segment counts -/

theorem add_u32_some (x y : Std.U32) (h : x.val + y.val ≤ U32.max) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val := by
  have : (x + y) ⦃ z => z.val = x.val + y.val ⦄ := by step; scalar_tac
  exact (spec_iff_ok _ _).1 this

theorem add_usize_some (x y : Std.Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val := by
  have : (x + y) ⦃ z => z.val = x.val + y.val ⦄ := by step; scalar_tac
  exact (spec_iff_ok _ _).1 this

theorem edge_count_eq' (ins : ssa.SsaInstr) :
    ssa.verify.edge_count ins = ok (if (edgeOf ins).isSome then 1#u32 else 0#u32) := by
  unfold ssa.verify.edge_count
  rw [instr_edge_eq, bind_ok]
  cases edgeOf ins <;> rfl

theorem loop1_inner_unfold (v : alloc.vec.Vec ssa.SsaBlock) (b : Std.Usize)
    (seg : alloc.vec.Vec Std.U32) (s : Std.U32) (k : Std.Usize) :
    ssa.verify.build_segments_loop1_loop0 v b seg s k =
      (do
        let r ← ssa.verify.build_segments_loop1_loop0.body v b seg s k
        match r with
        | cont (a, c, d) => ssa.verify.build_segments_loop1_loop0 v b a c d
        | done z => ok z) := by
  conv_lhs => unfold ssa.verify.build_segments_loop1_loop0; rw [loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨a, c, d⟩ | z <;> rfl

/-- The segment-offset loop of one block computes the block's edge count. -/
theorem loop1_inner_spec (v : alloc.vec.Vec ssa.SsaBlock) (b : Std.Usize)
    (hb : b.val < v.val.length) :
    ∀ (n : Nat) (seg : alloc.vec.Vec Std.U32) (s : Std.U32) (k : Std.Usize),
      v.val[b.val].instrs.val.length - k.val = n → k.val ≤ v.val[b.val].instrs.val.length →
      seg.val.length + n < Usize.max →
      s.val + ((v.val[b.val].instrs.val.drop k.val).filterMap edgeOf).length ≤ U32.max →
      ∃ seg' s', ssa.verify.build_segments_loop1_loop0 v b seg s k = ok (seg', s') ∧
        s'.val = s.val + ((v.val[b.val].instrs.val.drop k.val).filterMap edgeOf).length ∧
        seg'.val.length = seg.val.length + n := by
  intro n
  induction n with
  | zero =>
    intro seg s k hn hk _ _
    have hend : k.val = v.val[b.val].instrs.val.length := by omega
    have : ¬ k.val < v.val[b.val].instrs.val.length := by omega
    refine ⟨seg, s, ?_, by simp [hend], by simp⟩
    rw [loop1_inner_unfold]
    simp [ssa.verify.build_segments_loop1_loop0.body, vec_index_ok v b hb, this]
  | succ n ih =>
    intro seg s k hn hk hseg hs
    have hlt : k.val < v.val[b.val].instrs.val.length := by omega
    have hc : k < alloc.vec.Vec.len v.val[b.val].instrs := by
      simp only [alloc.vec.Vec.len, UScalar.lt_equiv]; scalar_tac
    obtain ⟨k1, hk1, hk1v⟩ := add_usize_some k 1#usize (by
      have := v.val[b.val].instrs.property; scalar_tac)
    obtain ⟨seg1, hseg1, hseg1v⟩ := push_some seg s (by omega)
    rw [drop_filterMap_succ hlt] at hs
    have he : (if (edgeOf v.val[b.val].instrs.val[k.val]).isSome then 1#u32 else 0#u32).val =
        (edgeOf v.val[b.val].instrs.val[k.val]).toList.length := by
      cases edgeOf v.val[b.val].instrs.val[k.val] <;> simp
    obtain ⟨s1, hs1, hs1v⟩ := add_u32_some s
      (if (edgeOf v.val[b.val].instrs.val[k.val]).isSome then 1#u32 else 0#u32)
      (by rw [he]; simp at hs ⊢; omega)
    have hidx : alloc.vec.Vec.index_usize v.val[b.val].instrs k = ok v.val[b.val].instrs.val[k.val] := by
      rw [← alloc.vec.Vec.index_slice_index]; exact vec_index_ok _ k hlt
    obtain ⟨seg', s', hrun, hsv, hlen⟩ := ih seg1 s1 k1 (by simp at hk1v; omega)
      (by simp at hk1v; omega) (by simp [hseg1v]; omega)
      (by simp only [hk1v] at *; rw [hs1v, he]; simp at hs ⊢; omega)
    refine ⟨seg', s', ?_, ?_, ?_⟩
    · rw [loop1_inner_unfold]
      simp only [ssa.verify.build_segments_loop1_loop0.body, vec_index_ok v b hb, bind_tc_ok]
      try simp only [alloc.vec.Vec.len] at *
      simp [hlt, hseg1, hidx, edge_count_eq', hs1, hk1, hrun]
    · rw [hsv, hs1v, he, drop_filterMap_succ hlt, hk1v]; simp; omega
    · rw [hlen, hseg1v]; simp; omega

/-- The segment count of a block: its mid-block edges plus one. -/
def segCount (blk : ssa.SsaBlock) : Nat := (blk.instrs.val.filterMap edgeOf).length + 1

/-- The first segment node of block `b`. -/
def segBase (blocks : List ssa.SsaBlock) (b : Nat) : Nat := ((blocks.take b).map segCount).sum

/-- The instruction rows of the first `b` blocks. -/
def instrRows (blocks : List ssa.SsaBlock) (b : Nat) : Nat :=
  ((blocks.take b).map fun blk => blk.instrs.val.length).sum

/-- Rows fit in `u32`. The extracted `ssa.verify.verify_code` does not check this; it is the
size bound of the driver's stage-boundary check (`check_size`, #893), carried next to
`VerifiedFacts` until that check is extracted. -/
def RowsFit (blocks : List ssa.SsaBlock) : Prop :=
  (blocks.map fun blk => blk.instrs.val.length + 1).sum < 2 ^ 32

theorem take_succ_sum {β : Type} (blocks : List β) (g : β → Nat) {b : Nat} (hb : b < blocks.length) :
    ((blocks.take (b + 1)).map g).sum = ((blocks.take b).map g).sum + g blocks[b] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hb, Option.toList_some, List.map_append,
    List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

def rowsPrefix (blocks : List ssa.SsaBlock) (b : Nat) : Nat :=
  ((blocks.take b).map fun blk => blk.instrs.val.length + 1).sum

theorem segBase_succ {blocks : List ssa.SsaBlock} {b : Nat} (hb : b < blocks.length) :
    segBase blocks (b + 1) = segBase blocks b + segCount blocks[b] :=
  take_succ_sum blocks segCount hb

theorem instrRows_succ {blocks : List ssa.SsaBlock} {b : Nat} (hb : b < blocks.length) :
    instrRows blocks (b + 1) = instrRows blocks b + blocks[b].instrs.val.length :=
  take_succ_sum blocks (fun blk => blk.instrs.val.length) hb

theorem rowsPrefix_succ {blocks : List ssa.SsaBlock} {b : Nat} (hb : b < blocks.length) :
    rowsPrefix blocks (b + 1) = rowsPrefix blocks b + (blocks[b].instrs.val.length + 1) :=
  take_succ_sum blocks (fun blk => blk.instrs.val.length + 1) hb

theorem segCount_le (blk : ssa.SsaBlock) : segCount blk ≤ blk.instrs.val.length + 1 := by
  unfold segCount; have := List.length_filterMap_le edgeOf blk.instrs.val; omega

theorem prefix_le (blocks : List ssa.SsaBlock) :
    ∀ b, b ≤ blocks.length → segBase blocks b ≤ rowsPrefix blocks b ∧
      instrRows blocks b + b ≤ rowsPrefix blocks b := by
  intro b
  induction b with
  | zero => intro _; simp [segBase, instrRows, rowsPrefix]
  | succ b ih =>
    intro hb
    rw [segBase_succ (by omega), instrRows_succ (by omega), rowsPrefix_succ (by omega)]
    have := ih (by omega); have := segCount_le blocks[b]; omega

theorem rowsPrefix_le (blocks : List ssa.SsaBlock) (b : Nat) :
    rowsPrefix blocks b ≤ (blocks.map fun blk => blk.instrs.val.length + 1).sum := by
  unfold rowsPrefix
  induction blocks generalizing b with
  | nil => simp
  | cons x xs ih =>
    cases b with
    | zero => simp
    | succ b => simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; have := ih b; omega

theorem length_le_rows (blocks : List ssa.SsaBlock) :
    blocks.length ≤ (blocks.map fun blk => blk.instrs.val.length + 1).sum := by
  induction blocks with
  | nil => simp
  | cons x xs ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem loop1_unfold (v : alloc.vec.Vec ssa.SsaBlock) (nb : Std.Usize)
    (base ibase : alloc.vec.Vec Std.U32) (b : Std.Usize) (seg : alloc.vec.Vec Std.U32)
    (total : Std.U32) :
    ssa.verify.build_segments_loop1 v nb base ibase b seg total =
      (do
        let r ← ssa.verify.build_segments_loop1.body v nb base ibase b seg total
        match r with
        | cont (a, c, d, e, g) => ssa.verify.build_segments_loop1 v nb a c d e g
        | done z => ok z) := by
  conv_lhs => unfold ssa.verify.build_segments_loop1; rw [loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨a, c, d, e, g⟩ | z <;> rfl

/-- The block-base loop computes `segBase` for every block, given `RowsFit`. -/
theorem loop1_spec (v : alloc.vec.Vec ssa.SsaBlock) (nb : Std.Usize)
    (hnb : nb.val = v.val.length) (rows : RowsFit v.val) :
    ∀ (n : Nat) (base ibase : alloc.vec.Vec Std.U32) (b : Std.Usize)
      (seg : alloc.vec.Vec Std.U32) (total : Std.U32),
      nb.val - b.val = n → b.val ≤ nb.val →
      base.val.map (·.val) = (List.range b.val).map (segBase v.val) →
      total.val = segBase v.val b.val →
      seg.val.length = instrRows v.val b.val → ibase.val.length = b.val →
      ∃ B I S T, ssa.verify.build_segments_loop1 v nb base ibase b seg total = ok (B, I, S, T) ∧
        B.val.map (·.val) = (List.range nb.val).map (segBase v.val) ∧
        T.val = segBase v.val nb.val ∧ S.val.length = instrRows v.val nb.val ∧
        I.val.length = nb.val := by
  have umax : U32.max ≤ Usize.max := by scalar_tac
  have u32max : U32.max = 4294967295 := by scalar_tac
  unfold RowsFit at rows
  intro n
  induction n with
  | zero =>
    intro base ibase b seg total hn hb hbase htotal hseg hibase
    have hend : b.val = nb.val := by omega
    have : ¬ b < nb := by simp only [UScalar.lt_equiv]; omega
    refine ⟨base, ibase, seg, total, ?_, by rw [hbase, hend], by rw [htotal, hend],
      by rw [hseg, hend], by rw [hibase, hend]⟩
    rw [loop1_unfold]
    simp [ssa.verify.build_segments_loop1.body, this]
  | succ n ih =>
    intro base ibase b seg total hn hb hbase htotal hseg hibase
    have hlt : b.val < nb.val := by omega
    have hbv : b.val < v.val.length := by omega
    have hc : b < nb := by simp only [UScalar.lt_equiv]; omega
    have hS := segBase_succ hbv
    have hI := instrRows_succ hbv
    have hP := prefix_le v.val (b.val + 1) (by omega)
    have hR := rowsPrefix_le v.val (b.val + 1)
    have hC : segCount v.val[b.val] = (v.val[b.val].instrs.val.filterMap edgeOf).length + 1 := rfl
    have hL := List.length_filterMap_le edgeOf v.val[b.val].instrs.val
    have hseg' : seg.val.length + v.val[b.val].instrs.val.length < Usize.max := by omega
    have hN := length_le_rows v.val
    obtain ⟨base1, hbase1, hbase1v⟩ := push_some base total (by
      have := congrArg List.length hbase; simp at this; omega)
    obtain ⟨ibase1, hibase1, hibase1v⟩ := push_some ibase
      (UScalar.cast .U32 (alloc.vec.Vec.len seg)) (by omega)
    obtain ⟨seg1, s, hinner, hsv, hseg1⟩ := loop1_inner_spec v b hbv _ seg 0#u32 0#usize rfl
      (by simp) (by simpa using hseg') (by simp; omega)
    simp only [show (0#usize).val = 0 from rfl, List.drop_zero, Nat.sub_zero] at hsv hseg1
    have hsv' : s.val = (v.val[b.val].instrs.val.filterMap edgeOf).length := by simpa using hsv
    obtain ⟨i2, hi2, hi2v⟩ := add_u32_some s 1#u32 (by
      simp only [hsv']; simp; omega)
    have hi2v' : i2.val = s.val + 1 := by simpa using hi2v
    obtain ⟨total1, htotal1, htotal1v⟩ := add_u32_some total i2 (by
      rw [htotal, hi2v', hsv']; omega)
    obtain ⟨b1, hb1, hb1v⟩ := add_usize_some b 1#usize (by simp; omega)
    have hb1v' : b1.val = b.val + 1 := by simpa using hb1v
    have hseg1' : seg1.val.length = seg.val.length + v.val[b.val].instrs.val.length := by
      simpa using hseg1
    obtain ⟨B, I, S, T, hrun, hB, hT, hS, hIl⟩ := ih base1 ibase1 b1 seg1 total1
      (by omega) (by omega)
      (by simp only [hbase1v, List.map_append, hbase, hb1v']; simp [List.range_succ, htotal])
      (by rw [htotal1v, hi2v', hsv', htotal, hb1v', hS, hC])
      (by rw [hseg1', hseg, hb1v', hI])
      (by simp [hibase1v, hibase, hb1v'])
    refine ⟨B, I, S, T, ?_, hB, hT, hS, hIl⟩
    simp only [alloc.vec.Vec.len] at hibase1
    rw [loop1_unfold]
    simp only [ssa.verify.build_segments_loop1.body, hc, ↓reduceIte]
    simp [lift, hbase1, hibase1, hinner, hi2, htotal1, hb1, hrun]

/-! ### Instruction count -/

theorem loop0_unfold (v : alloc.vec.Vec ssa.SsaBlock) (nb ninstr b : Std.Usize) :
    ssa.verify.build_segments_loop0 v nb ninstr b =
      (do
        let r ← ssa.verify.build_segments_loop0.body v nb ninstr b
        match r with
        | cont (a, c) => ssa.verify.build_segments_loop0 v nb a c
        | done z => ok z) := by
  conv_lhs => unfold ssa.verify.build_segments_loop0; rw [loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨a, c⟩ | z <;> rfl

theorem loop0_ok (v : alloc.vec.Vec ssa.SsaBlock) (nb : Std.Usize)
    (hnb : nb.val = v.val.length) (rows : RowsFit v.val) :
    ∀ (n : Nat) (ninstr b : Std.Usize), nb.val - b.val = n → b.val ≤ nb.val →
      ninstr.val = instrRows v.val b.val →
      ∃ r, ssa.verify.build_segments_loop0 v nb ninstr b = ok r := by
  have umax : U32.max ≤ Usize.max := by scalar_tac
  have u32max : U32.max = 4294967295 := by scalar_tac
  unfold RowsFit at rows
  intro n
  induction n with
  | zero =>
    intro ninstr b hn hb _
    have : ¬ b < nb := by simp only [UScalar.lt_equiv]; omega
    exact ⟨ninstr, by rw [loop0_unfold]; simp [ssa.verify.build_segments_loop0.body, this]⟩
  | succ n ih =>
    intro ninstr b hn hb hni
    have hbv : b.val < v.val.length := by omega
    have hc : b < nb := by simp only [UScalar.lt_equiv]; omega
    have hI := instrRows_succ hbv
    have hP := prefix_le v.val (b.val + 1) (by omega)
    have hR := rowsPrefix_le v.val (b.val + 1)
    obtain ⟨n1, hn1, hn1v⟩ := add_usize_some ninstr (alloc.vec.Vec.len v.val[b.val].instrs)
      (by simp; omega)
    obtain ⟨b1, hb1, hb1v⟩ := add_usize_some b 1#usize (by simp; omega)
    have hb1v' : b1.val = b.val + 1 := by simpa using hb1v
    obtain ⟨r, hr⟩ := ih n1 b1 (by omega) (by omega) (by rw [hn1v, hni, hb1v', hI]; simp)
    refine ⟨r, ?_⟩
    rw [loop0_unfold]
    simp only [alloc.vec.Vec.len] at hn1
    simp [ssa.verify.build_segments_loop0.body, hc, vec_index_ok v b hbv, hn1, hb1, hr]

/-! ### The whole segment graph -/

theorem u32_list_ext {l1 l2 : List Std.U32} (h : l1.map (·.val) = l2.map (·.val)) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp_all
  | cons x xs ih =>
    cases l2 with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [UScalar.eq_of_val_eq h.1, ih h.2]

theorem segBase_skeleton {v w : List ssa.SsaBlock} (hlen : w.length = v.length)
    (hskel : ∀ i (hv : i < v.length) (hw : i < w.length), blockSkeleton w[i] = blockSkeleton v[i]) :
    segBase w = segBase v := by
  funext b
  unfold segBase
  have : w.map segCount = v.map segCount := by
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp only [List.getElem_map]
    have := hskel i (by simpa using h2) (by simpa using h1)
    simp only [blockSkeleton, Prod.mk.injEq] at this
    simp [segCount, this.1]
  first
    | (simp only [List.map_take]; rw [this])
    | (simp only [← List.map_take]; rw [this])
    | simp [this]

/-- Two functions with the same skeleton get the same segment graph from the verifier,
up to the instruction-to-segment tables (`ibase`, `seg`). -/
theorem build_segments_skeleton {f f' : ssa.SsaFunction} {G : ssa.verify.SegGraph}
    (run : ssa.verify.build_segments f = ok G)
    (hlen : f'.blocks.val.length = f.blocks.val.length)
    (hskel : ∀ i (hv : i < f.blocks.val.length) (hw : i < f'.blocks.val.length),
      blockSkeleton f'.blocks.val[i] = blockSkeleton f.blocks.val[i])
    (rows : RowsFit f.blocks.val) (rows' : RowsFit f'.blocks.val)
    (small : ∀ i (hv : i < f.blocks.val.length), (termTargets f.blocks.val[i].term).length ≤ Usize.max) :
    ∃ G', ssa.verify.build_segments f' = ok G' ∧ G'.base = G.base ∧ G'.sstart = G.sstart ∧
      G'.slist = G.slist ∧ G'.pstart = G.pstart ∧ G'.plist = G.plist := by
  have hN := length_le_rows f.blocks.val
  have u32max : U32.max = 4294967295 := by scalar_tac
  have umax : U32.max ≤ Usize.max := by scalar_tac
  have rowsN : (f.blocks.val.map fun blk => blk.instrs.val.length + 1).sum < 2 ^ 32 := rows
  have hnbEq : alloc.vec.Vec.len f'.blocks = alloc.vec.Vec.len f.blocks :=
    UScalar.eq_of_val_eq (by simp [hlen])
  -- the run on `f`
  have run0 := run
  unfold ssa.verify.build_segments at run
  obtain ⟨i0, hi0, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ninstr, hninstr, run⟩ := (bind_eq_ok _ _ _).mp run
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
  obtain ⟨fill, hfill, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨plist, hplist, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨plist1, hloop5, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  -- block bases agree
  obtain ⟨B, I, S, T, hB1, hBv, hTv, _, _⟩ := loop1_spec f.blocks (alloc.vec.Vec.len f.blocks)
    (by simp) rows _ (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len f.blocks))
    (alloc.vec.Vec.with_capacity Std.U32 i0) 0#usize (alloc.vec.Vec.with_capacity Std.U32 ninstr)
    0#u32 rfl (by simp) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
    (by simp [segBase]) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, instrRows])
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
  rw [hloop1] at hB1
  obtain ⟨hbB, -, -, htT⟩ : base1 = B ∧ ibase1 = I ∧ seg1 = S ∧ total = T := by
    simpa using Result.ok_injective hB1
  rw [← hbB] at hBv
  rw [← htT] at hTv
  have hseg := segBase_skeleton (v := f.blocks.val) (w := f'.blocks.val) hlen
    (fun i hv hw => hskel i hv hw)
  obtain ⟨ninstr', hninstr'⟩ := loop0_ok f'.blocks (alloc.vec.Vec.len f'.blocks) (by simp) rows' _
    0#usize 0#usize rfl (by simp) (by simp [instrRows])
  obtain ⟨B', I', S', T', hB1', hBv', hTv', hSv', hIv'⟩ := loop1_spec f'.blocks
    (alloc.vec.Vec.len f'.blocks) (by simp) rows' _
    (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len f'.blocks))
    (alloc.vec.Vec.with_capacity Std.U32 i0) 0#usize (alloc.vec.Vec.with_capacity Std.U32 ninstr')
    0#u32 rfl (by simp) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
    (by simp [segBase]) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, instrRows])
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
  rw [hnbEq] at hninstr' hB1' hIv'
  rw [hnbEq, hseg] at hBv' hTv'
  have hBB : B' = base1 := by
    apply alloc.vec.Vec.ext; exact u32_list_ext (by rw [hBv', hBv])
  have hTT : T' = total := UScalar.eq_of_val_eq (by rw [hTv', hTv])
  rw [hBB, hTT] at hB1' 
  obtain ⟨ibase2', hpushIB2', _⟩ := push_some I' (UScalar.cast .U32 (alloc.vec.Vec.len S')) (by
    have h1 := add1_ok _ _ hi0
    have h2 : i0.val ≤ Usize.max := by scalar_tac
    rw [hIv']; simp at h1 ⊢; omega)
  have hloop2' : ssa.verify.build_segments_loop2 f'.blocks (alloc.vec.Vec.len f.blocks) base1
      0#usize (alloc.vec.Vec.with_capacity Std.U32 i3) (alloc.vec.Vec.new Std.U32) =
      ssa.verify.build_segments_loop2 f.blocks (alloc.vec.Vec.len f.blocks) base1 0#usize
      (alloc.vec.Vec.with_capacity Std.U32 i3) (alloc.vec.Vec.new Std.U32) :=
    loop2_skeleton _ base1 f.blocks f'.blocks hlen hskel small (by simp) _ 0#usize _ _ rfl
  refine ⟨ssa.verify.SegGraph.mk base1 ibase2' S' sstart2 slist pstart2 plist1, ?_,
    rfl, rfl, rfl, rfl, rfl⟩
  try simp only [alloc.vec.Vec.len] at hpushIB2' hpushSS2 hplist
  have hi63 : i6 = i3 := Result.ok_injective (hi6.symm.trans hi3)
  subst hi63
  unfold ssa.verify.build_segments
  rw [hnbEq]
  simp [lift, hi0, hninstr', hB1', hpushIB2', hi3, hloop2', hloop2, hpushSS2,
    hpstart, hloop3, hloop4, hfill, hplist, hloop5]

end BeamcProofs.Opt.Preserve
