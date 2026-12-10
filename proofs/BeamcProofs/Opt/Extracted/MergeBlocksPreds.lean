import BeamcProofs.Opt.Extracted.MergeBlocks
/-
  Incoming-edge counts computed by `opt.rewrite.pred_counts`.

  The production table counts, for each block, the side exits and terminator
  arms that name it. A count of one therefore leaves exactly one source edge
  into the block. `merge_blocks` relies on this before splicing a successor
  into its predecessor.
-/

namespace BeamcProofs.Opt.Extracted.MergeBlocksPreds

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok)
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)

/-! ### 1. Source edges as lists of target indices -/

/-- The side-exit block of an instruction (`opt.ir.instr_side_exit`). -/
def sideExit : ssa.SsaInstr → Option ssa.BlockId
  | .UnboxI64 _ _ f | .IntDiv _ _ _ f | .IntRem _ _ _ f => some f
  | .Add _ _ _ o | .Sub _ _ _ o | .Mul _ _ _ o => o
  | .CallDirect _ _ _ e | .CallBif _ _ _ _ e | .CallApply _ _ _ _ e | .CallFun _ _ _ e => e
  | .RecvWait _ t => t
  | .Prim _ _ _ f => f
  | _ => none

theorem instr_side_exit_eq (ins : ssa.SsaInstr) : opt.ir.instr_side_exit ins = ok (sideExit ins) := by
  cases ins <;> rfl

/-- Targets of the side exits of a block's instructions. -/
def exitTargets (blk : ssa.SsaBlock) : List Nat :=
  blk.instrs.val.filterMap fun ins => (sideExit ins).map (·.val)

open Classical in
/-- Targets of a terminator's arms, as enumerated by `opt.ir.term_arms`. -/
noncomputable def armTargets (term : ssa.SsaTerm) : List Nat :=
  if h : ∃ arms, opt.ir.term_arms term (alloc.vec.Vec.new _) = ok arms then
    h.choose.val.map (·.2.val)
  else []

theorem armTargets_eq {term : ssa.SsaTerm} {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (run : opt.ir.term_arms term (alloc.vec.Vec.new _) = ok arms) :
    armTargets term = arms.val.map (·.2.val) := by
  have exists_ : ∃ arms, opt.ir.term_arms term (alloc.vec.Vec.new _) = ok arms := ⟨arms, run⟩
  unfold armTargets
  rw [dif_pos exists_]
  have chosen : exists_.choose = arms :=
    (Result.ok_injective (run.symm.trans exists_.choose_spec)).symm
  rw [chosen]

/-- Every source edge of a block, by target index. -/
noncomputable def blockTargets (blk : ssa.SsaBlock) : List Nat :=
  exitTargets blk ++ armTargets blk.term

/-! ### 2. The counting loops -/

private theorem u32_succ {a b : U32} (h : a + 1#u32 = ok b) : b.val = a.val + 1 := by
  have := UScalar.add_equiv a 1#u32
  rw [h] at this; simp at this; simpa using this.2.1

/-- Adding one at `t` adds one occurrence of `t` to every count. -/
private theorem bump {c : alloc.vec.Vec U32} {t : Usize} {old new : U32}
    {back : U32 → alloc.vec.Vec U32}
    (opened : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) c t = ok (old, back))
    (inc : old + 1#u32 = ok new) :
    (back new).val.length = c.val.length ∧
      ∀ s (hs : s < c.val.length) (hs' : s < (back new).val.length),
        ((back new).val[s]'hs').val = (c.val[s]'hs).val + (if s = t.val then 1 else 0) := by
  obtain ⟨inside, rfl, rfl⟩ := vidx_mut_ok _ _ _ _ opened
  have succ := u32_succ inc
  refine ⟨by simp, fun s hs hs' => ?_⟩
  simp only [alloc.vec.Vec.set_val_eq, List.getElem_set]
  by_cases same : s = t.val
  · subst same; simp [succ]
  · have different : t.val ≠ s := fun h => same h.symm
    simp [same, different]

/-- Counts agree with a list of hits on every in-range index. -/
private def Counts (nb : Nat) (c : alloc.vec.Vec U32) (base : Nat → Nat) (hits : List Nat) : Prop :=
  c.val.length = nb ∧ ∀ s (hs : s < c.val.length), s < nb → (c.val[s]'hs).val = base s + hits.count s

private theorem counts_step {nb : Nat} {c : alloc.vec.Vec U32} {base : Nat → Nat} {hits : List Nat}
    (held : Counts nb c base hits) {t : Usize} (inRange : t.val < nb) {old new : U32}
    {back : U32 → alloc.vec.Vec U32}
    (opened : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) c t = ok (old, back))
    (inc : old + 1#u32 = ok new) :
    Counts nb (back new) base (hits ++ [t.val]) := by
  obtain ⟨same, values⟩ := bump opened inc
  refine ⟨same.trans held.1, fun s hs below => ?_⟩
  have hs' : s < c.val.length := same ▸ hs
  rw [values s hs' hs, held.2 s hs' below, List.count_append, List.count_singleton]
  by_cases eq : s = t.val
  · subst eq; simp; omega
  · simp [eq, Ne.symm eq]

private theorem counts_skip {nb : Nat} {c : alloc.vec.Vec U32} {base : Nat → Nat} {hits : List Nat}
    (held : Counts nb c base hits) {t : Nat} (outside : ¬ t < nb) :
    Counts nb c base (hits ++ [t]) := by
  refine ⟨held.1, fun s hs below => ?_⟩
  rw [held.2 s hs below, List.count_append, List.count_singleton]
  have : s ≠ t := by omega
  simp [this, Ne.symm this]

private theorem instructions_loop {nb : Usize} {c out : alloc.vec.Vec U32} {blk : ssa.SsaBlock}
    {term : ssa.SsaTerm} {base : Nat → Nat} {hits : List Nat}
    (held : Counts nb.val c base hits)
    (run : opt.rewrite.pred_counts_loop0_loop0 nb c blk 0#usize = ok (out, term)) :
    term = blk.term ∧ Counts nb.val out base (hits ++ exitTargets blk) := by
  unfold opt.rewrite.pred_counts_loop0_loop0 at run
  refine loop_success _
    (fun (s : alloc.vec.Vec U32 × Usize) =>
      Counts nb.val s.1 base (hits ++ (blk.instrs.val.take s.2.val).filterMap
        fun ins => (sideExit ins).map (·.val)))
    (fun (r : alloc.vec.Vec U32 × ssa.SsaTerm) => r.2 = blk.term ∧
      Counts nb.val r.1 base (hits ++ exitTargets blk))
    ?_ ?_ _ _ (by simpa using held) run
  · rintro ⟨current, i⟩ next hinv hstep
    dsimp only at hinv
    simp only [opt.rewrite.pred_counts_loop0_loop0.body] at hstep
    change (if i < alloc.vec.Vec.len blk.instrs then _ else _) = _ at hstep
    split at hstep
    · rename_i inside
      rw [bind_eq_ok] at hstep; obtain ⟨ins, read, hstep⟩ := hstep
      obtain ⟨hi, rfl⟩ := vidx_ok _ _ _ read
      rw [instr_side_exit_eq, bind_ok] at hstep
      rw [bind_eq_ok] at hstep; obtain ⟨updated, update, hstep⟩ := hstep
      rw [bind_eq_ok] at hstep; obtain ⟨i', advance, hstep⟩ := hstep
      cases Result.ok_injective hstep
      have hi1 := add1_ok _ _ advance
      dsimp only
      rw [hi1, List.take_succ_eq_append_getElem hi, List.filterMap_append, ← List.append_assoc]
      cases exit : sideExit (blk.instrs.val[i.val]'hi) with
      | none =>
        rw [exit] at update
        cases Result.ok_injective update
        simpa [exit] using hinv
      | some t =>
        rw [exit] at update
        simp only [lift, bind_ok] at update
        split at update
        · rename_i below
          rw [bind_eq_ok] at update; obtain ⟨⟨old, back⟩, opened, update⟩ := update
          obtain ⟨new, inc, update⟩ := (bind_eq_ok _ _ _).mp update
          cases Result.ok_injective update
          have := counts_step hinv (t := UScalar.cast .Usize t) (by simpa using below) opened inc
          simpa [exit] using this
        · rename_i above
          cases Result.ok_injective update
          have := counts_skip hinv (t := t.val) (by simpa using above)
          simpa [exit] using this
    · simp at hstep
  · rintro ⟨current, i⟩ out hinv hdone
    dsimp only at hinv
    simp only [opt.rewrite.pred_counts_loop0_loop0.body] at hdone
    change (if i < alloc.vec.Vec.len blk.instrs then _ else _) = _ at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · rename_i past
      cases Result.ok_injective hdone
      have finished : blk.instrs.val.length ≤ i.val := by simpa using past
      refine ⟨rfl, ?_⟩
      simpa [exitTargets, List.take_of_length_le finished] using hinv

private theorem arms_loop {nb : Usize} {c out : alloc.vec.Vec U32}
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)} {base : Nat → Nat} {hits : List Nat}
    (held : Counts nb.val c base hits)
    (run : opt.rewrite.pred_counts_loop0_loop1 nb c arms 0#usize = ok out) :
    Counts nb.val out base (hits ++ arms.val.map (·.2.val)) := by
  unfold opt.rewrite.pred_counts_loop0_loop1 at run
  refine loop_success _
    (fun (s : alloc.vec.Vec U32 × Usize) =>
      Counts nb.val s.1 base (hits ++ (arms.val.take s.2.val).map (·.2.val)))
    (fun (r : alloc.vec.Vec U32) => Counts nb.val r base (hits ++ arms.val.map (·.2.val)))
    ?_ ?_ _ _ (by simpa using held) run
  · rintro ⟨current, k⟩ next hinv hstep
    dsimp only at hinv
    simp only [opt.rewrite.pred_counts_loop0_loop1.body] at hstep
    change (if k < alloc.vec.Vec.len arms then _ else _) = _ at hstep
    split at hstep
    · obtain ⟨⟨_, target⟩, read, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨hk, hread⟩ := vidx_ok _ _ _ read
      simp only [lift, bind_ok] at hstep
      obtain ⟨updated, update, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨k', advance, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      have hk1 := add1_ok _ _ advance
      dsimp only
      rw [hk1, List.take_succ_eq_append_getElem hk, List.map_append, ← List.append_assoc]
      have targetEq : (arms.val[k.val]'hk).2 = target := by rw [← hread]
      split at update
      · rename_i below
        rw [bind_eq_ok] at update; obtain ⟨⟨old, back⟩, opened, update⟩ := update
        obtain ⟨new, inc, update⟩ := (bind_eq_ok _ _ _).mp update
        cases Result.ok_injective update
        have := counts_step hinv (t := UScalar.cast .Usize target) (by simpa using below) opened inc
        simpa [targetEq] using this
      · rename_i above
        cases Result.ok_injective update
        have := counts_skip hinv (t := target.val) (by simpa using above)
        simpa [targetEq] using this
    · simp at hstep
  · rintro ⟨current, k⟩ out hinv hdone
    dsimp only at hinv
    simp only [opt.rewrite.pred_counts_loop0_loop1.body] at hdone
    change (if k < alloc.vec.Vec.len arms then _ else _) = _ at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · rename_i past
      cases Result.ok_injective hdone
      have finished : arms.val.length ≤ k.val := by simpa using past
      simpa [List.take_of_length_le finished] using hinv

private theorem empty_scratch {before after : alloc.vec.Vec (U32 × ssa.BlockId)}
    (run : alloc.vec.Vec.resize (BuiltinClone (U32 × ssa.BlockId)) before 0#usize
      (0#u32, 0#u32) = ok after) :
    after = alloc.vec.Vec.new _ := by
  have spec := alloc.vec.Vec.resize_spec (BuiltinClone (U32 × ssa.BlockId)) before
    0#usize (0#u32, 0#u32) rfl
  rw [run] at spec
  apply alloc.vec.Vec.ext
  simpa [List.resize] using ((WP.spec_ok after).mp spec)

/-- **Production incoming-edge counts.** Every entry of the table returned by
`opt.rewrite.pred_counts` counts the side exits and terminator arms that name
its block. -/
theorem pred_counts_hits {f : ssa.SsaFunction} {preds : alloc.vec.Vec U32}
    (run : opt.rewrite.pred_counts f = ok preds) :
    preds.val.length = f.blocks.val.length ∧
      ∀ b (hb : b < preds.val.length),
        (preds.val[b]'hb).val = (f.blocks.val.flatMap blockTargets).count b := by
  unfold opt.rewrite.pred_counts at run
  rw [bind_eq_ok] at run; obtain ⟨zeros, made, run⟩ := run
  have hzeros : zeros.val = List.replicate f.blocks.val.length 0#u32 := by
    have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (alloc.vec.Vec.len f.blocks) 0#u32 rfl
    rw [made] at spec
    simpa [List.resize] using ((WP.spec_ok zeros).mp spec)
  have start : Counts (alloc.vec.Vec.len f.blocks).val zeros (fun _ => 0) [] := by
    refine ⟨by simp [hzeros], fun s hs _ => ?_⟩
    simp [hzeros]
  unfold opt.rewrite.pred_counts_loop0 at run
  have final := loop_success _
    (fun (s : alloc.vec.Vec U32 × alloc.vec.Vec (U32 × ssa.BlockId) × Usize) =>
      Counts (alloc.vec.Vec.len f.blocks).val s.1 (fun _ => 0)
        ((f.blocks.val.take s.2.2.val).flatMap blockTargets))
    (fun (r : alloc.vec.Vec U32) =>
      Counts (alloc.vec.Vec.len f.blocks).val r (fun _ => 0) (f.blocks.val.flatMap blockTargets))
    ?_ ?_ _ _ (by simpa using start) run
  · refine ⟨by simpa using final.1, fun b hb => ?_⟩
    have := final.2 b hb (by simpa [final.1] using hb)
    simpa using this
  · rintro ⟨current, arms, x⟩ next hinv hstep
    dsimp only at hinv
    simp only [opt.rewrite.pred_counts_loop0.body] at hstep
    split at hstep
    · rename_i inside
      rw [bind_eq_ok] at hstep; obtain ⟨blk, read, hstep⟩ := hstep
      obtain ⟨hx, rfl⟩ := vidx_ok _ _ _ read
      rw [bind_eq_ok] at hstep; obtain ⟨⟨afterExits, term⟩, exits, hstep⟩ := hstep
      obtain ⟨scratch, cleared, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      rw [bind_eq_ok] at hstep; obtain ⟨listed, enumerated, hstep⟩ := hstep
      rw [bind_eq_ok] at hstep; obtain ⟨afterArms, counted, hstep⟩ := hstep
      rw [bind_eq_ok] at hstep; obtain ⟨x', advance, hstep⟩ := hstep
      cases Result.ok_injective hstep
      obtain ⟨rfl, exitCounts⟩ := instructions_loop hinv exits
      have armCounts := arms_loop exitCounts counted
      rw [empty_scratch cleared] at enumerated
      have hx1 := add1_ok _ _ advance
      dsimp only
      rw [hx1, List.take_succ_eq_append_getElem hx, List.flatMap_append, List.flatMap_singleton]
      simpa [blockTargets, armTargets_eq enumerated, List.append_assoc] using armCounts
    · simp at hstep
  · rintro ⟨current, arms, x⟩ out hinv hdone
    dsimp only at hinv
    simp only [opt.rewrite.pred_counts_loop0.body] at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · rename_i past
      cases Result.ok_injective hdone
      have finished : f.blocks.val.length ≤ x.val := by simpa using past
      simpa [List.take_of_length_le finished] using hinv

/-- A successful `opt.rewrite.pred_counts` enumerated the arms of every block's terminator. -/
theorem pred_counts_arms {f : ssa.SsaFunction} {preds : alloc.vec.Vec U32}
    (run : opt.rewrite.pred_counts f = ok preds) :
    ∀ blk ∈ f.blocks.val, ∃ arms, opt.ir.term_arms blk.term (alloc.vec.Vec.new _) = ok arms := by
  unfold opt.rewrite.pred_counts at run
  rw [bind_eq_ok] at run; obtain ⟨zeros, made, run⟩ := run
  have hzeros : zeros.val = List.replicate f.blocks.val.length 0#u32 := by
    have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (alloc.vec.Vec.len f.blocks) 0#u32 rfl
    rw [made] at spec
    simpa [List.resize] using ((WP.spec_ok zeros).mp spec)
  have start : Counts (alloc.vec.Vec.len f.blocks).val zeros (fun _ => 0) [] := by
    refine ⟨by simp [hzeros], fun s hs _ => ?_⟩
    simp [hzeros]
  unfold opt.rewrite.pred_counts_loop0 at run
  have final := loop_success _
    (fun (s : alloc.vec.Vec U32 × alloc.vec.Vec (U32 × ssa.BlockId) × Usize) =>
      Counts (alloc.vec.Vec.len f.blocks).val s.1 (fun _ => 0)
        ((f.blocks.val.take s.2.2.val).flatMap blockTargets) ∧
      ∀ blk ∈ f.blocks.val.take s.2.2.val,
        ∃ arms, opt.ir.term_arms blk.term (alloc.vec.Vec.new _) = ok arms)
    (fun (_ : alloc.vec.Vec U32) =>
      ∀ blk ∈ f.blocks.val, ∃ arms, opt.ir.term_arms blk.term (alloc.vec.Vec.new _) = ok arms)
    ?_ ?_ _ _ (by simpa using start) run
  · exact final
  · rintro ⟨current, arms, x⟩ next ⟨hinv, hok⟩ hstep
    dsimp only at hinv hok
    simp only [opt.rewrite.pred_counts_loop0.body] at hstep
    split at hstep
    · rw [bind_eq_ok] at hstep; obtain ⟨blk, read, hstep⟩ := hstep
      obtain ⟨hx, rfl⟩ := vidx_ok _ _ _ read
      rw [bind_eq_ok] at hstep; obtain ⟨⟨afterExits, term⟩, exits, hstep⟩ := hstep
      obtain ⟨scratch, cleared, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      rw [bind_eq_ok] at hstep; obtain ⟨listed, enumerated, hstep⟩ := hstep
      rw [bind_eq_ok] at hstep; obtain ⟨afterArms, counted, hstep⟩ := hstep
      rw [bind_eq_ok] at hstep; obtain ⟨x', advance, hstep⟩ := hstep
      cases Result.ok_injective hstep
      obtain ⟨rfl, exitCounts⟩ := instructions_loop hinv exits
      have armCounts := arms_loop exitCounts counted
      rw [empty_scratch cleared] at enumerated
      have hx1 := add1_ok _ _ advance
      dsimp only
      rw [hx1, List.take_succ_eq_append_getElem hx, List.flatMap_append, List.flatMap_singleton]
      refine ⟨by simpa [blockTargets, armTargets_eq enumerated, List.append_assoc] using armCounts,
        fun b hb => ?_⟩
      rcases List.mem_append.mp hb with old | new
      · exact hok b old
      · rw [List.mem_singleton] at new
        subst new
        exact ⟨listed, enumerated⟩
    · simp at hstep
  · rintro ⟨current, arms, x⟩ out ⟨_, hok⟩ hdone
    dsimp only at hok
    simp only [opt.rewrite.pred_counts_loop0.body] at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · rename_i past
      have finished : f.blocks.val.length ≤ x.val := by simpa using past
      simpa [List.take_of_length_le finished] using hok

/-! ### 3. A count of one is a unique incoming edge -/

private theorem count_split {blocks : List ssa.SsaBlock} {a b : Nat} {blkA : ssa.SsaBlock}
    (atA : blocks[a]? = some blkA) :
    (blocks.flatMap blockTargets).count b =
      ((blocks.take a).flatMap blockTargets).count b + (blockTargets blkA).count b +
        ((blocks.drop (a + 1)).flatMap blockTargets).count b := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp atA
  have split : blocks = blocks.take a ++ blocks[a] :: blocks.drop (a + 1) := by
    rw [← List.drop_eq_getElem_cons inside]; exact (List.take_append_drop a blocks).symm
  calc (blocks.flatMap blockTargets).count b
      = ((blocks.take a ++ blocks[a] :: blocks.drop (a + 1)).flatMap blockTargets).count b := by
        rw [← split]
    _ = _ := by simp only [List.flatMap_append, List.flatMap_cons, List.count_append, Nat.add_assoc]

/-- **Unique incoming edge.** When the production table records a single
incoming edge for `b` and block `a`'s terminator has an arm to `b`, no other
block, no side exit of `a`, and no other arm of `a` targets `b`. -/
theorem single_incoming {f : ssa.SsaFunction} {preds : alloc.vec.Vec U32}
    (run : opt.rewrite.pred_counts f = ok preds) {b : Nat} (hb : b < preds.val.length)
    (one : (preds.val[b]'hb).val = 1) {a : Nat} {blkA : ssa.SsaBlock}
    (atA : f.blocks.val[a]? = some blkA) (arm : b ∈ armTargets blkA.term) :
    (∀ x blk, f.blocks.val[x]? = some blk → x ≠ a → b ∉ blockTargets blk) ∧
      b ∉ exitTargets blkA ∧ (armTargets blkA.term).count b = 1 := by
  obtain ⟨_, hits⟩ := pred_counts_hits run
  have total := (hits b hb).symm.trans one
  rw [count_split atA] at total
  have here : 0 < (blockTargets blkA).count b :=
    List.count_pos_iff.mpr (List.mem_append_right _ arm)
  have before : ((f.blocks.val.take a).flatMap blockTargets).count b = 0 := by omega
  have after : ((f.blocks.val.drop (a + 1)).flatMap blockTargets).count b = 0 := by omega
  have mine : (blockTargets blkA).count b = 1 := by omega
  refine ⟨fun x blk atX different member => ?_, fun exit => ?_, ?_⟩
  · have inside := (List.getElem?_eq_some_iff.mp atX).1
    rcases Nat.lt_or_gt_of_ne different with smaller | larger
    · have inTake : blk ∈ f.blocks.val.take a := by
        rw [List.mem_iff_getElem?]
        exact ⟨x, by rw [List.getElem?_take, ite_eq_left smaller, atX]⟩
      exact (List.count_eq_zero.mp before) (List.mem_flatMap.mpr ⟨blk, inTake, member⟩)
    · have inDrop : blk ∈ f.blocks.val.drop (a + 1) := by
        rw [List.mem_iff_getElem?]
        exact ⟨x - (a + 1), by rw [List.getElem?_drop, Nat.add_sub_cancel' larger, atX]⟩
      exact (List.count_eq_zero.mp after) (List.mem_flatMap.mpr ⟨blk, inDrop, member⟩)
  · have armHere : 0 < (armTargets blkA.term).count b := List.count_pos_iff.mpr arm
    have exitHere : 0 < (exitTargets blkA).count b := List.count_pos_iff.mpr exit
    simp only [blockTargets, List.count_append] at mine
    omega
  · have exitNone : (exitTargets blkA).count b = 0 := by
      by_contra nonzero
      have armHere : 0 < (armTargets blkA.term).count b := List.count_pos_iff.mpr arm
      simp only [blockTargets, List.count_append] at mine
      omega
    simp only [blockTargets, List.count_append] at mine
    omega

/-- A `Jump` terminator has exactly its target as arm. -/
theorem armTargets_jump (target : ssa.BlockId) (args : alloc.vec.Vec ssa.ValId) :
    armTargets (.Jump target args) = [target.val] := by
  obtain ⟨pushed, pushRun, pushVal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
    (alloc.vec.Vec.push_spec (alloc.vec.Vec.new (U32 × ssa.BlockId)) (opt.ir.ARM_JUMP, target)
      (by simp [alloc.vec.Vec.new]; scalar_tac))
  have run : opt.ir.term_arms (.Jump target args) (alloc.vec.Vec.new _) = ok pushed := by
    simp only [opt.ir.term_arms]; exact pushRun
  rw [armTargets_eq run, pushVal]
  simp

/-- A `Branch` terminator has its two targets as arms. -/
theorem armTargets_branch (cond : ssa.ValId) (yes : ssa.BlockId) (ys : alloc.vec.Vec ssa.ValId)
    (no : ssa.BlockId) (ns : alloc.vec.Vec ssa.ValId) :
    armTargets (.Branch cond yes ys no ns) = [yes.val, no.val] := by
  obtain ⟨first, firstRun, firstVal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
    (alloc.vec.Vec.push_spec (alloc.vec.Vec.new (U32 × ssa.BlockId)) (opt.ir.ARM_THEN, yes)
      (by simp [alloc.vec.Vec.new]; scalar_tac))
  obtain ⟨second, secondRun, secondVal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
    (alloc.vec.Vec.push_spec first (opt.ir.ARM_ELSE, no) (by simp [firstVal]; scalar_tac))
  have run : opt.ir.term_arms (.Branch cond yes ys no ns) (alloc.vec.Vec.new _) = ok second := by
    simp only [opt.ir.term_arms, firstRun, bind_ok]; exact secondRun
  rw [armTargets_eq run, secondVal, firstVal]
  simp

/-! ### 4. The production merge plan -/

/-- **Merge call site.** For the production `merge_blocks` plan, every block
the scan may splice (one recorded incoming edge) whose source predecessor
ends in a `Jump` to it has no other incoming source edge. -/
theorem MergeBlocks.Output.unique_predecessor {input output : ssa.SsaFunction} {count : U32}
    (plan : MergeBlocks.Output input output count) {b : Nat} (hb : b < plan.preds.val.length)
    (one : (plan.preds.val[b]'hb).val = 1) {a : Nat} {blkA : ssa.SsaBlock}
    {target : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (atA : input.blocks.val[a]? = some blkA) (jump : blkA.term = .Jump target args)
    (named : target.val = b) :
    ∀ x blk, input.blocks.val[x]? = some blk → b ∈ blockTargets blk →
      x = a ∧ blk = blkA ∧ blk.instrs.val.all (fun ins => (sideExit ins).map (·.val) ≠ some b) := by
  have arm : b ∈ armTargets blkA.term := by
    rw [jump, armTargets_jump, named]; exact List.mem_singleton_self _
  obtain ⟨others, noExit, _⟩ := single_incoming plan.predCounts hb one atA arm
  intro x blk atX member
  by_cases same : x = a
  · subst same
    cases Option.some.inj (atX.symm.trans atA)
    refine ⟨rfl, rfl, ?_⟩
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro ins hins hexit
    exact noExit (List.mem_filterMap.mpr ⟨ins, hins, hexit⟩)
  · exact absurd member (others x blk atX same)

end BeamcProofs.Opt.Extracted.MergeBlocksPreds
