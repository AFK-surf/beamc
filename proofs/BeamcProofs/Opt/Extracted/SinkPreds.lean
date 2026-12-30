import BeamcProofs.Opt.Extracted.MergeBlocksPreds
import BeamcProofs.Opt.Extracted.SinkMoves
/-
  Incoming-edge counts of the sink pass.

  `opt.sink.in_degrees` counts, for each block, the side exits and terminator
  arms that name it, as `opt.rewrite.pred_counts` does for `merge_blocks`.
  So a destination accepted by `only_pred_is` has exactly one incoming
  edge: the arm of its source block.
-/

namespace BeamcProofs.Opt.Extracted.SinkLayout

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok push_ok)
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open MergeBlocksPreds (sideExit instr_side_exit_eq exitTargets armTargets armTargets_eq blockTargets)

/-! The counting helpers of `MergeBlocksPreds`, for the sink pass's own table. -/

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


private theorem degree_instructions {c out : alloc.vec.Vec U32} {blk : ssa.SsaBlock}
    {term : ssa.SsaTerm} {base : Nat → Nat} {hits : List Nat}
    (held : Counts c.val.length c base hits)
    (run : opt.sink.in_degrees_loop0_loop0 c blk 0#usize = ok (out, term)) :
    term = blk.term ∧ Counts c.val.length out base (hits ++ exitTargets blk) := by
  unfold opt.sink.in_degrees_loop0_loop0 at run
  refine loop_success _
    (fun (s : alloc.vec.Vec U32 × Usize) =>
      Counts c.val.length s.1 base (hits ++ (blk.instrs.val.take s.2.val).filterMap
        fun ins => (sideExit ins).map (·.val)))
    (fun (r : alloc.vec.Vec U32 × ssa.SsaTerm) => r.2 = blk.term ∧
      Counts c.val.length r.1 base (hits ++ exitTargets blk))
    ?_ ?_ _ _ (by simpa using held) run
  · rintro ⟨current, i⟩ next hinv hstep
    dsimp only at hinv
    simp only [opt.sink.in_degrees_loop0_loop0.body] at hstep
    change (if i < alloc.vec.Vec.len blk.instrs then _ else _) = _ at hstep
    split at hstep
    · rw [bind_eq_ok] at hstep; obtain ⟨ins, read, hstep⟩ := hstep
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
          have below' : (UScalar.cast .Usize t).val < c.val.length := by
            have := hinv.1
            simp only [alloc.vec.Vec.len] at below
            rw [← this]
            simpa using below
          have := counts_step hinv (t := UScalar.cast .Usize t) below' opened inc
          simpa [exit] using this
        · rename_i above
          cases Result.ok_injective update
          have above' : ¬ t.val < c.val.length := by
            have := hinv.1
            simp only [alloc.vec.Vec.len] at above
            rw [← this]
            simpa using above
          have := counts_skip hinv (t := t.val) above'
          simpa [exit] using this
    · simp at hstep
  · rintro ⟨current, i⟩ out hinv hdone
    dsimp only at hinv
    simp only [opt.sink.in_degrees_loop0_loop0.body] at hdone
    change (if i < alloc.vec.Vec.len blk.instrs then _ else _) = _ at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · rename_i past
      cases Result.ok_injective hdone
      have finished : blk.instrs.val.length ≤ i.val := by simpa using past
      refine ⟨rfl, ?_⟩
      simpa [exitTargets, List.take_of_length_le finished] using hinv

private theorem degree_successors {c out : alloc.vec.Vec U32} {ts : alloc.vec.Vec ssa.BlockId}
    {base : Nat → Nat} {hits : List Nat} (held : Counts c.val.length c base hits)
    (run : opt.sink.in_degrees_loop0_loop1 c ts 0#usize = ok out) :
    Counts c.val.length out base (hits ++ ts.val.map (·.val)) := by
  unfold opt.sink.in_degrees_loop0_loop1 at run
  refine loop_success _
    (fun (s : alloc.vec.Vec U32 × Usize) =>
      Counts c.val.length s.1 base (hits ++ (ts.val.take s.2.val).map (·.val)))
    (fun (r : alloc.vec.Vec U32) => Counts c.val.length r base (hits ++ ts.val.map (·.val)))
    ?_ ?_ _ _ (by simpa using held) run
  · rintro ⟨current, k⟩ next hinv hstep
    dsimp only at hinv
    simp only [opt.sink.in_degrees_loop0_loop1.body] at hstep
    change (if k < alloc.vec.Vec.len ts then _ else _) = _ at hstep
    split at hstep
    · obtain ⟨target, read, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨hk, hread⟩ := vidx_ok _ _ _ read
      simp only [lift, bind_ok] at hstep
      obtain ⟨updated, update, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨k', advance, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      have hk1 := add1_ok _ _ advance
      dsimp only
      rw [hk1, List.take_succ_eq_append_getElem hk, List.map_append, ← List.append_assoc]
      have targetEq : ts.val[k.val]'hk = target := by rw [← hread]
      split at update
      · rename_i below
        rw [bind_eq_ok] at update; obtain ⟨⟨old, back⟩, opened, update⟩ := update
        obtain ⟨new, inc, update⟩ := (bind_eq_ok _ _ _).mp update
        cases Result.ok_injective update
        have below' : (UScalar.cast .Usize target).val < c.val.length := by
          have := hinv.1
          simp only [alloc.vec.Vec.len] at below
          rw [← this]
          simpa using below
        have := counts_step hinv (t := UScalar.cast .Usize target) below' opened inc
        simpa [targetEq] using this
      · rename_i above
        cases Result.ok_injective update
        have above' : ¬ target.val < c.val.length := by
          have := hinv.1
          simp only [alloc.vec.Vec.len] at above
          rw [← this]
          simpa using above
        have := counts_skip hinv (t := target.val) above'
        simpa [targetEq] using this
    · simp at hstep
  · rintro ⟨current, k⟩ out hinv hdone
    dsimp only at hinv
    simp only [opt.sink.in_degrees_loop0_loop1.body] at hdone
    change (if k < alloc.vec.Vec.len ts then _ else _) = _ at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · rename_i past
      cases Result.ok_injective hdone
      have finished : ts.val.length ≤ k.val := by simpa using past
      simpa [List.take_of_length_le finished] using hinv

theorem term_succs_targets {term : ssa.SsaTerm} {out : alloc.vec.Vec ssa.BlockId}
    (run : opt.ir.term_succs term (alloc.vec.Vec.new ssa.BlockId) = ok out) :
    out.val.map (·.val) = armTargets term := by
  unfold opt.ir.term_succs at run
  obtain ⟨arms, listed, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [armTargets_eq listed]
  unfold opt.ir.term_succs_loop at run
  have done := loop_success _
    (fun (s : alloc.vec.Vec ssa.BlockId × Usize) => s.1.val = (arms.val.take s.2.val).map (·.2))
    (fun (r : alloc.vec.Vec ssa.BlockId) => r.val = arms.val.map (·.2))
    ?_ ?_ _ _ (by simp [alloc.vec.Vec.new]) run
  · rw [done, List.map_map]
    rfl
  · rintro ⟨current, k⟩ next hinv hstep
    dsimp only at hinv
    simp only [opt.ir.term_succs_loop.body] at hstep
    split at hstep
    · obtain ⟨⟨_, target⟩, read, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨hk, hread⟩ := vidx_ok _ _ _ read
      obtain ⟨pushed, push, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨k', advance, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      dsimp only
      rw [push_ok _ _ _ push, hinv, add1_ok _ _ advance, List.take_succ_eq_append_getElem hk, List.map_append]
      simp [← hread]
    · simp at hstep
  · rintro ⟨current, k⟩ out hinv hdone
    dsimp only at hinv
    simp only [opt.ir.term_succs_loop.body] at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · rename_i past
      cases Result.ok_injective hdone
      have finished : arms.val.length ≤ k.val := by simpa using past
      simpa [List.take_of_length_le finished] using hinv

/-- **Production incoming-edge counts of the sink pass.** -/
theorem in_degrees_hits {f : ssa.SsaFunction} {indeg : alloc.vec.Vec U32}
    (run : opt.sink.in_degrees f = ok indeg) :
    indeg.val.length = f.blocks.val.length ∧
      ∀ b (hb : b < indeg.val.length),
        (indeg.val[b]'hb).val = (f.blocks.val.flatMap blockTargets).count b := by
  unfold opt.sink.in_degrees at run
  rw [bind_eq_ok] at run; obtain ⟨zeros, made, run⟩ := run
  have hzeros : zeros.val = List.replicate f.blocks.val.length 0#u32 := by
    have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (alloc.vec.Vec.len f.blocks) 0#u32 rfl
    rw [made] at spec
    simpa [List.resize] using ((WP.spec_ok zeros).mp spec)
  have start : Counts f.blocks.val.length zeros (fun _ => 0) [] := by
    refine ⟨by simp [hzeros], fun s hs _ => ?_⟩
    simp [hzeros]
  unfold opt.sink.in_degrees_loop0 at run
  have final := loop_success _
    (fun (s : alloc.vec.Vec U32 × Usize) =>
      Counts f.blocks.val.length s.1 (fun _ => 0) ((f.blocks.val.take s.2.val).flatMap blockTargets))
    (fun (r : alloc.vec.Vec U32) =>
      Counts f.blocks.val.length r (fun _ => 0) (f.blocks.val.flatMap blockTargets))
    ?_ ?_ _ _ (by simpa using start) run
  · refine ⟨final.1, fun b hb => ?_⟩
    have := final.2 b hb (by rw [← final.1]; exact hb)
    simpa using this
  · rintro ⟨current, x⟩ next hinv hstep
    dsimp only at hinv
    simp only [opt.sink.in_degrees_loop0.body] at hstep
    split at hstep
    · rename_i inside
      rw [bind_eq_ok] at hstep; obtain ⟨blk, read, hstep⟩ := hstep
      obtain ⟨hx, rfl⟩ := vidx_ok _ _ _ read
      rw [bind_eq_ok] at hstep; obtain ⟨⟨afterExits, term⟩, exits, hstep⟩ := hstep
      change Std.bind (opt.ir.term_succs term (alloc.vec.Vec.new ssa.BlockId)) _ = _ at hstep
      rw [bind_eq_ok] at hstep; obtain ⟨listed, enumerated, hstep⟩ := hstep
      rw [bind_eq_ok] at hstep; obtain ⟨afterArms, counted, hstep⟩ := hstep
      rw [bind_eq_ok] at hstep; obtain ⟨x', advance, hstep⟩ := hstep
      cases Result.ok_injective hstep
      have sized := hinv.1
      rw [← sized] at hinv
      obtain ⟨rfl, exitCounts⟩ := degree_instructions hinv exits
      have armCounts := degree_successors (c := afterExits) (by rw [exitCounts.1]; exact exitCounts) counted
      rw [exitCounts.1, sized] at armCounts
      have hx1 := add1_ok _ _ advance
      dsimp only
      rw [hx1, List.take_succ_eq_append_getElem hx, List.flatMap_append, List.flatMap_singleton]
      simpa [blockTargets, term_succs_targets enumerated, List.append_assoc] using armCounts
    · simp at hstep
  · rintro ⟨current, x⟩ out hinv hdone
    dsimp only at hinv
    simp only [opt.sink.in_degrees_loop0.body] at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · rename_i past
      cases Result.ok_injective hdone
      have finished : f.blocks.val.length ≤ x.val := by simpa using past
      simpa [List.take_of_length_le finished] using hinv

/-- **The destination of a move has one incoming edge.** A target accepted
by `only_pred_is` is named by no side exit and by no arm of any block other
than the source. -/
theorem only_pred_unique {f snapshot : ssa.SsaFunction} {indeg : alloc.vec.Vec U32}
    (degrees : opt.sink.in_degrees f = ok indeg) {source target : Usize}
    (accepted : opt.sink.only_pred_is snapshot indeg.deref source target = ok true)
    (sameTerm : (snapshot.blocks.val[source.val]?).map ssa.SsaBlock.term =
      (f.blocks.val[source.val]?).map ssa.SsaBlock.term) :
    target.val ≠ source.val ∧ target.val ≠ 0 ∧
      (∀ x blk, f.blocks.val[x]? = some blk → x ≠ source.val → target.val ∉ blockTargets blk) ∧
      ∃ blkS, f.blocks.val[source.val]? = some blkS ∧ target.val ∈ armTargets blkS.term ∧
        target.val ∉ exitTargets blkS := by
  obtain ⟨distinct, nonentry, one, blkSnap, succs, snapAt, listed, id, member, same⟩ :=
    Sink.only_pred_is_true accepted
  rw [snapAt] at sameTerm
  obtain ⟨blkS, sourceAt, termSame⟩ : ∃ blkS, f.blocks.val[source.val]? = some blkS ∧ blkSnap.term = blkS.term := by
    cases atS : f.blocks.val[source.val]? with
    | none => rw [atS] at sameTerm; cases sameTerm
    | some blkS => rw [atS] at sameTerm; exact ⟨blkS, rfl, Option.some.inj sameTerm⟩
  have arm : target.val ∈ armTargets blkS.term := by
    rw [← termSame, ← term_succs_targets listed]
    exact List.mem_map.mpr ⟨id, member, same⟩
  obtain ⟨_, hits⟩ := in_degrees_hits degrees
  rw [BeamcProofs.Ssa.deref_val] at one
  have hb := (List.getElem?_eq_some_iff.mp one).1
  have total : (f.blocks.val.flatMap blockTargets).count target.val = 1 := by
    rw [← hits target.val hb, (List.getElem?_eq_some_iff.mp one).2]
    rfl
  rw [count_split sourceAt] at total
  have here : 0 < (blockTargets blkS).count target.val :=
    List.count_pos_iff.mpr (List.mem_append_right _ arm)
  have before : ((f.blocks.val.take source.val).flatMap blockTargets).count target.val = 0 := by omega
  have after : ((f.blocks.val.drop (source.val + 1)).flatMap blockTargets).count target.val = 0 := by omega
  have mine : (blockTargets blkS).count target.val = 1 := by omega
  refine ⟨fun h => distinct (UScalar.eq_of_val_eq h), fun h => nonentry (UScalar.eq_of_val_eq (by simpa using h)),
    fun x blk atX different member => ?_, blkS, sourceAt, arm, fun exit => ?_⟩
  · rcases Nat.lt_or_gt_of_ne different with smaller | larger
    · have inTake : blk ∈ f.blocks.val.take source.val := by
        rw [List.mem_iff_getElem?]
        exact ⟨x, by rw [List.getElem?_take, ite_eq_left smaller, atX]⟩
      exact (List.count_eq_zero.mp before) (List.mem_flatMap.mpr ⟨blk, inTake, member⟩)
    · have inDrop : blk ∈ f.blocks.val.drop (source.val + 1) := by
        rw [List.mem_iff_getElem?]
        exact ⟨x - (source.val + 1), by rw [List.getElem?_drop, Nat.add_sub_cancel' larger, atX]⟩
      exact (List.count_eq_zero.mp after) (List.mem_flatMap.mpr ⟨blk, inDrop, member⟩)
  · have armHere : 0 < (armTargets blkS.term).count target.val := List.count_pos_iff.mpr arm
    have exitHere : 0 < (exitTargets blkS).count target.val := List.count_pos_iff.mpr exit
    simp only [blockTargets, List.count_append] at mine
    omega

end BeamcProofs.Opt.Extracted.SinkLayout
