import BeamcProofs.Opt.Preserve.Skeleton
/-
  `ssa.verify.SegGraph.seg_of` succeeds on the graph built by `ssa.verify.build_segments`.

  `build_segments_sound` gives the value of `seg_of` when it succeeds; here we show that it
  does succeed for every instruction of every block (under `RowsFit`), by computing the exact
  contents of `ibase` (instruction-row prefix sums) and the length of `seg`. As a corollary we
  discharge the `segments` hypothesis of `collect_defs_complete`.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa

/-! ### Arithmetic facts -/

theorem so_instr_sum_le (blocks : List ssa.SsaBlock) :
    (blocks.map fun blk => blk.instrs.val.length).sum ≤
      (blocks.map fun blk => blk.instrs.val.length + 1).sum := by
  induction blocks with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; omega

theorem so_instr_sum_lt {blocks : List ssa.SsaBlock} (rows : RowsFit blocks) :
    (blocks.map fun blk => blk.instrs.val.length).sum < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (so_instr_sum_le blocks) rows

theorem so_edge_sum_le (l : List ssa.SsaInstr) : (l.map segEdgeCount).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have : segEdgeCount x ≤ 1 := by unfold segEdgeCount; split <;> omega
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem so_segOffset_full_le (l : List ssa.SsaInstr) : segOffset l l.length ≤ l.length := by
  simpa [segOffset] using so_edge_sum_le l

theorem so_blockBase_le_rowsPrefix (f : ssa.SsaFunction) :
    ∀ b, b ≤ f.blocks.val.length → blockBase f b ≤ rowsPrefix f.blocks.val b := by
  intro b
  induction b with
  | zero => intro _; simp [blockBase, rowsPrefix]
  | succ b ih =>
    intro hb
    have hbl : b < f.blocks.val.length := by omega
    rw [blockBase_succ hbl, rowsPrefix_succ hbl]
    have := ih (by omega)
    have := so_segOffset_full_le (f.blocks.val[b]'hbl).instrs.val
    unfold blockSegCount
    omega

theorem so_map_val_getElem {l : List Std.U32} {g : Nat → Nat} {n : Nat}
    (h : l.map (·.val) = (List.range n).map g) (j : Nat) (hj : j < n) :
    ∃ hl : j < l.length, (l[j]'hl).val = g j := by
  have hlen : l.length = n := by simpa using congrArg List.length h
  refine ⟨by omega, ?_⟩
  have hj' : j < (l.map (·.val)).length := by simp; omega
  have := List.getElem_of_eq h hj'
  simpa using this

theorem so_index_usize_ok {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (hi : i.val < v.val.length) : alloc.vec.Vec.index_usize v i = ok v.val[i.val] := by
  simp [alloc.vec.Vec.index_usize, List.getElem?_eq_getElem hi]

theorem so_index_usize_inv {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index_usize v i = ok x) : ∃ hi : i.val < v.val.length, x = v.val[i.val] :=
  vidx_ok _ _ _ (by simpa using h)

/-! ### The block-base loop, with the instruction-row table `ibase` -/

/-- `loop1_spec` strengthened with the exact contents of `ibase`. -/
theorem loop1_ibase_spec (v : alloc.vec.Vec ssa.SsaBlock) (nb : Std.Usize)
    (hnb : nb.val = v.val.length) (rows : RowsFit v.val) :
    ∀ (n : Nat) (base ibase : alloc.vec.Vec Std.U32) (b : Std.Usize)
      (seg : alloc.vec.Vec Std.U32) (total : Std.U32),
      nb.val - b.val = n → b.val ≤ nb.val →
      base.val.map (·.val) = (List.range b.val).map (segBase v.val) →
      total.val = segBase v.val b.val →
      seg.val.length = instrRows v.val b.val →
      ibase.val.map (·.val) = (List.range b.val).map (instrRows v.val) →
      ∃ B I S T, ssa.verify.build_segments_loop1 v nb base ibase b seg total = ok (B, I, S, T) ∧
        B.val.map (·.val) = (List.range nb.val).map (segBase v.val) ∧
        T.val = segBase v.val nb.val ∧ S.val.length = instrRows v.val nb.val ∧
        I.val.map (·.val) = (List.range nb.val).map (instrRows v.val) := by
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
    have hibLen : ibase.val.length = b.val := by simpa using congrArg List.length hibase
    obtain ⟨base1, hbase1, hbase1v⟩ := push_some base total (by
      have := congrArg List.length hbase; simp at this; omega)
    obtain ⟨ibase1, hibase1, hibase1v⟩ := push_some ibase
      (UScalar.cast .U32 (alloc.vec.Vec.len seg)) (by omega)
    have hcast : (UScalar.cast .U32 (alloc.vec.Vec.len seg)).val = instrRows v.val b.val := by
      have hlt32 : seg.val.length < 2 ^ 32 := by omega
      rw [← hseg]
      simpa [UScalar.size, UScalarTy.numBits] using Nat.mod_eq_of_lt hlt32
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
    obtain ⟨B, I, S, T, hrun, hB, hT, hS, hIv⟩ := ih base1 ibase1 b1 seg1 total1
      (by omega) (by omega)
      (by simp only [hbase1v, List.map_append, hbase, hb1v']; simp [List.range_succ, htotal])
      (by rw [htotal1v, hi2v', hsv', htotal, hb1v', hS, hC])
      (by rw [hseg1', hseg, hb1v', hI])
      (by simp only [hibase1v, List.map_append, hibase, hb1v']; simp [List.range_succ, hcast])
    refine ⟨B, I, S, T, ?_, hB, hT, hS, hIv⟩
    simp only [alloc.vec.Vec.len] at hibase1
    rw [loop1_unfold]
    simp only [ssa.verify.build_segments_loop1.body, hc, ↓reduceIte]
    simp [lift, hbase1, hibase1, hinner, hi2, htotal1, hb1, hrun]

/-! ### `seg_of` succeeds -/

theorem seg_of_ok {f : ssa.SsaFunction} {G : ssa.verify.SegGraph}
    (run : ssa.verify.build_segments f = ok G) (rows : RowsFit f.blocks.val) :
    ∀ (b i : Std.Usize) (hb : b.val < f.blocks.val.length),
      i.val < (f.blocks.val[b.val]'hb).instrs.val.length →
      ∃ s, ssa.verify.SegGraph.seg_of G b i = ok s ∧
        s.val = segOffset (f.blocks.val[b.val]'hb).instrs.val i.val := by
  have sound := build_segments_sound (so_instr_sum_lt rows) run
  have u32max : U32.max = 4294967295 := by scalar_tac
  have umax : U32.max ≤ Usize.max := by scalar_tac
  have rowsN : (f.blocks.val.map fun blk => blk.instrs.val.length + 1).sum < 2 ^ 32 := rows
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
  obtain ⟨B, I, S, T, hB1, -, -, hSv, hIv⟩ := loop1_ibase_spec f.blocks
    (alloc.vec.Vec.len f.blocks) (by simp) rows _
    (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len f.blocks))
    (alloc.vec.Vec.with_capacity Std.U32 i0) 0#usize (alloc.vec.Vec.with_capacity Std.U32 ninstr)
    0#u32 rfl (by simp) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
    (by simp [segBase]) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, instrRows])
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
  rw [hloop1] at hB1
  obtain ⟨-, hiI, hsS, -⟩ : base1 = B ∧ ibase1 = I ∧ seg1 = S ∧ total = T := by
    simpa using Result.ok_injective hB1
  subst hiI hsS
  have hpush := push_ok _ _ _ hpushIB2
  intro b i hb hi
  have hbn : b.val < (alloc.vec.Vec.len f.blocks).val := by simpa using hb
  obtain ⟨hbI, hIb⟩ := so_map_val_getElem hIv b.val hbn
  have hb2 : b.val < ibase2.val.length := by rw [hpush]; simp; omega
  have hx : ibase2.val[b.val]'hb2 = ibase1.val[b.val]'hbI := by
    simp [hpush, List.getElem_append_left hbI]
  -- arithmetic on instruction rows
  have hIs := instrRows_succ hb
  have hmono : instrOffset f (b.val + 1) ≤ instrOffset f f.blocks.val.length :=
    instrOffset_mono (by omega)
  have hP := prefix_le f.blocks.val f.blocks.val.length (le_refl _)
  have hR := rowsPrefix_le f.blocks.val f.blocks.val.length
  have hrowsEq : instrOffset f (b.val + 1) = instrRows f.blocks.val (b.val + 1) := rfl
  have hrowsN : instrOffset f f.blocks.val.length = instrRows f.blocks.val f.blocks.val.length := rfl
  have hSlen : seg1.val.length = instrRows f.blocks.val f.blocks.val.length := by simpa using hSv
  obtain ⟨idx, hidx, hidxv⟩ := add_usize_some (UScalar.cast .Usize (ibase2.val[b.val]'hb2)) i (by
    rw [cast_usize, hx, hIb]; omega)
  have hidxv' : idx.val = instrRows f.blocks.val b.val + i.val := by
    rw [hidxv, cast_usize, hx, hIb]
  have hidxLt : idx.val < seg1.val.length := by omega
  have hs : ssa.verify.SegGraph.seg_of
      { base := base1, ibase := ibase2, seg := seg1, sstart := sstart2, slist := slist,
        pstart := pstart2, plist := plist1 } b i = ok (seg1.val[idx.val]'hidxLt) := by
    unfold ssa.verify.SegGraph.seg_of
    simp [lift, so_index_usize_ok ibase2 b hb2, hidx, so_index_usize_ok seg1 idx hidxLt]
  exact ⟨_, hs, sound.seg_of_val b i hb hi _ hs⟩

/-- The `segments` hypothesis of `collect_defs_complete`, from a successful `build_segments`. -/
theorem collect_defs_segments {f : ssa.SsaFunction} {G : ssa.verify.SegGraph}
    (run : ssa.verify.build_segments f = ok G) (rows : RowsFit f.blocks.val) :
    ∀ (b : Std.Usize) (blk : ssa.SsaBlock),
      alloc.vec.Vec.index_usize f.blocks b = ok blk →
      ∃ base, alloc.vec.Vec.index_usize G.base b = ok base ∧
        ∀ (i : Std.Usize) (ins : ssa.SsaInstr), alloc.vec.Vec.index_usize blk.instrs i = ok ins →
          ∃ segment, ssa.verify.SegGraph.seg_of G b i = ok segment ∧
            base.val + segment.val ≤ U32.max ∧
            (∀ t, ssa.verify.instr_edge ins = ok (some t) → base.val + segment.val + 1 ≤ U32.max) := by
  have sound := build_segments_sound (so_instr_sum_lt rows) run
  have u32max : U32.max = 4294967295 := by scalar_tac
  have rowsN : (f.blocks.val.map fun blk => blk.instrs.val.length + 1).sum < 2 ^ 32 := rows
  intro b blk hblk
  obtain ⟨hb, rfl⟩ := so_index_usize_inv hblk
  have hbG : b.val < G.base.val.length := by rw [sound.base_len]; exact hb
  refine ⟨G.base.val[b.val]'hbG, so_index_usize_ok G.base b hbG, ?_⟩
  have hbase := sound.base_val b.val hb
  intro i ins hins
  obtain ⟨hi, -⟩ := so_index_usize_inv hins
  obtain ⟨s, hs, hsv⟩ := seg_of_ok run rows b i hb hi
  have hmono := segOffset_mono (instrs := (f.blocks.val[b.val]'hb).instrs.val) (le_of_lt hi)
  have hsucc := blockBase_succ hb
  have hle := so_blockBase_le_rowsPrefix f (b.val + 1) (by omega)
  have hR := rowsPrefix_le f.blocks.val (b.val + 1)
  unfold blockSegCount at hsucc
  have key : (G.base.val[b.val]'hbG).val + s.val + 1 ≤ U32.max := by
    rw [hbase, hsv]; omega
  exact ⟨s, hs, by omega, fun _ _ => key⟩

end BeamcProofs.Opt.Preserve
