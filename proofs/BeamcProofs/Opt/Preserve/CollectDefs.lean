import BeamcProofs.Opt.FullPassSound.Gvn.VerifierDefinitions
import BeamcProofs.Opt.Preserve.Skeleton
/-
  Completeness of the verifier's definition table pass `ssa.verify.collect_defs`.

  `Gvn.collect_defs_layout` shows that an accepted table has duplicate-free, in-range
  definitions. Conversely, when every block parameter and instruction destination is
  distinct and in range, and the segment-graph reads and `u32` node arithmetic of
  `def_block`/`def_instr` succeed, `collect_defs` accepts and records every definition.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound

/-! ### Table bookkeeping -/

/-- The value with index `j` has a real (non-sentinel) node in the table. -/
def CdRecorded (d : ssa.verify.Defs) (j : Nat) : Prop :=
  ∃ node, d.node.val[j]? = some node ∧ node ≠ ssa.verify.NONE

/-- `d'` is `d` with the values of `L` recorded and every other row unchanged. -/
structure CdStep (d d' : ssa.verify.Defs) (L : List ssa.ValId) : Prop where
  node_len : d'.node.val.length = d.node.val.length
  pos_len : d'.pos.val.length = d.pos.val.length
  added : ∀ v ∈ L, CdRecorded d' v.val
  kept : ∀ j, (∀ v ∈ L, v.val ≠ j) → d'.node.val[j]? = d.node.val[j]?

/-- The values of `L` are distinct and still free (`NONE`, in range) in `d`. -/
def CdFresh (d : ssa.verify.Defs) (L : List ssa.ValId) : Prop :=
  L.Nodup ∧ d.pos.val.length = d.node.val.length ∧
    ∀ v ∈ L, d.node.val[v.val]? = some ssa.verify.NONE

theorem CdStep.refl (d : ssa.verify.Defs) : CdStep d d [] :=
  ⟨rfl, rfl, by simp, fun _ _ => rfl⟩

theorem CdStep.trans {d m d' : ssa.verify.Defs} {L1 L2 : List ssa.ValId}
    (h1 : CdStep d m L1) (h2 : CdStep m d' L2) : CdStep d d' (L1 ++ L2) := by
  refine ⟨h2.node_len.trans h1.node_len, h2.pos_len.trans h1.pos_len, ?_, ?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · by_cases hn : ∀ w ∈ L2, w.val ≠ v.val
      · obtain ⟨n, hn1, hn2⟩ := h1.added v hv
        exact ⟨n, (h2.kept _ hn).trans hn1, hn2⟩
      · push Not at hn
        obtain ⟨w, hw, hwv⟩ := hn
        have := h2.added w hw
        rwa [hwv] at this
    · exact h2.added v hv
  · intro j hj
    rw [h2.kept j (fun v hv => hj v (List.mem_append_right _ hv)),
      h1.kept j (fun v hv => hj v (List.mem_append_left _ hv))]

theorem CdFresh.after {d m : ssa.verify.Defs} {L1 L2 : List ssa.ValId}
    (hf : CdFresh d (L1 ++ L2)) (hs : CdStep d m L1) : CdFresh m L2 := by
  obtain ⟨hnd, hpos, hfree⟩ := hf
  refine ⟨hnd.of_append_right, by rw [hs.pos_len, hs.node_len, hpos], ?_⟩
  intro v hv
  have hdisj := (List.nodup_append.mp hnd).2.2
  rw [hs.kept v.val ?_]
  · exact hfree v (List.mem_append_right _ hv)
  · intro w hw heq
    exact hdisj w hw v hv (UScalar.eq_of_val_eq heq)

theorem CdFresh.left {d : ssa.verify.Defs} {L1 L2 : List ssa.ValId}
    (hf : CdFresh d (L1 ++ L2)) : CdFresh d L1 :=
  ⟨hf.1.of_append_left, hf.2.1, fun v hv => hf.2.2 v (List.mem_append_left _ hv)⟩

/-! ### Small extracted-function facts -/

theorem cd_vec_index_mut_ok {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    ∃ back : α → alloc.vec.Vec α,
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val], back) ∧
      ∀ x, (back x).val = v.val.set i.val x := by
  have hspec : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ p =>
      p.1 = v.val[i.val] ∧ ∀ x, (p.2 x).val = v.val.set i.val x ⦄ := by
    step
    exact ⟨by assumption, fun x => by simp_all⟩
  obtain ⟨⟨y, back⟩, hy, hyv, hback⟩ := (spec_iff_ok _ _).1 hspec
  dsimp only at hyv hback
  exact ⟨back, by rw [hy, hyv], hback⟩

theorem cd_slice_index_ok {α : Type} (v : Slice α) (i : Std.Usize) (hi : i.val < v.val.length) :
    Slice.index_usize v i = ok v.val[i.val] := by
  obtain ⟨y, hy, hyv⟩ := (spec_iff_ok _ _).1 (Slice.index_usize_spec v i hi)
  rw [hy, hyv]

theorem cd_vec_index_usize_ok {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (hi : i.val < v.val.length) : alloc.vec.Vec.index_usize v i = ok v.val[i.val] := by
  simp [alloc.vec.Vec.index_usize, List.getElem?_eq_getElem hi]

theorem cd_instr_edge_ok (ins : ssa.SsaInstr) : ∃ o, ssa.verify.instr_edge ins = ok o := by
  cases ins <;> simp [ssa.verify.instr_edge]

theorem cd_instr_defs_ok (ins : ssa.SsaInstr) :
    ∃ vals, ssa.verify.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok vals := by
  have h0 : (alloc.vec.Vec.new ssa.ValId).val.length < Usize.max := by
    simp [alloc.vec.Vec.new]; scalar_tac
  cases ins <;> simp only [ssa.verify.instr_defs]
  all_goals try first
    | exact ⟨_, rfl⟩
    | exact (push_some _ _ h0).imp fun _ h => h.1
  case RecvPeek dst has_msg =>
    obtain ⟨w, hw, hwv⟩ := push_some _ dst h0
    obtain ⟨w2, hw2, _⟩ := push_some w has_msg (by
      rw [hwv]; simp [alloc.vec.Vec.new]; scalar_tac)
    exact ⟨w2, by simp [hw, hw2]⟩
  all_goals
    unfold ssa.verify.extend_vals alloc.vec.Vec.extend_from_slice
    rename_i dsts _ _ _
    obtain ⟨c, hc, _⟩ := (spec_iff_ok _ _).1 (List.clone_spec
      (clone := ssa.ValId.Insts.CoreCloneClone.clone)
      (l := (alloc.vec.Vec.deref dsts).val) (fun _ _ => rfl))
    simp [hc]

/-! ### `set_def` and `set_defs` -/

theorem set_def_ok (d : ssa.verify.Defs) (v : ssa.ValId) (node : Std.U32) (pos : Std.I64)
    (hpos : d.pos.val.length = d.node.val.length)
    (hfree : d.node.val[v.val]? = some ssa.verify.NONE) (hnode : node ≠ ssa.verify.NONE) :
    ∃ d', ssa.verify.set_def d v node pos = ok (true, d') ∧ CdStep d d' [v] := by
  obtain ⟨hv, hget⟩ := List.getElem?_eq_some_iff.mp hfree
  have hv' : (UScalar.cast .Usize v).val < d.node.val.length := by simpa using hv
  have hp' : (UScalar.cast .Usize v).val < d.pos.val.length := by simpa [hpos] using hv
  have hget' : d.node.val[(UScalar.cast .Usize v).val] = ssa.verify.NONE := by simpa using hget
  obtain ⟨b1, hb1, hb1v⟩ := cd_vec_index_mut_ok d.node _ hv'
  obtain ⟨b2, hb2, hb2v⟩ := cd_vec_index_mut_ok d.pos _ hp'
  refine ⟨{ node := b1 node, pos := b2 pos }, ?_, ?_⟩
  · unfold ssa.verify.set_def
    have hnot : ¬ (UScalar.cast .Usize v ≥ alloc.vec.Vec.len d.node) := by
      simp only [alloc.vec.Vec.len, ge_iff_le, UScalar.le_equiv, not_le]; scalar_tac
    simp only [lift, bind_ok, hnot, ↓reduceIte, vec_index_ok d.node _ hv', hget', bne_self_eq_false,
      Bool.false_eq_true, hb1, hb2]
    rfl
  · refine ⟨by simp [hb1v], by simp [hb2v], ?_, ?_⟩
    · intro w hw
      simp only [List.mem_singleton] at hw
      subst hw
      exact ⟨node, by simp [hb1v, hv], hnode⟩
    · intro j hj
      have hne : v.val ≠ j := hj v (by simp)
      simp [hb1v, hne]

theorem set_defs_loop_unfold (d : ssa.verify.Defs) (vs : Slice ssa.ValId) (node : Std.U32)
    (pos : Std.I64) (ok1 : Bool) (k : Std.Usize) :
    ssa.verify.set_defs_loop d vs node pos ok1 k =
      (do
        let r ← ssa.verify.set_defs_loop.body vs node pos d ok1 k
        match r with
        | cont (a, c, e) => ssa.verify.set_defs_loop a vs node pos c e
        | done z => ok z) := by
  conv_lhs => unfold ssa.verify.set_defs_loop; rw [loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨a, c, e⟩ | z <;> rfl

theorem set_defs_loop_spec (vs : Slice ssa.ValId) (node : Std.U32) (pos : Std.I64)
    (hnode : node ≠ ssa.verify.NONE) :
    ∀ (n : Nat) (d : ssa.verify.Defs) (k : Std.Usize) (rest : List ssa.ValId),
      vs.val.length - k.val = n → k.val ≤ vs.val.length →
      CdFresh d (vs.val.drop k.val ++ rest) →
      ∃ d', ssa.verify.set_defs_loop d vs node pos true k = ok (true, d') ∧
        CdStep d d' (vs.val.drop k.val) := by
  intro n
  induction n with
  | zero =>
    intro d k rest hn hk _
    have hend : k.val = vs.val.length := by omega
    rw [set_defs_loop_unfold]
    have hc : ¬ k < Slice.len vs := by
      simp only [Slice.len, UScalar.lt_equiv]; scalar_tac
    refine ⟨d, ?_, by simpa [hend] using CdStep.refl d⟩
    simp only [ssa.verify.set_defs_loop.body, hc, ↓reduceIte, bind_ok]
  | succ n ih =>
    intro d k rest hn hk hf
    have hlt : k.val < vs.val.length := by omega
    have hl : vs.val.length ≤ Usize.max := vs.property
    obtain ⟨k1, hk1, hk1v'⟩ := add_usize_some k 1#usize (by simp; omega)
    have hk1v : k1.val = k.val + 1 := by simpa using hk1v'
    have hdrop := List.drop_eq_getElem_cons hlt
    rw [hdrop] at hf ⊢
    obtain ⟨d1, hd1, hs1⟩ := set_def_ok d vs.val[k.val] node pos hf.2.1
      (hf.2.2 vs.val[k.val] (List.mem_append_left _ List.mem_cons_self)) hnode
    have hf1 : CdFresh d1 (vs.val.drop k1.val ++ rest) := by
      rw [hk1v]
      exact CdFresh.after (L1 := [vs.val[k.val]]) hf hs1
    obtain ⟨d', hd', hs'⟩ := ih d1 k1 rest (by omega) (by omega) hf1
    refine ⟨d', ?_, ?_⟩
    · rw [set_defs_loop_unfold]
      have hc : k < Slice.len vs := by
        simp only [Slice.len, UScalar.lt_equiv]; scalar_tac
      simp only [ssa.verify.set_defs_loop.body, hc, ↓reduceIte]
      simp [cd_slice_index_ok vs k hlt, hd1, hk1, hd']
    · have := hs1.trans hs'
      rw [hk1v] at this
      exact this

theorem set_defs_ok (d : ssa.verify.Defs) (vs : Slice ssa.ValId) (node : Std.U32) (pos : Std.I64)
    (hnode : node ≠ ssa.verify.NONE) (rest : List ssa.ValId) (hf : CdFresh d (vs.val ++ rest)) :
    ∃ d', ssa.verify.set_defs d vs node pos = ok (true, d') ∧ CdStep d d' vs.val := by
  have := set_defs_loop_spec vs node pos hnode _ d 0#usize rest rfl (by simp) (by simpa using hf)
  simpa [ssa.verify.set_defs] using this

/-! ### `def_instr` -/

/-- What `def_instr` reads and computes for instruction `i` of block `b` succeeds. -/
def CdInstrFits (g : ssa.verify.SegGraph) (b i : Std.Usize) (base : Std.U32) (ins : ssa.SsaInstr) : Prop :=
  ∃ segment, ssa.verify.SegGraph.seg_of g b i = ok segment ∧
    base.val + segment.val ≤ U32.max ∧
    (∀ t, ssa.verify.instr_edge ins = ok (some t) → base.val + segment.val + 1 ≤ U32.max)

theorem def_instr_ok {f : ssa.SsaFunction} {g : ssa.verify.SegGraph}
    (bounds : Gvn.VerifierDefinitionNodesFit f g)
    {b i : Std.Usize} {blk : ssa.SsaBlock} {ins : ssa.SsaInstr} {base : Std.U32}
    (hblk : alloc.vec.Vec.index_usize f.blocks b = ok blk)
    (hins : alloc.vec.Vec.index_usize blk.instrs i = ok ins)
    (hbase : alloc.vec.Vec.index_usize g.base b = ok base)
    (hfit : CdInstrFits g b i base ins)
    (d : ssa.verify.Defs) (rest : List ssa.ValId)
    (hf : CdFresh d (Gvn.verifierDestinations ins ++ rest)) :
    ∃ d', ssa.verify.def_instr f g d b i = ok (true, d') ∧
      CdStep d d' (Gvn.verifierDestinations ins) := by
  obtain ⟨segment, hseg, hfit0, hfit1⟩ := hfit
  obtain ⟨vals, hvals⟩ := cd_instr_defs_ok ins
  have hdst := Gvn.verifierDestinations_eq hvals
  obtain ⟨o, ho⟩ := cd_instr_edge_ok ins
  obtain ⟨n0, hn0, hn0v⟩ := add_u32_some base segment hfit0
  rw [hdst] at hf ⊢
  cases o with
  | none =>
    have hnode := bounds.2 hblk hins hbase hseg (.inl ⟨ho, hn0, rfl⟩)
    obtain ⟨d', hd', hs'⟩ := set_defs_ok d (alloc.vec.Vec.deref vals) n0 (UScalar.hcast .I64 i)
      hnode rest (by simpa using hf)
    refine ⟨d', ?_, by simpa using hs'⟩
    unfold ssa.verify.def_instr
    simp [hblk, hins, hvals, hseg, ho, hbase, hn0, lift, hd']
  | some t =>
    obtain ⟨n1, hn1, _⟩ := add_u32_some n0 1#u32 (by rw [hn0v]; simpa using hfit1 t ho)
    have hnode := bounds.2 hblk hins hbase hseg (.inr ⟨t, n0, ho, hn0, hn1, rfl⟩)
    obtain ⟨d', hd', hs'⟩ := set_defs_ok d (alloc.vec.Vec.deref vals) n1 (-1)#i64
      hnode rest (by simpa using hf)
    refine ⟨d', ?_, by simpa using hs'⟩
    unfold ssa.verify.def_instr
    simp [hblk, hins, hvals, hseg, ho, hbase, hn0, hn1, hd']

/-! ### `def_block` -/

theorem def_block_loop_unfold (f : ssa.SsaFunction) (g : ssa.verify.SegGraph)
    (d : ssa.verify.Defs) (b : Std.Usize) (ok1 : Bool) (k : Std.Usize) :
    ssa.verify.def_block_loop f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types
      f.blocks f.val_types g.base g.ibase g.seg g.sstart g.slist g.pstart g.plist d b ok1 k =
      (do
        let r ← ssa.verify.def_block_loop.body f.id f.mod_atom f.fun_atom f.arity f.conv
          f.param_types f.ret_types f.blocks f.val_types g.base g.ibase g.seg g.sstart g.slist
          g.pstart g.plist b d ok1 k
        match r with
        | cont (a, c, e) =>
          ssa.verify.def_block_loop f.id f.mod_atom f.fun_atom f.arity f.conv
            f.param_types f.ret_types f.blocks f.val_types g.base g.ibase g.seg g.sstart g.slist
            g.pstart g.plist a b c e
        | done z => ok z) := by
  conv_lhs => unfold ssa.verify.def_block_loop; rw [loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨a, c, e⟩ | z <;> rfl

theorem def_block_loop_spec {f : ssa.SsaFunction} {g : ssa.verify.SegGraph}
    (bounds : Gvn.VerifierDefinitionNodesFit f g)
    {b : Std.Usize} {blk : ssa.SsaBlock} {base : Std.U32}
    (hblk : alloc.vec.Vec.index_usize f.blocks b = ok blk)
    (hbase : alloc.vec.Vec.index_usize g.base b = ok base)
    (hfits : ∀ (i : Std.Usize) (ins : ssa.SsaInstr),
      alloc.vec.Vec.index_usize blk.instrs i = ok ins → CdInstrFits g b i base ins) :
    ∀ (n : Nat) (d : ssa.verify.Defs) (k : Std.Usize) (rest : List ssa.ValId),
      blk.instrs.val.length - k.val = n → k.val ≤ blk.instrs.val.length →
      CdFresh d ((blk.instrs.val.drop k.val).flatMap Gvn.verifierDestinations ++ rest) →
      ∃ d', ssa.verify.def_block_loop f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
          f.ret_types f.blocks f.val_types g.base g.ibase g.seg g.sstart g.slist g.pstart g.plist
          d b true k = ok (true, d') ∧
        CdStep d d' ((blk.instrs.val.drop k.val).flatMap Gvn.verifierDestinations) := by
  have hblk' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) f.blocks b
      = ok blk := by simpa using hblk
  intro n
  induction n with
  | zero =>
    intro d k rest hn hk _
    have hend : k.val = blk.instrs.val.length := by omega
    rw [def_block_loop_unfold]
    have hc : ¬ k < alloc.vec.Vec.len blk.instrs := by
      simp only [alloc.vec.Vec.len, UScalar.lt_equiv]; scalar_tac
    refine ⟨d, ?_, by simpa [hend] using CdStep.refl d⟩
    simp only [ssa.verify.def_block_loop.body, hblk', bind_ok, hc, ↓reduceIte]
  | succ n ih =>
    intro d k rest hn hk hf
    have hlt : k.val < blk.instrs.val.length := by omega
    have hl : blk.instrs.val.length ≤ Usize.max := blk.instrs.property
    obtain ⟨k1, hk1, hk1v'⟩ := add_usize_some k 1#usize (by simp; omega)
    have hk1v : k1.val = k.val + 1 := by simpa using hk1v'
    have hins := cd_vec_index_usize_ok blk.instrs k hlt
    have hdrop := List.drop_eq_getElem_cons hlt
    rw [hdrop, List.flatMap_cons, List.append_assoc] at hf
    rw [hdrop, List.flatMap_cons]
    obtain ⟨d1, hd1, hs1⟩ := def_instr_ok bounds hblk hins hbase (hfits k _ hins) d _ hf
    have hf1 : CdFresh d1 ((blk.instrs.val.drop k1.val).flatMap Gvn.verifierDestinations ++ rest) := by
      rw [hk1v]
      exact CdFresh.after hf hs1
    obtain ⟨d', hd', hs'⟩ := ih d1 k1 rest (by omega) (by omega) hf1
    refine ⟨d', ?_, ?_⟩
    · rw [def_block_loop_unfold]
      have hc : k < alloc.vec.Vec.len blk.instrs := by
        simp only [alloc.vec.Vec.len, UScalar.lt_equiv]; scalar_tac
      have hd1' : ssa.verify.def_instr
          { id := f.id, mod_atom := f.mod_atom, fun_atom := f.fun_atom, arity := f.arity,
            conv := f.conv, param_types := f.param_types, ret_types := f.ret_types,
            blocks := f.blocks, val_types := f.val_types }
          { base := g.base, ibase := g.ibase, seg := g.seg, sstart := g.sstart,
            slist := g.slist, pstart := g.pstart, plist := g.plist } d b k = ok (true, d1) := hd1
      simp only [ssa.verify.def_block_loop.body, hblk', bind_ok, hc, ↓reduceIte]
      simp [hd1', hk1, hd']
    · have := hs1.trans hs'
      rw [hk1v] at this
      exact this

/-- What `def_block` reads and computes for block `b` succeeds. -/
def CdBlockFits (g : ssa.verify.SegGraph) (b : Std.Usize) (blk : ssa.SsaBlock) : Prop :=
  ∃ base, alloc.vec.Vec.index_usize g.base b = ok base ∧
    ∀ (i : Std.Usize) (ins : ssa.SsaInstr),
      alloc.vec.Vec.index_usize blk.instrs i = ok ins → CdInstrFits g b i base ins

theorem def_block_ok {f : ssa.SsaFunction} {g : ssa.verify.SegGraph}
    (bounds : Gvn.VerifierDefinitionNodesFit f g)
    {b : Std.Usize} {blk : ssa.SsaBlock}
    (hblk : alloc.vec.Vec.index_usize f.blocks b = ok blk) (hfits : CdBlockFits g b blk)
    (d : ssa.verify.Defs) (rest : List ssa.ValId)
    (hf : CdFresh d (Gvn.verifierBlockDefinitions blk ++ rest)) :
    ∃ d', ssa.verify.def_block f g d b = ok (true, d') ∧
      CdStep d d' (Gvn.verifierBlockDefinitions blk) := by
  obtain ⟨base, hbase, hins⟩ := hfits
  simp only [Gvn.verifierBlockDefinitions, List.append_assoc] at hf ⊢
  obtain ⟨d1, hd1, hs1⟩ := set_defs_ok d (alloc.vec.Vec.deref blk.params) base (-1)#i64
    (bounds.1 hblk hbase) _ (by simpa using hf)
  have hf1 := CdFresh.after (L1 := blk.params.val) hf (by simpa using hs1)
  obtain ⟨d', hd', hs'⟩ := def_block_loop_spec bounds hblk hbase hins _ d1 0#usize rest rfl
    (by simp) (by simpa using hf1)
  refine ⟨d', ?_, by simpa using hs1.trans hs'⟩
  unfold ssa.verify.def_block
  simp [hblk, hbase, hd1, hd']

/-! ### `collect_defs` -/

theorem collect_defs_loop_unfold (f : ssa.SsaFunction) (g : ssa.verify.SegGraph)
    (d : ssa.verify.Defs) (ok1 : Bool) (b : Std.Usize) :
    ssa.verify.collect_defs_loop f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
      f.ret_types f.blocks f.val_types g d ok1 b =
      (do
        let r ← ssa.verify.collect_defs_loop.body f.id f.mod_atom f.fun_atom f.arity f.conv
          f.param_types f.ret_types f.blocks f.val_types g d ok1 b
        match r with
        | cont (a, c, e) =>
          ssa.verify.collect_defs_loop f.id f.mod_atom f.fun_atom f.arity f.conv
            f.param_types f.ret_types f.blocks f.val_types g a c e
        | done z => ok z) := by
  conv_lhs => unfold ssa.verify.collect_defs_loop; rw [loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨a, c, e⟩ | z <;> rfl

theorem collect_defs_loop_spec {f : ssa.SsaFunction} {g : ssa.verify.SegGraph}
    (bounds : Gvn.VerifierDefinitionNodesFit f g)
    (hfits : ∀ (b : Std.Usize) (blk : ssa.SsaBlock),
      alloc.vec.Vec.index_usize f.blocks b = ok blk → CdBlockFits g b blk) :
    ∀ (n : Nat) (d : ssa.verify.Defs) (b : Std.Usize),
      f.blocks.val.length - b.val = n → b.val ≤ f.blocks.val.length →
      CdFresh d ((f.blocks.val.drop b.val).flatMap Gvn.verifierBlockDefinitions) →
      ∃ d', ssa.verify.collect_defs_loop f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
          f.ret_types f.blocks f.val_types g d true b = ok (d', true) ∧
        CdStep d d' ((f.blocks.val.drop b.val).flatMap Gvn.verifierBlockDefinitions) := by
  intro n
  induction n with
  | zero =>
    intro d b hn hb _
    have hend : b.val = f.blocks.val.length := by omega
    rw [collect_defs_loop_unfold]
    have hc : ¬ b < alloc.vec.Vec.len f.blocks := by
      simp only [alloc.vec.Vec.len, UScalar.lt_equiv]; scalar_tac
    refine ⟨d, ?_, by simpa [hend] using CdStep.refl d⟩
    simp only [ssa.verify.collect_defs_loop.body, hc, ↓reduceIte, bind_ok]
  | succ n ih =>
    intro d b hn hb hf
    have hlt : b.val < f.blocks.val.length := by omega
    have hl : f.blocks.val.length ≤ Usize.max := f.blocks.property
    obtain ⟨b1, hb1, hb1v'⟩ := add_usize_some b 1#usize (by simp; omega)
    have hb1v : b1.val = b.val + 1 := by simpa using hb1v'
    have hblk := cd_vec_index_usize_ok f.blocks b hlt
    have hdrop := List.drop_eq_getElem_cons hlt
    rw [hdrop, List.flatMap_cons] at hf
    rw [hdrop, List.flatMap_cons]
    obtain ⟨d1, hd1, hs1⟩ := def_block_ok bounds hblk (hfits b _ hblk) d _ hf
    have hf1 : CdFresh d1 ((f.blocks.val.drop b1.val).flatMap Gvn.verifierBlockDefinitions) := by
      rw [hb1v]
      exact CdFresh.after hf hs1
    obtain ⟨d', hd', hs'⟩ := ih d1 b1 (by omega) (by omega) hf1
    refine ⟨d', ?_, ?_⟩
    · rw [collect_defs_loop_unfold]
      have hc : b < alloc.vec.Vec.len f.blocks := by
        simp only [alloc.vec.Vec.len, UScalar.lt_equiv]; scalar_tac
      have hd1' : ssa.verify.def_block
          { id := f.id, mod_atom := f.mod_atom, fun_atom := f.fun_atom, arity := f.arity,
            conv := f.conv, param_types := f.param_types, ret_types := f.ret_types,
            blocks := f.blocks, val_types := f.val_types } g d b = ok (true, d1) := hd1
      simp only [ssa.verify.collect_defs_loop.body, hc, ↓reduceIte]
      simp [hd1', hb1, hd']
    · have := hs1.trans hs'
      rw [hb1v] at this
      exact this

/-- Completeness of `collect_defs`: when all block parameters and instruction destinations
are distinct and in range, every node the verifier computes for them is a real node, and the
segment-graph reads and `u32` node arithmetic of `def_block`/`def_instr` succeed, then
`collect_defs` accepts and records a real node for every definition. -/
theorem collect_defs_complete {f : ssa.SsaFunction} {g : ssa.verify.SegGraph}
    (bounds : Gvn.VerifierDefinitionNodesFit f g)
    (segments : ∀ (b : Std.Usize) (blk : ssa.SsaBlock),
      alloc.vec.Vec.index_usize f.blocks b = ok blk →
      ∃ base, alloc.vec.Vec.index_usize g.base b = ok base ∧
        ∀ (i : Std.Usize) (ins : ssa.SsaInstr), alloc.vec.Vec.index_usize blk.instrs i = ok ins →
          ∃ segment, ssa.verify.SegGraph.seg_of g b i = ok segment ∧
            base.val + segment.val ≤ U32.max ∧
            (∀ t, ssa.verify.instr_edge ins = ok (some t) → base.val + segment.val + 1 ≤ U32.max))
    (distinct : (f.blocks.val.flatMap Gvn.verifierBlockDefinitions).Nodup)
    (inRange : ∀ value ∈ f.blocks.val.flatMap Gvn.verifierBlockDefinitions,
      value.val < f.val_types.val.length) :
    ∃ defs, ssa.verify.collect_defs f g = ok (some defs) ∧
      ∀ value ∈ f.blocks.val.flatMap Gvn.verifierBlockDefinitions,
        ∃ node, defs.node.val[value.val]? = some node ∧ node ≠ ssa.verify.NONE := by
  obtain ⟨v, hv, hvv⟩ := (spec_iff_ok _ _).1 (alloc.vec.Vec.resize_spec core.clone.CloneU32
    (alloc.vec.Vec.new U32) (alloc.vec.Vec.len f.val_types) ssa.verify.NONE rfl)
  obtain ⟨p, hp, hpv⟩ := (spec_iff_ok _ _).1 (alloc.vec.Vec.resize_spec core.clone.CloneI64
    (alloc.vec.Vec.new I64) (alloc.vec.Vec.len f.val_types) 0#i64 rfl)
  have hvv' : v.val = List.replicate f.val_types.val.length ssa.verify.NONE := by
    rw [hvv]; simp [alloc.vec.Vec.new, List.resize]
  have hpv' : p.val.length = f.val_types.val.length := by
    rw [hpv]; simp [alloc.vec.Vec.new, List.resize]
  have hf : CdFresh { node := v, pos := p } (f.blocks.val.flatMap Gvn.verifierBlockDefinitions) := by
    refine ⟨distinct, by simp [hpv', hvv'], fun w hw => ?_⟩
    simp [hvv', inRange w hw]
  obtain ⟨d', hd', hs'⟩ := collect_defs_loop_spec bounds segments _ _ 0#usize rfl (by simp)
    (by simpa using hf)
  refine ⟨d', ?_, fun w hw => hs'.added w (by simpa using hw)⟩
  unfold ssa.verify.collect_defs
  simp [hv, hp, hd']

end BeamcProofs.Opt.Preserve
