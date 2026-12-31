import BeamcProofs.Opt.Preserve.MergeChain
import BeamcProofs.Opt.Preserve.MergeWalks
/-
  The segment graph of a splice.

  Splicing `fs` into `g` keeps every source segment: segment `s` of chain block `c` of row `r`
  becomes segment `chainOffset E (chains r) c + s` of row `r` (`SplicePre`). Only the end of a
  chain block and the start of the next one land on the same output segment; they are joined
  by the block's `Jump`, the only edge into the next block (`SpliceLink`). Every output edge is
  the image of a source edge, so every output walk lifts to a source walk (`splice_walk_lift`).
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.Extracted.MergeBlocksEntry (Spliced ChainLink sourceInstrs chainOffset)

/-- The last segment offset of source block `c`. -/
def segEnd (fs : ssa.SsaFunction) (c : Nat) : Nat :=
  segOffset (sourceInstrs fs c) (sourceInstrs fs c).length

/-- The instruction count of source block `c`. -/
def segWidth (fs : ssa.SsaFunction) (c : Nat) : Nat := (sourceInstrs fs c).length

theorem segEnd_eq {fs : ssa.SsaFunction} {c : Nat} (hc : c < fs.blocks.val.length) :
    segEnd fs c = segOffset fs.blocks.val[c].instrs.val fs.blocks.val[c].instrs.val.length := by
  simp only [segEnd, sourceInstrs_at hc]

/-- Source segment `x` is a piece of output segment `n'`. -/
def SplicePre (fs g : ssa.SsaFunction) (chains : Nat → List Nat) (n' x : Nat) : Prop :=
  ∃ r c s, r < g.blocks.val.length ∧ c < fs.blocks.val.length ∧ c ∈ chains r ∧ s ≤ segEnd fs c ∧
    n' = blockBase g r + chainOffset (segEnd fs) (chains r) c + s ∧ x = blockBase fs c + s

/-- The `Jump` from the end of chain block `c` to the start of the next block `d`. -/
def SpliceLink (fs : ssa.SsaFunction) (chains : Nat → List Nat) (x y : Nat) : Prop :=
  ∃ r c d, c < fs.blocks.val.length ∧ d < fs.blocks.val.length ∧ Consec (chains r) c d ∧
    x = blockBase fs c + segEnd fs c ∧ y = blockBase fs d

/-- The hypotheses on a splice. -/
structure SpliceCtx (fs g : ssa.SsaFunction) (preds : alloc.vec.Vec U32)
    (chains : Nat → List Nat) : Prop where
  held : Spliced fs preds g.blocks chains
  incoming : AbsorbedIncoming fs chains
  armsOk : ∀ blk ∈ fs.blocks.val, ∃ arms, opt.ir.term_arms blk.term (alloc.vec.Vec.new _) = ok arms
  rowsF : RowsFit fs.blocks.val
  rowsG : RowsFit g.blocks.val
  nonempty : 0 < fs.blocks.val.length

namespace SpliceCtx

variable {fs g : ssa.SsaFunction} {preds : alloc.vec.Vec U32} {chains : Nat → List Nat}
  (cx : SpliceCtx fs g preds chains)
include cx

theorem length : g.blocks.val.length = fs.blocks.val.length := cx.held.length

/-- A row holding a chain block is live. -/
theorem live {r c : Nat} (hr : r < g.blocks.val.length) (hc : c ∈ chains r) :
    ∃ rest, chains r = r :: rest ∧
      g.blocks.val[r].instrs.val = (chains r).flatMap (sourceInstrs fs) := by
  rcases spliced_row cx.held hr with ⟨empty, _⟩ | ⟨rest, _, _, _, chain, _, _, _, instrs⟩
  · rw [empty] at hc; cases hc
  · exact ⟨rest, chain, by rw [instrs, chain]⟩

theorem row_lt {r c : Nat} (hc : c ∈ chains r) : r < g.blocks.val.length ∧ c < fs.blocks.val.length := by
  have := cx.held.inside r c hc
  exact ⟨cx.length ▸ this.1, this.2⟩

/-- Offsets inside a live row. -/
theorem row_seg {r c : Nat} (hr : r < g.blocks.val.length) (hc : c ∈ chains r) {k : Nat}
    (hk : k ≤ segWidth fs c) :
    segOffset g.blocks.val[r].instrs.val (chainOffset (segWidth fs) (chains r) c + k) =
      chainOffset (segEnd fs) (chains r) c + segOffset (sourceInstrs fs c) k := by
  obtain ⟨_, _, instrs⟩ := cx.live hr hc
  rw [instrs]
  exact flatMap_segOffset_at (sourceInstrs fs) (chains r) c k hc hk

theorem row_len {r c : Nat} (hr : r < g.blocks.val.length) (hc : c ∈ chains r) :
    chainOffset (segWidth fs) (chains r) c + segWidth fs c ≤ g.blocks.val[r].instrs.val.length := by
  obtain ⟨_, _, instrs⟩ := cx.live hr hc
  rw [instrs, List.length_flatMap]
  exact chainOffset_le (segWidth fs) (chains r) c hc

theorem row_end_le {r c : Nat} (hr : r < g.blocks.val.length) (hc : c ∈ chains r) {s : Nat}
    (hs : s ≤ segEnd fs c) :
    chainOffset (segEnd fs) (chains r) c + s ≤
      segOffset g.blocks.val[r].instrs.val g.blocks.val[r].instrs.val.length := by
  have e := cx.row_seg hr hc (k := segWidth fs c) (Nat.le_refl _)
  have m := segOffset_mono (instrs := g.blocks.val[r].instrs.val) (cx.row_len hr hc)
  have hE : segEnd fs c = segOffset (sourceInstrs fs c) (segWidth fs c) := rfl
  omega

/-- The row's last segment is the end of its chain's last block. -/
theorem row_end_eq {r : Nat} (hr : r < g.blocks.val.length) {rest : List Nat} {L : Nat}
    (chain : chains r = r :: rest) (last : (r :: rest).getLast? = some L) :
    segOffset g.blocks.val[r].instrs.val g.blocks.val[r].instrs.val.length =
      chainOffset (segEnd fs) (chains r) L + segEnd fs L := by
  have hL : L ∈ chains r := by rw [chain]; exact List.mem_of_getLast? last
  obtain ⟨_, _, instrs⟩ := cx.live hr hL
  have e := cx.row_seg hr hL (k := segWidth fs L) (Nat.le_refl _)
  have hlen : chainOffset (segWidth fs) (chains r) L + segWidth fs L =
      g.blocks.val[r].instrs.val.length := by
    rw [instrs, List.length_flatMap, chain]
    exact chainOffset_last (segWidth fs) (r :: rest) L (chain ▸ cx.held.distinct r) last
  rw [hlen] at e
  rw [e]
  rfl

/-- The start of a live row. -/
theorem pre_head {t : Nat} (ht : t < fs.blocks.val.length) (live : chains t ≠ []) :
    SplicePre fs g chains (blockBase g t) (blockBase fs t) := by
  have htg : t < g.blocks.val.length := cx.length ▸ ht
  rcases spliced_row cx.held htg with ⟨empty, _⟩ | ⟨rest, _, _, _, chain, _⟩
  · exact absurd empty live
  · refine ⟨t, t, 0, htg, ht, by rw [chain]; exact List.mem_cons_self .., Nat.zero_le _, ?_, rfl⟩
    simp [chain, chainOffset_head]

/-- A source segment is a piece of one output segment. -/
theorem pre_inj {a b x : Nat} (ha : SplicePre fs g chains a x) (hb : SplicePre fs g chains b x) :
    a = b := by
  obtain ⟨r1, c1, s1, hr1, hc1, m1, hs1, e1, x1⟩ := ha
  obtain ⟨r2, c2, s2, hr2, hc2, m2, hs2, e2, x2⟩ := hb
  rw [segEnd_eq hc1] at hs1
  rw [segEnd_eq hc2] at hs2
  have hcc : c1 = c2 := block_of_node hc1 hc2 hs1 hs2 (x1.symm.trans x2)
  subst hcc
  have hss : s1 = s2 := by omega
  subst hss
  have hrr : r1 = r2 := cx.held.unique c1 r1 r2 m1 m2
  subst hrr
  omega

/-- Two pieces of one output segment come from the same row. -/
theorem pre_row {n' x y : Nat} (hx : SplicePre fs g chains n' x) (hy : SplicePre fs g chains n' y) :
    ∃ r c1 s1 c2 s2, c1 ∈ chains r ∧ c2 ∈ chains r ∧ s1 ≤ segEnd fs c1 ∧ s2 ≤ segEnd fs c2 ∧
      chainOffset (segEnd fs) (chains r) c1 + s1 = chainOffset (segEnd fs) (chains r) c2 + s2 ∧
      x = blockBase fs c1 + s1 ∧ y = blockBase fs c2 + s2 := by
  obtain ⟨r1, c1, s1, hr1, hc1, m1, hs1, e1, x1⟩ := hx
  obtain ⟨r2, c2, s2, hr2, hc2, m2, hs2, e2, x2⟩ := hy
  have hrr : r1 = r2 := block_of_node hr1 hr2 (cx.row_end_le hr1 m1 hs1) (cx.row_end_le hr2 m2 hs2)
    (by omega)
  subst hrr
  exact ⟨r1, c1, s1, c2, s2, m1, m2, hs1, hs2, by omega, x1, x2⟩

/-- A link edge is a `Jump` of the source. -/
theorem link_chain {r c d : Nat} (h : Consec (chains r) c d) :
    ∃ (hc : c < fs.blocks.val.length) (target : ssa.BlockId) (args : alloc.vec.Vec ssa.ValId),
      fs.blocks.val[c].term = .Jump target args ∧ target.val = d := by
  obtain ⟨pre, post, split⟩ := h
  have link : ChainLink fs preds c d :=
    List.isChain_iff_forall_rel_of_append_cons_cons.mp (cx.held.links r) split
  obtain ⟨blk, target, args, at_, jump, named, _⟩ := link
  obtain ⟨hc, e⟩ := List.getElem?_eq_some_iff.mp at_
  exact ⟨hc, target, args, by rw [e]; exact jump, named⟩

theorem link_edge {G : ssa.verify.SegGraph} (spec : BuildSegmentsSpec fs G) {x y : Nat}
    (h : SpliceLink fs chains x y) : SegmentEdge G x y := by
  obtain ⟨r, c, d, hc, hd, consec, rfl, rfl⟩ := h
  obtain ⟨hc', target, args, jump, named⟩ := cx.link_chain consec
  have := spec.term_edge c hc target (by rw [jump]; simp [termTargets]) (by rw [named]; exact hd)
  rw [segEnd_eq hc, ← named]
  exact this

/-- The second block of a link is absorbed. -/
theorem link_absorbed {r c d : Nat} (h : Consec (chains r) c d) : chains d = [] := by
  obtain ⟨pre, post, split⟩ := h
  have hd : d ∈ chains r := by rw [split]; simp
  obtain ⟨hrg, hdf⟩ := cx.row_lt hd
  obtain ⟨rest, chain, _⟩ := cx.live hrg hd
  have hnd := cx.held.distinct r
  have hdr : d ≠ r := by
    intro e
    subst e
    rw [chain] at split hnd
    -- `d` is the head of its own chain and occurs again after `c`
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at split
      obtain ⟨rfl, rfl⟩ := split
      simp at hnd
    | cons a pre' =>
      simp only [List.cons_append, List.cons.injEq] at split
      obtain ⟨rfl, rfl⟩ := split
      simp at hnd
  rcases spliced_row cx.held (cx.length ▸ hdf : d < g.blocks.val.length) with ⟨empty, _⟩ |
    ⟨rest', _, _, _, chain', _⟩
  · exact empty
  · have own : d ∈ chains d := by rw [chain']; exact List.mem_cons_self ..
    exact absurd (cx.held.unique d r d hd own) (Ne.symm hdr)

theorem link_unique {G : ssa.verify.SegGraph} (run : ssa.verify.build_segments fs = ok G)
    {x y : Nat} (h : SpliceLink fs chains x y) :
    y ≠ 0 ∧ ∀ src, SegmentEdge G src y → src = x := by
  obtain ⟨r, c, d, hc, hd, consec, rfl, rfl⟩ := h
  have empty := cx.link_absorbed consec
  obtain ⟨d0, p, blkP, targetP, argsP, atP, jumpP, namedP, others, noExit⟩ :=
    cx.incoming d hd empty
  obtain ⟨hc', target, args, jump, named⟩ := cx.link_chain consec
  have hcp : c = p := by
    by_contra diff
    apply others c _ (List.getElem?_eq_getElem hc) diff
    refine List.mem_append_right _ ?_
    rw [jump, Extracted.MergeBlocksPreds.armTargets_jump, named]; exact List.mem_singleton_self _
  subst hcp
  obtain ⟨_, eP⟩ := List.getElem?_eq_some_iff.mp atP
  subst eP
  refine ⟨blockBase_ne_zero hd d0, fun src he => ?_⟩
  rw [entry_edge_unique run cx.rowsF cx.armsOk hd hc others noExit he, termSeg, segEnd_eq hc]

theorem link_pre {x y : Nat} (h : SpliceLink fs chains x y) {n' : Nat}
    (hx : SplicePre fs g chains n' x) : SplicePre fs g chains n' y := by
  obtain ⟨r, c, d, hc, hd, consec, rfl, rfl⟩ := h
  obtain ⟨r1, c1, s1, hr1, hc1, m1, hs1, e1, x1⟩ := hx
  have hs1' := hs1
  rw [segEnd_eq hc1] at hs1'
  have hle : segEnd fs c ≤ segOffset fs.blocks.val[c].instrs.val fs.blocks.val[c].instrs.val.length := by
    rw [segEnd_eq hc]
  have hcc : c1 = c := block_of_node hc1 hc hs1' hle x1.symm
  subst hcc
  have hss : s1 = segEnd fs c1 := by omega
  subst hss
  have hcm : c1 ∈ chains r := by obtain ⟨pre, post, split⟩ := consec; rw [split]; simp
  have hrr : r1 = r := cx.held.unique c1 r1 r m1 hcm
  subst hrr
  obtain ⟨pre, post, split⟩ := consec
  have hnext := chainSegOffset_next (sourceInstrs fs) pre post c1 d (split ▸ cx.held.distinct r1)
  refine ⟨r1, d, 0, hr1, hd, by rw [split]; simp, Nat.zero_le _, ?_, by simp⟩
  rw [e1, split]
  unfold segEnd at hnext ⊢
  omega

/-- Pieces of one output segment are linked. -/
theorem pre_links {n' x y : Nat} (hx : SplicePre fs g chains n' x) (hy : SplicePre fs g chains n' y) :
    Relation.ReflTransGen (SpliceLink fs chains) x y ∨
      Relation.ReflTransGen (SpliceLink fs chains) y x := by
  obtain ⟨r, c1, s1, c2, s2, m1, m2, hs1, hs2, he, rfl, rfl⟩ := cx.pre_row hx hy
  exact chain_links (fun c s => blockBase fs c + s) (SpliceLink fs chains) (segEnd fs) (chains r)
    (cx.held.distinct r)
    (fun c d h => by
      have hc := (cx.row_lt (by obtain ⟨pre, post, split⟩ := h; rw [split]; simp : c ∈ chains r)).2
      have hd := (cx.row_lt (by obtain ⟨pre, post, split⟩ := h; rw [split]; simp : d ∈ chains r)).2
      exact ⟨r, c, d, hc, hd, h, rfl, rfl⟩)
    c1 c2 s1 s2 m1 m2 hs1 hs2 he

/-- Decomposition of a row instruction. -/
theorem row_instr {r k : Nat} (hr : r < g.blocks.val.length) (hk : k < g.blocks.val[r].instrs.val.length) :
    ∃ c, c ∈ chains r ∧ ∃ (hc : c < fs.blocks.val.length) (i : Nat)
      (hi : i < fs.blocks.val[c].instrs.val.length),
      k = chainOffset (segWidth fs) (chains r) c + i ∧
      g.blocks.val[r].instrs.val[k] = fs.blocks.val[c].instrs.val[i] := by
  rcases spliced_row cx.held hr with ⟨_, _, _, empty⟩ | ⟨rest, _, _, _, chain, _, _, _, instrs⟩
  · rw [empty] at hk; cases hk
  have hk' : k < ((chains r).flatMap (sourceInstrs fs)).length := by
    rw [chain, ← instrs]; exact hk
  obtain ⟨c, hc, i, hi, hki, hat⟩ := flatMap_index_decomp (sourceInstrs fs) (chains r)
    (cx.held.distinct r) k hk'
  have hcf := (cx.row_lt hc).2
  rw [sourceInstrs_at hcf] at hi hat
  refine ⟨c, hc, hcf, i, hi, hki, ?_⟩
  have h2 : g.blocks.val[r].instrs.val[k]? = fs.blocks.val[c].instrs.val[i]? := by
    rw [instrs, ← chain]; exact hat
  rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hi] at h2
  exact Option.some.inj h2

/-- Every output edge is the image of a source edge. -/
theorem edge_lift {G G' : ssa.verify.SegGraph} (specF : BuildSegmentsSpec fs G)
    (runG : ssa.verify.build_segments g = ok G') {a' b' : Nat} (he : SegmentEdge G' a' b') :
    ∃ x y, SplicePre fs g chains a' x ∧ SplicePre fs g chains b' y ∧ SegmentEdge G x y := by
  obtain ⟨r, hr, ⟨s, hs, ha, hb⟩ | ⟨k, hk, t, het, ht, ha, hb⟩ | ⟨t, htm, ht, ha, hb⟩⟩ :=
    segment_edge_cases runG cx.rowsG he
  · -- an intra-row step: the segment ends with an edge-carrying instruction of a chain block
    obtain ⟨k, hk, hks, hsome⟩ := segOffset_exists_edge (Nat.le_refl _) hs
    obtain ⟨c, hc, hcf, i, hi, hki, hat⟩ := cx.row_instr hr hk
    have hiw : i ≤ segWidth fs c := by unfold segWidth; rw [sourceInstrs_at hcf]; omega
    have hseg := cx.row_seg hr hc hiw
    rw [← hki, hks, sourceInstrs_at hcf] at hseg
    rw [hat] at hsome
    have hstep := segOffset_succ hi
    have hcount : segEdgeCount fs.blocks.val[c].instrs.val[i] = 1 := by
      simp [segEdgeCount, hsome]
    have hmono := segOffset_mono (instrs := fs.blocks.val[c].instrs.val)
      (show i + 1 ≤ fs.blocks.val[c].instrs.val.length by omega)
    refine ⟨blockBase fs c + segOffset fs.blocks.val[c].instrs.val i,
      blockBase fs c + segOffset fs.blocks.val[c].instrs.val i + 1,
      ⟨r, c, segOffset fs.blocks.val[c].instrs.val i, hr, hcf, hc, ?_, ?_, rfl⟩,
      ⟨r, c, segOffset fs.blocks.val[c].instrs.val i + 1, hr, hcf, hc, ?_, ?_, by omega⟩,
      specF.intra_edge c hcf _ (by omega)⟩
    · rw [segEnd_eq hcf]; omega
    · omega
    · rw [segEnd_eq hcf]; omega
    · omega
  · -- an exception edge of an instruction of a chain block
    obtain ⟨c, hc, hcf, i, hi, hki, hat⟩ := cx.row_instr hr hk
    have hiw : i ≤ segWidth fs c := by unfold segWidth; rw [sourceInstrs_at hcf]; omega
    have hseg := cx.row_seg hr hc hiw
    rw [← hki, sourceInstrs_at hcf] at hseg
    rw [hat] at het
    have htf : t.val < fs.blocks.val.length := cx.length ▸ ht
    have kept := exit_target_kept cx.incoming hcf hi het htf
    refine ⟨blockBase fs c + segOffset fs.blocks.val[c].instrs.val i, blockBase fs t.val,
      ⟨r, c, _, hr, hcf, hc, ?_, ?_, rfl⟩, hb ▸ cx.pre_head htf kept,
      specF.fail_edge c hcf i hi t het htf⟩
    · rw [segEnd_eq hcf]; exact segOffset_mono (by omega)
    · omega
  · -- a terminator edge of the chain's last block
    rcases spliced_row cx.held hr with ⟨_, _, term, _⟩ | ⟨rest, L, hL, _, chain, last, term, _, _⟩
    · rw [term] at htm; simp [termTargets] at htm
    rw [term] at htm
    have htf : t.val < fs.blocks.val.length := cx.length ▸ ht
    have kept := last_target_kept cx.held cx.incoming cx.armsOk chain last hL htm htf
    have hLm : L ∈ chains r := by rw [chain]; exact List.mem_of_getLast? last
    have hend := cx.row_end_eq hr chain last
    refine ⟨blockBase fs L + segEnd fs L, blockBase fs t.val,
      ⟨r, L, _, hr, hL, hLm, Nat.le_refl _, by omega, rfl⟩, hb ▸ cx.pre_head htf kept, ?_⟩
    rw [segEnd_eq hL]
    exact specF.term_edge L hL t htm htf

/-- **Walk lifting.** Every output walk to `n'` lifts to a source walk to any piece of `n'`,
through pieces of segments of the output walk. -/
theorem splice_walk_lift {G G' : ssa.verify.SegGraph} (runF : ssa.verify.build_segments fs = ok G)
    (runG : ssa.verify.build_segments g = ok G') {n' : Nat} {p' : List Nat}
    (hw : SegmentWalk G' n' p') :
    ∀ x, SplicePre fs g chains n' x → ∃ p, SegmentWalk G x p ∧ Covered (SplicePre fs g chains) p' p := by
  have specF := build_segments_sound (so_instr_sum_lt cx.rowsF) runF
  have live0 : chains 0 ≠ [] := fun e => (cx.incoming 0 cx.nonempty e).1 rfl
  have entry : SplicePre fs g chains 0 0 := by
    have := cx.pre_head cx.nonempty live0
    rwa [blockBase_zero, blockBase_zero] at this
  exact _root_.BeamcProofs.Opt.Preserve.walk_lift entry (fun _ _ he => cx.edge_lift specF runG he)
    (fun _ _ _ hx hy => cx.pre_links hx hy) (fun h => cx.link_edge specF h)
    (fun h => cx.link_unique runF h) (fun h _ hx => cx.link_pre h hx) hw

end SpliceCtx

end BeamcProofs.Opt.Preserve
