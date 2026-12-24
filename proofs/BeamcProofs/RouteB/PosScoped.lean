import BeamcProofs.Opt.Extracted.SroaPosScope
import BeamcProofs.Opt.Extracted.FactSegments
import BeamcProofs.Opt.Preserve.DceTermUses
import BeamcProofs.RouteB.Dominance

/-!
# The reads of a verified function are in scope at positions, `Switch` included

`Opt.Extracted.Sroa.verified_pos_scoped` reads position dominance off the function's reference code, which has no
`Switch`. The CUT route's functions have them. Here the same two facts, `PScoped` and `PTermScoped`, are read off the
verifier's own segment graph (`RouteB.Dominance`): from `VerifiedFacts` and the row budget, for every function.

A position `(b, k)` lies in the verifier segment `rowNode f b k`. A definition point lies in the segment of the position
its value is available from (`defPoint_node`). A position path from the entry that avoids that position gives a segment
walk which either misses the definition's segment or ends in it, before the definition (`Before`): the only way into the
rest of the segment is through the definition's position. The verifier says that the definition's segment is on every
walk to a read, and before the read when it is the read's segment; so no path to the read avoids it.

Consumer: `SrcStatics.pscope` and `SrcStatics.pterm` of the CUT route's program (`Top/CutStatics.lean`).
-/

namespace BeamcProofs.RouteB.PosScoped

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.Preserve
open BeamcProofs.RouteB
open BeamcProofs.Opt.Extracted.Sroa (Pos PosEdge PReach PDom PDefBefore PScoped PTermScoped Valid site)
open BeamcProofs.Opt.Extracted.SinkLayout (Defines)
open BeamcProofs.Opt.Extracted.MergeBlocksPreds (sideExit armTargets)
open BeamcProofs.Opt.FullPassSound.Gvn (PathAvoids)

variable {f : ssa.SsaFunction} {G : ssa.verify.SegGraph}

/-- The position a definition's value is available from. -/
def locPos : DefLoc → Pos
  | .param b => (b, 0)
  | .instr b i => (b, i + 1)

theorem locPos_fst (l : DefLoc) : (locPos l).1 = l.block := by cases l <;> rfl

theorem defines_of {v : ssa.ValId} {l : DefLoc} (h : DefinedAt f v.val l) :
    ∃ b p, Defines f v b p ∧ (b, site p) = locPos l := by
  cases l with
  | param b =>
    obtain ⟨hb, x, hx, e⟩ := h
    have e' : x = v := valId_ext e
    rw [e'] at hx
    exact ⟨b, none, ⟨_, List.getElem?_eq_getElem hb, hx⟩, rfl⟩
  | instr b i =>
    obtain ⟨hb, hi, x, hx, e⟩ := h
    have e' : x = v := valId_ext e
    rw [e'] at hx
    exact ⟨b, some i, ⟨_, _, List.getElem?_eq_getElem hb, List.getElem?_eq_getElem hi, hx⟩, rfl⟩

/-- A row with an edge starts a new segment. -/
theorem offset_edge {l : List ssa.SsaInstr} {k : Nat} (hk : k < l.length) (he : (edgeOf l[k]).isSome) :
    segOffset l (k + 1) = segOffset l k + 1 := by
  rw [segOffset_succ hk]
  simp [segEdgeCount, he]

/-- A row without an edge does not. -/
theorem offset_plain {l : List ssa.SsaInstr} {k : Nat} (hk : k < l.length) (he : edgeOf l[k] = none) :
    segOffset l (k + 1) = segOffset l k := by
  rw [segOffset_succ hk]
  simp [segEdgeCount, he]

/-- **A definition point lies in the segment of the position its value is available from**, and a row of that segment
after the definition point is at or after that position. -/
theorem defPoint_node (rows : RowsFit f.blocks.val) (run : ssa.verify.build_segments f = ok G) {v : ssa.ValId}
    {l : DefLoc} {n : Nat} {p : Int} (hd : DefPoint f G v l n p) :
    ∃ hb : l.block < f.blocks.val.length, (locPos l).2 ≤ f.blocks.val[l.block].instrs.val.length ∧
      n = blockBase f l.block + segOffset f.blocks.val[l.block].instrs.val (locPos l).2 ∧
      ∀ k : Nat, n = blockBase f l.block + segOffset f.blocks.val[l.block].instrs.val k → p < (k : Int) →
        (locPos l).2 ≤ k := by
  have spec := build_segments_sound (so_instr_sum_lt rows) run
  cases l with
  | param b =>
    obtain ⟨⟨hb, _⟩, nU, pU, ⟨bU, rfl, hbs, -⟩, rfl, rfl⟩ := hd
    obtain ⟨_, rfl⟩ := index_usize_getElem hbs
    refine ⟨hb, Nat.zero_le _, ?_, fun k _ _ => Nat.zero_le k⟩
    show _ = blockBase f bU.val + segOffset f.blocks.val[bU.val].instrs.val 0
    rw [segOffset_zero, Nat.add_zero]
    exact spec.base_val bU.val hb
  | instr b i =>
    obtain ⟨hb, hi, ⟨he, hp, hn⟩ | ⟨he, hp, hn⟩⟩ := defPoint_instr rows run hd
    · have next := offset_plain hi he
      refine ⟨hb, hi, ?_, fun k _ hk => ?_⟩
      · show n = blockBase f b + segOffset f.blocks.val[b].instrs.val (i + 1)
        omega
      · show i + 1 ≤ k
        omega
    · have next := offset_edge hi he
      refine ⟨hb, hi, ?_, fun k hk _ => ?_⟩
      · show n = blockBase f b + segOffset f.blocks.val[b].instrs.val (i + 1)
        omega
      · show i + 1 ≤ k
        by_contra hlt
        have hk' : n = blockBase f b + segOffset f.blocks.val[b].instrs.val k := hk
        have := segOffset_mono (instrs := f.blocks.val[b].instrs.val) (show k ≤ i by omega)
        omega

/-- What a position path that avoids the definition's position has walked: segments from the entry to the position's,
with the definition's segment `n` among them only as the last, and then the position is before the definition. -/
def Before (f : ssa.SsaFunction) (G : ssa.verify.SegGraph) (n : Nat) (a u : Pos) : Prop :=
  Valid f u ∧ ∃ w, SegmentWalk G (rowNode f u.1 u.2) w ∧ (n ∈ w → n = rowNode f u.1 u.2 ∧ u.1 = a.1 ∧ u.2 < a.2)

section Path

variable {n : Nat} {a : Pos} (ha : a.1 < f.blocks.val.length)
  (hn : n = blockBase f a.1 + segOffset f.blocks.val[a.1].instrs.val a.2)
  (hle : a.2 ≤ f.blocks.val[a.1].instrs.val.length)

include hn hle in
/-- The first position of a segment, when it is in the definition's segment and not the definition's, is before it. -/
theorem enter {b j : Nat} (hb : b < f.blocks.val.length) (hj : j ≤ f.blocks.val[b].instrs.val.length)
    (start : j = 0 ∨ ∃ (k : Nat) (hk : k < f.blocks.val[b].instrs.val.length),
      j = k + 1 ∧ (edgeOf f.blocks.val[b].instrs.val[k]).isSome)
    (ne : (b, j) ≠ a) (e : n = rowNode f b j) : b = a.1 ∧ j < a.2 := by
  obtain ⟨a1, a2⟩ := a
  dsimp only at ha hn hle ⊢
  unfold rowNode at e
  rw [blockRows_eq hb] at e
  have same : a1 = b := block_of_node ha hb (segOffset_mono hle) (segOffset_mono hj) (hn.symm.trans e)
  subst same
  refine ⟨rfl, ?_⟩
  by_contra hlt
  have hne : j ≠ a2 := fun h => ne (by rw [h])
  rcases start with rfl | ⟨k, hk, rfl, he⟩
  · omega
  · have next := offset_edge hk he
    have := segOffset_mono (instrs := f.blocks.val[a1].instrs.val) (show a2 ≤ k by omega)
    omega

include hn hle in
/-- A position with an exit that is before the definition is not in the definition's segment. -/
theorem leave {j : Nat} (e : n = rowNode f a.1 j) (hlt : j < a.2)
    (exit_ : j = f.blocks.val[a.1].instrs.val.length ∨
      ∃ hj : j < f.blocks.val[a.1].instrs.val.length, (edgeOf f.blocks.val[a.1].instrs.val[j]).isSome) : False := by
  unfold rowNode at e
  rw [blockRows_eq ha] at e
  rcases exit_ with rfl | ⟨hj, he⟩
  · omega
  · have next := offset_edge hj he
    have := segOffset_mono (instrs := f.blocks.val[a.1].instrs.val) (show j + 1 ≤ a.2 by omega)
    omega

include hn hle in
/-- Taking an exit from a position before the definition: the target row's start is before it too, or in another
segment. -/
theorem arrive {b j E : Nat} (hb : b < f.blocks.val.length) (hE : E < f.blocks.val.length)
    (exit_ : j = f.blocks.val[b].instrs.val.length ∨
      ∃ hj : j < f.blocks.val[b].instrs.val.length, (edgeOf f.blocks.val[b].instrs.val[j]).isSome)
    (edge : SegmentEdge G (rowNode f b j) (blockBase f E)) (ne : (E, 0) ≠ a) (before : Before f G n a (b, j)) :
    Before f G n a (E, 0) := by
  obtain ⟨_, w, walk, inside⟩ := before
  have node : rowNode f E 0 = blockBase f E := by unfold rowNode; rw [segOffset_zero, Nat.add_zero]
  refine ⟨⟨hE, Nat.zero_le _⟩, blockBase f E :: w, ?_, fun hmem => ?_⟩
  · show SegmentWalk G (rowNode f E 0) _
    rw [node]
    exact .next walk edge
  · rcases List.mem_cons.mp hmem with e | old
    · have e' : n = rowNode f E 0 := e.trans node.symm
      exact ⟨e', enter ha hn hle hE (Nat.zero_le _) (.inl rfl) ne e'⟩
    · obtain ⟨e, hbl, hlt⟩ := inside old
      dsimp only at e hbl hlt
      subst hbl
      exact (leave ha hn hle e hlt exit_).elim

include hn hle in
/-- **One position edge** that does not go to the definition's position. -/
theorem before_step (h : VerifiedFacts f) (run : ssa.verify.build_segments f = ok G) (rows : RowsFit f.blocks.val)
    {u w : Pos} (edge : PosEdge f u w) (ne : w ≠ a) (before : Before f G n a u) : Before f G n a w := by
  obtain ⟨b, j⟩ := u
  obtain ⟨blk, at_, step⟩ := edge
  obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  dsimp only at hb step
  rcases step with ⟨hj, rfl⟩ | ⟨x, E, atX, het, rfl, hE⟩ | ⟨hj, arm, zero, hE⟩
  · obtain ⟨_, path, walk, inside⟩ := before
    dsimp only at walk inside
    cases he : edgeOf f.blocks.val[b].instrs.val[j] with
    | none =>
      have node : rowNode f b (j + 1) = rowNode f b j := by
        unfold rowNode; rw [blockRows_eq hb, offset_plain hj he]
      refine ⟨⟨hb, hj⟩, path, ?_, fun hmem => ?_⟩
      · show SegmentWalk G (rowNode f b (j + 1)) _
        rw [node]; exact walk
      · obtain ⟨e, hbl, hlt⟩ := inside hmem
        refine ⟨e.trans node.symm, hbl, ?_⟩
        have : j + 1 ≠ a.2 := fun e2 => ne (Prod.ext hbl e2)
        show j + 1 < a.2
        omega
    | some t =>
      have hsome : (edgeOf f.blocks.val[b].instrs.val[j]).isSome := by rw [he]; rfl
      have next := offset_edge hj hsome
      have node : rowNode f b (j + 1) = rowNode f b j + 1 := by
        unfold rowNode; rw [blockRows_eq hb]; omega
      have hedge : SegmentEdge G (rowNode f b j) (rowNode f b j + 1) := by
        have hs := segOffset_mono (instrs := f.blocks.val[b].instrs.val)
          (show j + 1 ≤ f.blocks.val[b].instrs.val.length from hj)
        have := (build_segments_sound (so_instr_sum_lt rows) run).intra_edge b hb
          (segOffset f.blocks.val[b].instrs.val j) (by omega)
        unfold rowNode
        rw [blockRows_eq hb]
        exact this
      refine ⟨⟨hb, hj⟩, (rowNode f b j + 1) :: path, ?_, fun hmem => ?_⟩
      · show SegmentWalk G (rowNode f b (j + 1)) _
        rw [node]
        exact .next walk hedge
      · rcases List.mem_cons.mp hmem with e | old
        · have e' : n = rowNode f b (j + 1) := e.trans node.symm
          exact ⟨e', enter ha hn hle hb hj (.inr ⟨j, hj, rfl, hsome⟩) ne e'⟩
        · obtain ⟨e, hbl, hlt⟩ := inside old
          subst hbl
          exact (leave ha hn hle e hlt (.inr ⟨hj, hsome⟩)).elim
  · obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp atX
    have het' : edgeOf f.blocks.val[b].instrs.val[j] = some E := by
      rw [← BeamcProofs.Opt.Extracted.SinkLayout.sideExit_eq_edgeOf]; exact het
    exact arrive ha hn hle hb hE (.inr ⟨hj, by rw [het']; rfl⟩)
      (exit_edge h run rows (Or.inl ⟨hb, hj, E, het', rfl⟩)).2 ne before
  · obtain ⟨E, z⟩ := w
    dsimp only at hj arm zero hE
    subst zero
    have target : ∃ t ∈ termTargets f.blocks.val[b].term, t.val = E := by
      unfold armTargets at arm
      split at arm
      · rename_i found
        obtain ⟨x, hx, e⟩ := List.mem_map.mp arm
        have targets := BeamcProofs.Opt.Extracted.FactSegments.arm_targets found.choose_spec
        exact ⟨x.2, by rw [← targets]; exact List.mem_map_of_mem hx, e⟩
      · cases arm
    obtain ⟨t, ht, e⟩ := target
    exact arrive ha hn hle hb hE (.inl hj)
      (exit_edge h run rows (Or.inr ⟨by rw [blockRows_eq hb]; exact hj, hb, t, ht, e⟩)).2 ne before

include hn hle in
/-- **A position path from the entry that avoids the definition's position.** -/
theorem before_path (h : VerifiedFacts f) (run : ssa.verify.build_segments f = ok G) (rows : RowsFit f.blocks.val)
    (ne : (0, 0) ≠ a) {u : Pos} (path : PathAvoids (PosEdge f) a (0, 0) u) : Before f G n a u := by
  induction path with
  | refl =>
    have h0 : 0 < f.blocks.val.length := by omega
    have node : rowNode f 0 0 = 0 := by simp [rowNode, segOffset_zero, blockBase]
    refine ⟨⟨h0, Nat.zero_le _⟩, [0], ?_, fun hmem => ?_⟩
    · show SegmentWalk G (rowNode f 0 0) _
      rw [node]; exact .entry
    · have e : n = rowNode f 0 0 := (List.mem_singleton.mp hmem).trans node.symm
      exact ⟨e, enter ha hn hle h0 (Nat.zero_le _) (.inl rfl) ne e⟩
  | tail _ step ih => exact before_step ha hn hle h run rows step.1 step.2 ih

end Path

/-- **Every read the verifier checks has a definition dominating it, position by position.** -/
theorem read_pdef (h : VerifiedFacts f) (rows : RowsFit f.blocks.val) {b k : Nat} {v : ssa.ValId}
    (read : ReadAt f b k v) : PDefBefore f v (b, k) := by
  obtain ⟨G, defs, run, _, _, huses⟩ := h.dom
  obtain ⟨node, pos, hnode, hpos, hv, hp, hsite, hpaths, order⟩ := read_precedes h rows run huses read
  obtain ⟨l, hdef, hsiteAt⟩ := site_loc hsite
  have hdp : DefPoint f G v l defs.node.val[v.val].val defs.pos.val[v.val].val := ⟨hdef, _, _, hsiteAt, rfl, rfl⟩
  obtain ⟨hb0, hle, hn, late⟩ := defPoint_node rows run hdp
  obtain ⟨b0, p, defines, at_⟩ := defines_of hdef
  refine ⟨b0, p, defines, ?_⟩
  rw [at_]
  by_cases root : locPos l = (0, 0)
  · exact .inl root
  refine .inr fun path => ?_
  have hfst := locPos_fst l
  generalize locPos l = a at hle hn late root path hfst
  obtain ⟨a1, a2⟩ := a
  dsimp only at hfst hle hn late
  subst hfst
  obtain ⟨_, w, walk, inside⟩ := before_path (a := (l.block, a2)) hb0 hn hle h run rows (Ne.symm root) path
  dsimp only at walk inside
  rw [← hnode] at walk
  obtain ⟨e, hbl, hlt⟩ := inside (hpaths w walk)
  subst hbl
  have before := order (UScalar.eq_of_val_eq (e.trans hnode.symm))
  rw [hpos] at before
  have e' := e
  unfold rowNode at e'
  rw [blockRows_eq hb0] at e'
  exact absurd (late k e' before) (by omega)

/-- **A verified function keeps its instruction reads in scope at positions**, `Switch` or not. -/
theorem pscoped (h : VerifiedFacts f) (rows : RowsFit f.blocks.val) : PScoped f := by
  intro b blk atB k x us atK _ listed v member
  obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.mp atB
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp atK
  obtain ⟨uses, hu, _⟩ := facts_instr_uses h hb hk
  have same := Result.ok_injective (listed.symm.trans
    (BeamcProofs.Opt.FullPassSound.Dce.production_instruction_uses hu))
  subst same
  exact read_pdef h rows ⟨hb, .inl ⟨hk, _, hu, member⟩⟩

/-- **A verified function keeps its terminator reads in scope at positions**, `Switch` or not. -/
theorem ptermScoped (h : VerifiedFacts f) (rows : RowsFit f.blocks.val) : PTermScoped f := by
  intro b blk atB _ us listed v member
  obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.mp atB
  obtain ⟨uses, hu, _⟩ := facts_term_uses h hb
  have e := verify_term_uses_eq hu
  obtain ⟨us', hus', eus⟩ := opt_term_uses_ok f.blocks.val[b].term (by rw [← e]; exact uses.property)
  have same := Result.ok_injective (listed.symm.trans hus')
  subst same
  rw [eus, ← e] at member
  exact read_pdef h rows ⟨hb, .inr ⟨rfl, _, hu, member⟩⟩

end BeamcProofs.RouteB.PosScoped
