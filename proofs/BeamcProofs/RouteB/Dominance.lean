import BeamcProofs.Opt.Preserve.PruneShape
import BeamcProofs.Opt.Preserve.SegEdges
import BeamcProofs.Opt.Preserve.DefSite
/-!
# Route B: values read after an exit are available at the exit point

Everything here is stated on the **verifier segments** of `ssa.verify.build_segments` (cut after
every row with an edge), not on Route B's floating segments (`SideRun.seg`, cut at barriers).

Row `r` of block `b` lies in verifier segment `rowNode f b r`; `r = rows.length` names the
block's last segment, where the terminator reads. A value is **live-in** at block `E` when some
row or terminator reads it at a point reachable from `E`'s entry by a walk that never passes
its definition point (`LiveIn`); this covers loops, where a later redefinition is a new
definition point. A value is **available** before row `r` of block `b` when its definition
point lies on every entry walk to `rowNode f b r`, before row `r` if it is that segment
(`AvailableAt`). A row with an edge defines its results at the start of the next verifier
segment, so a row that leaves through its edge does not make its own results available.

`exit_reads_available`: in a function with `VerifiedFacts`, every value live-in at the target
of an exit of row `r` of block `b` (an instruction's side exit, or a terminator arm with
`r = rows.length`) is available before row `r`. `walk_row` / `walk_exit` extend an entry walk
along a block and across an exit, for callers that track reachability.
-/

namespace BeamcProofs.RouteB

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.Preserve

/-! ## Points of the verifier segment graph -/

/-- The rows of block `b` (empty past the last block). -/
def blockRows (f : ssa.SsaFunction) (b : Nat) : List ssa.SsaInstr :=
  (f.blocks.val[b]?.map fun blk => blk.instrs.val).getD []

theorem blockRows_eq {f : ssa.SsaFunction} {b : Nat} (hb : b < f.blocks.val.length) :
    blockRows f b = f.blocks.val[b].instrs.val := by
  simp [blockRows, List.getElem?_eq_getElem hb]

/-- The verifier segment holding row `r` of block `b`; `r = rows.length` is the block's last
verifier segment, where the terminator reads. -/
def rowNode (f : ssa.SsaFunction) (b r : Nat) : Nat := blockBase f b + segOffset (blockRows f b) r

/-- `v` is read at row `r` of block `b` (`instr_uses`), or by `b`'s terminator when
`r = rows.length` (`term_uses`). -/
def ReadAt (f : ssa.SsaFunction) (b r : Nat) (v : ssa.ValId) : Prop :=
  ∃ hb : b < f.blocks.val.length,
    (∃ hr : r < f.blocks.val[b].instrs.val.length, ∃ uses,
      ssa.verify.instr_uses f.blocks.val[b].instrs.val[r] (alloc.vec.Vec.new _) = ok uses ∧
        v ∈ uses.val) ∨
    (r = f.blocks.val[b].instrs.val.length ∧ ∃ uses,
      ssa.verify.term_uses f.blocks.val[b].term (alloc.vec.Vec.new _) = ok uses ∧ v ∈ uses.val)

/-- A walk of verifier segments from `a` to `c`, most recent segment first (it ends with `a`). -/
inductive WalkFrom (G : ssa.verify.SegGraph) (a : Nat) : Nat → List Nat → Prop where
  | start : WalkFrom G a a [a]
  | next {src dst : Nat} {path : List Nat} :
      WalkFrom G a src path → SegmentEdge G src dst → WalkFrom G a dst (dst :: path)

/-- `v` is defined at `l`, which the verifier places at verifier segment `node`, position `pos`
(a block parameter at the block's base, position `-1`; an edge-free row at its own segment and
index; a row with an edge at the start of the next segment, position `-1`). -/
def DefPoint (f : ssa.SsaFunction) (G : ssa.verify.SegGraph) (v : ssa.ValId) (l : DefLoc)
    (node : Nat) (pos : Int) : Prop :=
  DefinedAt f v.val l ∧ ∃ n p, SiteAt f G l n p ∧ n.val = node ∧ p.val = pos

/-- `v` is live-in at block `E`: read at a point reachable from `E`'s entry by a walk that
never passes a definition point of `v`. This is a semantic (path) definition, not the
validator's computed live set; a consumer holding the validator's masks needs that its live
values satisfy `LiveIn`. -/
def LiveIn (f : ssa.SsaFunction) (G : ssa.verify.SegGraph) (E : Nat) (v : ssa.ValId) : Prop :=
  ∃ b' r' path, ReadAt f b' r' v ∧ WalkFrom G (blockBase f E) (rowNode f b' r') path ∧
    ∀ l n p, DefPoint f G v l n p → n ∉ path

/-- `v` is available before row `r` of block `b`: its definition point lies on every entry
walk to `rowNode f b r`, and before row `r` when it is that verifier segment. -/
def AvailableAt (f : ssa.SsaFunction) (G : ssa.verify.SegGraph) (b r : Nat) (v : ssa.ValId) :
    Prop :=
  ∃ l n p, DefPoint f G v l n p ∧ PathDom G n (rowNode f b r) ∧ (n = rowNode f b r → p < r)

/-- Row `r` of block `b` has a side exit to block `E` (`edgeOf`, the verifier's edge). -/
def SideExit (f : ssa.SsaFunction) (b r E : Nat) : Prop :=
  ∃ (hb : b < f.blocks.val.length) (hr : r < f.blocks.val[b].instrs.val.length) (t : ssa.BlockId),
    edgeOf f.blocks.val[b].instrs.val[r] = some t ∧ t.val = E

/-- Block `b`'s terminator has an arm to block `E`. -/
def TermExit (f : ssa.SsaFunction) (b E : Nat) : Prop :=
  ∃ (hb : b < f.blocks.val.length) (t : ssa.BlockId), t ∈ termTargets f.blocks.val[b].term ∧
    t.val = E

/-- The exit point `(b, r)` leaves to `E`: a side exit of row `r`, or a terminator arm with
`r = rows.length`. -/
def ExitAt (f : ssa.SsaFunction) (b r E : Nat) : Prop :=
  SideExit f b r E ∨ (r = (blockRows f b).length ∧ TermExit f b E)

/-! ## Graph lemmas -/

section Graph

variable {f : ssa.SsaFunction} {G : ssa.verify.SegGraph}

theorem walkFrom_start_mem {a c : Nat} {path : List Nat} (w : WalkFrom G a c path) : a ∈ path := by
  induction w with
  | start => simp
  | next _ _ ih => exact List.mem_cons_of_mem _ ih

/-- An entry walk to `a` followed by a walk from `a` is an entry walk; its segments are those
of the two pieces. -/
theorem walk_append {a c : Nat} {w : List Nat} (hw : SegmentWalk G a w) {path : List Nat}
    (p : WalkFrom G a c path) : ∃ q, SegmentWalk G c q ∧ ∀ x ∈ q, x ∈ path ∨ x ∈ w := by
  induction p with
  | start => exact ⟨w, hw, fun x hx => .inr hx⟩
  | next _ he ih =>
    obtain ⟨q, hq, hmem⟩ := ih
    refine ⟨_ :: q, .next hq he, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl (List.mem_cons_self ..)
    · rcases hmem x hx with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr h

/-- The verifier edge of an exit. -/
theorem exit_edge (h : VerifiedFacts f) (run : ssa.verify.build_segments f = ok G)
    (rows : RowsFit f.blocks.val) {b r E : Nat} (ex : ExitAt f b r E) :
    E < f.blocks.val.length ∧ SegmentEdge G (rowNode f b r) (blockBase f E) := by
  have spec := build_segments_sound (so_instr_sum_lt rows) run
  rcases ex with ⟨hb, hr, t, het, rfl⟩ | ⟨hr, hb, t, ht, rfl⟩
  · obtain ⟨htl, _⟩ := (h.struct.2 b hb).2 r hr t het
    refine ⟨htl, ?_⟩
    unfold rowNode; rw [blockRows_eq hb]
    exact spec.fail_edge b hb r hr t het htl
  · have htl := termTargets_lt (h.struct.2 b hb).1 ht
    refine ⟨htl, ?_⟩
    unfold rowNode; rw [hr, blockRows_eq hb]
    exact spec.term_edge b hb t ht htl

/-- An entry walk to a block's base extends to any row of the block. -/
theorem walk_row (run : ssa.verify.build_segments f = ok G) (rows : RowsFit f.blocks.val)
    {b : Nat} (hb : b < f.blocks.val.length) {w : List Nat} (hw : SegmentWalk G (blockBase f b) w) :
    ∀ r, r ≤ (blockRows f b).length → ∃ q, SegmentWalk G (rowNode f b r) q := by
  have spec := build_segments_sound (so_instr_sum_lt rows) run
  intro r
  induction r with
  | zero => intro _; exact ⟨w, by simpa [rowNode, segOffset_zero] using hw⟩
  | succ r ih =>
    intro hr
    obtain ⟨q, hq⟩ := ih (by omega)
    rw [blockRows_eq hb] at hr
    have hlt : r < f.blocks.val[b].instrs.val.length := by omega
    have hs := segOffset_succ hlt
    unfold rowNode at hq ⊢
    rw [blockRows_eq hb] at hq ⊢
    rw [hs]
    unfold segEdgeCount
    split
    · have hle : segOffset f.blocks.val[b].instrs.val r <
          segOffset f.blocks.val[b].instrs.val f.blocks.val[b].instrs.val.length := by
        have := segOffset_mono (instrs := f.blocks.val[b].instrs.val) (show r + 1 ≤ _ by omega)
        rw [segOffset_succ hlt] at this
        unfold segEdgeCount at this
        simp_all
      exact ⟨_, .next hq (by rw [← Nat.add_assoc]; exact spec.intra_edge b hb _ hle)⟩
    · exact ⟨q, by simpa using hq⟩

/-- `walk_row`, also bounding the walk: it adds only segments of block `b` up to row `r`. -/
theorem walk_row_mem (run : ssa.verify.build_segments f = ok G) (rows : RowsFit f.blocks.val)
    {b : Nat} (hb : b < f.blocks.val.length) {w : List Nat} (hw : SegmentWalk G (blockBase f b) w) :
    ∀ r, r ≤ (blockRows f b).length → ∃ q, SegmentWalk G (rowNode f b r) q ∧
      ∀ x ∈ q, x ∈ w ∨ ∃ s, s ≤ segOffset (blockRows f b) r ∧ x = blockBase f b + s := by
  have spec := build_segments_sound (so_instr_sum_lt rows) run
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨w, by simpa [rowNode, segOffset_zero] using hw, fun x hx => .inl hx⟩
  | succ r ih =>
    intro hr
    obtain ⟨q, hq, hmem⟩ := ih (by omega)
    rw [blockRows_eq hb] at hr hmem ⊢
    have hlt : r < f.blocks.val[b].instrs.val.length := by omega
    have hs := segOffset_succ hlt
    have hmono : segOffset f.blocks.val[b].instrs.val r ≤ segOffset f.blocks.val[b].instrs.val (r + 1) :=
      segOffset_mono (by omega)
    unfold rowNode at hq ⊢
    rw [blockRows_eq hb] at hq ⊢
    by_cases he : (edgeOf f.blocks.val[b].instrs.val[r]).isSome
    · have hs1 : segOffset f.blocks.val[b].instrs.val (r + 1) =
          segOffset f.blocks.val[b].instrs.val r + 1 := by
        rw [hs]; unfold segEdgeCount; simp [he]
      have hle : segOffset f.blocks.val[b].instrs.val r <
          segOffset f.blocks.val[b].instrs.val f.blocks.val[b].instrs.val.length := by
        have := segOffset_mono (instrs := f.blocks.val[b].instrs.val) (show r + 1 ≤ _ by omega)
        omega
      rw [hs1]
      refine ⟨_, .next hq (by rw [← Nat.add_assoc]; exact spec.intra_edge b hb _ hle), ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr ⟨_, Nat.le_refl _, by omega⟩
      · rcases hmem x hx with h | ⟨s, hs', rfl⟩
        · exact .inl h
        · exact .inr ⟨s, by omega, rfl⟩
    · have hs0 : segOffset f.blocks.val[b].instrs.val (r + 1) =
          segOffset f.blocks.val[b].instrs.val r := by
        rw [hs]; unfold segEdgeCount; simp [he]
      rw [hs0]
      exact ⟨q, hq, hmem⟩

/-- Every walk to a segment has a walk to it visiting it only at its end. -/
theorem walk_first {a : Nat} {w : List Nat} (hw : SegmentWalk G a w) :
    ∃ q, SegmentWalk G a q ∧ a ∉ q.tail := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    by_cases ht : a ∈ w.tail
    · cases hw with
      | entry => simp at ht
      | next hsrc he =>
        obtain ⟨r, hr, hwr⟩ := walk_suffix hsrc ht
        have := hr.length_le
        simp only [List.length_cons] at hlen
        exact ih r.length (by omega) hwr rfl
    · exact ⟨w, hw, ht⟩

/-- A walk to a non-base verifier segment of block `b` passes through `b`'s base before it:
such a segment's only predecessor is the previous segment of the block. -/
theorem walk_mid_tail (run : ssa.verify.build_segments f = ok G) (rows : RowsFit f.blocks.val)
    {b : Nat} (hb : b < f.blocks.val.length) :
    ∀ s, 0 < s → s ≤ segOffset f.blocks.val[b].instrs.val f.blocks.val[b].instrs.val.length →
      ∀ {q}, SegmentWalk G (blockBase f b + s) q → blockBase f b ∈ q.tail := by
  intro s
  induction s with
  | zero => intro h; omega
  | succ s ih =>
    intro _ hs q hq
    generalize hn : blockBase f b + (s + 1) = n at hq
    cases hq with
    | entry => omega
    | @next src path _ hsrc he =>
      have hsrcEq := segment_edge_into_mid run rows hb (s := s) (by omega) he (by omega)
      subst hsrcEq
      simp only [List.tail_cons]
      rcases Nat.eq_zero_or_pos s with rfl | hpos
      · exact List.mem_of_mem_head? (by simpa using walk_head hsrc)
      · exact List.mem_of_mem_tail (ih hpos (by omega) hsrc)

/-- An entry walk to an exit point extends across the exit. -/
theorem walk_exit (h : VerifiedFacts f) (run : ssa.verify.build_segments f = ok G)
    (rows : RowsFit f.blocks.val) {b r E : Nat} {w : List Nat}
    (hw : SegmentWalk G (rowNode f b r) w) (ex : ExitAt f b r E) :
    SegmentWalk G (blockBase f E) (blockBase f E :: w) :=
  .next hw (exit_edge h run rows ex).2

end Graph

/-! ## Availability on an exit -/

section Exit

variable {f : ssa.SsaFunction} {G : ssa.verify.SegGraph}

theorem row_le_sum {b : Nat} (hb : b < f.blocks.val.length) :
    f.blocks.val[b].instrs.val.length ≤ (f.blocks.val.map fun blk => blk.instrs.val.length).sum :=
  List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem hb, rfl⟩)

/-- Every read the verifier checks is preceded by its definition, at the read's verifier
segment and row. -/
theorem read_precedes (h : VerifiedFacts f) (rows : RowsFit f.blocks.val)
    {G0 : ssa.verify.SegGraph} {defs : ssa.verify.Defs}
    (run : ssa.verify.build_segments f = ok G0) (huses : UsesPrecede f G0 defs)
    {b r : Nat} {v : ssa.ValId} (read : ReadAt f b r v) :
    ∃ (node : Std.U32) (pos : Std.I64), node.val = rowNode f b r ∧ pos.val = (r : Int) ∧
      Precedes f G0 defs v node pos := by
  have spec := build_segments_sound (so_instr_sum_lt rows) run
  have sumLt := so_instr_sum_lt rows
  obtain ⟨hb, hread⟩ := read
  have hb32 : b < 2 ^ 32 := Nat.lt_trans hb h.blocks
  let bU : Std.Usize := UScalar.ofNatCore b (by scalar_tac)
  have hbU : bU.val = b := UScalar.ofNatCore_val_eq ..
  have hbU' : bU.val < f.blocks.val.length := by rw [hbU]; exact hb
  have hbase : ∀ base, alloc.vec.Vec.index_usize G0.base bU = ok base → base.val = blockBase f b := by
    intro base hbs
    obtain ⟨hi, rfl⟩ := index_usize_getElem hbs
    have := spec.base_val bU.val hbU'
    simp only [hbU] at this ⊢
    exact this
  have hle : r ≤ f.blocks.val[b].instrs.val.length := by
    rcases hread with ⟨hr, _⟩ | ⟨hr, _⟩
    · exact Nat.le_of_lt hr
    · exact Nat.le_of_eq hr
  have hsum := row_le_sum hb
  have at_ : ∀ x : Std.Usize, x.val = r → (UScalar.hcast .I64 x : Std.I64).val = (r : Int) := fun x e =>
    (i64_cast_val x (by omega)).trans (by rw [e])
  rcases hread with ⟨hr, uses, hu, hv⟩ | ⟨hr, uses, hu, hv⟩
  · have hrow := row_le_sum hb
    let iU : Std.Usize := UScalar.ofNatCore r (by scalar_tac)
    have hiU : iU.val = r := UScalar.ofNatCore_val_eq ..
    have hiU' : iU.val < f.blocks.val[bU.val].instrs.val.length := by
      simp only [hiU, hbU]; exact hr
    obtain ⟨uses2, base, seg, node, hu2, hbs, hseg, hn, hall⟩ := (huses bU hbU').2 iU hiU'
    have hseq : f.blocks.val[bU.val].instrs.val[iU.val] = f.blocks.val[b].instrs.val[r] := by
      simp only [hbU, hiU]
    rw [hseq, hu] at hu2
    cases Result.ok_injective hu2
    refine ⟨node, _, ?_, at_ iU hiU, hall v hv⟩
    rw [u32_add_val _ _ _ hn, hbase base hbs, spec.seg_of_val bU iU hbU' hiU' seg hseg]
    unfold rowNode
    rw [blockRows_eq hb]
    simp only [hbU, hiU]
  · obtain ⟨uses2, node, hu2, hn, hall⟩ := (huses bU hbU').1
    have hteq : f.blocks.val[bU.val].term = f.blocks.val[b].term := by simp only [hbU]
    rw [hteq, hu] at hu2
    cases Result.ok_injective hu2
    refine ⟨node, _, ?_, at_ (alloc.vec.Vec.len f.blocks.val[bU.val].instrs) ?_, hall v hv⟩
    swap
    · rw [hr]
      simp [alloc.vec.Vec.len, hbU]
    rw [spec.term_node_val bU hbU' node hn]
    unfold rowNode
    rw [blockRows_eq hb, hr]
    simp only [hbU]

/-- Where a definition point sits relative to the rows of its block. -/
theorem defPoint_row (rows : RowsFit f.blocks.val) (run : ssa.verify.build_segments f = ok G)
    {v : ssa.ValId} {l : DefLoc} {n : Nat} {p : Int} (hd : DefPoint f G v l n p) :
    p = -1 ∨ ∃ b i, ∃ hb : b < f.blocks.val.length, ∃ hi : i < f.blocks.val[b].instrs.val.length,
      edgeOf f.blocks.val[b].instrs.val[i] = none ∧ p = i ∧
        n = blockBase f b + segOffset f.blocks.val[b].instrs.val i := by
  have spec := build_segments_sound (so_instr_sum_lt rows) run
  obtain ⟨_, nU, pU, hsite, rfl, rfl⟩ := hd
  cases l with
  | param b =>
    obtain ⟨_, _, _, rfl⟩ := hsite
    left; decide
  | instr b i =>
    obtain ⟨bU, iU, hb, hi, base, segment, rfl, rfl, hbs, hseg, hpos⟩ := hsite
    rcases hpos with ⟨hedge, hn, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
    · right
      refine ⟨bU.val, iU.val, hb, hi, ?_, ?_, ?_⟩
      · have := instr_edge_eq f.blocks.val[bU.val].instrs.val[iU.val]
        rw [hedge] at this; exact (Result.ok_injective this).symm
      · have hsum := so_instr_sum_lt rows
        have hrow := row_le_sum hb
        exact i64_cast_val iU (by omega)
      · obtain ⟨hbl, rfl⟩ := index_usize_getElem hbs
        rw [u32_add_val _ _ _ hn, spec.base_val bU.val hb, spec.seg_of_val bU iU hb hi segment hseg]
    · left; decide

/-- **Values live-in at an exit target are available at the exit point.** In a function with
`VerifiedFacts`, if `(b, r)` exits to `E` (a side exit of row `r`, or a terminator arm with
`r = rows.length`), every value live-in at `E` is available before row `r` of `b` (verifier
segments). Row `r`'s own results are not: a row with an edge defines them at the start of the
next verifier segment.

At an unreachable exit point the conclusion holds vacuously (`PathDom` over no entry walks). A
consumer that needs the value in a runtime state brings its own entry walk to `blockBase f b`
and extends it with `walk_row` (or obtains reachability from the simulated state). -/
theorem exit_reads_available (h : VerifiedFacts f) (run : ssa.verify.build_segments f = ok G)
    (rows : RowsFit f.blocks.val) {b r E : Nat} {v : ssa.ValId}
    (ex : ExitAt f b r E) (live : LiveIn f G E v) : AvailableAt f G b r v := by
  obtain ⟨G0, defs, run0, _, _, huses⟩ := h.dom
  cases Result.ok_injective (run0.symm.trans run)
  obtain ⟨b', r', path, read, walk, avoid⟩ := live
  obtain ⟨node, pos, hnode, -, hv, hp, hsite, hpaths, _⟩ := read_precedes h rows run huses read
  obtain ⟨l, hdef, hsiteAt⟩ := site_loc hsite
  have hdp : DefPoint f G v l defs.node.val[v.val].val defs.pos.val[v.val].val :=
    ⟨hdef, _, _, hsiteAt, rfl, rfl⟩
  have hnot := avoid _ _ _ hdp
  obtain ⟨hE, hedge⟩ := exit_edge h run rows ex
  refine ⟨l, _, _, hdp, ?_, ?_⟩
  · intro w hw
    obtain ⟨q, hq, hmem⟩ := walk_append (.next hw hedge) walk
    rw [← hnode] at hq
    rcases hmem _ (hpaths q hq) with hin | hin
    · exact absurd hin hnot
    · rcases List.mem_cons.mp hin with heq | hin
      · exact absurd (heq ▸ walkFrom_start_mem walk) hnot
      · exact hin
  · intro hsame
    rcases defPoint_row rows run hdp with hneg | ⟨b0, i, hb0, hi, hnone, hpi, hn⟩
    · rw [hneg]; omega
    · rw [hpi]
      -- the exit point lies inside block `b`
      have hb : b < f.blocks.val.length := by
        rcases ex with ⟨hb, _⟩ | ⟨_, hb, _⟩ <;> exact hb
      have hrl : r ≤ f.blocks.val[b].instrs.val.length := by
        rcases ex with ⟨_, hr, _⟩ | ⟨hr, _⟩
        · omega
        · rw [hr, blockRows_eq hb]
      have hsame' : blockBase f b0 + segOffset f.blocks.val[b0].instrs.val i =
          blockBase f b + segOffset f.blocks.val[b].instrs.val r := by
        rw [← hn, hsame]; unfold rowNode; rw [blockRows_eq hb]
      have hbb : b0 = b := block_of_node hb0 hb (segOffset_mono (by omega))
        (segOffset_mono hrl) hsame'
      subst hbb
      have hoff : segOffset f.blocks.val[b0].instrs.val i =
          segOffset f.blocks.val[b0].instrs.val r := by omega
      by_contra hge
      have hri : r ≤ i := by omega
      rcases ex with ⟨_, hr, t, het, _⟩ | ⟨hr, _⟩
      · rcases Nat.eq_or_lt_of_le hri with rfl | hlt
        · rw [hnone] at het; cases het
        · have h1 := segOffset_succ hr
          have h2 := segOffset_mono (instrs := f.blocks.val[b0].instrs.val) (show r + 1 ≤ i by omega)
          unfold segEdgeCount at h1
          rw [het] at h1
          simp at h1
          omega
      · rw [blockRows_eq hb0] at hr
        omega

/-- **Both sides.** For two verified functions whose exit points `(b, rf)` in `f` and `(b, rg)`
in `g` both leave to `E`, a value live-in at `E` on both sides is available at both exit
points. -/
theorem exit_reads_available_both {g : ssa.SsaFunction} {Gf Gg : ssa.verify.SegGraph}
    (hf : VerifiedFacts f) (hg : VerifiedFacts g)
    (runF : ssa.verify.build_segments f = ok Gf) (runG : ssa.verify.build_segments g = ok Gg)
    (rowsF : RowsFit f.blocks.val) (rowsG : RowsFit g.blocks.val)
    {b rf rg E : Nat} {v : ssa.ValId}
    (exF : ExitAt f b rf E) (exG : ExitAt g b rg E)
    (liveF : LiveIn f Gf E v) (liveG : LiveIn g Gg E v) :
    AvailableAt f Gf b rf v ∧ AvailableAt g Gg b rg v :=
  ⟨exit_reads_available hf runF rowsF exF liveF, exit_reads_available hg runG rowsG exG liveG⟩

/-- The verifier's placement of a definition by row `i` of block `b`: at its own segment and
index when the row has no edge, at the start of the next segment (position `-1`) otherwise. -/
theorem defPoint_instr (rows : RowsFit f.blocks.val) (run : ssa.verify.build_segments f = ok G)
    {v : ssa.ValId} {b i n : Nat} {p : Int} (hd : DefPoint f G v (.instr b i) n p) :
    ∃ hb : b < f.blocks.val.length, ∃ hi : i < f.blocks.val[b].instrs.val.length,
      (edgeOf f.blocks.val[b].instrs.val[i] = none ∧ p = i ∧
        n = blockBase f b + segOffset f.blocks.val[b].instrs.val i) ∨
      ((edgeOf f.blocks.val[b].instrs.val[i]).isSome ∧ p = -1 ∧
        n = blockBase f b + segOffset f.blocks.val[b].instrs.val i + 1) := by
  have spec := build_segments_sound (so_instr_sum_lt rows) run
  obtain ⟨_, nU, pU, hsite, rfl, rfl⟩ := hd
  obtain ⟨bU, iU, hb, hi, base, segment, hbU, hiU, hbs, hseg, hpos⟩ := hsite
  subst hbU hiU
  obtain ⟨_, rfl⟩ := index_usize_getElem hbs
  refine ⟨hb, hi, ?_⟩
  have hbase := spec.base_val bU.val hb
  have hsegv := spec.seg_of_val bU iU hb hi segment hseg
  rcases hpos with ⟨hedge, hn, rfl⟩ | ⟨t, cur, hedge, hc, hn, rfl⟩
  · left
    refine ⟨?_, ?_, ?_⟩
    · have := instr_edge_eq f.blocks.val[bU.val].instrs.val[iU.val]
      rw [hedge] at this; exact (Result.ok_injective this).symm
    · have hrow := row_le_sum hb
      have hsum := so_instr_sum_lt rows
      exact i64_cast_val iU (by omega)
    · rw [u32_add_val _ _ _ hn, hbase, hsegv]
  · right
    refine ⟨?_, by decide, ?_⟩
    · have := instr_edge_eq f.blocks.val[bU.val].instrs.val[iU.val]
      rw [hedge] at this; rw [← Result.ok_injective this]; rfl
    · rw [u32_add_val _ _ _ hn, u32_add_val _ _ _ hc, hbase, hsegv]; rfl

/-- In a verified function, every value is defined at most once (the verifier's enumeration of
block parameters and row destinations has no duplicates). -/
theorem nodup_of_verified (h : VerifiedFacts f) (rows : RowsFit f.blocks.val) :
    (f.blocks.val.flatMap BeamcProofs.Opt.FullPassSound.Gvn.verifierBlockDefinitions).Nodup := by
  obtain ⟨G0, defs, run0, hcol, _, _⟩ := h.dom
  exact (BeamcProofs.Opt.FullPassSound.Gvn.collect_defs_layout
    (BeamcProofs.Opt.FullPassSound.Gvn.verifier_definition_nodes_fit run0 (so_instr_sum_lt rows))
    hcol).1

/-- **A definition in the same block comes before the row it is available at.** If `v` is
available before row `r` of a reachable block `b` and defined by row `i` of `b`, then `i < r`.
A shortest entry walk to `b`'s base meets no other segment of `b`; extended along `b` to
`rowNode f b r` it meets only segments of `b` up to row `r`, and the definition point lies on it. -/
theorem avail_same_block_before (h : VerifiedFacts f) (run : ssa.verify.build_segments f = ok G)
    (rows : RowsFit f.blocks.val) {b r i : Nat} {v : ssa.ValId}
    (hb : b < f.blocks.val.length) (hr : r ≤ (blockRows f b).length)
    (reach : ∃ w, SegmentWalk G (blockBase f b) w)
    (av : AvailableAt f G b r v) (def_ : DefinedAt f v.val (.instr b i)) : i < r := by
  obtain ⟨G0, _, run0, _, _, _⟩ := h.dom
  cases Result.ok_injective (run0.symm.trans run)
  have nodup := nodup_of_verified h rows
  obtain ⟨l, n, p, hdp, hdom, hsame⟩ := av
  cases definedAt_unique nodup hdp.1 def_
  obtain ⟨_, hi, hcase⟩ := defPoint_instr rows run hdp
  obtain ⟨w0, hw0⟩ := reach
  obtain ⟨w, hw, hfirst⟩ := walk_first hw0
  obtain ⟨q, hq, hmem⟩ := walk_row_mem run rows hb hw r hr
  rw [blockRows_eq hb] at hr hmem
  have hrow : rowNode f b r = blockBase f b + segOffset f.blocks.val[b].instrs.val r := by
    unfold rowNode; rw [blockRows_eq hb]
  -- the definition's offset in `b`, at most the block's edge count
  obtain ⟨s0, hn, hs0⟩ : ∃ s0, n = blockBase f b + s0 ∧
      s0 ≤ segOffset f.blocks.val[b].instrs.val f.blocks.val[b].instrs.val.length := by
    rcases hcase with ⟨_, _, hn⟩ | ⟨hsome, _, hn⟩
    · exact ⟨_, hn, segOffset_mono (by omega)⟩
    · refine ⟨segOffset f.blocks.val[b].instrs.val i + 1, by rw [hn]; omega, ?_⟩
      have h1 := segOffset_succ hi
      have h2 := segOffset_mono (instrs := f.blocks.val[b].instrs.val) (show i + 1 ≤ f.blocks.val[b].instrs.val.length by omega)
      unfold segEdgeCount at h1
      simp [hsome] at h1
      omega
  have hle : s0 ≤ segOffset f.blocks.val[b].instrs.val r := by
    rcases hmem n (hdom q hq) with hin | ⟨s, hs, hns⟩
    · rcases Nat.eq_zero_or_pos s0 with rfl | hpos
      · exact Nat.zero_le _
      · exfalso
        obtain ⟨r', hr', hwr'⟩ := walk_suffix hw hin
        rw [hn] at hwr'
        have hbt := walk_mid_tail run rows hb s0 hpos hs0 hwr'
        have hhead := walk_head hw
        cases w with
        | nil => simp at hhead
        | cons a wt =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          rcases List.suffix_cons_iff.mp hr' with heq | hsuf
          · subst heq
            have := walk_head hwr'
            simp only [List.head?_cons, Option.some.injEq] at this
            omega
          · exact hfirst (hsuf.subset (List.mem_of_mem_tail hbt))
    · omega
  rcases hcase with ⟨_, hp, hn'⟩ | ⟨_, _, hn'⟩
  · by_contra hge
    have hm := segOffset_mono (instrs := f.blocks.val[b].instrs.val) (show r ≤ i by omega)
    have := hsame (by rw [hrow]; omega)
    omega
  · by_contra hge
    have hm := segOffset_mono (instrs := f.blocks.val[b].instrs.val) (show r ≤ i by omega)
    omega

end Exit

end BeamcProofs.RouteB
