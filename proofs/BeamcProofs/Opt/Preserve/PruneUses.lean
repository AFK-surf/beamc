import BeamcProofs.Opt.Preserve.PruneShape
import BeamcProofs.Opt.Preserve.ScheduleStep
/-
  `remove_unreachable` preserves `VerifiedFacts`, and leaves every block reachable.

  Segment `x` of output block `j` is segment `x` of input block `i = liveIndices[j]`
  (`nodeMap`): renumbering keeps which instructions carry an edge, so segment offsets agree.
  Every output edge is the image of an input edge (`edge_map`, by `segment_edge_cases`), so
  every output walk maps to an input walk. A use in a retained block is reachable
  (`walk_of_reaches`, from block reachability in the deletion graph); its input definition
  lies on the image of an output walk to it, hence in a retained block, and the output
  definition table places it at the preimage node.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem contains_eq)
open BeamcProofs.Ssa
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Opt.Extracted (liveIndices CompactedBlock Reaches reachable_set_correct)
open BeamcProofs.Opt.Extracted.RemoveUnreachable (Layout production_layout index_map
  retained_order)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations verifierBlockDefinitions
  instructionCount)

/-! ### Segment walks from block reachability -/

/-- A correspondence of input block `i` to output block `j` that carries the edges of the
deletion graph. -/
structure BlockRel (f g : ssa.SsaFunction) (graph : alloc.vec.Vec (alloc.vec.Vec Std.U32))
    (R : Nat → Nat → Prop) : Prop where
  bound : ∀ {j i}, R j i → j < g.blocks.val.length ∧ i < f.blocks.val.length
  func : ∀ {j j' i}, R j i → R j' i → j = j'
  entry : ∀ {j}, R j 0 → j = 0
  total : ∀ {i}, Reaches graph i → ∃ j, R j i
  side : ∀ {j i} (h : R j i) (k : Nat) (hk : k < (f.blocks.val[i]'(bound h).2).instrs.val.length)
    (t : ssa.BlockId), edgeOf ((f.blocks.val[i]'(bound h).2).instrs.val[k]'hk) = some t →
    t.val < f.blocks.val.length → Reaches graph t.val →
    ∃ hk' : k < (g.blocks.val[j]'(bound h).1).instrs.val.length, ∃ t' : ssa.BlockId,
      edgeOf ((g.blocks.val[j]'(bound h).1).instrs.val[k]'hk') = some t' ∧ R t'.val t.val
  term : ∀ {j i} (h : R j i) (t : ssa.BlockId), t ∈ termTargets (f.blocks.val[i]'(bound h).2).term →
    t.val < f.blocks.val.length → Reaches graph t.val →
    ∃ t' ∈ termTargets (g.blocks.val[j]'(bound h).1).term, R t'.val t.val

theorem reach_intra {g : ssa.SsaFunction} {G' : ssa.verify.SegGraph}
    (specG : BuildSegmentsSpec g G') {j : Nat} (hj : j < g.blocks.val.length)
    (h : Reachable G' (blockBase g j)) :
    ∀ x, x ≤ segOffset (g.blocks.val[j]'hj).instrs.val (g.blocks.val[j]'hj).instrs.val.length →
      Reachable G' (blockBase g j + x) := by
  intro x
  induction x with
  | zero => intro _; simpa using h
  | succ x ih =>
    intro hx
    have := (ih (by omega)).edge (specG.intra_edge j hj x (by omega))
    rwa [Nat.add_assoc] at this

theorem reaches_lt_of {f : ssa.SsaFunction} {graph : alloc.vec.Vec (alloc.vec.Vec Std.U32)}
    (graphRun : opt.cfg.all_succs f = ok graph) (hn : f.blocks.val.length < 2 ^ 32) {t : Nat}
    (h : Reaches graph t) : t < f.blocks.val.length := by
  obtain ⟨length, records⟩ := FullPassSound.Gvn.production_block_successors graphRun
  cases h with
  | entry h0 => omega
  | next hrow hmem _ =>
    obtain ⟨_, _, members⟩ := records _ _ hrow
    have h1 := ((members _).mp hmem).1
    simp only [UScalar.lt_equiv] at h1
    rw [cast_len_u32 f.blocks hn] at h1
    exact h1

/-- Block reachability in the deletion graph gives segment reachability in the output. -/
theorem walk_of_reaches {f g : ssa.SsaFunction} {graph : alloc.vec.Vec (alloc.vec.Vec Std.U32)}
    {R : Nat → Nat → Prop} (rel : BlockRel f g graph R) (graphRun : opt.cfg.all_succs f = ok graph)
    (hn : f.blocks.val.length < 2 ^ 32) {G' : ssa.verify.SegGraph} (specG : BuildSegmentsSpec g G') :
    ∀ {i}, Reaches graph i → ∀ j (h : R j i) x,
      x ≤ segOffset (g.blocks.val[j]'(rel.bound h).1).instrs.val
        (g.blocks.val[j]'(rel.bound h).1).instrs.val.length →
      Reachable G' (blockBase g j + x) := by
  obtain ⟨_, records⟩ := FullPassSound.Gvn.production_block_successors graphRun
  intro i hr
  induction hr with
  | entry h0 =>
    intro j h x hx
    have e := rel.entry h
    subst e
    exact reach_intra specG _ (by rw [blockBase_zero]; exact ⟨[0], .entry⟩) x hx
  | @next b row t hrow hmem hb ih =>
    intro j h x hx
    apply reach_intra specG (rel.bound h).1 _ x hx
    obtain ⟨blk, hblk, members⟩ := records b row hrow
    obtain ⟨tlt, hedge⟩ := (members t).mp hmem
    have htn : t.val < f.blocks.val.length := by
      simp only [UScalar.lt_equiv] at tlt; rwa [cast_len_u32 f.blocks hn] at tlt
    have hbn : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
    have hblkEq : f.blocks.val[b] = blk := (List.getElem?_eq_some_iff.mp hblk).2
    have hrt : Reaches graph t.val := .next hrow hmem hb
    obtain ⟨jb, hjb⟩ := rel.total hb
    rcases hedge with ⟨inst, hinst, he⟩ | hterm
    · rw [← hblkEq] at hinst
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hinst
      obtain ⟨hk', t', he', hrel⟩ := rel.side hjb k hk t he htn hrt
      have e := rel.func hrel h
      subst e
      have hsrc := ih jb hjb (segOffset (g.blocks.val[jb]'(rel.bound hjb).1).instrs.val k)
        (segOffset_mono (by omega))
      exact hsrc.edge (specG.fail_edge jb _ k hk' t' he' (rel.bound hrel).1)
    · rw [← hblkEq] at hterm
      obtain ⟨t', ht', hrel⟩ := rel.term hjb t hterm htn hrt
      have e := rel.func hrel h
      subst e
      have hsrc := ih jb hjb _ (le_refl _)
      exact hsrc.edge (specG.term_edge jb _ t' ht' (rel.bound hrel).1)

/-! ### The retained-block correspondence -/

variable {f g : ssa.SsaFunction}

theorem Kept.func {layout : Layout f g} {j j' i : Nat} (k1 : Kept layout j i)
    (k2 : Kept layout j' i) : j = j' := by
  obtain ⟨d1, h1, e1⟩ := k1.ids
  obtain ⟨d2, h2, e2⟩ := k2.ids
  cases Option.some.inj (h1.symm.trans h2)
  omega

theorem Kept.full {layout : Layout f g} {j i : Nat} (kp : Kept layout j i) :
    BeamcProofs.Ssa.segOffset (g.blocks.val[j]'kp.hj).instrs.val
        (g.blocks.val[j]'kp.hj).instrs.val.length =
      BeamcProofs.Ssa.segOffset (f.blocks.val[i]'kp.hi).instrs.val
        (f.blocks.val[i]'kp.hi).instrs.val.length := by
  rw [kp.segOffset, kp.len]

theorem _root_.BeamcProofs.Opt.Extracted.RemoveUnreachable.Layout.kept_zero (layout : Layout f g) (h0 : 0 < f.blocks.val.length) : Kept layout 0 0 := by
  obtain ⟨glen, _⟩ := FullPassSound.Gvn.production_block_successors layout.graphRun
  have hr : Reaches layout.graph 0 := .entry (by omega)
  obtain ⟨d, _, hd, kd⟩ := layout.dense_of_reach h0 hr
  obtain ⟨i0, k0⟩ := layout.kept (show 0 < g.blocks.val.length by omega)
  have := (retained_order layout.live f.blocks.val.length kd.live k0.live).mp (Nat.zero_le _)
  have hi0 : i0 = 0 := by omega
  subst hi0
  exact k0

theorem _root_.BeamcProofs.Opt.Extracted.RemoveUnreachable.Layout.blockRel (layout : Layout f g) (hn : f.blocks.val.length < 2 ^ 32)
    (struct : StructOK f) : BlockRel f g layout.graph (Kept layout) where
  bound := fun h => ⟨h.hj, h.hi⟩
  func := fun h1 h2 => Kept.func h1 h2
  entry := fun h => Kept.func h (layout.kept_zero h.hi)
  total := fun hr => by
    obtain ⟨d, _, _, kp⟩ := layout.dense_of_reach (layout.reaches_lt hn hr) hr
    exact ⟨_, kp⟩
  side := by
    intro j i h k hk t he ht hr
    have hk' : k < (g.blocks.val[j]'h.hj).instrs.val.length := by rw [h.len]; exact hk
    obtain ⟨t', he', hid⟩ := (set_edge_facts (h.instr k hk hk')).2.2.1 t he
    obtain ⟨_, kpt⟩ := layout.target_kept ht hr (by simpa using hid)
    exact ⟨hk', t', he', kpt⟩
  term := by
    intro j i h t hm ht hr
    obtain ⟨t', hm', hid⟩ := (remap_term_facts h.term).2.2 t hm
    obtain ⟨_, kpt⟩ := layout.target_kept ht hr (by simpa using hid)
    exact ⟨t', hm', kpt⟩

theorem identRel {graph : alloc.vec.Vec (alloc.vec.Vec Std.U32)}
    (graphRun : opt.cfg.all_succs f = ok graph) (hn : f.blocks.val.length < 2 ^ 32) :
    BlockRel f f graph (fun j i => j = i ∧ i < f.blocks.val.length) where
  bound := fun h => ⟨h.1 ▸ h.2, h.2⟩
  func := fun h1 h2 => h1.1.trans h2.1.symm
  entry := fun h => h.1
  total := fun hr => ⟨_, rfl, reaches_lt_of graphRun hn hr⟩
  side := by
    intro j i h k hk t he ht _
    obtain ⟨e, _⟩ := h
    subst e
    exact ⟨hk, t, he, rfl, ht⟩
  term := by
    intro j i h t hm ht _
    obtain ⟨e, _⟩ := h
    subst e
    exact ⟨t, hm, rfl, ht⟩

/-! ### The node map -/

/-- Segment `x` of output block `j`. -/
def ValidNode (g : ssa.SsaFunction) (n : Nat) : Prop :=
  ∃ j x, ∃ hj : j < g.blocks.val.length,
    x ≤ segOffset (g.blocks.val[j]'hj).instrs.val (g.blocks.val[j]'hj).instrs.val.length ∧
      n = blockBase g j + x

open Classical in
/-- Output segment `x` of block `j` is input segment `x` of block `liveIndices[j]`. -/
noncomputable def nodeMap (layout : Layout f g) (n : Nat) : Nat :=
  if h : ValidNode g n then
    blockBase f ((liveIndices layout.live f.blocks.val.length).getD (Classical.choose h) 0) +
      Classical.choose (Classical.choose_spec h)
  else n

theorem nodeMap_eq (layout : Layout f g) {j i x : Nat} (kp : Kept layout j i)
    (hx : x ≤ segOffset (g.blocks.val[j]'kp.hj).instrs.val (g.blocks.val[j]'kp.hj).instrs.val.length) :
    nodeMap layout (blockBase g j + x) = blockBase f i + x := by
  have hv : ValidNode g (blockBase g j + x) := ⟨j, x, kp.hj, hx, rfl⟩
  unfold nodeMap
  rw [dif_pos hv]
  obtain ⟨hj', hx', he⟩ := Classical.choose_spec (Classical.choose_spec hv)
  have hjj : j = Classical.choose hv := block_of_node kp.hj hj' hx hx' he
  have hbb := congrArg (blockBase g) hjj
  have hL : (liveIndices layout.live f.blocks.val.length).getD (Classical.choose hv) 0 = i := by
    rw [← hjj, List.getD_eq_getElem?_getD, kp.live, Option.getD_some]
  rw [hL]
  omega

theorem nodeMap_inj (layout : Layout f g) {j1 i1 x1 j2 i2 x2 : Nat} (k1 : Kept layout j1 i1)
    (k2 : Kept layout j2 i2)
    (hx1 : x1 ≤ segOffset (g.blocks.val[j1]'k1.hj).instrs.val (g.blocks.val[j1]'k1.hj).instrs.val.length)
    (hx2 : x2 ≤ segOffset (g.blocks.val[j2]'k2.hj).instrs.val (g.blocks.val[j2]'k2.hj).instrs.val.length)
    (h : blockBase f i1 + x1 = blockBase f i2 + x2) : j1 = j2 ∧ x1 = x2 := by
  rw [k1.full] at hx1
  rw [k2.full] at hx2
  have hi := block_of_node k1.hi k2.hi hx1 hx2 h
  subst hi
  have hj := Kept.func k1 k2
  exact ⟨hj, by omega⟩

/-- Every output edge is the image of an input edge. -/
theorem edge_map (layout : Layout f g) (hn : f.blocks.val.length < 2 ^ 32) (struct : StructOK f)
    {G G' : ssa.verify.SegGraph} (specF : BuildSegmentsSpec f G)
    (runG : ssa.verify.build_segments g = ok G') (rowsG : RowsFit g.blocks.val) {a b : Nat}
    (he : SegmentEdge G' a b) : SegmentEdge G (nodeMap layout a) (nodeMap layout b) := by
  obtain ⟨j, hj, ⟨s, hs, ha, hb⟩ | ⟨k, hk, t', he', ht', ha, hb⟩ | ⟨t', hm, ht', ha, hb⟩⟩ :=
    segment_edge_edgeCase runG rowsG he
  · obtain ⟨i, kp⟩ := layout.kept hj
    subst ha hb
    rw [nodeMap_eq layout kp (le_of_lt hs),
      show blockBase g j + s + 1 = blockBase g j + (s + 1) by omega,
      nodeMap_eq layout kp hs]
    have := specF.intra_edge i kp.hi s (by rw [← kp.full]; exact hs)
    rwa [Nat.add_assoc] at this
  · obtain ⟨i, kp⟩ := layout.kept hj
    have hkf : k < (f.blocks.val[i]'kp.hi).instrs.val.length := by rw [← kp.len]; exact hk
    obtain ⟨_, hnone, hsome, _⟩ := set_edge_facts (kp.instr k hkf hk)
    cases hfe : edgeOf ((f.blocks.val[i]'kp.hi).instrs.val[k]'hkf) with
    | none =>
      rw [hnone hfe, hfe] at he'
      cases he'
    | some t =>
      obtain ⟨t'', he'', hid⟩ := hsome t hfe
      rw [he'] at he''
      cases he''
      obtain ⟨htn, _⟩ := (struct.2 i kp.hi).2 k hkf t hfe
      have hrt := layout.side_reach hn kp.hi kp.reach hkf hfe htn
      obtain ⟨_, kpt⟩ := layout.target_kept htn hrt (by simpa using hid)
      subst ha hb
      rw [nodeMap_eq layout kp (segOffset_mono (by omega)), kp.segOffset,
        show blockBase g t'.val = blockBase g t'.val + 0 from rfl,
        nodeMap_eq layout kpt (Nat.zero_le _)]
      exact specF.fail_edge i kp.hi k hkf t hfe htn
  · obtain ⟨i, kp⟩ := layout.kept hj
    obtain ⟨y, hy, hid⟩ := (remap_term_facts kp.term).2.1 t' hm
    have hyn := termTargets_lt (struct.2 i kp.hi).1 hy
    have hry := layout.term_reach hn kp.hi kp.reach hy hyn
    obtain ⟨_, kpt⟩ := layout.target_kept hyn hry (by simpa using hid)
    subst ha hb
    rw [nodeMap_eq layout kp (le_refl _), kp.full,
      show blockBase g t'.val = blockBase g t'.val + 0 from rfl,
      nodeMap_eq layout kpt (Nat.zero_le _)]
    exact specF.term_edge i kp.hi y hy hyn

theorem dst_valid {G' : ssa.verify.SegGraph} (runG : ssa.verify.build_segments g = ok G')
    (rowsG : RowsFit g.blocks.val) {a b : Nat} (he : SegmentEdge G' a b) : ValidNode g b := by
  obtain ⟨j, hj, ⟨s, hs, ha, hb⟩ | ⟨k, hk, t', he', ht', ha, hb⟩ | ⟨t', hm, ht', ha, hb⟩⟩ :=
    segment_edge_edgeCase runG rowsG he
  · exact ⟨j, s + 1, hj, hs, by omega⟩
  · exact ⟨t'.val, 0, ht', Nat.zero_le _, by omega⟩
  · exact ⟨t'.val, 0, ht', Nat.zero_le _, by omega⟩

theorem walk_valid {G' : ssa.verify.SegGraph} (runG : ssa.verify.build_segments g = ok G')
    (rowsG : RowsFit g.blocks.val) (hm : 0 < g.blocks.val.length) {n : Nat} {path : List Nat}
    (hw : SegmentWalk G' n path) : ∀ y ∈ path, ValidNode g y := by
  induction hw with
  | entry =>
    intro y hy
    simp at hy
    subst hy
    exact ⟨0, 0, hm, Nat.zero_le _, by rw [blockBase_zero]⟩
  | next _ he ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact dst_valid runG rowsG he
    · exact ih y hy

theorem walk_map (layout : Layout f g) (hn : f.blocks.val.length < 2 ^ 32) (struct : StructOK f)
    {G G' : ssa.verify.SegGraph} (specF : BuildSegmentsSpec f G)
    (runG : ssa.verify.build_segments g = ok G') (rowsG : RowsFit g.blocks.val) {n : Nat}
    {path : List Nat} (hw : SegmentWalk G' n path) :
    SegmentWalk G (nodeMap layout n) (path.map (nodeMap layout)) := by
  induction hw with
  | entry =>
    have k00 := layout.kept_zero struct.1.1
    have h0 := nodeMap_eq layout k00 (x := 0) (Nat.zero_le _)
    simp only [blockBase_zero, Nat.add_zero] at h0
    simp only [List.map_cons, List.map_nil, h0]
    exact .entry
  | next _ he ih =>
    simp only [List.map_cons] at ih ⊢
    exact .next ih (edge_map layout hn struct specF runG rowsG he)

/-! ### Definitions in retained blocks -/

/-- The location of a definition of input block `i` in output block `j`. -/
def mapLocTo (j : Nat) : DefLoc → DefLoc
  | .param _ => .param j
  | .instr _ k => .instr j k

theorem mapLocTo_block (j : Nat) (l : DefLoc) : (mapLocTo j l).block = j := by
  cases l <;> rfl

theorem defined_map {layout : Layout f g} {j i : Nat} (kp : Kept layout j i) {v : Nat} {l : DefLoc}
    (hl : l.block = i) (h : DefinedAt f v l) : DefinedAt g v (mapLocTo j l) := by
  cases l with
  | param b =>
    simp only [DefLoc.block] at hl
    subst hl
    obtain ⟨_, x, hx, e⟩ := h
    exact ⟨kp.hj, x, by rw [kp.params]; exact hx, e⟩
  | instr b k =>
    simp only [DefLoc.block] at hl
    subst hl
    obtain ⟨_, hk, x, hx, e⟩ := h
    have hk' : k < (g.blocks.val[j]'kp.hj).instrs.val.length := by rw [kp.len]; exact hk
    exact ⟨kp.hj, hk', x, by rw [set_edge_dests (kp.instr k hk hk')]; exact hx, e⟩

theorem locOffset_map {layout : Layout f g} {j i : Nat} (kp : Kept layout j i) {l : DefLoc}
    (hl : l.block = i) : locOffset g (mapLocTo j l) = locOffset f l := by
  cases l with
  | param b => rfl
  | instr b k =>
    simp only [DefLoc.block] at hl
    subst hl
    simp only [mapLocTo, locOffset, List.getElem?_eq_getElem kp.hj, List.getElem?_eq_getElem kp.hi,
      Option.map_some, Option.getD_some]
    exact kp.segOffset (k + 1)

theorem site_pos_map {layout : Layout f g} {G G' : ssa.verify.SegGraph}
    (specF : BuildSegmentsSpec f G) (specG : BuildSegmentsSpec g G') (rowsF : RowsFit f.blocks.val)
    (rowsG : RowsFit g.blocks.val) {j i : Nat} (kp : Kept layout j i) {v : Nat} {l : DefLoc}
    (hl : l.block = i) (hdf : DefinedAt f v l) {n1 n2 : Std.U32} {p1 p2 : Std.I64}
    (hsf : SiteAt f G l n1 p1) (hsg : SiteAt g G' (mapLocTo j l) n2 p2) : p2.val = p1.val := by
  cases l with
  | param b =>
    simp only [DefLoc.block] at hl
    subst hl
    rw [(site_param_vals specG hsg kp.hj).2, (site_param_vals specF hsf kp.hi).2]
  | instr b k =>
    simp only [DefLoc.block] at hl
    subst hl
    obtain ⟨_, hk, _, hp1⟩ := site_instr_vals specF rowsF hsf
    obtain ⟨_, hk', _, hp2⟩ := site_instr_vals specG rowsG hsg
    rw [hp1, hp2]
    have hc := segEdgeCount_set (kp.instr k hk hk')
    unfold segEdgeCount at hc
    split_ifs at hc ⊢ <;> first | rfl | omega

/-! ### One use -/

theorem prune_precedes (layout : Layout f g) (hn : f.blocks.val.length < 2 ^ 32)
    (struct : StructOK f) {G G' : ssa.verify.SegGraph}
    (runF : ssa.verify.build_segments f = ok G) (runG : ssa.verify.build_segments g = ok G')
    (rowsF : RowsFit f.blocks.val) (rowsG : RowsFit g.blocks.val) {defs defs' : ssa.verify.Defs}
    (sound' : DefTableSound defs' (SsaDefSite g G'))
    (nodup' : (g.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (complete' : ∀ x ∈ g.blocks.val.flatMap verifierBlockDefinitions,
      ∃ node, defs'.node.val[x.val]? = some node ∧ node ≠ ssa.verify.NONE)
    {j i : Nat} (kp : Kept layout j i) {kk : Nat}
    (hkk : kk ≤ (f.blocks.val[i]'kp.hi).instrs.val.length)
    {v : ssa.ValId} {n n' : Std.U32} {p : Std.I64}
    (hnv : n.val = blockBase f i + segOffset (f.blocks.val[i]'kp.hi).instrs.val kk)
    (hnv' : n'.val = blockBase g j + segOffset (g.blocks.val[j]'kp.hj).instrs.val kk)
    (hf : Precedes f G defs v n p) : Precedes g G' defs' v n' p := by
  have specF := build_segments_sound (so_instr_sum_lt rowsF) runF
  have specG := build_segments_sound (so_instr_sum_lt rowsG) runG
  have rel := layout.blockRel hn struct
  have hm : 0 < g.blocks.val.length := (layout.kept_zero struct.1.1).hj
  obtain ⟨hv, hp, site, paths, order⟩ := hf
  obtain ⟨lf, hdf, hsf⟩ := site_loc site
  -- a walk to the use
  have hkk' : kk ≤ (g.blocks.val[j]'kp.hj).instrs.val.length := by rw [kp.len]; exact hkk
  have hxu : segOffset (g.blocks.val[j]'kp.hj).instrs.val kk ≤
      segOffset (g.blocks.val[j]'kp.hj).instrs.val (g.blocks.val[j]'kp.hj).instrs.val.length :=
    segOffset_mono hkk'
  obtain ⟨W', hW'⟩ := walk_of_reaches rel layout.graphRun hn specG kp.reach j kp _ hxu
  rw [← hnv'] at hW'
  have hφn : nodeMap layout n'.val = n.val := by
    rw [hnv', nodeMap_eq layout kp hxu, hnv, kp.segOffset]
  have hWmap := walk_map layout hn struct specF runG rowsG hW'
  rw [hφn] at hWmap
  obtain ⟨y, hyW, hyφ⟩ := List.mem_map.mp (paths _ hWmap)
  obtain ⟨jy, xy, hjy, hxy, rfl⟩ := walk_valid runG rowsG hm hW' y hyW
  obtain ⟨iy, kpy⟩ := layout.kept hjy
  rw [nodeMap_eq layout kpy hxy] at hyφ
  -- the input definition sits in block `iy`
  obtain ⟨hbf, hdn, hloc, _⟩ := site_node specF rowsF hdf hsf
  have hxyf := hxy
  rw [kpy.full] at hxyf
  have hiy : iy = lf.block := block_of_node kpy.hi hbf hxyf hloc (by omega)
  have hxyl : xy = locOffset f lf := by
    have := congrArg (blockBase f) hiy
    omega
  -- the output table places it at the preimage
  have hdg := defined_map kpy hiy.symm hdf
  obtain ⟨n'', hn'', hne''⟩ := complete' v (definedAt_mem hdg)
  obtain ⟨hlen', hsound'⟩ := sound'
  have hv' : v.val < defs'.node.val.length := (List.getElem?_eq_some_iff.mp hn'').1
  have hvp' : v.val < defs'.pos.val.length := by omega
  have site' := hsound' v.val _ _ hn'' (List.getElem?_eq_getElem hvp') hne''
  obtain ⟨lg, hdg', hsg⟩ := site_loc site'
  obtain rfl := definedAt_unique nodup' hdg' hdg
  have hnode'' : defs'.node.val[v.val] = n'' := (List.getElem?_eq_some_iff.mp hn'').2
  obtain ⟨_, hdn', _, _⟩ := site_node specG rowsG hdg hsg
  rw [mapLocTo_block, locOffset_map kpy hiy.symm, ← hxyl] at hdn'
  have hpos := site_pos_map specF specG rowsF rowsG kpy hiy.symm hdf hsf hsg
  refine ⟨hv', hvp', by rw [hnode'']; exact site', fun path hw => ?_, fun e => ?_⟩
  · have hm2 := walk_map layout hn struct specF runG rowsG hw
    rw [hφn] at hm2
    obtain ⟨z, hz, hzφ⟩ := List.mem_map.mp (paths _ hm2)
    obtain ⟨jz, xz, hjz, hxz, rfl⟩ := walk_valid runG rowsG hm hw z hz
    obtain ⟨iz, kpz⟩ := layout.kept hjz
    rw [nodeMap_eq layout kpz hxz] at hzφ
    obtain ⟨e1, e2⟩ := nodeMap_inj layout kpz kpy hxz hxy (by omega)
    subst e1 e2
    rw [hnode'', hdn']
    exact hz
  · rw [hnode''] at e
    have e2 : n''.val = n'.val := congrArg UScalar.val e
    have hd : defs.node.val[v.val] = n := UScalar.eq_of_val_eq (by
      rw [← hφn, ← e2, hdn', nodeMap_eq layout kpy hxy]; omega)
    rw [hpos]
    exact order hd

/-! ### All uses -/

theorem prune_uses (layout : Layout f g) (hn : f.blocks.val.length < 2 ^ 32)
    (struct : StructOK f) {G G' : ssa.verify.SegGraph}
    (runF : ssa.verify.build_segments f = ok G) (runG : ssa.verify.build_segments g = ok G')
    (rowsF : RowsFit f.blocks.val) (rowsG : RowsFit g.blocks.val) {defs defs' : ssa.verify.Defs}
    (hall : UsesPrecede f G defs)
    (sound' : DefTableSound defs' (SsaDefSite g G'))
    (nodup' : (g.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (complete' : ∀ x ∈ g.blocks.val.flatMap verifierBlockDefinitions,
      ∃ node, defs'.node.val[x.val]? = some node ∧ node ≠ ssa.verify.NONE) :
    UsesPrecede g G' defs' := by
  have specF := build_segments_sound (so_instr_sum_lt rowsF) runF
  have specG := build_segments_sound (so_instr_sum_lt rowsG) runG
  intro bU hbg
  obtain ⟨i, kp0⟩ := layout.kept hbg
  have hiBound : i < 2 ^ UScalarTy.Usize.numBits := by
    have := f.blocks.property; have := kp0.hi; scalar_tac
  let iU : Std.Usize := UScalar.ofNatCore i hiBound
  have hiv : iU.val = i := UScalar.ofNatCore_val_eq hiBound
  have kp : Kept layout bU.val iU.val := hiv ▸ kp0
  have hif : iU.val < f.blocks.val.length := kp.hi
  obtain ⟨hterm, hinstrs⟩ := hall iU hif
  refine ⟨?_, fun kU hk => ?_⟩
  · obtain ⟨uses, node, hu, hnode, hp⟩ := hterm
    obtain ⟨n', hn', hn'v⟩ := term_node_ok runG rowsG bU hbg
    have hnv := specF.term_node_val iU hif node hnode
    refine ⟨uses, n', ?_, hn', fun v hv => ?_⟩
    · rw [(remap_term_facts kp.term).1]; exact hu
    · have hlenEq : alloc.vec.Vec.len (g.blocks.val[bU.val]'hbg).instrs =
          alloc.vec.Vec.len (f.blocks.val[iU.val]'hif).instrs :=
        UScalar.eq_of_val_eq (by simp [kp.len])
      rw [hlenEq]
      exact prune_precedes layout hn struct runF runG rowsF rowsG sound' nodup' complete' kp
        (le_refl _) hnv (by rw [hn'v, kp.len]) (hp v hv)
  · have hkf : kU.val < (f.blocks.val[iU.val]'hif).instrs.val.length := by
      rw [← kp.len]; exact hk
    obtain ⟨uses, base, seg, node, hu, hbase, hseg, hnode, hp⟩ := hinstrs kU hkf
    obtain ⟨base', hbase', hsegs⟩ := collect_defs_segments runG rowsG bU g.blocks.val[bU.val]
      (so_index_usize_ok g.blocks bU hbg)
    obtain ⟨seg', hseg', hfit, _⟩ := hsegs kU _ (so_index_usize_ok _ kU hk)
    obtain ⟨node', hnode', hnode'v⟩ := add_u32_some base' seg' hfit
    refine ⟨uses, base', seg', node', ?_, hbase', hseg', hnode', fun v hv => ?_⟩
    · rw [(set_edge_facts (kp.instr kU.val hkf hk)).2.2.2]; exact hu
    · have bv := specF.base_val iU.val hif
      have bv' := specG.base_val bU.val hbg
      obtain ⟨_, e1⟩ := index_usize_getElem hbase
      obtain ⟨_, e2⟩ := index_usize_getElem hbase'
      have sv := specF.seg_of_val iU kU hif hkf _ hseg
      have sv' := specG.seg_of_val bU kU hbg hk _ hseg'
      have hnv := add_u32_val hnode
      refine prune_precedes layout hn struct runF runG rowsF rowsG sound' nodup' complete' kp
        (le_of_lt hkf) ?_ ?_ (hp v hv)
      · rw [hnv, e1, bv, sv]
      · rw [hnode'v, e2, bv', sv']

/-! ### Structure, reductions and the row budget -/

theorem edgeOK_map {layout : Layout f g} (hvt : g.val_types = f.val_types) {y y' : ssa.BlockId}
    (kp : Kept layout y'.val y.val) {args : List ssa.ValId} (h : EdgeOK f y args) :
    EdgeOK g y' args := by
  obtain ⟨ht, hlen, hty⟩ := h
  refine ⟨kp.hj, by rw [kp.params]; exact hlen, fun k hk hk' => ?_⟩
  have hk'' : k < (f.blocks.val[y.val]'ht).params.val.length := by
    have := kp.params; rw [this] at hk'; exact hk'
  obtain ⟨ha, hp, he⟩ := hty k hk hk''
  have e1 : (g.blocks.val[y'.val]'kp.hj).params.val[k]'hk' =
      (f.blocks.val[y.val]'ht).params.val[k]'hk'' := by
    simp only [kp.params]
  refine ⟨by rw [hvt]; exact ha, by rw [e1, hvt]; exact hp, ?_⟩
  simp only [e1, hvt]
  exact he

theorem termOK_map (layout : Layout f g) (hn : f.blocks.val.length < 2 ^ 32)
    (hvt : g.val_types = f.val_types) {t t' : ssa.SsaTerm}
    (run : ssa.verify.remap_term t layout.ids.deref = ok t') (h : TermOK f t)
    (reach : ∀ y ∈ termTargets t, Reaches layout.graph y.val) : TermOK g t' := by
  have kept : ∀ {y y' : ssa.BlockId} {args : List ssa.ValId}, EdgeOK f y args →
      y ∈ termTargets t → layout.ids.deref.val[y.val]? = some y' → EdgeOK g y' args := by
    intro y y' args he hm hid
    obtain ⟨_, kpt⟩ := layout.target_kept he.1 (reach y hm) (by simpa using hid)
    exact edgeOK_map hvt kpt he
  cases t with
  | Jump old args =>
    obtain ⟨new, hid, rfl⟩ := BeamcProofs.Opt.Extracted.LiftEdges.remap_jump run
    exact kept h (by simp [termTargets]) hid
  | Branch c a aa b ba =>
    obtain ⟨na, nb, ha, hb, rfl⟩ := BeamcProofs.Opt.Extracted.LiftEdges.remap_branch run
    obtain ⟨⟨hc, hcb⟩, ea, eb⟩ := h
    refine ⟨⟨by rw [hvt]; exact hc, by simp only [hvt]; exact hcb⟩,
      kept ea (by simp [termTargets]) ha, kept eb (by simp [termTargets]) hb⟩
  | Switch v k cases d da =>
    obtain ⟨updated, nd, rfl, hd, hlen, hcases⟩ := BeamcProofs.Opt.Extracted.LiftEdges.remap_switch run
    obtain ⟨hcs, hdef⟩ := h
    refine ⟨fun c hc => ?_, kept hdef (by simp [termTargets]) hd⟩
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hc
    have hi : i < cases.val.length := by omega
    obtain ⟨rw', hrw, hrel, hid⟩ := hcases i _ (List.getElem?_eq_getElem hi)
    rw [List.getElem?_eq_getElem hi'] at hrw
    cases Option.some.inj hrw
    have hargs : (updated.val[i]'hi').args = (cases.val[i]'hi).args := by rw [hrel]
    rw [hargs]
    exact kept (hcs _ (List.getElem_mem hi))
      (by simp [termTargets]; exact .inl ⟨_, List.getElem_mem hi, rfl⟩) hid
  | _ =>
    simp only [ssa.verify.remap_term] at run
    cases Result.ok_injective run
    trivial

theorem _root_.BeamcProofs.Opt.Extracted.RemoveUnreachable.Layout.struct (layout : Layout f g) (hn : f.blocks.val.length < 2 ^ 32)
    (hs : StructOK f) : StructOK g := by
  have hvt : g.val_types = f.val_types := by have := congrArg ssa.SsaFunction.val_types layout.shape; exact this
  have hpt : g.param_types = f.param_types := by have := congrArg ssa.SsaFunction.param_types layout.shape; exact this
  have har : g.arity = f.arity := by have := congrArg ssa.SsaFunction.arity layout.shape; exact this
  obtain ⟨⟨h0, _, hpar, hptl, hty⟩, hblocks⟩ := hs
  have k00 := layout.kept_zero h0
  refine ⟨⟨k00.hj, fun b hb => (Classical.choose_spec (layout.kept hb)).id, ?_, ?_, ?_⟩,
    fun b hb => ?_⟩
  · rw [k00.params, har]; exact hpar
  · rw [hpt, har]; exact hptl
  · intro k hk hk'
    have hk1 : k < (f.blocks.val[0]'h0).params.val.length := by
      have := k00.params; rw [this] at hk; exact hk
    have hk2 : k < f.param_types.val.length := by rw [← hpt]; exact hk'
    obtain ⟨hv, he⟩ := hty k hk1 hk2
    have e1 : (g.blocks.val[0]'k00.hj).params.val[k]'hk = (f.blocks.val[0]'h0).params.val[k]'hk1 := by
      simp only [k00.params]
    refine ⟨by rw [e1, hvt]; exact hv, ?_⟩
    simp only [e1, hvt, hpt]
    exact he
  · obtain ⟨i, kp⟩ := layout.kept hb
    refine ⟨termOK_map layout hn hvt kp.term (hblocks i kp.hi).1 (fun y hy =>
      layout.term_reach hn kp.hi kp.reach hy (termTargets_lt (hblocks i kp.hi).1 hy)), ?_⟩
    intro k hk t' he'
    have hkf : k < (f.blocks.val[i]'kp.hi).instrs.val.length := by rw [← kp.len]; exact hk
    obtain ⟨_, hnone, hsome, _⟩ := set_edge_facts (kp.instr k hkf hk)
    cases hfe : edgeOf ((f.blocks.val[i]'kp.hi).instrs.val[k]'hkf) with
    | none =>
      rw [hnone hfe, hfe] at he'
      cases he'
    | some t =>
      obtain ⟨t'', he'', hid⟩ := hsome t hfe
      rw [he'] at he''
      cases he''
      obtain ⟨htn, hpe⟩ := (hblocks i kp.hi).2 k hkf t hfe
      have hrt := layout.side_reach hn kp.hi kp.reach hkf hfe htn
      obtain ⟨hd, kpt⟩ := layout.target_kept htn hrt (by simpa using hid)
      exact ⟨hd, by rw [kpt.params]; exact hpe⟩

theorem _root_.BeamcProofs.Opt.Extracted.RemoveUnreachable.Layout.posCert (layout : Layout f g) (hn : f.blocks.val.length < 2 ^ 32)
    (hs : StructOK f) {pos : List Std.U32} (hp : PosCert f pos) :
    PosCert g ((liveIndices layout.live f.blocks.val.length).map (fun i => pos.getD i 0#u32)) := by
  have hLlen : (liveIndices layout.live f.blocks.val.length).length = g.blocks.val.length :=
    layout.rows.length_eq
  have posAt : ∀ {j i} (kp : Kept layout j i) (hpi : i < pos.length)
      (h : j < ((liveIndices layout.live f.blocks.val.length).map (fun i => pos.getD i 0#u32)).length),
      ((liveIndices layout.live f.blocks.val.length).map (fun i => pos.getD i 0#u32))[j]'h =
        pos[i]'hpi := by
    intro j i kp hpi h
    have hL : (liveIndices layout.live f.blocks.val.length)[j]'(by simpa using h) = i :=
      (List.getElem?_eq_some_iff.mp kp.live).2
    simp only [List.getElem_map, hL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpi,
      Option.getD_some]
  intro j hj
  obtain ⟨i, kp⟩ := layout.kept hj
  obtain ⟨hpi, hne, s, ⟨first, hfirst, hcharge, hedges, hterm⟩, hord⟩ := hp i kp.hi
  have hjp : j < ((liveIndices layout.live f.blocks.val.length).map (fun i => pos.getD i 0#u32)).length := by
    simp [hLlen, hj]
  refine ⟨hjp, by rw [posAt kp hpi]; exact hne,
    s.filterMap (fun t => if bmem layout.live t.val then layout.ids.val[t.val]? else none),
    ⟨first, by rw [kp.len]; exact hfirst, fun hr => ?_, fun k hk hkf t' he' => ?_,
      fun heq t' ht' => ?_⟩, fun t' ht' htm => ?_⟩
  · have hr' : first < (f.blocks.val[i]'kp.hi).instrs.val.length := by rw [← kp.len]; exact hr
    obtain ⟨c, hc, hpos⟩ := hcharge hr'
    have hnone : edgeOf ((f.blocks.val[i]'kp.hi).instrs.val[first]'hr') = none := by
      rw [hc]; rfl
    rw [(set_edge_facts (kp.instr first hr' hr)).2.1 hnone]
    exact ⟨c, hc, hpos⟩
  · have hkf' : k < (f.blocks.val[i]'kp.hi).instrs.val.length := by rw [← kp.len]; exact hk
    obtain ⟨_, hnone, hsome, _⟩ := set_edge_facts (kp.instr k hkf' hk)
    cases hfe : edgeOf ((f.blocks.val[i]'kp.hi).instrs.val[k]'hkf') with
    | none =>
      rw [hnone hfe, hfe] at he'
      cases he'
    | some t =>
      obtain ⟨t'', he'', hid⟩ := hsome t hfe
      rw [he'] at he''
      cases he''
      obtain ⟨htn, _⟩ := (hs.2 i kp.hi).2 k hkf' t hfe
      have hrt := layout.side_reach hn kp.hi kp.reach hkf' hfe htn
      have hlive := (layout.reach t.val).mpr hrt
      refine List.mem_filterMap.mpr ⟨t, hedges k hkf' hkf t hfe, ?_⟩
      simp only [hlive, ↓reduceIte]
      simpa using hid
  · obtain ⟨y, hy, hid⟩ := (remap_term_facts kp.term).2.1 t' ht'
    have hyn := termTargets_lt (hs.2 i kp.hi).1 hy
    have hry := layout.term_reach hn kp.hi kp.reach hy hyn
    have hlive := (layout.reach y.val).mpr hry
    refine List.mem_filterMap.mpr ⟨y, hterm (by rw [heq, kp.len]) y hy, ?_⟩
    simp only [hlive, ↓reduceIte]
    simpa using hid
  · obtain ⟨t, hts, hmap⟩ := List.mem_filterMap.mp ht'
    by_cases hlive : bmem layout.live t.val = true
    · simp only [hlive, ↓reduceIte] at hmap
      have hrt := (layout.reach t.val).mp hlive
      have htn := layout.reaches_lt hn hrt
      obtain ⟨_, kpt⟩ := layout.target_kept htn hrt hmap
      obtain ⟨htp, hlt⟩ := hord t hts htn
      have htp' : t'.val < ((liveIndices layout.live f.blocks.val.length).map
          (fun i => pos.getD i 0#u32)).length := by simp [hLlen, htm]
      refine ⟨htp', ?_⟩
      rw [posAt kp hpi, posAt kpt htp]
      exact hlt
    · simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hmap
      cases hmap

/-! ### The edge list fits -/

theorem remap_targets_length {t t' : ssa.SsaTerm} {ids : Slice U32}
    (h : ssa.verify.remap_term t ids = ok t') : (termTargets t').length = (termTargets t).length := by
  cases t with
  | Jump old args =>
    obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Extracted.LiftEdges.remap_jump h; rfl
  | Branch c a aa b ba =>
    obtain ⟨_, _, _, _, rfl⟩ := BeamcProofs.Opt.Extracted.LiftEdges.remap_branch h; rfl
  | Switch v k cases d da =>
    obtain ⟨updated, nd, rfl, _, hlen, _⟩ := BeamcProofs.Opt.Extracted.LiftEdges.remap_switch h
    simp [termTargets, hlen]
  | _ =>
    simp only [ssa.verify.remap_term] at h
    cases Result.ok_injective h
    rfl

theorem edgeCost_sum {nb : Nat} : ∀ {l : List ssa.BlockId}, (∀ t ∈ l, t.val < nb) →
    (l.map (edgeCost nb)).sum = 2 * l.length
  | [], _ => rfl
  | t :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [edgeCost_sum (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp [edgeCost, h t (List.mem_cons_self ..)]
    omega

theorem termCost_sum {nb : Nat} : ∀ {l : List ssa.BlockId}, (∀ t ∈ l, t.val < nb) →
    (l.map (termCost nb)).sum = l.length
  | [], _ => rfl
  | t :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [termCost_sum (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp [termCost, h t (List.mem_cons_self ..)]
    omega

/-- A block of a structurally sound function lists two slots per edge-carrying instruction
and one per terminator target. -/
theorem blockCount_struct {f : ssa.SsaFunction} (hs : StructOK f) {b : Nat}
    (hb : b < f.blocks.val.length) :
    blockCount f.blocks.val.length (f.blocks.val[b]'hb) =
      2 * ((f.blocks.val[b]'hb).instrs.val.filterMap edgeOf).length +
        (termTargets (f.blocks.val[b]'hb).term).length := by
  unfold blockCount
  rw [edgeCost_sum, termCost_sum]
  · exact fun t ht => termTargets_lt (hs.2 b hb).1 ht
  · intro t ht
    obtain ⟨ins, hins, he⟩ := List.mem_filterMap.mp ht
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hins
    exact ((hs.2 b hb).2 k hk t he).1

theorem slistCount_eq (blocks : List ssa.SsaBlock) :
    slistCount blocks = (blocks.map (blockCount blocks.length)).sum := by
  simp [slistCount, countPrefix]

theorem _root_.BeamcProofs.Opt.Extracted.RemoveUnreachable.Layout.slist_le (layout : Layout f g) (hs : StructOK f) (hsg : StructOK g) :
    slistCount g.blocks.val ≤ slistCount f.blocks.val := by
  rw [slistCount_eq, slistCount_eq]
  have hmap : g.blocks.val.map (blockCount g.blocks.val.length) =
      (liveIndices layout.live f.blocks.val.length).map
        (fun i => (f.blocks.val[i]?.map (blockCount f.blocks.val.length)).getD 0) := by
    apply List.ext_getElem (by simp [layout.rows.length_eq])
    intro j h1 h2
    simp only [List.getElem_map]
    have hj : j < g.blocks.val.length := by simpa using h1
    obtain ⟨i, kp⟩ := layout.kept hj
    have hL : (liveIndices layout.live f.blocks.val.length)[j]'(by simpa using h2) = i :=
      (List.getElem?_eq_some_iff.mp kp.live).2
    simp only [hL, List.getElem?_eq_getElem kp.hi, Option.map_some, Option.getD_some]
    rw [blockCount_struct hsg hj, blockCount_struct hs kp.hi, ← segOffset_length_eq,
      ← segOffset_length_eq, kp.full, remap_targets_length kp.term]
  rw [hmap]
  refine le_trans (sublist_sum_le ((liveIndices_sublist _ _).map _)) ?_
  rw [range_map_getD]

/-! ### Fast path: nothing to delete -/

theorem filter_range_full {p : Nat → Bool} {n : Nat} (h : ((List.range n).filter p).length = n) :
    ∀ i < n, p i = true := by
  intro i hi
  have h2 : ((List.range n).filter p).length = (List.range n).length := by simpa using h
  rw [← List.countP_eq_length_filter] at h2
  exact List.countP_eq_length.mp h2 i (List.mem_range.mpr hi)

/-- When `remove_unreachable` returns its input, every block is reachable in the deletion
graph. -/
theorem fast_all_reach {f : ssa.SsaFunction} (run : opt.rewrite.remove_unreachable f = ok f) :
    ∃ graph, opt.cfg.all_succs f = ok graph ∧ ∀ i, i < f.blocks.val.length → Reaches graph i := by
  unfold opt.rewrite.remove_unreachable at run
  obtain ⟨live, hlive, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨initial, hinit, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨mapping, next⟩, hidx, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨graph, hgraph, hreach⟩ := reachable_set_correct hlive
  have resize := alloc.vec.Vec.resize_spec core.clone.CloneU32
    (alloc.vec.Vec.new U32) f.blocks.len 0#u32 rfl
  rw [hinit] at resize
  have initialSize : initial.val.length = f.blocks.len.val := by
    have contents := (WP.spec_ok initial).mp resize
    rw [contents]
    simp [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.resize]
  obtain ⟨_, hcount, _⟩ := index_map initialSize hidx
  have hlen : (liveIndices live f.blocks.val.length).length = f.blocks.val.length := by
    change (if UScalar.cast .Usize next = f.blocks.len then ok f
      else Std.bind (opt.rewrite.remove_unreachable_loop1 live f.blocks.len mapping 0#usize
        f.blocks (alloc.vec.Vec.with_capacity _ (UScalar.cast .Usize next)))
        (fun kept => ok { f with blocks := kept })) = ok f at run
    split at run
    · rename_i heq
      have := congrArg UScalar.val heq
      rw [cast_usize] at this
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this hcount
      omega
    · rw [bind_eq_ok] at run
      obtain ⟨kept, hkept, run⟩ := run
      have hb := congrArg ssa.SsaFunction.blocks (Result.ok_injective run)
      have := (Extracted.compact_live_blocks _ _ _ _ _ hkept).length_eq
      simp only at hb
      rw [hb] at this
      exact this
  refine ⟨graph, hgraph, fun i hi => (hreach i).mp (filter_range_full hlen i hi)⟩

/-! ### The theorems -/

/-- **`remove_unreachable` preserves `VerifiedFacts`** (and the row budget). -/
theorem prune_preserves {f g : ssa.SsaFunction} (h : VerifiedFacts f) (rows : RowsFit f.blocks.val)
    (run : opt.rewrite.remove_unreachable f = ok g) : VerifiedFacts g ∧ RowsFit g.blocks.val := by
  rcases production_layout run with rfl | hne
  · exact ⟨h, rows⟩
  obtain ⟨layout⟩ := hne
  have hn := h.blocks
  obtain ⟨G, defs, runF, hcol, _, hall⟩ := h.dom
  have rowsG := layout.rows_fit rows
  have structG := layout.struct hn h.struct
  have hle := layout.blocks_le
  -- the output's segment graph
  obtain ⟨hnb1, htot1⟩ := build_segments_run_bounds runF rows
  have hslF : slistCount f.blocks.val < 2 ^ 32 := by
    rw [← build_segments_slist_count runF]; exact build_segments_slist_lt runF
  have small := build_segments_small runF
  obtain ⟨G', runG⟩ := build_segments_exists rowsG (by omega)
    (by have := layout.blockSegs_le; omega)
    (fun j hj => by
      obtain ⟨i, kp⟩ := layout.kept hj
      rw [remap_targets_length kp.term]; exact small i kp.hi)
    (lt_of_le_of_lt (layout.slist_le h.struct structG) hslF)
  -- the output's definition table
  have fitsF : instructionCount f.blocks.val < 2 ^ 32 := so_instr_sum_lt rows
  have fitsG : instructionCount g.blocks.val < 2 ^ 32 := so_instr_sum_lt rowsG
  obtain ⟨distinct, inRange⟩ := FullPassSound.Gvn.collect_defs_layout
    (FullPassSound.Gvn.verifier_definition_nodes_fit runF fitsF) hcol
  have sub := layout.defs_sublist
  have distinctG := sub.nodup distinct
  have hvt : g.val_types = f.val_types := by have := congrArg ssa.SsaFunction.val_types layout.shape; exact this
  have inRangeG : ∀ v ∈ g.blocks.val.flatMap verifierBlockDefinitions,
      v.val < g.val_types.val.length := by
    intro v hv
    rw [hvt]
    exact inRange v (sub.subset hv)
  obtain ⟨defs', hcol', complete'⟩ := collect_defs_complete
    (FullPassSound.Gvn.verifier_definition_nodes_fit runG fitsG) (collect_defs_segments runG rowsG)
    distinctG inRangeG
  have sound' := collect_defs_sound g G' defs' hcol'
  refine ⟨⟨structG, by omega, ?_, G', defs', runG, hcol', sound',
    prune_uses layout hn h.struct runF runG rows rowsG hall sound' distinctG complete'⟩, rowsG⟩
  obtain ⟨pos, hp⟩ := h.reds
  exact ⟨_, layout.posCert hn h.struct hp⟩

/-- **After `remove_unreachable`, every block is reachable** in the output's segment graph. -/
theorem prune_reachable {f g : ssa.SsaFunction} (h : VerifiedFacts f) (rows : RowsFit f.blocks.val)
    (run : opt.rewrite.remove_unreachable f = ok g) : AllReachable g := by
  obtain ⟨G', _, runG, _⟩ := (prune_preserves h rows run).1.dom
  refine ⟨G', runG, fun b hb => ?_⟩
  rcases production_layout run with rfl | hne
  · obtain ⟨graph, graphRun, hall⟩ := fast_all_reach run
    have specG := build_segments_sound (so_instr_sum_lt rows) runG
    have := walk_of_reaches (identRel graphRun h.blocks) graphRun h.blocks specG (hall b hb) b
      ⟨rfl, hb⟩ 0 (Nat.zero_le _)
    simpa using this
  · obtain ⟨layout⟩ := hne
    have rowsG := layout.rows_fit rows
    have specG := build_segments_sound (so_instr_sum_lt rowsG) runG
    obtain ⟨i, kp⟩ := layout.kept hb
    have := walk_of_reaches (layout.blockRel h.blocks h.struct) layout.graphRun h.blocks specG
      kp.reach b kp 0 (Nat.zero_le _)
    simpa using this

end BeamcProofs.Opt.Preserve
