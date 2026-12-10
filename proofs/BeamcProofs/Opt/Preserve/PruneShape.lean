import BeamcProofs.Opt.Preserve.PruneSegs
import BeamcProofs.Opt.Preserve.DceFacts
import BeamcProofs.Opt.Preserve.ScheduleDom
import BeamcProofs.Opt.Extracted.RemoveUnreachable
/-
  The block layout after `remove_unreachable`, and the facts that do not involve dominance.

  Output block `j` is input block `i = liveIndices[j]` (a reachable block) with the same
  parameters, the same instructions up to the renumbering of their exception targets, and
  the renumbered terminator (`Kept`). The renumbering sends every reachable target `t` to its
  dense index, whose input block is `t` again (`dense_of_reach`).
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcProofs.Ssa
open BeamcProofs.Opt.Extracted (liveIndices CompactedBlock Reaches)
open BeamcProofs.Opt.Extracted.RemoveUnreachable (Layout optimizer_remap_term
  optimizer_remap_instruction remapped_instruction_rows)
open BeamcProofs.Opt.Extracted.LiftEdges (RemappedInstruction RemappedCase remap_instruction
  remap_jump remap_branch remap_switch)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations verifierBlockDefinitions
  blockSideExit)

/-! ### Renumbering one instruction / terminator -/

theorem set_edge_dests {ins ins' : ssa.SsaInstr} {ids : Slice U32}
    (h : ssa.verify.set_instr_edge ins ids = ok ins') :
    verifierDestinations ins' = verifierDestinations ins := by
  cases ins <;> simp only [ssa.verify.set_instr_edge, lift, bind_ok] at h
  all_goals try split at h
  all_goals first
    | (cases Result.ok_injective h; rfl)
    | (obtain ⟨new, _, r⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective r; rfl)

/-- What renumbering keeps of an instruction. -/
theorem set_edge_facts {ins ins' : ssa.SsaInstr} {ids : Slice U32}
    (h : ssa.verify.set_instr_edge ins ids = ok ins') :
    verifierDestinations ins' = verifierDestinations ins ∧
      (edgeOf ins = none → ins' = ins) ∧
      (∀ t, edgeOf ins = some t → ∃ t', edgeOf ins' = some t' ∧ ids.val[t.val]? = some t') ∧
      (∀ out, ssa.verify.instr_uses ins' out = ssa.verify.instr_uses ins out) := by
  obtain ⟨hedge, _, huses⟩ := remap_instruction h
  refine ⟨set_edge_dests h, fun hn => ?_, fun t ht => ?_, huses⟩
  · rcases hedge with ⟨_, e⟩ | ⟨old, _, h1, _, _⟩
    · exact e
    · rw [instr_edge_eq, hn] at h1; cases Result.ok_injective h1
  · rcases hedge with ⟨h1, _⟩ | ⟨old, new, h1, h2, h3⟩
    · rw [instr_edge_eq, ht] at h1; cases Result.ok_injective h1
    · rw [instr_edge_eq, ht] at h1
      cases Result.ok_injective h1
      rw [instr_edge_eq] at h2
      exact ⟨new, Result.ok_injective h2, h3⟩

theorem segEdgeCount_set {ins ins' : ssa.SsaInstr} {ids : Slice U32}
    (h : ssa.verify.set_instr_edge ins ids = ok ins') : segEdgeCount ins' = segEdgeCount ins := by
  obtain ⟨_, hn, hs, _⟩ := set_edge_facts h
  cases he : edgeOf ins with
  | none => rw [hn he]
  | some t =>
    obtain ⟨t', ht', _⟩ := hs t he
    simp [segEdgeCount, he, ht']

theorem term_uses_loop_congr (c1 c2 : alloc.vec.Vec ssa.SwitchCase)
    (h : c1.val.map (·.args) = c2.val.map (·.args)) (out : alloc.vec.Vec ssa.ValId) (k : Std.Usize) :
    ssa.verify.term_uses_loop c1 out k = ssa.verify.term_uses_loop c2 out k := by
  have hlen : c1.val.length = c2.val.length := by simpa using congrArg List.length h
  have hbody : ∀ o k, ssa.verify.term_uses_loop.body c1 o k = ssa.verify.term_uses_loop.body c2 o k := by
    intro o k
    simp only [ssa.verify.term_uses_loop.body]
    have hl : alloc.vec.Vec.len c1 = alloc.vec.Vec.len c2 := UScalar.eq_of_val_eq (by simp [hlen])
    rw [hl]
    split
    · rename_i hk
      have hk2 : k.val < c2.val.length := by simpa using hk
      have hk1 : k.val < c1.val.length := by omega
      rw [vec_index_ok c1 k hk1, vec_index_ok c2 k hk2]
      have : (c1.val[k.val]'hk1).args = (c2.val[k.val]'hk2).args := by
        have := List.getElem_of_eq h (i := k.val) (by simpa using hk1)
        simpa using this
      simp only [bind_ok, this]
    · rfl
  unfold ssa.verify.term_uses_loop
  simp only [hbody]

/-- What renumbering keeps of a terminator: its uses, and its targets up to the map. -/
theorem remap_term_facts {t t' : ssa.SsaTerm} {ids : Slice U32}
    (h : ssa.verify.remap_term t ids = ok t') :
    (∀ out, ssa.verify.term_uses t' out = ssa.verify.term_uses t out) ∧
      (∀ y' ∈ termTargets t', ∃ y ∈ termTargets t, ids.val[y.val]? = some y') ∧
      (∀ y ∈ termTargets t, ∃ y' ∈ termTargets t', ids.val[y.val]? = some y') := by
  cases t with
  | Jump old args =>
    obtain ⟨new, hid, rfl⟩ := remap_jump h
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro y' hy'; simp [termTargets] at hy'; subst hy'
      exact ⟨old, by simp [termTargets], hid⟩
    · intro y hy; simp [termTargets] at hy; subst hy
      exact ⟨new, by simp [termTargets], hid⟩
  | Branch c a aa b ba =>
    obtain ⟨na, nb, ha, hb, rfl⟩ := remap_branch h
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro y' hy'; simp [termTargets] at hy'
      rcases hy' with rfl | rfl
      · exact ⟨a, by simp [termTargets], ha⟩
      · exact ⟨b, by simp [termTargets], hb⟩
    · intro y hy; simp [termTargets] at hy
      rcases hy with rfl | rfl
      · exact ⟨na, by simp [termTargets], ha⟩
      · exact ⟨nb, by simp [termTargets], hb⟩
  | Switch v k cases d da =>
    obtain ⟨updated, nd, rfl, hd, hlen, hcases⟩ := remap_switch h
    have hrow : ∀ i (hi : i < cases.val.length) (hi' : i < updated.val.length),
        updated.val[i] = { cases.val[i] with target := updated.val[i].target } ∧
          ids.val[(cases.val[i]).target.val]? = some updated.val[i].target := by
      intro i hi hi'
      obtain ⟨rw', hrw, hrel⟩ := hcases i _ (List.getElem?_eq_getElem hi)
      rw [List.getElem?_eq_getElem hi'] at hrw
      cases Option.some.inj hrw
      exact hrel
    have hargs : updated.val.map (·.args) = cases.val.map (·.args) := by
      apply List.ext_getElem (by simp [hlen])
      intro i h1 h2
      simp only [List.getElem_map]
      have := (hrow i (by simpa using h2) (by simpa using h1)).1
      rw [this]
    refine ⟨fun out => ?_, ?_, ?_⟩
    · unfold ssa.verify.term_uses
      simp only [term_uses_loop_congr updated cases hargs]
    · intro y' hy'
      simp only [termTargets, List.mem_append, List.mem_map, List.mem_singleton] at hy'
      rcases hy' with ⟨c', hc', rfl⟩ | rfl
      · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hc'
        have hi : i < cases.val.length := by omega
        exact ⟨(cases.val[i]).target, by simp [termTargets]; exact .inl ⟨_, List.getElem_mem hi, rfl⟩,
          (hrow i hi hi').2⟩
      · exact ⟨d, by simp [termTargets], hd⟩
    · intro y hy
      simp only [termTargets, List.mem_append, List.mem_map, List.mem_singleton] at hy
      rcases hy with ⟨c, hc, rfl⟩ | rfl
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        have hi' : i < updated.val.length := by omega
        exact ⟨(updated.val[i]).target,
          by simp [termTargets]; exact .inl ⟨_, List.getElem_mem hi', rfl⟩, (hrow i hi hi').2⟩
      · exact ⟨nd, by simp [termTargets], hd⟩
  | _ =>
    simp only [ssa.verify.remap_term] at h
    cases Result.ok_injective h
    exact ⟨fun _ => rfl, fun y hy => by simp [termTargets] at hy,
      fun y hy => by simp [termTargets] at hy⟩

/-! ### The retained blocks -/

variable {f g : ssa.SsaFunction}

/-- Output block `j` is the renumbered input block `i`. -/
structure Kept (layout : Layout f g) (j i : Nat) : Prop where
  hj : j < g.blocks.val.length
  hi : i < f.blocks.val.length
  live : (liveIndices layout.live f.blocks.val.length)[j]? = some i
  reach : Reaches layout.graph i
  ids : ∃ d : U32, layout.ids.val[i]? = some d ∧ d.val = j
  params : (g.blocks.val[j]'hj).params = (f.blocks.val[i]'hi).params
  len : (g.blocks.val[j]'hj).instrs.val.length = (f.blocks.val[i]'hi).instrs.val.length
  instr : ∀ k (hk : k < (f.blocks.val[i]'hi).instrs.val.length)
    (hk' : k < (g.blocks.val[j]'hj).instrs.val.length),
    ssa.verify.set_instr_edge ((f.blocks.val[i]'hi).instrs.val[k]'hk) layout.ids.deref =
      ok ((g.blocks.val[j]'hj).instrs.val[k]'hk')
  term : ssa.verify.remap_term (f.blocks.val[i]'hi).term layout.ids.deref =
    ok (g.blocks.val[j]'hj).term
  id : (g.blocks.val[j]'hj).id.val = j

theorem _root_.BeamcProofs.Opt.Extracted.RemoveUnreachable.Layout.kept (layout : Layout f g) {j : Nat} (hj : j < g.blocks.val.length) :
    ∃ i, Kept layout j i := by
  have inList : j < (liveIndices layout.live f.blocks.val.length).length :=
    layout.rows.length_eq.symm ▸ hj
  obtain ⟨i, atIndex⟩ : ∃ i, (liveIndices layout.live f.blocks.val.length)[j]? = some i :=
    ⟨_, List.getElem?_eq_getElem inList⟩
  have hLi : (liveIndices layout.live f.blocks.val.length)[j] = i :=
    (List.getElem?_eq_some_iff.mp atIndex).2
  have related : CompactedBlock f.blocks layout.ids i (g.blocks.val[j]'hj) := by
    have := layout.rows.get inList hj
    simpa only [List.get_eq_getElem, hLi] using this
  obtain ⟨original, sourceAt, atId, params, body, term⟩ := related
  have member := List.mem_filter.mp (List.mem_of_getElem? atIndex)
  have hi : i < f.blocks.val.length := List.mem_range.mp member.1
  have horig : original = f.blocks.val[i] := by
    rw [List.getElem?_eq_getElem hi] at sourceAt; exact (Option.some.inj sourceAt).symm
  subst horig
  obtain ⟨id, mapped, rank⟩ := layout.indexed j i atIndex
  have same : (g.blocks.val[j]'hj).id = id := Option.some.inj (atId.symm.trans mapped)
  obtain ⟨width, rowsR⟩ := remapped_instruction_rows body
  refine ⟨i, hj, hi, atIndex, (layout.reach i).mp member.2, ⟨id, mapped, rank⟩, params, width,
    ?_, ?_, ?_⟩
  · intro k hk hk'
    obtain ⟨updated, placed, step⟩ := rowsR k _ (List.getElem?_eq_getElem hk)
    rw [List.getElem?_eq_getElem hk'] at placed
    cases Option.some.inj placed
    rwa [optimizer_remap_instruction] at step
  · rwa [← optimizer_remap_term]
  · rw [same]; exact rank

theorem Kept.unique {layout : Layout f g} {j i i' : Nat} (k1 : Kept layout j i)
    (k2 : Kept layout j i') : i = i' :=
  Option.some.inj (k1.live.symm.trans k2.live)

/-- Reachable blocks are blocks. -/
theorem _root_.BeamcProofs.Opt.Extracted.RemoveUnreachable.Layout.reaches_lt (layout : Layout f g) (hn : f.blocks.val.length < 2 ^ 32) {t : Nat}
    (h : Reaches layout.graph t) : t < f.blocks.val.length := by
  obtain ⟨length, records⟩ := FullPassSound.Gvn.production_block_successors layout.graphRun
  cases h with
  | entry h0 => omega
  | next hrow hmem _ =>
    obtain ⟨_, _, members⟩ := records _ _ hrow
    have h1 := ((members _).mp hmem).1
    simp only [UScalar.lt_equiv] at h1
    rw [cast_len_u32 f.blocks hn] at h1
    exact h1

/-- A reachable block keeps a dense index, whose output block it is. -/
theorem _root_.BeamcProofs.Opt.Extracted.RemoveUnreachable.Layout.dense_of_reach (layout : Layout f g) {t : Nat} (ht : t < f.blocks.val.length)
    (hr : Reaches layout.graph t) :
    ∃ d : U32, layout.ids.val[t]? = some d ∧ ∃ hd : d.val < g.blocks.val.length, Kept layout d.val t := by
  obtain ⟨dest, output, atL, mapped, placed, _⟩ :=
    layout.retained (List.getElem?_eq_getElem ht) hr
  have hd : dest.val < g.blocks.val.length := (List.getElem?_eq_some_iff.mp placed).1
  obtain ⟨i, kp⟩ := layout.kept hd
  have : i = t := Option.some.inj (kp.live.symm.trans atL)
  subst this
  exact ⟨dest, mapped, hd, kp⟩

/-- The map at a reachable target is its dense index. -/
theorem _root_.BeamcProofs.Opt.Extracted.RemoveUnreachable.Layout.target_kept (layout : Layout f g) {t : Nat} {d : U32} (ht : t < f.blocks.val.length)
    (hr : Reaches layout.graph t) (hid : layout.ids.val[t]? = some d) :
    ∃ hd : d.val < g.blocks.val.length, Kept layout d.val t := by
  obtain ⟨d', hid', hd, kp⟩ := layout.dense_of_reach ht hr
  cases Option.some.inj (hid'.symm.trans hid)
  exact ⟨hd, kp⟩

theorem cast_lt_len (hn : f.blocks.val.length < 2 ^ 32) {t : U32} (ht : t.val < f.blocks.val.length) :
    t < UScalar.cast .U32 (alloc.vec.Vec.len f.blocks) := by
  simp only [UScalar.lt_equiv]; rw [cast_len_u32 f.blocks hn]; exact ht

/-- The exception target of an instruction of a reachable block is reachable. -/
theorem _root_.BeamcProofs.Opt.Extracted.RemoveUnreachable.Layout.side_reach (layout : Layout f g) (hn : f.blocks.val.length < 2 ^ 32) {i : Nat}
    (hi : i < f.blocks.val.length) (hr : Reaches layout.graph i) {k : Nat}
    (hk : k < (f.blocks.val[i]'hi).instrs.val.length) {t : ssa.BlockId}
    (he : edgeOf ((f.blocks.val[i]'hi).instrs.val[k]'hk) = some t)
    (ht : t.val < f.blocks.val.length) : Reaches layout.graph t.val :=
  layout.edge_reachable (List.getElem?_eq_getElem hi) hr (cast_lt_len hn ht)
    (.inl ⟨_, List.getElem_mem hk, he⟩)

theorem _root_.BeamcProofs.Opt.Extracted.RemoveUnreachable.Layout.term_reach (layout : Layout f g) (hn : f.blocks.val.length < 2 ^ 32) {i : Nat}
    (hi : i < f.blocks.val.length) (hr : Reaches layout.graph i) {t : ssa.BlockId}
    (hm : t ∈ termTargets (f.blocks.val[i]'hi).term) (ht : t.val < f.blocks.val.length) :
    Reaches layout.graph t.val :=
  layout.edge_reachable (List.getElem?_eq_getElem hi) hr (cast_lt_len hn ht) (.inr hm)

theorem termTargets_lt {t : ssa.SsaTerm} (h : TermOK f t) {y : ssa.BlockId}
    (hy : y ∈ termTargets t) : y.val < f.blocks.val.length := by
  cases t with
  | Jump a args =>
    simp [termTargets] at hy; subst hy; exact h.1
  | Branch c a aa b ba =>
    simp [termTargets] at hy
    rcases hy with rfl | rfl
    · exact h.2.1.1
    · exact h.2.2.1
  | Switch v k cases d da =>
    simp only [termTargets, List.mem_append, List.mem_map, List.mem_singleton] at hy
    rcases hy with ⟨c, hc, rfl⟩ | rfl
    · exact (h.1 c hc).1
    · exact h.2.1
  | _ => simp [termTargets] at hy

/-! ### Segment offsets and definitions of a retained block -/

theorem Kept.segOffset {layout : Layout f g} {j i : Nat} (kp : Kept layout j i) (k : Nat) :
    BeamcProofs.Ssa.segOffset (g.blocks.val[j]'kp.hj).instrs.val k =
      BeamcProofs.Ssa.segOffset (f.blocks.val[i]'kp.hi).instrs.val k := by
  have hm : (g.blocks.val[j]'kp.hj).instrs.val.map segEdgeCount =
      (f.blocks.val[i]'kp.hi).instrs.val.map segEdgeCount := by
    apply List.ext_getElem (by simp [kp.len])
    intro x h1 h2
    simp only [List.getElem_map]
    exact segEdgeCount_set (kp.instr x (by simpa using h2) (by simpa using h1))
  unfold BeamcProofs.Ssa.segOffset
  rw [List.map_take, List.map_take, hm]

theorem flatMap_congr_map {α γ β : Type} {F : α → List β} {G : γ → List β} :
    ∀ {l1 : List α} {l2 : List γ}, l1.map F = l2.map G → l1.flatMap F = l2.flatMap G
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: xs, b :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.flatMap_cons, h.1, flatMap_congr_map h.2]

theorem Kept.defs {layout : Layout f g} {j i : Nat} (kp : Kept layout j i) :
    verifierBlockDefinitions (g.blocks.val[j]'kp.hj) = verifierBlockDefinitions (f.blocks.val[i]'kp.hi) := by
  unfold verifierBlockDefinitions
  rw [kp.params]
  congr 1
  apply flatMap_congr_map
  apply List.ext_getElem (by simp [kp.len])
  intro x h1 h2
  simp only [List.getElem_map]
  exact set_edge_dests (kp.instr x (by simpa using h2) (by simpa using h1))

/-! ### Sums and definition lists over the retained blocks -/

theorem forall2_map {R : Nat → ssa.SsaBlock → Prop} {β : Type} (F : ssa.SsaBlock → β) (G : Nat → β)
    (hR : ∀ i b, R i b → F b = G i) :
    ∀ {L : List Nat} {gl : List ssa.SsaBlock}, List.Forall₂ R L gl → gl.map F = L.map G := by
  intro L gl h
  induction h with
  | nil => rfl
  | cons hr _ ih => simp only [List.map_cons, hR _ _ hr, ih]

theorem range_map_getD {β : Type} (F : ssa.SsaBlock → β) (d : β) (l : List ssa.SsaBlock) :
    (List.range l.length).map (fun i => (l[i]?.map F).getD d) = l.map F := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  simp at h2
  simp [List.getElem?_eq_getElem h2]

theorem sublist_sum_le {l1 l2 : List Nat} (h : l1.Sublist l2) : l1.sum ≤ l2.sum := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.sum_cons]; omega

theorem liveIndices_sublist (live : opt.util.BitSet) (n : Nat) :
    (liveIndices live n).Sublist (List.range n) := List.filter_sublist

theorem compacted_len {layout : Layout f g} {i : Nat} {b : ssa.SsaBlock}
    (h : CompactedBlock f.blocks layout.ids i b) :
    b.instrs.val.length = ((f.blocks.val[i]?.map (fun blk => blk.instrs.val.length)).getD 0) := by
  obtain ⟨original, sourceAt, _, _, body, _⟩ := h
  rw [sourceAt]
  exact (remapped_instruction_rows body).1

theorem compacted_defs {layout : Layout f g} {i : Nat} {b : ssa.SsaBlock}
    (h : CompactedBlock f.blocks layout.ids i b) :
    verifierBlockDefinitions b = ((f.blocks.val[i]?.map verifierBlockDefinitions).getD []) := by
  obtain ⟨original, sourceAt, _, params, body, _⟩ := h
  rw [sourceAt]
  obtain ⟨width, rowsR⟩ := remapped_instruction_rows body
  simp only [Option.map_some, Option.getD_some]
  unfold verifierBlockDefinitions
  rw [params]
  congr 1
  apply flatMap_congr_map
  apply List.ext_getElem (by simp [width])
  intro x h1 h2
  simp only [List.getElem_map]
  obtain ⟨updated, placed, step⟩ := rowsR x _ (List.getElem?_eq_getElem (by simpa using h2))
  rw [List.getElem?_eq_getElem (by simpa using h1)] at placed
  cases Option.some.inj placed
  rw [optimizer_remap_instruction] at step
  exact set_edge_dests step

/-- The output keeps the row budget. -/
theorem _root_.BeamcProofs.Opt.Extracted.RemoveUnreachable.Layout.rows_fit (layout : Layout f g) (rows : RowsFit f.blocks.val) : RowsFit g.blocks.val := by
  unfold RowsFit at rows ⊢
  have hmap := forall2_map (fun blk => blk.instrs.val.length + 1)
    (fun i => (f.blocks.val[i]?.map (fun blk => blk.instrs.val.length + 1)).getD 0)
    (fun i b h => by
      obtain ⟨original, sourceAt, _, _, body, _⟩ := h
      rw [sourceAt]
      simp only [Option.map_some, Option.getD_some]
      rw [(remapped_instruction_rows body).1]) layout.rows
  rw [hmap]
  refine Nat.lt_of_le_of_lt (sublist_sum_le ((liveIndices_sublist _ _).map _)) ?_
  rw [range_map_getD]
  exact rows

/-- The output defines a sublist of the input's definitions. -/
theorem _root_.BeamcProofs.Opt.Extracted.RemoveUnreachable.Layout.defs_sublist (layout : Layout f g) :
    (g.blocks.val.flatMap verifierBlockDefinitions).Sublist
      (f.blocks.val.flatMap verifierBlockDefinitions) := by
  have hmap := forall2_map verifierBlockDefinitions
    (fun i => (f.blocks.val[i]?.map verifierBlockDefinitions).getD [])
    (fun i b h => compacted_defs h) layout.rows
  rw [flatMap_congr_map hmap]
  have hf : f.blocks.val.flatMap verifierBlockDefinitions =
      (List.range f.blocks.val.length).flatMap
        (fun i => (f.blocks.val[i]?.map verifierBlockDefinitions).getD []) :=
    flatMap_congr_map (by rw [range_map_getD])
  rw [hf]
  exact sublist_flatMap _ (liveIndices_sublist _ _)

theorem _root_.BeamcProofs.Opt.Extracted.RemoveUnreachable.Layout.blocks_le (layout : Layout f g) : g.blocks.val.length ≤ f.blocks.val.length := by
  rw [← layout.rows.length_eq]
  exact (liveIndices_sublist _ _).length_le.trans (by simp)

theorem segCount_eq (b : ssa.SsaBlock) :
    segCount b = (b.instrs.val.map segEdgeCount).sum + 1 := by
  unfold segCount
  rw [← segOffset_length_eq]
  unfold BeamcProofs.Ssa.segOffset
  rw [List.take_length]

/-- The output has no more segments than the input. -/
theorem _root_.BeamcProofs.Opt.Extracted.RemoveUnreachable.Layout.blockSegs_le (layout : Layout f g) :
    blockBase g g.blocks.val.length ≤ blockBase f f.blocks.val.length := by
  rw [← segBase_eq_blockBase, ← segBase_eq_blockBase]
  unfold segBase
  rw [List.take_length, List.take_length]
  have hmap := forall2_map segCount
    (fun i => (f.blocks.val[i]?.map segCount).getD 0)
    (fun i b h => by
      obtain ⟨original, sourceAt, _, _, body, _⟩ := h
      rw [sourceAt]
      obtain ⟨width, rowsR⟩ := remapped_instruction_rows body
      simp only [Option.map_some, Option.getD_some]
      rw [segCount_eq, segCount_eq]
      congr 2
      apply List.ext_getElem (by simp [width])
      intro x h1 h2
      simp only [List.getElem_map]
      obtain ⟨updated, placed, step⟩ := rowsR x _ (List.getElem?_eq_getElem (by simpa using h2))
      rw [List.getElem?_eq_getElem (by simpa using h1)] at placed
      cases Option.some.inj placed
      rw [optimizer_remap_instruction] at step
      exact segEdgeCount_set step) layout.rows
  rw [hmap]
  refine le_trans (sublist_sum_le ((liveIndices_sublist _ _).map _)) ?_
  rw [range_map_getD]

end BeamcProofs.Opt.Preserve
