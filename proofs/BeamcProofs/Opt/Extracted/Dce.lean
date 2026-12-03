import BeamcProofs.Opt.Interf.Base
import BeamcProofs.Opt.EscapeCommon

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Opt.Extracted

open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem contains_eq insert_spec new_spec)
open BeamcProofs.Ssa (bind_eq_ok loop_ind add1_ok vidx_ok push_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

-- The traversal work list can grow even as it makes progress. Reason from
-- successful results using admissibility of the return-value postcondition.
unseal Result in
theorem loop_partial {α β : Type} (body : α → Result (ControlFlow α β))
    (inv : α → Prop) (post : β → Prop)
    (hstep : ∀ x, inv x →
      (∀ y, body x = ok (done y) → post y) ∧
      (∀ x', body x = ok (cont x') → inv x')) :
    ∀ x, inv x → ∀ y, loop body x = ok y → post y := by
  open Lean.Order in
  refine loop.fixpoint_induct body
    (fun go => ∀ x, inv x → ∀ y, go x = ok y → post y) ?_ ?_
  · apply Lean.Order.admissible_pi
    intro x
    apply Lean.Order.admissible_pi
    intro _
    apply Lean.Order.admissible_apply (fun (_ : α) (r : Result β) => ∀ y, r = ok y → post y) x
    intro chain hchain hyp y heq
    exact hyp _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hchain heq) y rfl
  · intro go ih x hx y h
    rw [bind_eq_ok] at h
    obtain ⟨step, hs, hr⟩ := h
    cases step with
    | cont next => exact ih next ((hstep x hx).2 next hs) y hr
    | done out =>
      have : out = y := Result.ok_injective hr
      subst out
      exact (hstep x hx).1 y hs

def pending (st : opt.util.Stack Std.U32) : List Std.U32 :=
  st.items.val.take st.len.val

theorem stack_take_pending {st rest : opt.util.Stack Std.U32} {top : Std.U32}
    (h : opt.util.Stack.take core.marker.CopyU32 st = ok (top, rest)) :
    rest.len.val ≤ rest.items.val.length ∧ pending st = pending rest ++ [top] := by
  unfold opt.util.Stack.take at h
  rw [bind_eq_ok] at h
  obtain ⟨i, hi, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨got, hg, h⟩ := h
  obtain ⟨hlt, rfl⟩ := vidx_ok _ _ _ hg
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hsub := UScalar.sub_equiv st.len 1#usize
  rw [hi] at hsub
  simp only [Result.match.ok] at hsub
  have hs : st.len.val = i.val + 1 := by simpa using hsub.2.1
  refine ⟨Nat.le_of_lt hlt, ?_⟩
  simp only [pending]
  rw [hs, List.take_succ_eq_append_getElem hlt]

theorem stack_push_pending {st out : opt.util.Stack Std.U32} {value : Std.U32}
    (hb : st.len.val ≤ st.items.val.length)
    (h : opt.util.Stack.push core.marker.CopyU32 st value = ok out) :
    out.len.val ≤ out.items.val.length ∧ pending out = pending st ++ [value] := by
  unfold opt.util.Stack.push at h
  rw [bind_eq_ok] at h
  obtain ⟨items, hitems, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨n, hn, h⟩ := h
  have hv := add1_ok _ _ hn
  have he := Result.ok_injective h
  subst out
  simp only [pending]
  split at hitems
  · rw [bind_eq_ok] at hitems
    obtain ⟨⟨got, put⟩, hget, hitems⟩ := hitems
    obtain ⟨hlt, -, rfl⟩ := vidx_mut_ok _ _ _ _ hget
    have hset : st.items.set st.len value = items := Result.ok_injective hitems
    subst items
    rw [alloc.vec.Vec.set_val_eq, List.length_set, hv]
    refine ⟨by omega, ?_⟩
    have hsetlt : st.len.val < (st.items.val.set st.len.val value).length := by simpa using hlt
    rw [List.take_succ_eq_append_getElem hsetlt, List.take_set_of_le (Nat.le_refl _)]
    simp
  · rename_i hge
    have hlen : st.len.val = st.items.val.length := by
      have : st.items.val.length ≤ st.len.val := by simpa using hge
      omega
    rw [push_ok _ _ _ hitems, hv, hlen]
    simp

private abbrev Successors := alloc.vec.Vec (alloc.vec.Vec Std.U32)

/-- Reachability in the actual successor lists emitted by Rust. -/
inductive Reaches (graph : Successors) : Nat → Prop
  | entry : 0 < graph.val.length → Reaches graph 0
  | next {b : Nat} {row : alloc.vec.Vec Std.U32} {t : Std.U32} :
    graph.val[b]? = some row → t ∈ row.val → Reaches graph b → Reaches graph t.val

private structure ReachState (graph : Successors) (seen : opt.util.BitSet)
    (st : opt.util.Stack Std.U32) (active : Option Nat) : Prop where
  sound : ∀ b, bmem seen b = true → Reaches graph b
  queued : ∀ b ∈ pending st, bmem seen b.val = true
  bounded : st.len.val ≤ st.items.val.length
  entry : 0 < graph.val.length → bmem seen 0 = true
  closed : ∀ b, bmem seen b = true →
    (∀ t ∈ pending st, t.val ≠ b) → active ≠ some b →
    ∀ row, graph.val[b]? = some row → ∀ t ∈ row.val, bmem seen t.val = true

private def MarkedPrefix (graph : Successors) (seen : opt.util.BitSet) (node k : Nat) : Prop :=
  ∀ row, graph.val[node]? = some row →
    ∀ j (hj : j < row.val.length), j < k → bmem seen row.val[j].val = true

private theorem explore_row {graph : Successors} {node : Std.Usize}
    {seen seen' : opt.util.BitSet} {st st' : opt.util.Stack Std.U32}
    (hfrom : Reaches graph node.val) (hinv : ReachState graph seen st (some node.val))
    (h : opt.cfg.reachable_set_loop0_loop0 graph seen st node 0#usize = ok (seen', st')) :
    ReachState graph seen' st' none := by
  unfold opt.cfg.reachable_set_loop0_loop0 at h
  refine loop_partial _ (fun (marks, stack, k) =>
    ReachState graph marks stack (some node.val) ∧ MarkedPrefix graph marks node.val k.val)
    (fun (marks, stack) => ReachState graph marks stack none) ?_ _
    ⟨hinv, fun _ _ _ _ hlt => by simp at hlt⟩ _ h
  rintro ⟨marks, stack, k⟩ ⟨hs, hprefix⟩
  constructor
  · intro result hd
    simp only [opt.cfg.reachable_set_loop0_loop0.body] at hd
    rw [bind_eq_ok] at hd
    obtain ⟨row, hrow, hd⟩ := hd
    split at hd
    · simp [bind_eq_ok] at hd
    · rename_i hstop
      simp at hd
      subst result
      refine ⟨hs.sound, hs.queued, hs.bounded, hs.entry, ?_⟩
      intro b hmarked hunqueued _ r hr t ht
      by_cases he : b = node.val
      · subst b
        obtain ⟨hread, he⟩ := vidx_ok _ _ _ hrow
        have hrs : graph.val[node.val]? = some row :=
          (List.getElem?_eq_getElem hread).trans (congrArg some he.symm)
        have hlen : r.val.length ≤ k.val := by
          have : r = row := Option.some.inj (hr.symm.trans hrs)
          simpa [this] using hstop
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
        exact hprefix r hr j hj (by omega)
      · exact hs.closed b hmarked hunqueued (fun hh => he (Option.some.inj hh).symm) r hr t ht
  · intro move hm
    simp only [opt.cfg.reachable_set_loop0_loop0.body] at hm
    rw [bind_eq_ok] at hm
    obtain ⟨row, hrow, hm⟩ := hm
    split at hm
    · rw [bind_eq_ok] at hm
      obtain ⟨t, ht, hm⟩ := hm
      obtain ⟨hfromBound, hr⟩ := vidx_ok _ _ _ hrow
      obtain ⟨htBound, htValue⟩ := vidx_ok _ _ _ ht
      have hrowAt : graph.val[node.val]? = some row :=
        (List.getElem?_eq_getElem hfromBound).trans (congrArg some hr.symm)
      have htReach : Reaches graph t.val := .next hrowAt
        (htValue ▸ List.getElem_mem htBound) hfrom
      obtain ⟨marks', hins, hmem⟩ := insert_spec marks (UScalar.cast .Usize t)
      simp only [lift, bind_ok, hins] at hm
      change Std.bind
        (if !bmem marks (UScalar.cast .Usize t).val then
          opt.util.Stack.push core.marker.CopyU32 stack t else ok stack) _ = _ at hm
      rw [bind_eq_ok] at hm
      obtain ⟨stack', hstack, hm⟩ := hm
      rw [bind_eq_ok] at hm
      obtain ⟨k', hnext, hm⟩ := hm
      simp at hm
      subst move
      have hk := add1_ok _ _ hnext
      have hm' (b : Nat) : bmem marks' b = (bmem marks b || decide (b = t.val)) := by
        simpa using hmem b
      have or_mark {b : Nat} (hb : bmem marks b = true) : bmem marks' b = true := by
        simp [hm', hb]
      have new_mark : bmem marks' t.val = true := by simp [hm']
      have hone : ∀ b, bmem marks' b = true → Reaches graph b := by
        intro b h
        simp only [hm', Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with h | rfl
        · exact hs.sound _ h
        · exact htReach
      have hqueue : stack'.len.val ≤ stack'.items.val.length ∧
          (∀ b ∈ pending stack', bmem marks' b.val = true) ∧
          (∀ b ∈ pending stack, b ∈ pending stack') ∧
          (bmem marks t.val = false → t ∈ pending stack') := by
        split at hstack
        · obtain ⟨hbound, hpush⟩ := stack_push_pending hs.bounded hstack
          refine ⟨hbound, ?_, ?_, fun _ => by simp [hpush]⟩
          · intro b hb
            rw [hpush, List.mem_append] at hb
            rcases hb with hb | hb
            · exact or_mark (hs.queued _ hb)
            · obtain rfl := List.mem_singleton.mp hb
              exact new_mark
          · intro b hb
            simp [hpush, hb]
        · rename_i hseen
          have he := Result.ok_injective hstack
          subst stack'
          refine ⟨hs.bounded, fun b hb => or_mark (hs.queued b hb), fun _ hb => hb, ?_⟩
          intro hf
          exfalso
          apply hseen
          simp [hf]
      obtain ⟨hbound, hqueued, hpersist, hfresh⟩ := hqueue
      refine ⟨⟨hone, hqueued, hbound, fun h => or_mark (hs.entry h), ?_⟩, ?_⟩
      · intro b hb hunqueued hactive r hr s hs'
        have hprev : bmem marks b = true := by
          simp only [hm', Bool.or_eq_true, decide_eq_true_eq] at hb
          rcases hb with hb | rfl
          · exact hb
          · cases hc : bmem marks t.val
            · exact (hunqueued t (hfresh hc) rfl).elim
            · rfl
        exact or_mark (hs.closed b hprev (fun a ha => hunqueued a (hpersist a ha))
          hactive r hr s hs')
      · intro r hr j hj hlt
        have he : r = row := Option.some.inj (hr.symm.trans hrowAt)
        subst r
        by_cases hsame : j = k.val
        · subst j
          simpa only [htValue] using new_mark
        · exact or_mark (hprefix row hr j hj (by omega))
    · simp at hm

private theorem traversal_correct {graph : Successors} {seen result : opt.util.BitSet}
    {st : opt.util.Stack Std.U32} (hinv : ReachState graph seen st none)
    (h : opt.cfg.reachable_set_loop0 graph seen st = ok result) :
    ∀ b, bmem result b = true ↔ Reaches graph b := by
  unfold opt.cfg.reachable_set_loop0 at h
  refine loop_partial _ (fun (marks, stack) => ReachState graph marks stack none)
    (fun marks => ∀ b, bmem marks b = true ↔ Reaches graph b) ?_ _ hinv _ h
  rintro ⟨marks, stack⟩ hs
  constructor
  · intro result' hd
    simp only [opt.cfg.reachable_set_loop0.body, opt.util.Stack.is_empty, bind_ok] at hd
    split at hd
    · rename_i hEmpty
      simp at hd
      subst result'
      have hempty : stack.len = 0#usize := by simpa using hEmpty
      have hpending : pending stack = [] := by simp [pending, hempty]
      intro b
      refine ⟨hs.sound b, ?_⟩
      intro hr
      induction hr with
      | entry h => exact hs.entry h
      | next hrow ht _ ih => exact hs.closed _ ih (by simp [hpending]) (by simp) _ hrow _ ht
    · simp [bind_eq_ok] at hd
  · intro move hm
    simp only [opt.cfg.reachable_set_loop0.body, opt.util.Stack.is_empty, bind_ok] at hm
    split at hm
    · simp at hm
    · rw [bind_eq_ok] at hm
      obtain ⟨⟨top, rest⟩, htake, hm⟩ := hm
      obtain ⟨hbound, hpop⟩ := stack_take_pending htake
      have htop : bmem marks top.val = true := hs.queued top (by simp [hpop])
      have hrest : ReachState graph marks rest (some (UScalar.cast .Usize top).val) := by
        refine ⟨hs.sound, fun b hb => hs.queued b (by simp [hpop, hb]), hbound, hs.entry, ?_⟩
        intro b hb hquee hactive
        apply hs.closed b hb _ (by simp)
        intro t ht
        rw [hpop, List.mem_append] at ht
        rcases ht with ht | ht
        · exact hquee t ht
        · obtain rfl := List.mem_singleton.mp ht
          intro he
          apply hactive
          simpa using he
      change Std.bind (lift (UScalar.cast .Usize top)) _ = _ at hm
      simp only [lift, bind_ok] at hm
      rw [bind_eq_ok] at hm
      obtain ⟨⟨marks', stack'⟩, hscan, hm⟩ := hm
      simp at hm
      subst move
      exact explore_row (by simpa using hs.sound top.val htop) hrest hscan

/-- The extracted traversal returns exactly the vertices reachable in the
successor lists computed by Rust. -/
theorem reachable_set_correct {f : ssa.SsaFunction} {seen : opt.util.BitSet}
    (h : opt.cfg.reachable_set f = ok seen) :
    ∃ graph, opt.cfg.all_succs f = ok graph ∧
      ∀ b, bmem seen b = true ↔ Reaches graph b := by
  unfold opt.cfg.reachable_set at h
  rw [bind_eq_ok] at h
  obtain ⟨graph, hgraph, h⟩ := h
  obtain ⟨empty, hzero, hzeroBits⟩ := new_spec graph.len
  change Std.bind (opt.util.BitSet.new graph.len) _ = _ at h
  rw [hzero, bind_ok] at h
  refine ⟨graph, hgraph, ?_⟩
  split at h
  · rename_i hnonempty
    have hpositive : 0 < graph.val.length := by simpa using hnonempty
    simp only [opt.util.Stack.new, bind_ok] at h
    obtain ⟨initial, hinsert, hb⟩ := insert_spec empty 0#usize
    rw [hinsert, bind_ok] at h
    change Std.bind (opt.util.Stack.push core.marker.CopyU32
      ⟨alloc.vec.Vec.new _, 0#usize⟩ 0#u32) _ = _ at h
    rw [bind_eq_ok] at h
    obtain ⟨stack, hpush, h⟩ := h
    obtain ⟨hbound, hstack⟩ := stack_push_pending (by simp) hpush
    have hpending : pending stack = [0#u32] := by
      rw [hstack]
      simp [pending]
    refine traversal_correct ⟨?_, ?_, hbound, fun _ => by simp [hb, hzeroBits], ?_⟩ h
    · intro j hj
      simp [hb, hzeroBits] at hj
      simpa [hj] using Reaches.entry hpositive
    · intro j hj
      simp only [hpending, List.mem_singleton] at hj
      subst j
      simp [hb, hzeroBits]
    · intro b hmarked hunqueued
      simp [hb, hzeroBits] at hmarked
      exact (hunqueued 0#u32 (by simp [hpending]) (by simpa using hmarked.symm)).elim
  · have he := Result.ok_injective h
    subst seen
    rename_i hEmpty
    have hnoEntry : ¬ 0 < graph.val.length := by simpa using hEmpty
    intro b
    constructor
    · simp [hzeroBits]
    · intro hr
      exfalso
      induction hr with
      | entry h => exact hnoEntry h
      | next _ _ _ ih => exact ih

/-- Block positions retained by production dead-block compaction, in source
order. -/
def liveIndices (live : opt.util.BitSet) (n : Nat) : List Nat :=
  (List.range n).filter (bmem live)

/-- The remaining block has the source parameters and the translated block
references computed by the Rust remapping routines. -/
def CompactedBlock (source : alloc.vec.Vec ssa.SsaBlock) (mapping : alloc.vec.Vec Std.U32)
    (i : Nat) (out : ssa.SsaBlock) : Prop :=
  ∃ block, source.val[i]? = some block ∧ mapping.val[i]? = some out.id ∧
    out.params = block.params ∧
    opt.rewrite.remove_unreachable_loop1_loop0 mapping block.instrs 0#usize = ok out.instrs ∧
    opt.ir.term_remap_blocks block.term mapping.deref = ok out.term

private theorem append_compacted_block {α β : Type} {r : α → β → Prop}
    {xs : List α} {ys : List β} {x : α} {y : β}
    (before : List.Forall₂ r xs ys) (last : r x y) :
    List.Forall₂ r (xs ++ [x]) (ys ++ [y]) := by
  induction before with
  | nil => exact .cons last .nil
  | cons h _ ih => exact .cons h ih

private theorem compact_live_blocks (live : opt.util.BitSet)
    (source out : alloc.vec.Vec ssa.SsaBlock) (mapping : alloc.vec.Vec Std.U32)
    (capacity : Std.Usize)
    (h : opt.rewrite.remove_unreachable_loop1 live source.len mapping 0#usize source
      (alloc.vec.Vec.with_capacity _ capacity) = ok out) :
    List.Forall₂ (CompactedBlock source mapping) (liveIndices live source.val.length) out.val := by
  unfold opt.rewrite.remove_unreachable_loop1 at h
  refine loop_ind _ (fun (b, _, _) => source.val.length - b.val)
    (fun (b, remaining, kept) =>
      b.val ≤ source.val.length ∧
      (∀ j : Nat, b.val ≤ j → remaining.val[j]? = source.val[j]?) ∧
      List.Forall₂ (CompactedBlock source mapping) (liveIndices live b.val) kept.val)
    (fun kept => List.Forall₂ (CompactedBlock source mapping)
      (liveIndices live source.val.length) kept.val) ?_ _ _
    (by simp [liveIndices, alloc.vec.Vec.with_capacity]) h
  rintro ⟨b, remaining, kept⟩ ⟨hb, hremaining, hkept⟩
  constructor
  · intro result hd
    simp only [opt.rewrite.remove_unreachable_loop1.body] at hd
    split at hd
    · rw [contains_eq, bind_ok] at hd
      split at hd <;> simp [bind_eq_ok] at hd
    · rename_i hnot
      simp at hd
      subst result
      have hge : source.val.length ≤ b.val := by simpa using hnot
      simpa only [Nat.le_antisymm hb hge] using hkept
  · intro next hn
    simp only [opt.rewrite.remove_unreachable_loop1.body] at hn
    split at hn
    · rename_i hb'
      have hblt : b.val < source.val.length := by simpa using hb'
      rw [contains_eq, bind_ok] at hn
      split at hn
      · rename_i hLive
        rw [bind_eq_ok] at hn
        obtain ⟨⟨block, put⟩, hblock, hn⟩ := hn
        obtain ⟨hread, hsrc, rfl⟩ := vidx_mut_ok _ _ _ _ hblock
        change Std.bind opt.rewrite.empty_block _ = _ at hn
        rw [bind_eq_ok] at hn
        obtain ⟨empty, _, hn⟩ := hn
        change Std.bind (alloc.vec.Vec.index _ mapping b) _ = _ at hn
        rw [bind_eq_ok] at hn
        obtain ⟨dest, hd, hn⟩ := hn
        change Std.bind (opt.rewrite.remove_unreachable_loop1_loop0 mapping block.instrs 0#usize)
          _ = _ at hn
        rw [bind_eq_ok] at hn
        obtain ⟨instrs, hi, hn⟩ := hn
        rw [bind_eq_ok] at hn
        obtain ⟨term, ht, hn⟩ := hn
        rw [bind_eq_ok] at hn
        obtain ⟨kept', hp, hn⟩ := hn
        rw [bind_eq_ok] at hn
        obtain ⟨b', hnext, hn⟩ := hn
        simp at hn
        subst next
        have hv := add1_ok _ _ hnext
        refine ⟨⟨by omega, ?_, ?_⟩, ?_⟩
        · intro j hj
          have hne : b.val ≠ j := by omega
          simpa only [alloc.vec.Vec.set_val_eq, List.getElem?_set, hne, ↓reduceIte]
            using hremaining j (by omega)
        · have hs : source.val[b.val]? = some block :=
            (hremaining b.val (Nat.le_refl _)).symm.trans
              ((List.getElem?_eq_getElem hread).trans (congrArg some hsrc.symm))
          obtain ⟨hdBound, hdest⟩ := vidx_ok _ _ _ hd
          rw [push_ok _ _ _ hp, hv]
          simp only [liveIndices, List.range_succ, List.filter_append, List.filter_cons,
            hLive, List.filter_nil, ↓reduceIte]
          apply append_compacted_block hkept
          exact ⟨block, hs,
            (List.getElem?_eq_getElem hdBound).trans (congrArg some hdest.symm),
            rfl, hi, ht⟩
        · change source.val.length - b'.val < source.val.length - b.val
          omega
      · rename_i hDead
        rw [bind_eq_ok] at hn
        obtain ⟨b', hnext, hn⟩ := hn
        simp at hn
        subst next
        have hv := add1_ok _ _ hnext
        refine ⟨⟨by omega, fun j hj => hremaining j (by omega), ?_⟩, ?_⟩
        · have dead : bmem live b.val = false := Bool.eq_false_iff.mpr hDead
          simpa only [hv, liveIndices, List.range_succ, List.filter_append, List.filter_cons,
            dead, Bool.false_eq_true, List.filter_nil, ↓reduceIte, List.append_nil] using hkept
        · change source.val.length - b'.val < source.val.length - b.val
          omega
    · simp at hn

/-- Expose the map-building run as well as the rows that consume the map. -/
theorem remove_unreachable_indexed_output {source out : ssa.SsaFunction}
    (h : opt.rewrite.remove_unreachable source = ok out) :
    out = source ∨ ∃ live initial mapping next, opt.cfg.reachable_set source = ok live ∧
      alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) source.blocks.len
        0#u32 = ok initial ∧
      opt.rewrite.remove_unreachable_loop0 live source.blocks.len initial 0#u32 0#usize =
        ok (mapping, next) ∧
      out = { source with blocks := out.blocks } ∧
      List.Forall₂ (CompactedBlock source.blocks mapping)
        (liveIndices live source.blocks.val.length) out.blocks.val := by
  unfold opt.rewrite.remove_unreachable at h
  rw [bind_eq_ok] at h
  obtain ⟨live, hlive, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨initial, initialized, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨⟨mapping, next⟩, indexed, h⟩ := h
  simp only [lift, bind_ok] at h
  change (if UScalar.cast .Usize next = source.blocks.len then ok source
    else Std.bind (opt.rewrite.remove_unreachable_loop1 live source.blocks.len mapping 0#usize
      source.blocks (alloc.vec.Vec.with_capacity _ (UScalar.cast .Usize next)))
      (fun kept => ok { source with blocks := kept })) = ok out at h
  split at h
  · exact .inl (Result.ok_injective h).symm
  · change Std.bind (opt.rewrite.remove_unreachable_loop1 live source.blocks.len mapping 0#usize
      source.blocks (alloc.vec.Vec.with_capacity _ (UScalar.cast .Usize next))) _ = _ at h
    rw [bind_eq_ok] at h
    obtain ⟨kept, hkept, h⟩ := h
    rw [← Result.ok_injective h]
    exact .inr ⟨live, initial, mapping, next, hlive, initialized, indexed, rfl,
      compact_live_blocks _ _ _ _ _ hkept⟩

/-- The actual Rust dead-block compactor either leaves the function alone or
keeps exactly the blocks selected by the extracted traversal, in order. -/
theorem remove_unreachable_output {source out : ssa.SsaFunction}
    (h : opt.rewrite.remove_unreachable source = ok out) :
    out = source ∨ ∃ live mapping, opt.cfg.reachable_set source = ok live ∧
      out = { source with blocks := out.blocks } ∧
      List.Forall₂ (CompactedBlock source.blocks mapping)
        (liveIndices live source.blocks.val.length) out.blocks.val := by
  rcases remove_unreachable_indexed_output h with same |
    ⟨live, _, mapping, _, traversal, _, _, frame, rows⟩
  · exact .inl same
  · exact .inr ⟨live, mapping, traversal, frame, rows⟩

/-- A compaction retains precisely the reachable source indices, in order.
The preserved block parameters, remapped instruction continuations, and
remapped terminator are the ones in the returned Rust function. -/
theorem remove_unreachable_reachable {source out : ssa.SsaFunction}
    (h : opt.rewrite.remove_unreachable source = ok out) :
    out = source ∨ ∃ graph mapping,
      opt.cfg.all_succs source = ok graph ∧
      out = { source with blocks := out.blocks } ∧
      List.Forall₂ (CompactedBlock source.blocks mapping)
        ((List.range source.blocks.val.length).filter (fun b =>
          @decide (Reaches graph b) (Classical.propDecidable _))) out.blocks.val := by
  classical
  rcases remove_unreachable_output h with rfl | ⟨live, mapping, hlive, hframe, hblocks⟩
  · exact .inl rfl
  · obtain ⟨graph, hgraph, hreach⟩ := reachable_set_correct hlive
    refine .inr ⟨graph, mapping, hgraph, hframe, ?_⟩
    have he (b : Nat) :
        bmem live b = @decide (Reaches graph b) (Classical.propDecidable _) := by
      rw [Bool.eq_iff_iff]
      simp [hreach]
    have hfilter : bmem live = (fun b =>
        @decide (Reaches graph b) (Classical.propDecidable _)) := funext he
    simpa only [liveIndices, hfilter] using hblocks

end BeamcProofs.Opt.Extracted
