import BeamcProofs.Opt.FullPassSound.Shared.ReverseOrder

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem insert_spec new_spec)
open BeamcProofs.Ssa (bind_eq_ok cast_usize push_ok sidx_ok vidx_ok)

private abbrev BlockStack := opt.util.Stack (Std.U32 × Std.U32)

private def openBlocks (stack : BlockStack) : List Std.U32 :=
  (stackEntries stack).reverse.map Prod.fst

private abbrev SuccessorRows := Slice (alloc.vec.Vec U32)

private def ClosedAfter (graph : SuccessorRows) (post : List U32)
    (contains : U32 → Prop) : Prop :=
  ∀ source ∈ post, ∀ row, graph.val[source.val]? = some row →
    ∀ destination ∈ row.val, contains destination

private def SeenBefore (graph : SuccessorRows) (contains : U32 → Prop)
    (node : U32) (cursor : Nat) : Prop :=
  ∀ row, graph.val[node.val]? = some row →
    ∀ i < cursor, ∀ next, row.val[i]? = some next → contains next

def BlockSuccessor (graph : Slice (alloc.vec.Vec U32)) (source target : U32) : Prop :=
  ∃ row, graph.val[source.val]? = some row ∧ target ∈ row.val

private def BlockDiscovery (graph : SuccessorRows) (order : List U32) : Prop :=
  ∀ block ∈ order, block ≠ 0#u32 →
    ∃ pred, BlockSuccessor graph pred block ∧ [block, pred].Sublist order

private structure BlockVisitState (graph : SuccessorRows) (post : alloc.vec.Vec U32)
    (seen : opt.util.BitSet) (stack : BlockStack) : Prop where
  bounded : stack.len.val ≤ stack.items.val.length
  distinct : (post.val ++ openBlocks stack).Nodup
  recorded : ∀ block, bmem seen block.val = true ↔ block ∈ post.val ++ openBlocks stack
  finished : ClosedAfter graph post.val (fun b => bmem seen b.val = true)
  advancing : ∀ edge ∈ stackEntries stack,
    SeenBefore graph (fun b => bmem seen b.val = true) edge.1 edge.2.val
  entry : (0#u32 : U32) ∈ post.val ++ openBlocks stack
  within : ∀ node ∈ post.val, node.val < graph.val.length
  rootLast : (post.val ++ openBlocks stack).getLast? = some 0#u32
  discovery : BlockDiscovery graph (post.val ++ openBlocks stack)

private structure BlockOrder (graph : SuccessorRows) (order : List U32) : Prop where
  distinct : order.Nodup
  entry : 0 < graph.val.length → (0#u32 : U32) ∈ order
  closed : ClosedAfter graph order (· ∈ order)
  within : ∀ node ∈ order, node.val < graph.val.length

private theorem insert_visited_block {seen updated : opt.util.BitSet} {block : Std.Usize}
    {fresh : Bool} (step : opt.util.BitSet.insert seen block = ok (fresh, updated)) :
    fresh = !bmem seen block.val ∧
    ∀ id, bmem updated id = (bmem seen id || decide (id = block.val)) := by
  obtain ⟨result, insertion, values⟩ := insert_spec seen block
  obtain ⟨first, second⟩ := Prod.mk.inj (Result.ok_injective (step.symm.trans insertion))
  exact ⟨first, second ▸ values⟩

private theorem append_new_block {finished active : List Std.U32} {block : Std.U32}
    (distinct : (finished ++ active).Nodup) (fresh : block ∉ finished ++ active) :
    (finished ++ block :: active).Nodup := by
  obtain ⟨left, right, disjoint⟩ := List.nodup_append.mp distinct
  refine List.nodup_append.mpr ⟨left, List.nodup_cons.mpr ⟨?_, right⟩, ?_⟩
  · exact fun member => fresh (List.mem_append_right _ member)
  · intro old present new inTail
    rcases List.mem_cons.mp inTail with same | previously
    · subst new
      exact fun equal => fresh (equal ▸ List.mem_append_left _ present)
    · exact disjoint old present new previously

private theorem block_postorder_loop_order {succs : Slice (alloc.vec.Vec Std.U32)}
    {initial output : alloc.vec.Vec Std.U32} {seen : opt.util.BitSet} {stack : BlockStack}
    (valid : BlockVisitState succs initial seen stack)
    (run : opt.cfg.post_order_loop succs initial seen stack = ok output) :
    BlockOrder succs output.val ∧ output.val.getLast? = some 0#u32 ∧
      BlockDiscovery succs output.val := by
  unfold opt.cfg.post_order_loop at run
  refine Extracted.loop_partial _ (fun (post, seen, stack) => BlockVisitState succs post seen stack)
    (fun result => BlockOrder succs result.val ∧ result.val.getLast? = some 0#u32 ∧
      BlockDiscovery succs result.val) ?_ _ valid _ run
  rintro ⟨post, visited, stack⟩ valid
  constructor
  · intro result done
    simp only [opt.cfg.post_order_loop.body, opt.util.Stack.is_empty, bind_ok] at done
    split at done
    · rename_i empty
      cases ControlFlow.done.inj (Result.ok_injective done)
      have zero : stack.len.val = 0 := by
        rw [of_decide_eq_true empty]
        rfl
      have noStack : openBlocks stack = [] := by simp [openBlocks, stackEntries, zero]
      refine ⟨⟨by simpa only [noStack, List.append_nil] using valid.distinct,
        fun _ => by simpa only [noStack, List.append_nil] using valid.entry, ?_, valid.within⟩,
        by simpa only [noStack, List.append_nil] using valid.rootLast,
        by simpa only [noStack, List.append_nil] using valid.discovery⟩
      intro source present row lookup next destination
      exact (by simpa only [noStack, List.append_nil] using
        (valid.recorded next).mp (valid.finished source present row lookup next destination))
    · rw [bind_eq_ok] at done
      obtain ⟨⟨⟨node, offset⟩, update⟩, _, done⟩ := done
      simp only [lift, bind_ok] at done
      change Std.bind (Slice.index_usize succs (UScalar.cast .Usize node)) _ = _ at done
      rw [bind_eq_ok] at done
      obtain ⟨_, _, done⟩ := done
      split at done
      · simp only [bind_eq_ok] at done
        obtain ⟨_, _, _, _, ⟨fresh, _⟩, _, done⟩ := done
        cases fresh <;> simp [bind_eq_ok] at done
      · simp [bind_eq_ok] at done
  · rintro ⟨nextPost, nextVisited, nextStack⟩ step
    simp only [opt.cfg.post_order_loop.body, opt.util.Stack.is_empty, bind_ok] at step
    split at step
    · simp at step
    · rw [bind_eq_ok] at step
      obtain ⟨⟨⟨block, cursor⟩, put⟩, top, step⟩ := step
      obtain ⟨below, before, putEntries⟩ := stack_top_entries top
      have beforeBlocks : openBlocks stack = block :: below.reverse.map Prod.fst := by
        simp [openBlocks, before]
      simp only [lift, bind_ok] at step
      change Std.bind (Slice.index_usize succs (UScalar.cast .Usize block)) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨sourceRow, sourceRead, step⟩ := step
      obtain ⟨inGraph, atSource⟩ := sidx_ok _ _ _ sourceRead
      have blockLocation : succs.val[block.val]? = some sourceRow := by
        simpa only [cast_usize] using (List.getElem?_eq_some_iff.mpr ⟨inGraph, atSource.symm⟩ :
          succs.val[(UScalar.cast .Usize block).val]? = some sourceRow)
      split at step
      · simp only [bind_eq_ok] at step
        obtain ⟨later, inc, readRow, read, successor, found, ⟨fresh, updated⟩, inserted, step⟩ := step
        have rowEq : readRow = sourceRow := Result.ok_injective (read.symm.trans sourceRead)
        subst readRow
        obtain ⟨inRow, atOffset⟩ := vidx_ok _ _ _ found
        have offset : sourceRow.val[cursor.val]? = some successor := by
          simpa only [cast_usize] using (List.getElem?_eq_some_iff.mpr ⟨inRow, atOffset.symm⟩ :
            sourceRow.val[(UScalar.cast .Usize cursor).val]? = some successor)
        have laterValue : later.val = cursor.val + 1 := by
          have arithmetic := UScalar.add_equiv cursor (1#u32)
          rw [inc] at arithmetic
          simpa using (by simp at arithmetic; exact arithmetic.2.1 :
            later.val = cursor.val + 1)
        obtain ⟨wasFresh, seenNow⟩ := insert_visited_block inserted
        have keeps {node} (known : bmem visited node = true) : bmem updated node = true := by
          simp [seenNow, known]
        have ⟨bounded, advanced⟩ := putEntries (block, later)
        have sameBlocks : openBlocks (put (block, later)) = openBlocks stack := by
          simp [openBlocks, advanced, before]
        have laterSeen : ∀ e ∈ below ++ [(block, later)],
            SeenBefore succs (fun b => bmem updated b.val = true) e.1 e.2.val := by
          intro e present row lookup index prior next atIndex
          rcases List.mem_append.mp present with past | last
          · exact keeps (valid.advancing e (by rw [before]; exact List.mem_append_left _ past)
              row lookup index prior next atIndex)
          · cases List.mem_singleton.mp last
            change index < later.val at prior
            by_cases beforeEdge : index < cursor.val
            · exact keeps (valid.advancing (block, cursor) (by simp [before])
                row lookup index beforeEdge next atIndex)
            · have sameIndex : index = cursor.val := by omega
              subst index
              have listed : row = sourceRow := Option.some.inj (lookup.symm.trans blockLocation)
              subst row
              have equal : next = successor := Option.some.inj (atIndex.symm.trans offset)
              subst next
              simp [seenNow]
        have completed : ClosedAfter succs post.val (fun b => bmem updated b.val = true) :=
          fun source mem row lookup next target =>
            keeps (valid.finished source mem row lookup next target)
        change (if fresh then do
          let pushed ← opt.util.Stack.push (BuiltinCopy (Std.U32 × Std.U32))
            (put (block, later)) (successor, 0#u32)
          ok (cont (post, updated, pushed))
          else ok (cont (post, updated, put (block, later)))) = _ at step
        cases fresh
        · simp only [Bool.false_eq_true, ite_false] at step
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
          refine ⟨bounded, sameBlocks.symm ▸ valid.distinct, ?_, completed, ?_,
            sameBlocks.symm ▸ valid.entry, valid.within, sameBlocks.symm ▸ valid.rootLast,
            sameBlocks.symm ▸ valid.discovery⟩
          · intro node
            rw [sameBlocks, ← valid.recorded, seenNow, cast_usize]
            have already : bmem visited successor.val = true := by
              rw [cast_usize] at wasFresh
              cases seen : bmem visited successor.val
              · rw [seen] at wasFresh
                cases wasFresh
              · rfl
            by_cases same : node = successor
            · subst node
              simp [already]
            · have different : node.val ≠ successor.val := fun h => same (UScalar.eq_of_val_eq h)
              simp [different]
          · simpa only [advanced] using laterSeen
        · simp only [ite_true, bind_eq_ok] at step
          obtain ⟨pushed, pushedBy, step⟩ := step
          obtain ⟨fits, rows⟩ := stack_push_entries bounded pushedBy
          have pushedBlocks : openBlocks pushed = successor :: openBlocks stack := by
            simp [openBlocks, rows, advanced, before]
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
          have isNew : successor ∉ post.val ++ openBlocks stack := by
            intro known
            rw [cast_usize, (valid.recorded successor).mpr known] at wasFresh
            cases wasFresh
          refine ⟨fits, ?_, ?_, completed, ?_, ?_, valid.within, ?_, ?_⟩
          · rw [pushedBlocks]
            exact append_new_block valid.distinct isNew
          · intro node
            rw [pushedBlocks, seenNow, cast_usize, Bool.or_eq_true, decide_eq_true_eq, valid.recorded]
            have same : node.val = successor.val ↔ node = successor :=
              ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
            rw [same]
            simp only [List.mem_append, List.mem_cons]
            tauto
          · intro e present
            rw [rows, advanced, List.mem_append, List.mem_singleton] at present
            rcases present with past | rfl
            · exact laterSeen e past
            · intro row lookup i earlier
              simp at earlier
          · rw [pushedBlocks]
            simp only [List.mem_append, List.mem_cons] at valid ⊢
            rcases List.mem_append.mp valid.entry with prev | prev
            · exact .inl prev
            · exact .inr (.inr prev)
          · rw [pushedBlocks]
            simpa only [List.getLast?_append, beforeBlocks, List.getLast?_cons_cons] using valid.rootLast
          · rw [pushedBlocks]
            intro child found notRoot
            have embeds : (post.val ++ openBlocks stack).Sublist
                (post.val ++ successor :: openBlocks stack) :=
              (List.Sublist.cons successor (List.Sublist.refl _)).append_left _
            have path : child ∈ post.val ++ openBlocks stack ∨ child = successor := by
              simp only [List.mem_append, List.mem_cons] at found ⊢
              tauto
            rcases path with earlier | same
            · obtain ⟨parent, edge, beforeParent⟩ := valid.discovery child earlier notRoot
              exact ⟨parent, edge, beforeParent.trans embeds⟩
            · subst child
              refine ⟨block, ⟨sourceRow, blockLocation, List.mem_of_getElem? offset⟩, ?_⟩
              rw [beforeBlocks]
              exact (((List.nil_sublist _).cons_cons block).cons_cons successor).trans
                (List.sublist_append_right _ _)
      · rename_i exhausted
        simp only [bind_eq_ok] at step
        obtain ⟨pushed, appended, ⟨popped, rest⟩, takes, step⟩ := step
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
        obtain ⟨fits, rows⟩ := stack_pop_entries takes
        have update := (putEntries (block, cursor)).2.symm.trans rows
        have sameSizes : below.length = (stackEntries nextStack).length := by
          have lengths := congrArg List.length update
          simp only [List.length_append, List.length_singleton] at lengths
          omega
        obtain ⟨lower, _⟩ := List.append_inj update sameSizes
        have remaining : openBlocks nextStack = below.reverse.map Prod.fst :=
          congrArg (fun entries => entries.reverse.map Prod.fst) lower.symm
        have sameNodes : pushed.val ++ openBlocks nextStack = post.val ++ openBlocks stack := by
          simp [push_ok _ _ _ appended, remaining, List.append_assoc, beforeBlocks]
        have added := push_ok _ _ _ appended
        refine ⟨fits, sameNodes.symm ▸ valid.distinct, ?_, ?_, ?_,
          sameNodes.symm ▸ valid.entry, ?_, sameNodes.symm ▸ valid.rootLast,
          sameNodes.symm ▸ valid.discovery⟩
        · intro b
          rw [sameNodes]
          exact valid.recorded b
        · intro source present row lookup target arrived
          rw [added, List.mem_append, List.mem_singleton] at present
          rcases present with previous | rfl
          · exact valid.finished source previous row lookup target arrived
          · have sameRow : row = sourceRow := Option.some.inj (lookup.symm.trans blockLocation)
            subst row
            obtain ⟨idx, location⟩ := List.mem_iff_getElem?.mp arrived
            have readBound := (List.getElem?_eq_some_iff.mp location).1
            have bound : sourceRow.val.length ≤ cursor.val := by
              apply Nat.le_of_not_gt
              simpa only [UScalar.lt_equiv, cast_usize, alloc.vec.Vec.len_val] using exhausted
            exact valid.advancing (source, cursor) (by simp [before])
              sourceRow blockLocation idx (readBound.trans_le bound) target location
        · intro edge entered
          exact valid.advancing edge (by
            rw [before]
            exact List.mem_append_left _ (lower.symm ▸ entered))
        · intro node present
          rw [added, List.mem_append, List.mem_singleton] at present
          rcases present with prior | rfl
          · exact valid.within node prior
          · simpa only [cast_usize] using inGraph

private theorem block_postorder_order {succs : Slice (alloc.vec.Vec Std.U32)}
    {post : alloc.vec.Vec Std.U32} (run : opt.cfg.post_order succs = ok post) :
    BlockOrder succs post.val ∧
      (0 < succs.val.length → post.val.getLast? = some 0#u32) ∧
      BlockDiscovery succs post.val := by
  simp only [opt.cfg.post_order, bind_eq_ok] at run
  obtain ⟨seen, allocated, run⟩ := run
  split at run
  · simp only [bind_eq_ok] at run
    obtain ⟨empty, made, ⟨flag, visited⟩, inserted, run⟩ := run
    change Std.bind (opt.util.Stack.push (BuiltinCopy (Std.U32 × Std.U32))
      empty (0#u32, 0#u32)) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨start, pushed, run⟩ := run
    obtain ⟨_, recorded⟩ := insert_visited_block inserted
    have initial : empty = { items := alloc.vec.Vec.new (Std.U32 × Std.U32), len := 0#usize } :=
      (Result.ok_injective made).symm
    subst empty
    obtain ⟨fits, entries⟩ := stack_push_entries (by simp) pushed
    have pending : openBlocks start = [0#u32] := by
      unfold openBlocks
      rw [entries]
      rfl
    have noPost : (alloc.vec.Vec.with_capacity Std.U32 succs.len).val = [] := rfl
    obtain ⟨fresh, madeFresh, clean⟩ := new_spec succs.len
    have equal : seen = fresh := Result.ok_injective (allocated.symm.trans madeFresh)
    subst seen
    suffices invariant : BlockVisitState succs (alloc.vec.Vec.with_capacity Std.U32 succs.len)
        visited start by
      obtain ⟨order, last, parents⟩ := block_postorder_loop_order invariant run
      exact ⟨order, fun _ => last, parents⟩
    refine ⟨fits, by simp [noPost, pending], ?_, ?_, ?_,
      by simp [noPost, pending], by simp [noPost], by simp [noPost, pending], ?_⟩
    · intro node
      rw [recorded, clean, noPost, pending, List.nil_append, Bool.false_or, decide_eq_true_eq,
        List.mem_singleton]
      change node.val = (0#u32 : U32).val ↔ node = (0#u32 : U32)
      exact ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
    · simp [ClosedAfter, noPost]
    · intro edge enters row test index before
      have starts : stackEntries start = [(0#u32, 0#u32)] := entries
      rw [starts, List.mem_singleton] at enters
      cases enters
      simp at before
    · simp [BlockDiscovery, noPost, pending]
  · rename_i impossible
    cases Result.ok_injective run
    have empty : ¬ 0 < succs.val.length := fun positive => impossible (by simpa using positive)
    refine ⟨⟨by simp [alloc.vec.Vec.with_capacity], fun positive => (empty positive).elim,
      ?_, ?_⟩, fun positive => (empty positive).elim, ?_⟩
    · simp [ClosedAfter, alloc.vec.Vec.with_capacity]
    · simp [alloc.vec.Vec.with_capacity]
    · simp [BlockDiscovery, alloc.vec.Vec.with_capacity]



private theorem production_block_rpo_order {f : ssa.SsaFunction} {order : alloc.vec.Vec Std.U32}
    (run : opt.cfg.rpo f = ok order) :
    ∃ succs, opt.cfg.all_succs f = ok succs ∧ BlockOrder succs.deref order.val := by
  simp only [opt.cfg.rpo, alloc.vec.Vec.deref_mut, lift, bind_ok, bind_eq_ok] at run
  obtain ⟨succs, graph, post, traversed, run⟩ := run
  change Std.bind (opt.cfg.reverse_in_place post.slice)
    (fun slice => ok ({ slice } : alloc.vec.Vec Std.U32)) = ok order at run
  rw [bind_eq_ok] at run
  obtain ⟨reversed, flipped, assembled⟩ := run
  cases Result.ok_injective assembled
  have found := (block_postorder_order traversed).1
  have exactly : reversed.val = post.val.reverse := production_reverse_order flipped
  have members (node : U32) : node ∈ reversed.val ↔ node ∈ post.val := by
    rw [exactly, List.mem_reverse]
  refine ⟨succs, graph, by change reversed.val.Nodup; rw [exactly]; exact List.nodup_reverse.mpr found.distinct, fun nonempty => (members _).mpr (found.entry nonempty), ?_, ?_⟩
  · intro origin inOrder row lookup target edge
    exact (members _).mpr (found.closed origin ((members _).mp inOrder) row lookup target edge)
  · exact fun node inOrder => found.within node ((members _).mp inOrder)

/-- The exact production reverse postorder begins at entry and each later
block has a real predecessor before it in the order. -/
theorem production_block_rpo_discovery {f : ssa.SsaFunction} {order : alloc.vec.Vec U32}
    {succs : alloc.vec.Vec (alloc.vec.Vec U32)}
    (run : opt.cfg.rpo f = ok order) (built : opt.cfg.all_succs f = ok succs) :
    (0 < succs.val.length → order.val.head? = some 0#u32) ∧
      ∀ node ∈ order.val, node ≠ 0#u32 →
        ∃ pred, BlockSuccessor succs.deref pred node ∧ [pred, node].Sublist order.val := by
  simp only [opt.cfg.rpo, built, alloc.vec.Vec.deref_mut, lift, bind_ok, bind_eq_ok] at run
  obtain ⟨post, traversed, run⟩ := run
  change Std.bind (opt.cfg.reverse_in_place post.slice)
    (fun slice => ok ({ slice } : alloc.vec.Vec Std.U32)) = ok order at run
  rw [bind_eq_ok] at run
  obtain ⟨reversed, flipped, assembled⟩ := run
  cases Result.ok_injective assembled
  obtain ⟨_, root, discovered⟩ := block_postorder_order traversed
  rw [show (↑({ slice := reversed } : alloc.vec.Vec U32) : List U32) = post.val.reverse from
    production_reverse_order flipped]
  refine ⟨fun nonempty => by simpa using root (by simpa only [BeamcProofs.Ssa.deref_val] using nonempty), ?_⟩
  intro node present nonroot
  obtain ⟨pred, edge, precedes⟩ := discovered node (List.mem_reverse.mp present) nonroot
  exact ⟨pred, edge, by simpa using precedes.reverse⟩

/-- The block order passed directly to the production GVN scan has no duplicate block. -/
theorem production_block_rpo_nodup {f : ssa.SsaFunction} {order : alloc.vec.Vec Std.U32}
    (run : opt.cfg.rpo f = ok order) : order.val.Nodup := by
  obtain ⟨_, _, shape⟩ := production_block_rpo_order run
  exact shape.distinct

theorem production_block_rpo_length {f : ssa.SsaFunction} {order : alloc.vec.Vec U32}
    {succs : alloc.vec.Vec (alloc.vec.Vec U32)}
    (run : opt.cfg.rpo f = ok order) (built : opt.cfg.all_succs f = ok succs) :
    order.val.length ≤ succs.val.length := by
  obtain ⟨actual, successors, shape⟩ := production_block_rpo_order run
  have same : actual = succs := Result.ok_injective (successors.symm.trans built)
  subst actual
  have unique : (order.val.map UScalar.val).Nodup :=
    shape.distinct.map (fun _ _ => UScalar.eq_of_val_eq)
  have bounded : (order.val.map UScalar.val) ⊆ List.range succs.val.length := by
    intro index included
    obtain ⟨node, inOrder, rfl⟩ := List.mem_map.mp included
    exact List.mem_range.mpr (by simpa only [BeamcProofs.Ssa.deref_val] using shape.within node inOrder)
  simpa only [List.length_map, List.length_range] using unique.length_le_of_subset bounded

/-- Every path in the production block graph ends at a block scanned in reverse postorder. -/
theorem production_block_rpo_complete {f : ssa.SsaFunction} {order : alloc.vec.Vec U32}
    {succs : alloc.vec.Vec (alloc.vec.Vec U32)}
    (run : opt.cfg.rpo f = ok order) (built : opt.cfg.all_succs f = ok succs)
    {node : U32} (reachable : Extracted.Reaches succs node.val) :
    node ∈ order.val := by
  obtain ⟨rows, actual, shape⟩ := production_block_rpo_order run
  have same : rows = succs := Result.ok_injective (actual.symm.trans built)
  subst rows
  have complete {index : Nat} (reached : Extracted.Reaches succs index) :
      ∃ id ∈ order.val, id.val = index := by
    induction reached with
    | entry nonempty => exact ⟨0#u32, shape.entry (by simpa only [BeamcProofs.Ssa.deref_val] using nonempty), rfl⟩
    | next row edge _ ih =>
      obtain ⟨id, member, equal⟩ := ih
      exact ⟨_, shape.closed id member _ (by simpa only [BeamcProofs.Ssa.deref_val, equal] using row) _ edge, rfl⟩
  obtain ⟨id, member, equal⟩ := complete reachable
  exact UScalar.eq_of_val_eq equal ▸ member

private theorem allocated_predecessors_are_empty {n : Usize} {counts : alloc.vec.Vec U32}
    {output : alloc.vec.Vec (alloc.vec.Vec U32)}
    (run : opt.cfg.build_graph_loop1 n counts 0#usize (alloc.vec.Vec.with_capacity _ n) = ok output) :
    ∀ row ∈ output.val, row.val = [] := by
  unfold opt.cfg.build_graph_loop1 at run
  refine Extracted.loop_partial _
    (fun (_, rows) => ∀ row ∈ rows.val, row.val = [])
    (fun rows => ∀ row ∈ rows.val, row.val = []) ?_ _ ?_ _ run
  · rintro ⟨i, rows⟩ emptyRows
    constructor
    · intro after done
      simp only [opt.cfg.build_graph_loop1.body] at done
      split at done
      · simp [bind_eq_ok] at done
      · cases Result.ok_injective done
        exact emptyRows
    · rintro ⟨next, after⟩ step
      simp only [opt.cfg.build_graph_loop1.body] at step
      split at step
      swap
      · cases Result.ok_injective step
      simp only [lift, bind_ok, bind_eq_ok] at step
      obtain ⟨count, _, appended, pushed, cursor, _, step⟩ := step
      cases Result.ok_injective step
      intro row found
      rw [push_ok _ _ _ pushed] at found
      rcases List.mem_append.mp found with previous | added
      · exact emptyRows row previous
      · cases List.mem_singleton.mp added
        rfl
  · change ∀ row ∈ ([] : List (alloc.vec.Vec U32)), row.val = []
    simp

/-- The block graph exposes the exact successor transpose, standalone
reverse postorder and reverse postorder index computed during construction. -/
theorem production_cfg_arrays {f : ssa.SsaFunction} {graph : opt.cfg.Cfg}
    (built : opt.cfg.build f = ok graph) :
    opt.cfg.all_succs f = ok graph.succs ∧ opt.cfg.rpo f = ok graph.rpo ∧
    ∃ emptyPreds zeroIndex,
      (∀ pred ∈ emptyPreds.val, pred.val = []) ∧
      opt.cfg.build_graph_loop2 graph.succs graph.succs.len 0#usize emptyPreds = ok graph.preds ∧
      alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) graph.succs.len opt.cfg.NONE =
        ok zeroIndex ∧
      opt.cfg.build_graph_loop3 graph.rpo zeroIndex 0#usize = ok graph.rpo_index := by
  simp only [opt.cfg.build, bind_eq_ok] at built
  obtain ⟨succs, successors, built⟩ := built
  unfold opt.cfg.build_graph at built
  simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at built
  iterate 2
    rw [bind_eq_ok] at built
    obtain ⟨_, _, built⟩ := built
  rw [bind_eq_ok] at built
  obtain ⟨emptyPreds, allocated, built⟩ := built
  rw [bind_eq_ok] at built
  obtain ⟨preds, transposed, built⟩ := built
  rw [bind_eq_ok] at built
  obtain ⟨post, ordered, built⟩ := built
  change Std.bind (opt.cfg.reverse_in_place post.slice) _ = _ at built
  rw [bind_eq_ok] at built
  obtain ⟨reversed, flipped, built⟩ := built
  rw [bind_eq_ok] at built
  obtain ⟨zeroIndex, defaultIndex, built⟩ := built
  change Std.bind (opt.cfg.build_graph_loop3 ⟨reversed⟩ zeroIndex 0#usize) _ = _ at built
  rw [bind_eq_ok] at built
  obtain ⟨rpoIndex, indexed, built⟩ := built
  have arrays : (graph.succs, graph.preds, graph.rpo, graph.rpo_index) =
      (succs, preds, (⟨reversed⟩ : alloc.vec.Vec U32), rpoIndex) := by
    rw [bind_eq_ok] at built
    obtain ⟨idomBefore, _, built⟩ := built
    split at built
    · rename_i _positive
      rw [bind_eq_ok] at built
      obtain ⟨⟨slot, put⟩, _, built⟩ := built
      change Std.bind (opt.cfg.build_graph_loop4 _ ⟨reversed⟩ _ (put 0#u32) true) _ = _ at built
      iterate 11
        rw [bind_eq_ok] at built
        obtain ⟨_, _, built⟩ := built
      rw [bind_eq_ok] at built
      obtain ⟨⟨_, save⟩, _, built⟩ := built
      change Std.bind (0#u32 + 1#u32) _ = _ at built
      iterate 2
        rw [bind_eq_ok] at built
        obtain ⟨_, _, built⟩ := built
      rw [bind_eq_ok] at built
      obtain ⟨⟨before, after⟩, _, built⟩ := built
      exact (congrArg (fun g : opt.cfg.Cfg => (g.succs, g.preds, g.rpo, g.rpo_index))
        (Result.ok_injective built)).symm
    · rename_i _empty
      iterate 9
        rw [bind_eq_ok] at built
        obtain ⟨_, _, built⟩ := built
      exact (congrArg (fun g : opt.cfg.Cfg => (g.succs, g.preds, g.rpo, g.rpo_index))
        (Result.ok_injective built)).symm
  have succRows : graph.succs = succs := congrArg Prod.fst arrays
  have predRows : graph.preds = preds := congrArg (fun x => x.2.1) arrays
  have order : graph.rpo = ⟨reversed⟩ := congrArg (fun x => x.2.2.1) arrays
  have orderIndex : graph.rpo_index = rpoIndex := congrArg (fun x => x.2.2.2) arrays
  refine ⟨by simpa only [succRows] using successors, ?_, emptyPreds, zeroIndex, ?_, ?_, ?_, ?_⟩
  · rw [order]
    simp only [opt.cfg.rpo, successors, bind_ok, ordered, lift, alloc.vec.Vec.deref_mut]
    change Std.bind (opt.cfg.reverse_in_place post.slice) _ = _
    rw [flipped, bind_ok]
  · exact allocated_predecessors_are_empty allocated
  · simpa only [succRows, predRows] using transposed
  · simpa only [succRows] using defaultIndex
  · simpa only [order, orderIndex] using indexed

theorem production_cfg_rpo {f : ssa.SsaFunction} {graph : opt.cfg.Cfg}
    (built : opt.cfg.build f = ok graph) :
    opt.cfg.rpo f = ok graph.rpo :=
  (production_cfg_arrays built).2.1

end BeamcProofs.Opt.FullPassSound.Gvn
