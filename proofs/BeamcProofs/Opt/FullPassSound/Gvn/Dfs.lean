import BeamcProofs.Opt.FullPassSound.Gvn.Dominance

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem insert_spec new_spec)
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize push_ok sidx_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

/-- Stack entries in order from the bottom to the top. -/
def stackEntries {α : Type} (stack : opt.util.Stack α) : List α :=
  stack.items.val.take stack.len.val

private theorem stack_length_after_subtraction {length previous : Std.Usize}
    (run : length - 1#usize = ok previous) : length.val = previous.val + 1 := by
  have spec := UScalar.sub_equiv length 1#usize
  rw [run] at spec
  simp at spec
  simpa using spec.2.1

theorem stack_top_entries {α : Type} {copy : core.marker.Copy α}
    {stack : opt.util.Stack α} {top : α} {put : α → opt.util.Stack α}
    (run : opt.util.Stack.top_mut copy stack = ok (top, put)) :
    ∃ below, stackEntries stack = below ++ [top] ∧
      ∀ value, (put value).len.val ≤ (put value).items.val.length ∧
        stackEntries (put value) = below ++ [value] := by
  rw [opt.util.Stack.top_mut, bind_eq_ok] at run
  obtain ⟨last, decremented, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨⟨found, update⟩, read, run⟩ := run
  obtain ⟨inside, atTop, rfl⟩ := vidx_mut_ok _ _ _ _ read
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have length := stack_length_after_subtraction decremented
  refine ⟨stack.items.val.take last.val, ?_, ?_⟩
  · simp only [stackEntries]
    rw [length, List.take_succ_eq_append_getElem inside, ← atTop]
  · intro value
    have inUpdated : last.val < (stack.items.val.set last.val value).length := by simpa using inside
    simp only [stackEntries, alloc.vec.Vec.set_val_eq]
    refine ⟨by rw [List.length_set]; omega, ?_⟩
    rw [length, List.take_succ_eq_append_getElem inUpdated, List.take_set_of_le (Nat.le_refl _)]
    simp

theorem stack_pop_entries {α : Type} {copy : core.marker.Copy α}
    {stack rest : opt.util.Stack α} {top : α}
    (run : opt.util.Stack.take copy stack = ok (top, rest)) :
    rest.len.val ≤ rest.items.val.length ∧ stackEntries stack = stackEntries rest ++ [top] := by
  rw [opt.util.Stack.take, bind_eq_ok] at run
  obtain ⟨last, decremented, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨found, read, run⟩ := run
  obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ read
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  refine ⟨Nat.le_of_lt inside, ?_⟩
  simp only [stackEntries]
  rw [stack_length_after_subtraction decremented, List.take_succ_eq_append_getElem inside]

theorem stack_push_entries {α : Type} {copy : core.marker.Copy α}
    {stack output : opt.util.Stack α} {value : α}
    (bounded : stack.len.val ≤ stack.items.val.length)
    (run : opt.util.Stack.push copy stack value = ok output) :
    output.len.val ≤ output.items.val.length ∧
      stackEntries output = stackEntries stack ++ [value] := by
  rw [opt.util.Stack.push, bind_eq_ok] at run
  obtain ⟨items, written, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨next, advanced, run⟩ := run
  have length := add1_ok _ _ advanced
  cases Result.ok_injective run
  simp only [stackEntries]
  split at written
  · rw [bind_eq_ok] at written
    obtain ⟨⟨_, put⟩, place, written⟩ := written
    obtain ⟨inside, _, rfl⟩ := vidx_mut_ok _ _ _ _ place
    have actual := Result.ok_injective written
    subst items
    rw [alloc.vec.Vec.set_val_eq, List.length_set, length]
    refine ⟨by omega, ?_⟩
    have atSlot : stack.len.val < (stack.items.val.set stack.len.val value).length := by simpa using inside
    rw [List.take_succ_eq_append_getElem atSlot, List.take_set_of_le (Nat.le_refl _)]
    simp
  · rename_i atEnd
    have endIndex : stack.len.val = stack.items.val.length := by
      have outside : stack.items.val.length ≤ stack.len.val := Nat.le_of_not_gt (by simpa using atEnd)
      omega
    rw [push_ok _ _ _ written, length, endIndex]
    simp

private abbrev WorkStack := opt.util.Stack (Std.U32 × Std.U32)

private def pendingNodes (stack : WorkStack) : List Std.U32 :=
  (stackEntries stack).reverse.map Prod.fst

/-- An edge stored in the producer's compressed sparse row table. -/
def CsrSuccessor (starts edges : Slice Std.U32) (source target : Std.U32) : Prop :=
  ∃ first endOffset : Std.U32, ∃ index : Nat,
    starts.val[source.val]? = some first ∧ starts.val[source.val + 1]? = some endOffset ∧
    first.val ≤ index ∧ index < endOffset.val ∧ edges.val[index]? = some target

private def ScannedPrefix (starts edges : Slice Std.U32) (seen : opt.util.BitSet)
    (entry : Std.U32 × Std.U32) : Prop :=
  ∃ first : Std.U32, starts.val[entry.1.val]? = some first ∧ first.val ≤ entry.2.val ∧
    ∀ index, first.val ≤ index → index < entry.2.val →
      ∀ target, edges.val[index]? = some target → bmem seen target.val = true

private def DiscoveryOrder (starts edges : Slice Std.U32) (ordered : List Std.U32) : Prop :=
  ∀ node ∈ ordered, node ≠ 0#u32 →
    ∃ predecessor, CsrSuccessor starts edges predecessor node ∧ [node, predecessor].Sublist ordered

private theorem discovery_pair_sublist (earlier later : List Std.U32) (child parent : Std.U32) :
    [child, parent].Sublist (earlier ++ child :: parent :: later) := by
  induction earlier with
  | nil => exact ((List.nil_sublist later).cons_cons parent).cons_cons child
  | cons head _ ih => exact List.Sublist.cons head ih

private structure PostorderState (starts edges : Slice Std.U32) (post : alloc.vec.Vec Std.U32)
    (seen : opt.util.BitSet) (stack : WorkStack) : Prop where
  bounded : stack.len.val ≤ stack.items.val.length
  distinct : (post.val ++ pendingNodes stack).Nodup
  tracked : ∀ node, bmem seen node.val = true ↔ node ∈ post.val ++ pendingNodes stack
  entryLast : (post.val ++ pendingNodes stack).getLast? = some 0#u32
  reached : ∀ node ∈ post.val ++ pendingNodes stack, Relation.ReflTransGen (CsrSuccessor starts edges) 0#u32 node
  complete : ∀ node ∈ post.val, ∀ target, CsrSuccessor starts edges node target → bmem seen target.val = true
  active : ∀ entry ∈ stackEntries stack, ScannedPrefix starts edges seen entry
  discovery : DiscoveryOrder starts edges (post.val ++ pendingNodes stack)

private theorem PostorderState.marked {starts edges post seen stack}
    (state : PostorderState starts edges post seen stack)
    {node : Std.U32} (member : node ∈ post.val ++ pendingNodes stack) :
    bmem seen node.val = true := (state.tracked node).mpr member

private theorem bit_insert_actual {before after : opt.util.BitSet} {index : Std.Usize} {inserted : Bool}
    (run : before.insert index = ok (inserted, after)) :
    inserted = !bmem before index.val ∧
      ∀ other, bmem after other = (bmem before other || decide (other = index.val)) := by
  obtain ⟨after', actual, verySame⟩ := insert_spec before index
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans actual))
  exact ⟨rfl, verySame⟩

private theorem nodup_insert_between {value : Std.U32} {before after : List Std.U32}
    (distinct : (before ++ after).Nodup) (fresh : value ∉ before ++ after) :
    (before ++ value :: after).Nodup := by
  induction before with
  | nil => exact List.nodup_cons.mpr ⟨fresh, distinct⟩
  | cons head tail ih =>
    simp only [List.cons_append, List.nodup_cons] at distinct ⊢
    have freshTail : value ∉ tail ++ after := fun present => fresh (List.mem_cons_of_mem head present)
    refine ⟨?_, ih distinct.2 freshTail⟩
    intro present
    simp only [List.mem_append, List.mem_cons] at present
    rcases present with inTail | same | inAfter
    · exact distinct.1 (List.mem_append_left _ inTail)
    · apply fresh
      rw [← same]
      exact List.mem_cons_self
    · exact distinct.1 (List.mem_append_right _ inAfter)

private theorem slice_lookup {table : Slice Std.U32} {index : Std.Usize} {value : Std.U32}
    (read : Slice.index_usize table index = ok value) :
    table.val[index.val]? = some value := by
  obtain ⟨inside, atIndex⟩ := sidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem inside, ← atIndex]

private theorem add_edge_offset {old next : Std.U32} (run : old + 1#u32 = ok next) :
    next.val = old.val + 1 := by
  have spec := UScalar.add_equiv old (1#u32)
  rw [run] at spec
  simp at spec
  simpa using spec.2.1

private theorem postorder_loop_order {starts edges : Slice Std.U32}
    {initial output : alloc.vec.Vec Std.U32} {visited : opt.util.BitSet} {pending : WorkStack}
    (invariant : PostorderState starts edges initial visited pending)
    (run : opt.cfg.dom_intervals_loop0 starts edges initial visited pending = ok output) :
    output.val.Nodup ∧ output.val.getLast? = some 0#u32 ∧
      (∀ node, node ∈ output.val ↔ Relation.ReflTransGen (CsrSuccessor starts edges) 0#u32 node) ∧
      DiscoveryOrder starts edges output.val := by
  unfold opt.cfg.dom_intervals_loop0 at run
  refine Extracted.loop_partial _
    (fun (post, seen, stack) => PostorderState starts edges post seen stack)
    (fun post => post.val.Nodup ∧ post.val.getLast? = some 0#u32 ∧
      (∀ node, node ∈ post.val ↔ Relation.ReflTransGen (CsrSuccessor starts edges) 0#u32 node) ∧
      DiscoveryOrder starts edges post.val)
    ?_ _ invariant _ run
  rintro ⟨post, seen, stack⟩ invariant
  constructor
  · intro result done
    simp only [opt.cfg.dom_intervals_loop0.body, opt.util.Stack.is_empty, bind_ok] at done
    split at done
    · rename_i empty
      cases ControlFlow.done.inj (Result.ok_injective done)
      have zero : stack.len.val = 0 := by
        rw [of_decide_eq_true empty]
        rfl
      have emptyNodes : pendingNodes stack = [] := by simp [pendingNodes, stackEntries, zero]
      have root : post.val.getLast? = some 0#u32 := by
        simpa only [emptyNodes, List.append_nil] using invariant.entryLast
      refine ⟨by simpa only [emptyNodes, List.append_nil] using invariant.distinct, root, ?_,
        by simpa only [emptyNodes, List.append_nil] using invariant.discovery⟩
      intro node
      constructor
      · intro known
        exact invariant.reached node (by simpa only [emptyNodes, List.append_nil] using known)
      · intro reaches
        induction reaches with
        | refl => exact List.mem_of_getLast? root
        | tail before edge included =>
          have marked := invariant.complete _ included _ edge
          simpa only [emptyNodes, List.append_nil] using (invariant.tracked _).mp marked
    · rw [bind_eq_ok] at done
      obtain ⟨⟨⟨node, _⟩, _⟩, _, done⟩ := done
      simp only [lift, bind_ok] at done
      change Std.bind ((UScalar.cast .Usize node) + 1#usize) _ = _ at done
      rw [bind_eq_ok] at done
      obtain ⟨_, _, done⟩ := done
      rw [bind_eq_ok] at done
      obtain ⟨_, _, done⟩ := done
      split at done
      · simp only [bind_eq_ok] at done
        obtain ⟨_, _, _, _, ⟨fresh, _⟩, _, done⟩ := done
        cases fresh <;> simp [bind_eq_ok] at done
      · simp only [bind_eq_ok] at done
        obtain ⟨_, _, ⟨_, _⟩, _, done⟩ := done
        simp at done
  · rintro ⟨nextPost, visited, nextStack⟩ step
    simp only [opt.cfg.dom_intervals_loop0.body, opt.util.Stack.is_empty, bind_ok] at step
    split at step
    · simp at step
    · rw [bind_eq_ok] at step
      obtain ⟨⟨⟨node, atEdge⟩, put⟩, top, step⟩ := step
      obtain ⟨below, before, putEntries⟩ := stack_top_entries top
      have beforeNodes : pendingNodes stack = node :: below.reverse.map Prod.fst := by
        simp [pendingNodes, before]
      simp only [lift, bind_ok] at step
      change Std.bind ((UScalar.cast .Usize node) + 1#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨endIndex, advancedIndex, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨stop, stopRead, step⟩ := step
      have stopAt : starts.val[node.val + 1]? = some stop := by
        simpa only [add1_ok _ _ advancedIndex, cast_usize] using slice_lookup stopRead
      obtain ⟨first, firstAt, lower, alreadyScanned⟩ :=
        invariant.active (node, atEdge) (by rw [before]; simp)
      dsimp only at firstAt lower alreadyScanned
      split at step
      · simp only [bind_eq_ok] at step
        rename_i inRow
        obtain ⟨advance, moved, successor, edgeRead, ⟨fresh, seen'⟩, marked, step⟩ := step
        obtain ⟨wasFresh, markedNow⟩ := bit_insert_actual marked
        obtain ⟨bounded, advanced⟩ := putEntries (node, advance)
        have advancedNodes : pendingNodes (put (node, advance)) = pendingNodes stack := by
          simp [pendingNodes, advanced, before]
        have retained {n : Std.U32} (known : bmem seen n.val = true) : bmem seen' n.val = true := by
          rw [markedNow, known]
          rfl
        have atTarget : edges.val[atEdge.val]? = some successor := by
          simpa only [cast_usize] using slice_lookup edgeRead
        have successorMarked : bmem seen' successor.val = true := by
          simp [markedNow]
        have seenSpec (n : Std.U32) : bmem seen' n.val = true ↔
            n ∈ post.val ++ pendingNodes stack ∨ n = successor := by
          have eq : n.val = successor.val ↔ n = successor := ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
          simp only [markedNow, cast_usize, Bool.or_eq_true, decide_eq_true_eq, invariant.tracked, eq]
        have scanned : ∀ entry ∈ stackEntries (put (node, advance)),
            ScannedPrefix starts edges seen' entry := by
          intro entry member
          rw [advanced, List.mem_append, List.mem_singleton] at member
          rcases member with belowTop | rfl
          · obtain ⟨begin, beginAt, low, consumed⟩ :=
              invariant.active entry (by rw [before]; exact List.mem_append_left _ belowTop)
            exact ⟨begin, beginAt, low, fun index hi lo target lookup =>
              retained (consumed index hi lo target lookup)⟩
          · have later := add_edge_offset moved
            refine ⟨first, firstAt, ?_, ?_⟩
            · change first.val ≤ advance.val
              exact lower.trans (by omega)
            · intro index ge lt target read
              change index < advance.val at lt
              by_cases earlier : index < atEdge.val
              · exact retained (alreadyScanned index ge earlier target read)
              · have here : index = atEdge.val := by omega
                subst index
                obtain rfl := Option.some.inj (atTarget.symm.trans read)
                exact successorMarked
        change (if fresh then do
          let entryStart ← Slice.index_usize starts (UScalar.cast .Usize successor)
          let pushed ← opt.util.Stack.push (BuiltinCopy (Std.U32 × Std.U32))
            (put (node, advance)) (successor, entryStart)
          ok (cont (post, seen', pushed))
          else ok (cont (post, seen', put (node, advance)))) = _ at step
        cases fresh
        · simp only [Bool.false_eq_true, ite_false] at step
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
          have oldBit := congrArg Bool.not wasFresh
          have already : successor ∈ post.val ++ pendingNodes stack :=
            (invariant.tracked _).mp (by simpa only [Bool.not_false, Bool.not_not, cast_usize] using oldBit.symm)
          refine ⟨bounded, advancedNodes.symm ▸ invariant.distinct, ?_,
            advancedNodes.symm ▸ invariant.entryLast, advancedNodes.symm ▸ invariant.reached,
            fun node member target edge => retained (invariant.complete node member target edge),
            scanned, advancedNodes.symm ▸ invariant.discovery⟩
          intro target
          rw [advancedNodes, seenSpec]
          exact ⟨fun h => h.elim id (fun eq => eq ▸ already), Or.inl⟩
        · simp only [ite_true, bind_eq_ok] at step
          obtain ⟨entryStart, childStart, pushed, pushedBy, step⟩ := step
          obtain ⟨fits, entries⟩ := stack_push_entries bounded pushedBy
          have pushedNodes : pendingNodes pushed = successor :: pendingNodes stack := by
            simp [pendingNodes, entries, advanced, before]
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
          have new : successor ∉ post.val ++ pendingNodes stack := by
            intro member
            have contradiction := invariant.marked member
            rw [cast_usize, contradiction] at wasFresh
            cases wasFresh
          refine ⟨fits, ?_, ?_, ?_, ?_,
            fun node member target edge => retained (invariant.complete node member target edge), ?_, ?_⟩
          · rw [pushedNodes]
            exact nodup_insert_between invariant.distinct new
          · rw [pushedNodes]
            intro n
            simp only [seenSpec, List.mem_append, List.mem_cons]
            tauto
          · rw [pushedNodes, beforeNodes]
            simpa [beforeNodes, List.getLast?_append] using invariant.entryLast
          · rw [pushedNodes]
            intro n member
            have either : n = successor ∨ n ∈ post.val ++ pendingNodes stack := by
              simpa [or_assoc, or_left_comm] using member
            rcases either with rfl | prior
            · have reached := invariant.reached node (by simp [beforeNodes])
              exact reached.tail ⟨first, stop, atEdge.val, firstAt, stopAt, lower, inRow, atTarget⟩
            · exact invariant.reached n prior
          · intro entry member
            rw [entries, List.mem_append, List.mem_singleton] at member
            rcases member with inStack | rfl
            · exact scanned entry inStack
            · refine ⟨entryStart, ?_, Nat.le_refl _, ?_⟩
              · simpa only [cast_usize] using slice_lookup childStart
              · intro index lo hi
                exact (Nat.not_lt_of_ge lo hi).elim
          · rw [pushedNodes, beforeNodes]
            intro child member nonroot
            have split : child = successor ∨ child ∈ post.val ++ node :: below.reverse.map Prod.fst := by
              simpa [or_assoc, or_left_comm] using member
            rcases split with same | prior
            · subst child
              refine ⟨node, ⟨first, stop, atEdge.val, firstAt, stopAt, lower, inRow, atTarget⟩, ?_⟩
              exact discovery_pair_sublist _ _ successor node
            · obtain ⟨parent, parentEdge, ordered⟩ :=
                invariant.discovery child (by simpa only [beforeNodes] using prior) nonroot
              refine ⟨parent, parentEdge, ordered.trans ?_⟩
              rw [beforeNodes]
              exact (List.Sublist.cons successor (List.Sublist.refl _)).append_left _
      · rename_i exhausted
        rw [bind_eq_ok] at step
        obtain ⟨pushed, appended, step⟩ := step
        rw [bind_eq_ok] at step
        obtain ⟨⟨removed, rest⟩, popped, step⟩ := step
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
        obtain ⟨fits, entries⟩ := stack_pop_entries popped
        have beforePop := (putEntries (node, atEdge)).2
        have updatePoint := beforePop.symm.trans entries
        have sameSizes : below.length = (stackEntries nextStack).length := by
          have sizes := congrArg List.length updatePoint
          simp only [List.length_append, List.length_singleton] at sizes
          omega
        obtain ⟨lower, _⟩ := List.append_inj updatePoint sameSizes
        have pendingAfter : pendingNodes nextStack = below.reverse.map Prod.fst :=
          congrArg (fun entries => entries.reverse.map Prod.fst) lower.symm
        have updated := push_ok _ _ _ appended
        have sameNodes : pushed.val ++ pendingNodes nextStack = post.val ++ pendingNodes stack := by
          simp [updated, pendingAfter, List.append_assoc, beforeNodes]
        refine ⟨fits, sameNodes.symm ▸ invariant.distinct, sameNodes.symm ▸ invariant.tracked,
          sameNodes.symm ▸ invariant.entryLast, sameNodes.symm ▸ invariant.reached, ?_, ?_,
          sameNodes.symm ▸ invariant.discovery⟩
        · intro source sourceMember target edge
          rw [updated, List.mem_append, List.mem_singleton] at sourceMember
          rcases sourceMember with earlier | rfl
          · exact invariant.complete source earlier target edge
          · obtain ⟨lo, hi, i, loAt, hiAt, bound, below, stored⟩ := edge
            obtain rfl := Option.some.inj (firstAt.symm.trans loAt)
            obtain rfl := Option.some.inj (stopAt.symm.trans hiAt)
            have finished : stop.val ≤ atEdge.val := Nat.le_of_not_gt exhausted
            exact alreadyScanned i bound (by omega) target stored
        · intro entry member
          rw [← lower] at member
          exact invariant.active entry (by rw [before]; exact List.mem_append_left _ member)

private theorem DominatorComputation.postorder_facts
    {count starts edges pre last} (run : DominatorComputation count starts edges pre last) :
    run.postorder.val.Nodup ∧ run.postorder.val.getLast? = some 0#u32 ∧
      (∀ node, node ∈ run.postorder.val ↔
        Relation.ReflTransGen (CsrSuccessor starts edges) 0#u32 node) ∧
      DiscoveryOrder starts edges run.postorder.val := by
  obtain ⟨empty, visited, _, emptyStack, entryStart, stack,
    initialized, stackMade, inserted, rootRow, entered, traversed⟩ := run.traversed
  obtain ⟨blank, allocated, noneMarked⟩ := new_spec count
  obtain rfl := Result.ok_injective (allocated.symm.trans initialized)
  have initial : emptyStack = { items := alloc.vec.Vec.new (Std.U32 × Std.U32), len := 0#usize } :=
    (Result.ok_injective stackMade).symm
  subst emptyStack
  obtain ⟨fits, entries⟩ := stack_push_entries (by simp) entered
  obtain ⟨_, markedNow⟩ := bit_insert_actual inserted
  have singleton : stackEntries stack = [(0#u32, entryStart)] := by
    rw [entries]
    simp [stackEntries]
  have pending : pendingNodes stack = [0#u32] := by simp [pendingNodes, singleton]
  have noPost : (alloc.vec.Vec.with_capacity Std.U32 count).val = [] := by
    rfl
  apply postorder_loop_order _ traversed
  refine ⟨fits, by simp [pending, noPost], ?_, by simp [pending, noPost], ?_,
    by simp [noPost], ?_, ?_⟩
  · intro node
    have zero : node.val = (0#u32 : Std.U32).val ↔ node = 0#u32 :=
      ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
    simp only [markedNow, noneMarked, Bool.false_or, decide_eq_true_eq,
      UScalar.ofNatCore_val_eq] at zero ⊢
    simpa only [pending, noPost, List.nil_append, List.mem_singleton] using zero
  · intro node present
    have atRoot : node = 0#u32 := by simpa [pending, noPost] using present
    subst node
    exact .refl
  · intro entry present
    rw [singleton, List.mem_singleton] at present
    subst entry
    refine ⟨entryStart, ?_, le_rfl, ?_⟩
    · simpa using slice_lookup rootRow
    · intro index lo hi
      exact (Nat.not_lt_of_ge lo hi).elim
  · intro node present nonroot
    exact (nonroot (by simpa [pending, noPost] using present)).elim

/-- The actual DFS lists exactly the reachable nodes once and finishes at entry. -/
theorem DominatorComputation.postorder_reachability
    {count starts edges pre last} (run : DominatorComputation count starts edges pre last) :
    run.postorder.val.Nodup ∧ run.postorder.val.getLast? = some 0#u32 ∧
      ∀ node, node ∈ run.postorder.val ↔
        Relation.ReflTransGen (CsrSuccessor starts edges) 0#u32 node :=
  ⟨run.postorder_facts.1, run.postorder_facts.2.1, run.postorder_facts.2.2.1⟩

/-- Every non-entry node of the actual postorder was discovered by an edge
from a node that finishes later in the traversal. -/
theorem DominatorComputation.postorder_discovery
    {count starts edges pre last} (run : DominatorComputation count starts edges pre last)
    (node : Std.U32) (member : node ∈ run.postorder.val) (nonroot : node ≠ 0#u32) :
    ∃ predecessor, CsrSuccessor starts edges predecessor node ∧
      [node, predecessor].Sublist run.postorder.val :=
  run.postorder_facts.2.2.2 node member nonroot

theorem DominatorComputation.postorder_nodup
    {count starts edges pre last} (run : DominatorComputation count starts edges pre last) :
    run.postorder.val.Nodup :=
  run.postorder_reachability.1

theorem DominatorComputation.production_rpo_rank
    {count starts edges pre last} (run : DominatorComputation count starts edges pre last) :
    ∀ rank, rank < run.postorder.val.length →
      ∀ node, run.postorder.val[run.postorder.val.length - 1 - rank]? = some node →
      (run.reverseIndices.val[node.val]?).map UScalar.val = some (rank % 2 ^ 32) :=
  run.reverse_index run.postorder_nodup

theorem DominatorComputation.numbered_iff_reachable
    {count starts edges pre last} (run : DominatorComputation count starts edges pre last)
    (fits : count.val ≤ opt.cfg.NONE.val) {node code : Std.U32}
    (atNode : run.reverseIndices.val[node.val]? = some code) :
    code ≠ opt.cfg.NONE ↔ Relation.ReflTransGen (CsrSuccessor starts edges) 0#u32 node :=
  (run.numbered_iff_postorder run.postorder_nodup fits atNode).trans (run.postorder_reachability.2.2 node)

private theorem sublist_pair_positions {nodes : List Std.U32} {first second : Std.U32}
    (ordered : [first, second].Sublist nodes) :
    ∃ i j : Nat, i < j ∧ nodes[i]? = some first ∧ nodes[j]? = some second := by
  induction nodes with
  | nil => cases ordered
  | cons head tail ih =>
    cases ordered with
    | cons _ prior =>
      obtain ⟨i, j, earlier, firstAt, secondAt⟩ := ih prior
      exact ⟨i + 1, j + 1, by omega, firstAt, secondAt⟩
    | cons_cons _ prior =>
      have member := prior.subset (List.mem_cons_self : second ∈ [second])
      obtain ⟨i, atSecond⟩ := List.mem_iff_getElem?.mp member
      exact ⟨0, i + 1, by omega, rfl, atSecond⟩

/-- DFS discovery gives each reachable non-entry node a predecessor of strictly
smaller production reverse postorder rank. -/
theorem DominatorComputation.earlier_predecessor
    {count starts edges pre last} (run : DominatorComputation count starts edges pre last)
    (fits : count.val ≤ opt.cfg.NONE.val) {node code : Std.U32}
    (atNode : run.reverseIndices.val[node.val]? = some code)
    (reachable : code ≠ opt.cfg.NONE) (nonroot : node ≠ 0#u32) :
    ∃ predecessor rank : Std.U32,
      CsrSuccessor starts edges predecessor node ∧
      run.reverseIndices.val[predecessor.val]? = some rank ∧ rank.val < code.val := by
  have found := (run.numbered_iff_postorder run.postorder_nodup fits atNode).mp reachable
  obtain ⟨predecessor, incoming, later⟩ := run.postorder_discovery node found nonroot
  obtain ⟨nodeIndex, predIndex, before, nodeAt, predAt⟩ := sublist_pair_positions later
  have nodeBound := (List.getElem?_eq_some_iff.mp nodeAt).1
  have predBound := (List.getElem?_eq_some_iff.mp predAt).1
  have sizeBound := (run.postorder_size run.postorder_nodup).trans fits
  have width : opt.cfg.NONE.val = 2 ^ 32 - 1 := by
    unfold opt.cfg.NONE core.num.U32.MAX
    rfl
  let nodeRank := run.postorder.val.length - 1 - nodeIndex
  let predRank := run.postorder.val.length - 1 - predIndex
  have nodeInverse : run.postorder.val.length - 1 - nodeRank = nodeIndex := by
    dsimp [nodeRank]
    omega
  have predInverse : run.postorder.val.length - 1 - predRank = predIndex := by
    dsimp [predRank]
    omega
  have nodeIn : nodeRank < run.postorder.val.length := by
    dsimp [nodeRank]
    omega
  have predIn : predRank < run.postorder.val.length := by
    dsimp [predRank]
    omega
  have nodeCode := run.production_rpo_rank nodeRank nodeIn node (nodeInverse.symm ▸ nodeAt)
  have predCode := run.production_rpo_rank predRank predIn predecessor (predInverse.symm ▸ predAt)
  rw [Nat.mod_eq_of_lt (by omega), atNode, Option.map_some] at nodeCode
  rw [Nat.mod_eq_of_lt (by omega)] at predCode
  cases atPred : run.reverseIndices.val[predecessor.val]? with
  | none => simp [atPred] at predCode
  | some codeBefore =>
    rw [atPred, Option.map_some] at predCode
    refine ⟨predecessor, codeBefore, incoming, atPred, ?_⟩
    rw [Option.some.inj predCode, Option.some.inj nodeCode]
    dsimp [nodeRank, predRank]
    omega

end BeamcProofs.Opt.FullPassSound.Gvn
