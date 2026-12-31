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

private def pendingNodes (stack : alloc.vec.Vec (Std.U32 × Std.U32)) (sp : Std.Usize) : List Std.U32 :=
  (stack.val.take sp.val).reverse.map Prod.fst

/-- An edge stored in the producer's compressed sparse row table. -/
def CsrSuccessor (starts edges : Slice Std.U32) (source target : Std.U32) : Prop :=
  ∃ first endOffset : Std.U32, ∃ index : Nat,
    starts.val[source.val]? = some first ∧ starts.val[source.val + 1]? = some endOffset ∧
    first.val ≤ index ∧ index < endOffset.val ∧ edges.val[index]? = some target

private def ScannedPrefix (starts edges : Slice Std.U32) (visited : alloc.vec.Vec Bool)
    (entry : Std.U32 × Std.U32) : Prop :=
  ∃ first : Std.U32, starts.val[entry.1.val]? = some first ∧ first.val ≤ entry.2.val ∧
    ∀ index, first.val ≤ index → index < entry.2.val →
      ∀ target, edges.val[index]? = some target → visited.val[target.val]? = some true

private def DiscoveryOrder (starts edges : Slice Std.U32) (ordered : List Std.U32) : Prop :=
  ∀ node ∈ ordered, node ≠ 0#u32 →
    ∃ predecessor, CsrSuccessor starts edges predecessor node ∧ [node, predecessor].Sublist ordered

private theorem discovery_pair_sublist (earlier later : List Std.U32) (child parent : Std.U32) :
    [child, parent].Sublist (earlier ++ child :: parent :: later) := by
  induction earlier with
  | nil => exact ((List.nil_sublist later).cons_cons parent).cons_cons child
  | cons head _ ih => exact List.Sublist.cons head ih

private structure PostorderState (starts edges : alloc.vec.Vec Std.U32) (post : alloc.vec.Vec Std.U32)
    (visited : alloc.vec.Vec Bool) (stack : alloc.vec.Vec (Std.U32 × Std.U32)) (sp : Std.Usize) : Prop where
  bounded : sp.val ≤ stack.val.length
  distinct : (post.val ++ pendingNodes stack sp).Nodup
  tracked : ∀ node, visited.val[node.val]? = some true ↔ node ∈ post.val ++ pendingNodes stack sp
  entryLast : (post.val ++ pendingNodes stack sp).getLast? = some 0#u32
  reached : ∀ node ∈ post.val ++ pendingNodes stack sp,
    Relation.ReflTransGen (CsrSuccessor starts.deref edges.deref) 0#u32 node
  complete : ∀ node ∈ post.val, ∀ target,
    CsrSuccessor starts.deref edges.deref node target → visited.val[target.val]? = some true
  active : ∀ entry ∈ stack.val.take sp.val, ScannedPrefix starts.deref edges.deref visited entry
  discovery : DiscoveryOrder starts.deref edges.deref (post.val ++ pendingNodes stack sp)

private theorem PostorderState.marked {starts edges post visited stack sp}
    (state : PostorderState starts edges post visited stack sp)
    {node : Std.U32} (member : node ∈ post.val ++ pendingNodes stack sp) :
    visited.val[node.val]? = some true := (state.tracked node).mpr member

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

private theorem vec_lookup_u32 {table : alloc.vec.Vec Std.U32} {index : Std.Usize} {value : Std.U32}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) table index = ok value) :
    table.val[index.val]? = some value := by
  obtain ⟨inside, atIndex⟩ := vidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem inside, ← atIndex]

private theorem add_edge_offset {old next : Std.U32} (run : old + 1#u32 = ok next) :
    next.val = old.val + 1 := by
  have spec := UScalar.add_equiv old (1#u32)
  rw [run] at spec
  simp at spec
  simpa using spec.2.1

private theorem stack_take_top {α : Type} {stack : alloc.vec.Vec α} {sp i : Std.Usize} {top : α}
    (sub : sp - 1#usize = ok i)
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) stack i = ok top) :
    sp.val = i.val + 1 ∧ stack.val.take sp.val = stack.val.take i.val ++ [top] := by
  have len := stack_length_after_subtraction sub
  obtain ⟨inside, atTop⟩ := vidx_ok _ _ _ read
  refine ⟨len, ?_⟩
  rw [len, List.take_succ_eq_append_getElem inside, ← atTop]

private theorem stack_take_set_top {α : Type} {stack : alloc.vec.Vec α} {sp i : Std.Usize} {value : α}
    (len : sp.val = i.val + 1) (inside : i.val < stack.val.length) :
    (stack.set i value).val.length = stack.val.length ∧
      (stack.set i value).val.take sp.val = stack.val.take i.val ++ [value] := by
  have inSet : i.val < (stack.val.set i.val value).length := by simpa using inside
  simp only [alloc.vec.Vec.set_val_eq]
  refine ⟨List.length_set, ?_⟩
  rw [len, List.take_succ_eq_append_getElem inSet, List.take_set_of_le (Nat.le_refl _)]
  simp

private theorem postorder_loop_order {starts edges : alloc.vec.Vec Std.U32}
    {initial output : alloc.vec.Vec Std.U32} {visited : alloc.vec.Vec Bool}
    {pending : alloc.vec.Vec (Std.U32 × Std.U32)} {sp : Std.Usize}
    (invariant : PostorderState starts edges initial visited pending sp)
    (run : ssa.verify.dominators_loop0 starts edges initial visited pending sp = ok output) :
    output.val.Nodup ∧ output.val.getLast? = some 0#u32 ∧
      (∀ node, node ∈ output.val ↔
        Relation.ReflTransGen (CsrSuccessor starts.deref edges.deref) 0#u32 node) ∧
      DiscoveryOrder starts.deref edges.deref output.val := by
  unfold ssa.verify.dominators_loop0 at run
  refine Extracted.loop_partial _
    (fun (post, vis, stack, cur) => PostorderState starts edges post vis stack cur)
    (fun post => post.val.Nodup ∧ post.val.getLast? = some 0#u32 ∧
      (∀ node, node ∈ post.val ↔
        Relation.ReflTransGen (CsrSuccessor starts.deref edges.deref) 0#u32 node) ∧
      DiscoveryOrder starts.deref edges.deref post.val)
    ?_ _ invariant _ run
  rintro ⟨post, vis, stack, cur⟩ invariant
  constructor
  · intro result done
    simp only [ssa.verify.dominators_loop0.body] at done
    split at done
    · simp only [bind_eq_ok, lift, bind_ok] at done
      obtain ⟨_, _, ⟨_, _⟩, _, done⟩ := done
      obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp done
      obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp done
      split at done
      · simp only [bind_eq_ok] at done
        obtain ⟨_, _, ⟨⟨_, _⟩, _⟩, _, done⟩ := done
        obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp done
        obtain ⟨b, _, done⟩ := (bind_eq_ok _ _ _).mp done
        cases b
        · obtain ⟨⟨_, _⟩, _, done⟩ := (bind_eq_ok _ _ _).mp done
          obtain ⟨⟨_, _⟩, _, done⟩ := (bind_eq_ok _ _ _).mp done
          obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp done
          cases Result.ok_injective done
        · simp at done
      · simp [bind_eq_ok] at done
    · rename_i empty
      cases ControlFlow.done.inj (Result.ok_injective done)
      have zero : cur.val = 0 := Nat.eq_zero_of_not_pos (by simpa using empty)
      have emptyNodes : pendingNodes stack cur = [] := by simp [pendingNodes, zero]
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
  · rintro ⟨nextPost, nextVis, nextStack, nextSp⟩ step
    simp only [ssa.verify.dominators_loop0.body] at step
    split at step
    · rename_i nonempty
      simp only [bind_eq_ok, lift, bind_ok] at step
      obtain ⟨i, subOk, ⟨node, atEdge⟩, topRead, step⟩ := step
      obtain ⟨curEq, before⟩ := stack_take_top subOk topRead
      have beforeNodes : pendingNodes stack cur = node :: (stack.val.take i.val).reverse.map Prod.fst := by
        simp [pendingNodes, before]
      obtain ⟨endIdx, endIdxOk, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨stop, stopRead, step⟩ := (bind_eq_ok _ _ _).mp step
      have stopAt : starts.deref.val[node.val + 1]? = some stop := by
        simpa only [BeamcProofs.Ssa.deref_val, add1_ok _ _ endIdxOk, cast_usize] using vec_lookup_u32 stopRead
      obtain ⟨first, firstAt, lower, alreadyScanned⟩ :=
        invariant.active (node, atEdge) (by rw [before]; simp)
      dsimp only at firstAt lower alreadyScanned
      split at step
      · rename_i inRow
        obtain ⟨advance, moved, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨⟨topNode, topEdge⟩, put⟩, topMut, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨successor, edgeRead, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨seenFlag, seenRead, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨topIn, topEq, rfl⟩ := vidx_mut_ok _ _ _ _ topMut
        obtain ⟨_, hte⟩ := vidx_ok _ _ _ topRead
        have topPair : (topNode, topEdge) = (node, atEdge) := topEq.trans hte.symm
        obtain ⟨hnodeEq, _⟩ := Prod.mk.inj topPair
        subst topNode
        obtain ⟨stack1Len, advanced⟩ := stack_take_set_top (value := (node, advance)) curEq topIn
        have advancedNodes : pendingNodes (stack.set i (node, advance)) cur = pendingNodes stack cur := by
          unfold pendingNodes
          rw [advanced, before]
          simp
        have atTarget : edges.deref.val[atEdge.val]? = some successor := by
          simpa only [BeamcProofs.Ssa.deref_val, cast_usize] using vec_lookup_u32 edgeRead
        obtain ⟨seenIn, seenEq⟩ := vidx_ok _ _ _ seenRead
        have seenAt : vis.val[successor.val]? = some seenFlag := by
          rw [← cast_usize successor, List.getElem?_eq_getElem seenIn, ← seenEq]
        cases seenFlag
        · simp only [Bool.false_eq_true, ite_false] at step
          obtain ⟨⟨_, visPut⟩, visMut, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨visIn, _, rfl⟩ := vidx_mut_ok _ _ _ _ visMut
          obtain ⟨⟨vis1, stack2⟩, pushBranch, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨sp1, spOk, step⟩ := (bind_eq_ok _ _ _).mp step
          have heq := ControlFlow.cont.inj (Result.ok_injective step)
          simp only [Prod.mk.injEq] at heq
          obtain ⟨hnp, hnv, hns, hni⟩ := heq
          subst nextPost nextVis nextStack nextSp
          have spEq := add1_ok _ _ spOk
          have visSetVal : (vis.set (UScalar.cast .Usize successor) true).val =
              vis.val.set successor.val true := by rw [alloc.vec.Vec.set_val_eq, cast_usize]
          have retained {n : Std.U32} (known : vis.val[n.val]? = some true) :
              (vis.set (UScalar.cast .Usize successor) true).val[n.val]? = some true := by
            rw [visSetVal]
            by_cases eq : successor.val = n.val
            · rw [eq, List.getElem?_set_self (by simpa [eq, cast_usize] using visIn)]
            · rwa [List.getElem?_set_ne eq]
          have seenSpec (n : Std.U32) :
              (vis.set (UScalar.cast .Usize successor) true).val[n.val]? = some true ↔
                n ∈ post.val ++ pendingNodes stack cur ∨ n = successor := by
            rw [visSetVal]
            by_cases eq : n = successor
            · subst n
              simp [List.getElem?_set_self (by simpa [cast_usize] using visIn)]
            · have ne : successor.val ≠ n.val := fun h => eq (UScalar.eq_of_val_eq h.symm)
              simp [List.getElem?_set_ne ne, invariant.tracked, eq]
          have successorMarked :
              (vis.set (UScalar.cast .Usize successor) true).val[successor.val]? = some true := by
            simp [visSetVal, List.getElem?_set_self (by simpa [cast_usize] using visIn)]
          have new : successor ∉ post.val ++ pendingNodes stack cur := by
            intro member
            have contradiction := invariant.marked member
            rw [seenAt] at contradiction
            cases contradiction
          have scanned : ∀ entry ∈ (stack.set i (node, advance)).val.take cur.val,
              ScannedPrefix starts.deref edges.deref (vis.set (UScalar.cast .Usize successor) true) entry := by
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
          have pushSpec : ∃ entryStart : Std.U32,
              starts.deref.val[successor.val]? = some entryStart ∧
              vis1 = vis.set (UScalar.cast .Usize successor) true ∧
              sp1.val ≤ stack2.val.length ∧
              stack2.val.take sp1.val =
                (stack.set i (node, advance)).val.take cur.val ++ [(successor, entryStart)] := by
            split at pushBranch
            · rename_i hasRoom
              simp only [bind_eq_ok] at pushBranch
              obtain ⟨entryStart, childStart, ⟨_, put2⟩, slotMut, pushEq⟩ := pushBranch
              obtain ⟨hv1, hs2⟩ := Prod.mk.inj (Result.ok_injective pushEq)
              subst vis1 stack2
              obtain ⟨slotIn, _, rfl⟩ := vidx_mut_ok _ _ _ _ slotMut
              refine ⟨entryStart, by simpa [BeamcProofs.Ssa.deref_val, cast_usize] using vec_lookup_u32 childStart,
                rfl, ?_, ?_⟩
              · rw [alloc.vec.Vec.set_val_eq, List.length_set, spEq]
                exact hasRoom
              · rw [alloc.vec.Vec.set_val_eq, spEq,
                  List.take_succ_eq_append_getElem (by simpa using slotIn),
                  List.take_set_of_le (Nat.le_refl _)]
                simp
            · rename_i atEnd
              simp only [bind_eq_ok] at pushBranch
              obtain ⟨entryStart, childStart, pushed, pushedBy, pushEq⟩ := pushBranch
              obtain ⟨hv1, hs2⟩ := Prod.mk.inj (Result.ok_injective pushEq)
              subst vis1 stack2
              have curIsLen : cur.val = (stack.set i (node, advance)).val.length := by
                have ge : (stack.set i (node, advance)).val.length ≤ cur.val :=
                  Nat.le_of_not_gt (by simpa using atEnd)
                have le := stack1Len ▸ invariant.bounded
                omega
              have pushVal := push_ok _ _ _ pushedBy
              refine ⟨entryStart, by simpa [BeamcProofs.Ssa.deref_val, cast_usize] using vec_lookup_u32 childStart,
                rfl, ?_, ?_⟩
              · rw [pushVal, List.length_append, List.length_singleton, spEq, curIsLen]
              · rw [pushVal, spEq, curIsLen]
                simp [List.take_append]
          obtain ⟨entryStart, childStartAt, rfl, fits, entries⟩ := pushSpec
          have pushedNodes : pendingNodes stack2 sp1 = successor :: pendingNodes stack cur := by
            unfold pendingNodes
            rw [entries, advanced, before]
            simp
          refine ⟨fits, ?_, ?_, ?_, ?_,
            fun n member target edge => retained (invariant.complete n member target edge), ?_, ?_⟩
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
            have either : n = successor ∨ n ∈ post.val ++ pendingNodes stack cur := by
              simpa [or_assoc, or_left_comm] using member
            rcases either with rfl | prior
            · have reached := invariant.reached node (by simp [beforeNodes])
              exact reached.tail ⟨first, stop, atEdge.val, firstAt, stopAt, lower, inRow, atTarget⟩
            · exact invariant.reached n prior
          · intro entry member
            rw [entries, List.mem_append, List.mem_singleton] at member
            rcases member with inStack | rfl
            · exact scanned entry inStack
            · exact ⟨entryStart, childStartAt, Nat.le_refl _,
                fun _ lo hi => (Nat.not_lt_of_ge lo hi).elim⟩
          · rw [pushedNodes, beforeNodes]
            intro child member nonroot
            have split : child = successor ∨
                child ∈ post.val ++ node :: (stack.val.take i.val).reverse.map Prod.fst := by
              simpa [or_assoc, or_left_comm] using member
            rcases split with same | prior
            · subst child
              exact ⟨node, ⟨first, stop, atEdge.val, firstAt, stopAt, lower, inRow, atTarget⟩,
                discovery_pair_sublist _ _ successor node⟩
            · obtain ⟨parent, parentEdge, ordered⟩ :=
                invariant.discovery child (by simpa only [beforeNodes] using prior) nonroot
              refine ⟨parent, parentEdge, ordered.trans ?_⟩
              rw [beforeNodes]
              exact (List.Sublist.cons successor (List.Sublist.refl _)).append_left _
        · simp only [ite_true] at step
          have heq := ControlFlow.cont.inj (Result.ok_injective step)
          simp only [Prod.mk.injEq] at heq
          obtain ⟨hnp, hnv, hns, hni⟩ := heq
          subst nextPost nextVis nextStack nextSp
          have scanned : ∀ entry ∈ (stack.set i (node, advance)).val.take cur.val,
              ScannedPrefix starts.deref edges.deref vis entry := by
            intro entry member
            rw [advanced, List.mem_append, List.mem_singleton] at member
            rcases member with belowTop | rfl
            · exact invariant.active entry (by rw [before]; exact List.mem_append_left _ belowTop)
            · have later := add_edge_offset moved
              refine ⟨first, firstAt, ?_, ?_⟩
              · change first.val ≤ advance.val
                exact lower.trans (by omega)
              · intro index ge lt target read
                change index < advance.val at lt
                by_cases earlier : index < atEdge.val
                · exact alreadyScanned index ge earlier target read
                · have here : index = atEdge.val := by omega
                  subst index
                  obtain rfl := Option.some.inj (atTarget.symm.trans read)
                  exact seenAt
          refine ⟨stack1Len.symm ▸ invariant.bounded,
            advancedNodes.symm ▸ invariant.distinct,
            advancedNodes.symm ▸ invariant.tracked,
            advancedNodes.symm ▸ invariant.entryLast,
            advancedNodes.symm ▸ invariant.reached,
            invariant.complete,
            scanned,
            advancedNodes.symm ▸ invariant.discovery⟩
      · rename_i exhausted
        rw [bind_eq_ok] at step
        obtain ⟨pushed, appended, step⟩ := step
        have heq := ControlFlow.cont.inj (Result.ok_injective step)
        simp only [Prod.mk.injEq] at heq
        obtain ⟨hnp, hnv, hns, hni⟩ := heq
        subst nextPost nextVis nextStack nextSp
        have updated := push_ok _ _ _ appended
        have pendingAfter : pendingNodes stack i = (stack.val.take i.val).reverse.map Prod.fst := rfl
        have sameNodes : pushed.val ++ pendingNodes stack i = post.val ++ pendingNodes stack cur := by
          simp [updated, pendingAfter, List.append_assoc, beforeNodes]
        refine ⟨by have := invariant.bounded; omega, sameNodes.symm ▸ invariant.distinct, sameNodes.symm ▸ invariant.tracked,
          sameNodes.symm ▸ invariant.entryLast, sameNodes.symm ▸ invariant.reached, ?_, ?_,
          sameNodes.symm ▸ invariant.discovery⟩
        · intro source sourceMember target edge
          rw [updated, List.mem_append, List.mem_singleton] at sourceMember
          rcases sourceMember with earlier | rfl
          · exact invariant.complete source earlier target edge
          · obtain ⟨lo, hi, idx, loAt, hiAt, bound, below, stored⟩ := edge
            obtain rfl := Option.some.inj (firstAt.symm.trans loAt)
            obtain rfl := Option.some.inj (stopAt.symm.trans hiAt)
            have finished : stop.val ≤ atEdge.val := Nat.le_of_not_gt exhausted
            exact alreadyScanned idx bound (by omega) target stored
        · intro entry member
          exact invariant.active entry (by rw [before]; exact List.mem_append_left _ member)
    · simp at step

private theorem DominatorComputation.postorder_facts
    {g count idom rpoIdx pre last} (run : DominatorComputation g count idom rpoIdx pre last) :
    run.postorder.val.Nodup ∧ run.postorder.val.getLast? = some 0#u32 ∧
      (∀ node, node ∈ run.postorder.val ↔
        Relation.ReflTransGen (CsrSuccessor g.sstart.deref g.slist.deref) 0#u32 node) ∧
      DiscoveryOrder g.sstart.deref g.slist.deref run.postorder.val := by
  obtain ⟨visited, stack, entryStart, visited1,
    visitedAllocated, startRead, stackMade, rfl, traversed⟩ := run.traversed
  have visSpec := alloc.vec.Vec.resize_spec core.clone.CloneBool (alloc.vec.Vec.new Bool)
    count false rfl
  rw [visitedAllocated] at visSpec
  have visContents : visited.val = List.replicate count.val false := by
    simpa [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.resize]
      using (WP.spec_ok visited).mp visSpec
  have startAt : g.sstart.deref.val[0]? = some entryStart := by
    simpa only [BeamcProofs.Ssa.deref_val, UScalar.ofNatCore_val_eq] using vec_lookup_u32 startRead
  have stackVal : stack.val = [(0#u32, entryStart)] := by
    simpa [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val]
      using push_ok _ _ _ stackMade
  have pending : pendingNodes stack 1#usize = [0#u32] := by
    simp [pendingNodes, stackVal]
  have noPost : (alloc.vec.Vec.with_capacity Std.U32 count).val = [] := rfl
  have vis1Val : (visited.set 0#usize true).val = visited.val.set 0 true := by
    rw [alloc.vec.Vec.set_val_eq]; rfl
  have countPos : 0 < count.val := run.countPos
  apply postorder_loop_order _ traversed
  refine ⟨by simp [stackVal], by simp [pending, noPost], ?_, by simp [pending, noPost], ?_,
    by simp [noPost], ?_, ?_⟩
  · intro node
    rw [vis1Val]
    by_cases eq : node = 0#u32
    · subst node
      have hv : 0 < visited.val.length := by simpa [visContents] using countPos
      simp [pending, noPost, List.getElem?_set_self hv]
    · have ne : 0 ≠ node.val := fun h => eq (UScalar.eq_of_val_eq (by simpa using h.symm))
      simp [pending, noPost, List.getElem?_set_ne ne, visContents, List.getElem?_replicate, eq]
  · intro node present
    have atRoot : node = 0#u32 := by simpa [pending, noPost] using present
    subst node
    exact .refl
  · intro entry present
    rw [stackVal, List.take_of_length_le (by simp), List.mem_singleton] at present
    subst entry
    exact ⟨entryStart, startAt, le_rfl, fun _ lo hi => (Nat.not_lt_of_ge lo hi).elim⟩
  · intro node present nonroot
    exact (nonroot (by simpa [pending, noPost] using present)).elim

/-- The actual DFS lists exactly the reachable nodes once and finishes at entry. -/
theorem DominatorComputation.postorder_reachability
    {g count idom rpoIdx pre last} (run : DominatorComputation g count idom rpoIdx pre last) :
    run.postorder.val.Nodup ∧ run.postorder.val.getLast? = some 0#u32 ∧
      ∀ node, node ∈ run.postorder.val ↔
        Relation.ReflTransGen (CsrSuccessor g.sstart.deref g.slist.deref) 0#u32 node :=
  ⟨run.postorder_facts.1, run.postorder_facts.2.1, run.postorder_facts.2.2.1⟩

/-- Every non-entry node of the actual postorder was discovered by an edge
from a node that finishes later in the traversal. -/
theorem DominatorComputation.postorder_discovery
    {g count idom rpoIdx pre last} (run : DominatorComputation g count idom rpoIdx pre last)
    (node : Std.U32) (member : node ∈ run.postorder.val) (nonroot : node ≠ 0#u32) :
    ∃ predecessor, CsrSuccessor g.sstart.deref g.slist.deref predecessor node ∧
      [node, predecessor].Sublist run.postorder.val :=
  run.postorder_facts.2.2.2 node member nonroot

theorem DominatorComputation.postorder_nodup
    {g count idom rpoIdx pre last} (run : DominatorComputation g count idom rpoIdx pre last) :
    run.postorder.val.Nodup :=
  run.postorder_reachability.1

theorem DominatorComputation.production_rpo_rank
    {g count idom rpoIdx pre last} (run : DominatorComputation g count idom rpoIdx pre last) :
    ∀ rank, rank < run.postorder.val.length →
      ∀ node, run.postorder.val[run.postorder.val.length - 1 - rank]? = some node →
      (rpoIdx.val[node.val]?).map UScalar.val = some (rank % 2 ^ 32) :=
  run.reverse_index run.postorder_nodup

theorem DominatorComputation.numbered_iff_reachable
    {g count idom rpoIdx pre last} (run : DominatorComputation g count idom rpoIdx pre last)
    (fits : count.val ≤ opt.cfg.NONE.val) {node code : Std.U32}
    (atNode : rpoIdx.val[node.val]? = some code) :
    code ≠ opt.cfg.NONE ↔ Relation.ReflTransGen (CsrSuccessor g.sstart.deref g.slist.deref) 0#u32 node :=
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
    {g count idom rpoIdx pre last} (run : DominatorComputation g count idom rpoIdx pre last)
    (fits : count.val ≤ opt.cfg.NONE.val) {node code : Std.U32}
    (atNode : rpoIdx.val[node.val]? = some code)
    (reachable : code ≠ opt.cfg.NONE) (nonroot : node ≠ 0#u32) :
    ∃ predecessor rank : Std.U32,
      CsrSuccessor g.sstart.deref g.slist.deref predecessor node ∧
      rpoIdx.val[predecessor.val]? = some rank ∧ rank.val < code.val := by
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
  cases atPred : rpoIdx.val[predecessor.val]? with
  | none => simp [atPred] at predCode
  | some codeBefore =>
    rw [atPred, Option.map_some] at predCode
    refine ⟨predecessor, codeBefore, incoming, atPred, ?_⟩
    rw [Option.some.inj predCode, Option.some.inj nodeCode]
    dsimp [nodeRank, predRank]
    omega

end BeamcProofs.Opt.FullPassSound.Gvn
