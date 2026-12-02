import BeamcProofs.Opt.FullPassSound.Gvn.Dfs

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem insert_spec)
open BeamcProofs.Ssa (bind_eq_ok cast_usize push_ok)

private abbrev BlockStack := opt.util.Stack (Std.U32 × Std.U32)

private def openBlocks (stack : BlockStack) : List Std.U32 :=
  (stackEntries stack).reverse.map Prod.fst

private structure BlockVisitState (post : alloc.vec.Vec Std.U32)
    (seen : opt.util.BitSet) (stack : BlockStack) : Prop where
  bounded : stack.len.val ≤ stack.items.val.length
  distinct : (post.val ++ openBlocks stack).Nodup
  recorded : ∀ block ∈ post.val ++ openBlocks stack, bmem seen block.val = true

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

private theorem block_postorder_loop_nodup {succs : Slice (alloc.vec.Vec Std.U32)}
    {initial output : alloc.vec.Vec Std.U32} {seen : opt.util.BitSet} {stack : BlockStack}
    (valid : BlockVisitState initial seen stack)
    (run : opt.cfg.post_order_loop succs initial seen stack = ok output) :
    output.val.Nodup := by
  unfold opt.cfg.post_order_loop at run
  refine Extracted.loop_partial _ (fun (post, seen, stack) => BlockVisitState post seen stack)
    (fun result => result.val.Nodup) ?_ _ valid _ run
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
      simpa [openBlocks, stackEntries, zero] using valid.distinct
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
      obtain ⟨_, _, step⟩ := step
      split at step
      · simp only [bind_eq_ok] at step
        obtain ⟨later, _, _, _, successor, _, ⟨fresh, updated⟩, inserted, step⟩ := step
        obtain ⟨wasFresh, seenNow⟩ := insert_visited_block inserted
        have keeps {node} (known : bmem visited node = true) : bmem updated node = true := by
          simp [seenNow, known]
        have ⟨bounded, advanced⟩ := putEntries (block, later)
        have sameBlocks : openBlocks (put (block, later)) = openBlocks stack := by
          simp [openBlocks, advanced, before]
        change (if fresh then do
          let pushed ← opt.util.Stack.push (BuiltinCopy (Std.U32 × Std.U32))
            (put (block, later)) (successor, 0#u32)
          ok (cont (post, updated, pushed))
          else ok (cont (post, updated, put (block, later)))) = _ at step
        cases fresh
        · simp only [Bool.false_eq_true, ite_false] at step
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
          refine ⟨bounded, sameBlocks.symm ▸ valid.distinct, ?_⟩
          intro node present
          exact keeps (valid.recorded node (sameBlocks ▸ present))
        · simp only [ite_true, bind_eq_ok] at step
          obtain ⟨pushed, pushedBy, step⟩ := step
          obtain ⟨fits, rows⟩ := stack_push_entries bounded pushedBy
          have pushedBlocks : openBlocks pushed = successor :: openBlocks stack := by
            simp [openBlocks, rows, advanced, before]
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
          have isNew : successor ∉ post.val ++ openBlocks stack := by
            intro known
            rw [cast_usize, valid.recorded successor known] at wasFresh
            cases wasFresh
          refine ⟨fits, ?_, ?_⟩
          · rw [pushedBlocks]
            exact append_new_block valid.distinct isNew
          · intro node present
            rw [pushedBlocks, List.mem_append, List.mem_cons] at present
            rcases present with previous | rfl | previous
            · exact keeps (valid.recorded node (List.mem_append_left _ previous))
            · simp [seenNow]
            · exact keeps (valid.recorded node (List.mem_append_right _ previous))
      · simp only [bind_eq_ok] at step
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
        exact ⟨fits, sameNodes.symm ▸ valid.distinct, sameNodes.symm ▸ valid.recorded⟩

private theorem block_postorder_nodup {succs : Slice (alloc.vec.Vec Std.U32)}
    {post : alloc.vec.Vec Std.U32} (run : opt.cfg.post_order succs = ok post) :
    post.val.Nodup := by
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
    apply block_postorder_loop_nodup ?_ run
    refine ⟨fits, by simp [noPost, pending], ?_⟩
    intro node included
    have atRoot : node = 0#u32 := by simpa [noPost, pending] using included
    subst node
    simp [recorded]
  · cases Result.ok_injective run
    simp [alloc.vec.Vec.with_capacity]



private theorem swap_keeps_distinct {original swapped : Slice Std.U32} {left right : Usize}
    (distinct : original.val.Nodup) (withinLeft : left.val < original.val.length)
    (withinRight : right.val < original.val.length)
    (made : core.slice.Slice.swap original left right = ok swapped) :
    swapped.val.length = original.val.length ∧ swapped.val.Nodup := by
  have spec := core.slice.Slice.swap_spec original left right withinLeft withinRight
  rw [made] at spec
  obtain ⟨length, atLeft, atRight, otherwise⟩ := (WP.spec_ok swapped).mp spec
  change swapped.val.length = original.val.length at length
  let other (index : Nat) :=
    if index = left.val then right.val else if index = right.val then left.val else index
  have inside (index : Nat) (bound : index < swapped.val.length) : other index < original.val.length := by
    unfold other
    split
    · exact withinRight
    · split
      · exact withinLeft
      · rwa [length] at bound
  have agrees (index : Nat) (bound : index < swapped.val.length) :
      swapped.val[index] = original.val[other index]'(inside index bound) := by
    rw [← getElem!_pos swapped.val index bound, ← getElem!_pos original.val (other index) (inside index bound)]
    unfold other
    split
    · rename_i same
      simpa only [same] using atLeft
    · rename_i differsLeft
      split
      · rename_i same
        simpa only [same] using atRight
      · rename_i differsRight
        exact otherwise index differsLeft differsRight
  have involutive : Function.Involutive other := by
    intro index
    by_cases same : left.val = right.val
    · by_cases atRight : index = right.val
      · simp [other, same, atRight]
      · simp [other, same, atRight]
    · by_cases atLeft : index = left.val
      · simp [other, atLeft, Ne.symm same]
      · by_cases atRight : index = right.val
        · simp [other, atRight, Ne.symm same]
        · simp [other, atLeft, atRight]
  refine ⟨length, List.pairwise_iff_getElem.mpr ?_⟩
  intro first second firstIn secondIn order equal
  rw [agrees first firstIn, agrees second secondIn] at equal
  have same := distinct.getElem_inj_iff.mp equal
  exact (Nat.ne_of_lt order) (involutive.injective same)

private theorem reverse_keeps_distinct {original reversed : Slice Std.U32}
    (distinct : original.val.Nodup) (run : opt.cfg.reverse_in_place original = ok reversed) :
    reversed.val.Nodup := by
  unfold opt.cfg.reverse_in_place opt.cfg.reverse_in_place_loop at run
  refine Extracted.loop_partial _ (fun (values, _) =>
    values.val.length = original.val.length ∧ values.val.Nodup)
    (fun values => values.val.Nodup) ?_ _ ⟨rfl, distinct⟩ _ run
  rintro ⟨values, index⟩ ⟨length, distinct⟩
  constructor
  · intro result done
    simp only [opt.cfg.reverse_in_place_loop.body, bind_eq_ok] at done
    obtain ⟨_, _, done⟩ := done
    split at done
    · simp [bind_eq_ok] at done
    · cases ControlFlow.done.inj (Result.ok_injective done)
      exact distinct
  · rintro ⟨next, nextIndex⟩ more
    simp only [opt.cfg.reverse_in_place_loop.body, bind_eq_ok] at more
    obtain ⟨half, divided, more⟩ := more
    split at more
    · rename_i belowHalf
      simp only [bind_eq_ok] at more
      obtain ⟨last, decremented, opposite, subtracted, swapped, exchanged, advanced, incremented, more⟩ := more
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
      have halfSpec := Usize.div_spec original.len (y := 2#usize) (by simp)
      rw [divided] at halfSpec
      have halfSize : half.val = original.val.length / 2 := by
        simpa using (WP.spec_ok half).mp halfSpec
      have lastSpec := UScalar.sub_equiv original.len 1#usize
      rw [decremented] at lastSpec
      simp at lastSpec
      have endAt : original.val.length = last.val + 1 := by simpa using lastSpec.2.1
      have oppositeSpec := UScalar.sub_equiv last index
      rw [subtracted] at oppositeSpec
      simp at oppositeSpec
      have otherAt := oppositeSpec.2.1
      have beforeHalf : index.val < half.val := belowHalf
      obtain ⟨same, unique⟩ := swap_keeps_distinct distinct
        (withinLeft := by omega) (withinRight := by omega) exchanged
      exact ⟨same.trans length, unique⟩
    · simp at more

/-- The block order passed directly to the production GVN scan has no
duplicate block. In-place reversal only swaps positions in the DFS result. -/
theorem production_block_rpo_nodup {f : ssa.SsaFunction} {order : alloc.vec.Vec Std.U32}
    (run : opt.cfg.rpo f = ok order) : order.val.Nodup := by
  simp only [opt.cfg.rpo, alloc.vec.Vec.deref_mut, lift, bind_ok, bind_eq_ok] at run
  obtain ⟨_, _, post, traversed, run⟩ := run
  change Std.bind (opt.cfg.reverse_in_place post.slice)
    (fun slice => ok ({ slice } : alloc.vec.Vec Std.U32)) = ok order at run
  rw [bind_eq_ok] at run
  obtain ⟨reversed, flipped, assembled⟩ := run
  cases Result.ok_injective assembled
  exact reverse_keeps_distinct (block_postorder_nodup traversed) flipped

end BeamcProofs.Opt.FullPassSound.Gvn
