import BeamcProofs.Opt.FullPassSound.Gvn.Children

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

private abbrev U32Vec := alloc.vec.Vec Std.U32
private abbrev IntervalStack := opt.util.Stack (Std.U32 × Std.U32)

def NumberedAt (table : U32Vec) (node label : Std.U32) : Prop :=
  table.val[node.val]? = some label ∧ label ≠ opt.cfg.NONE

private structure IntervalLabels (parents : Slice Std.U32) (pre last : U32Vec)
    (counter : Nat) (active : List Std.U32) : Prop where
  preBefore : ∀ {node label}, NumberedAt pre node label → label.val < counter
  lastBefore : ∀ {node label}, NumberedAt last node label → label.val < counter
  hasExit : ∀ {node label}, NumberedAt pre node label →
    node ∈ active ∨ ∃ final, NumberedAt last node final
  ancestry : ∀ {a b pa pb}, NumberedAt pre a pa → NumberedAt pre b pb → pa.val ≤ pb.val →
    (a ∈ active ∨ (∃ endLabel, NumberedAt last a endLabel ∧ pb.val ≤ endLabel.val)) →
    ParentAncestor parents a b

private theorem set_number_here {table : U32Vec} {node label out : Std.U32}
    (inside : node.val < table.val.length) :
    (table.set (UScalar.cast .Usize node) label).val[node.val]? = some out ↔ out = label := by
  rw [alloc.vec.Vec.set_val_eq, cast_usize, List.getElem?_set_self inside]
  exact ⟨fun same => (Option.some.inj same).symm, fun same => congrArg some same.symm⟩

private theorem set_number_other {table : U32Vec} {node other label : Std.U32}
    (different : other ≠ node) :
    (table.set (UScalar.cast .Usize node) label).val[other.val]? = table.val[other.val]? := by
  have elseWhere : node.val ≠ other.val := fun equal => different (UScalar.eq_of_val_eq equal.symm)
  rw [alloc.vec.Vec.set_val_eq, cast_usize, List.getElem?_set_ne elseWhere]

private theorem IntervalLabels.opened {parents : Slice Std.U32} {pre last : U32Vec}
    {counter child : Std.U32} {active : List Std.U32}
    (labels : IntervalLabels parents pre last counter.val active)
    (inside : child.val < pre.val.length)
    (linked : ∀ parent ∈ active, ParentAncestor parents parent child) :
    IntervalLabels parents (pre.set (UScalar.cast .Usize child) counter) last
      (counter.val + 1) (active ++ [child]) := by
  let next := pre.set (UScalar.cast .Usize child) counter
  have same : ∀ {n label}, n ≠ child → (NumberedAt next n label ↔ NumberedAt pre n label) := by
    intro n label other
    simp only [NumberedAt, next, set_number_other other]
  have current : ∀ {label}, NumberedAt next child label → label = counter :=
    fun atLabel => (set_number_here inside).mp atLabel.1
  refine ⟨?_, fun read => (labels.lastBefore read).trans (Nat.lt_succ_self _), ?_, ?_⟩
  · intro node label read
    by_cases target : node = child
    · subst node
      rw [current read]
      exact Nat.lt_succ_self _
    · exact (labels.preBefore ((same target).mp read)).trans (Nat.lt_succ_self _)
  · intro node label read
    by_cases target : node = child
    · subst node
      exact Or.inl (by simp)
    · obtain active | complete := labels.hasExit ((same target).mp read)
      · exact Or.inl (List.mem_append_left _ active)
      · exact Or.inr complete
  · intro a b pa pb atA atB lower insideWindow
    by_cases freshA : a = child
    · subst a
      by_cases freshB : b = child
      · subst b
        exact .refl
      · have previous := labels.preBefore ((same freshB).mp atB)
        rw [current atA] at lower
        omega
    · have beforeA := (same freshA).mp atA
      have reduceActive : a ∈ active ++ [child] → a ∈ active := by
        intro member
        simpa [freshA] using member
      by_cases freshB : b = child
      · subst b
        rcases insideWindow with live | ⟨endLabel, final, upper⟩
        · exact linked a (reduceActive live)
        · have previous := labels.lastBefore final
          rw [current atB] at upper
          omega
      · exact labels.ancestry beforeA ((same freshB).mp atB) lower
          (insideWindow.imp_left reduceActive)

private theorem IntervalLabels.closed {parents : Slice Std.U32} {pre last : U32Vec}
    {counter : Nat} {node endLabel : Std.U32} {below : List Std.U32}
    (labels : IntervalLabels parents pre last counter (below ++ [node]))
    (inside : node.val < last.val.length) (endBefore : endLabel.val < counter)
    (endKnown : endLabel ≠ opt.cfg.NONE) :
    IntervalLabels parents pre (last.set (UScalar.cast .Usize node) endLabel) counter below := by
  let next := last.set (UScalar.cast .Usize node) endLabel
  have same : ∀ {n label}, n ≠ node → (NumberedAt next n label ↔ NumberedAt last n label) := by
    intro n label other
    simp only [NumberedAt, next, set_number_other other]
  have current : NumberedAt next node endLabel :=
    ⟨(set_number_here inside).mpr rfl, endKnown⟩
  refine ⟨labels.preBefore, ?_, ?_, ?_⟩
  · intro n label read
    by_cases popped : n = node
    · subst n
      simpa only [(set_number_here inside).mp read.1] using endBefore
    · exact labels.lastBefore ((same popped).mp read)
  · intro n label read
    by_cases popped : n = node
    · subst n
      exact Or.inr ⟨endLabel, current⟩
    · rcases labels.hasExit read with live | ⟨exit, found⟩
      · exact Or.inl (by simpa [popped] using live)
      · exact Or.inr ⟨exit, (same popped).mpr found⟩
  · intro a b pa pb atA atB lower insideWindow
    apply labels.ancestry atA atB lower
    by_cases popped : a = node
    · subst a
      exact Or.inl (by simp)
    · exact insideWindow.imp (List.mem_append_left _) (fun ⟨finish, read, above⟩ =>
        ⟨finish, (same popped).mp read, above⟩)

private def AncestorBefore (parents order : Slice Std.U32) (parent descendant : Std.U32) : Prop :=
  ParentAncestor parents parent descendant ∧ rpoRank order parent < rpoRank order descendant

private def stackNodes (stack : IntervalStack) : List Std.U32 :=
  (stackEntries stack).map Prod.fst

private structure NumberingState (count : Nat) (parents order : Slice Std.U32)
    (pre last : U32Vec) (counter : Std.U32) (stack : IntervalStack) : Prop where
  bounded : stack.len.val ≤ stack.items.val.length
  inGraph : ∀ node ∈ stackNodes stack, node.val < count
  chain : (stackNodes stack).Pairwise (AncestorBefore parents order)
  intervals : IntervalLabels parents pre last counter.val (stackNodes stack)

private def ChildSlot (starts children : U32Vec) (parent child : Std.U32)
    (index : Nat) (first : Std.U32) : Prop :=
  ∃ stop : Std.U32, starts.val[parent.val]? = some first ∧
    starts.val[parent.val + 1]? = some stop ∧ first.val ≤ index ∧ index < stop.val ∧
    children.val[index]? = some child

private def Numbered (pre : U32Vec) (node : Std.U32) : Prop :=
  ∃ label, NumberedAt pre node label

private structure TraversedChildRows (starts children pre last : U32Vec) (stack : IntervalStack) : Prop where
  opened : ∀ {parent cursor : Std.U32}, (parent, cursor) ∈ stackEntries stack →
    ∀ {child first : Std.U32} {index : Nat}, ChildSlot starts children parent child index first →
      index < first.val + cursor.val → Numbered pre child
  closed : ∀ {parent finish : Std.U32}, NumberedAt last parent finish →
    ∀ {child first : Std.U32} {index : Nat}, ChildSlot starts children parent child index first →
      Numbered pre child
  rootZero : pre.val[0]? = some 0#u32
  root : (stackNodes stack).head? = some 0#u32 ∨
    stackNodes stack = [] ∧ ∀ {node label}, NumberedAt pre node label →
      ∃ finish, NumberedAt last 0#u32 finish ∧ label.val ≤ finish.val

private theorem numbered_after_write {pre : U32Vec} {stored label node : Std.U32}
    (inside : stored.val < pre.val.length) (known : label ≠ opt.cfg.NONE)
    (before : Numbered pre node) : Numbered (pre.set (UScalar.cast .Usize stored) label) node := by
  by_cases same : node = stored
  · subst node
    exact ⟨label, (set_number_here inside).mpr rfl, known⟩
  · obtain ⟨old, atOld, live⟩ := before
    exact ⟨old, (set_number_other same).trans atOld, live⟩

private theorem interval_read {table : U32Vec} {index : Std.Usize} {value : Std.U32}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) table index = ok value) :
    table.val[index.val]? = some value := by
  obtain ⟨inside, item⟩ := vidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem inside, ← item]

private theorem interval_add {a b sum : Std.U32} (run : a + b = ok sum) :
    sum.val = a.val + b.val := by
  have arithmetic := UScalar.add_equiv a b
  rw [run] at arithmetic
  simp at arithmetic
  exact arithmetic.2.1

private theorem interval_sub_one {counter value : Std.U32} (run : counter - 1#u32 = ok value) :
    value.val < counter.val ∧ value ≠ opt.cfg.NONE := by
  have arithmetic := UScalar.sub_equiv counter 1#u32
  rw [run] at arithmetic
  simp at arithmetic
  have limit : counter.val < 2 ^ 32 := counter.bv.isLt
  have sentinel : opt.cfg.NONE.val = 2 ^ 32 - 1 := by
    unfold opt.cfg.NONE core.num.U32.MAX
    rfl
  refine ⟨by omega, ?_⟩
  intro equal
  rw [equal, sentinel] at arithmetic
  omega

private theorem top_chain {parents order : Slice Std.U32} {before : List Std.U32}
    {top node : Std.U32} (chain : (before ++ [top]).Pairwise (AncestorBefore parents order))
    (member : node ∈ before ++ [top]) :
    ParentAncestor parents node top ∧ rpoRank order node ≤ rpoRank order top := by
  rcases List.mem_append.mp member with earlier | last
  · have forward := (List.pairwise_append.mp chain).2.2 node earlier top (by simp)
    exact ⟨forward.1, forward.2.le⟩
  · have equal := List.mem_singleton.mp last
    subst node
    exact ⟨.refl, le_rfl⟩

def NumberedAncestor (parents : Slice Std.U32) (pre last : U32Vec) : Prop :=
  ∀ (a b pa pb finish : Std.U32), NumberedAt pre a pa → NumberedAt pre b pb →
    last.val[a.val]? = some finish → pa.val ≤ pb.val → pb.val ≤ finish.val →
    ParentAncestor parents a b

/-- The shared production tree traversal numbers each child of any numbered
node and gives the entry an interval covering all numbered nodes. -/
structure NumberingResult (parents : Slice Std.U32) (starts children pre last : U32Vec) : Prop where
  ancestry : NumberedAncestor parents pre last
  childNumbered : ∀ {parent child label first : Std.U32} {index : Nat}, NumberedAt pre parent label →
    (∃ stop : Std.U32, starts.val[parent.val]? = some first ∧
      starts.val[parent.val + 1]? = some stop ∧ first.val ≤ index ∧ index < stop.val ∧
      children.val[index]? = some child) → ∃ label, NumberedAt pre child label
  rootZero : pre.val[0]? = some 0#u32
  rootCovers : ∀ {node label}, NumberedAt pre node label →
    ∃ finish, NumberedAt last 0#u32 finish ∧ label.val ≤ finish.val

/-- A successful production numbering loop gives sound subtree intervals. -/
private theorem production_number_intervals
    {count : Nat} {parents order : Slice Std.U32}
    {childStarts children initialPre initialLast pre last : U32Vec}
    {counter : Std.U32} {stack : IntervalStack}
    (childLink : ∀ {parent child first stop : Std.U32} {index : Nat}, parent.val < count →
      childStarts.val[parent.val]? = some first → childStarts.val[parent.val + 1]? = some stop →
      first.val ≤ index → index < stop.val → children.val[index]? = some child →
      child.val < count ∧ AncestorBefore parents order parent child)
    (initial : NumberingState count parents order initialPre initialLast counter stack)
    (rows : TraversedChildRows childStarts children initialPre initialLast stack)
    (run : opt.cfg.build_graph_loop9 childStarts children initialPre initialLast counter stack =
      ok (pre, last)) :
    NumberingResult parents childStarts children pre last := by
  unfold opt.cfg.build_graph_loop9 at run
  refine Extracted.loop_partial _
    (fun (pre, last, counter, stack) => NumberingState count parents order pre last counter stack ∧
      TraversedChildRows childStarts children pre last stack)
    (fun (pre, last) => NumberingResult parents childStarts children pre last) ?_ _ ⟨initial, rows⟩ _ run
  rintro ⟨pre, last, counter, stack⟩ ⟨state, tracked⟩
  constructor
  · rintro ⟨answerPre, answerLast⟩ done
    simp only [opt.cfg.build_graph_loop9.body, opt.util.Stack.is_empty, bind_ok] at done
    split at done
    · rename_i empty
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective done))
      have zero : stack.len.val = 0 := by rw [of_decide_eq_true empty]; rfl
      have noNodes : stackNodes stack = [] := by simp [stackNodes, stackEntries, zero]
      refine ⟨?_, ?_, tracked.rootZero, ?_⟩
      · intro a b pa pb finish codeA codeB lastA lower upper
        rcases state.intervals.hasExit codeA with unfinished | ⟨endLabel, atEnd⟩
        · simp [noNodes] at unfinished
        · have equal := Option.some.inj (atEnd.1.symm.trans lastA)
          exact state.intervals.ancestry codeA codeB lower (Or.inr ⟨endLabel, atEnd, equal.symm ▸ upper⟩)
      · intro parent child label first index numberedParent located
        rcases state.intervals.hasExit numberedParent with active | ⟨finish, ended⟩
        · simp [noNodes] at active
        · exact tracked.closed ended located
      · rcases tracked.root with active | ⟨_, covers⟩
        · simp [noNodes] at active
        · exact covers
    · simp only [bind_eq_ok, lift, bind_ok] at done
      obtain ⟨⟨⟨node, _⟩, _⟩, _, done⟩ := done
      change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        childStarts (UScalar.cast .Usize node)) _ = _ at done
      rw [bind_eq_ok] at done
      obtain ⟨_, _, done⟩ := done
      simp only [bind_eq_ok] at done
      obtain ⟨_, _, _, _, _, _, done⟩ := done
      split at done <;> simp [bind_eq_ok] at done
  · rintro ⟨nextPre, nextLast, nextCounter, nextStack⟩ step
    simp only [opt.cfg.build_graph_loop9.body, opt.util.Stack.is_empty, bind_ok] at step
    split at step
    · simp at step
    · simp only [bind_eq_ok, lift, bind_ok] at step
      obtain ⟨⟨⟨node, used⟩, put⟩, onTop, step⟩ := step
      obtain ⟨below, oldStack, storeTop⟩ := stack_top_entries onTop
      have oldNodes : stackNodes stack = below.map Prod.fst ++ [node] := by
        simp [stackNodes, oldStack]
      have rootOnStack : (stackNodes stack).head? = some 0#u32 := by
        rcases tracked.root with active | ⟨empty, _⟩
        · exact active
        · rw [oldNodes] at empty
          simp at empty
      have rootMember : (0#u32 : Std.U32) ∈ stackNodes stack := by
        cases nodes : stackNodes stack with
        | nil => simp [nodes] at rootOnStack
        | cons head rest =>
          have equal : head = 0#u32 := by simpa [nodes] using rootOnStack
          exact List.mem_cons.mpr (.inl equal.symm)
      have nodeIn := state.inGraph node (by rw [oldNodes]; simp)
      change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        childStarts (UScalar.cast .Usize node)) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨first, firstBy, step⟩ := step
      simp only [bind_eq_ok] at step
      obtain ⟨nextIndex, nextBy, stop, stopBy, slot, computed, step⟩ := step
      have firstAt : childStarts.val[node.val]? = some first := by
        simpa only [cast_usize] using interval_read firstBy
      have stopAt : childStarts.val[node.val + 1]? = some stop := by
        simpa only [add1_ok _ _ nextBy, cast_usize] using interval_read stopBy
      have offset := interval_add computed
      split at step
      · rename_i inRow
        simp only [bind_eq_ok] at step
        obtain ⟨advanced, advancedCursor, child, alreadyRead, ⟨_, putPre⟩, previous, step⟩ := step
        change Std.bind (counter + 1#u32) _ = _ at step
        rw [bind_eq_ok] at step
        obtain ⟨larger, advancedBy, step⟩ := step
        rw [bind_eq_ok] at step
        obtain ⟨pushed, pushedBy, step⟩ := step
        obtain ⟨inPre, _, rfl⟩ := vidx_mut_ok _ _ _ _ previous
        rw [← ControlFlow.cont.inj (Result.ok_injective step)]
        have childAt : children.val[slot.val]? = some child := by
          simpa only [cast_usize] using interval_read alreadyRead
        obtain ⟨childIn, edge⟩ := childLink nodeIn firstAt stopAt (by omega) inRow childAt
        have edgeFrom (previous : Std.U32) (active : previous ∈ stackNodes stack) :
            AncestorBefore parents order previous child := by
          have stepTop := top_chain (oldNodes ▸ state.chain) (oldNodes ▸ active)
          exact ⟨stepTop.1.trans edge.1, stepTop.2.trans_lt edge.2⟩
        obtain ⟨oldBounded, bumped⟩ := storeTop (node, advanced)
        obtain ⟨fits, extended⟩ := stack_push_entries oldBounded pushedBy
        have newNodes : stackNodes pushed = stackNodes stack ++ [child] := by
          simp [stackNodes, extended, bumped, oldStack, List.append_assoc]
        have counterAdvanced : larger.val = counter.val + 1 := by simpa using interval_add advancedBy
        constructor
        · refine ⟨fits, ?_, ?_, ?_⟩
          · intro member present
            rw [newNodes, List.mem_append, List.mem_singleton] at present
            exact present.elim (state.inGraph member) (fun eq => eq ▸ childIn)
          · rw [newNodes, List.pairwise_append]
            refine ⟨state.chain, by simp, ?_⟩
            intro oldNode member newNode singleton
            have equal := List.mem_singleton.mp singleton
            subst newNode
            exact edgeFrom oldNode member
          · rw [newNodes, counterAdvanced]
            exact state.intervals.opened (by simpa only [cast_usize] using inPre)
              (fun previous active => (edgeFrom previous active).1)
        · have counterKnown : counter ≠ opt.cfg.NONE := by
            have bounds := larger.bv.isLt
            have sentinel : opt.cfg.NONE.val = 2 ^ 32 - 1 := by unfold opt.cfg.NONE core.num.U32.MAX; rfl
            intro bad
            rw [bad, sentinel] at counterAdvanced
            change larger.val < 2 ^ 32 at bounds
            omega
          have cursorAdvanced : advanced.val = used.val + 1 := by simpa using interval_add advancedCursor
          have storedRoot : child ≠ 0#u32 := by
            intro equal
            have ranked := (edgeFrom 0#u32 rootMember).2
            exact (Nat.lt_irrefl _) (equal ▸ ranked)
          have retain {member : Std.U32} (prior : Numbered pre member) :
              Numbered (pre.set (UScalar.cast .Usize child) counter) member :=
            numbered_after_write (by simpa only [cast_usize] using inPre) counterKnown prior
          have newEntries : stackEntries pushed = (below ++ [(node, advanced)]) ++ [(child, 0#u32)] := by
            rw [extended, bumped]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro parent cursor present member start index located prior
            rw [newEntries, List.mem_append, List.mem_append, List.mem_singleton, List.mem_singleton] at present
            rcases present with (earlier | atTop) | fresh
            · apply retain
              exact tracked.opened (by rw [oldStack]; exact List.mem_append_left _ earlier) located prior
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj atTop
              have record := located
              obtain ⟨_, startAt, _, low, _, atChild⟩ := record
              obtain rfl := Option.some.inj (startAt.symm.trans firstAt)
              by_cases new : index = slot.val
              · obtain rfl := Option.some.inj (childAt.symm.trans (new ▸ atChild))
                exact ⟨counter, (set_number_here (by simpa only [cast_usize] using inPre)).mpr rfl, counterKnown⟩
              · apply retain
                apply tracked.opened (cursor := used) (by rw [oldStack]; simp) located
                omega
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj fresh
              obtain ⟨_, _, _, low, _, _⟩ := located
              change index < start.val + 0 at prior
              omega
          · intro parent label closed member first index located
            exact retain (tracked.closed closed located)
          · have rootAt : pre.val[(0#u32 : Std.U32).val]? = some (0#u32) := tracked.rootZero
            have kept := (set_number_other (table := pre) (label := counter) (Ne.symm storedRoot)).trans rootAt
            exact kept
          · refine .inl ?_
            rw [newNodes]
            cases available : stackNodes stack with
            | nil => rw [available] at rootOnStack; simp at rootOnStack
            | cons head tail => simpa [available] using rootOnStack
      · simp only [bind_eq_ok] at step
        obtain ⟨finish, finishBy, ⟨_, putLast⟩, oldLast, step⟩ := step
        change Std.bind (opt.util.Stack.take (BuiltinCopy (Std.U32 × Std.U32))
          (put (node, used))) _ = _ at step
        rw [bind_eq_ok] at step
        obtain ⟨⟨popped, rest⟩, poppedBy, step⟩ := step
        obtain ⟨inLast, _, rfl⟩ := vidx_mut_ok _ _ _ _ oldLast
        rw [← ControlFlow.cont.inj (Result.ok_injective step)]
        obtain ⟨fits, removed⟩ := stack_pop_entries poppedBy
        have lowered := (storeTop (node, used)).2.symm.trans removed
        have lengths : below.length = (stackEntries rest).length := by
          have sizes := congrArg List.length lowered
          simp only [List.length_append, List.length_singleton] at sizes
          omega
        have remain := (List.append_inj lowered lengths).1
        have poppedNodes : stackNodes rest = below.map Prod.fst := congrArg (List.map Prod.fst) remain.symm
        obtain ⟨lastBefore, known⟩ := interval_sub_one finishBy
        constructor
        · refine ⟨fits, ?_, ?_, ?_⟩
          · intro member present
            apply state.inGraph
            rw [oldNodes, ← poppedNodes]
            exact List.mem_append_left _ present
          · rw [poppedNodes]
            exact (List.pairwise_append.mp (oldNodes ▸ state.chain)).1
          · rw [poppedNodes]
            exact (oldNodes ▸ state.intervals).closed (by simpa only [cast_usize] using inLast) lastBefore known

        · have newEntries : stackEntries rest = below := remain.symm
          have lastInside : node.val < last.val.length := by simpa only [cast_usize] using inLast
          refine ⟨?_, ?_, tracked.rootZero, ?_⟩
          · intro parent cursor present member first index located processed
            rw [newEntries] at present
            exact tracked.opened (by rw [oldStack]; exact List.mem_append_left _ present) located processed
          · intro parent label closed member start index located
            by_cases popped : parent = node
            · subst parent
              have record := located
              obtain ⟨endLabel, startAt, endAt, _, high, _⟩ := record
              have sameStart := Option.some.inj (startAt.symm.trans firstAt)
              have sameEnd := Option.some.inj (endAt.symm.trans stopAt)
              have beyond : ¬slot.val < stop.val := by assumption
              apply tracked.opened (cursor := used) (by rw [oldStack]; simp) located
              rw [sameStart]
              rw [sameEnd] at high
              omega
            · have prior : NumberedAt last parent label := by
                refine ⟨?_, closed.2⟩
                rw [← set_number_other (label := finish) popped]
                exact closed.1
              exact tracked.closed prior located
          · by_cases empty : below = []
            · have rootAt : node = 0#u32 := by simpa [oldNodes, empty] using rootOnStack
              have precise : finish.val = counter.val - 1 := by
                have ran := UScalar.sub_equiv counter 1#u32
                rw [finishBy] at ran
                simp at ran
                omega
              refine .inr ⟨by simp [poppedNodes, empty], ?_⟩
              intro member label marked
              refine ⟨finish, ?_, by have before := state.intervals.preBefore marked; omega⟩
              rw [← rootAt]
              exact ⟨(set_number_here lastInside).mpr rfl, known⟩
            · refine .inl ?_
              cases earlier : below with
              | nil => exact (empty earlier).elim
              | cons head tail =>
                rw [poppedNodes, earlier]
                rw [oldNodes, earlier] at rootOnStack
                exact rootOnStack

/-- Numbering from the entry yields sound ancestor intervals for either
production CFG representation. -/
theorem production_intervals_from_root
    {count : Std.Usize} {parents order : Slice Std.U32}
    {childStarts children initial pre last : U32Vec} {counter : Std.U32}
    {emptyStack stack : IntervalStack} {previous : Std.U32} {putRoot : Std.U32 → U32Vec}
    (allocated : alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
      count opt.cfg.NONE = ok initial)
    (rootSlot : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
      initial 0#usize = ok (previous, putRoot))
    (made : opt.util.Stack.new (BuiltinCopy (Std.U32 × Std.U32)) = ok emptyStack)
    (advanced : 0#u32 + 1#u32 = ok counter)
    (entered : opt.util.Stack.push (BuiltinCopy (Std.U32 × Std.U32)) emptyStack (0#u32, 0#u32) = ok stack)
    (numbered : opt.cfg.build_graph_loop9 childStarts children (putRoot 0#u32) initial counter stack =
      ok (pre, last))
    (childLink : ∀ {parent child first stop : Std.U32} {index : Nat}, parent.val < count.val →
      childStarts.val[parent.val]? = some first → childStarts.val[parent.val + 1]? = some stop →
      first.val ≤ index → index < stop.val → children.val[index]? = some child →
      child.val < count.val ∧ (ParentAncestor parents parent child ∧
        rpoRank order parent < rpoRank order child)) :
    NumberingResult parents childStarts children pre last := by
  have allocatedState := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
    count opt.cfg.NONE rfl
  rw [allocated] at allocatedState
  have initialContents : initial.val = List.replicate count.val opt.cfg.NONE := by
    simpa [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.resize]
      using (WP.spec_ok initial).mp allocatedState
  obtain ⟨rootIn, _, rfl⟩ := vidx_mut_ok _ _ _ _ rootSlot
  have hasEntry : 0 < count.val := by simpa [initialContents] using rootIn
  have noStack : emptyStack = { items := alloc.vec.Vec.new (Std.U32 × Std.U32), len := 0#usize } :=
    (Result.ok_injective made).symm
  subst emptyStack
  obtain ⟨fitsStack, rootPushed⟩ := stack_push_entries (by simp) entered
  have rootNodes : stackNodes stack = [0#u32] := by
    unfold stackNodes
    rw [rootPushed]
    simp [stackEntries]
  have counterStart : counter.val = 1 := by simpa using interval_add advanced
  let initialPre := initial.set 0#usize 0#u32
  have unknownLast : ∀ {node label}, ¬NumberedAt initial node label := by
    intro node label numbered
    have read := numbered.1
    rw [initialContents, List.getElem?_replicate] at read
    split at read
    · exact numbered.2 (Option.some.inj read.symm)
    · simp at read
  have onlyRoot : ∀ {node label}, NumberedAt initialPre node label → node = 0#u32 ∧ label = 0#u32 := by
    intro node label read
    by_cases isRoot : node = 0#u32
    · subst node
      have numeric : initialPre.val[0]? = some label := by simpa only [UScalar.ofNatCore_val_eq] using read.1
      change (initial.set 0#usize 0#u32).val[0]? = some label at numeric
      rw [alloc.vec.Vec.set_val_eq, UScalar.ofNatCore_val_eq,
        List.getElem?_set_self (by simpa only [UScalar.ofNatCore_val_eq] using rootIn)] at numeric
      exact ⟨rfl, Option.some.inj numeric.symm⟩
    · have different : 0 ≠ node.val := by
        intro equal
        exact isRoot (UScalar.eq_of_val_eq (by simpa using equal.symm))
      have inherited := read.1
      change (initial.set 0#usize 0#u32).val[node.val]? = some label at inherited
      rw [alloc.vec.Vec.set_val_eq, UScalar.ofNatCore_val_eq,
        List.getElem?_set_ne different] at inherited
      exact (unknownLast ⟨inherited, read.2⟩).elim
  have ready : NumberingState count.val parents order
      initialPre initial counter stack := by
    refine ⟨fitsStack, ?_, by simp [rootNodes], ?_⟩
    · intro node member
      have entry : node = 0#u32 := by simpa [rootNodes] using member
      subst node
      simpa using hasEntry
    · rw [rootNodes]
      refine ⟨?_, fun read => (unknownLast read).elim, ?_, ?_⟩
      · intro node label read
        rw [(onlyRoot read).2, counterStart]
        simp
      · intro node label read
        exact Or.inl (by simp [(onlyRoot read).1])
      · intro a b pa pb atA atB _ _
        rw [(onlyRoot atA).1, (onlyRoot atB).1]
  have tracked : TraversedChildRows childStarts children initialPre initial stack := by
    refine ⟨?_, fun read => (unknownLast read).elim, ?_, .inl (by rw [rootNodes]; rfl)⟩
    · intro parent cursor member child first index located earlier
      have rootEntry : stackEntries stack = [(0#u32, 0#u32)] := by
        rw [rootPushed]
        simp [stackEntries]
      rw [rootEntry, List.mem_singleton] at member
      have zero := (Prod.mk.inj member).2
      obtain ⟨_, _, _, lower, _, _⟩ := located
      rw [zero] at earlier
      change index < first.val + 0 at earlier
      omega
    · change (initial.set 0#usize 0#u32).val[0]? = some 0#u32
      rw [alloc.vec.Vec.set_val_eq, UScalar.ofNatCore_val_eq]
      exact List.getElem?_set_self (by simpa only [UScalar.ofNatCore_val_eq] using rootIn)
  exact production_number_intervals childLink ready tracked numbered

private def activeNodesOf (stack : alloc.vec.Vec (Std.U32 × Std.U32)) (sp : Std.Usize) :
    List Std.U32 :=
  (stack.val.take sp.val).map Prod.fst

private def ActiveChildrenValid (idom : Slice Std.U32) (count : Nat)
    (stack : alloc.vec.Vec (Std.U32 × Std.U32)) (sp : Std.Usize) : Prop :=
  ∀ entry ∈ stack.val.take sp.val,
    entry.2 ≠ ssa.verify.NONE →
      ParentEdge idom entry.1 entry.2 ∧ entry.1 ≠ ssa.verify.NONE ∧
      entry.2 ≠ 0#u32 ∧ entry.2.val < count

private theorem linked_next_child_valid {idom : Slice Std.U32}
    {firstChild nextSib : alloc.vec.Vec Std.U32} {count : Nat}
    (lc : LinkedChildren idom firstChild nextSib count)
    {parent child next : Std.U32}
    (edge : ParentEdge idom parent child) (childLt : child.val < count)
    (nextAt : nextSib.val[child.val]? = some next) (nextLive : next ≠ ssa.verify.NONE) :
    ParentEdge idom parent next ∧ parent ≠ ssa.verify.NONE ∧
    next ≠ 0#u32 ∧ next.val < count := by
  obtain ⟨par', hpar', hnext, hparLive, hne0, hlt⟩ := lc.nextSound childLt nextAt nextLive
  have hEq : par' = parent := Option.some.inj (hpar'.symm.trans edge)
  subst par'
  exact ⟨hnext, hparLive, hne0, hlt⟩

private theorem vec_read_u32 {table : alloc.vec.Vec Std.U32} {index : Std.Usize} {value : Std.U32}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) table index = ok value) :
    table.val[index.val]? = some value := by
  obtain ⟨inside, found⟩ := vidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem inside, ← found]

private theorem add_u32_val' {a b c : Std.U32} (run : a + b = ok c) : c.val = a.val + b.val := by
  have fact := UScalar.add_equiv a b
  rw [run] at fact
  simp at fact
  exact fact.2.1

private theorem sub_usize_val' {a b c : Std.Usize} (run : a - b = ok c) : c.val = a.val - b.val := by
  have fact := UScalar.sub_equiv a b
  rw [run] at fact
  simp at fact
  omega

private theorem production_linked_intervals
    {idom : Slice Std.U32} {order : Slice Std.U32}
    {firstChild nextSib initPre initLast pre last : alloc.vec.Vec Std.U32}
    {count : Std.Usize} {clock : Std.U32}
    {stack : alloc.vec.Vec (Std.U32 × Std.U32)} {sp : Std.Usize}
    (lc : LinkedChildren idom firstChild nextSib count.val)
    (ranked : ∀ {parent child : Std.U32}, ParentEdge idom parent child →
      parent ≠ ssa.verify.NONE → child ≠ 0#u32 →
      rpoRank order parent < rpoRank order child)
    (initState : sp.val ≤ stack.val.length ∧
      (∀ entry ∈ stack.val.take sp.val, entry.1.val < count.val) ∧
      ActiveChildrenValid idom count.val stack sp ∧
      (activeNodesOf stack sp).Pairwise (AncestorBefore idom order) ∧
      IntervalLabels idom initPre initLast clock.val (activeNodesOf stack sp))
    (run : ssa.verify.dom_intervals_loop1 firstChild nextSib initPre initLast clock stack sp =
      ok (pre, last)) :
    NumberedAncestor idom pre last := by
  let inv (p l : alloc.vec.Vec Std.U32) (clk : Std.U32)
      (stk : alloc.vec.Vec (Std.U32 × Std.U32)) (cur : Std.Usize) :=
    cur.val ≤ stk.val.length ∧
    (∀ entry ∈ stk.val.take cur.val, entry.1.val < count.val) ∧
    ActiveChildrenValid idom count.val stk cur ∧
    (activeNodesOf stk cur).Pairwise (AncestorBefore idom order) ∧
    IntervalLabels idom p l clk.val (activeNodesOf stk cur)
  unfold ssa.verify.dom_intervals_loop1 at run
  refine Extracted.loop_partial _
    (fun (p, l, clk, stk, cur) => inv p l clk stk cur)
    (fun (p, l) => NumberedAncestor idom p l)
    ?_ _ initState _ run
  rintro ⟨p, l, clk, stk, cur⟩ ⟨hbound, hnodes, hactive, hchain, hlab⟩
  constructor
  · rintro ⟨ap, al⟩ done
    simp only [ssa.verify.dom_intervals_loop1.body] at done
    split at done
    · simp [bind_eq_ok, lift, bind_ok] at done
      obtain ⟨_, _, ⟨_, _⟩, _, done⟩ := done
      split at done
      · simp [bind_eq_ok] at done
      · simp [bind_eq_ok] at done
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective done))
      intro dom tgt d1 d2 fin hd ht hfin hlo hhi
      rcases hlab.hasExit hd with active | ⟨final, hread, hne⟩
      · exact hlab.ancestry hd ht hlo (Or.inl active)
      · have hfinEq : final = fin := Option.some.inj (hread.symm.trans hfin)
        exact hlab.ancestry hd ht hlo (Or.inr ⟨fin, ⟨hfin, hfinEq ▸ hne⟩, hhi⟩)
  · rintro ⟨p', l', clk', stk', cur'⟩ step
    simp only [ssa.verify.dom_intervals_loop1.body] at step
    split at step
    · rename_i hpos
      simp only [bind_eq_ok, lift, bind_ok] at step
      obtain ⟨idx, idxSub, ⟨node, child⟩, topRead, step⟩ := step
      have hidxVal : idx.val = cur.val - 1 := sub_usize_val' idxSub
      obtain ⟨topIn, topEq⟩ := vidx_ok _ _ _ topRead
      have htakeTop : stk.val.take cur.val = stk.val.take idx.val ++ [(node, child)] := by
        rw [show cur.val = idx.val + 1 by change 0 < cur.val at hpos; omega,
          List.take_succ_eq_append_getElem topIn, ← topEq]
      change (if (child != ssa.verify.NONE) = true then _ else _) =
        ok (cont (p', l', clk', stk', cur')) at step
      by_cases hne : (child != ssa.verify.NONE) = true
      · have hlive : child ≠ ssa.verify.NONE := by simpa using hne
        rw [ite_eq_left hne] at step
        simp only [bind_eq_ok, bind_ok] at step
        obtain ⟨next, nextRead, ⟨⟨stored, _⟩, stkMut⟩, stkMutOk, step⟩ := step
        obtain ⟨stkIn, stkEq, rfl⟩ := vidx_mut_ok _ _ _ _ stkMutOk
        have hstored : stored = node := (Prod.mk.inj (stkEq.trans topEq.symm)).1
        subst stored
        obtain ⟨⟨_, pPut⟩, pMut, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨pIn, _, rfl⟩ := vidx_mut_ok _ _ _ _ pMut
        obtain ⟨clk1, clkOk, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨pOut, stkOut⟩, pushBranch, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨cur1, curOk, finalStep⟩ := (bind_eq_ok _ _ _).mp step
        have heq := ControlFlow.cont.inj (Result.ok_injective finalStep)
        simp only [Prod.mk.injEq] at heq
        obtain ⟨hp', hl', hclk', hstk', hcur'⟩ := heq
        subst p' l' clk' stk' cur'
        have hclkVal : clk1.val = clk.val + 1 := by simpa using add_u32_val' clkOk
        have hcurVal : cur1.val = cur.val + 1 := add1_ok _ _ curOk
        obtain ⟨edge, parLive, childNe0, childLt⟩ :=
          hactive (node, child) (by rw [htakeTop]; simp) hlive
        have hnextAt : nextSib.val[child.val]? = some next := by
          simpa [cast_usize] using vec_read_u32 nextRead
        have hstk1Len : (stk.set idx (node, next)).val.length = stk.val.length := by
          rw [alloc.vec.Vec.set_val_eq, List.length_set]
        have hstk1Take : (stk.val.set idx.val (node, next)).take cur.val =
            stk.val.take idx.val ++ [(node, next)] := by
          rw [show cur.val = idx.val + 1 by change 0 < cur.val at hpos; omega,
            List.take_succ_eq_append_getElem (by simpa using stkIn),
            List.take_set_of_le (le_refl _)]
          simp
        have hpushSpec : ∃ firstChildOf : Std.U32,
            firstChild.val[child.val]? = some firstChildOf ∧
            pOut = p.set (UScalar.cast .Usize child) clk ∧
            cur1.val ≤ stkOut.val.length ∧
            stkOut.val.take cur1.val =
              stk.val.take idx.val ++ [(node, next), (child, firstChildOf)] := by
          split at pushBranch
          · rename_i hasRoom
            simp only [bind_eq_ok, lift, bind_ok] at pushBranch
            obtain ⟨fc, fcRead, ⟨_, stkPut2⟩, stkMut2, pushEq⟩ := pushBranch
            obtain ⟨hpO, hsO⟩ := Prod.mk.inj (Result.ok_injective pushEq)
            subst pOut stkOut
            obtain ⟨slotIn, _, rfl⟩ := vidx_mut_ok _ _ _ _ stkMut2
            refine ⟨fc, by simpa [cast_usize] using vec_read_u32 fcRead, rfl, ?_, ?_⟩
            · rw [alloc.vec.Vec.set_val_eq, List.length_set, hcurVal]; exact hasRoom
            · rw [alloc.vec.Vec.set_val_eq, hcurVal,
                List.take_succ_eq_append_getElem (by simpa using slotIn),
                List.take_set_of_le (le_refl _)]
              rw [List.getElem_set_self, alloc.vec.Vec.set_val_eq, hstk1Take]
              simp [List.append_assoc]
          · rename_i atEnd
            simp only [bind_eq_ok, lift, bind_ok] at pushBranch
            obtain ⟨fc, fcRead, stkPushed, pushedOk, pushEq⟩ := pushBranch
            obtain ⟨hpO, hsO⟩ := Prod.mk.inj (Result.ok_injective pushEq)
            subst pOut stkOut
            have hcurLen : cur.val = (stk.set idx (node, next)).val.length := by
              have ge : (stk.set idx (node, next)).val.length ≤ cur.val :=
                Nat.le_of_not_gt (by simpa using atEnd)
              omega
            have hpVal := BeamcProofs.Ssa.push_ok _ _ _ pushedOk
            refine ⟨fc, by simpa [cast_usize] using vec_read_u32 fcRead, rfl, ?_, ?_⟩
            · rw [hpVal, List.length_append, List.length_singleton, hcurVal, hcurLen]
            · have full : stk.val.set idx.val (node, next) =
                  stk.val.take idx.val ++ [(node, next)] := by
                have h := hstk1Take
                rw [hcurLen, alloc.vec.Vec.set_val_eq, List.take_length] at h
                exact h
              rw [hpVal, hcurVal, hcurLen, List.take_of_length_le (by simp),
                alloc.vec.Vec.set_val_eq, full]
              simp [List.append_assoc]
        obtain ⟨fc, hfcAt, rfl, hbound', htake'⟩ := hpushSpec
        have hactOld : activeNodesOf stk cur = activeNodesOf stk idx ++ [node] := by
          simp [activeNodesOf, htakeTop]
        have hactNew : activeNodesOf stkOut cur1 = activeNodesOf stk cur ++ [child] := by
          rw [hactOld]
          simp [activeNodesOf, htake', List.append_assoc]
        have edgeFrom (par : Std.U32) (hp : par ∈ activeNodesOf stk cur) :
            AncestorBefore idom order par child := by
          rw [hactOld, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · have t := (List.pairwise_append.mp (hactOld ▸ hchain)).2.2 par hp node (by simp)
            exact ⟨t.1.trans (Relation.ReflTransGen.tail .refl edge),
              Nat.lt_trans t.2 (ranked edge parLive childNe0)⟩
          · exact ⟨Relation.ReflTransGen.tail .refl edge, ranked edge parLive childNe0⟩
        have hchain' : (activeNodesOf stkOut cur1).Pairwise (AncestorBefore idom order) := by
          rw [hactNew, List.pairwise_append]
          exact ⟨hchain, List.pairwise_singleton _ _, fun par hp _ hc => by
            simp only [List.mem_singleton] at hc; subst hc; exact edgeFrom par hp⟩
        have hlinked : ∀ par ∈ activeNodesOf stk cur, ParentAncestor idom par child :=
          fun par hp => (edgeFrom par hp).1
        refine ⟨hbound', ?_, ?_, hchain', ?_⟩
        · intro e he
          rw [htake', List.mem_append] at he
          rcases he with he | he
          · exact hnodes e (by rw [htakeTop]; exact List.mem_append_left _ he)
          · simp at he
            rcases he with rfl | rfl
            · exact hnodes (node, child) (by rw [htakeTop]; simp)
            · exact childLt
        · intro e he hne'
          rw [htake', List.mem_append] at he
          rcases he with he | he
          · exact hactive e (by rw [htakeTop]; exact List.mem_append_left _ he) hne'
          · simp at he
            rcases he with rfl | rfl
            · exact linked_next_child_valid lc edge childLt hnextAt hne'
            · exact lc.firstSound childLt hfcAt hne'
        · rw [hactNew, hclkVal]
          exact hlab.opened (by simpa [cast_usize] using pIn) hlinked
      · rw [ite_eq_right hne] at step
        simp only [bind_eq_ok, lift, bind_ok] at step
        obtain ⟨⟨_, lPut⟩, lMut, step⟩ := step
        obtain ⟨lIn, _, rfl⟩ := vidx_mut_ok _ _ _ _ lMut
        obtain ⟨clk1, clkOk, finalStep⟩ := (bind_eq_ok _ _ _).mp step
        have heq := ControlFlow.cont.inj (Result.ok_injective finalStep)
        simp only [Prod.mk.injEq] at heq
        obtain ⟨hp', hl', hclk', hstk', hcur'⟩ := heq
        subst p' l' clk' stk' cur'
        have hclkVal : clk1.val = clk.val + 1 := by simpa using add_u32_val' clkOk
        have hactSplit : activeNodesOf stk cur = activeNodesOf stk idx ++ [node] := by
          simp [activeNodesOf, htakeTop]
        have hnodeLt : node.val < count.val := hnodes (node, child) (by rw [htakeTop]; simp)
        have hclkNe : clk ≠ opt.cfg.NONE := by
          intro eq
          have : clk1.val = opt.cfg.NONE.val + 1 := by rw [hclkVal, eq]
          have : opt.cfg.NONE.val = 2 ^ 32 - 1 := by unfold opt.cfg.NONE core.num.U32.MAX; rfl
          have : clk1.val < 2 ^ 32 := clk1.bv.isLt
          omega
        refine ⟨by omega,
          fun e he => hnodes e (by rw [htakeTop]; exact List.mem_append_left _ he),
          fun e he => hactive e (by rw [htakeTop]; exact List.mem_append_left _ he),
          by rw [hactSplit] at hchain; exact (List.pairwise_append.mp hchain).1, ?_⟩
        have hlab' : IntervalLabels idom p l clk1.val (activeNodesOf stk idx ++ [node]) :=
          ⟨fun hr => (hlab.preBefore hr).trans (by omega),
            fun hr => (hlab.lastBefore hr).trans (by omega),
            hactSplit ▸ hlab.hasExit, hactSplit ▸ hlab.ancestry⟩
        exact hlab'.closed (by simpa [cast_usize] using lIn) (by omega : clk.val < clk1.val) hclkNe
    · simp at step

private theorem DominatorComputation.actual_intervals {g count idom rpoIdx pre last}
    (run : DominatorComputation g count idom rpoIdx pre last)
    (trans : PredecessorsTranspose g count.val) (fits : count.val ≤ opt.cfg.NONE.val) :
    NumberedAncestor idom.deref pre last := by
  have lc := run.linked_children fits
  obtain ⟨initial, rootChild, stack, before, setEntry, clock,
    allocated, rootChildRead, stackMade, rootSlot, clockOk, numbered⟩ := run.numbered
  have initSpec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
    count ssa.verify.NONE rfl
  rw [allocated] at initSpec
  have initVal : initial.val = List.replicate count.val opt.cfg.NONE := by
    simpa [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.resize,
      ssa.verify.NONE, opt.cfg.NONE]
      using (WP.spec_ok initial).mp initSpec
  obtain ⟨rootIn, _, rfl⟩ := vidx_mut_ok _ _ _ _ rootSlot
  have stackVal : stack.val = [(0#u32, rootChild)] := by
    simpa [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val]
      using BeamcProofs.Ssa.push_ok _ _ _ stackMade
  have clockVal : clock.val = 1 := by simpa using add_u32_val' clockOk
  have rootChildAt : run.firstChild.val[0]? = some rootChild := vec_read_u32 rootChildRead
  have hranked : ∀ {p c : Std.U32}, ParentEdge idom.deref p c → p ≠ ssa.verify.NONE →
      c ≠ 0#u32 → rpoRank rpoIdx.deref p < rpoRank rpoIdx.deref c :=
    fun e hp hc =>
      ((run.assigned_parents trans fits).2.2.2 e
        (by simpa only [ssa.verify.NONE, opt.cfg.NONE] using hp)).1 hc
  refine production_linked_intervals (count := count) lc hranked ?_ numbered
  have hact : activeNodesOf stack 1#usize = [0#u32] := by simp [activeNodesOf, stackVal]
  refine ⟨by simp [stackVal], ?_, ?_, ?_, ?_⟩
  · intro e he
    rw [stackVal, List.take_of_length_le (by simp), List.mem_singleton] at he
    subst e; exact run.countPos
  · intro e he hne
    rw [stackVal, List.take_of_length_le (by simp), List.mem_singleton] at he
    subst e; exact lc.firstSound run.countPos rootChildAt hne
  · rw [hact]; simp
  · rw [hact, clockVal]
    have unknownLast : ∀ {node label}, ¬NumberedAt initial node label := by
      intro node label numbered
      have read := numbered.1
      rw [initVal, List.getElem?_replicate] at read
      split at read
      · exact numbered.2 (Option.some.inj read.symm)
      · simp at read
    have onlyRoot : ∀ {node label}, NumberedAt (initial.set 0#usize 0#u32) node label →
        node = 0#u32 ∧ label = 0#u32 := by
      intro node label read
      by_cases isRoot : node = 0#u32
      · subst node
        have numeric : (initial.set 0#usize 0#u32).val[0]? = some label := by
          simpa only [UScalar.ofNatCore_val_eq] using read.1
        rw [alloc.vec.Vec.set_val_eq, UScalar.ofNatCore_val_eq,
          List.getElem?_set_self (by simpa only [UScalar.ofNatCore_val_eq] using rootIn)] at numeric
        exact ⟨rfl, Option.some.inj numeric.symm⟩
      · have different : 0 ≠ node.val := by
          intro equal
          exact isRoot (UScalar.eq_of_val_eq (by simpa using equal.symm))
        have inherited := read.1
        rw [alloc.vec.Vec.set_val_eq, UScalar.ofNatCore_val_eq,
          List.getElem?_set_ne different] at inherited
        exact (unknownLast ⟨inherited, read.2⟩).elim
    refine ⟨?_, fun read => (unknownLast read).elim, ?_, ?_⟩
    · intro node label read
      rw [(onlyRoot read).2]; simp
    · intro node label read
      exact Or.inl (by simp [(onlyRoot read).1])
    · intro a b pa pb atA atB _ _
      rw [(onlyRoot atA).1, (onlyRoot atB).1]

/-- The preorder and last-descendant test on the production result implies
dominance in the original segment graph. -/
theorem DominatorComputation.interval_dominates {g count idom rpoIdx pre last}
    (run : DominatorComputation g count idom rpoIdx pre last)
    (trans : PredecessorsTranspose g count.val) (fits : count.val ≤ opt.cfg.NONE.val)
    {dominator target first current finish : Std.U32}
    (dominatorAt : pre.val[dominator.val]? = some first) (dominatorKnown : first ≠ opt.cfg.NONE)
    (targetAt : pre.val[target.val]? = some current) (targetKnown : current ≠ opt.cfg.NONE)
    (finishAt : last.val[dominator.val]? = some finish)
    (lower : first.val ≤ current.val) (upper : current.val ≤ finish.val) :
    CsrDominates g.sstart.deref g.slist.deref dominator target := by
  apply run.parent_dominates trans fits
  exact run.actual_intervals trans fits dominator target first current finish
    ⟨dominatorAt, dominatorKnown⟩ ⟨targetAt, targetKnown⟩ finishAt lower upper

end BeamcProofs.Opt.FullPassSound.Gvn
