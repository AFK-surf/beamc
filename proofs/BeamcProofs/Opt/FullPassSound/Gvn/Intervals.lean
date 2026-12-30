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
    (run : opt.cfg.dom_intervals_loop9 initialPre initialLast childStarts children counter stack =
      ok (pre, last)) :
    NumberingResult parents childStarts children pre last := by
  unfold opt.cfg.dom_intervals_loop9 at run
  refine Extracted.loop_partial _
    (fun (pre, last, counter, stack) => NumberingState count parents order pre last counter stack ∧
      TraversedChildRows childStarts children pre last stack)
    (fun (pre, last) => NumberingResult parents childStarts children pre last) ?_ _ ⟨initial, rows⟩ _ run
  rintro ⟨pre, last, counter, stack⟩ ⟨state, tracked⟩
  constructor
  · rintro ⟨answerPre, answerLast⟩ done
    simp only [opt.cfg.dom_intervals_loop9.body, opt.util.Stack.is_empty, bind_ok] at done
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
    simp only [opt.cfg.dom_intervals_loop9.body, opt.util.Stack.is_empty, bind_ok] at step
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
    (numbered : opt.cfg.dom_intervals_loop9 (putRoot 0#u32) initial childStarts children counter stack =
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

private theorem DominatorComputation.actual_intervals {count starts edges pre last}
    (run : DominatorComputation count starts edges pre last)
    (completeStarts : count.val < starts.val.length) (fits : count.val ≤ opt.cfg.NONE.val) :
    NumberedAncestor run.parents.deref pre last := by
  obtain ⟨initial, _, putRoot, emptyStack, counter, stack, allocated, rootSlot, made,
    advanced, entered, numbered⟩ := run.numbered
  refine (production_intervals_from_root (order := run.reverseIndices.deref)
    allocated rootSlot made advanced entered numbered ?_).ancestry
  intro parent child first stop index inside atFirst atStop low high childRead
  obtain ⟨edge, parentKnown, notRoot, childIn⟩ :=
    run.child_row completeStarts fits inside atFirst atStop low high childRead
  have ranked := (run.assigned_parents completeStarts fits).2.2.2 edge parentKnown
  exact ⟨childIn, Relation.ReflTransGen.tail .refl edge, ranked.1 notRoot⟩

/-- The preorder and last-descendant test on the production result implies
dominance in the original segment graph. -/
theorem DominatorComputation.interval_dominates {count starts edges pre last}
    (run : DominatorComputation count starts edges pre last)
    (completeStarts : count.val < starts.val.length) (fits : count.val ≤ opt.cfg.NONE.val)
    {dominator target first current finish : Std.U32}
    (dominatorAt : pre.val[dominator.val]? = some first) (dominatorKnown : first ≠ opt.cfg.NONE)
    (targetAt : pre.val[target.val]? = some current) (targetKnown : current ≠ opt.cfg.NONE)
    (finishAt : last.val[dominator.val]? = some finish)
    (lower : first.val ≤ current.val) (upper : current.val ≤ finish.val) :
    CsrDominates starts edges dominator target := by
  apply run.parent_dominates completeStarts fits
  exact run.actual_intervals completeStarts fits dominator target first current finish
    ⟨dominatorAt, dominatorKnown⟩ ⟨targetAt, targetKnown⟩ finishAt lower upper

end BeamcProofs.Opt.FullPassSound.Gvn
