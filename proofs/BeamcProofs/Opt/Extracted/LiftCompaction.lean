import BeamcProofs.Opt.EscapeCommon

namespace BeamcProofs.Opt.Extracted.LiftCompaction

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open BeamcProofs.Ssa (add1_ok bind_eq_ok loop_ind push_ok vidx_ok)

private abbrev Instructions := alloc.vec.Vec ssa.SsaInstr

private theorem carry_step (instrs : List ssa.SsaInstr) (next : ssa.SsaInstr)
    (i : Nat) (inside : i < instrs.length) :
    (instrs.set i next).take (i + 1) ++ [instrs[i]] ++ (instrs.set i next).drop (i + 1) =
      instrs.take i ++ [next] ++ instrs.drop i := by
  have newInside : i < (instrs.set i next).length := by simpa using inside
  rw [List.take_succ_eq_append_getElem newInside, List.take_set_of_le (Nat.le_refl i),
    List.getElem_set_self, List.drop_set_of_lt (Nat.lt_succ_self i),
    List.drop_eq_getElem_cons inside]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem prepend_loop {original remaining : Instructions} {tail : ssa.SsaInstr}
    (run : ssa.verify.prepend_reduction_check_loop original (.RedsCheck 1#u32) 0#usize =
      ok (remaining, tail)) :
    remaining.val ++ [tail] = .RedsCheck 1#u32 :: original.val := by
  unfold ssa.verify.prepend_reduction_check_loop at run
  refine loop_ind _ (fun (state : Instructions × ssa.SsaInstr × Usize) =>
      original.val.length - state.2.2.val)
    (fun (items, next, i) => items.val.length = original.val.length ∧
      i.val ≤ original.val.length ∧
      items.val.take i.val ++ [next] ++ items.val.drop i.val = .RedsCheck 1#u32 :: original.val)
    (fun result => result.1.val ++ [result.2] = .RedsCheck 1#u32 :: original.val)
    ?_ _ _ (by simp) run
  rintro ⟨items, next, i⟩ ⟨size, bounded, carried⟩
  constructor
  · intro result step
    simp only [ssa.verify.prepend_reduction_check_loop.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i atEnd
      have done : items.val.length ≤ i.val := by simpa using atEnd
      have pos : i.val = items.val.length := by omega
      have same : (items, next) = result := by simpa using step
      subst result
      simpa only [pos, List.take_length, List.drop_length, List.append_nil] using carried
  · intro result step
    simp only [ssa.verify.prepend_reduction_check_loop.body] at step
    split at step
    · obtain ⟨⟨old, put⟩, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, rfl, rfl⟩ := vidx_mut_ok _ _ _ _ indexed
      change Std.bind (i + 1#usize)
        (fun i' => ok (cont (items.set i next, items.val[i.val], i'))) = _ at step
      obtain ⟨i', advanced, step⟩ := (bind_eq_ok _ _ _).mp step
      have same : (items.set i next, items.val[i.val], i') = result := by simpa using step
      subst result
      have successor := add1_ok _ _ advanced
      have within : i.val < original.val.length := size ▸ inside
      constructor
      · refine ⟨by rwa [alloc.vec.Vec.set_val_eq, List.length_set], by omega, ?_⟩
        rw [alloc.vec.Vec.set_val_eq, successor, carry_step _ _ _ inside]
        exact carried
      · change original.val.length - i'.val < original.val.length - i.val
        rw [successor]
        omega
    · simp at step

/-- Inserting the missing loop-header check preserves every original
instruction in order, following exactly one new reduction check. -/
theorem prepend_reduction_check_spec {instrs out : Instructions}
    (run : ssa.verify.prepend_reduction_check instrs = ok out) :
    out.val = .RedsCheck 1#u32 :: instrs.val := by
  unfold ssa.verify.prepend_reduction_check at run
  obtain ⟨⟨remaining, tail⟩, rotated, pushed⟩ := (bind_eq_ok _ _ _).mp run
  exact (push_ok remaining tail out pushed).trans (prepend_loop rotated)

/-- A block marked by the production DFS pass retains its existing leading
check, or gains a cost-one check ahead of all its original instructions. -/
theorem mark_loop_header_spec {instrs out : Instructions}
    (run : ssa.verify.mark_loop_header instrs true = ok out) :
    out.val = match instrs.val with
      | .RedsCheck cost :: rest => .RedsCheck cost :: rest
      | original => .RedsCheck 1#u32 :: original := by
  unfold ssa.verify.mark_loop_header at run
  cases contents : instrs.val with
  | nil =>
    have empty : alloc.vec.Vec.is_empty instrs = ok true := by
      simp [alloc.vec.Vec.is_empty, contents]
    simp only [empty, bind_ok, ite_true, Bool.false_eq_true, ite_false] at run
    simpa only [contents] using prepend_reduction_check_spec run
  | cons first rest =>
    have nonempty : alloc.vec.Vec.is_empty instrs = ok false := by
      simp [alloc.vec.Vec.is_empty, contents]
    have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr)
        instrs 0#usize = ok first := by
      rw [alloc.vec.Vec.index_slice_index]
      simp [alloc.vec.Vec.index_usize, contents]
    simp only [nonempty, bind_ok, Bool.false_eq_true, ite_false, indexed, ite_true] at run
    cases first
    case RedsCheck cost =>
      have same : instrs = out := by simpa using run
      exact same ▸ contents
    all_goals
      have prepended : out.val = .RedsCheck 1#u32 :: instrs.val :=
        prepend_reduction_check_spec (by simpa using run)
      simpa only [contents] using prepended

/-- The final header-marking pass leaves unmarked instruction lists intact. -/
theorem mark_non_header_spec {instrs out : Instructions}
    (run : ssa.verify.mark_loop_header instrs false = ok out) :
    out = instrs := by
  unfold ssa.verify.mark_loop_header at run
  cases contents : instrs.val with
  | nil =>
    have empty : alloc.vec.Vec.is_empty instrs = ok true := by
      simp [alloc.vec.Vec.is_empty, contents]
    simp [empty, bind_ok] at run
    exact run.symm
  | cons first rest =>
    have nonempty : alloc.vec.Vec.is_empty instrs = ok false := by
      simp [alloc.vec.Vec.is_empty, contents]
    have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr)
        instrs 0#usize = ok first := by
      rw [alloc.vec.Vec.index_slice_index]
      simp [alloc.vec.Vec.index_usize, contents]
    cases first <;> simpa [nonempty, indexed, bind_ok] using run.symm

private abbrev Blocks := alloc.vec.Vec ssa.SsaBlock
private abbrev Headers := alloc.vec.Vec Bool

def headerInstructions (flag : Bool) (instrs : List ssa.SsaInstr) : List ssa.SsaInstr :=
  if flag then
    match instrs with
    | .RedsCheck cost :: rest => .RedsCheck cost :: rest
    | original => .RedsCheck 1#u32 :: original
  else instrs

def BlocksMarked (headers : Headers) (original output : Blocks) : Prop :=
  output.val.length = original.val.length ∧
    ∀ (i : Nat) (block : ssa.SsaBlock), original.val[i]? = some block →
      ∃ (result : ssa.SsaBlock) (flag : Bool),
        output.val[i]? = some result ∧ headers.val[i]? = some flag ∧
        result = { block with instrs := result.instrs } ∧
        result.instrs.val = headerInstructions flag block.instrs.val

private def MarkedPrefix (headers : Headers) (original current : Blocks) (i : Nat) : Prop :=
  current.val.length = original.val.length ∧ i ≤ original.val.length ∧
    (∀ j, i ≤ j → current.val[j]? = original.val[j]?) ∧
    ∀ j < i, ∀ block, original.val[j]? = some block →
      ∃ result flag, current.val[j]? = some result ∧ headers.val[j]? = some flag ∧
        result = { block with instrs := result.instrs } ∧
        result.instrs.val = headerInstructions flag block.instrs.val

/-- The production marking loop changes only the instructions of blocks
identified by the computed header flags. All block indices and term edges
remain in place. -/
theorem mark_all_headers_spec {headers : Headers} {original output : Blocks}
    (run : ssa.verify.compact_and_mark_loops_core_loop4 original 0#usize
      (alloc.vec.Vec.len original) headers = ok output) :
    BlocksMarked headers original output := by
  unfold ssa.verify.compact_and_mark_loops_core_loop4 at run
  refine loop_ind _ (fun (state : Blocks × Usize) => original.val.length - state.2.val)
    (fun (blocks, i) => MarkedPrefix headers original blocks i.val)
    (BlocksMarked headers original) ?_ _ _
    (by simp [MarkedPrefix]) run
  rintro ⟨items, i⟩ ⟨size, cursor, unchanged, marked⟩
  constructor
  · intro result step
    simp only [ssa.verify.compact_and_mark_loops_core_loop4.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i finished
      have finishedNat : original.val.length ≤ i.val := by
        simpa [alloc.vec.Vec.len] using finished
      have same : items = result := by simpa using step
      subst result
      refine ⟨size, ?_⟩
      intro j block read
      exact marked j (by have inside := (List.getElem?_eq_some_iff.mp read).1; omega) block read
  · intro result step
    simp only [ssa.verify.compact_and_mark_loops_core_loop4.body] at step
    split at step
    · obtain ⟨⟨block, put⟩, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, rfl, rfl⟩ := vidx_mut_ok _ _ _ _ indexed
      obtain ⟨flag, flagRead, step⟩ := (bind_eq_ok _ _ _).mp step
      rw [alloc.vec.Vec.index_slice_index] at flagRead
      obtain ⟨flagInside, rfl⟩ := vidx_ok _ _ _ flagRead
      obtain ⟨changed, changedRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨next, nextRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have same : (items.set i { items.val[i.val] with instrs := changed }, next) = result := by
        simpa using step
      subst result
      have successor := add1_ok _ _ nextRun
      have insideOriginal : i.val < original.val.length := size ▸ inside
      constructor
      · change MarkedPrefix headers original
          (items.set i { items.val[i.val] with instrs := changed }) next.val
        rw [successor]
        refine ⟨by rwa [alloc.vec.Vec.set_val_eq, List.length_set], by omega, ?_, ?_⟩
        · intro j after
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : i.val ≠ j)]
          exact unchanged j (by omega)
        · intro j earlier block atOriginal
          rw [alloc.vec.Vec.set_val_eq]
          by_cases here : j = i.val
          · subst j
            have blockEq : items.val[i.val] = block := by
              have read := unchanged i.val (Nat.le_refl _)
              rw [atOriginal, List.getElem?_eq_getElem inside] at read
              exact Option.some.inj read
            rw [List.getElem?_set_self inside, blockEq]
            refine ⟨{ block with instrs := changed }, headers.val[i.val], rfl,
              List.getElem?_eq_getElem flagInside, rfl, ?_⟩
            rw [blockEq] at changedRun
            cases flagValue : headers.val[i.val] with
            | false =>
              rw [flagValue] at changedRun
              simp [headerInstructions, mark_non_header_spec changedRun]
            | true =>
              rw [flagValue] at changedRun
              simpa [headerInstructions] using mark_loop_header_spec changedRun
          · rw [List.getElem?_set_ne (Ne.symm here)]
            exact marked j (by omega) block atOriginal
      · change original.val.length - next.val < original.val.length - i.val
        rw [successor]
        omega
    · simp at step

/-- The production core rejects missing entries before visiting any edge. -/
theorem compact_empty :
    ssa.verify.compact_and_mark_loops_core (alloc.vec.Vec.new ssa.SsaBlock) =
      ok (.Err .EmptyFunction) := by
  simp [ssa.verify.compact_and_mark_loops_core]

private abbrev Successors := alloc.vec.Vec (alloc.vec.Vec U32)

def SuccessorCache (blocks : Blocks) (cache : Successors) (cursor : Nat) : Prop :=
  cache.val.length = cursor ∧ cursor ≤ blocks.val.length ∧
    ∀ i < cursor, ∀ source, blocks.val[i]? = some source →
      ∃ edges, cache.val[i]? = some edges ∧
        ssa.verify.block_succs source (alloc.vec.Vec.new U32) = ok edges

/-- The DFS consumes the verifier's complete successor list for each
compacted block, in the same block order. -/
theorem successor_cache_spec {blocks : Blocks} {cache : Successors}
    (run : ssa.verify.compact_and_mark_loops_core_loop2 blocks 0#usize blocks.len
      (alloc.vec.Vec.with_capacity _ blocks.len) = ok cache) :
    SuccessorCache blocks cache blocks.val.length := by
  unfold ssa.verify.compact_and_mark_loops_core_loop2 at run
  refine loop_success _ (fun (cursor, rows) => SuccessorCache blocks rows cursor.val)
    (fun result => SuccessorCache blocks result blocks.val.length) ?_ ?_ _ _
    (by simp [SuccessorCache, alloc.vec.Vec.with_capacity]) run
  · rintro ⟨i, rows⟩ next ⟨size, bounded, readRows⟩ step
    simp only [ssa.verify.compact_and_mark_loops_core_loop2.body] at step
    split at step
    · obtain ⟨source, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, sourceRow⟩ := vidx_ok _ _ _ indexed
      obtain ⟨edges, successors, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rows', appended, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
      have same : (i', rows') = next := by simpa using step
      subst next
      have insert := push_ok _ _ _ appended
      have advanced := add1_ok _ _ advance
      refine ⟨by rw [insert, List.length_append, List.length_singleton, size, advanced],
        by omega, ?_⟩
      intro j beforeEnd block found
      by_cases prior : j < i.val
      · obtain ⟨list, earlier, transfer⟩ := readRows j prior block found
        refine ⟨list, ?_, transfer⟩
        rwa [insert, List.getElem?_append_left (show j < rows.val.length by omega)]
      · have here : j = i.val := by omega
        subst j
        have sameBlock : source = block := by
          simpa only [List.getElem?_eq_getElem inside, ← sourceRow, Option.some.injEq] using found
        subst block
        refine ⟨edges, ?_, successors⟩
        rw [insert, ← size, List.getElem?_append_right (Nat.le_refl _)]
        simp
    · simp at step
  · rintro ⟨i, rows⟩ result inv step
    simp only [ssa.verify.compact_and_mark_loops_core_loop2.body] at step
    split at step
    · obtain ⟨source, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨edges, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rows', _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i', _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · rename_i exhausted
      have past : blocks.val.length ≤ i.val := by simpa using exhausted
      have doneAt : i.val = blocks.val.length := Nat.le_antisymm inv.2.1 past
      have same : rows = result := by simpa using step
      subst result
      exact doneAt ▸ inv

/-- The header flags used by the marking loop come from the production DFS
over the cached edges of the compacted blocks. -/
def HeaderDecisions (blocks : Blocks) (result : Headers) : Prop :=
  ∃ (cache : Successors) (colors : alloc.vec.Vec U8) (flags : Headers)
      (stack : alloc.vec.Vec (U32 × U32)),
    SuccessorCache blocks cache blocks.val.length ∧
    colors.val = (List.replicate blocks.val.length 0#u8).set 0 1#u8 ∧
    flags.val = List.replicate blocks.val.length false ∧ stack.val = [(0#u32, 0#u32)] ∧
    ssa.verify.compact_and_mark_loops_core_loop3 colors flags stack cache 1#usize = ok result

end BeamcProofs.Opt.Extracted.LiftCompaction
