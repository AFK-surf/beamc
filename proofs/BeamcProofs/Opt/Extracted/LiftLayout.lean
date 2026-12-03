import BeamcProofs.Opt.Extracted.LiftEdges
import BeamcProofs.Opt.Extracted.LiftNumbering
import BeamcProofs.Opt.Extracted.LiftReachability

namespace BeamcProofs.Opt.Extracted.LiftLayout

open Aeneas Aeneas.Std BeamcCore.Opt Result ControlFlow
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open BeamcProofs.Ssa (add1_ok bind_eq_ok deref_val marked marked_in_range none_val push_ok slot slot_of_lt vidx_ok)
open LiftCompaction LiftEdges LiftNumbering LiftReachability

private abbrev Blocks := alloc.vec.Vec ssa.SsaBlock
private abbrev Ids := alloc.vec.Vec U32

/-- The original block’s parameters survive, and its body and terminator
are rewritten by the two production edge remappers. -/
def RemappedBlock (ids : Ids) (id : U32) (source output : ssa.SsaBlock) : Prop :=
  output.id = id ∧ output.params = source.params ∧
    ssa.verify.compact_and_mark_loops_core_loop1_loop0 ids source.instrs 0#usize = ok output.instrs ∧
    ssa.verify.remap_term source.term (alloc.vec.Vec.deref ids) = ok output.term

def DenseLayout (ids : Ids) (source output : Blocks) (i : Nat) : Prop :=
  output.val.length = reachableRank ids.val i ∧
    ∀ j < i, ∀ (id : U32) (original : ssa.SsaBlock),
      ids.val[j]? = some id → id ≠ ssa.verify.NONE → source.val[j]? = some original →
      ∃ moved, output.val[reachableRank ids.val j]? = some moved ∧
        RemappedBlock ids id original moved

private def LayoutPrefix (ids : Ids) (source current output : Blocks) (i : Nat) : Prop :=
  i ≤ source.val.length ∧
    (∀ j, i ≤ j → current.val[j]? = source.val[j]?) ∧
    DenseLayout ids source output i

/-- The production block loop emits the non-sentinel blocks once, in original
order, with their original parameters and rewritten outgoing edges. -/
theorem remap_blocks {ids : Ids} {source initial output : Blocks}
    (empty : initial.val = [])
    (run : ssa.verify.compact_and_mark_loops_core_loop1 (alloc.vec.Vec.len source)
      ids initial source 0#usize = ok output) :
    DenseLayout ids source output source.val.length := by
  unfold ssa.verify.compact_and_mark_loops_core_loop1 at run
  refine loop_success _
    (fun (out, src, i) => LayoutPrefix ids source src out i.val)
    (fun out => DenseLayout ids source out source.val.length) ?_ ?_ _ _
    (by simp [LayoutPrefix, DenseLayout, reachableRank, empty]) run
  · rintro ⟨out, src, i⟩ state ⟨bounded, unread, size, moved⟩ step
    simp only [ssa.verify.compact_and_mark_loops_core_loop1.body] at step
    split at step
    · rename_i beforeEnd
      have within : i.val < source.val.length := by simpa using beforeEnd
      obtain ⟨id, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨idInside, readId⟩ := vidx_ok _ _ _ indexed
      have rank := rank_step ids.val i.val idInside
      by_cases absent : id = ssa.verify.NONE
      · simp only [absent, bne_self_eq_false, Bool.false_eq_true, ite_false] at step
        obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
        have same : (out, src, i') = state := by simpa using step
        subst state
        have atNext := add1_ok _ _ advance
        have sentinel : ids.val[i.val] = ssa.verify.NONE := readId.symm.trans absent
        simp only [ite_eq_left sentinel, Nat.add_zero] at rank
        refine ⟨by omega, fun j after => unread j (by omega), by rw [atNext, rank, size], ?_⟩
        intro j earlier old block read present sourceAt
        by_cases prior : j < i.val
        · exact moved j prior old block read present sourceAt
        · have here : j = i.val := by omega
          subst j
          rw [List.getElem?_eq_getElem idInside, sentinel] at read
          exact (present (Option.some.inj read).symm).elim
      · have present : (id != ssa.verify.NONE) = true := by simp [absent]
        simp only [present, ite_true] at step
        obtain ⟨⟨block, put⟩, read, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨inside, readBlock, rfl⟩ := vidx_mut_ok _ _ _ _ read
        simp only [core.mem.replace] at step
        obtain ⟨instructions, rewriteBody, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨term, rewriteTerm, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨out', pushed, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
        have same := Result.ok_injective step
        cases same
        have atNext := add1_ok _ _ advance
        have notSentinel : ids.val[i.val] ≠ ssa.verify.NONE := readId ▸ absent
        rw [ite_eq_right notSentinel] at rank
        let updated : ssa.SsaBlock := { block with id := id, instrs := instructions, term := term }
        have appended : out'.val = out.val ++ [updated] := push_ok _ _ _ pushed
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro j after
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : i.val ≠ j)]
          exact unread j (by omega)
        · rw [appended, List.length_append, List.length_singleton, size, atNext, rank]
        · intro j earlier old original atId reachable atSource
          by_cases prior : j < i.val
          · obtain ⟨previous, previousAt, mapping⟩ := moved j prior old original atId reachable atSource
            have hasPrevious := (List.getElem?_eq_some_iff.mp previousAt).1
            refine ⟨previous, ?_, mapping⟩
            rw [appended, List.getElem?_append_left hasPrevious]
            exact previousAt
          · have here : j = i.val := by omega
            subst j
            have sameId : id = old :=
              Option.some.inj ((by simpa [List.getElem?_eq_getElem idInside, readId] using atId) :
                some id = some old)
            have indexedBlock : src.val[i.val]? = some block := by
              simp [List.getElem?_eq_getElem inside, readBlock]
            have sameBlock : block = original :=
              Option.some.inj (indexedBlock.symm.trans ((unread _ (Nat.le_refl _)).trans atSource))
            subst old
            subst original
            refine ⟨updated, ?_, rfl, rfl, rewriteBody, rewriteTerm⟩
            rw [appended, ← size, List.getElem?_append_right (Nat.le_refl _)]
            simp
    · simp at step
  · rintro ⟨out, src, i⟩ result ⟨bounded, _, invariant⟩ step
    simp only [ssa.verify.compact_and_mark_loops_core_loop1.body] at step
    split at step
    · obtain ⟨id, _, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨⟨block, put⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        simp only [core.mem.replace] at step
        obtain ⟨instructions, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨term, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨out', _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i', _, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
      · obtain ⟨i', _, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
    · rename_i done
      have pastEnd : source.val.length ≤ i.val := by simpa using done
      have finished : i.val = source.val.length := by omega
      have same : out = result := by simpa using step
      subst result
      exact finished ▸ invariant

private theorem initial_map {initial : Ids} {n : Usize}
    (sized : alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) n
      ssa.verify.NONE = ok initial) :
    initial.val = List.replicate n.val ssa.verify.NONE := by
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
    n ssa.verify.NONE rfl
  rw [sized] at spec
  simpa [List.resize] using (WP.spec_ok initial).mp spec

/-- A successful compact-and-mark run retains the visited blocks in dense
original order, then marks the loop headers at those same dense indices. -/
theorem compact_and_mark_loop_layout {source output : Blocks}
    (fits : source.val.length < ssa.verify.NONE.val)
    (run : ssa.verify.compact_and_mark_loops_core source = ok (.Ok output)) :
    ∃ (visited ids : Ids) (count : U32) (beforeHeaders : Blocks)
      (headers : alloc.vec.Vec Bool),
      visited.val.length = source.val.length ∧ visited.val[0]? = some 0#u32 ∧
      (∀ i, marked visited.val i ↔ Reachable source i) ∧
      ssa.verify.compact_ids (alloc.vec.Vec.deref visited) = ok (ids, count) ∧
      DenseLayout ids source beforeHeaders source.val.length ∧
      HeaderDecisions beforeHeaders headers ∧
      BlocksMarked headers beforeHeaders output := by
  simp only [ssa.verify.compact_and_mark_loops_core, lift, bind_ok] at run
  split at run
  · simp at run
  · obtain ⟨map, resize, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, put⟩, atZero, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, _, rfl⟩ := vidx_mut_ok _ _ _ _ atZero
    obtain ⟨queue, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨visited, bad⟩, discovery, run⟩ := (bind_eq_ok _ _ _).mp run
    cases bad with
    | true => simp at run
    | false =>
      obtain ⟨⟨ids, count⟩, number, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨beforeHeaders, moved, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨colors, emptyColors, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨flags, emptyFlags, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨successors, readSuccessors, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨stack, startStack, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, startColor⟩, startAt, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ startAt
      obtain ⟨headers, scan, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨result, didMark, run⟩ := (bind_eq_ok _ _ _).mp run
      have same : result = output := by simpa using run
      subst result
      have mapLength : map.val.length = source.val.length := by
        simp [initial_map resize, alloc.vec.Vec.len]
      have sized : (map.set 0#usize 0#u32).val.length = (alloc.vec.Vec.len source).val := by
        simp [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.len, mapLength]
      have atEntry : (map.set 0#usize 0#u32).val[0]? = some 0#u32 := by
        rw [alloc.vec.Vec.set_val_eq]
        exact List.getElem?_set_self inside
      have justEntry (i : Nat) (seen : marked (map.set 0#usize 0#u32).val i) : i = 0 := by
        by_contra notZero
        have within := marked_in_range seen
        rw [alloc.vec.Vec.set_val_eq, List.length_set] at within
        have originals := initial_map resize
        have inSource : i < source.val.length := mapLength ▸ within
        have atOld : map.val[i]? = some ssa.verify.NONE := by
          rw [originals, List.getElem?_replicate]
          simp [inSource]
        rw [marked, slot, alloc.vec.Vec.set_val_eq] at seen
        change (map.val.set 0 0#u32)[i]?.getD ssa.verify.NONE ≠ ssa.verify.NONE at seen
        rw [List.getElem?_set_ne (Ne.symm notZero), atOld] at seen
        exact seen rfl
      have initialQueue : queue.val = [0#u32] := push_ok _ _ _ pushed
      obtain ⟨visitedLength, entry, reachable⟩ :=
        visit_reachable fits sized atEntry justEntry initialQueue discovery
      have colorSpec := alloc.vec.Vec.resize_spec core.clone.CloneU8 (alloc.vec.Vec.new U8)
        beforeHeaders.len 0#u8 rfl
      rw [emptyColors] at colorSpec
      have flagSpec := alloc.vec.Vec.resize_spec core.clone.CloneBool (alloc.vec.Vec.new Bool)
        beforeHeaders.len false rfl
      rw [emptyFlags] at flagSpec
      have colorValues : colors.val = List.replicate beforeHeaders.val.length 0#u8 := by
        simpa [List.resize, alloc.vec.Vec.len] using (WP.spec_ok colors).mp colorSpec
      have flagValues : flags.val = List.replicate beforeHeaders.val.length false := by
        simpa [List.resize, alloc.vec.Vec.len] using (WP.spec_ok flags).mp flagSpec
      have headersFound : HeaderDecisions beforeHeaders headers := by
        exact ⟨successors, colors.set 0#usize 1#u8, flags, stack, successor_cache_spec readSuccessors,
          by rw [alloc.vec.Vec.set_val_eq, colorValues]; rfl, flagValues, push_ok _ _ _ startStack, scan⟩
      exact ⟨visited, ids, count, beforeHeaders, headers, visitedLength, entry, reachable, number,
        remap_blocks rfl moved, headersFound, mark_all_headers_spec didMark⟩

/-- Every block retained by the traversal has its dense original-order index,
unchanged parameters, production-renumbered instructions and terminator, and
the specified header check at that exact index in the final block array. -/
theorem compacted_retained_block {source output : Blocks}
    (fits : source.val.length < ssa.verify.NONE.val)
    (run : ssa.verify.compact_and_mark_loops_core source = ok (.Ok output)) :
    ∃ (visited ids : Ids) (count : U32),
      visited.val.length = source.val.length ∧ output.val.length = count.val ∧
      visited.val[0]? = some 0#u32 ∧
      (∀ i, marked visited.val i ↔ Reachable source i) ∧
      ssa.verify.compact_ids (alloc.vec.Vec.deref visited) = ok (ids, count) ∧
      ∀ (i : Nat) (original : ssa.SsaBlock),
        source.val[i]? = some original → Reachable source i →
        ∃ (id : U32) (moved final : ssa.SsaBlock) (header : Bool),
          ids.val[i]? = some id ∧ id.val = reachableRank visited.val i ∧
          RemappedBlock ids id original moved ∧ output.val[id.val]? = some final ∧
          final.id = id ∧ final.params = original.params ∧ final.term = moved.term ∧
          final.instrs.val = headerInstructions header moved.instrs.val := by
  obtain ⟨visited, ids, count, results, headers, size, entry, correct, number, layout, _, markedBlocks⟩ :=
    compact_and_mark_loop_layout fits run
  have sameRank : ∀ i, i ≤ visited.val.length →
      reachableRank ids.val i = reachableRank visited.val i := by
    simpa only [deref_val] using compact_ids_same_rank number
  have total : count.val = reachableRank visited.val visited.val.length := by
    simpa only [deref_val] using (compact_ids_rank number).2.1
  have outputSize : output.val.length = count.val := by
    rw [markedBlocks.1, layout.1, ← size, sameRank _ (Nat.le_refl _), total]
  refine ⟨visited, ids, count, size, outputSize, entry, correct, number, ?_⟩
  intro i original atSource reachable
  have seen := (correct i).mpr reachable
  have inside := marked_in_range seen
  have nonSentinel : visited.val[i] ≠ ssa.verify.NONE := by
    simpa only [marked, slot_of_lt inside] using seen
  have insideDeref : i < (alloc.vec.Vec.deref visited).val.length := by
    simpa only [deref_val] using inside
  have presentDeref : (alloc.vec.Vec.deref visited).val[i] ≠ ssa.verify.NONE := by
    simpa only [deref_val] using nonSentinel
  have ⟨indexed, inOutput⟩ := compact_ids_reachable number insideDeref presentDeref
  rw [deref_val] at indexed inOutput
  cases idAt : ids.val[i]? with
  | none => simp [idAt] at indexed
  | some id =>
    have idRank : id.val = reachableRank visited.val i := by simpa [idAt] using indexed
    have present : id ≠ ssa.verify.NONE := by
      intro eq
      have bound : count.val ≤ U32.max := by scalar_tac
      rw [eq] at idRank
      rw [none_val] at idRank
      exact (Nat.not_lt_of_ge (idRank ▸ bound)) inOutput
    obtain ⟨moved, atMoved, remapped⟩ :=
      layout.2 i (by omega) id original idAt present atSource
    rw [sameRank i (Nat.le_of_lt inside), ← idRank] at atMoved
    obtain ⟨final, header, atFinal, _, shape, instructions⟩ := markedBlocks.2 _ _ atMoved
    refine ⟨id, moved, final, header, rfl, idRank, remapped, atFinal, ?_, ?_, ?_, instructions⟩
    · rw [shape]
      exact remapped.1
    · rw [shape]
      exact remapped.2.1
    · rw [shape]

private theorem blockPc_succ (f : ssa.SsaFunction) (base i : Nat)
    (inside : i < f.blocks.val.length) :
    CoreToFullSsa.blockPc f base (i + 1) =
      CoreToFullSsa.blockPc f base i + f.blocks.val[i].instrs.val.length + 1 := by
  simp only [CoreToFullSsa.blockPc, List.take_succ_eq_append_getElem inside, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

private theorem blockPc_order (f : ssa.SsaFunction) (base : Nat) {i j : Nat}
    (order : i ≤ j) (within : j ≤ f.blocks.val.length) :
    CoreToFullSsa.blockPc f base i ≤ CoreToFullSsa.blockPc f base j := by
  induction order with
  | refl => exact Nat.le_refl _
  | @step j le prior =>
    rw [show j.succ = j + 1 from rfl, blockPc_succ f base j (by omega)]
    exact Nat.le_trans (prior (by omega)) (by omega)

/-- Jump direction depends only on block order, including branches to the
start of the current block. Inserted checks may change addresses and lengths. -/
theorem edge_before_terminator_iff (f : ssa.SsaFunction) (base : Nat)
    {sourceIndex dest : Nat} {block : ssa.SsaBlock}
    (row : f.blocks.val[sourceIndex]? = some block) (target : dest < f.blocks.val.length) :
    CoreToFullSsa.blockPc f base dest ≤
      CoreToFullSsa.blockPc f base sourceIndex + block.instrs.val.length ↔ dest ≤ sourceIndex := by
  obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp row
  constructor
  · intro before
    by_contra notBefore
    have first := blockPc_succ f base sourceIndex inside
    have later := blockPc_order f base (show sourceIndex + 1 ≤ dest by omega) (by omega)
    rw [same] at first
    omega
  · intro le
    have earlier := blockPc_order f base le (Nat.le_of_lt inside)
    omega

/-- For retained blocks, the original and dense terminator edges charge
reductions in the same direction. This holds with the final header checks. -/
theorem compacted_edge_direction {source target : ssa.SsaFunction} (base : Nat)
    {visited : Ids} {sourceIndex dest newFrom newDest : Nat}
    {original compacted : ssa.SsaBlock}
    (row : source.blocks.val[sourceIndex]? = some original)
    (targetRow : target.blocks.val[newFrom]? = some compacted)
    (destination : dest < source.blocks.val.length)
    (targetDestination : newDest < target.blocks.val.length)
    (fromSeen : sourceIndex < visited.val.length)
    (presentFrom : visited.val[sourceIndex] ≠ ssa.verify.NONE)
    (fromRank : newFrom = reachableRank visited.val sourceIndex)
    (destRank : newDest = reachableRank visited.val dest) :
    CoreToFullSsa.blockPc target base newDest ≤
        CoreToFullSsa.blockPc target base newFrom + compacted.instrs.val.length ↔
      CoreToFullSsa.blockPc source base dest ≤
        CoreToFullSsa.blockPc source base sourceIndex + original.instrs.val.length := by
  rw [edge_before_terminator_iff _ _ targetRow targetDestination,
    edge_before_terminator_iff _ _ row destination, fromRank, destRank]
  constructor
  · intro ranks
    by_contra notBefore
    have passed := rank_step visited.val sourceIndex fromSeen
    rw [ite_eq_right presentFrom] at passed
    have later := rank_mono visited.val (show sourceIndex + 1 ≤ dest by omega)
    omega
  · exact rank_mono visited.val

end BeamcProofs.Opt.Extracted.LiftLayout
