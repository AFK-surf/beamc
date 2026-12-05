import BeamcCore.Lift.Funs
import BeamcProofs.Ssa.VerifyCommon
import BeamcProofs.Opt.Extracted.RebaseLiterals
import BeamcProofs.Opt.Extracted.LiftReachability
import BeamcProofs.Opt.Extracted.LiftLayout
import BeamcProofs.ScalarEval

namespace BeamcProofs.Sim.BeamToSsa.LiftLiteral

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok cast_usize push_ok)
open BeamcProofs.Opt.Extracted.RebaseLiterals (RebasedInstr RebasedBlock rebase_literals_spec)

/-- Extending the prepared pool behind a module literal leaves that actual
lifter lookup unchanged, regardless of the new function-local base. -/
theorem prepared_literal_lookup (state extendedState : FnLift) (input extendedInput : LiftInput)
    {extra : List ssa.LitNode} {id : U32}
    (prefixEq : extendedInput.lits.val = input.lits.val ++ extra)
    (prepared : id.val < input.lits.val.length) :
    FnLift.lit extendedState extendedInput id = FnLift.lit state input id := by
  have fits : (UScalar.cast .Usize id).val < input.lits.val.length := by
    simpa only [cast_usize] using prepared
  have extendedFits : (UScalar.cast .Usize id).val < extendedInput.lits.val.length := by
    rw [prefixEq, List.length_append]
    omega
  have first : UScalar.cast .Usize id < Slice.len input.lits := by simpa using fits
  have second : UScalar.cast .Usize id < Slice.len extendedInput.lits := by
    simpa using extendedFits
  simp only [FnLift.lit, lift, bind_ok, first, second, ite_true, Slice.index_usize,
    Slice.getElem?_Usize_eq, prefixEq, List.getElem?_append_left fits]

/-- The real local literal allocator appends one node and uses its position
relative to the function's input-dependent literal base. -/
theorem push_literal_shape {state after : FnLift} {node : ssa.LitNode} {id : U32}
    (run : FnLift.push_lit state node = ok (id, after)) :
    after = { state with new_lits := after.new_lits } ∧
    after.new_lits.val = state.new_lits.val ++ [node] ∧
    id.val = state.lit_base.val +
      (UScalar.cast .U32 (alloc.vec.Vec.len state.new_lits)).val := by
  unfold FnLift.push_lit at run
  obtain ⟨nodes, appended, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨index, indexRun, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨newId, addressRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have shape := push_ok _ _ _ appended
  have indexEq : index = alloc.vec.Vec.len state.new_lits := by
    have arithmetic := UScalar.sub_equiv (alloc.vec.Vec.len nodes) 1#usize
    rw [indexRun] at arithmetic
    apply UScalar.eq_of_val_eq
    have size : (alloc.vec.Vec.len nodes).val =
        (alloc.vec.Vec.len state.new_lits).val + 1 := by simp [shape]
    have position := arithmetic.2.1
    rw [size] at position
    simpa using position.symm
  have address := UScalar.add_equiv state.lit_base (UScalar.cast .U32 index)
  rw [addressRun, indexEq] at address
  exact ⟨rfl, shape, address.2.1⟩

/-- Changing the prepared pool base shifts each successfully allocated local
literal by precisely the base difference and keeps the new pool unchanged. -/
theorem push_literal_rebased {state shifted after shiftedAfter : FnLift}
    {node : ssa.LitNode} {id shiftedId : U32} {delta : Nat}
    (samePool : shifted.new_lits = state.new_lits)
    (shift : shifted.lit_base.val = state.lit_base.val + delta)
    (run : FnLift.push_lit state node = ok (id, after))
    (shiftedRun : FnLift.push_lit shifted node = ok (shiftedId, shiftedAfter)) :
    shiftedAfter.new_lits = after.new_lits ∧ shiftedId.val = id.val + delta := by
  obtain ⟨_, pool, index⟩ := push_literal_shape run
  obtain ⟨_, shiftedPool, shiftedIndex⟩ := push_literal_shape shiftedRun
  rw [samePool] at shiftedPool shiftedIndex
  refine ⟨(alloc.vec.Vec.eq_iff _ _).mpr (shiftedPool.trans pool.symm), ?_⟩
  omega

/-- The function-local portion of the pool uses the same local offset after
the prepared prefix grows. The two actual lookups therefore agree. -/
theorem local_literal_lookup (state extendedState : FnLift) (input extendedInput : LiftInput)
    {id extendedId : U32} {index delta : Nat}
    (literal : id.val = state.lit_base.val + index)
    (prefixSize : state.lit_base.val = input.lits.val.length)
    (extendedPrefixSize : extendedState.lit_base.val = extendedInput.lits.val.length)
    (shift : extendedState.lit_base.val = state.lit_base.val + delta)
    (newId : extendedId.val = id.val + delta) (samePool : extendedState.new_lits = state.new_lits) :
    FnLift.lit extendedState extendedInput extendedId = FnLift.lit state input id := by
  have localLookup (state : FnLift) (input : LiftInput) (id : U32)
      (address : id.val = state.lit_base.val + index)
      (base : state.lit_base.val = input.lits.val.length) :
      ∃ (offset : Usize), offset.val = index ∧
        FnLift.lit state input id = alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice ssa.LitNode) state.new_lits offset := by
    have outside : ¬ UScalar.cast .Usize id < Slice.len input.lits := by
      change ¬ (UScalar.cast .Usize id).val < input.lits.val.length
      rw [cast_usize, address, ← base]
      omega
    obtain ⟨offset, subtract, value⟩ := BeamcProofs.usub_ok (UScalar.cast .Usize id)
      (UScalar.cast .Usize state.lit_base) (by rw [cast_usize, cast_usize, address]; omega)
    refine ⟨offset, ?_, ?_⟩
    · rw [cast_usize, cast_usize, address] at value
      omega
    · simp only [FnLift.lit, lift, bind_ok, outside, ite_false, subtract]
  obtain ⟨first, firstIndex, before⟩ := localLookup state input id literal prefixSize
  obtain ⟨second, secondIndex, beyond⟩ := localLookup extendedState extendedInput extendedId
    (by omega) extendedPrefixSize
  have sameOffset : second = first := UScalar.eq_of_val_eq (secondIndex.trans firstIndex.symm)
  rw [beyond, before, sameOffset, samePool]

/-- When a boxed literal is allocated in each run, the emitted constant
uses the rebase relation checked by the production stitcher. -/
theorem fresh_literal_rebased {state shifted after shiftedAfter : FnLift}
    {node : ssa.LitNode} {id shiftedId dst : U32} {delta : U32}
    (samePool : shifted.new_lits = state.new_lits)
    (shift : shifted.lit_base.val = state.lit_base.val + delta.val)
    (run : FnLift.push_lit state node = ok (id, after))
    (shiftedRun : FnLift.push_lit shifted node = ok (shiftedId, shiftedAfter)) :
    shiftedAfter.new_lits = after.new_lits ∧
    RebasedInstr state.lit_base delta
      (.ConstLiteral dst id) (.ConstLiteral dst shiftedId) := by
  obtain ⟨pools, indices⟩ := push_literal_rebased samePool shift run shiftedRun
  have above : state.lit_base.val ≤ id.val := by
    obtain ⟨_, _, relation⟩ := push_literal_shape run
    omega
  exact ⟨pools, shiftedId, rfl, by simp [Nat.not_lt.mpr above, indices]⟩

/-- The real boxed float read allocates one fresh leaf and then emits its
literal reference. This also records the actual register ID allocated by
the production constant emitter. -/
theorem read_boxed_float {state after : FnLift} {input : LiftInput} {atIndex : Usize}
    {bits : U64} {value : ssa.ValId}
    (read : FnLift.read state input (.FloatBits bits) atIndex = ok (.Ok value, after)) :
    ∃ (id : U32) (withLiteral allocated : FnLift),
      FnLift.push_lit state (.FloatBits bits) = ok (id, withLiteral) ∧
      FnLift.new_val withLiteral .Term = ok (value, allocated) ∧
      FnLift.emit allocated (.ConstLiteral value id) = ok after := by
  simp only [FnLift.read, FnLift.rid, bind_ok, FnLift.emit_constant] at read
  obtain ⟨⟨id, withLiteral⟩, pushed, read⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨⟨result, returned⟩, emitted, doneRead⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨sameValue, rfl⟩ := Prod.mk.inj (Result.ok_injective doneRead)
  obtain rfl := core.result.Result.Ok.inj sameValue
  obtain ⟨⟨dst, allocated⟩, assigned, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
  simp only [ssa.lift.constant_instr, bind_ok] at emitted
  obtain ⟨last, instruction, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective emitted)
  exact ⟨id, withLiteral, allocated, pushed, assigned, instruction⟩

/-- A literal-rebasing relation has at most one output for each instruction. -/
private theorem rebased_instruction_unique {base delta : U32}
    {source first second : ssa.SsaInstr}
    (firstRun : RebasedInstr base delta source first)
    (secondRun : RebasedInstr base delta source second) :
    first = second := by
  cases source <;> try exact firstRun.trans secondRun.symm
  case ConstLiteral dst lit =>
    obtain ⟨a, rfl, firstVal⟩ := firstRun
    obtain ⟨b, rfl, secondVal⟩ := secondRun
    exact congrArg (ssa.SsaInstr.ConstLiteral dst) (UScalar.eq_of_val_eq (firstVal.trans secondVal.symm))

private theorem rebased_block_unique {base delta : U32} {source first second : ssa.SsaBlock}
    (firstRun : RebasedBlock base delta source first)
    (secondRun : RebasedBlock base delta source second) :
    first = second := by
  have same : first.instrs = second.instrs := by
    apply (alloc.vec.Vec.eq_iff _ _).mpr
    apply List.ext_getElem?
    intro i
    cases atSource : source.instrs.val[i]? with
    | none =>
      simp at atSource
      rw [List.getElem?_eq_none (by rw [firstRun.2.1]; exact atSource),
        List.getElem?_eq_none (by rw [secondRun.2.1]; exact atSource)]
    | some instruction =>
      obtain ⟨first, atFirst, firstRun⟩ := firstRun.2.2 i instruction atSource
      obtain ⟨second, atSecond, secondRun⟩ := secondRun.2.2 i instruction atSource
      rw [atFirst, atSecond, rebased_instruction_unique firstRun secondRun]
  rw [firstRun.1, secondRun.1, same]

/-- The compiler's stitch result is determined by a pointwise relation on
the emitted blocks. In a paired lift proof it suffices to establish that
relation, without comparing two record trees or rerunning the stitcher. -/
theorem rebase_identifies_function {base delta : U32} {source shifted stitched : ssa.SsaFunction}
    (runtimeRebase : ssa.program.rebase_literals source base delta = ok stitched)
    (sameShape : shifted = { source with blocks := shifted.blocks })
    (sameCount : shifted.blocks.val.length = source.blocks.val.length)
    (rows : ∀ (i : Nat) b, source.blocks.val[i]? = some b →
      ∃ row, shifted.blocks.val[i]? = some row ∧ RebasedBlock base delta b row) :
    shifted = stitched := by
  obtain ⟨stitchShape, stitchCount, stitchRows⟩ := rebase_literals_spec runtimeRebase
  have same : shifted.blocks = stitched.blocks := by
    apply (alloc.vec.Vec.eq_iff _ _).mpr
    apply List.ext_getElem?
    intro i
    cases atSource : source.blocks.val[i]? with
    | none =>
      simp at atSource
      rw [List.getElem?_eq_none (by rw [sameCount]; exact atSource),
        List.getElem?_eq_none (by rw [stitchCount]; exact atSource)]
    | some original =>
      obtain ⟨one, oneAt, oneRun⟩ := rows i original atSource
      obtain ⟨two, twoAt, twoRun⟩ := stitchRows i original atSource
      rw [oneAt, twoAt, rebased_block_unique oneRun twoRun]
  rw [sameShape, stitchShape, same]

private theorem rebased_instruction_edge {base delta : U32} {before after : ssa.SsaInstr}
    (rebased : RebasedInstr base delta before after) :
    ssa.verify.instr_edge before = ssa.verify.instr_edge after := by
  cases before <;> simp only [RebasedInstr] at rebased
  all_goals first | rw [rebased] | obtain ⟨_, rfl, _⟩ := rebased; rfl

/-- Literal IDs never participate in a control transfer. The real verifier's
successor enumeration is therefore identical on both block bodies. -/
theorem rebased_block_successors {base delta : U32} {source shifted : ssa.SsaBlock}
    (rebased : RebasedBlock base delta source shifted) (initial : alloc.vec.Vec U32) :
    ssa.verify.block_succs source initial = ssa.verify.block_succs shifted initial := by
  have width : alloc.vec.Vec.len source.instrs = alloc.vec.Vec.len shifted.instrs :=
    UScalar.eq_of_val_eq rebased.2.1.symm
  have term : source.term = shifted.term := (congrArg ssa.SsaBlock.term rebased.1).symm
  have body :
      (fun (acc, i) => ssa.verify.block_succs_loop0.body source acc i) =
      (fun (acc, i) => ssa.verify.block_succs_loop0.body shifted acc i) := by
    funext cursor
    obtain ⟨acc, i⟩ := cursor
    unfold ssa.verify.block_succs_loop0.body
    dsimp only
    rw [← width, term]
    split
    · rename_i inside
      have bound : i.val < source.instrs.val.length := inside
      let instruction := source.instrs.val[i.val]
      have here : source.instrs.val[i.val]? = some instruction := List.getElem?_eq_getElem bound
      obtain ⟨moved, found, same⟩ := rebased.2.2 i.val instruction here
      have get (items : alloc.vec.Vec ssa.SsaInstr) (instruction : ssa.SsaInstr)
          (atIndex : items.val[i.val]? = some instruction) :
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) items i =
            ok instruction := by
        simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, atIndex]
      simp only [get _ _ here, get _ _ found, bind_ok, rebased_instruction_edge same]
    · rfl
  unfold ssa.verify.block_succs ssa.verify.block_succs_loop0
  rw [body]

open BeamcProofs.Opt.Extracted.LiftReachability (Successor Reachable)
open BeamcProofs.Opt.Extracted

/-- Rebase-related blocks give the same reachability graph to the actual
compactor. This isolates the remaining pairing proof to instruction rows. -/
theorem rebased_reachable {base delta : U32} {blocks shifted : alloc.vec.Vec ssa.SsaBlock}
    (width : shifted.val.length = blocks.val.length)
    (rows : ∀ (i : Nat) original, blocks.val[i]? = some original →
      ∃ updated, shifted.val[i]? = some updated ∧ RebasedBlock base delta original updated)
    (target : Nat) : Reachable blocks target ↔ Reachable shifted target := by
  have edges (source target : Nat) : Successor blocks source target ↔ Successor shifted source target := by
    constructor
    · rintro ⟨original, edges, id, present, run, member, val⟩
      obtain ⟨updated, updatedAt, aligned⟩ := rows source original present
      exact ⟨updated, edges, id, updatedAt, rebased_block_successors aligned _ ▸ run, member, val⟩
    · rintro ⟨updated, edges, id, present, run, member, val⟩
      have bound : source < blocks.val.length := width ▸ (List.getElem?_eq_some_iff.mp present).1
      let original := blocks.val[source]
      have atSource : blocks.val[source]? = some original := List.getElem?_eq_getElem bound
      obtain ⟨other, found, aligned⟩ := rows source original atSource
      obtain rfl := Option.some.inj (found.symm.trans present)
      exact ⟨original, edges, id, atSource, (rebased_block_successors aligned _).symm ▸ run, member, val⟩
  constructor
  · intro ran
    induction ran with
    | entry => exact .entry
    | edge _ step ih => exact .edge ih ((edges _ _).mp step)
  · intro ran
    induction ran with
    | entry => exact .entry
    | edge _ step ih => exact .edge ih ((edges _ _).mpr step)

private theorem related_reachable_ranks {first second : List U32} (width : first.length = second.length)
    (marked : ∀ i, BeamcProofs.Ssa.marked first i ↔ BeamcProofs.Ssa.marked second i)
    (i : Nat) (bound : i ≤ first.length) :
    LiftNumbering.reachableRank first i = LiftNumbering.reachableRank second i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have inFirst : i < first.length := by omega
    have inSecond : i < second.length := width ▸ inFirst
    have sameMark := marked i
    simp only [BeamcProofs.Ssa.marked, BeamcProofs.Ssa.slot_of_lt inFirst,
      BeamcProofs.Ssa.slot_of_lt inSecond] at sameMark
    have sentinel : first[i] = ssa.verify.NONE ↔ second[i] = ssa.verify.NONE := not_iff_not.mp sameMark
    rw [LiftNumbering.rank_step _ _ inFirst, LiftNumbering.rank_step _ _ inSecond, ih (by omega)]
    by_cases absent : first[i] = ssa.verify.NONE
    · simp [absent, sentinel.mp absent]
    · have movedPresent : second[i] ≠ ssa.verify.NONE := sameMark.mp absent
      rw [ite_eq_right absent, ite_eq_right movedPresent]

/-- Both real compactions of rebase-related functions retain the same
number of blocks, with each source row at the same dense ID. -/
theorem relocated_compacted_positions {base delta : U32}
    {original moved final movedFinal : alloc.vec.Vec ssa.SsaBlock}
    (small : original.val.length < ssa.verify.NONE.val)
    (width : moved.val.length = original.val.length)
    (rows : ∀ (i : Nat) b, original.val[i]? = some b →
      ∃ movedBlock, moved.val[i]? = some movedBlock ∧ RebasedBlock base delta b movedBlock)
    (compact : ssa.verify.compact_and_mark_loops_core original = ok (.Ok final))
    (compactMoved : ssa.verify.compact_and_mark_loops_core moved = ok (.Ok movedFinal)) :
    final.val.length = movedFinal.val.length ∧
    ∀ i b, original.val[i]? = some b → Reachable original i →
      ∃ (dense : U32) (before after : ssa.SsaBlock),
        final.val[dense.val]? = some before ∧ movedFinal.val[dense.val]? = some after ∧
        before.id = dense ∧ after.id = dense := by
  obtain ⟨visit, _, total, visitWidth, finalWidth, _, reached, numbered, kept⟩ :=
    LiftLayout.compacted_retained_block small compact
  obtain ⟨movedVisit, _, movedTotal, movedVisitWidth, movedFinalWidth, _, movedReached,
    movedNumbered, movedKept⟩ := LiftLayout.compacted_retained_block (width.symm ▸ small) compactMoved
  have visitSize := visitWidth.trans (width.symm.trans movedVisitWidth.symm)
  have marks (i : Nat) : BeamcProofs.Ssa.marked visit.val i ↔ BeamcProofs.Ssa.marked movedVisit.val i :=
    (reached i).trans ((rebased_reachable width rows i).trans (movedReached i).symm)
  have rank (i : Nat) (inside : i ≤ visit.val.length) :=
    related_reachable_ranks visitSize marks i inside
  refine ⟨?_, ?_⟩
  · have one := (LiftNumbering.compact_ids_rank numbered).2.1
    have two := (LiftNumbering.compact_ids_rank movedNumbered).2.1
    simp only [BeamcProofs.Ssa.deref_val] at one two
    rw [finalWidth, movedFinalWidth, one, two, ← visitSize]
    exact rank _ (Nat.le_refl _)
  · intro i block atIndex live
    obtain ⟨movedBlock, movedAt, _⟩ := rows i block atIndex
    obtain ⟨dense, _, b, _, _, beforeRank, _, beforeAt, beforeId, _, _, _⟩ :=
      kept i block atIndex live
    obtain ⟨movedDense, _, a, _, _, afterRank, _, afterAt, afterId, _, _, _⟩ :=
      movedKept i movedBlock movedAt ((rebased_reachable width rows i).mp live)
    have inside := BeamcProofs.Ssa.marked_in_range ((reached i).mpr live)
    have same : movedDense = dense := UScalar.eq_of_val_eq
      (afterRank.trans ((rank _ (Nat.le_of_lt inside)).symm.trans beforeRank.symm))
    exact ⟨dense, b, a, beforeAt, same ▸ afterAt, beforeId, afterId.trans same⟩

/-- Before compaction, a lift in the extended literal pool has the same
register and compiler state, with only the base and constant references
shifted. The original base stays fixed for the entire function. -/
structure RelatedStates (base delta : U32) (source shifted : FnLift) : Prop where
  originalBase : source.lit_base = base
  shiftedBase : shifted.lit_base.val = base.val + delta.val
  fields : shifted = { source with lit_base := shifted.lit_base, blocks := shifted.blocks }
  blockCount : shifted.blocks.val.length = source.blocks.val.length
  blocks : ∀ (i : Nat) b, source.blocks.val[i]? = some b →
    ∃ revised, shifted.blocks.val[i]? = some revised ∧ RebasedBlock base delta b revised

private theorem emit_fields {state after : FnLift} {instruction : ssa.SsaInstr}
    (run : FnLift.emit state instruction = ok after) :
    after = { state with blocks := after.blocks } ∧
      match state.cur with
      | none => after.blocks = state.blocks
      | some current =>
        ∃ original instrs,
          state.blocks.val[current.val]? = some original ∧
          after.blocks.val = state.blocks.val.set current.val { original with instrs } ∧
          instrs.val = original.instrs.val ++ [instruction] := by
  cases active : state.cur with
  | none =>
    simp [FnLift.emit, active] at run
    subst after
    constructor
    · rw [← active]
    · rfl
  | some current =>
    simp only [FnLift.emit, active, lift, bind_ok] at run
    obtain ⟨⟨original, put⟩, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨instrs, appended, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, read, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ indexed
    have atIndex : state.blocks.val[current.val]? = some original := by
      rw [← cast_usize current, List.getElem?_eq_getElem inside, read]
    obtain rfl := (Result.ok_injective run).symm
    exact ⟨rfl, original, instrs, atIndex, by simp only [alloc.vec.Vec.set_val_eq, cast_usize],
      push_ok _ _ _ appended⟩

private theorem related_block_append {base delta : U32} {source shifted : ssa.SsaBlock}
    {before after : ssa.SsaInstr} {body extendedBody : alloc.vec.Vec ssa.SsaInstr}
    (aligned : RebasedBlock base delta source shifted)
    (alignedInstr : RebasedInstr base delta before after)
    (appended : body.val = source.instrs.val ++ [before])
    (appendedShifted : extendedBody.val = shifted.instrs.val ++ [after]) :
    RebasedBlock base delta { source with instrs := body } { shifted with instrs := extendedBody } := by
  obtain ⟨shape, width, rows⟩ := aligned
  refine ⟨congrArg (fun (b : ssa.SsaBlock) => { b with instrs := extendedBody }) shape,
    by simp [appended, appendedShifted, width], ?_⟩
  intro i instruction read
  change body.val[i]? = some instruction at read
  rw [appended] at read
  by_cases beforeEnd : i < source.instrs.val.length
  · rw [List.getElem?_append_left beforeEnd] at read
    obtain ⟨moved, found, same⟩ := rows i instruction read
    exact ⟨moved, by
      change extendedBody.val[i]? = some moved
      rw [appendedShifted, List.getElem?_append_left (width.symm ▸ beforeEnd)]
      exact found, same⟩
  · have atEnd : i = source.instrs.val.length := by
      have inside := (List.getElem?_eq_some_iff.mp read).1
      simp only [List.length_append, List.length_singleton] at inside
      omega
    subst i
    simp at read
    subst instruction
    exact ⟨after, by change extendedBody.val[source.instrs.val.length]? = some after
                     rw [appendedShifted, ← width]
                     simp, alignedInstr⟩

/-- Emission preserves the per-block relocation relation for every
instruction, including the ordinary instructions that pass through
unchanged and the newly rebased literal case. -/
theorem emit_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {instruction moved : ssa.SsaInstr}
    (related : RelatedStates base delta source shifted)
    (aligned : RebasedInstr base delta instruction moved)
    (run : FnLift.emit source instruction = ok after)
    (shiftedRun : FnLift.emit shifted moved = ok shiftedAfter) :
    RelatedStates base delta after shiftedAfter := by
  obtain ⟨sourceShape, emitted⟩ := emit_fields run
  obtain ⟨shiftedShape, movedEmitted⟩ := emit_fields shiftedRun
  refine ⟨(congrArg FnLift.lit_base sourceShape).trans related.originalBase,
    (congrArg (fun s : FnLift => s.lit_base.val) shiftedShape).trans related.shiftedBase, ?_, ?_, ?_⟩
  · have fields := congrArg (fun s : FnLift => { s with blocks := shiftedAfter.blocks }) related.fields
    exact shiftedShape.trans (fields.trans (by rw [sourceShape, shiftedShape]))
  · have active := congrArg FnLift.cur related.fields
    change shifted.cur = source.cur at active
    rw [active] at movedEmitted
    cases current : source.cur with
    | none => rw [current] at emitted movedEmitted; rw [emitted, movedEmitted, related.blockCount]
    | some i =>
      rw [current] at emitted movedEmitted
      obtain ⟨_, _, _, rows, _⟩ := emitted
      obtain ⟨_, _, _, shiftedRows, _⟩ := movedEmitted
      simp [rows, shiftedRows, related.blockCount]
  · intro i block atIndex
    have active := congrArg FnLift.cur related.fields
    change shifted.cur = source.cur at active
    rw [active] at movedEmitted
    cases current : source.cur with
    | none =>
      rw [current] at emitted movedEmitted
      rw [emitted] at atIndex
      rw [movedEmitted]
      exact related.blocks i block atIndex
    | some currentId =>
      rw [current] at emitted movedEmitted
      obtain ⟨original, instrs, originalAt, rows, added⟩ := emitted
      obtain ⟨updated, updatedInstrs, updatedAt, shiftedRows, shiftedAdded⟩ := movedEmitted
      rw [rows] at atIndex
      rw [shiftedRows]
      by_cases atCurrent : i = currentId.val
      · subst i
        have beforeBound := (List.getElem?_eq_some_iff.mp originalAt).1
        have afterBound := (List.getElem?_eq_some_iff.mp updatedAt).1
        rw [List.getElem?_set_self beforeBound] at atIndex
        obtain rfl := Option.some.inj atIndex
        obtain ⟨other, otherAt, blockRel⟩ := related.blocks _ original originalAt
        obtain rfl := Option.some.inj (otherAt.symm.trans updatedAt)
        exact ⟨_, List.getElem?_set_self afterBound, related_block_append blockRel aligned added shiftedAdded⟩
      · rw [List.getElem?_set_ne (Ne.symm atCurrent)] at atIndex ⊢
        exact related.blocks i block atIndex

private theorem push_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {node : ssa.LitNode} {id shiftedId : U32}
    (state : RelatedStates base delta source shifted)
    (run : FnLift.push_lit source node = ok (id, after))
    (shiftedRun : FnLift.push_lit shifted node = ok (shiftedId, shiftedAfter)) :
    RelatedStates base delta after shiftedAfter ∧
      ∀ dst, RebasedInstr base delta (.ConstLiteral dst id) (.ConstLiteral dst shiftedId) := by
  have rawPool := congrArg FnLift.new_lits state.fields
  have poolEq : shifted.new_lits = source.new_lits := rawPool
  have shift : shifted.lit_base.val = source.lit_base.val + delta.val := by
    rw [state.originalBase, state.shiftedBase]
  obtain ⟨afterShape, _, _⟩ := push_literal_shape run
  obtain ⟨shiftedShape, _, _⟩ := push_literal_shape shiftedRun
  have pool := (fresh_literal_rebased (dst := 0#u32) poolEq shift run shiftedRun).1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (congrArg FnLift.lit_base afterShape).trans state.originalBase
  · exact (congrArg (fun s : FnLift => s.lit_base.val) shiftedShape).trans state.shiftedBase
  · have fields := congrArg (fun s : FnLift => { s with new_lits := after.new_lits }) state.fields
    exact shiftedShape.trans (by rw [pool]; exact fields.trans (by rw [afterShape, shiftedShape]))
  · have one := congrArg FnLift.blocks afterShape
    have two := congrArg FnLift.blocks shiftedShape
    rw [one, two]
    exact state.blockCount
  · intro i block atIndex
    have one := congrArg FnLift.blocks afterShape
    have two := congrArg FnLift.blocks shiftedShape
    rw [one] at atIndex
    rw [two]
    exact state.blocks i block atIndex
  · intro dst
    rw [← state.originalBase]
    exact (fresh_literal_rebased poolEq shift run shiftedRun).2

private theorem new_value_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {ty : ssa.ValType} {id shiftedId : ssa.ValId}
    (state : RelatedStates base delta source shifted)
    (run : FnLift.new_val source ty = ok (id, after))
    (shiftedRun : FnLift.new_val shifted ty = ok (shiftedId, shiftedAfter)) :
    shiftedId = id ∧ RelatedStates base delta after shiftedAfter := by
  have rawTypes := congrArg FnLift.val_types state.fields
  have sameTypes : shifted.val_types = source.val_types := rawTypes
  unfold FnLift.new_val at run shiftedRun
  rw [sameTypes] at shiftedRun
  obtain ⟨types, appended, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [appended, bind_ok] at shiftedRun
  dsimp only at shiftedRun
  obtain ⟨number, counted, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [counted, bind_ok] at shiftedRun
  simp only [lift, bind_ok] at run shiftedRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective shiftedRun)
  exact ⟨rfl, state.originalBase, state.shiftedBase,
    congrArg (fun s : FnLift => { s with val_types := types }) state.fields,
    state.blockCount, state.blocks⟩

private def constantInstruction (dst : ssa.ValId) : ssa.lift.TermConstant → ssa.SsaInstr
  | .Small value => .ConstSmall dst value
  | .Atom id => .ConstAtom dst id
  | .Nil => .ConstNil dst
  | .Literal id => .ConstLiteral dst id

private theorem emit_constant_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {constant relocated : ssa.lift.TermConstant} {id shiftedId : ssa.ValId}
    (state : RelatedStates base delta source shifted)
    (constants : ∀ dst, RebasedInstr base delta (constantInstruction dst constant) (constantInstruction dst relocated))
    (run : FnLift.emit_constant source constant = ok (id, after))
    (shiftedRun : FnLift.emit_constant shifted relocated = ok (shiftedId, shiftedAfter)) :
    shiftedId = id ∧ RelatedStates base delta after shiftedAfter := by
  have make (dst : ssa.ValId) (c : ssa.lift.TermConstant) :
      ssa.lift.constant_instr dst c = ok (constantInstruction dst c) := by cases c <;> rfl
  simp only [FnLift.emit_constant, make, bind_ok] at run shiftedRun
  obtain ⟨⟨value, allocated⟩, assigned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨movedValue, movedAllocated⟩, movedAssigned, shiftedRun⟩ :=
    (bind_eq_ok _ _ _).mp shiftedRun
  obtain ⟨output, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨movedOutput, movedEmitted, shiftedRun⟩ := (bind_eq_ok _ _ _).mp shiftedRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective shiftedRun)
  obtain ⟨rfl, ready⟩ := new_value_relocated state assigned movedAssigned
  exact ⟨rfl, emit_relocated ready (constants _) emitted movedEmitted⟩

private theorem small_constant_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {value : I64} {id shiftedId : ssa.ValId}
    (state : RelatedStates base delta source shifted)
    (run : FnLift.const_small source value = ok (id, after))
    (shiftedRun : FnLift.const_small shifted value = ok (shiftedId, shiftedAfter)) :
    shiftedId = id ∧ RelatedStates base delta after shiftedAfter := by
  unfold FnLift.const_small at run shiftedRun
  obtain ⟨fits, check, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [check, bind_ok] at shiftedRun
  cases fits
  · simp only [Bool.false_eq_true, ite_false] at run shiftedRun
    obtain ⟨node, madeNode, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [madeNode, bind_ok] at shiftedRun
    obtain ⟨⟨literal, pushed⟩, allocated, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨movedLiteral, movedPushed⟩, movedAllocated, shiftedRun⟩ :=
      (bind_eq_ok _ _ _).mp shiftedRun
    obtain ⟨ready, constants⟩ := push_relocated state allocated movedAllocated
    exact emit_constant_relocated (constant := .Literal literal) (relocated := .Literal movedLiteral)
      ready constants run shiftedRun
  · exact emit_constant_relocated (constant := .Small value) (relocated := .Small value)
      state (fun _ => rfl) run shiftedRun

/-- A boxed integer read keeps its SSA destination and relocates the
constant whether the integer fits inline or needs a new arena node. -/
theorem read_integer_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput} {index : Usize} {integer : I64} {id shiftedId : ssa.ValId}
    (state : RelatedStates base delta source shifted)
    (read : FnLift.read source input (.LiteralInt integer) index = ok (.Ok id, after))
    (shiftedRead : FnLift.read shifted shiftedInput (.LiteralInt integer) index = ok (.Ok shiftedId, shiftedAfter)) :
    shiftedId = id ∧ RelatedStates base delta after shiftedAfter := by
  simp only [FnLift.read, FnLift.rid, bind_ok] at read shiftedRead
  obtain ⟨⟨_, _⟩, before, read⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨⟨_, _⟩, beyond, shiftedRead⟩ := (bind_eq_ok _ _ _).mp shiftedRead
  have preserved := small_constant_relocated state before beyond
  simp at read shiftedRead
  obtain ⟨rfl, rfl⟩ := read
  obtain ⟨rfl, rfl⟩ := shiftedRead
  exact preserved

/-- Prepared literal references stay below the relocation boundary and
use the original arena ID on both sides. -/
theorem prepared_literal_read_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput} {i root : U32} {index : Usize} {id shiftedId : ssa.ValId}
    (state : RelatedStates base delta source shifted)
    (sourceRoot : FnLift.lit_root source input i = ok root)
    (shiftedRoot : FnLift.lit_root shifted shiftedInput i = ok root)
    (prepared : root.val < base.val)
    (read : FnLift.read source input (.LiteralRef i) index = ok (.Ok id, after))
    (shiftedRead : FnLift.read shifted shiftedInput (.LiteralRef i) index = ok (.Ok shiftedId, shiftedAfter)) :
    shiftedId = id ∧ RelatedStates base delta after shiftedAfter := by
  simp only [FnLift.read, FnLift.rid, sourceRoot, shiftedRoot, bind_ok] at read shiftedRead
  obtain ⟨⟨_, _⟩, before, read⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨⟨_, _⟩, beyond, shiftedRead⟩ := (bind_eq_ok _ _ _).mp shiftedRead
  have constants (dst : ssa.ValId) :
      RebasedInstr base delta (constantInstruction dst (.Literal root)) (constantInstruction dst (.Literal root)) :=
    ⟨root, rfl, by simp [prepared]⟩
  obtain ⟨equal, related⟩ := emit_constant_relocated state constants before beyond
  simp at read shiftedRead
  obtain ⟨rfl, rfl⟩ := read
  obtain ⟨rfl, rfl⟩ := shiftedRead
  exact ⟨equal, related⟩

/-- Both real boxed reads return the same SSA value. The new float leaf
agrees in the local pools and the emitted literal ID shifts by the base
difference. The state relation remains available to the next instruction. -/
theorem read_boxed_float_relocated {base delta : U32}
    {source shifted after shiftedAfter : FnLift} {input shiftedInput : LiftInput} {index : Usize}
    {bits : U64} {id shiftedId : ssa.ValId}
    (state : RelatedStates base delta source shifted)
    (read : FnLift.read source input (.FloatBits bits) index = ok (.Ok id, after))
    (shiftedRead : FnLift.read shifted shiftedInput (.FloatBits bits) index = ok (.Ok shiftedId, shiftedAfter)) :
    shiftedId = id ∧ RelatedStates base delta after shiftedAfter := by
  obtain ⟨_, _, _, allocated, value, emitted⟩ := read_boxed_float read
  obtain ⟨_, _, _, shiftedAllocated, shiftedValue, shiftedEmitted⟩ := read_boxed_float shiftedRead
  obtain ⟨withLits, constants⟩ := push_relocated state allocated shiftedAllocated
  obtain ⟨rfl, withValues⟩ := new_value_relocated withLits value shiftedValue
  exact ⟨rfl, emit_relocated withValues (constants _) emitted shiftedEmitted⟩

private theorem related_register_slot {base delta : U32} {source shifted : FnLift}
    (state : RelatedStates base delta source shifted) (operand : beam.BeamArg) :
    FnLift.rid source operand = FnLift.rid shifted operand := by
  have layout := congrArg FnLift.lay state.fields
  change shifted.lay = source.lay at layout
  cases operand <;> simp [FnLift.rid, layout]

/-- Writing a register changes the same binding in both production lift
states and preserves the instruction relocation relation. -/
theorem write_register_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput} {operand : beam.BeamArg} {value : ssa.ValId} {index : Usize}
    (state : RelatedStates base delta source shifted)
    (write : FnLift.write source input operand value index = ok (.Ok (), after))
    (shiftedWrite : FnLift.write shifted shiftedInput operand value index = ok (.Ok (), shiftedAfter)) :
    RelatedStates base delta after shiftedAfter := by
  have slots := related_register_slot state operand
  have regs := congrArg FnLift.regs state.fields
  change shifted.regs = source.regs at regs
  unfold FnLift.write at write shiftedWrite
  rw [← slots] at shiftedWrite
  obtain ⟨address, read, write⟩ := (bind_eq_ok _ _ _).mp write
  rw [read, bind_ok] at shiftedWrite
  cases address with
  | none =>
    simp only at write
    obtain ⟨_, _, failed⟩ := (bind_eq_ok _ _ _).mp write
    cases (Result.ok_injective failed)
  | some slot =>
    simp only [lift, bind_ok, regs] at write shiftedWrite
    obtain ⟨updated, writeRun, finished⟩ := (bind_eq_ok _ _ _).mp write
    change Std.bind (ssa.lift.write_register source.regs.slice slot value) _ = _ at shiftedWrite
    rw [writeRun, bind_ok] at shiftedWrite
    obtain rfl := (Prod.mk.inj (Result.ok_injective finished)).2
    obtain rfl := (Prod.mk.inj (Result.ok_injective shiftedWrite)).2
    exact ⟨state.originalBase, state.shiftedBase,
      congrArg (fun s : FnLift => { s with regs := (alloc.vec.Vec.deref_mut source.regs).2 updated })
        state.fields, state.blockCount, state.blocks⟩

/-- Success of both reads of a register yields the same SSA ID, including
when the physical operand uses a Y-bank offset or an F-register slot. -/
theorem read_register_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput} {operand : beam.BeamArg} {index : Usize}
    {slot : U32} {id shiftedId : ssa.ValId}
    (state : RelatedStates base delta source shifted)
    (slotRead : FnLift.rid source operand = ok (some slot))
    (read : FnLift.read source input operand index = ok (.Ok id, after))
    (shiftedRead : FnLift.read shifted shiftedInput operand index = ok (.Ok shiftedId, shiftedAfter)) :
    shiftedId = id ∧ RelatedStates base delta after shiftedAfter := by
  have slots := related_register_slot state operand
  have regs := congrArg FnLift.regs state.fields
  change shifted.regs = source.regs at regs
  simp only [FnLift.read, slotRead, bind_ok] at read
  simp only [FnLift.read, ← slots, slotRead, bind_ok] at shiftedRead
  obtain ⟨result, old, read⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨moved, new, shiftedRead⟩ := (bind_eq_ok _ _ _).mp shiftedRead
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective shiftedRead)
  unfold FnLift.reg_val at old new
  rw [regs] at new
  dsimp only at new
  obtain ⟨chosen, bound, old⟩ := (bind_eq_ok _ _ _).mp old
  rw [bound, bind_ok] at new
  cases chosen with
  | Ok actual =>
    simp [core.result.Result.map_err] at old new
    subst id shiftedId
    exact ⟨rfl, state⟩
  | Err error =>
    simp only [core.result.Result.map_err] at old
    obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp old
    cases Result.ok_injective impossible

end BeamcProofs.Sim.BeamToSsa.LiftLiteral
