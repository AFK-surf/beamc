import BeamcCore.Lift.Funs
import BeamcProofs.Ssa.VerifyCommon
import BeamcProofs.Opt.Extracted.RebaseLiterals
import BeamcProofs.Opt.Extracted.LiftReachability
import BeamcProofs.Opt.Extracted.LiftLayout
import BeamcProofs.Opt.Extracted.LiftControl
import BeamcProofs.Opt.Extracted.LiftEmission
import BeamcProofs.Opt.Extracted.EscapeDefinitions
import BeamcProofs.Opt.Extracted.MergeBlocks
import BeamcProofs.Sim.BeamToSsa.LiftFunction
import BeamcProofs.Sim.BeamToSsa.LiftCfgSim
import BeamcProofs.Sim.BeamToSsa.LiftFrame
import BeamcProofs.Sim.BeamToSsa.LiftGuard
import BeamcProofs.ScalarEval

namespace BeamcProofs.Sim.BeamToSsa.LiftLiteral

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok cast_usize push_ok)
open BeamcProofs.Opt.Extracted.RebaseLiterals (RebasedInstr RebasedBlock rebase_literals_spec)
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)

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

theorem edge_remap_rows {ids : alloc.vec.Vec U32}
    {source output : alloc.vec.Vec ssa.SsaInstr}
    (run : ssa.verify.compact_and_mark_loops_core_loop1_loop0 ids source 0#usize = ok output) :
    output.val.length = source.val.length ∧
    ∀ (i : Nat) instruction, source.val[i]? = some instruction →
      ∃ updated, output.val[i]? = some updated ∧
        ssa.verify.set_instr_edge instruction (alloc.vec.Vec.deref ids) = ok updated := by
  open RebaseLiterals in
  let rel := fun before after => ssa.verify.set_instr_edge before (alloc.vec.Vec.deref ids) = ok after
  unfold ssa.verify.compact_and_mark_loops_core_loop1_loop0 at run
  suffices complete : PrefixRel rel source.val output.val source.val.length by
    exact ⟨complete.2.1, fun i instr read =>
      complete.2.2.2 i (List.getElem?_eq_some_iff.mp read).1 instr read⟩
  refine loop_success _ (fun (items, i) => PrefixRel rel source.val items.val i.val)
    (fun result => PrefixRel rel source.val result.val source.val.length) ?_ ?_ _ _
    (prefix_start _ _) run
  · rintro ⟨items, i⟩ result inv step
    simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨current, put⟩, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, atCursor, rfl⟩ := vidx_mut_ok _ _ _ _ read
      obtain ⟨updated, mapping, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
      have same : (items.set i updated, i') = result := by simpa using step
      subst result
      have readSome : items.val[i.val]? = some current := by
        simp [List.getElem?_eq_getElem inside, atCursor]
      simpa only [alloc.vec.Vec.set_val_eq, BeamcProofs.Ssa.add1_ok _ _ advance] using
        prefix_set (rel := rel) inv inside readSome mapping
    · simp at step
  · rintro ⟨items, i⟩ result inv step
    simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i pastEnd
      have past : items.val.length ≤ i.val := by simpa using pastEnd
      have doneAt : i.val = source.val.length := by
        have := inv.1
        have := inv.2.1
        omega
      have same : items = result := by simpa using step
      subst result
      exact doneAt ▸ inv

private theorem remap_rebased_instruction {base delta : U32} {ids : Slice U32}
    {source moved result movedResult : ssa.SsaInstr}
    (related : RebasedInstr base delta source moved)
    (run : ssa.verify.set_instr_edge source ids = ok result)
    (movedRun : ssa.verify.set_instr_edge moved ids = ok movedResult) :
    RebasedInstr base delta result movedResult := by
  cases source <;> simp only [RebasedInstr] at related
  all_goals try
    subst moved
    have equal := Result.ok_injective (movedRun.symm.trans run)
    subst movedResult
    cases result <;> try rfl
    simp only [ssa.verify.set_instr_edge, lift, bind_ok] at run
    first
    | solve | simp [bind_eq_ok] at run
    | split at run <;> simp [bind_eq_ok] at run
  case ConstLiteral dst id =>
    obtain ⟨newId, rfl, address⟩ := related
    simp only [ssa.verify.set_instr_edge, Result.ok.injEq] at run movedRun
    subst result movedResult
    exact ⟨newId, rfl, address⟩

private theorem remap_rebased_block {base delta dense : U32} {ids : alloc.vec.Vec U32}
    {source moved result movedResult : ssa.SsaBlock}
    (related : RebasedBlock base delta source moved)
    (run : LiftLayout.RemappedBlock ids dense source result)
    (movedRun : LiftLayout.RemappedBlock ids dense moved movedResult) :
    RebasedBlock base delta result movedResult := by
  obtain ⟨shape, width, rows⟩ := related
  obtain ⟨id, params, instrs, term⟩ := run
  obtain ⟨movedId, movedParams, movedInstrs, movedTerm⟩ := movedRun
  obtain ⟨size, entries⟩ := edge_remap_rows instrs
  obtain ⟨movedSize, movedEntries⟩ := edge_remap_rows movedInstrs
  have termEq : movedResult.term = result.term := by
    rw [shape] at movedTerm
    exact Result.ok_injective (movedTerm.symm.trans term)
  refine ⟨?_, movedSize.trans (width.trans size.symm), ?_⟩
  · have shapeId : movedResult.id = result.id := movedId.trans id.symm
    have shapeParams : movedResult.params = result.params := by rw [movedParams, shape, params]
    cases result
    cases movedResult
    simpa only [ssa.SsaBlock.mk.injEq, and_true, true_and] using And.intro shapeId
      (And.intro shapeParams termEq)
  · intro i instruction found
    have inside := (List.getElem?_eq_some_iff.mp found).1
    have sourceInside : i < source.instrs.val.length := size ▸ inside
    obtain ⟨updated, read, remapped⟩ := entries i source.instrs.val[i] (List.getElem?_eq_getElem sourceInside)
    have equal : updated = instruction := Option.some.inj (read.symm.trans found)
    subst updated
    obtain ⟨movedInstruction, movedRead, relocated⟩ := rows i source.instrs.val[i]
      (List.getElem?_eq_getElem sourceInside)
    obtain ⟨updated, found, newRemap⟩ := movedEntries i movedInstruction movedRead
    exact ⟨updated, found, remap_rebased_instruction relocated remapped newRemap⟩

private theorem equal_numbering {first second ids movedIds : alloc.vec.Vec U32}
    {count movedCount : U32} (width : first.val.length = second.val.length)
    (marks : ∀ i, BeamcProofs.Ssa.marked first.val i ↔ BeamcProofs.Ssa.marked second.val i)
    (number : ssa.verify.compact_ids (alloc.vec.Vec.deref first) = ok (ids, count))
    (numberMoved : ssa.verify.compact_ids (alloc.vec.Vec.deref second) = ok (movedIds, movedCount)) :
    ids = movedIds := by
  have ⟨size, _, atId⟩ := LiftNumbering.compact_ids_rank number
  have ⟨movedSize, _, atMovedId⟩ := LiftNumbering.compact_ids_rank numberMoved
  simp only [BeamcProofs.Ssa.deref_val] at size atId movedSize atMovedId
  apply (alloc.vec.Vec.eq_iff _ _).mpr
  apply List.ext_getElem
  · exact size.trans (width.trans movedSize.symm)
  · intro i inside movedInside
    have left : i < first.val.length := size ▸ inside
    have right : i < second.val.length := width ▸ left
    have atLeft := atId i left
    have atRight := atMovedId i right
    simp only [List.getElem?_eq_getElem inside, List.getElem?_eq_getElem movedInside,
      Option.map_some, Option.some.injEq] at atLeft atRight
    have sameMark := marks i
    simp only [BeamcProofs.Ssa.marked, BeamcProofs.Ssa.slot_of_lt left,
      BeamcProofs.Ssa.slot_of_lt right] at sameMark
    apply UScalar.eq_of_val_eq
    rw [atLeft, atRight]
    simp only [LiftNumbering.compactId, List.getElem?_eq_getElem left,
      List.getElem?_eq_getElem right, Option.some.injEq]
    by_cases absent : first.val[i] = ssa.verify.NONE
    · have absentMoved : second.val[i] = ssa.verify.NONE := not_iff_not.mp sameMark |>.mp absent
      simp [absent, absentMoved]
    · simp [absent, sameMark.mp absent, related_reachable_ranks width marks i (Nat.le_of_lt left)]

private theorem equal_header_flags {base delta : U32} {source moved : alloc.vec.Vec ssa.SsaBlock}
    {first second : alloc.vec.Vec Bool}
    (width : source.val.length = moved.val.length)
    (rows : ∀ (i : Nat) b, source.val[i]? = some b →
      ∃ updated, moved.val[i]? = some updated ∧ RebasedBlock base delta b updated)
    (headers : LiftCompaction.HeaderDecisions source first)
    (movedHeaders : LiftCompaction.HeaderDecisions moved second) : first = second := by
  obtain ⟨cache, colors, flags, stack, cached, colorValues, flagValues, stackValues, scan⟩ := headers
  obtain ⟨movedCache, movedColors, movedFlags, movedStack, movedCached, movedColorValues,
    movedFlagValues, movedStackValues, movedScan⟩ := movedHeaders
  have sameColors := (alloc.vec.Vec.eq_iff _ _).mpr (colorValues.trans (width ▸ movedColorValues.symm))
  have sameFlags := (alloc.vec.Vec.eq_iff _ _).mpr (flagValues.trans (width ▸ movedFlagValues.symm))
  have sameStack := (alloc.vec.Vec.eq_iff _ _).mpr (stackValues.trans movedStackValues.symm)
  have sameCache : cache = movedCache := by
    apply (alloc.vec.Vec.eq_iff _ _).mpr
    apply List.ext_getElem
    · exact cached.1.trans (width.trans movedCached.1.symm)
    · intro i inside movedInside
      have inSource : i < source.val.length := cached.1 ▸ inside
      have inMoved : i < moved.val.length := width ▸ inSource
      obtain ⟨movedBlock, found, related⟩ := rows i source.val[i] (List.getElem?_eq_getElem inSource)
      obtain ⟨edges, atCache, succ⟩ := cached.2.2 i inSource _ (List.getElem?_eq_getElem inSource)
      obtain ⟨movedEdges, atMovedCache, movedSucc⟩ := movedCached.2.2 i inMoved _ found
      rw [rebased_block_successors related] at succ
      rw [← Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans atCache),
        ← Option.some.inj ((List.getElem?_eq_getElem movedInside).symm.trans atMovedCache)] at *
      exact Result.ok_injective (succ.symm.trans movedSucc)
  rw [sameColors, sameFlags, sameStack, sameCache] at scan
  exact Result.ok_injective (scan.symm.trans movedScan)

private def needsHeaderCheck (flag : Bool) (instrs : List ssa.SsaInstr) : Bool :=
  match flag, instrs with
  | true, .RedsCheck _ :: _ => false
  | true, _ => true
  | false, _ => false

private theorem header_check_shape (flag : Bool) (instrs : List ssa.SsaInstr) :
    LiftCompaction.headerInstructions flag instrs =
      (if needsHeaderCheck flag instrs then [.RedsCheck 1#u32] else []) ++ instrs := by
  cases flag
  · rfl
  · cases instrs with
    | nil => rfl
    | cons instruction rest => cases instruction <;> rfl

private theorem equal_header_check {base delta : U32} {source moved : ssa.SsaBlock}
    (related : RebasedBlock base delta source moved) (flag : Bool) :
    needsHeaderCheck flag source.instrs.val = needsHeaderCheck flag moved.instrs.val := by
  cases flag
  · rfl
  · cases sourceBody : source.instrs.val with
    | nil =>
      have empty : moved.instrs.val = [] := by simpa [sourceBody] using related.2.1
      rw [empty]
    | cons head rest =>
      obtain ⟨actual, movedHead, same⟩ := related.2.2 0 head (by simp [sourceBody])
      cases movedBody : moved.instrs.val with
      | nil => simp [movedBody] at movedHead
      | cons movedHeadInstr movedRest =>
        have headEq : movedHeadInstr = actual := by simpa [movedBody] using movedHead
        rw [headEq]
        cases head <;> simp only [RebasedInstr] at same
        all_goals first | rw [same]; rfl | obtain ⟨_, headEq, _⟩ := same; rw [headEq]; rfl

private theorem header_rows_rebased {base delta : U32} {source moved final movedFinal : ssa.SsaBlock}
    (related : RebasedBlock base delta source moved) (flag : Bool)
    (shape : final = { source with instrs := final.instrs })
    (movedShape : movedFinal = { moved with instrs := movedFinal.instrs })
    (body : final.instrs.val = LiftCompaction.headerInstructions flag source.instrs.val)
    (movedBody : movedFinal.instrs.val = LiftCompaction.headerInstructions flag moved.instrs.val) :
    RebasedBlock base delta final movedFinal := by
  rw [header_check_shape] at body movedBody
  rw [← equal_header_check related flag] at movedBody
  refine ⟨?_, ?_, ?_⟩
  · have sourceFields := related.1
    calc
      movedFinal = { moved with instrs := movedFinal.instrs } := movedShape
      _ = { source with instrs := movedFinal.instrs } := by rw [sourceFields]
      _ = { final with instrs := movedFinal.instrs } := by rw [shape]
  · rw [body, movedBody, List.length_append, List.length_append, related.2.1]
  · intro i instruction found
    rw [body] at found
    rw [movedBody]
    split at found <;> rename_i check
    · simp only [ite_eq_left check]
      cases i with
      | zero =>
        have eq : instruction = .RedsCheck 1#u32 := by simpa using found.symm
        subst instruction
        exact ⟨_, rfl, rfl⟩
      | succ j => exact related.2.2 j instruction found
    · simp only [ite_eq_right check]
      exact related.2.2 i instruction found

private theorem rebase_discovery {base delta : U32}
    {original moved : alloc.vec.Vec ssa.SsaBlock}
    (width : moved.val.length = original.val.length)
    (rows : ∀ (i : Nat) (b : ssa.SsaBlock), original.val[i]? = some b →
      ∃ movedBlock, moved.val[i]? = some movedBlock ∧ RebasedBlock base delta b movedBlock)
    (n : Usize) (map order : alloc.vec.Vec U32) :
    ssa.verify.compact_and_mark_loops_core_loop0 original n map order 0#usize false =
      ssa.verify.compact_and_mark_loops_core_loop0 moved n map order 0#usize false := by
  have successors (index : Usize) :
      (do
        let row ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) original index
        ssa.verify.block_succs row (alloc.vec.Vec.new U32)) =
      (do
        let row ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) moved index
        ssa.verify.block_succs row (alloc.vec.Vec.new U32)) := by
    cases found : original.val[index.val]? with
    | none =>
      have outside := List.getElem?_eq_none_iff.mp found
      have movedAbsent : moved.val[index.val]? = none := List.getElem?_eq_none (width.symm ▸ outside)
      simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, found, movedAbsent]
    | some row =>
      obtain ⟨movedRow, movedAt, related⟩ := rows _ _ found
      have get (items : alloc.vec.Vec ssa.SsaBlock) (item : ssa.SsaBlock)
          (found : items.val[index.val]? = some item) :
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) items index = ok item := by
        simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, found]
      simp only [get _ _ found, get _ _ movedAt, bind_ok]
      exact (bind_ok row _).trans (rebased_block_successors related _)
  have body : (fun (map, order, wi, bad) =>
      ssa.verify.compact_and_mark_loops_core_loop0.body original n map order wi bad) =
    (fun (map, order, wi, bad) =>
      ssa.verify.compact_and_mark_loops_core_loop0.body moved n map order wi bad) := by
    funext ⟨map, order, wi, bad⟩
    simp only [ssa.verify.compact_and_mark_loops_core_loop0.body]
    split
    · split
      · rfl
      · congr 1
        funext item
        simp only [lift, bind_ok]
        congr 1
        funext next
        split
        · rfl
        · have same := successors (UScalar.cast .Usize item)
          exact (Std.bind_assoc _ _ _).symm.trans
            ((congrArg (fun (result : Result (alloc.vec.Vec U32)) => do
              let edges ← result
              let (m, o, b) ← ssa.verify.compact_and_mark_loops_core_loop0_loop0 n map order bad edges 0#usize
              ok (ControlFlow.cont (β := alloc.vec.Vec U32 × Bool) (m, o, next, b))) same).trans
              (Std.bind_assoc _ _ _))
    · rfl
  unfold ssa.verify.compact_and_mark_loops_core_loop0
  rw [body]

private theorem compaction_phases {source output : alloc.vec.Vec ssa.SsaBlock}
    (run : ssa.verify.compact_and_mark_loops_core source = ok (.Ok output)) :
    ∃ (initial order visited ids : alloc.vec.Vec U32) (count : U32)
      (dense : alloc.vec.Vec ssa.SsaBlock) (flags : alloc.vec.Vec Bool),
      alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) (alloc.vec.Vec.len source)
        ssa.verify.NONE = ok initial ∧
      alloc.vec.Vec.push (alloc.vec.Vec.new U32) 0#u32 = ok order ∧
      ssa.verify.compact_and_mark_loops_core_loop0 source (alloc.vec.Vec.len source)
        (initial.set 0#usize 0#u32) order 0#usize false = ok (visited, false) ∧
      ssa.verify.compact_ids (alloc.vec.Vec.deref visited) = ok (ids, count) ∧
      LiftLayout.DenseLayout ids source dense source.val.length ∧
      LiftCompaction.HeaderDecisions dense flags ∧ LiftCompaction.BlocksMarked flags dense output := by
  simp only [ssa.verify.compact_and_mark_loops_core, lift, bind_ok] at run
  split at run
  · cases Result.ok_injective run
  · obtain ⟨map, resize, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, atZero, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ atZero
    obtain ⟨order, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨visited, bad⟩, discovery, run⟩ := (bind_eq_ok _ _ _).mp run
    cases bad with
    | true => simp at run
    | false =>
      obtain ⟨⟨ids, count⟩, number, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨dense, moved, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨colors, emptyColors, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨flags, emptyFlags, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨successors, readSuccessors, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨stack, startStack, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, _⟩, startAt, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ startAt
      obtain ⟨headers, scan, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨result, didMark, run⟩ := (bind_eq_ok _ _ _).mp run
      have same : result = output := by simpa using run
      subst result
      have colorSpec := alloc.vec.Vec.resize_spec core.clone.CloneU8 (alloc.vec.Vec.new U8)
        dense.len 0#u8 rfl
      rw [emptyColors] at colorSpec
      have flagSpec := alloc.vec.Vec.resize_spec core.clone.CloneBool (alloc.vec.Vec.new Bool)
        dense.len false rfl
      rw [emptyFlags] at flagSpec
      have colorValues : colors.val = List.replicate dense.val.length 0#u8 := by
        simpa [List.resize, alloc.vec.Vec.len] using (WP.spec_ok colors).mp colorSpec
      have flagValues : flags.val = List.replicate dense.val.length false := by
        simpa [List.resize, alloc.vec.Vec.len] using (WP.spec_ok flags).mp flagSpec
      have headersFound : LiftCompaction.HeaderDecisions dense headers :=
        ⟨successors, colors.set 0#usize 1#u8, flags, stack, LiftCompaction.successor_cache_spec readSuccessors,
          by rw [alloc.vec.Vec.set_val_eq, colorValues]; rfl, flagValues, push_ok _ _ _ startStack, scan⟩
      exact ⟨map, order, visited, ids, count, dense, headers, resize, pushed, discovery, number,
        LiftLayout.remap_blocks rfl moved, headersFound, LiftCompaction.mark_all_headers_spec didMark⟩

/-- Follow the real discovery and numbering tables through the successful
compaction. The retention conclusion needs a mark at the requested row,
independently of the length of the entire source table. -/
theorem compacted_discovered_rows {source output : alloc.vec.Vec ssa.SsaBlock}
    (run : ssa.verify.compact_and_mark_loops_core source = ok (.Ok output)) :
    ∃ (initial queue visited ids : alloc.vec.Vec U32) (count : U32),
      alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) source.len
        ssa.verify.NONE = ok initial ∧
      alloc.vec.Vec.push (alloc.vec.Vec.new U32) 0#u32 = ok queue ∧
      ssa.verify.compact_and_mark_loops_core_loop0 source source.len
        (initial.set 0#usize 0#u32) queue 0#usize false = ok (visited, false) ∧
      ssa.verify.compact_ids (alloc.vec.Vec.deref visited) = ok (ids, count) ∧
      ∀ i (original : ssa.SsaBlock), source.val[i]? = some original → BeamcProofs.Ssa.marked visited.val i →
        ∃ (id : U32) (moved final : ssa.SsaBlock) (header : Bool),
          ids.val[i]? = some id ∧ id.val = LiftNumbering.reachableRank visited.val i ∧
          LiftLayout.RemappedBlock ids id original moved ∧ output.val[id.val]? = some final ∧
          final.id = id ∧ final.params = original.params ∧ final.term = moved.term ∧
          final.instrs.val = LiftCompaction.headerInstructions header moved.instrs.val := by
  obtain ⟨initial, queue, visited, ids, count, dense, flags, resized, pushed, discovered,
    numbered, layout, _, marked⟩ := compaction_phases run
  refine ⟨initial, queue, visited, ids, count, resized, pushed, discovered, numbered, ?_⟩
  intro i original read retained
  have inside := BeamcProofs.Ssa.marked_in_range retained
  have nonSentinel : visited.val[i] ≠ ssa.verify.NONE := by
    simpa only [BeamcProofs.Ssa.marked, BeamcProofs.Ssa.slot_of_lt inside] using retained
  have inSlice : i < (alloc.vec.Vec.deref visited).val.length := by simpa only [BeamcProofs.Ssa.deref_val] using inside
  have markedSlice : (alloc.vec.Vec.deref visited).val[i] ≠ ssa.verify.NONE := by
    simpa only [BeamcProofs.Ssa.deref_val] using nonSentinel
  obtain ⟨assigned, rankBound⟩ := LiftNumbering.compact_ids_reachable numbered inSlice markedSlice
  have ranks := LiftNumbering.compact_ids_same_rank numbered i (by simpa only [BeamcProofs.Ssa.deref_val] using Nat.le_of_lt inside)
  rw [BeamcProofs.Ssa.deref_val] at assigned rankBound ranks
  cases idAt : ids.val[i]? with
  | none => simp [idAt] at assigned
  | some id =>
    have idRank : id.val = LiftNumbering.reachableRank visited.val i := by simpa [idAt] using assigned
    have live : id ≠ ssa.verify.NONE := by
      intro none
      have upper : count.val ≤ ssa.verify.NONE.val := by rw [BeamcProofs.Ssa.none_val]; scalar_tac
      rw [← idRank, none] at rankBound
      omega
    obtain ⟨moved, movedAt, remap⟩ := layout.2 i (List.getElem?_eq_some_iff.mp read).1 id original idAt live read
    rw [ranks, ← idRank] at movedAt
    obtain ⟨final, header, finalAt, _, shape, instructions⟩ := marked.2 _ _ movedAt
    exact ⟨id, moved, final, header, rfl, idRank, remap, finalAt,
      by rw [shape]; exact remap.1,
      by rw [shape]; exact remap.2.1, by rw [shape], instructions⟩

/-- Literal relocation commutes with the real compactor, including edge
renumbering, deletion of unreachable blocks and insertion of loop checks. -/
theorem relocated_compaction {base delta : U32}
    {original moved final movedFinal : alloc.vec.Vec ssa.SsaBlock}
    (width : moved.val.length = original.val.length)
    (rows : ∀ (i : Nat) b, original.val[i]? = some b →
      ∃ movedBlock, moved.val[i]? = some movedBlock ∧ RebasedBlock base delta b movedBlock)
    (compact : ssa.verify.compact_and_mark_loops_core original = ok (.Ok final))
    (compactMoved : ssa.verify.compact_and_mark_loops_core moved = ok (.Ok movedFinal)) :
    movedFinal.val.length = final.val.length ∧
    ∀ (i : Nat) b, final.val[i]? = some b →
      ∃ updated, movedFinal.val[i]? = some updated ∧ RebasedBlock base delta b updated := by
  obtain ⟨initial, order, visited, ids, _, dense, flags, resized, pushed, discover,
    number, layout, headers, marked⟩ := compaction_phases compact
  obtain ⟨movedInitial, movedOrder, movedVisited, movedIds, _, movedDense, movedFlags, movedResized,
    movedPushed, movedDiscover, movedNumber, movedLayout, movedHeaders, movedMarked⟩ := compaction_phases compactMoved
  have lengthEq : alloc.vec.Vec.len moved = alloc.vec.Vec.len original := UScalar.eq_of_val_eq width
  rw [lengthEq, resized] at movedResized
  obtain rfl := (Result.ok_injective movedResized).symm
  rw [pushed] at movedPushed
  obtain rfl := (Result.ok_injective movedPushed).symm
  rw [lengthEq, ← rebase_discovery width rows, discover] at movedDiscover
  have visitEq : movedVisited = visited := ((Prod.mk.inj (Result.ok_injective movedDiscover)).1).symm
  subst movedVisited
  rw [number] at movedNumber
  have idsEq : movedIds = ids := ((Prod.mk.inj (Result.ok_injective movedNumber)).1).symm
  subst movedIds
  have denseWidth := layout.1.trans (width.symm ▸ movedLayout.1.symm)
  have denseRows (i : Nat) b (found : dense.val[i]? = some b) :
      ∃ updated, movedDense.val[i]? = some updated ∧ RebasedBlock base delta b updated := by
    let cap := min original.val.length ids.val.length
    have rankEq : LiftNumbering.reachableRank ids.val cap =
        LiftNumbering.reachableRank ids.val original.val.length := by
      unfold LiftNumbering.reachableRank
      by_cases short : original.val.length ≤ ids.val.length
      · simp [cap, Nat.min_eq_left short]
      · have exceeds : ids.val.length ≤ original.val.length := by omega
        rw [show cap = ids.val.length from Nat.min_eq_right exceeds, List.take_of_length_le (Nat.le_refl _),
          List.take_of_length_le exceeds]
    have inside : i < LiftNumbering.reachableRank ids.val cap :=
      rankEq ▸ (layout.1 ▸ (List.getElem?_eq_some_iff.mp found).1)
    obtain ⟨j, earlier, inIds, present, rank⟩ :=
      LiftNumbering.rank_origin ids.val cap (Nat.min_le_right _ _) i inside
    have prior := Nat.lt_of_lt_of_le earlier (Nat.min_le_left original.val.length ids.val.length)
    have foundId := List.getElem?_eq_getElem inIds
    have live : ids.val[j] ≠ ssa.verify.NONE := by simpa [foundId] using present
    obtain ⟨movedBlock, movedAt, related⟩ := rows j original.val[j] (List.getElem?_eq_getElem prior)
    obtain ⟨_, sourceAt, remap⟩ := layout.2 j prior _ original.val[j] foundId live
      (List.getElem?_eq_getElem prior)
    obtain ⟨updated, updatedAt, movedRemap⟩ := movedLayout.2 j (width.symm ▸ prior) _ movedBlock
      foundId live movedAt
    rw [rank, found] at sourceAt
    obtain rfl := Option.some.inj sourceAt
    rw [rank] at updatedAt
    exact ⟨updated, updatedAt, remap_rebased_block related remap movedRemap⟩
  have sameFlags := equal_header_flags denseWidth denseRows headers movedHeaders
  subst movedFlags
  refine ⟨movedMarked.1.trans (denseWidth.symm.trans marked.1.symm), ?_⟩
  intro i b found
  have inside : i < dense.val.length := marked.1 ▸ (List.getElem?_eq_some_iff.mp found).1
  have sourceAt := List.getElem?_eq_getElem inside
  obtain ⟨movedBlock, movedAt, related⟩ := denseRows i dense.val[i] sourceAt
  obtain ⟨result, flag, resultAt, flagAt, shape, body⟩ := marked.2 i dense.val[i] sourceAt
  obtain ⟨movedResult, movedFlag, movedResultAt, movedFlagAt, movedShape, movedBody⟩ :=
    movedMarked.2 i movedBlock movedAt
  rw [found] at resultAt
  rw [flagAt] at movedFlagAt
  obtain rfl := Option.some.inj resultAt
  obtain rfl := Option.some.inj movedFlagAt
  exact ⟨movedResult, movedResultAt, header_rows_rebased related flag shape movedShape body movedBody⟩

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

/-- Allocating a compiler block appends the same empty row and uses the
same index in both runs. The two already emitted block tables stay related. -/
theorem new_block_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {id movedId : U32} (related : RelatedStates base delta source shifted)
    (run : FnLift.new_block source = ok (id, after))
    (movedRun : FnLift.new_block shifted = ok (movedId, shiftedAfter)) :
    movedId = id ∧ RelatedStates base delta after shiftedAfter := by
  have size : alloc.vec.Vec.len shifted.blocks = alloc.vec.Vec.len source.blocks :=
    UScalar.eq_of_val_eq related.blockCount
  simp only [FnLift.new_block, lift, bind_ok, size] at run movedRun
  obtain ⟨blocks, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨movedBlocks, movedPushed, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  have shape := Prod.mk.inj (Result.ok_injective run)
  have movedShape := Prod.mk.inj (Result.ok_injective movedRun)
  let appended : ssa.SsaBlock := {
    id := id, params := alloc.vec.Vec.new ssa.ValId,
    instrs := alloc.vec.Vec.new ssa.SsaInstr, term := .Unreachable }
  rw [shape.1] at pushed movedPushed
  have rows : blocks.val = source.blocks.val ++ [appended] := push_ok _ _ _ pushed
  have movedRows : movedBlocks.val = shifted.blocks.val ++ [appended] := push_ok _ _ _ movedPushed
  rw [← shape.2, ← movedShape.2]
  refine ⟨movedShape.1.symm.trans shape.1, related.originalBase, related.shiftedBase, ?_, ?_, ?_⟩
  · exact congrArg (fun s : FnLift => { s with blocks := movedBlocks }) related.fields
  · change movedBlocks.val.length = blocks.val.length
    simp [rows, movedRows, related.blockCount]
  · intro i row found
    change blocks.val[i]? = some row at found
    rw [rows] at found
    by_cases prior : i < source.blocks.val.length
    · rw [List.getElem?_append_left prior] at found
      obtain ⟨movedRow, movedAt, rowRelation⟩ := related.blocks i row found
      refine ⟨movedRow, ?_, rowRelation⟩
      change movedBlocks.val[i]? = some movedRow
      rwa [movedRows, List.getElem?_append_left (related.blockCount ▸ prior)]
    · have here : i = source.blocks.val.length := by
        have bound := (List.getElem?_eq_some_iff.mp found).1
        simp only [List.length_append, List.length_singleton] at bound
        omega
      subst i
      rw [List.getElem?_append_right (Nat.le_refl _)] at found
      have same : row = appended := by simpa using found.symm
      subst row
      refine ⟨appended, ?_, rfl, rfl, ?_⟩
      · change movedBlocks.val[source.blocks.val.length]? = some appended
        rw [movedRows, ← related.blockCount, List.getElem?_append_right (Nat.le_refl _)]
        simp
      · intro i instruction unexpected
        change ([] : List ssa.SsaInstr)[i]? = some instruction at unexpected
        simp at unexpected

/-- Every block parameter of an emitter state names an allocated value. -/
def ParamsBelow (state : FnLift) : Prop :=
  ∀ row ∈ state.blocks.val, ∀ id ∈ row.params.val, id.val < state.val_types.val.length

/-- The first three operations of the production `lift_all` entry path. -/
def allocateEntryBlock (state : FnLift) : Result (U32 × FnLift) := do
  let total ← BeamcCore.Lift.ssa.lift.Layout.total state.lay
  let regs ← alloc.vec.Vec.resize (core.option.Option.Insts.CoreCloneClone
    ssa.ValId.Insts.CoreCloneClone) state.regs (UScalar.cast .Usize total) none
  FnLift.new_block { state with regs }

/-- A successful entry allocation establishes the register invariant after
the real `lift_all` resize, before any parameters are assigned. -/
theorem allocated_entry_registers_sized {state initialized : FnLift} {entry : U32}
    (run : allocateEntryBlock state = ok (entry, initialized)) : LiftFrame.RegistersSized initialized := by
  unfold allocateEntryBlock at run
  obtain ⟨total, layout, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨regs, resized, allocated⟩ := (bind_eq_ok _ _ _).mp run
  have shape : initialized = { state with regs, blocks := initialized.blocks } := by
    simp only [FnLift.new_block, lift, bind_ok] at allocated
    obtain ⟨_, _, final⟩ := (bind_eq_ok _ _ _).mp allocated
    obtain same := (Prod.mk.inj (Result.ok_injective final)).2.symm
    rw [same]
  have resizeSpec := alloc.vec.Vec.resize_spec (core.option.Option.Insts.CoreCloneClone
    ssa.ValId.Insts.CoreCloneClone) state.regs (UScalar.cast .Usize total) none rfl
  rw [resized] at resizeSpec
  have regsWidth := congrArg List.length ((WP.spec_ok regs).mp resizeSpec)
  rw [List.resize_length, cast_usize] at regsWidth
  unfold BeamcCore.Lift.ssa.lift.Layout.total at layout
  obtain ⟨xy, xyAdded, sumAdded⟩ := (bind_eq_ok _ _ _).mp layout
  have xyWidth := UScalar.add_equiv state.lay.nx state.lay.ny
  have allWidth := UScalar.add_equiv xy state.lay.nf
  rw [xyAdded] at xyWidth
  rw [sumAdded] at allWidth
  rw [shape]
  exact ⟨regsWidth.trans (allWidth.2.1.trans (congrArg (· + state.lay.nf.val) xyWidth.2.1)),
    regsWidth ▸ (by simpa only [U32.max_eq] using total.le_max)⟩

private theorem entry_block_allocation_relocated {base delta : U32}
    {source shifted after shiftedAfter : FnLift} {entry movedEntry : U32}
    (related : RelatedStates base delta source shifted)
    (run : allocateEntryBlock source = ok (entry, after))
    (movedRun : allocateEntryBlock shifted = ok (movedEntry, shiftedAfter)) :
    movedEntry = entry ∧ RelatedStates base delta after shiftedAfter := by
  have sameLayout := congrArg FnLift.lay related.fields
  have sameRegs := congrArg FnLift.regs related.fields
  change shifted.lay = source.lay at sameLayout
  change shifted.regs = source.regs at sameRegs
  unfold allocateEntryBlock at run movedRun
  obtain ⟨total, read, alloc⟩ := (bind_eq_ok _ _ _).mp run
  rw [sameLayout, read, bind_ok, sameRegs] at movedRun
  obtain ⟨regs, resized, alloc⟩ := (bind_eq_ok _ _ _).mp alloc
  rw [resized, bind_ok] at movedRun
  rw [← sameLayout] at movedRun
  exact new_block_relocated (source := { source with regs }) (shifted := { shifted with regs })
    ⟨related.originalBase, related.shiftedBase, congrArg (fun s : FnLift => { s with regs }) related.fields,
      related.blockCount, related.blocks⟩ alloc movedRun

private theorem lift_all_entry_prefix {state emitted : FnLift} {input : LiftInput}
    (run : FnLift.lift_all state input = ok (.Ok (), emitted)) :
    ∃ entry initialized parameters, allocateEntryBlock state = ok (entry, initialized) ∧
      FnLift.lift_all_loop0 initialized (alloc.vec.Vec.with_capacity ssa.ValId
        (UScalar.cast .Usize initialized.fi.arity)) 0#u32 = ok parameters := by
  simp only [FnLift.lift_all, lift, bind_ok] at run
  obtain ⟨_, total, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, resize, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨entry, initialized⟩, allocated, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨parameters, prepared, _⟩ := (bind_eq_ok _ _ _).mp run
  exact ⟨entry, initialized, parameters,
    by simp only [allocateEntryBlock, total, resize, bind_ok, allocated], prepared⟩

/-- Each successful production `lift_all` allocates the same synthetic entry
in a paired run, leaving related states for parameter allocation. -/
theorem lift_all_entry_allocation_relocated {base delta : U32}
    {source shifted emitted shiftedEmitted : FnLift} {input shiftedInput : LiftInput}
    (related : RelatedStates base delta source shifted)
    (run : FnLift.lift_all source input = ok (.Ok (), emitted))
    (movedRun : FnLift.lift_all shifted shiftedInput = ok (.Ok (), shiftedEmitted)) :
    ∃ (entry : U32) (after shiftedAfter : FnLift),
      allocateEntryBlock source = ok (entry, after) ∧
      allocateEntryBlock shifted = ok (entry, shiftedAfter) ∧
      RelatedStates base delta after shiftedAfter := by
  obtain ⟨entry, after, _, first, _⟩ := lift_all_entry_prefix run
  obtain ⟨movedEntry, shiftedAfter, _, second, _⟩ := lift_all_entry_prefix movedRun
  obtain ⟨sameEntry, paired⟩ := entry_block_allocation_relocated related first second
  subst movedEntry
  exact ⟨entry, after, shiftedAfter, first, second, paired⟩

/-- The static handler-stack update uses only the current effects and stack;
literal-pool growth and relocated emitted blocks do not affect its result. -/
theorem apply_hstack_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput} {index : Usize}
    (related : RelatedStates base delta source shifted)
    (run : FnLift.apply_hstack source input index = ok (.Ok (), after))
    (movedRun : FnLift.apply_hstack shifted shiftedInput index = ok (.Ok (), shiftedAfter)) :
    RelatedStates base delta after shiftedAfter := by
  have sameEffects := congrArg FnLift.effs related.fields
  have sameStack := congrArg FnLift.hstack related.fields
  have sameInfo := congrArg FnLift.fi related.fields
  change shifted.effs = source.effs at sameEffects
  change shifted.hstack = source.hstack at sameStack
  change shifted.fi = source.fi at sameInfo
  simp only [FnLift.apply_hstack, FnLift.eff, sameEffects, sameStack, sameInfo] at run movedRun
  obtain ⟨effect, read, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [read, bind_ok] at movedRun
  obtain ⟨copiedEffect, copied, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [copied, bind_ok] at movedRun
  obtain ⟨stack, readStack, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [readStack, bind_ok] at movedRun
  obtain ⟨⟨valid, next⟩, stepped, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [stepped, bind_ok] at movedRun
  cases valid
  · simp [bind_eq_ok] at run
  · change ok (core.result.Result.Ok (E := CompileError) (), { source with hstack := next }) = _ at run
    rw [← sameEffects, ← sameInfo] at movedRun
    change ok (core.result.Result.Ok (E := CompileError) (), { shifted with hstack := next }) = _ at movedRun
    have original := (Prod.mk.inj (Result.ok_injective run)).2
    have moved := (Prod.mk.inj (Result.ok_injective movedRun)).2
    rw [← original, ← moved]
    exact ⟨related.originalBase, related.shiftedBase,
      congrArg (fun s : FnLift => { s with hstack := next }) related.fields,
      related.blockCount, related.blocks⟩

theorem emit_fields {state after : FnLift} {instruction : ssa.SsaInstr}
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

private theorem start_entry_regs {blocks out : Slice ssa.SsaBlock} {regs regsAfter : Slice (Option ssa.ValId)}
    {cur next : Option U32} {entry : U32} {params : Slice ssa.ValId}
    (run : ssa.lift.start_entry blocks regs cur entry params = ok (out, regsAfter, next)) :
    entry.val < blocks.val.length ∧ ssa.lift.start_entry_loop regs params 0#usize = ok regsAfter := by
  simp only [ssa.lift.start_entry, lift, bind_ok] at run
  obtain ⟨⟨_, _⟩, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, assigned, run⟩ := (bind_eq_ok _ _ _).mp run
  have regsEq := congrArg (fun result => result.2.1) (Result.ok_injective run)
  unfold Slice.index_mut_usize at indexed
  obtain ⟨_, read, _⟩ := (bind_eq_ok _ _ _).mp indexed
  obtain ⟨inside, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
  exact ⟨by simpa only [cast_usize] using inside, assigned.trans (congrArg Result.ok regsEq)⟩

/-- The actual entry binder writes exactly the formal parameter IDs into
their argument registers. Slots outside that prefix keep their old names. -/
theorem start_entry_register_bindings {blocks out : Slice ssa.SsaBlock}
    {regs after : Slice (Option ssa.ValId)} {cur next : Option U32} {entry : U32} {params : Slice ssa.ValId}
    (started : ssa.lift.start_entry blocks regs cur entry params = ok (out, after, next)) :
    ∀ i : Nat, after.val[i]? =
      if i < params.val.length then (params.val[i]?).map some else regs.val[i]? := by
  obtain ⟨_, run⟩ := start_entry_regs started
  let body (cursor : Slice (Option ssa.ValId) × Usize) :=
    ssa.lift.start_entry_loop.body params cursor.1 cursor.2
  let inv (cursor : Slice (Option ssa.ValId) × Usize) :=
    cursor.2.val ≤ params.val.length ∧ ∀ i : Nat, cursor.1.val[i]? =
      if i < cursor.2.val then (params.val[i]?).map some else regs.val[i]?
  let post (output : Slice (Option ssa.ValId)) := ∀ i : Nat, output.val[i]? =
    if i < params.val.length then (params.val[i]?).map some else regs.val[i]?
  refine loop_success body inv post ?_ ?_ (regs, 0#usize) _ ?_ run
  · rintro ⟨curr, k⟩ cursor ⟨width, bound⟩ step
    simp only [body, ssa.lift.start_entry_loop.body] at step
    split at step
    · rename_i beforeEnd
      obtain ⟨id, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨assigned, write, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨next, inc, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      obtain ⟨inside, param⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
      have increment := BeamcProofs.Ssa.add1_ok _ _ inc
      have fits : k.val < curr.val.length := by
        by_contra tooFar
        have absent : curr.val[k.val]? = none := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt tooFar)
        simp [Slice.update, absent] at write
      have values : assigned.val = curr.val.set k.val (some id) := by
        have spec := Slice.update_spec curr k (some id) fits
        rw [write] at spec
        have assignedEq : assigned = curr.set k (some id) := (WP.spec_ok assigned).mp spec
        rw [assignedEq, Slice.set_val_eq]
      refine ⟨by change next.val ≤ _; omega, ?_⟩
      intro i
      change assigned.val[i]? = if i < next.val then (params.val[i]?).map some else regs.val[i]?
      rw [values, increment]
      by_cases atSlot : k.val = i
      · subst i
        rw [List.getElem?_set_self fits, ite_eq_left (Nat.lt_succ_self _), List.getElem?_eq_getElem inside, param]
        rfl
      · rw [List.getElem?_set_ne atSlot, bound]
        have eq : i < k.val + 1 ↔ i < k.val := by omega
        simp only [eq]
    · cases Result.ok_injective step
  · rintro ⟨curr, k⟩ output ⟨width, bound⟩ step
    simp only [body, ssa.lift.start_entry_loop.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i past
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      have atEnd : k.val = params.val.length := by
        have le : params.val.length ≤ k.val := Nat.le_of_not_gt past
        exact Nat.le_antisymm width le
      intro i
      simpa only [atEnd] using bound i
  · simp [inv]

/-- The synthetic function entry installs the same parameter registers,
selects the entry block, and appends the production reduction check.
The two block tables may already contain relocated literal references. -/
theorem start_entry_relocated {base delta : U32} {source shifted : FnLift}
    {entry : U32} {params : Slice ssa.ValId}
    {first second : Slice ssa.SsaBlock} {firstRegs secondRegs : Slice (Option ssa.ValId)}
    {firstCur secondCur : Option U32}
    (related : RelatedStates base delta source shifted)
    (run : ssa.lift.start_entry (alloc.vec.Vec.deref source.blocks) (alloc.vec.Vec.deref source.regs)
      source.cur entry params = ok (first, firstRegs, firstCur))
    (moved : ssa.lift.start_entry (alloc.vec.Vec.deref shifted.blocks) (alloc.vec.Vec.deref shifted.regs)
      shifted.cur entry params = ok (second, secondRegs, secondCur)) :
    RelatedStates base delta
      { source with blocks := alloc.slice.Slice.into_vec first,
                    regs := alloc.slice.Slice.into_vec firstRegs, cur := firstCur }
      { shifted with blocks := alloc.slice.Slice.into_vec second,
                     regs := alloc.slice.Slice.into_vec secondRegs, cur := secondCur } := by
  obtain ⟨inside, regs⟩ := start_entry_regs run
  obtain ⟨movedInside, movedRegs⟩ := start_entry_regs moved
  have originalBound : entry.val < source.blocks.val.length := by
    simpa only [BeamcProofs.Ssa.deref_val] using inside
  have shiftedBound : entry.val < shifted.blocks.val.length := by
    simpa only [BeamcProofs.Ssa.deref_val] using movedInside
  have oldRegs := congrArg FnLift.regs related.fields
  change shifted.regs = source.regs at oldRegs
  rw [oldRegs, regs] at movedRegs
  obtain rfl := Result.ok_injective movedRegs
  obtain ⟨rfl, body, written, rows⟩ := LiftEmission.start_entry_check inside run
  obtain ⟨rfl, movedBody, movedWritten, movedRows⟩ := LiftEmission.start_entry_check movedInside moved
  simp only [BeamcProofs.Ssa.deref_val] at written movedWritten rows movedRows
  refine ⟨related.originalBase, related.shiftedBase, ?_, ?_, ?_⟩
  · exact congrArg (fun s : FnLift => { s with
      blocks := alloc.slice.Slice.into_vec second
      regs := alloc.slice.Slice.into_vec firstRegs
      cur := some entry }) related.fields
  · change second.val.length = first.val.length
    rw [rows, movedRows, List.length_set, List.length_set, related.blockCount]
  · intro i block found
    change first.val[i]? = some block at found
    by_cases atEntry : i = entry.val
    · subst i
      rw [rows, List.getElem?_set_self originalBound] at found
      obtain rfl := Option.some.inj found
      obtain ⟨shiftedBlock, shiftedAt, blockRel⟩ := related.blocks entry.val source.blocks.val[entry.val]
        (List.getElem?_eq_getElem originalBound)
      have equal := (List.getElem?_eq_some_iff.mp shiftedAt).2
      refine ⟨{ shifted.blocks.val[entry.val] with instrs := movedBody }, ?_, ?_⟩
      · change second.val[entry.val]? = _
        rw [movedRows, List.getElem?_set_self shiftedBound]
      · rw [← equal] at blockRel
        exact related_block_append blockRel (by rfl) written movedWritten
    · rw [rows, List.getElem?_set_ne (Ne.symm atEntry)] at found
      obtain ⟨updated, updatedAt, blockRel⟩ := related.blocks i block found
      refine ⟨updated, ?_, blockRel⟩
      change second.val[i]? = _
      rwa [movedRows, List.getElem?_set_ne (Ne.symm atEntry)]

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

theorem new_value_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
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

private theorem new_value_replay {base delta : U32} {source shifted after : FnLift}
    {ty : ssa.ValType} {id : ssa.ValId}
    (related : RelatedStates base delta source shifted)
    (run : FnLift.new_val source ty = ok (id, after)) :
    ∃ shiftedAfter, FnLift.new_val shifted ty = ok (id, shiftedAfter) ∧
      RelatedStates base delta after shiftedAfter := by
  have sameTypes := congrArg FnLift.val_types related.fields
  change shifted.val_types = source.val_types at sameTypes
  have result := run
  unfold FnLift.new_val at result
  obtain ⟨types, appended, result⟩ := (bind_eq_ok _ _ _).mp result
  obtain ⟨number, counted, result⟩ := (bind_eq_ok _ _ _).mp result
  simp only [lift, bind_ok] at result
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
  have replay : FnLift.new_val shifted ty =
      ok (UScalar.cast .U32 number, { shifted with val_types := types }) := by
    simp only [FnLift.new_val, sameTypes, appended, counted, bind_ok, lift]
  exact ⟨_, replay, (new_value_relocated related run replay).2⟩

private theorem live_in_relocated {base delta : U32} {source shifted : FnLift}
    (related : RelatedStates base delta source shifted) (b : Usize) :
    FnLift.live_in shifted b = FnLift.live_in source b := by
  have sameLayout := congrArg FnLift.lay related.fields
  change shifted.lay = source.lay at sameLayout
  have sameLive := congrArg FnLift.live related.fields
  change shifted.live = source.live at sameLive
  simp only [FnLift.live_in, sameLayout, sameLive]

/-- The production block allocator scans the same live-in bitmap in both
runs. It preserves both the selected register order and the corresponding
fresh SSA IDs, with the same Term or F64 type in each position. -/
theorem live_block_parameters_relocated {base delta : U32} {source shifted after : FnLift}
    {total : U32} {block : Usize} {r : U32}
    {pr slots : alloc.vec.Vec U32} {ps ids : alloc.vec.Vec ssa.ValId}
    (related : RelatedStates base delta source shifted)
    (run : FnLift.lift_all_loop1_loop0 source total block pr ps r = ok (after, slots, ids)) :
    ∃ moved, FnLift.lift_all_loop1_loop0 shifted total block pr ps r = ok (moved, slots, ids) ∧
      RelatedStates base delta after moved := by
  let body (cursor : FnLift × alloc.vec.Vec U32 × alloc.vec.Vec ssa.ValId × U32) :=
    FnLift.lift_all_loop1_loop0.body total block cursor.1 cursor.2.1 cursor.2.2.1 cursor.2.2.2
  let rel (a b : FnLift × alloc.vec.Vec U32 × alloc.vec.Vec ssa.ValId × U32) :=
    RelatedStates base delta a.1 b.1 ∧ a.2 = b.2
  let post (a b : FnLift × alloc.vec.Vec U32 × alloc.vec.Vec ssa.ValId) :=
    RelatedStates base delta a.1 b.1 ∧ a.2 = b.2
  have transferred := BeamcProofs.Opt.Extracted.EscapeFlags.loop_transfer body body rel post ?_ ?_
    (source, pr, ps, r) (shifted, pr, ps, r) (after, slots, ids) ⟨related, rfl⟩ run
  · obtain ⟨⟨moved, movedPr, movedPs⟩, replay, movedRel, eq⟩ := transferred
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨moved, replay, movedRel⟩
  · rintro ⟨before, pr, ps, index⟩ ⟨moved, movedPr, movedPs, nextIndex⟩ result ⟨aligned, eq⟩ step
    obtain ⟨rfl, tailEq⟩ := Prod.mk.inj eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj tailEq
    by_cases inside : index < total
    · simp only [body, FnLift.lift_all_loop1_loop0.body, ite_eq_left inside] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · simp only [body, FnLift.lift_all_loop1_loop0.body, ite_eq_right inside] at step
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact ⟨(moved, pr, ps), by simp only [body, FnLift.lift_all_loop1_loop0.body, ite_eq_right inside],
        aligned, rfl⟩
  · rintro ⟨before, pr, ps, index⟩ ⟨moved, movedPr, movedPs, nextIndex⟩ result ⟨aligned, eq⟩ step
    obtain ⟨rfl, tailEq⟩ := Prod.mk.inj eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj tailEq
    change RelatedStates base delta before moved at aligned
    by_cases inside : index < total
    · simp only [body, FnLift.lift_all_loop1_loop0.body, ite_eq_left inside] at step
      obtain ⟨bitmap, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨enabled, bit, step⟩ := (bind_eq_ok _ _ _).mp step
      have sameBitmap := (live_in_relocated aligned block).trans read
      have sameLayout := congrArg FnLift.lay aligned.fields
      change moved.lay = before.lay at sameLayout
      cases enabled with
      | false =>
        simp only [Bool.false_eq_true, ite_false, bind_ok] at step
        obtain ⟨next, inc, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        exact ⟨(moved, pr, ps, next), by
          simp only [body, FnLift.lift_all_loop1_loop0.body, ite_eq_left inside,
            sameBitmap, bit, Bool.false_eq_true, ite_false, bind_ok, inc]
          rfl, aligned, rfl⟩
      | true =>
        simp only [ite_true] at step
        obtain ⟨⟨after, pr', ps'⟩, allocate, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨next, inc, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        obtain ⟨withSlot, pushedSlot, allocate⟩ := (bind_eq_ok _ _ _).mp allocate
        obtain ⟨xy, sum, allocate⟩ := (bind_eq_ok _ _ _).mp allocate
        obtain ⟨type, selected, allocate⟩ := (bind_eq_ok _ _ _).mp allocate
        obtain ⟨⟨id, afterVal⟩, fresh, allocate⟩ := (bind_eq_ok _ _ _).mp allocate
        obtain ⟨withId, pushedId, allocate⟩ := (bind_eq_ok _ _ _).mp allocate
        obtain ⟨sameState, sameParams⟩ := Prod.mk.inj (Result.ok_injective allocate).symm
        obtain ⟨sameSlots, sameIds⟩ := Prod.mk.inj sameParams
        subst after pr' ps'
        obtain ⟨movedAfter, movedValue, afterRel⟩ := new_value_replay aligned fresh
        refine ⟨(movedAfter, withSlot, withId, next), ?_, afterRel, rfl⟩
        simp only [body, FnLift.lift_all_loop1_loop0.body, ite_eq_left inside, sameBitmap, bit,
          bind_ok, ite_true, pushedSlot, sameLayout, sum, selected, movedValue, inc]
        change Std.bind (Std.bind (alloc.vec.Vec.push ps id) _) _ = _
        rw [pushedId, bind_ok, bind_ok]
        rfl
    · simp only [body, FnLift.lift_all_loop1_loop0.body, ite_eq_right inside] at step
      cases Result.ok_injective step

private theorem new_block_replay {base delta : U32} {source shifted after : FnLift} {id : U32}
    (related : RelatedStates base delta source shifted) (run : FnLift.new_block source = ok (id, after)) :
    ∃ moved, FnLift.new_block shifted = ok (id, moved) ∧ RelatedStates base delta after moved := by
  have size : alloc.vec.Vec.len shifted.blocks = alloc.vec.Vec.len source.blocks :=
    UScalar.eq_of_val_eq related.blockCount
  have expanded := run
  simp only [FnLift.new_block, lift, bind_ok] at expanded
  obtain ⟨blocks, pushed, expanded⟩ := (bind_eq_ok _ _ _).mp expanded
  obtain ⟨idEq, _⟩ := Prod.mk.inj (Result.ok_injective expanded)
  have idAt : id = UScalar.cast .U32 (alloc.vec.Vec.len shifted.blocks) := by rw [size, idEq]
  let row : ssa.SsaBlock := ⟨id, alloc.vec.Vec.new ssa.ValId, alloc.vec.Vec.new ssa.SsaInstr, .Unreachable⟩
  have width : shifted.blocks.val.length < Usize.max := by
    have fits : blocks.val.length ≤ Usize.max := blocks.slice.property
    rw [push_ok _ _ _ pushed, List.length_append, List.length_singleton] at fits
    rw [related.blockCount]
    omega
  obtain ⟨movedBlocks, push, _⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp (alloc.vec.Vec.push_spec shifted.blocks row width)
  have replay : FnLift.new_block shifted = ok (id, { shifted with blocks := movedBlocks }) := by
    simp only [FnLift.new_block, lift, bind_ok, ← idAt]
    change Std.bind (alloc.vec.Vec.push shifted.blocks row) _ = _
    rw [push, bind_ok]
  exact ⟨_, replay, (new_block_relocated related run replay).2⟩

private theorem set_block_params_relocated {base delta : U32} {source shifted : FnLift}
    {i : Usize} {original : ssa.SsaBlock} {params : alloc.vec.Vec ssa.ValId}
    (related : RelatedStates base delta source shifted) (atRow : source.blocks.val[i.val]? = some original) :
    ∃ moved, shifted.blocks.val[i.val]? = some moved ∧
      RelatedStates base delta
        { source with blocks := source.blocks.set i { original with params } }
        { shifted with blocks := shifted.blocks.set i { moved with params } } := by
  obtain ⟨moved, shiftedRow, rowRel⟩ := related.blocks i.val original atRow
  refine ⟨moved, shiftedRow, related.originalBase, related.shiftedBase, ?_, ?_, ?_⟩
  · exact congrArg (fun (s : FnLift) => { s with blocks := shifted.blocks.set i { moved with params } }) related.fields
  · simp only [alloc.vec.Vec.set_val_eq, List.length_set, related.blockCount]
  · intro idx row found
    simp only [alloc.vec.Vec.set_val_eq] at found ⊢
    by_cases same : i.val = idx
    · subst idx
      have first := (List.getElem?_eq_some_iff.mp atRow).1
      have second := (List.getElem?_eq_some_iff.mp shiftedRow).1
      rw [List.getElem?_set_self first] at found
      obtain rfl := Option.some.inj found
      exact ⟨{ moved with params }, by rw [List.getElem?_set_self second],
        congrArg (fun (b : ssa.SsaBlock) => { b with params }) rowRel.1, rowRel.2⟩
    · rw [List.getElem?_set_ne same] at found
      obtain ⟨revised, revisedAt, revisedRel⟩ := related.blocks idx row found
      exact ⟨revised, by rwa [List.getElem?_set_ne same], revisedRel⟩

def entryScheduleFields (s : FnLift) :=
  (s.new_lits, s.lit_base, s.fi, s.lay, s.bstart, s.bend, s.label_block, s.effs,
    s.entry_state, s.live, s.blocks, s.val_types, s.ssa_of, s.param_regs, s.regs, s.cur, s.hstack)

def entryScheduleCursor (s : FnLift) (b : Usize) :=
  (s.new_lits, s.lit_base, s.fi, s.lay, s.bstart, s.bend, s.label_block, s.effs,
    s.entry_state, s.live, s.blocks, s.val_types, s.ssa_of, s.param_regs, s.regs, s.cur, s.hstack, b)

def entryScheduleBody (nb : Usize) (total : U32) :=
  fun (v, i, fi, l, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, o, v12, b) =>
    FnLift.lift_all_loop1.body nb total v i fi l v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 o v12 b

def entrySchedule (s : FnLift) (nb : Usize) (total : U32) (b : Usize) :=
  FnLift.lift_all_loop1 s.new_lits s.lit_base s.fi s.lay s.bstart s.bend s.label_block s.effs
    s.entry_state s.live s.blocks s.val_types s.ssa_of s.param_regs s.regs s.cur s.hstack nb total b

private theorem indexed_mut_of_getElem? {α : Type} (vec : alloc.vec.Vec α) (i : Usize)
    {row : α} (found : vec.val[i.val]? = some row) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) vec i = ok (row, vec.set i) := by
  rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, ← alloc.vec.Vec.index_slice_index]
  rw [LiftRegisters.indexed_of_getElem? vec i row found]
  change Std.bind (ok row) _ = _
  rw [bind_ok]

set_option maxHeartbeats 1200000 in
/-- Reachable rows allocate and install identical parameter IDs. Unreachable
rows append the same empty register list. This follows the full production
entry scheduling loop with the genuine emitted block table. -/
theorem entry_schedule_relocated {base delta : U32} {source shifted : FnLift}
    {nb b : Usize} {total : U32} {out}
    (related : RelatedStates base delta source shifted)
    (run : entrySchedule source nb total b = ok out) :
    ∃ first second, out = entryScheduleFields first ∧
      entrySchedule shifted nb total b = ok (entryScheduleFields second) ∧ RelatedStates base delta first second := by
  let body := entryScheduleBody nb total
  let inv (a b : _) := ∃ first second i,
    a = entryScheduleCursor first i ∧ b = entryScheduleCursor second i ∧ RelatedStates base delta first second
  let post (a b : _) := ∃ first second,
    a = entryScheduleFields first ∧ b = entryScheduleFields second ∧ RelatedStates base delta first second
  have transferred := BeamcProofs.Opt.Extracted.EscapeFlags.loop_transfer body body inv post ?_ ?_
    (entryScheduleCursor source b) (entryScheduleCursor shifted b) out ⟨source, shifted, b, rfl, rfl, related⟩ run
  · obtain ⟨other, replay, first, second, left, rfl, final⟩ := transferred
    exact ⟨first, second, left, replay, final⟩
  · rintro _ _ result ⟨before, moved, index, rfl, rfl, aligned⟩ step
    by_cases inside : index < nb
    · simp only [body, entryScheduleBody, entryScheduleCursor, FnLift.lift_all_loop1.body,
        ite_eq_left inside] at step
      obtain ⟨slot, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases slot with
      | none =>
        simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      | some _ =>
        simp only [core.option.Option.is_some, Option.isSome_some, ite_true, lift, bind_ok] at step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · simp only [body, entryScheduleBody, entryScheduleCursor, FnLift.lift_all_loop1.body,
        ite_eq_right inside] at step
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact ⟨entryScheduleFields moved, by
        simp only [body, entryScheduleBody, entryScheduleCursor, FnLift.lift_all_loop1.body,
          ite_eq_right inside, entryScheduleFields], before, moved, rfl, rfl, aligned⟩
  · rintro _ _ result ⟨before, moved, index, rfl, rfl, aligned⟩ step
    by_cases inside : index < nb
    · simp only [body, entryScheduleBody, entryScheduleCursor, FnLift.lift_all_loop1.body,
        ite_eq_left inside] at step
      obtain ⟨slot, selected, step⟩ := (bind_eq_ok _ _ _).mp step
      have entries := congrArg FnLift.entry_state aligned.fields
      change moved.entry_state = before.entry_state at entries
      have movedSelected : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) moved.entry_state index =
          ok slot := by rwa [entries]
      cases slot with
      | none =>
        simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false] at step
        obtain ⟨row, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨next, inc, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        have params := congrArg FnLift.param_regs aligned.fields
        change moved.param_regs = before.param_regs at params
        refine ⟨entryScheduleCursor { moved with param_regs := row } next, ?_,
          { before with param_regs := row }, { moved with param_regs := row }, next, rfl, rfl,
          aligned.originalBase, aligned.shiftedBase, ?_, aligned.blockCount, aligned.blocks⟩
        · simp only [body, entryScheduleBody, entryScheduleCursor, FnLift.lift_all_loop1.body,
            ite_eq_left inside, movedSelected, bind_ok, core.option.Option.is_some, Option.isSome_none,
            Bool.false_eq_true, ite_false, params, pushed, inc]
        · exact congrArg (fun s : FnLift => { s with param_regs := row }) aligned.fields
      | some previous =>
        simp only [core.option.Option.is_some, Option.isSome_some, ite_true, lift, bind_ok] at step
        obtain ⟨⟨id, allocated⟩, allocation, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, numbering, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ numbering
        obtain ⟨⟨assigned, slots, args⟩, parameters, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨row, _⟩, install, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨bound, current, rfl⟩ := vidx_mut_ok _ _ _ _ install
        obtain ⟨registers, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨next, inc, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        obtain ⟨movedAlloc, movedAllocation, allocatedRel⟩ := new_block_replay aligned allocation
        have numbered := congrArg FnLift.ssa_of allocatedRel.fields
        change movedAlloc.ssa_of = allocated.ssa_of at numbered
        have movedNumbering := numbered.symm ▸ numbering
        let a := { allocated with ssa_of := allocated.ssa_of.set index id }
        let c := { movedAlloc with ssa_of := movedAlloc.ssa_of.set index id }
        have numberedRel : RelatedStates base delta a c := by
          refine ⟨allocatedRel.originalBase, allocatedRel.shiftedBase, ?_, allocatedRel.blockCount, allocatedRel.blocks⟩
          exact congrArg (fun st : FnLift => { st with ssa_of := st.ssa_of.set index id }) allocatedRel.fields
        obtain ⟨movedAssigned, movedParameters, assignedRel⟩ := live_block_parameters_relocated numberedRel parameters
        have sourceAt : assigned.blocks.val[(UScalar.cast .Usize id).val]? = some row := by
          rw [List.getElem?_eq_getElem bound, current]
        obtain ⟨movedRow, movedAt, installedRel⟩ := set_block_params_relocated (params := args) assignedRel sourceAt
        have movedInstall := indexed_mut_of_getElem? movedAssigned.blocks (UScalar.cast .Usize id) movedAt
        have samePr := congrArg FnLift.param_regs assignedRel.fields
        change movedAssigned.param_regs = assigned.param_regs at samePr
        let out := { assigned with
          blocks := assigned.blocks.set (UScalar.cast .Usize id) { row with params := args }
          param_regs := registers }
        let movedOut := { movedAssigned with
          blocks := movedAssigned.blocks.set (UScalar.cast .Usize id) { movedRow with params := args }
          param_regs := registers }
        have final : RelatedStates base delta out movedOut := by
          refine ⟨installedRel.originalBase, installedRel.shiftedBase, ?_, installedRel.blockCount, installedRel.blocks⟩
          exact congrArg (fun st : FnLift => { st with param_regs := registers }) installedRel.fields
        refine ⟨entryScheduleCursor movedOut next, ?_, out, movedOut, next, rfl, rfl, final⟩
        simp only [body, entryScheduleBody, entryScheduleCursor, FnLift.lift_all_loop1.body,
          ite_eq_left inside, movedSelected, bind_ok, core.option.Option.is_some, Option.isSome_some, ite_true, lift]
        change Std.bind (FnLift.new_block moved) _ = _
        rw [movedAllocation, bind_ok]
        change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32)
          movedAlloc.ssa_of index) _ = _
        rw [movedNumbering, bind_ok]
        change Std.bind (FnLift.lift_all_loop1_loop0 c total index _ _ _) _ = _
        rw [movedParameters, bind_ok]
        change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
          movedAssigned.blocks (UScalar.cast .Usize id)) _ = _
        rw [movedInstall, bind_ok]
        change Std.bind (alloc.vec.Vec.push movedAssigned.param_regs slots) _ = _
        rw [samePr, pushed, bind_ok]
        change Std.bind (index + 1#usize) _ = _
        rw [inc, bind_ok]
    · simp only [body, entryScheduleBody, entryScheduleCursor, FnLift.lift_all_loop1.body,
        ite_eq_right inside] at step
      cases Result.ok_injective step

def entryParameters (s : FnLift) (params : alloc.vec.Vec ssa.ValId) :=
  (s.new_lits, s.lit_base, s.fi.module, s.fi.start, s.fi.info_idx, s.fi.end, s.fi.fun_atom, s.fi.arity,
    s.lay, s.bstart, s.bend, s.label_block, s.effs, s.entry_state, s.live, s.blocks, s.val_types,
    s.ssa_of, s.param_regs, s.regs, s.cur, s.hstack, params)

/-- The production synthetic-entry parameter loop allocates the same IDs in
the same order, leaving the two states related before block scheduling. -/
theorem entry_parameters_relocated {base delta : U32} {source shifted : FnLift}
    {params : alloc.vec.Vec ssa.ValId} {index : U32} {out movedOut}
    (related : RelatedStates base delta source shifted)
    (run : FnLift.lift_all_loop0 source params index = ok out)
    (movedRun : FnLift.lift_all_loop0 shifted params index = ok movedOut) :
    ∃ first second arguments, out = entryParameters first arguments ∧
      movedOut = entryParameters second arguments ∧ RelatedStates base delta first second := by
  let body (cursor : FnLift × alloc.vec.Vec ssa.ValId × U32) :=
    FnLift.lift_all_loop0.body cursor.1 cursor.2.1 cursor.2.2
  let same (a b : FnLift × alloc.vec.Vec ssa.ValId × U32) :=
    RelatedStates base delta a.1 b.1 ∧ a.2 = b.2
  let post (left right : _) := ∃ first second arguments, left = entryParameters first arguments ∧
    right = entryParameters second arguments ∧ RelatedStates base delta first second
  have arityEq (s t : FnLift) (rel : RelatedStates base delta s t) : t.fi.arity = s.fi.arity := by
    have eq := congrArg (·.fi.arity) rel.fields
    exact eq
  have paired := BeamcProofs.Opt.Extracted.EscapeFlags.loop_transfer body body same post ?_ ?_
    (source, params, index) (shifted, params, index) out ⟨related, rfl⟩ run
  · obtain ⟨other, replay, relation⟩ := paired
    obtain rfl := Result.ok_injective (replay.symm.trans movedRun)
    exact relation
  · rintro ⟨before, args, i⟩ ⟨moved, movedArgs, j⟩ result ⟨aligned, cursors⟩ step
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj cursors
    change RelatedStates base delta before moved at aligned
    have sameArity := arityEq _ _ aligned
    by_cases inside : i < before.fi.arity
    · simp only [body, FnLift.lift_all_loop0.body, ite_eq_left inside] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · have original : result = entryParameters before args := by
        simp only [body, FnLift.lift_all_loop0.body, ite_eq_right inside] at step
        exact (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact ⟨entryParameters moved args, by simp only [body, FnLift.lift_all_loop0.body, sameArity,
        ite_eq_right inside, entryParameters], before, moved, args, original, rfl, aligned⟩
  · rintro ⟨before, args, i⟩ ⟨moved, movedArgs, j⟩ next ⟨aligned, cursors⟩ step
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj cursors
    change RelatedStates base delta before moved at aligned
    have sameArity := arityEq _ _ aligned
    by_cases inside : i < before.fi.arity
    · simp only [body, FnLift.lift_all_loop0.body, ite_eq_left inside] at step
      obtain ⟨⟨id, after⟩, allocated, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨pushed, pushedId, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨index, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      obtain ⟨shiftedAfter, sameValue, relatedAfter⟩ := new_value_replay aligned allocated
      exact ⟨(shiftedAfter, pushed, index), by
        simp only [body, FnLift.lift_all_loop0.body, sameArity, ite_eq_left inside, sameValue,
          advanced, bind_ok]
        change Std.bind (alloc.vec.Vec.push args id) _ = _
        rw [pushedId, bind_ok],
        relatedAfter, rfl⟩
    · simp only [body, FnLift.lift_all_loop0.body, ite_eq_right inside] at step
      cases Result.ok_injective step

/-- Both complete emissions allocate the same entry and assign the same
formal-parameter IDs before entering the later scheduling loops. -/
theorem lift_all_entry_parameters_relocated {base delta : U32}
    {source shifted emitted shiftedEmitted : FnLift} {input shiftedInput : LiftInput}
    (related : RelatedStates base delta source shifted)
    (run : FnLift.lift_all source input = ok (.Ok (), emitted))
    (movedRun : FnLift.lift_all shifted shiftedInput = ok (.Ok (), shiftedEmitted)) :
    ∃ entry initialized movedInit first second arguments,
      allocateEntryBlock source = ok (entry, initialized) ∧
      allocateEntryBlock shifted = ok (entry, movedInit) ∧
      FnLift.lift_all_loop0 initialized (alloc.vec.Vec.with_capacity ssa.ValId
        (UScalar.cast .Usize initialized.fi.arity)) 0#u32 = ok (entryParameters first arguments) ∧
      FnLift.lift_all_loop0 movedInit (alloc.vec.Vec.with_capacity ssa.ValId
        (UScalar.cast .Usize movedInit.fi.arity)) 0#u32 = ok (entryParameters second arguments) ∧
      RelatedStates base delta first second := by
  obtain ⟨entry, initialized, params, allocated, prepared⟩ := lift_all_entry_prefix run
  obtain ⟨movedEntry, movedInit, movedParams, movedAllocated, movedPrepared⟩ := lift_all_entry_prefix movedRun
  obtain ⟨sameEntry, initialPair⟩ := entry_block_allocation_relocated related allocated movedAllocated
  subst movedEntry
  have arity := congrArg (·.fi.arity) initialPair.fields
  change movedInit.fi.arity = initialized.fi.arity at arity
  rw [arity] at movedPrepared
  obtain ⟨first, second, arguments, rfl, rfl, paired⟩ :=
    entry_parameters_relocated initialPair prepared movedPrepared
  exact ⟨entry, initialized, movedInit, first, second, arguments, allocated, movedAllocated,
    prepared, by rwa [arity], paired⟩

def installEntryParams (state : FnLift) (entry : U32)
    (params : alloc.vec.Vec ssa.ValId) (nb : Usize) : Result FnLift := do
  let copied ← alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone params
  let (row, update) ← alloc.vec.Vec.index_mut
    (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) state.blocks (UScalar.cast .Usize entry)
  let numbers ← alloc.vec.Vec.resize core.clone.CloneU32 state.ssa_of nb BeamcCore.Lift.ssa.program.NONE
  ok { state with blocks := update { row with params := copied }, ssa_of := numbers }

private theorem install_entry_params_relocated {base delta : U32}
    {state shifted installed moved : FnLift} {params : alloc.vec.Vec ssa.ValId}
    {entry : U32} {nb : Usize} (related : RelatedStates base delta state shifted)
    (run : installEntryParams state entry params nb = ok installed)
    (other : installEntryParams shifted entry params nb = ok moved) :
    RelatedStates base delta installed moved := by
  unfold installEntryParams at run other
  obtain ⟨copied, copiedAt, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [copiedAt, bind_ok] at other
  obtain ⟨⟨row, _⟩, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨bound, atRow, rfl⟩ := vidx_mut_ok _ _ _ _ indexed
  have found : state.blocks.val[(UScalar.cast .Usize entry).val]? = some row := by
    rw [List.getElem?_eq_getElem bound, atRow]
  obtain ⟨revised, foundThere, installedPair⟩ := set_block_params_relocated (params := copied) related found
  rw [indexed_mut_of_getElem? _ _ foundThere, bind_ok] at other
  obtain ⟨numbers, resized, run⟩ := (bind_eq_ok _ _ _).mp run
  have same := congrArg FnLift.ssa_of related.fields
  change shifted.ssa_of = state.ssa_of at same
  simp only [same, resized, bind_ok] at other
  obtain rfl := (Result.ok_injective run).symm
  obtain rfl := (Result.ok_injective other).symm
  refine ⟨installedPair.originalBase, installedPair.shiftedBase, ?_,
    installedPair.blockCount, installedPair.blocks⟩
  exact congrArg (fun (s : FnLift) => { s with ssa_of := numbers }) installedPair.fields

def readEntryLabel (input : LiftInput) (info : Usize) : Result U32 := do
  let pc ← info + 1#usize
  let instruction ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr) input.m.code pc
  let arg ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) instruction.args 0#usize
  let label ← BeamcCore.Lift.ssa.lift.uval arg
  ok (UScalar.cast .U32 label)

def entryWithRegisters (state : FnLift) (blocks : Slice ssa.SsaBlock)
    (regs : Slice (Option ssa.ValId)) (cur : Option U32) : FnLift :=
  { state with
    blocks := alloc.slice.Slice.into_vec blocks
    regs := alloc.slice.Slice.into_vec regs
    cur := cur }

/-- The synthetic entry reads the label after `func_info`, sets up the
formal argument registers, and jumps with the actual live block arguments. -/
def EntryJump (input : LiftInput) (entry : U32) (params : alloc.vec.Vec ssa.ValId)
    (scheduled started : FnLift) : Prop :=
  ∃ blocks regs cur label target args,
    ssa.lift.start_entry (alloc.vec.Vec.deref scheduled.blocks) (alloc.vec.Vec.deref scheduled.regs)
      scheduled.cur entry (alloc.vec.Vec.deref params) = ok (blocks, regs, cur) ∧
    readEntryLabel input scheduled.fi.info_idx = ok label ∧
    FnLift.target (entryWithRegisters scheduled blocks regs cur) input label scheduled.fi.info_idx =
      ok (.Ok (target, args)) ∧
    FnLift.terminate (entryWithRegisters scheduled blocks regs cur) (.Jump target args) = ok started

private theorem lift_all_schedule_run {state emitted initialized parameters : FnLift} {input : LiftInput}
    {entry : U32} {args : alloc.vec.Vec ssa.ValId}
    (run : FnLift.lift_all state input = ok (.Ok (), emitted))
    (allocated : allocateEntryBlock state = ok (entry, initialized))
    (initializedParams : FnLift.lift_all_loop0 initialized (alloc.vec.Vec.with_capacity ssa.ValId
      (UScalar.cast .Usize initialized.fi.arity)) 0#u32 = ok (entryParameters parameters args)) :
    ∃ total before out, BeamcCore.Lift.ssa.lift.Layout.total state.lay = ok total ∧
      installEntryParams parameters entry args (alloc.vec.Vec.len state.bstart) = ok before ∧
      entrySchedule before (alloc.vec.Vec.len state.bstart) total 0#usize = ok out ∧
      ∀ scheduled, out = entryScheduleFields scheduled →
        ∃ start, EntryJump input entry args scheduled start ∧
          LiftCfgSim.FunctionEmissionSteps input (start, 0#usize) (emitted, alloc.vec.Vec.len state.bstart) := by
  unfold allocateEntryBlock at allocated
  obtain ⟨total, measured, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
  obtain ⟨regs, resized, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
  simp only [FnLift.lift_all, lift, bind_ok, measured, resized, allocated] at run
  change Std.bind (FnLift.lift_all_loop0 initialized (alloc.vec.Vec.with_capacity ssa.ValId
    (UScalar.cast .Usize initialized.fi.arity)) 0#u32) _ = _ at run
  rw [initializedParams, bind_ok] at run
  dsimp only [entryParameters] at run
  obtain ⟨copied, copiedAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨row, update⟩, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨numbers, numbered, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨scheduled, schedule, rest⟩ := (bind_eq_ok _ _ _).mp run
  let before := { parameters with blocks := update { row with params := copied }, ssa_of := numbers }
  refine ⟨total, before, scheduled, measured, ?_, schedule, ?_⟩
  · simp only [installEntryParams, copiedAt, bind_ok, indexed, numbered, before]
    rfl
  · rintro planned rfl
    dsimp only [entryScheduleFields, alloc.vec.Vec.deref_mut] at rest
    obtain ⟨⟨blocks, regs, cur⟩, initialized, rest⟩ := (bind_eq_ok _ _ _).mp rest
    obtain ⟨pc, next, rest⟩ := (bind_eq_ok _ _ _).mp rest
    obtain ⟨instruction, codeAt, rest⟩ := (bind_eq_ok _ _ _).mp rest
    obtain ⟨arg, operandAt, rest⟩ := (bind_eq_ok _ _ _).mp rest
    obtain ⟨label, decoded, rest⟩ := (bind_eq_ok _ _ _).mp rest
    obtain ⟨resolved, resolvedAt, rest⟩ := (bind_eq_ok _ _ _).mp rest
    cases resolved with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
    | Ok edge =>
      obtain ⟨target, args'⟩ := edge
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at rest
      obtain ⟨⟨finalBlocks, finalCur⟩, jumped, rest⟩ := (bind_eq_ok _ _ _).mp rest
      let start := entryWithRegisters planned finalBlocks regs finalCur
      refine ⟨start, ⟨blocks, regs, cur, UScalar.cast .U32 label, target, args', ?_, ?_, resolvedAt, ?_⟩, ?_⟩
      · have deref {α : Type} (v : alloc.vec.Vec α) : alloc.vec.Vec.deref v = v.slice := by
          apply Slice.ext
          exact BeamcProofs.Ssa.deref_val v
        simpa only [deref] using initialized
      · simp only [readEntryLabel, next, bind_ok, codeAt, operandAt, decoded]
      · simp only [ssa.lift.finish_jump] at jumped
        simp only [entryWithRegisters, FnLift.terminate, alloc.vec.Vec.deref_mut, lift, bind_ok]
        change Std.bind (ssa.lift.terminate_block blocks cur (.Jump target args')) _ = _
        rw [jumped, bind_ok]
        rfl
      · change loop (LiftCfgSim.functionBody input (alloc.vec.Vec.len state.bstart)) (start, 0#usize) =
          ok (.Ok (), emitted) at rest
        exact LiftCfgSim.function_loop_emission rest

/-- The two actual successful `lift_all` runs complete block scheduling in
related states, after both have installed the same synthetic entry parameters. -/
theorem lift_all_schedule_relocated {base delta : U32}
    {source shifted emitted shiftedEmitted : FnLift} {input shiftedInput : LiftInput}
    (related : RelatedStates base delta source shifted)
    (run : FnLift.lift_all source input = ok (.Ok (), emitted))
    (movedRun : FnLift.lift_all shifted shiftedInput = ok (.Ok (), shiftedEmitted)) :
    ∃ entry before movedBefore total arguments paramsState movedParams first second start movedStart,
      installEntryParams paramsState entry arguments (alloc.vec.Vec.len source.bstart) = ok before ∧
      installEntryParams movedParams entry arguments (alloc.vec.Vec.len shifted.bstart) = ok movedBefore ∧
      entrySchedule before (alloc.vec.Vec.len source.bstart) total 0#usize = ok (entryScheduleFields first) ∧
      entrySchedule movedBefore (alloc.vec.Vec.len shifted.bstart) total 0#usize = ok (entryScheduleFields second) ∧
      RelatedStates base delta first second ∧
      EntryJump input entry arguments first start ∧
      EntryJump shiftedInput entry arguments second movedStart ∧
      LiftCfgSim.FunctionEmissionSteps input (start, 0#usize) (emitted, alloc.vec.Vec.len source.bstart) ∧
      LiftCfgSim.FunctionEmissionSteps shiftedInput (movedStart, 0#usize)
        (shiftedEmitted, alloc.vec.Vec.len shifted.bstart) := by
  obtain ⟨entry, _, _, params, movedParams, args, allocated, movedAllocated, arguments, movedArguments, paired⟩ :=
    lift_all_entry_parameters_relocated related run movedRun
  obtain ⟨total, before, _, layout, installed, scheduled, tail⟩ := lift_all_schedule_run run allocated arguments
  obtain ⟨movedTotal, movedBefore, _, movedLayout, movedInstalled, movedScheduled, movedTail⟩ :=
    lift_all_schedule_run movedRun movedAllocated movedArguments
  have sameLayout := congrArg FnLift.lay related.fields
  change shifted.lay = source.lay at sameLayout
  rw [sameLayout] at movedLayout
  obtain rfl := Result.ok_injective (layout.symm.trans movedLayout)
  have sameStarts := congrArg FnLift.bstart related.fields
  change shifted.bstart = source.bstart at sameStarts
  have relocated := install_entry_params_relocated paired installed (by rwa [← sameStarts])
  obtain ⟨first, second, rfl, replay, states⟩ := entry_schedule_relocated relocated scheduled
  rw [sameStarts, replay] at movedScheduled
  obtain rfl := Result.ok_injective movedScheduled
  obtain ⟨start, jump, loop⟩ := tail first rfl
  obtain ⟨movedStart, movedJump, movedLoop⟩ := movedTail second rfl
  exact ⟨entry, before, movedBefore, total, args, params, movedParams, first, second, start, movedStart,
    installed, movedInstalled, scheduled, by rwa [sameStarts], states, jump, movedJump, loop, movedLoop⟩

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

/-- A global atom emits the same constant after literal-arena relocation. -/
theorem const_atom_relocated {base delta atom : U32} {source shifted after movedAfter : FnLift}
    {value movedValue : ssa.ValId} (paired : RelatedStates base delta source shifted)
    (run : FnLift.const_atom_g source atom = ok (value, after))
    (movedRun : FnLift.const_atom_g shifted atom = ok (movedValue, movedAfter)) :
    movedValue = value ∧ RelatedStates base delta after movedAfter :=
  emit_constant_relocated (constant := .Atom atom) (relocated := .Atom atom)
    paired (fun _ => rfl) run movedRun

theorem small_constant_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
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

theorem related_register_slot {base delta : U32} {source shifted : FnLift}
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

private theorem read_value_ok {run : Result (ssa.ValId × FnLift)} {id : ssa.ValId}
    {after : FnLift}
    (read : (do
      let (v, s) ← run
      ok ((core.result.Result.Ok v : core.result.Result ssa.ValId CompileError), s)) = ok (.Ok id, after)) :
    run = ok (id, after) := by
  obtain ⟨⟨v, s⟩, success, tail⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective tail)
  obtain rfl := core.result.Result.Ok.inj same
  exact success

/-- Both successful reads of a production operand yield the same SSA ID.
New boxed nodes are appended identically and only references to them move.
The module literal map must point into the original prepared pool. -/
theorem read_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput} {operand : beam.BeamArg} {index : Usize}
    {id shiftedId : ssa.ValId}
    (state : RelatedStates base delta source shifted)
    (sameModule : input.mc = shiftedInput.mc)
    (prepared : ∀ i root, FnLift.lit_root source input i = ok root → root.val < base.val)
    (read : FnLift.read source input operand index = ok (.Ok id, after))
    (shiftedRead : FnLift.read shifted shiftedInput operand index = ok (.Ok shiftedId, shiftedAfter)) :
    shiftedId = id ∧ RelatedStates base delta after shiftedAfter := by
  have slots := related_register_slot state operand
  have ⟨slot, evaluated, withoutSlot⟩ := (bind_eq_ok _ _ _).mp (show Std.bind
    (FnLift.rid source operand) _ = _ from read)
  cases slot with
  | some slot => exact read_register_relocated state evaluated read shiftedRead
  | none =>
    have shiftedSlot := slots.symm.trans evaluated
    cases operand with
    | LiteralInt value => exact read_integer_relocated state read shiftedRead
    | FloatBits bits => exact read_boxed_float_relocated state read shiftedRead
    | LiteralRef localId =>
      simp only [FnLift.read, FnLift.rid, bind_ok] at read
      obtain ⟨root, rootBefore, read⟩ := (bind_eq_ok _ _ _).mp read
      have rootAfter : FnLift.lit_root shifted shiftedInput localId = ok root := by
        simpa only [FnLift.lit_root, ← sameModule] using rootBefore
      exact prepared_literal_read_relocated state rootBefore rootAfter (prepared _ _ rootBefore)
        (by simp only [FnLift.read, FnLift.rid, bind_ok, rootBefore]; exact read) shiftedRead
    | BigInt bytes =>
      simp only [FnLift.read, FnLift.rid, bind_ok] at read shiftedRead
      obtain ⟨node, encoded, read⟩ := (bind_eq_ok _ _ _).mp read
      rw [encoded, bind_ok] at shiftedRead
      obtain ⟨⟨lit, allocated⟩, pushed, read⟩ := (bind_eq_ok _ _ _).mp read
      obtain ⟨⟨movedLit, movedAllocated⟩, movedPushed, shiftedRead⟩ := (bind_eq_ok _ _ _).mp shiftedRead
      obtain ⟨related, constants⟩ := push_relocated state pushed movedPushed
      exact emit_constant_relocated (constant := .Literal lit) (relocated := .Literal movedLit)
        related constants (read_value_ok read) (read_value_ok shiftedRead)
    | Atom localId =>
      simp only [FnLift.read, FnLift.rid, lift, bind_ok, ← sameModule] at read shiftedRead
      obtain ⟨globalId, indexed, read⟩ := (bind_eq_ok _ _ _).mp read
      rw [indexed, bind_ok] at shiftedRead
      exact emit_constant_relocated (constant := .Atom globalId) (relocated := .Atom globalId)
        state (fun _ => rfl) (read_value_ok read) (read_value_ok shiftedRead)
    | Nil =>
      exact emit_constant_relocated (constant := .Nil) (relocated := .Nil) state (fun _ => rfl)
        (read_value_ok withoutSlot) (read_value_ok (by simp only [FnLift.read, shiftedSlot, bind_ok] at shiftedRead; exact shiftedRead))
    | Char c =>
      simp only [FnLift.read, FnLift.rid, lift, bind_ok] at read shiftedRead
      exact small_constant_relocated state (read_value_ok read) (read_value_ok shiftedRead)
    | Unsigned n =>
      simp only [FnLift.read, FnLift.rid, lift, bind_ok] at read shiftedRead
      split at read
      · obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp read
        cases Result.ok_injective impossible
      · rename_i fits
        simp only [ite_eq_right fits] at shiftedRead
        exact small_constant_relocated state (read_value_ok read) (read_value_ok shiftedRead)
    | _ =>
      obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp withoutSlot
      cases Result.ok_injective impossible

theorem prim1_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId} {ty : ssa.ValType}
    {fail : Option ssa.BlockId} {id shiftedId : ssa.ValId}
    (state : RelatedStates base delta source shifted)
    (run : FnLift.prim1 source op args ty fail = ok (id, after))
    (shiftedRun : FnLift.prim1 shifted op args ty fail = ok (shiftedId, shiftedAfter)) :
    shiftedId = id ∧ RelatedStates base delta after shiftedAfter := by
  unfold FnLift.prim1 at run shiftedRun
  obtain ⟨⟨value, assigned⟩, allocate, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨movedValue, movedAssigned⟩, movedAllocate, shiftedRun⟩ := (bind_eq_ok _ _ _).mp shiftedRun
  obtain ⟨rfl, ready⟩ := new_value_relocated state allocate movedAllocate
  obtain ⟨operation, create, run⟩ := (bind_eq_ok _ _ _).mp run
  change (do
    let opCode ← ssa.lift.result_primitive movedValue op args fail
    let out ← FnLift.emit movedAssigned opCode
    ok (movedValue, out)) = _ at shiftedRun
  rw [create] at shiftedRun
  change Std.bind (ok operation) _ = _ at shiftedRun
  rw [bind_ok] at shiftedRun
  obtain ⟨final, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨movedFinal, movedEmitted, shiftedRun⟩ := (bind_eq_ok _ _ _).mp shiftedRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective shiftedRun)
  obtain ⟨_, rfl, _⟩ := LiftControl.result_primitive_spec create
  exact ⟨rfl, emit_relocated ready (by rfl) emitted movedEmitted⟩

private abbrev ReadResult := Result (core.result.Result ssa.ValId CompileError × FnLift)

private def unboxRead (result : ReadResult) : ReadResult := do
  let (r, state) ← result
  let flow ← core.result.Result.Insts.CoreOpsTry.branch r
  match flow with
  | .Continue value =>
    let y ← lift (Std.Array.to_slice (Array.make 1#usize [value]))
    let args := alloc.slice.Slice.into_vec y
    let (v, after) ← FnLift.prim1 state .FloatUnbox args .F64 none
    ok (.Ok v, after)
  | .Break residual =>
    let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      ssa.ValId (core.convert.FromSame CompileError) residual
    ok (err, state)

private theorem unbox_read_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput} {operand : beam.BeamArg} {index : Usize} {id shiftedId : ssa.ValId}
    (state : RelatedStates base delta source shifted) (sameModule : input.mc = shiftedInput.mc)
    (prepared : ∀ i root, FnLift.lit_root source input i = ok root → root.val < base.val)
    (run : unboxRead (FnLift.read source input operand index) = ok (.Ok id, after))
    (shiftedRun : unboxRead (FnLift.read shifted shiftedInput operand index) = ok (.Ok shiftedId, shiftedAfter)) :
    shiftedId = id ∧ RelatedStates base delta after shiftedAfter := by
  have parts {input : LiftInput} {before after : FnLift} {v : ssa.ValId}
      (success : unboxRead (FnLift.read before input operand index) = ok (.Ok v, after)) :
      ∃ id state, FnLift.read before input operand index = ok (.Ok id, state) ∧
        FnLift.prim1 state .FloatUnbox (alloc.slice.Slice.into_vec
          (Std.Array.to_slice (Array.make 1#usize [id]))) .F64 none = ok (v, after) := by
    unfold unboxRead at success
    obtain ⟨⟨value, next⟩, read, success⟩ := (bind_eq_ok _ _ _).mp success
    cases value with
    | Ok id =>
      change (do
        let flow ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := CompileError) id)
        match flow with
        | .Continue value =>
          let y ← lift (Std.Array.to_slice (Array.make 1#usize [value]))
          let (v, after) ← FnLift.prim1 next .FloatUnbox (alloc.slice.Slice.into_vec y) .F64 none
          ok ((core.result.Result.Ok v : core.result.Result ssa.ValId CompileError), after)
        | .Break residual =>
          let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            ssa.ValId (core.convert.FromSame CompileError) residual
          ok (err, next)) = _ at success
      change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Ok (E := CompileError) id)) _ = _ at success
      rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at success
      change Std.bind (ok (Std.Array.to_slice (Array.make 1#usize [id]))) _ = _ at success
      rw [bind_ok] at success
      exact ⟨id, next, read, read_value_ok success⟩
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at success
  obtain ⟨value, _, read, unboxed⟩ := parts run
  obtain ⟨_, _, movedRead, movedUnboxed⟩ := parts shiftedRun
  obtain ⟨rfl, ready⟩ := read_relocated state sameModule prepared read movedRead
  exact prim1_relocated ready unboxed movedUnboxed

private def readFloatBits (state : FnLift) (bits : U64) : ReadResult := do
  let (value, assigned) ← FnLift.new_val state .F64
  let after ← FnLift.emit assigned (.ConstFloatBits value bits)
  ok (.Ok value, after)

private theorem read_float_bits_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {bits : U64} {id shiftedId : ssa.ValId} (state : RelatedStates base delta source shifted)
    (run : readFloatBits source bits = ok (.Ok id, after))
    (shiftedRun : readFloatBits shifted bits = ok (.Ok shiftedId, shiftedAfter)) :
    shiftedId = id ∧ RelatedStates base delta after shiftedAfter := by
  unfold readFloatBits at run shiftedRun
  obtain ⟨⟨value, assigned⟩, allocate, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨movedValue, movedAssigned⟩, movedAllocate, shiftedRun⟩ := (bind_eq_ok _ _ _).mp shiftedRun
  obtain ⟨rfl, ready⟩ := new_value_relocated state allocate movedAllocate
  obtain ⟨out, emit, doneRun⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨movedOut, movedEmit, movedDoneRun⟩ := (bind_eq_ok _ _ _).mp shiftedRun
  obtain ⟨equal, rfl⟩ := Prod.mk.inj (Result.ok_injective doneRun)
  obtain ⟨movedEqual, rfl⟩ := Prod.mk.inj (Result.ok_injective movedDoneRun)
  exact ⟨(core.result.Result.Ok.inj movedEqual).symm.trans (core.result.Result.Ok.inj equal),
    emit_relocated ready (by rfl) emit movedEmit⟩

/-- Unboxed operand reads preserve the relocation invariant as well.
Literal-reference reads consult the same prepared node before deciding
whether to emit raw bits or unbox a boxed value. -/
theorem read_unboxed_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput} {operand : beam.BeamArg} {index : Usize} {id shiftedId : ssa.ValId}
    {extra : List ssa.LitNode}
    (state : RelatedStates base delta source shifted)
    (sameModule : input.mc = shiftedInput.mc)
    (prefixEq : shiftedInput.lits.val = input.lits.val ++ extra)
    (baseEq : base.val = input.lits.val.length)
    (prepared : ∀ i root, FnLift.lit_root source input i = ok root → root.val < base.val)
    (run : FnLift.read_f source input operand index = ok (.Ok id, after))
    (shiftedRun : FnLift.read_f shifted shiftedInput operand index = ok (.Ok shiftedId, shiftedAfter)) :
    shiftedId = id ∧ RelatedStates base delta after shiftedAfter := by
  cases operand
  all_goals try exact unbox_read_relocated state sameModule prepared run shiftedRun
  case FloatBits bits => exact read_float_bits_relocated state run shiftedRun
  case FReg register =>
    simp only [FnLift.read_f] at run shiftedRun
    obtain ⟨slot, evaluated, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [← related_register_slot state (.FReg register), evaluated, bind_ok] at shiftedRun
    cases slot with
    | none =>
      obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective impossible
    | some slot =>
      apply read_register_relocated state evaluated
      · simpa only [FnLift.read, evaluated, bind_ok] using run
      · simpa only [FnLift.read, ← related_register_slot state (.FReg register), evaluated, bind_ok] using shiftedRun
  case LiteralRef localId =>
    simp only [FnLift.read_f] at run shiftedRun
    obtain ⟨root, rootRead, run⟩ := (bind_eq_ok _ _ _).mp run
    have rootAfter : FnLift.lit_root shifted shiftedInput localId = ok root := by
      simpa only [FnLift.lit_root, ← sameModule] using rootRead
    rw [rootAfter, bind_ok] at shiftedRun
    obtain ⟨node, nodeRead, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [prepared_literal_lookup source shifted input shiftedInput prefixEq (baseEq ▸ prepared _ _ rootRead),
      nodeRead, bind_ok] at shiftedRun
    cases node <;> dsimp only at run shiftedRun <;> simp only [bind_ok] at run shiftedRun
    all_goals (first | exact read_float_bits_relocated state run shiftedRun |
      exact unbox_read_relocated state sameModule prepared run shiftedRun)

private abbrev ReadListCursor := FnLift × alloc.vec.Vec ssa.ValId × Usize
private abbrev ReadListResult := core.result.Result (alloc.vec.Vec ssa.ValId) CompileError × FnLift

private def readListBody (input : LiftInput) (operands : Slice beam.BeamArg) (index : Usize)
    (cursor : ReadListCursor) : Result (ControlFlow ReadListCursor ReadListResult) :=
  FnLift.read_list_loop.body input.atoms input.extra input.m input.mc input.lits operands index
    cursor.1 cursor.2.1 cursor.2.2

private theorem read_list_iteration {input : LiftInput} {operands : Slice beam.BeamArg}
    {index k : Usize} {state : FnLift} {values : alloc.vec.Vec ssa.ValId} {out}
    (inside : k < Slice.len operands)
    (run : readListBody input operands index (state, values, k) = ok out) :
    (∃ (operand : beam.BeamArg) (v : ssa.ValId) (after : FnLift)
      (written : alloc.vec.Vec ssa.ValId) (next : Usize),
      Slice.index_usize operands k = ok operand ∧
      FnLift.read state input operand index = ok (.Ok v, after) ∧
      alloc.vec.Vec.push values v = ok written ∧ k + 1#usize = ok next ∧
      out = .cont (after, written, next)) ∨ ∃ err after, out = .done (.Err err, after) := by
  simp only [readListBody, FnLift.read_list_loop.body, ite_eq_left inside] at run
  obtain ⟨operand, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨result, after⟩, lifted, run⟩ := (bind_eq_ok _ _ _).mp run
  cases result with
  | Ok value =>
    change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok (E := CompileError) value)) _ = _ at run
    rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨written, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨next, advanced, run⟩ := (bind_eq_ok _ _ _).mp run
    exact .inl ⟨operand, value, after, written, next, read, lifted, pushed, advanced, (Result.ok_injective run).symm⟩
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
    exact .inr ⟨err, after, run.symm⟩

/-- The production read-list loop returns the same ordered SSA arguments
and rebase-related states, including when multiple entries allocate literals. -/
theorem read_list_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput} {operands : Slice beam.BeamArg} {index : Usize}
    {values shiftedValues : alloc.vec.Vec ssa.ValId}
    (state : RelatedStates base delta source shifted) (sameModule : input.mc = shiftedInput.mc)
    (prepared : ∀ i root, FnLift.lit_root source input i = ok root → root.val < base.val)
    (run : FnLift.read_list source input operands index = ok (.Ok values, after))
    (shiftedRun : FnLift.read_list shifted shiftedInput operands index = ok (.Ok shiftedValues, shiftedAfter)) :
    shiftedValues = values ∧ RelatedStates base delta after shiftedAfter := by
  let right := readListBody shiftedInput operands index
  let invariant (cursor : ReadListCursor) := ∃ s, RelatedStates base delta cursor.1 s ∧
    loop right (s, cursor.2.1, cursor.2.2) = ok (.Ok shiftedValues, shiftedAfter)
  let post (out : ReadListResult) := match out.1 with
    | .Ok items => shiftedValues = items ∧ RelatedStates base delta out.2 shiftedAfter
    | .Err _ => True
  have roots (s : FnLift) (i root : U32) (atRoot : FnLift.lit_root s input i = ok root) :
      root.val < base.val := prepared i root (by simpa only [FnLift.lit_root] using atRoot)
  change loop (readListBody input operands index) _ = _ at run
  change loop right _ = _ at shiftedRun
  exact loop_success (readListBody input operands index) invariant post
    (by
      rintro ⟨s, accumulated, k⟩ next ⟨moved, related, movedLoop⟩ one
      by_cases inside : k < Slice.len operands
      · rcases read_list_iteration inside one with
          ⟨operand, value, s', written, k', indexed, read, wrote, advanced, eq⟩ | ⟨_, _, no⟩
        · obtain rfl := ControlFlow.cont.inj eq
          rw [loop.eq_1] at movedLoop
          obtain ⟨flow, movedStep, movedLoop⟩ := (bind_eq_ok _ _ _).mp movedLoop
          change readListBody shiftedInput operands index (moved, accumulated, k) = ok flow at movedStep
          rcases read_list_iteration inside movedStep with
            ⟨a, v, moved', written', j', indexed', read', wrote', advanced', rfl⟩ | ⟨_, _, rfl⟩
          · obtain rfl := Result.ok_injective (indexed'.symm.trans indexed)
            obtain ⟨rfl, stillRelated⟩ := read_relocated related sameModule (roots _) read read'
            obtain rfl := Result.ok_injective (wrote'.symm.trans wrote)
            obtain rfl := Result.ok_injective (advanced'.symm.trans advanced)
            exact ⟨moved', stillRelated, movedLoop⟩
          · cases Result.ok_injective movedLoop
        · cases no
      · simp [readListBody, FnLift.read_list_loop.body, inside] at one)
    (by
      rintro ⟨s, accumulated, k⟩ result ⟨moved, related, movedLoop⟩ one
      by_cases inside : k < Slice.len operands
      · rcases read_list_iteration inside one with ⟨_, _, _, _, _, _, _, _, _, impossible⟩ | ⟨_, _, eq⟩
        · cases impossible
        · obtain rfl := ControlFlow.done.inj eq
          trivial
      · have finished : right (moved, accumulated, k) = ok (.done (.Ok accumulated, moved)) := by
          simp [right, readListBody, FnLift.read_list_loop.body, inside]
        change loop right (moved, accumulated, k) = _ at movedLoop
        rw [loop.eq_1, finished, bind_ok] at movedLoop
        obtain ⟨argEq, rfl⟩ := Prod.mk.inj (Result.ok_injective movedLoop)
        simp [readListBody, FnLift.read_list_loop.body, inside] at one
        obtain rfl := one
        exact ⟨(core.result.Result.Ok.inj argEq).symm, related⟩)
    _ _ ⟨shifted, state, shiftedRun⟩ run

private theorem move_lift_parts {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {instruction : beam.BeamInstr}
    (found : input.m.code.val[index.val]? = some instruction)
    (opcode : instruction.opcode = 64#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ (src dst : beam.BeamArg) (readState : FnLift) (value : ssa.ValId),
      instruction.args.val[0]? = some src ∧ instruction.args.val[1]? = some dst ∧
      FnLift.read state input src index = ok (.Ok value, readState) ∧
      FnLift.write readState input dst value index = ok (.Ok (), after) ∧ skip = 0#usize := by
  have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok instruction := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, found]
  unfold FnLift.lift_instr at run
  rw [indexed, bind_ok, opcode] at run
  obtain ⟨src, srcRead, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨value, readState⟩, reading, run⟩ := (bind_eq_ok _ _ _).mp run
  cases value with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
  | Ok value =>
    change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok (E := CompileError) value)) _ = _ at run
    rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨dst, dstRead, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨result, output⟩, writing, run⟩ := (bind_eq_ok _ _ _).mp run
    cases result with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
    | Ok trivialResult =>
      cases trivialResult
      have srcAt : instruction.args.val[0]? = some src := by
        obtain ⟨inside, indexed⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ srcRead
        rw [indexed]
        exact List.getElem?_eq_getElem inside
      have dstAt : instruction.args.val[1]? = some dst := by
        obtain ⟨inside, indexed⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ dstRead
        rw [indexed]
        exact List.getElem?_eq_getElem inside
      simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨same, rfl⟩ := run
      exact ⟨src, dst, readState, value, srcAt, dstAt, reading, writing, same.symm⟩

/-- The real MOVE dispatch commutes with relocation for any readable
source operand, including freshly allocated boxed numbers. -/
theorem move_dispatch_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput} {index block skip shiftedSkip : Usize} {instruction : beam.BeamInstr}
    (state : RelatedStates base delta source shifted) (sameCode : input.m = shiftedInput.m)
    (sameModule : input.mc = shiftedInput.mc)
    (prepared : ∀ i root, FnLift.lit_root source input i = ok root → root.val < base.val)
    (found : input.m.code.val[index.val]? = some instruction) (opcode : instruction.opcode = 64#u16)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (shiftedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok shiftedSkip, shiftedAfter)) :
    shiftedSkip = skip ∧ RelatedStates base delta after shiftedAfter := by
  obtain ⟨src, dst, readState, value, srcAt, dstAt, read, write, rfl⟩ := move_lift_parts found opcode run
  obtain ⟨src', dst', movedReadState, movedValue, srcAt', dstAt', movedRead, movedWrite, rfl⟩ :=
    move_lift_parts (sameCode ▸ found) opcode shiftedRun
  obtain rfl := Option.some.inj (srcAt'.symm.trans srcAt)
  obtain rfl := Option.some.inj (dstAt'.symm.trans dstAt)
  obtain ⟨rfl, related⟩ := read_relocated state sameModule prepared read movedRead
  exact ⟨rfl, write_register_relocated related write movedWrite⟩

theorem tuple_lift_parts {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {instruction : beam.BeamInstr}
    (found : input.m.code.val[index.val]? = some instruction)
    (opcode : instruction.opcode = 164#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ elements dst operands values readState value allocated instr emitted,
      Slice.index_usize (alloc.vec.Vec.deref instruction.args) 1#usize = ok elements ∧
      Slice.index_usize (alloc.vec.Vec.deref instruction.args) 0#usize = ok dst ∧
      BeamcCore.Lift.ssa.lift.list_of elements = ok operands ∧
      FnLift.read_list state input operands index = ok (.Ok values, readState) ∧
      FnLift.new_val readState .Term = ok (value, allocated) ∧
      ssa.lift.make_tuple_instr value values = ok instr ∧
      FnLift.emit allocated instr = ok emitted ∧
      FnLift.write emitted input dst value index = ok (.Ok (), after) ∧ skip = 0#usize := by
  have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok instruction := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, found]
  unfold FnLift.lift_instr at run
  rw [indexed, bind_ok, opcode] at run
  obtain ⟨⟨result, output⟩, data, run⟩ := (bind_eq_ok _ _ _).mp run
  cases result with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
  | Ok value =>
    cases value
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨sameSkip, rfl⟩ := run
    change (do
      let elements ← Slice.index_usize (alloc.vec.Vec.deref instruction.args) 1#usize
      let operands ← BeamcCore.Lift.ssa.lift.list_of elements
      let (result, readState) ← FnLift.read_list state input operands index
      let readFlow ← core.result.Result.Insts.CoreOpsTry.branch result
      match readFlow with
      | .Continue values =>
        let (value, allocated) ← FnLift.new_val readState .Term
        let instr ← ssa.lift.make_tuple_instr value values
        let emitted ← FnLift.emit allocated instr
        let dst ← Slice.index_usize (alloc.vec.Vec.deref instruction.args) 0#usize
        let (result, final) ← FnLift.write emitted input dst value index
        let writeFlow ← core.result.Result.Insts.CoreOpsTry.branch result
        match writeFlow with
        | .Continue _ => ok (core.result.Result.Ok (), final)
        | .Break residual =>
          let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame CompileError) residual
          ok (err, final)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame CompileError) residual
        ok (err, readState)) = _ at data
    obtain ⟨elements, elementsAt, data⟩ := (bind_eq_ok _ _ _).mp data
    obtain ⟨operands, decoded, data⟩ := (bind_eq_ok _ _ _).mp data
    obtain ⟨⟨readResult, readState⟩, read, data⟩ := (bind_eq_ok _ _ _).mp data
    cases readResult with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at data
    | Ok values =>
      change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Ok (E := CompileError) values)) _ = _ at data
      rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at data
      obtain ⟨⟨value, allocated⟩, allocate, data⟩ := (bind_eq_ok _ _ _).mp data
      obtain ⟨instr, built, data⟩ := (bind_eq_ok _ _ _).mp data
      obtain ⟨emitted, emit, data⟩ := (bind_eq_ok _ _ _).mp data
      obtain ⟨dst, dstAt, data⟩ := (bind_eq_ok _ _ _).mp data
      obtain ⟨⟨writeResult, final⟩, write, data⟩ := (bind_eq_ok _ _ _).mp data
      cases writeResult with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at data
      | Ok value =>
        cases value
        simp [core.result.Result.Insts.CoreOpsTry.branch] at data
        subst final
        exact ⟨elements, dst, operands, values, readState, _, allocated, instr, emitted, elementsAt,
          dstAt, decoded, read, allocate, built, emit, write, sameSkip.symm⟩

/-- The real tuple-construction dispatch preserves the order of elements and
commutes with relocation, including when reading the elements appends literals. -/
theorem tuple_dispatch_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput} {index block skip shiftedSkip : Usize} {instruction : beam.BeamInstr}
    (state : RelatedStates base delta source shifted) (sameCode : input.m = shiftedInput.m)
    (sameModule : input.mc = shiftedInput.mc)
    (prepared : ∀ i root, FnLift.lit_root source input i = ok root → root.val < base.val)
    (found : input.m.code.val[index.val]? = some instruction) (opcode : instruction.opcode = 164#u16)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (shiftedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok shiftedSkip, shiftedAfter)) :
    shiftedSkip = skip ∧ RelatedStates base delta after shiftedAfter := by
  obtain ⟨elements, dst, operands, values, readState, value, allocated, instr, emitted,
    elementsAt, dstAt, decoded, read, allocate, built, emit, write, rfl⟩ := tuple_lift_parts found opcode run
  obtain ⟨movedElements, movedDst, movedOperands, movedValues, movedReadState, movedValue, movedAllocated,
    movedInstr, movedEmitted, movedElementsAt, movedDstAt, movedDecoded, movedRead, movedAllocate,
    movedBuilt, movedEmit, movedWrite, rfl⟩ := tuple_lift_parts (sameCode ▸ found) opcode shiftedRun
  obtain rfl := Result.ok_injective (movedElementsAt.symm.trans elementsAt)
  obtain rfl := Result.ok_injective (movedDstAt.symm.trans dstAt)
  obtain rfl := Result.ok_injective (movedDecoded.symm.trans decoded)
  obtain ⟨rfl, readRelated⟩ := read_list_relocated state sameModule prepared read movedRead
  obtain ⟨rfl, allocatedRelated⟩ := new_value_relocated readRelated allocate movedAllocate
  have instrEq : movedInstr = instr := Result.ok_injective (movedBuilt.symm.trans built)
  subst movedInstr
  have fixed : RebasedInstr base delta instr instr := by
    simp [ssa.lift.make_tuple_instr] at built
    subst instr
    rfl
  exact ⟨rfl, write_register_relocated (emit_relocated allocatedRelated fixed emit movedEmit) write movedWrite⟩

set_option maxHeartbeats 800000 in
theorem cons_lift_parts {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {instruction : beam.BeamInstr}
    (found : input.m.code.val[index.val]? = some instruction)
    (opcode : instruction.opcode = 69#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ (head tail dst : beam.BeamArg) (first second : FnLift) (headId tailId value : ssa.ValId)
      (allocated emitted : FnLift),
      Slice.index_usize (alloc.vec.Vec.deref instruction.args) 0#usize = ok head ∧
      Slice.index_usize (alloc.vec.Vec.deref instruction.args) 1#usize = ok tail ∧
      Slice.index_usize (alloc.vec.Vec.deref instruction.args) 2#usize = ok dst ∧
      FnLift.read state input head index = ok (.Ok headId, first) ∧
      FnLift.read first input tail index = ok (.Ok tailId, second) ∧
      FnLift.new_val second .Term = ok (value, allocated) ∧
      FnLift.emit allocated (.MakeCons value headId tailId) = ok emitted ∧
      FnLift.write emitted input dst value index = ok (.Ok (), after) ∧ skip = 0#usize := by
  have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok instruction := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, found]
  unfold FnLift.lift_instr at run
  rw [indexed, bind_ok, opcode] at run
  obtain ⟨⟨result, output⟩, data, done⟩ := (bind_eq_ok _ _ _).mp run
  cases result with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at done
  | Ok result =>
    cases result
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at done
    obtain ⟨eqSkip, rfl⟩ := done
    simp only [FnLift.lift_data] at data
    obtain ⟨head, headAt, data⟩ := (bind_eq_ok _ _ _).mp data
    obtain ⟨⟨r, first⟩, headRead, data⟩ := (bind_eq_ok _ _ _).mp data
    cases r with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at data
    | Ok headId =>
      change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Ok (E := CompileError) headId)) _ = _ at data
      rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at data
      obtain ⟨tail, tailAt, data⟩ := (bind_eq_ok _ _ _).mp data
      obtain ⟨⟨r, second⟩, tailRead, data⟩ := (bind_eq_ok _ _ _).mp data
      cases r with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at data
      | Ok tailId =>
        change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
          (core.result.Result.Ok (E := CompileError) tailId)) _ = _ at data
        rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at data
        obtain ⟨⟨value, allocated⟩, alloc, data⟩ := (bind_eq_ok _ _ _).mp data
        obtain ⟨emitted, emit, data⟩ := (bind_eq_ok _ _ _).mp data
        obtain ⟨dst, dstAt, data⟩ := (bind_eq_ok _ _ _).mp data
        obtain ⟨⟨r, final⟩, write, data⟩ := (bind_eq_ok _ _ _).mp data
        cases r with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at data
        | Ok written =>
          cases written
          simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at data
          subst final
          exact ⟨head, tail, dst, first, second, headId, tailId, value, allocated, emitted,
            headAt, tailAt, dstAt, headRead, tailRead, alloc, emit, write, eqSkip.symm⟩

/-- Production cons construction relocates both reads, including when either
operand appends a boxed literal, and keeps the resulting SSA IDs. -/
theorem cons_dispatch_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput} {index block skip movedSkip : Usize} {instruction : beam.BeamInstr}
    (related : RelatedStates base delta source shifted) (sameCode : input.m = shiftedInput.m)
    (sameModule : input.mc = shiftedInput.mc)
    (prepared : ∀ i root, FnLift.lit_root source input i = ok root → root.val < base.val)
    (found : input.m.code.val[index.val]? = some instruction) (opcode : instruction.opcode = 69#u16)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok movedSkip, shiftedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after shiftedAfter := by
  obtain ⟨head, tail, dst, first, second, headId, tailId, value, allocated, emitted, headAt,
    tailAt, dstAt, headRead, tailRead, alloc, emit, write, rfl⟩ := cons_lift_parts found opcode run
  obtain ⟨mHead, mTail, mDst, mFirst, mSecond, mHeadId, mTailId, mValue, mAllocated, mEmitted,
    mHeadAt, mTailAt, mDstAt, mHeadRead, mTailRead, mAlloc, mEmit, mWrite, rfl⟩ :=
    cons_lift_parts (sameCode ▸ found) opcode movedRun
  obtain rfl := Result.ok_injective (mHeadAt.symm.trans headAt)
  obtain rfl := Result.ok_injective (mTailAt.symm.trans tailAt)
  obtain rfl := Result.ok_injective (mDstAt.symm.trans dstAt)
  obtain ⟨rfl, firstRelated⟩ := read_relocated related sameModule prepared headRead mHeadRead
  obtain ⟨rfl, secondRelated⟩ := read_relocated firstRelated sameModule prepared tailRead mTailRead
  obtain ⟨rfl, values⟩ := new_value_relocated secondRelated alloc mAlloc
  exact ⟨rfl, write_register_relocated (emit_relocated values (by rfl) emit mEmit) write mWrite⟩

theorem cons_projection_parts {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {instruction : beam.BeamInstr} {head : Bool}
    (found : input.m.code.val[index.val]? = some instruction)
    (opcode : instruction.opcode = (if head then 162#u16 else 163#u16))
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ src dst readState value id allocated emitted,
      Slice.index_usize (alloc.vec.Vec.deref instruction.args) 0#usize = ok src ∧
      Slice.index_usize (alloc.vec.Vec.deref instruction.args) 1#usize = ok dst ∧
      FnLift.read state input src index = ok (.Ok value, readState) ∧
      FnLift.new_val readState .Term = ok (id, allocated) ∧
      FnLift.emit allocated (if head then .ConsHead id value else .ConsTail id value) = ok emitted ∧
      FnLift.write emitted input dst id index = ok (.Ok (), after) ∧ skip = 0#usize := by
  have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok instruction := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, found]
  let operands := alloc.vec.Vec.deref instruction.args
  have dispatch : FnLift.lift_instr state input index block = (do
      let (result, next) ← FnLift.lift_data state input operands instruction.opcode index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch result
      match flow with
      | .Continue _ => ok (.Ok 0#usize, next)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame CompileError) residual
        ok (err, next)) := by
    unfold FnLift.lift_instr
    rw [indexed, bind_ok, opcode]
    cases head <;> rfl
  rw [dispatch] at run
  obtain ⟨⟨result, next⟩, data, done⟩ := (bind_eq_ok _ _ _).mp run
  cases result with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at done
  | Ok finished =>
    cases finished
    simp [core.result.Result.Insts.CoreOpsTry.branch] at done
    obtain ⟨skipEq, rfl⟩ := done
    have body : (do
        let src ← Slice.index_usize operands 0#usize
        let (res, readState) ← FnLift.read state input src index
        let flow ← core.result.Result.Insts.CoreOpsTry.branch res
        match flow with
        | .Continue value =>
          let (id, allocated) ← FnLift.new_val readState .Term
          let emitted ← FnLift.emit allocated (if head then .ConsHead id value else .ConsTail id value)
          let dst ← Slice.index_usize operands 1#usize
          let (res, final) ← FnLift.write emitted input dst id index
          let flow ← core.result.Result.Insts.CoreOpsTry.branch res
          match flow with
          | .Continue _ => ok (core.result.Result.Ok (E := CompileError) (), final)
          | .Break residual =>
            let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame CompileError) residual
            ok (err, final)
        | .Break residual =>
          let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame CompileError) residual
          ok (err, readState)) = ok (.Ok (), next) := by
      rw [opcode] at data
      cases head
      · simp only [Bool.false_eq_true, ite_false] at data ⊢
        simp [FnLift.lift_data, BeamcCore.Lift.beam.opcodes.OP_GET_HD,
          ssa.lift.cons_element_instr, lift, bind_ok] at data
        exact data
      · simp only [ite_true] at data ⊢
        simp [FnLift.lift_data, BeamcCore.Lift.beam.opcodes.OP_GET_HD,
          ssa.lift.cons_element_instr, lift, bind_ok] at data
        exact data
    obtain ⟨src, srcAt, body⟩ := (bind_eq_ok _ _ _).mp body
    obtain ⟨⟨readResult, readState⟩, read, body⟩ := (bind_eq_ok _ _ _).mp body
    cases readResult with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at body
    | Ok value =>
      change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Ok (E := CompileError) value)) _ = _ at body
      rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at body
      obtain ⟨⟨id, allocated⟩, allocate, body⟩ := (bind_eq_ok _ _ _).mp body
      obtain ⟨emitted, emit, body⟩ := (bind_eq_ok _ _ _).mp body
      obtain ⟨dst, dstAt, body⟩ := (bind_eq_ok _ _ _).mp body
      obtain ⟨⟨result, final⟩, write, body⟩ := (bind_eq_ok _ _ _).mp body
      cases result with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at body
      | Ok finished =>
        cases finished
        simp [core.result.Result.Insts.CoreOpsTry.branch] at body
        subst final
        exact ⟨src, dst, readState, value, id, allocated, emitted, srcAt, dstAt, read, allocate, emit,
          write, skipEq.symm⟩

/-- Production `GET_HD` and `GET_TL` relocate their source read and retain
the fresh SSA ID, including when the source is a materialized literal. -/
theorem cons_projection_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput} {index block skip movedSkip : Usize}
    {instruction : beam.BeamInstr} {head : Bool}
    (related : RelatedStates base delta source shifted) (sameCode : input.m = shiftedInput.m)
    (sameModule : input.mc = shiftedInput.mc)
    (prepared : ∀ i root, FnLift.lit_root source input i = ok root → root.val < base.val)
    (found : input.m.code.val[index.val]? = some instruction)
    (opcode : instruction.opcode = (if head then 162#u16 else 163#u16))
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok movedSkip, shiftedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after shiftedAfter := by
  obtain ⟨src, dst, _, _, _, _, _, srcAt, dstAt, read, allocated, emit, write, rfl⟩ :=
    cons_projection_parts found opcode run
  obtain ⟨movedSrc, movedDst, _, _, _, _, _, movedSrcAt, movedDstAt, movedRead, movedAllocated,
    movedEmit, movedWrite, rfl⟩ := cons_projection_parts (sameCode ▸ found) opcode movedRun
  obtain rfl := Result.ok_injective (movedSrcAt.symm.trans srcAt)
  obtain rfl := Result.ok_injective (movedDstAt.symm.trans dstAt)
  obtain ⟨rfl, reads⟩ := read_relocated related sameModule prepared read movedRead
  obtain ⟨rfl, fresh⟩ := new_value_relocated reads allocated movedAllocated
  exact ⟨rfl, write_register_relocated
    (emit_relocated fresh (by split <;> rfl) emit movedEmit) write movedWrite⟩

theorem tuple_projection_parts {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {instruction : beam.BeamInstr}
    (found : input.m.code.val[index.val]? = some instruction)
    (opcode : instruction.opcode = 66#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ src field dst readState value id allocated emitted offset,
      Slice.index_usize (alloc.vec.Vec.deref instruction.args) 0#usize = ok src ∧
      Slice.index_usize (alloc.vec.Vec.deref instruction.args) 1#usize = ok field ∧
      Slice.index_usize (alloc.vec.Vec.deref instruction.args) 2#usize = ok dst ∧
      BeamcCore.Lift.ssa.lift.uval field = ok offset ∧
      FnLift.read state input src index = ok (.Ok value, readState) ∧
      FnLift.new_val readState .Term = ok (id, allocated) ∧
      FnLift.emit allocated (.TupleGet id value (UScalar.cast .U32 offset)) = ok emitted ∧
      FnLift.write emitted input dst id index = ok (.Ok (), after) ∧ skip = 0#usize := by
  have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok instruction := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, found]
  rw [FnLift.lift_instr, indexed, bind_ok, opcode] at run
  change (do
    let (result, next) ← FnLift.lift_data state input (alloc.vec.Vec.deref instruction.args) 66#u16 index
    let flow ← core.result.Result.Insts.CoreOpsTry.branch result
    match flow with
    | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
    | .Break residual =>
      let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Usize (core.convert.FromSame CompileError) residual
      ok (err, next)) = _ at run
  obtain ⟨⟨result, next⟩, data, done⟩ := (bind_eq_ok _ _ _).mp run
  cases result with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at done
  | Ok finished =>
    cases finished
    simp [core.result.Result.Insts.CoreOpsTry.branch] at done
    obtain ⟨skipEq, rfl⟩ := done
    simp only [FnLift.lift_data] at data
    obtain ⟨src, srcAt, data⟩ := (bind_eq_ok _ _ _).mp data
    obtain ⟨⟨readResult, readState⟩, read, data⟩ := (bind_eq_ok _ _ _).mp data
    cases readResult with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at data
    | Ok value =>
      change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Ok (E := CompileError) value)) _ = _ at data
      rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at data
      obtain ⟨⟨id, allocated⟩, allocate, data⟩ := (bind_eq_ok _ _ _).mp data
      obtain ⟨field, fieldAt, data⟩ := (bind_eq_ok _ _ _).mp data
      obtain ⟨offset, decoded, data⟩ := (bind_eq_ok _ _ _).mp data
      simp only [lift, bind_ok, ssa.lift.tuple_element_instr] at data
      obtain ⟨emitted, emit, data⟩ := (bind_eq_ok _ _ _).mp data
      obtain ⟨dst, dstAt, data⟩ := (bind_eq_ok _ _ _).mp data
      obtain ⟨⟨result, final⟩, write, data⟩ := (bind_eq_ok _ _ _).mp data
      cases result with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at data
      | Ok finished =>
        cases finished
        simp [core.result.Result.Insts.CoreOpsTry.branch] at data
        subst final
        exact ⟨src, field, dst, readState, value, id, allocated, emitted, offset,
          srcAt, fieldAt, dstAt, decoded, read, allocate, emit, write, skipEq.symm⟩

/-- Both successful `GET_TUPLE_ELEMENT` dispatches emit the same field and
SSA IDs after relocating a potentially materialized tuple operand. -/
theorem tuple_projection_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput} {index block skip movedSkip : Usize}
    {instruction : beam.BeamInstr}
    (related : RelatedStates base delta source shifted) (sameCode : input.m = shiftedInput.m)
    (sameModule : input.mc = shiftedInput.mc)
    (prepared : ∀ i root, FnLift.lit_root source input i = ok root → root.val < base.val)
    (found : input.m.code.val[index.val]? = some instruction) (opcode : instruction.opcode = 66#u16)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok movedSkip, shiftedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after shiftedAfter := by
  obtain ⟨_, _, _, _, _, _, _, _, _, src, field, dst, decoded, read, allocated, emit, write, rfl⟩ :=
    tuple_projection_parts found opcode run
  obtain ⟨_, _, _, _, _, _, _, _, _, mSrc, mField, mDst, mDecoded, mRead, mAllocated, mEmit, mWrite, rfl⟩ :=
    tuple_projection_parts (sameCode ▸ found) opcode movedRun
  obtain rfl := Result.ok_injective (mSrc.symm.trans src)
  obtain rfl := Result.ok_injective (mField.symm.trans field)
  obtain rfl := Result.ok_injective (mDst.symm.trans dst)
  obtain rfl := Result.ok_injective (mDecoded.symm.trans decoded)
  obtain ⟨rfl, reads⟩ := read_relocated related sameModule prepared read mRead
  obtain ⟨rfl, fresh⟩ := new_value_relocated reads allocated mAllocated
  exact ⟨rfl, write_register_relocated (emit_relocated fresh (by rfl) emit mEmit) write mWrite⟩

theorem get_list_parts {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {instruction : beam.BeamInstr}
    (found : input.m.code.val[index.val]? = some instruction)
    (opcode : instruction.opcode = 65#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ src hd tl readState value h t hAlloc tAlloc hEmit tEmit hWrite,
      Slice.index_usize (alloc.vec.Vec.deref instruction.args) 0#usize = ok src ∧
      Slice.index_usize (alloc.vec.Vec.deref instruction.args) 1#usize = ok hd ∧
      Slice.index_usize (alloc.vec.Vec.deref instruction.args) 2#usize = ok tl ∧
      FnLift.read state input src index = ok (.Ok value, readState) ∧
      FnLift.new_val readState .Term = ok (h, hAlloc) ∧
      FnLift.new_val hAlloc .Term = ok (t, tAlloc) ∧
      FnLift.emit tAlloc (.ConsHead h value) = ok hEmit ∧
      FnLift.emit hEmit (.ConsTail t value) = ok tEmit ∧
      FnLift.write tEmit input hd h index = ok (.Ok (), hWrite) ∧
      FnLift.write hWrite input tl t index = ok (.Ok (), after) ∧ skip = 0#usize := by
  rw [FnLift.lift_instr, LiftRegisters.indexed_of_getElem? _ index instruction found, bind_ok, opcode] at run
  change (do
    let (result, next) ← FnLift.lift_data state input (alloc.vec.Vec.deref instruction.args) 65#u16 index
    let flow ← core.result.Result.Insts.CoreOpsTry.branch result
    match flow with
    | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
    | .Break residual =>
      let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Usize (core.convert.FromSame CompileError) residual
      ok (err, next)) = _ at run
  obtain ⟨⟨result, next⟩, data, done⟩ := (bind_eq_ok _ _ _).mp run
  cases result with
  | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at done
  | Ok finished =>
    cases finished
    simp [core.result.Result.Insts.CoreOpsTry.branch] at done
    obtain ⟨skipEq, rfl⟩ := done
    simp only [FnLift.lift_data] at data
    obtain ⟨src, srcAt, data⟩ := (bind_eq_ok _ _ _).mp data
    obtain ⟨⟨result, readState⟩, read, data⟩ := (bind_eq_ok _ _ _).mp data
    cases result with
    | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at data
    | Ok value =>
      change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Ok (E := CompileError) value)) _ = _ at data
      rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at data
      obtain ⟨⟨h, hAlloc⟩, headVal, data⟩ := (bind_eq_ok _ _ _).mp data
      obtain ⟨⟨t, tAlloc⟩, tailVal, data⟩ := (bind_eq_ok _ _ _).mp data
      obtain ⟨hEmit, emitHead, data⟩ := (bind_eq_ok _ _ _).mp data
      obtain ⟨tEmit, emitTail, data⟩ := (bind_eq_ok _ _ _).mp data
      obtain ⟨hd, headDst, data⟩ := (bind_eq_ok _ _ _).mp data
      obtain ⟨⟨wroteHead, hWrite⟩, headWrite, data⟩ := (bind_eq_ok _ _ _).mp data
      cases wroteHead with
      | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at data
      | Ok finished =>
        cases finished
        change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
          (core.result.Result.Ok (E := CompileError) ())) _ = _ at data
        rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at data
        obtain ⟨tl, tailDst, data⟩ := (bind_eq_ok _ _ _).mp data
        obtain ⟨⟨wroteTail, final⟩, tailWrite, data⟩ := (bind_eq_ok _ _ _).mp data
        cases wroteTail with
        | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at data
        | Ok finished =>
          cases finished
          simp [core.result.Result.Insts.CoreOpsTry.branch] at data
          subst final
          exact ⟨src, hd, tl, readState, value, h, t, hAlloc, tAlloc, hEmit, tEmit, hWrite,
            srcAt, headDst, tailDst, read, headVal, tailVal, emitHead, emitTail, headWrite, tailWrite, skipEq.symm⟩

/-- The paired production `GET_LIST` reads may append literal nodes before
both runs emit the head and tail with the same SSA names. The destination
writes keep their production order, even when the registers alias. -/
theorem get_list_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input movedInput : LiftInput} {index block skip movedSkip : Usize} {instruction : beam.BeamInstr}
    (related : RelatedStates base delta source shifted) (sameCode : input.m = movedInput.m)
    (sameModule : input.mc = movedInput.mc)
    (prepared : ∀ i root, FnLift.lit_root source input i = ok root → root.val < base.val)
    (found : input.m.code.val[index.val]? = some instruction) (opcode : instruction.opcode = 65#u16)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (other : FnLift.lift_instr shifted movedInput index block = ok (.Ok movedSkip, movedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after movedAfter := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, src, hd, tl, read, hVal, tVal, hEmit, tEmit, hWrite, tWrite, rfl⟩ :=
    get_list_parts found opcode run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, mSrc, mHd, mTl, mRead, mHVal, mTVal, mHEmit, mTEmit, mHWrite, mTWrite, rfl⟩ :=
    get_list_parts (sameCode ▸ found) opcode other
  obtain rfl := Result.ok_injective (mSrc.symm.trans src)
  obtain rfl := Result.ok_injective (mHd.symm.trans hd)
  obtain rfl := Result.ok_injective (mTl.symm.trans tl)
  obtain ⟨rfl, reads⟩ := read_relocated related sameModule prepared read mRead
  obtain ⟨rfl, heads⟩ := new_value_relocated reads hVal mHVal
  obtain ⟨rfl, tails⟩ := new_value_relocated heads tVal mTVal
  have headEmit := emit_relocated tails (by rfl) hEmit mHEmit
  have tailEmit := emit_relocated headEmit (by rfl) tEmit mTEmit
  exact ⟨rfl, write_register_relocated (write_register_relocated tailEmit hWrite mHWrite) tWrite mTWrite⟩

/-- Production labels and metadata markers retain the paired state. -/
theorem inert_metadata_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput} {index block skip movedSkip : Usize} {instruction : beam.BeamInstr}
    (related : RelatedStates base delta source shifted) (sameCode : input.m = shiftedInput.m)
    (bytecode : input.m.code.val[index.val]? = some instruction)
    (opcode : instruction.opcode = 1#u16 ∨ instruction.opcode = 94#u16 ∨
      instruction.opcode = 95#u16 ∨ instruction.opcode = 149#u16)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok movedSkip, shiftedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after shiftedAfter := by
  rw [LiftRegisters.inert_metadata_dispatch bytecode opcode] at run
  rw [LiftRegisters.inert_metadata_dispatch (sameCode ▸ bytecode) opcode] at movedRun
  obtain ⟨left, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨right, rfl⟩ := Prod.mk.inj (Result.ok_injective movedRun)
  exact ⟨core.result.Result.Ok.inj (right.symm.trans left), related⟩

theorem kill_y_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    (state : RelatedStates base delta source shifted)
    (run : FnLift.kill_y source = ok after) (shiftedRun : FnLift.kill_y shifted = ok shiftedAfter) :
    RelatedStates base delta after shiftedAfter := by
  obtain ⟨shape, length, preserved, cleared⟩ := LiftFrame.kill_y_fields run
  obtain ⟨movedShape, movedLength, movedPreserved, movedCleared⟩ := LiftFrame.kill_y_fields shiftedRun
  have sameLayout := congrArg FnLift.lay state.fields
  change shifted.lay = source.lay at sameLayout
  have sameRegs := congrArg FnLift.regs state.fields
  change shifted.regs = source.regs at sameRegs
  have regs : shiftedAfter.regs = after.regs := by
    apply alloc.vec.Vec.ext
    apply List.ext_getElem?
    intro i
    by_cases outside : i < source.lay.nx.val ∨ source.lay.nx.val + source.lay.ny.val ≤ i
    · have movedOutside : i < shifted.lay.nx.val ∨ shifted.lay.nx.val + shifted.lay.ny.val ≤ i :=
        sameLayout.symm ▸ outside
      rw [movedPreserved i movedOutside, preserved i outside, sameRegs]
    · have yRange : i - source.lay.nx.val < source.lay.ny.val := by omega
      obtain ⟨movedRange, atY⟩ : (i - source.lay.nx.val < shifted.lay.ny.val) ∧
          shifted.lay.nx.val + (i - source.lay.nx.val) = i := by
        rw [sameLayout]
        exact ⟨yRange, by omega⟩
      have left := cleared (i - source.lay.nx.val) yRange
      have right := movedCleared (i - source.lay.nx.val) movedRange
      rw [atY] at right
      have atSourceY : source.lay.nx.val + (i - source.lay.nx.val) = i := by omega
      rw [atSourceY] at left
      exact right.trans left.symm
  have blocks := congrArg FnLift.blocks shape
  change after.blocks = source.blocks at blocks
  have movedBlocks := congrArg FnLift.blocks movedShape
  change shiftedAfter.blocks = shifted.blocks at movedBlocks
  refine ⟨(congrArg FnLift.lit_base shape).trans state.originalBase,
    (congrArg (fun s : FnLift => s.lit_base.val) movedShape).trans state.shiftedBase, ?_,
    by rw [blocks, movedBlocks, state.blockCount], ?_⟩
  · calc
      shiftedAfter = { shifted with regs := after.regs } := by rw [← regs]; exact movedShape
      _ = { source with lit_base := shifted.lit_base, blocks := shifted.blocks, regs := after.regs } :=
        congrArg (fun s : FnLift => { s with regs := after.regs }) state.fields
      _ = { after with lit_base := shiftedAfter.lit_base, blocks := shiftedAfter.blocks } := by rw [shape, movedShape]
  · rw [blocks, movedBlocks]
    exact state.blocks

set_option maxHeartbeats 600000 in
private theorem stack_dispatch_parts {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {instruction : beam.BeamInstr}
    (found : input.m.code.val[index.val]? = some instruction)
    (opcode : instruction.opcode = 12#u16 ∨ instruction.opcode = 18#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    FnLift.kill_y state = ok after ∧ skip = 0#usize := by
  have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok instruction := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, found]
  unfold FnLift.lift_instr at run
  rw [indexed, bind_ok] at run
  rcases opcode with op | op <;> rw [op] at run
  all_goals
    obtain ⟨⟨result, output⟩, stackRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases result with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
    | Ok value =>
      cases value
      simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨sameSkip, rfl⟩ := run
      refine ⟨?_, sameSkip.symm⟩
      change Std.bind (FnLift.kill_y state) _ = _ at stackRun
      obtain ⟨next, reset, done⟩ := (bind_eq_ok _ _ _).mp stackRun
      first
      | change ok (core.result.Result.Ok (), next) = ok (core.result.Result.Ok (), output) at done
      | rw [ite_eq_right (show (12#u16) ≠ beam.opcodes.OP_ALLOCATE_ZERO by
          simp [beam.opcodes.OP_ALLOCATE_ZERO])] at done
      exact (Prod.mk.inj (Result.ok_injective done)).2 ▸ reset

/-- Both plain frame operations discard the Y names without adding
instructions or changing any literal identifiers. -/
theorem stack_dispatch_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput} {index block skip movedSkip : Usize} {instruction : beam.BeamInstr}
    (state : RelatedStates base delta source shifted) (sameCode : input.m = shiftedInput.m)
    (found : input.m.code.val[index.val]? = some instruction)
    (opcode : instruction.opcode = 12#u16 ∨ instruction.opcode = 18#u16)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (shiftedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok movedSkip, shiftedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after shiftedAfter := by
  obtain ⟨reset, rfl⟩ := stack_dispatch_parts found opcode run
  obtain ⟨movedReset, rfl⟩ := stack_dispatch_parts (sameCode ▸ found) opcode shiftedRun
  exact ⟨rfl, kill_y_relocated state reset movedReset⟩

/-- Handler entries and ends resolve the same optional register and apply the same
static handler update in both runs. -/
theorem handler_stack_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input movedInput : LiftInput} {index block skip movedSkip : Usize} {ins : beam.BeamInstr}
    (related : RelatedStates base delta source shifted) (sameModule : input.m = movedInput.m)
    (found : input.m.code.val[index.val]? = some ins)
    (opcode : LiftFrame.HandlerStackOpcode ins.opcode)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (other : FnLift.lift_instr shifted movedInput index block = ok (.Ok movedSkip, movedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after movedAfter := by
  obtain ⟨skipped, operand, slot, foundOperand, resolved, _, applied⟩ :=
    LiftFrame.handler_stack_dispatch_fields found opcode run
  obtain ⟨movedSkipped, movedOperand, movedSlot, movedFound, movedResolved, _, movedApplied⟩ :=
    LiftFrame.handler_stack_dispatch_fields (sameModule ▸ found) opcode other
  rw [foundOperand] at movedFound
  obtain rfl := Option.some.inj movedFound
  rw [← related_register_slot related operand, resolved] at movedResolved
  obtain rfl := Result.ok_injective movedResolved
  refine ⟨movedSkipped.symm.trans skipped, ?_⟩
  cases slot with
  | none => exact apply_hstack_relocated related applied movedApplied
  | some slot =>
    have registers := congrArg FnLift.regs related.fields
    change shifted.regs = source.regs at registers
    let regs := source.regs.set (UScalar.cast .Usize slot) none
    have paired : RelatedStates base delta { source with regs } { shifted with regs } :=
      ⟨related.originalBase, related.shiftedBase,
        congrArg (fun s : FnLift => { s with regs }) related.fields, related.blockCount, related.blocks⟩
    change FnLift.apply_hstack { shifted with regs := shifted.regs.set (UScalar.cast .Usize slot) none }
      movedInput index = _ at movedApplied
    exact apply_hstack_relocated paired applied (by simpa only [regs, registers] using movedApplied)

/-- The bit-syntax flag reader follows the same prepared cons cells and
atom names after the arena grows. The prepared list must be closed under
its head and tail indices. -/
theorem bitstring_flags_relocated {source shifted : FnLift} {input shiftedInput : LiftInput}
    {operand : beam.BeamArg} {pos : Usize} {extra : List ssa.LitNode} {flags movedFlags : U32}
    (sameContext : input.mc = shiftedInput.mc) (sameAtoms : input.atoms = shiftedInput.atoms)
    (prefixEq : shiftedInput.lits.val = input.lits.val ++ extra)
    (rootInside : ∀ i root, FnLift.lit_root source input i = ok root → root.val < input.lits.val.length)
    (childrenInside : ∀ cur head tail, cur.val < input.lits.val.length →
      FnLift.literal_cons source input cur = ok (some (head, tail)) →
      head.val < input.lits.val.length ∧ tail.val < input.lits.val.length)
    (run : FnLift.bs_flags source input operand pos = ok (.Ok flags))
    (shiftedRun : FnLift.bs_flags shifted shiftedInput operand pos = ok (.Ok movedFlags)) :
    movedFlags = flags := by
  cases operand
  case LiteralRef i =>
    simp only [FnLift.bs_flags] at run shiftedRun
    obtain ⟨root, readRoot, run⟩ := (bind_eq_ok _ _ _).mp run
    have rootAfter : FnLift.lit_root shifted shiftedInput i = ok root := by
      simpa only [FnLift.lit_root, ← sameContext] using readRoot
    rw [rootAfter, bind_ok] at shiftedRun
    obtain ⟨out, looped, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨movedOut, movedLooped, shiftedRun⟩ := (bind_eq_ok _ _ _).mp shiftedRun
    let left (state : U32 × U32 × I32 × Bool) := FnLift.bs_flags_loop.body source
      input.atoms input.extra input.m input.mc input.lits state.1 state.2.1 state.2.2.1 state.2.2.2
    let right (state : U32 × U32 × I32 × Bool) := FnLift.bs_flags_loop.body shifted
      shiftedInput.atoms shiftedInput.extra shiftedInput.m shiftedInput.mc shiftedInput.lits
      state.1 state.2.1 state.2.2.1 state.2.2.2
    change loop left (0#u32, root, 0#i32, false) = ok out at looped
    change loop right (0#u32, root, 0#i32, false) = ok movedOut at movedLooped
    let inv (state : U32 × U32 × I32 × Bool) := state.2.1.val < input.lits.val.length ∧
      loop right state = ok movedOut
    have consEq (cur : U32) (inside : cur.val < input.lits.val.length) :
        FnLift.literal_cons shifted shiftedInput cur = FnLift.literal_cons source input cur := by
      rw [FnLift.literal_cons, FnLift.literal_cons, prepared_literal_lookup source shifted input shiftedInput prefixEq inside]
    have nilEq (cur : U32) (inside : cur.val < input.lits.val.length) :
        FnLift.literal_is_nil shifted shiftedInput cur = FnLift.literal_is_nil source input cur := by
      rw [FnLift.literal_is_nil, FnLift.literal_is_nil, prepared_literal_lookup source shifted input shiftedInput prefixEq inside]
    have flagEq (head : U32) (inside : head.val < input.lits.val.length) :
        FnLift.literal_flag shifted shiftedInput head = FnLift.literal_flag source input head := by
      simp only [FnLift.literal_flag, FnLift.lit_atom_name, ← sameAtoms,
        prepared_literal_lookup source shifted input shiftedInput prefixEq inside]
    have same : movedOut = out := by
      refine loop_success left inv (fun value => movedOut = value) ?_ ?_ _ out
        ⟨rootInside i root readRoot, movedLooped⟩ looped
      · rintro ⟨bits, cur, guard, closed⟩ next ⟨inside, other⟩ one
        change cur.val < input.lits.val.length at inside
        have one0 := one
        simp only [left, FnLift.bs_flags_loop.body] at one
        by_cases within : guard < 64#i32
        · rw [ite_eq_left within] at one
          obtain ⟨guard', advance, one⟩ := (bind_eq_ok _ _ _).mp one
          obtain ⟨cell, fetched, one⟩ := (bind_eq_ok _ _ _).mp one
          have coll : FnLift.literal_cons source input cur = ok cell := fetched
          have movedCell := (consEq cur inside).trans coll
          have bodyEq : right (bits, cur, guard, closed) = left (bits, cur, guard, closed) := by
            simp only [left, right, FnLift.bs_flags_loop.body, ite_eq_left within, advance, bind_ok,
              movedCell, coll]
            rcases cell with _ | ⟨head, tail⟩
            · simp only [nilEq cur inside]
            · change (do
                  let o1 ← FnLift.literal_flag shifted shiftedInput head
                  match o1 with
                  | none => ok (ControlFlow.cont (β := U32 × Bool) (bits, cur, 64#i32, closed))
                  | some flag => do
                    let flags1 ← lift (bits ||| flag)
                    ok (ControlFlow.cont (β := U32 × Bool) (flags1, tail, guard', closed))) =
                (do
                  let o1 ← FnLift.literal_flag source input head
                  match o1 with
                  | none => ok (ControlFlow.cont (β := U32 × Bool) (bits, cur, 64#i32, closed))
                  | some flag => do
                    let flags1 ← lift (bits ||| flag)
                    ok (ControlFlow.cont (β := U32 × Bool) (flags1, tail, guard', closed)))
              rw [flagEq head (childrenInside cur head tail inside coll).1]
              rfl
          rw [loop.eq_1, bodyEq.trans one0, bind_ok] at other
          refine ⟨?_, other⟩
          rcases cell with _ | ⟨head, tail⟩
          · obtain ⟨_, _, one⟩ := (bind_eq_ok _ _ _).mp one
            obtain rfl := ControlFlow.cont.inj (Result.ok_injective one)
            exact inside
          · obtain ⟨o1, _, one⟩ := (bind_eq_ok _ _ _).mp one
            rcases o1 with _ | flag
            · obtain rfl := ControlFlow.cont.inj (Result.ok_injective one)
              exact inside
            · obtain ⟨_, _, one⟩ := (bind_eq_ok _ _ _).mp one
              obtain rfl := ControlFlow.cont.inj (Result.ok_injective one)
              exact (childrenInside cur head tail inside coll).2
        · rw [ite_eq_right within] at one
          cases Result.ok_injective one
      · rintro ⟨bits, cur, guard, closed⟩ result ⟨_, other⟩ one
        simp only [left, FnLift.bs_flags_loop.body] at one
        by_cases within : guard < 64#i32
        · rw [ite_eq_left within] at one
          obtain ⟨_, _, one⟩ := (bind_eq_ok _ _ _).mp one
          obtain ⟨cell, _, one⟩ := (bind_eq_ok _ _ _).mp one
          rcases cell with _ | ⟨_, _⟩
          · obtain ⟨_, _, one⟩ := (bind_eq_ok _ _ _).mp one
            cases Result.ok_injective one
          · obtain ⟨o1, _, one⟩ := (bind_eq_ok _ _ _).mp one
            rcases o1 with _ | _
            · cases Result.ok_injective one
            · obtain ⟨_, _, one⟩ := (bind_eq_ok _ _ _).mp one
              cases Result.ok_injective one
        · have finished : right (bits, cur, guard, closed) = ok (.done (bits, closed)) := by
            simp only [right, FnLift.bs_flags_loop.body, ite_eq_right within]
          rw [loop.eq_1, finished, bind_ok] at other
          rw [ite_eq_right within] at one
          exact (Result.ok_injective other).symm.trans (ControlFlow.done.inj (Result.ok_injective one))
    subst same
    obtain ⟨bits, closed⟩ := movedOut
    cases closed
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    · have e1 := core.result.Result.Ok.inj (Result.ok_injective run)
      have e2 := core.result.Result.Ok.inj (Result.ok_injective shiftedRun)
      exact e2.symm.trans e1
  case Unsigned v =>
    simp only [FnLift.bs_flags] at run shiftedRun
    by_cases wide : v > 4294967295#u64
    · rw [ite_eq_left wide] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    · rw [ite_eq_right wide] at run shiftedRun
      simp only [lift, bind_ok] at run shiftedRun
      exact (core.result.Result.Ok.inj (Result.ok_injective run)).symm.trans
        (core.result.Result.Ok.inj (Result.ok_injective shiftedRun)) |>.symm
  case Nil =>
    simp only [FnLift.bs_flags] at run shiftedRun
    exact (core.result.Result.Ok.inj (Result.ok_injective run)).symm.trans
      (core.result.Result.Ok.inj (Result.ok_injective shiftedRun)) |>.symm
  -- Every other operand form is rejected, so `run` cannot be `Ok`.
  all_goals
    simp only [FnLift.bs_flags] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run

private theorem terminate_fields {state after : FnLift} {term : ssa.SsaTerm}
    {current : U32} (active : state.cur = some current)
    (inside : current.val < state.blocks.val.length)
    (run : FnLift.terminate state term = ok after) :
    after = { state with blocks := after.blocks, cur := none } ∧
      after.blocks.val = state.blocks.val.set current.val { state.blocks.val[current.val] with term } := by
  have dereferenced : alloc.vec.Vec.deref state.blocks = state.blocks.slice := by
    apply Slice.ext
    exact BeamcProofs.Ssa.deref_val state.blocks
  obtain ⟨replacement, emitted, shape⟩ := LiftEmission.terminate_block_spec
    (alloc.vec.Vec.deref state.blocks) current term (by simpa only [BeamcProofs.Ssa.deref_val] using inside)
  rw [dereferenced] at emitted
  simp only [FnLift.terminate, alloc.vec.Vec.deref_mut, lift, bind_ok, active] at run
  change Std.bind (ssa.lift.terminate_block state.blocks.slice (some current) term) _ = _ at run
  rw [emitted, bind_ok] at run
  obtain rfl := (Result.ok_injective run).symm
  exact ⟨rfl, by simpa only [alloc.vec.Vec.val, BeamcProofs.Ssa.deref_val] using shape⟩

private theorem terminate_active_in_range {state after : FnLift} {current : U32} {term : ssa.SsaTerm}
    (active : state.cur = some current) (run : FnLift.terminate state term = ok after) :
    current.val < state.blocks.val.length := by
  simp only [FnLift.terminate, alloc.vec.Vec.deref_mut, lift, bind_ok, active,
    ssa.lift.terminate_block] at run
  obtain ⟨⟨_, _⟩, terminated, _⟩ := (bind_eq_ok _ _ _).mp run
  change Std.bind (Slice.index_mut_usize state.blocks.slice (UScalar.cast .Usize current)) _ = _
    at terminated
  obtain ⟨⟨_, _⟩, indexed, _⟩ := (bind_eq_ok _ _ _).mp terminated
  unfold Slice.index_mut_usize at indexed
  obtain ⟨_, read, _⟩ := (bind_eq_ok _ _ _).mp indexed
  obtain ⟨inside, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
  simpa only [cast_usize, alloc.vec.Vec.val] using inside

/-- Closing the active block preserves each relocated instruction and
writes the same jump, branch, return, or tail-call terminator. -/
theorem terminate_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {term : ssa.SsaTerm} {current : U32} (state : RelatedStates base delta source shifted)
    (active : source.cur = some current) (inside : current.val < source.blocks.val.length)
    (run : FnLift.terminate source term = ok after)
    (shiftedRun : FnLift.terminate shifted term = ok shiftedAfter) :
    RelatedStates base delta after shiftedAfter := by
  have shiftedActive := (congrArg FnLift.cur state.fields).trans active
  have shiftedInside : current.val < shifted.blocks.val.length := state.blockCount.symm ▸ inside
  obtain ⟨shape, write⟩ := terminate_fields active inside run
  obtain ⟨shiftedShape, shiftedWrite⟩ := terminate_fields shiftedActive shiftedInside shiftedRun
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [shape]; exact state.originalBase
  · rw [shiftedShape]; exact state.shiftedBase
  · calc
      shiftedAfter = { shifted with blocks := shiftedAfter.blocks, cur := none } := shiftedShape
      _ = { source with lit_base := shifted.lit_base, blocks := shiftedAfter.blocks, cur := none } :=
        congrArg (fun s : FnLift => { s with blocks := shiftedAfter.blocks, cur := none }) state.fields
      _ = { after with lit_base := shiftedAfter.lit_base, blocks := shiftedAfter.blocks } := by
        rw [shape, shiftedShape]
  · rw [write, shiftedWrite, List.length_set, List.length_set, state.blockCount]
  · intro i b found
    by_cases here : current.val = i
    · subst i
      obtain ⟨updated, updatedAt, related⟩ := state.blocks _ _ (List.getElem?_eq_getElem inside)
      have old : shifted.blocks.val[current.val] = updated :=
        (List.getElem?_eq_some_iff.mp updatedAt).2
      rw [write, List.getElem?_set_self inside] at found
      obtain rfl := Option.some.inj found
      refine ⟨{ updated with term }, ?_, ?_⟩
      · rw [shiftedWrite, List.getElem?_set_self shiftedInside, old]
      · refine ⟨?_, related.2.1, related.2.2⟩
        exact congrArg (fun b : ssa.SsaBlock => { b with term }) related.1
    · rw [write, List.getElem?_set_ne here] at found
      obtain ⟨updated, updatedAt, related⟩ := state.blocks i b found
      exact ⟨updated, by rwa [shiftedWrite, List.getElem?_set_ne here], related⟩

private theorem return_lift_parts {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {instruction : beam.BeamInstr}
    (found : input.m.code.val[index.val]? = some instruction)
    (opcode : instruction.opcode = 19#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ value values, FnLift.reg_val state input 0#u32 index = ok (.Ok value) ∧
      alloc.vec.Vec.push (alloc.vec.Vec.with_capacity ssa.ValId 1#usize) value = ok values ∧
      FnLift.terminate state (.Return values) = ok after ∧ skip = 0#usize := by
  have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok instruction := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, found]
  unfold FnLift.lift_instr at run
  rw [indexed, bind_ok, opcode] at run
  obtain ⟨readResult, read, run⟩ := (bind_eq_ok _ _ _).mp run
  cases readResult with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
  | Ok value =>
    change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok (E := CompileError) value)) _ = _ at run
    rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    simp only [lift, alloc.vec.Vec.deref_mut, ssa.lift.finish_return, bind_ok, Std.bind_assoc] at run
    obtain ⟨values, packed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨updated, cur⟩, terminated, run⟩ := (bind_eq_ok _ _ _).mp run
    have equal := Prod.mk.inj (Result.ok_injective run)
    refine ⟨value, values, read, packed, ?_, (core.result.Result.Ok.inj equal.1).symm⟩
    simp only [FnLift.terminate, alloc.vec.Vec.deref_mut, lift, bind_ok]
    change Std.bind (ssa.lift.terminate_block state.blocks.slice state.cur (.Return values)) _ = _
    rw [terminated, bind_ok]
    exact congrArg ok equal.2

/-- Closing a related state with the same term preserves relocation,
including when neither state has an active output block. -/
theorem terminate_same_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {term : ssa.SsaTerm} (related : RelatedStates base delta source shifted)
    (run : FnLift.terminate source term = ok after)
    (movedRun : FnLift.terminate shifted term = ok movedAfter) :
    RelatedStates base delta after movedAfter := by
  have cur := congrArg FnLift.cur related.fields
  change shifted.cur = source.cur at cur
  cases active : source.cur with
  | some id => exact terminate_relocated related active (terminate_active_in_range active run) run movedRun
  | none =>
    have movedActive := cur.trans active
    have unchanged {state : FnLift} (clear : state.cur = none) : FnLift.terminate state term = ok state := by
      simp only [FnLift.terminate, alloc.vec.Vec.deref_mut, lift, bind_ok, clear, ssa.lift.terminate_block]
      cases state
      simp_all
    rw [unchanged active] at run
    rw [unchanged movedActive] at movedRun
    obtain rfl := Result.ok_injective run
    obtain rfl := Result.ok_injective movedRun
    exact related

/-- RETURN reads the same x0 name and emits the same singleton return
terminator when a block is active. -/
theorem return_dispatch_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput} {index block skip movedSkip : Usize} {instruction : beam.BeamInstr}
    (state : RelatedStates base delta source shifted) (sameCode : input.m = shiftedInput.m)
    (found : input.m.code.val[index.val]? = some instruction) (opcode : instruction.opcode = 19#u16)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (shiftedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok movedSkip, shiftedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after shiftedAfter := by
  obtain ⟨value, values, read, packed, terminated, rfl⟩ := return_lift_parts found opcode run
  obtain ⟨movedValue, movedValues, movedRead, movedPacked, movedTerminated, rfl⟩ :=
    return_lift_parts (sameCode ▸ found) opcode shiftedRun
  have sameRegs := congrArg FnLift.regs state.fields
  change shifted.regs = source.regs at sameRegs
  have equalRead : movedValue = value := by
    simp only [FnLift.reg_val, sameRegs] at read movedRead
    obtain ⟨decoded, registerRead, read⟩ := (bind_eq_ok _ _ _).mp read
    rw [registerRead, bind_ok] at movedRead
    cases decoded with
    | Err err =>
      simp only [core.result.Result.map_err] at read
      obtain ⟨_, _, read⟩ := (bind_eq_ok _ _ _).mp read
      cases Result.ok_injective read
    | Ok id =>
      simp only [core.result.Result.map_err] at read movedRead
      exact core.result.Result.Ok.inj (Result.ok_injective (movedRead.symm.trans read))
  subst movedValue
  have sameValues : movedValues = values := Result.ok_injective (movedPacked.symm.trans packed)
  subst movedValues
  exact ⟨rfl, terminate_same_relocated state terminated movedTerminated⟩

theorem edge_arguments_relocated {base delta : U32} {source shifted : FnLift}
    {input shiftedInput : LiftInput} (state : RelatedStates base delta source shifted)
    (sameModule : input.m = shiftedInput.m) (block index : Usize) (x0 : Option ssa.ValId) :
    FnLift.edge_args shifted shiftedInput block x0 index = FnLift.edge_args source input block x0 index := by
  have regs := congrArg FnLift.regs state.fields
  have params := congrArg FnLift.param_regs state.fields
  change shifted.regs = source.regs at regs
  change shifted.param_regs = source.param_regs at params
  simp only [FnLift.edge_args, regs, params, FnLift.err, sameModule]

theorem label_target_relocated {base delta : U32} {source shifted : FnLift}
    {input shiftedInput : LiftInput} (state : RelatedStates base delta source shifted)
    (sameModule : input.m = shiftedInput.m) (label : U32) (index : Usize) :
    FnLift.target shifted shiftedInput label index = FnLift.target source input label index := by
  have blocks := congrArg FnLift.label_block state.fields
  have numbering := congrArg FnLift.ssa_of state.fields
  change shifted.label_block = source.label_block at blocks
  change shifted.ssa_of = source.ssa_of at numbering
  simp only [FnLift.target, edge_arguments_relocated state sameModule,
    FnLift.block_of_label, blocks, numbering, FnLift.err, sameModule]

private theorem replace_related_block {base delta : U32} {source shifted : FnLift}
    {i : Usize} {row movedRow : ssa.SsaBlock}
    (related : RelatedStates base delta source shifted)
    (sourceInRange : i.val < source.blocks.val.length)
    (rowPair : RebasedBlock base delta row movedRow) :
    RelatedStates base delta
      { source with blocks := source.blocks.set i row }
      { shifted with blocks := shifted.blocks.set i movedRow } := by
  have shiftedInRange : i.val < shifted.blocks.val.length := by simpa only [related.blockCount] using sourceInRange
  refine ⟨related.originalBase, related.shiftedBase, ?_, ?_, ?_⟩
  · exact congrArg (fun (s : FnLift) => { s with blocks := shifted.blocks.set i movedRow }) related.fields
  · simp only [alloc.vec.Vec.set_val_eq, List.length_set, related.blockCount]
  · intro idx original found
    simp only [alloc.vec.Vec.set_val_eq] at found ⊢
    by_cases same : i.val = idx
    · subst idx
      rw [List.getElem?_set_self sourceInRange] at found
      obtain rfl := Option.some.inj found
      exact ⟨movedRow, List.getElem?_set_self shiftedInRange, rowPair⟩
    · rw [List.getElem?_set_ne same] at found ⊢
      exact related.blocks idx original found

private theorem edit_block_terminator_relocated {base delta : U32} {source shifted : FnLift}
    {i : Usize} {row movedRow : ssa.SsaBlock} {term : ssa.SsaTerm}
    (related : RelatedStates base delta source shifted)
    (atRow : source.blocks.val[i.val]? = some row)
    (atMoved : shifted.blocks.val[i.val]? = some movedRow) :
    RelatedStates base delta
      { source with blocks := source.blocks.set i { row with term } }
      { shifted with blocks := shifted.blocks.set i { movedRow with term } } := by
  obtain ⟨other, otherAt, rowPair⟩ := related.blocks _ _ atRow
  obtain rfl := Option.some.inj (atMoved.symm.trans otherAt)
  exact replace_related_block related (List.getElem?_eq_some_iff.mp atRow).1
    ⟨congrArg (fun (b : ssa.SsaBlock) => { b with term }) rowPair.1, rowPair.2⟩

private theorem emit_in_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {id : U32} {ins movedIns : ssa.SsaInstr}
    (related : RelatedStates base delta source shifted) (instruction : RebasedInstr base delta ins movedIns)
    (run : FnLift.emit_in source id ins = ok after) (other : FnLift.emit_in shifted id movedIns = ok movedAfter) :
    RelatedStates base delta after movedAfter := by
  simp only [FnLift.emit_in, lift, bind_ok] at run other
  obtain ⟨⟨row, _⟩, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨movedRow, _⟩, movedIndexed, other⟩ := (bind_eq_ok _ _ _).mp other
  obtain ⟨inside, stored, rfl⟩ := vidx_mut_ok _ _ _ _ indexed
  obtain ⟨movedInside, movedStored, rfl⟩ := vidx_mut_ok _ _ _ _ movedIndexed
  obtain ⟨body, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨movedBody, movedPush, other⟩ := (bind_eq_ok _ _ _).mp other
  obtain rfl := (Result.ok_injective run).symm
  obtain rfl := (Result.ok_injective other).symm
  have atRow : source.blocks.val[(UScalar.cast .Usize id).val]? = some row := by
    rw [List.getElem?_eq_getElem inside, stored]
  have atMoved : shifted.blocks.val[(UScalar.cast .Usize id).val]? = some movedRow := by
    rw [List.getElem?_eq_getElem movedInside, movedStored]
  obtain ⟨other, actual, rowPair⟩ := related.blocks _ _ atRow
  obtain rfl := Option.some.inj (atMoved.symm.trans actual)
  exact replace_related_block related inside
    (related_block_append rowPair instruction (push_ok _ _ _ push) (push_ok _ _ _ movedPush))

theorem trampoline_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input movedInput : LiftInput} {label : U32} {index : Usize} {id movedId : ssa.BlockId}
    (related : RelatedStates base delta source shifted) (sameModule : input.m = movedInput.m)
    (run : FnLift.trampoline source input label index = ok (.Ok id, after))
    (other : FnLift.trampoline shifted movedInput label index = ok (.Ok movedId, movedAfter)) :
    movedId = id ∧ RelatedStates base delta after movedAfter := by
  unfold FnLift.trampoline at run other
  rw [label_target_relocated related sameModule] at other
  obtain ⟨result, target, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [target, bind_ok] at other
  cases result with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok edge =>
    obtain ⟨_, _⟩ := edge
    simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok] at run other
    obtain ⟨⟨index, added⟩, allocated, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨movedIndex, movedAdded⟩, movedAllocated, other⟩ := (bind_eq_ok _ _ _).mp other
    obtain ⟨rfl, addedPair⟩ := new_block_relocated related allocated movedAllocated
    obtain ⟨⟨row, _⟩, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨movedRow, _⟩, movedIndexed, other⟩ := (bind_eq_ok _ _ _).mp other
    obtain ⟨inside, stored, rfl⟩ := vidx_mut_ok _ _ _ _ indexed
    obtain ⟨movedInside, movedStored, rfl⟩ := vidx_mut_ok _ _ _ _ movedIndexed
    obtain ⟨first, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain ⟨second, rfl⟩ := Prod.mk.inj (Result.ok_injective other)
    apply And.intro (core.result.Result.Ok.inj (second.symm.trans first))
    apply edit_block_terminator_relocated addedPair
    · rw [List.getElem?_eq_getElem inside, stored]
    · rw [List.getElem?_eq_getElem movedInside, movedStored]

/-- The production exception edge chooses the same handler and trampoline.
In a catch trampoline, the emitted reader and its substituted X0 argument
use the same fresh SSA name after relocation. -/
theorem exception_edge_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input movedInput : LiftInput} {index : Usize} {edge movedEdge : Option ssa.BlockId}
    (related : RelatedStates base delta source shifted) (sameModule : input.m = movedInput.m)
    (run : FnLift.exc_edge source input index = ok (.Ok edge, after))
    (other : FnLift.exc_edge shifted movedInput index = ok (.Ok movedEdge, movedAfter)) :
    movedEdge = edge ∧ RelatedStates base delta after movedAfter := by
  have sameStack := congrArg FnLift.hstack related.fields
  change shifted.hstack = source.hstack at sameStack
  unfold FnLift.exc_edge at run other
  rw [sameStack] at other
  obtain ⟨empty, checked, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [checked, bind_ok] at other
  cases empty with
  | true =>
    obtain ⟨first, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain ⟨second, rfl⟩ := Prod.mk.inj (Result.ok_injective other)
    exact ⟨core.result.Result.Ok.inj (second.symm.trans first), related⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run other
    obtain ⟨top, subtracted, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [subtracted, bind_ok] at other
    obtain ⟨⟨slot, label, catchHandler⟩, selected, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [selected, bind_ok] at other
    cases catchHandler with
    | false =>
      obtain ⟨⟨result, added⟩, trampoline, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨movedResult, movedAdded⟩, movedTrampoline, other⟩ := (bind_eq_ok _ _ _).mp other
      cases result with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok id =>
        cases movedResult with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at other
        | Ok movedId =>
          obtain ⟨sameId, paired⟩ := trampoline_relocated related sameModule trampoline movedTrampoline
          subst movedId
          change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
            (core.result.Result.Ok (E := CompileError) id)) _ = _ at run other
          rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run other
          obtain ⟨first, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          obtain ⟨second, rfl⟩ := Prod.mk.inj (Result.ok_injective other)
          exact ⟨core.result.Result.Ok.inj (second.symm.trans first), paired⟩
    | true =>
      have sameLabels := congrArg FnLift.label_block related.fields
      change shifted.label_block = source.label_block at sameLabels
      have labelLookup : FnLift.block_of_label shifted movedInput label index =
          FnLift.block_of_label source input label index := by
        simp only [FnLift.block_of_label, sameLabels, FnLift.err, sameModule]
      change Std.bind (FnLift.block_of_label source input label index) _ = _ at run
      change Std.bind (FnLift.block_of_label shifted movedInput label index) _ = _ at other
      rw [labelLookup] at other
      obtain ⟨result, resolved, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [resolved, bind_ok] at other
      cases result with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok dest =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run other
        have sameNumbering := congrArg FnLift.ssa_of related.fields
        change shifted.ssa_of = source.ssa_of at sameNumbering
        rw [sameNumbering] at other
        obtain ⟨number, numbered, run⟩ := (bind_eq_ok _ _ _).mp run
        rw [numbered, bind_ok] at other
        by_cases dead : number = BeamcCore.Lift.ssa.program.NONE
        · simp [dead, bind_eq_ok] at run
        · simp only [ite_eq_right dead, lift, bind_ok] at run other
          obtain ⟨⟨id, allocated⟩, allocatedAt, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨movedId, movedAllocated⟩, movedAllocatedAt, other⟩ := (bind_eq_ok _ _ _).mp other
          obtain ⟨sameId, allocatedPair⟩ := new_block_relocated related allocatedAt movedAllocatedAt
          subst movedId
          obtain ⟨⟨value, valued⟩, newValue, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨movedValue, movedValued⟩, movedNewValue, other⟩ := (bind_eq_ok _ _ _).mp other
          obtain ⟨sameValue, valuedPair⟩ := new_value_relocated allocatedPair newValue movedNewValue
          subst movedValue
          obtain ⟨emitted, emit, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨movedEmitted, movedEmit, other⟩ := (bind_eq_ok _ _ _).mp other
          have emittedPair := emit_in_relocated valuedPair (by rfl) emit movedEmit
          rw [edge_arguments_relocated emittedPair sameModule dest index (some value)] at other
          obtain ⟨result, operands, run⟩ := (bind_eq_ok _ _ _).mp run
          rw [operands, bind_ok] at other
          cases result with
          | Err err =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
          | Ok args =>
            simp only [bind_ok] at run other
            have finalNumbering := congrArg FnLift.ssa_of emittedPair.fields
            change movedEmitted.ssa_of = emitted.ssa_of at finalNumbering
            rw [finalNumbering] at other
            obtain ⟨finalDest, finalNumber, run⟩ := (bind_eq_ok _ _ _).mp run
            rw [finalNumber, bind_ok] at other
            obtain ⟨⟨row, _⟩, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨⟨movedRow, _⟩, movedIndexed, other⟩ := (bind_eq_ok _ _ _).mp other
            obtain ⟨inside, stored, rfl⟩ := vidx_mut_ok _ _ _ _ indexed
            obtain ⟨movedInside, movedStored, rfl⟩ := vidx_mut_ok _ _ _ _ movedIndexed
            obtain ⟨first, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
            obtain ⟨second, rfl⟩ := Prod.mk.inj (Result.ok_injective other)
            apply And.intro (core.result.Result.Ok.inj (second.symm.trans first))
            have atRow : emitted.blocks.val[(UScalar.cast .Usize id).val]? = some row := by
              rw [List.getElem?_eq_getElem inside, stored]
            have atMoved : movedEmitted.blocks.val[(UScalar.cast .Usize id).val]? = some movedRow := by
              rw [List.getElem?_eq_getElem movedInside, movedStored]
            have edited := edit_block_terminator_relocated
              (term := .Jump finalDest args) emittedPair atRow atMoved
            simpa only [finalNumbering] using edited

/-- A regular guard failure and an exception edge choose the same block ID
on both sides, with the exception payload reader emitted only for catch. -/
theorem fail_edge_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input movedInput : LiftInput} {arg : beam.BeamArg} {index : Usize}
    {edge movedEdge : Option ssa.BlockId}
    (related : RelatedStates base delta source shifted) (sameModule : input.m = movedInput.m)
    (run : FnLift.fail_edge source input arg index = ok (.Ok edge, after))
    (other : FnLift.fail_edge shifted movedInput arg index = ok (.Ok movedEdge, movedAfter)) :
    movedEdge = edge ∧ RelatedStates base delta after movedAfter := by
  cases arg <;> try exact exception_edge_relocated related sameModule run other
  case Label label =>
    by_cases zero : label = 0#u32
    · subst label
      exact exception_edge_relocated related sameModule run other
    · have shape (state : FnLift) (input : LiftInput) :
          FnLift.fail_edge state input (.Label label) index = (do
            let (result, next) ← FnLift.trampoline state input label index
            let flow ← core.result.Result.Insts.CoreOpsTry.branch result
            match flow with
            | .Continue value => ok (core.result.Result.Ok (some value), next)
            | .Break residual =>
              let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (Option ssa.BlockId) (core.convert.FromSame CompileError) residual
              ok (err, next)) := by
        unfold FnLift.fail_edge
        split <;> simp_all
        split <;> first | rfl | contradiction
      rw [shape] at run other
      obtain ⟨⟨result, next⟩, trampoline, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨movedResult, movedNext⟩, movedTrampoline, other⟩ := (bind_eq_ok _ _ _).mp other
      cases result with
      | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok id =>
        cases movedResult with
        | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at other
        | Ok movedId =>
          obtain ⟨same, nextPair⟩ := trampoline_relocated related sameModule trampoline movedTrampoline
          subst movedId
          change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
            (core.result.Result.Ok (E := CompileError) id)) _ = _ at run other
          rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run other
          obtain ⟨first, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          obtain ⟨second, rfl⟩ := Prod.mk.inj (Result.ok_injective other)
          exact ⟨core.result.Result.Ok.inj (second.symm.trans first), nextPair⟩

private theorem finish_branch_parts {state after : FnLift}
    {cond : ssa.ValId} {pass failure : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (run : (do
      let (blocks, restore) ← lift (alloc.vec.Vec.deref_mut state.blocks)
      let (updated, cur) ← ssa.lift.finish_branch blocks state.cur cond pass failure args
      ok (core.result.Result.Ok (E := CompileError) (), { state with blocks := restore updated, cur })) =
      ok (.Ok (), after)) :
    ∃ closed, FnLift.terminate state (.Branch cond pass (alloc.vec.Vec.new ssa.ValId) failure args) = ok closed ∧
      after = { closed with cur := some pass } := by
  simp only [lift, alloc.vec.Vec.deref_mut, bind_ok] at run
  obtain ⟨⟨finished, next⟩, branch, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [ssa.lift.finish_branch] at branch
  obtain ⟨⟨blocks, cur⟩, terminated, branch⟩ := (bind_eq_ok _ _ _).mp branch
  obtain ⟨sameBlocks, sameCur⟩ := Prod.mk.inj (Result.ok_injective branch)
  subst finished next
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  refine ⟨{ state with blocks := alloc.slice.Slice.into_vec blocks, cur }, ?_, rfl⟩
  simp only [FnLift.terminate, lift, alloc.vec.Vec.deref_mut, bind_ok]
  change Std.bind (ssa.lift.terminate_block _ _ _) _ = _
  rw [terminated, bind_ok]
  rfl

/-- Both production conditional branches choose the same failure arguments
and allocate the same empty fallthrough block. -/
theorem branch_on_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input movedInput : LiftInput} {value : ssa.ValId} {label : U32} {index : Usize}
    (related : RelatedStates base delta source shifted) (sameModule : input.m = movedInput.m)
    (run : FnLift.branch_on source input value label index = ok (.Ok (), after))
    (other : FnLift.branch_on shifted movedInput value label index = ok (.Ok (), movedAfter)) :
    RelatedStates base delta after movedAfter := by
  unfold FnLift.branch_on at run other
  rw [label_target_relocated related sameModule] at other
  obtain ⟨result, resolved, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [resolved, bind_ok] at other
  cases result with
  | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok edge =>
    obtain ⟨failure, args⟩ := edge
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run other
    obtain ⟨⟨pass, added⟩, allocated, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨movedPass, movedAdded⟩, movedAllocated, other⟩ := (bind_eq_ok _ _ _).mp other
    obtain ⟨samePass, addedPair⟩ := new_block_relocated related allocated movedAllocated
    subst movedPass
    obtain ⟨closed, terminated, rfl⟩ := finish_branch_parts run
    obtain ⟨movedClosed, movedTerminated, rfl⟩ := finish_branch_parts other
    have closedPair : RelatedStates base delta closed movedClosed := by
      cases active : added.cur with
      | some current =>
        exact terminate_relocated addedPair active
          (terminate_active_in_range active terminated) terminated movedTerminated
      | none =>
        have movedActive := congrArg FnLift.cur addedPair.fields
        change movedAdded.cur = added.cur at movedActive
        have cleared : ∀ before after : FnLift, before.cur = none →
            FnLift.terminate before (.Branch value pass (alloc.vec.Vec.new ssa.ValId) failure args) = ok after →
            before = after := by
          intro before after clear run
          simp only [FnLift.terminate, lift, alloc.vec.Vec.deref_mut, bind_ok] at run
          change Std.bind (ssa.lift.terminate_block before.blocks.slice before.cur _) _ = _ at run
          rw [clear, ssa.lift.terminate_block, bind_ok] at run
          have same := Result.ok_injective run
          rw [← clear] at same
          exact same
        obtain rfl := cleared added closed active terminated
        obtain rfl := cleared movedAdded movedClosed (movedActive.trans active) movedTerminated
        exact addedPair
    refine ⟨closedPair.originalBase, closedPair.shiftedBase, ?_, closedPair.blockCount, closedPair.blocks⟩
    exact congrArg (fun s : FnLift => { s with cur := some pass }) closedPair.fields

/-- All six term comparison dispatches relocate both operand reads.
The boolean computation and the following two CFG edges keep the same names. -/
theorem comparison_dispatch_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input movedInput : LiftInput} {index block skip movedSkip : Usize}
    {ins : beam.BeamInstr} {kind : ssa.CmpOp}
    (related : RelatedStates base delta source shifted) (sameCode : input.m = movedInput.m)
    (sameModule : input.mc = movedInput.mc)
    (prepared : ∀ i root, FnLift.lit_root source input i = ok root → root.val < base.val)
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode.val = LiftCompare.comparisonOpcode kind)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (other : FnLift.lift_instr shifted movedInput index block = ok (.Ok movedSkip, movedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after movedAfter := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, lhs, rhs, failed, readLeft, readRight, fresh, make, emit, label, branch, rfl⟩ :=
    LiftGuard.comparison_dispatch_parts found opcode run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, mLhs, mRhs, mFailed, mReadLeft, mReadRight, mFresh,
    mMake, mEmit, mLabel, mBranch, rfl⟩ := LiftGuard.comparison_dispatch_parts (sameCode ▸ found) opcode other
  obtain rfl := Result.ok_injective (mLhs.symm.trans lhs)
  obtain rfl := Result.ok_injective (mRhs.symm.trans rhs)
  obtain rfl := Result.ok_injective (mFailed.symm.trans failed)
  obtain rfl := Result.ok_injective (mLabel.symm.trans label)
  obtain ⟨rfl, leftPair⟩ := read_relocated related sameModule prepared readLeft mReadLeft
  obtain ⟨rfl, rightPair⟩ := read_relocated leftPair sameModule
    (fun i root read => prepared i root read) readRight mReadRight
  obtain ⟨rfl, allocated⟩ := new_value_relocated rightPair fresh mFresh
  obtain rfl := Result.ok_injective (mMake.symm.trans make)
  obtain ⟨_, _, rfl, _, _⟩ := LiftCompare.comparison_emission mMake
  exact ⟨rfl, branch_on_relocated (emit_relocated allocated (by rfl) emit mEmit)
    sameCode branch mBranch⟩

private theorem call_target_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {callee : ssa.program.Callee} {target movedTarget : ssa.lift.CallTarget}
    (related : RelatedStates base delta source shifted)
    (run : FnLift.call_target source callee = ok (target, after))
    (movedRun : FnLift.call_target shifted callee = ok (movedTarget, movedAfter)) :
    target = movedTarget ∧ RelatedStates base delta after movedAfter := by
  cases callee with
  | Direct id | Bif m f =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective movedRun)
    exact ⟨rfl, related⟩
  | Apply m f =>
    simp only [FnLift.call_target, FnLift.const_atom_g] at run movedRun
    obtain ⟨⟨mv, ms⟩, modAtom, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨fv, fs⟩, funAtom, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨mv', ms'⟩, modAtom', movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
    obtain ⟨⟨fv', fs'⟩, funAtom', movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
    obtain ⟨rfl, pair⟩ := emit_constant_relocated (constant := .Atom m) (relocated := .Atom m)
      related (fun _ => rfl) modAtom modAtom'
    obtain ⟨rfl, pair⟩ := emit_constant_relocated (constant := .Atom f) (relocated := .Atom f)
      pair (fun _ => rfl) funAtom funAtom'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective movedRun)
    exact ⟨rfl, pair⟩

theorem clobber_x_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    (related : RelatedStates base delta source shifted)
    (run : FnLift.clobber_x source = ok after) (movedRun : FnLift.clobber_x shifted = ok movedAfter) :
    RelatedStates base delta after movedAfter := by
  obtain ⟨shape, width, kept, cleared⟩ := LiftFrame.clobber_x_fields run
  obtain ⟨movedShape, movedWidth, movedKept, movedCleared⟩ := LiftFrame.clobber_x_fields movedRun
  have sameLayout := congrArg FnLift.lay related.fields
  change shifted.lay = source.lay at sameLayout
  have sameRegs := congrArg FnLift.regs related.fields
  change shifted.regs = source.regs at sameRegs
  have registers : movedAfter.regs = after.regs := by
    apply alloc.vec.Vec.ext
    apply List.ext_getElem?
    intro i
    by_cases inside : i < source.lay.nx.val
    · rw [movedCleared i (sameLayout.symm ▸ inside), cleared i inside]
    · rw [movedKept i (sameLayout.symm ▸ Nat.le_of_not_gt inside),
        kept i (Nat.le_of_not_gt inside), sameRegs]
  have fields := congrArg (fun state : FnLift => { state with regs := after.regs }) related.fields
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [shape]; exact related.originalBase
  · rw [movedShape]; exact related.shiftedBase
  · rw [movedShape, shape]
    rw [registers]
    exact fields
  · rw [shape, movedShape]; exact related.blockCount
  · rw [shape, movedShape]; exact related.blocks

def tailTerm (target : ssa.lift.CallTarget) (args : alloc.vec.Vec ssa.ValId) : ssa.SsaTerm :=
  match target with
  | .Direct id => .TailCallDirect id args
  | .Import m f => .TailCallBif m f args
  | .Apply m f => .TailCallApply m f args
  | .Closure f => .TailCallFun f args

private theorem tail_emission_eq (state : FnLift) (target : ssa.lift.CallTarget) (args : alloc.vec.Vec ssa.ValId) :
    (do
      let (blocks, restore) := alloc.vec.Vec.deref_mut state.blocks
      let (updated, cur) ← ssa.lift.finish_tail_call blocks state.cur target args
      ok (core.result.Result.Ok (E := CompileError) (), { state with blocks := restore updated, cur })) =
      (do let after ← FnLift.terminate state (tailTerm target args)
          ok (.Ok (), after)) := by
  let close := ssa.lift.terminate_block state.blocks.slice state.cur (tailTerm target args)
  let update (p : Slice ssa.SsaBlock × Option U32) : FnLift :=
    { state with blocks := alloc.slice.Slice.into_vec p.1, cur := p.2 }
  have endCall : ssa.lift.finish_tail_call state.blocks.slice state.cur target args = close := by
    cases target <;> simp only [ssa.lift.finish_tail_call, close, tailTerm, bind_ok]
  have terminate : FnLift.terminate state (tailTerm target args) =
      Std.bind close (fun p => ok (update p)) := by
    simp only [FnLift.terminate, alloc.vec.Vec.deref_mut, lift, bind_ok]
    rfl
  change Std.bind (ssa.lift.finish_tail_call state.blocks.slice state.cur target args)
    (fun p => ok (core.result.Result.Ok (E := CompileError) (), update p)) =
      Std.bind (FnLift.terminate state (tailTerm target args))
        (fun result => ok (core.result.Result.Ok (E := CompileError) (), result))
  rw [endCall, terminate, Std.bind_assoc]
  simp only [bind_ok]

def keepX0 (state : FnLift) (dst : ssa.ValId) (value : α) :
    Result (core.result.Result α CompileError × FnLift) := do
  let cleared ← FnLift.clobber_x state
  let (_, write) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option ssa.ValId))
    cleared.regs 0#usize
  ok (.Ok value, { cleared with regs := write (some dst) })

theorem keep_x0_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {dst : ssa.ValId} {value left right : α}
    (related : RelatedStates base delta source shifted)
    (run : keepX0 source dst value = ok (.Ok left, after))
    (movedRun : keepX0 shifted dst value = ok (.Ok right, movedAfter)) :
    right = left ∧ RelatedStates base delta after movedAfter := by
  unfold keepX0 at run movedRun
  obtain ⟨cleared, clear, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨movedCleared, movedClear, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  have paired := clobber_x_relocated related clear movedClear
  have regs := congrArg FnLift.regs paired.fields
  change movedCleared.regs = cleared.regs at regs
  obtain ⟨written, write, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [regs, write, bind_ok] at movedRun
  obtain ⟨leftResult, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨rightResult, rfl⟩ := Prod.mk.inj (Result.ok_injective movedRun)
  refine ⟨core.result.Result.Ok.inj (rightResult.symm.trans leftResult), ?_⟩
  exact ⟨paired.originalBase, paired.shiftedBase,
    congrArg (fun s : FnLift => { s with regs := written.2 (some dst) }) paired.fields,
    paired.blockCount, paired.blocks⟩

def keepResult (state : FnLift) (target : ssa.lift.CallTarget) (args : alloc.vec.Vec ssa.ValId)
    (exc : Option ssa.BlockId) (dst : ssa.ValId) (value : α) :
    Result (core.result.Result α CompileError × FnLift) := do
  let ins ← ssa.lift.call_instr dst target args exc
  let emitted ← FnLift.emit state ins
  keepX0 emitted dst value

theorem keep_result_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {target : ssa.lift.CallTarget} {args : alloc.vec.Vec ssa.ValId} {exc : Option ssa.BlockId} {dst : ssa.ValId}
    {value left right : α} (related : RelatedStates base delta source shifted)
    (run : keepResult source target args exc dst value = ok (.Ok left, after))
    (movedRun : keepResult shifted target args exc dst value = ok (.Ok right, movedAfter)) :
    right = left ∧ RelatedStates base delta after movedAfter := by
  unfold keepResult at run movedRun
  obtain ⟨ins, make, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [make, bind_ok] at movedRun
  have same : RebasedInstr base delta ins ins := by
    cases target with
    | Direct =>
      simp only [ssa.lift.call_instr] at make
      obtain ⟨_, _, make⟩ := (bind_eq_ok _ _ _).mp make
      obtain rfl := (Result.ok_injective make).symm
      rfl
    | Import | Apply | Closure =>
      obtain rfl := (Result.ok_injective make).symm
      rfl
  obtain ⟨emitted, emit, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨movedEmitted, movedEmit, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  exact keep_x0_relocated (emit_relocated related same emit movedEmit) run movedRun

def keepCall (state : FnLift) (target : ssa.lift.CallTarget) (args : alloc.vec.Vec ssa.ValId)
    (exc : Option ssa.BlockId) (dst : ssa.ValId) :
    Result (core.result.Result Unit CompileError × FnLift) :=
  keepResult state target args exc dst ()

theorem keep_call_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {target : ssa.lift.CallTarget} {args : alloc.vec.Vec ssa.ValId} {exc : Option ssa.BlockId} {dst : ssa.ValId}
    (related : RelatedStates base delta source shifted)
    (run : keepCall source target args exc dst = ok (.Ok (), after))
    (movedRun : keepCall shifted target args exc dst = ok (.Ok (), movedAfter)) :
    RelatedStates base delta after movedAfter :=
  (keep_result_relocated related run movedRun).2

theorem x_args_eq {base delta : U32} {source shifted : FnLift}
    {input movedInput : LiftInput} (related : RelatedStates base delta source shifted)
    (sameCode : input.m = movedInput.m) (n : U32) (index : Usize) :
    FnLift.x_args source input n index = FnLift.x_args shifted movedInput n index := by
  have regs := congrArg FnLift.regs related.fields
  change shifted.regs = source.regs at regs
  simp only [FnLift.x_args, regs]
  apply congrArg (fun k => Std.bind _ k)
  funext result
  cases result <;> simp [core.result.Result.map_err, FnLift.x_args.closure.Insts.CoreOpsFunctionFnOnceTupleRegisterReadErrorCompileError.call_once,
    FnLift.register_error, FnLift.err, sameCode]

theorem local_callee_eq (source shifted : FnLift) (input movedInput : LiftInput)
    (sameCode : input.m = movedInput.m) (sameContext : input.mc = movedInput.mc) (label : U32) (index : Usize) :
    FnLift.local_callee source input label index = FnLift.local_callee shifted movedInput label index := by
  simp only [FnLift.local_callee, sameCode, sameContext, FnLift.err]

/-- The named call dispatcher covers local and external calls, their tail
forms, and the zero-argument BIF. -/
def NamedCallOpcode (opcode : U16) : Prop :=
  (opcode = 4#u16 ∨ opcode = 5#u16 ∨ opcode = 6#u16 ∨
    opcode = 7#u16 ∨ opcode = 8#u16 ∨ opcode = 78#u16) ∨ opcode = 9#u16

/-- BIF opcodes with operands, including the GC variants with a live-count operand. -/
def NamedBifOpcode (opcode : U16) : Prop :=
  opcode = 10#u16 ∨ opcode = 11#u16 ∨ opcode = 185#u16 ∨
    opcode = 124#u16 ∨ opcode = 125#u16 ∨ opcode = 152#u16

private theorem native_call_dispatch_parts {source after : FnLift} {input : LiftInput}
    {index block skip : Usize} {ins : beam.BeamInstr}
    (found : input.m.code.val[index.val]? = some ins)
    (opcode : NamedCallOpcode ins.opcode ∨ NamedBifOpcode ins.opcode)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after)) :
    0#usize = skip ∧
      FnLift.lift_named_call source input (alloc.vec.Vec.deref ins.args) ins.opcode index = ok (.Ok (), after) := by
  have shape : FnLift.lift_instr source input index block = (do
      let (r, next) ← FnLift.lift_named_call source input (alloc.vec.Vec.deref ins.args) ins.opcode index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch r
      match flow with
      | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame CompileError) residual
        ok (err, next)) := by
    rw [FnLift.lift_instr, LiftRegisters.indexed_of_getElem? input.m.code index ins found, bind_ok]
    rcases opcode with ((h | h | h | h | h | h) | h) | (h | h | h | h | h | h) <;> rw [h] <;> rfl
  rw [shape] at run
  obtain ⟨⟨res, next⟩, call, run⟩ := (bind_eq_ok _ _ _).mp run
  cases res with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok value =>
    cases value
    simp [core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨skipEq, eq⟩ := run
    subst next
    exact ⟨skipEq, call⟩

private theorem named_tail_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input movedInput : LiftInput} {index : Usize} {args : Slice beam.BeamArg} {op : U16}
    (related : RelatedStates base delta source shifted) (sameCode : input.m = movedInput.m)
    (sameContext : input.mc = movedInput.mc)
    (which : op = 5#u16 ∨ op = 6#u16 ∨ op = 8#u16 ∨ op = 78#u16)
    (run : FnLift.lift_named_call source input args op index = ok (.Ok (), after))
    (other : FnLift.lift_named_call shifted movedInput args op index = ok (.Ok (), movedAfter)) :
    RelatedStates base delta after movedAfter := by
  have finish {state moved : FnLift} {target : ssa.lift.CallTarget} {values : alloc.vec.Vec ssa.ValId}
      (pair : RelatedStates base delta state moved)
      (run : (do
        let out ← FnLift.terminate state (tailTerm target values)
        ok (core.result.Result.Ok (E := CompileError) (), out)) = ok (.Ok (), after))
      (other : (do
        let out ← FnLift.terminate moved (tailTerm target values)
        ok (core.result.Result.Ok (E := CompileError) (), out)) = ok (.Ok (), movedAfter)) :
      RelatedStates base delta after movedAfter := by
    obtain ⟨_, ended, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, movedEnded, other⟩ := (bind_eq_ok _ _ _).mp other
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2
    obtain rfl := (Prod.mk.inj (Result.ok_injective other)).2
    exact terminate_same_relocated pair ended movedEnded
  have flag := LiftTailDispatch.no_handler (LiftTailDispatch.named_tail_empty which run)
  have movedFlag := LiftTailDispatch.no_handler (LiftTailDispatch.named_tail_empty which other)
  rcases which with h | h | h | h
  all_goals rw [h] at run other
  all_goals unfold FnLift.lift_named_call at run other
  all_goals
    change Std.bind (alloc.vec.Vec.is_empty _) _ = _ at run other
    rw [flag, bind_ok] at run
    rw [movedFlag, bind_ok] at other
    simp only [↓reduceIte] at run other
  all_goals
    change Std.bind (Slice.index_usize args 0#usize) _ = _ at run other
    obtain ⟨_, nArg, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [nArg, bind_ok] at other
    obtain ⟨arity, nValue, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [nValue, bind_ok] at other
    simp only [lift, bind_ok] at run other
  all_goals
    first
    | change Std.bind (Slice.index_usize args 1#usize) _ = _ at run
      obtain ⟨_, labArg, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [labArg, bind_ok] at other
      obtain ⟨label, labValue, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [labValue, bind_ok, ← local_callee_eq source shifted input movedInput sameCode sameContext label index] at other
      obtain ⟨result, calleeRead, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [calleeRead, bind_ok] at other
      cases result with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok callee =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run other
        rw [← x_args_eq related sameCode] at other
        obtain ⟨result, collected, run⟩ := (bind_eq_ok _ _ _).mp run
        rw [collected, bind_ok] at other
        cases result with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | Ok values =>
          simp only [bind_ok] at run other
          exact finish (target := .Direct callee) (values := values) related
            (by rwa [← tail_emission_eq]) (by rwa [← tail_emission_eq])
    | change Std.bind (FnLift.x_args source input (UScalar.cast .U32 arity) index) _ = _ at run
      rw [← x_args_eq related sameCode] at other
      obtain ⟨result, collected, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [collected, bind_ok] at other
      cases result with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok values =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run other
        obtain ⟨operand, importArg, run⟩ := (bind_eq_ok _ _ _).mp run
        rw [importArg, bind_ok] at other
        obtain ⟨callee, imported, run⟩ := (bind_eq_ok _ _ _).mp run
        have imported' : FnLift.import shifted movedInput operand = ok callee := by
          simpa only [FnLift.import, ← sameContext] using imported
        rw [imported', bind_ok] at other
        obtain ⟨⟨target, st⟩, selected, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨mTarget, mSt⟩, mSelected, other⟩ := (bind_eq_ok _ _ _).mp other
        obtain ⟨rfl, pair⟩ := call_target_relocated related selected mSelected
        exact finish (target := target) (values := values) pair
          (by rwa [← tail_emission_eq]) (by rwa [← tail_emission_eq])

set_option maxHeartbeats 900000 in
private theorem named_keep_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input movedInput : LiftInput} {index : Usize} {args : Slice beam.BeamArg} {op : U16}
    (related : RelatedStates base delta source shifted) (sameCode : input.m = movedInput.m)
    (sameContext : input.mc = movedInput.mc) (which : op = 4#u16 ∨ op = 7#u16)
    (run : FnLift.lift_named_call source input args op index = ok (.Ok (), after))
    (other : FnLift.lift_named_call shifted movedInput args op index = ok (.Ok (), movedAfter)) :
    RelatedStates base delta after movedAfter := by
  rcases which with h | h
  all_goals rw [h] at run other
  all_goals unfold FnLift.lift_named_call at run other
  all_goals
    change Std.bind (Slice.index_usize args 0#usize) _ = _ at run other
    obtain ⟨_, nArg, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [nArg, bind_ok] at other
    obtain ⟨arity, nValue, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [nValue, bind_ok] at other
    simp only [lift, bind_ok] at run other
  case inl =>
    obtain ⟨_, labArg, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [labArg, bind_ok] at other
    obtain ⟨label, labValue, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [labValue, bind_ok, ← local_callee_eq source shifted input movedInput sameCode sameContext label index] at other
    obtain ⟨result, calleeRead, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [calleeRead, bind_ok] at other
    cases result with
    | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok callee =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run other
      rw [← x_args_eq related sameCode] at other
      obtain ⟨result, collected, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [collected, bind_ok] at other
      cases result with
      | Err err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok values =>
        simp only [bind_ok] at run other
        obtain ⟨⟨res, state⟩, edge, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨mRes, mState⟩, mEdge, other⟩ := (bind_eq_ok _ _ _).mp other
        cases res with
        | Err err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | Ok exc =>
          cases mRes with
          | Err err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at other
          | Ok mExc =>
            obtain ⟨rfl, pair⟩ := exception_edge_relocated related sameCode edge mEdge
            change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue mExc)) _ = _ at run other
            rw [bind_ok] at run other
            obtain ⟨⟨dst, ready⟩, allocated, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨⟨mDst, mReady⟩, mAllocated, other⟩ := (bind_eq_ok _ _ _).mp other
            obtain ⟨sameDst, pair⟩ := new_value_relocated pair allocated mAllocated
            subst mDst
            exact keep_call_relocated (target := .Direct callee) (args := values)
              (exc := mExc) (dst := dst) pair run other
  case inr =>
    rw [← x_args_eq related sameCode] at other
    obtain ⟨result, collected, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [collected, bind_ok] at other
    cases result with
    | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok values =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run other
      obtain ⟨⟨res, state⟩, edge, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨mRes, mState⟩, mEdge, other⟩ := (bind_eq_ok _ _ _).mp other
      cases res with
      | Err err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok exc =>
        cases mRes with
        | Err err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at other
        | Ok mExc =>
          obtain ⟨rfl, pair⟩ := exception_edge_relocated related sameCode edge mEdge
          change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue mExc)) _ = _ at run other
          rw [bind_ok] at run other
          obtain ⟨⟨dst, ready⟩, allocated, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨mDst, mReady⟩, mAllocated, other⟩ := (bind_eq_ok _ _ _).mp other
          obtain ⟨sameDst, pair⟩ := new_value_relocated pair allocated mAllocated
          subst mDst
          obtain ⟨operand, importArg, run⟩ := (bind_eq_ok _ _ _).mp run
          change Std.bind (Slice.index_usize args 1#usize) _ = _ at other
          rw [importArg, bind_ok] at other
          obtain ⟨callee, imported, run⟩ := (bind_eq_ok _ _ _).mp run
          have imported' : FnLift.import mReady movedInput operand = ok callee := by
            simpa only [FnLift.import, ← sameContext] using imported
          rw [imported', bind_ok] at other
          obtain ⟨⟨target, selected⟩, choose, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨mTarget, mSelected⟩, mChoose, other⟩ := (bind_eq_ok _ _ _).mp other
          obtain ⟨rfl, pair⟩ := call_target_relocated pair choose mChoose
          exact keep_call_relocated (target := target) (args := values) (exc := mExc) (dst := dst) pair run other

/-- The six named call dispatches keep the same call destination, arguments,
continuation and exception edge when lifting behind a larger literal pool. -/
theorem named_call_dispatch_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input movedInput : LiftInput} {index block skip movedSkip : Usize} {ins : beam.BeamInstr}
    (related : RelatedStates base delta source shifted) (sameCode : input.m = movedInput.m)
    (sameContext : input.mc = movedInput.mc)
    (found : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 4#u16 ∨ ins.opcode = 5#u16 ∨ ins.opcode = 6#u16 ∨
      ins.opcode = 7#u16 ∨ ins.opcode = 8#u16 ∨ ins.opcode = 78#u16)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : FnLift.lift_instr shifted movedInput index block = ok (.Ok movedSkip, movedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after movedAfter := by
  obtain ⟨rfl, call⟩ := native_call_dispatch_parts found (.inl (.inl opcode)) run
  obtain ⟨rfl, movedCall⟩ := native_call_dispatch_parts (sameCode ▸ found) (.inl (.inl opcode)) movedRun
  refine ⟨rfl, ?_⟩
  rcases opcode with h | h | h | h | h | h
  · exact named_keep_relocated related sameCode sameContext (.inl h) call movedCall
  · exact named_tail_relocated related sameCode sameContext (.inl h) call movedCall
  · exact named_tail_relocated related sameCode sameContext (.inr (.inl h)) call movedCall
  · exact named_keep_relocated related sameCode sameContext (.inr h) call movedCall
  · exact named_tail_relocated related sameCode sameContext (.inr (.inr (.inl h))) call movedCall
  · exact named_tail_relocated related sameCode sameContext (.inr (.inr (.inr h))) call movedCall

private theorem bif_mfa_eq (left right : FnLift) (input movedInput : LiftInput)
    (sameCode : input.m = movedInput.m) (sameContext : input.mc = movedInput.mc)
    (operand : beam.BeamArg) (index : Usize) :
    FnLift.bif_mfa left input operand index = FnLift.bif_mfa right movedInput operand index := by
  simp only [FnLift.bif_mfa, sameCode, sameContext, FnLift.err]

private def select_bif_arithmetic (state : FnLift) (input : LiftInput) (m f : U32)
    (args : alloc.vec.Vec ssa.ValId) (edge : Option ssa.BlockId) :
    Result (FnLift × Option ssa.lift.ArithmeticOp) := do
  if core.option.Option.is_none edge then
    if alloc.vec.Vec.len args = 2#usize then
      let erlang ← Array.index_usize input.extra BeamcCore.Lift.ssa.program.XA_ERLANG
      if m = erlang then
        let k ← lift (UScalar.cast .Usize f)
        let atom ← Slice.index_usize input.atoms k
        let text ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref atom
        let add ← Str.Insts.CoreCmpPartialEqStr.eq text (toStr "+")
        if add then ok (state, some .Add) else
          let sub ← Str.Insts.CoreCmpPartialEqStr.eq text (toStr "-")
          if sub then ok (state, some .Sub) else
            let mul ← Str.Insts.CoreCmpPartialEqStr.eq text (toStr "*")
            let op ← if mul then ok (some ssa.lift.ArithmeticOp.Mul) else ok none
            ok (state, op)
      else ok (state, none)
    else ok (state, none)
  else ok (state, none)

private theorem bif_arithmetic_selection {source shifted ready movedReady : FnLift}
    {input shiftedInput : LiftInput} {m f : U32} {args : alloc.vec.Vec ssa.ValId}
    {edge : Option ssa.BlockId} {chosen movedChosen : Option ssa.lift.ArithmeticOp}
    (extra : input.extra = shiftedInput.extra) (atoms : input.atoms = shiftedInput.atoms)
    (run : select_bif_arithmetic source input m f args edge = ok (ready, chosen))
    (other : select_bif_arithmetic shifted shiftedInput m f args edge = ok (movedReady, movedChosen)) :
    ready = source ∧ movedReady = shifted ∧ movedChosen = chosen := by
  have finish {op : Option ssa.lift.ArithmeticOp}
      (a : ok (source, op) = ok (ready, chosen)) (b : ok (shifted, op) = ok (movedReady, movedChosen)) :
      ready = source ∧ movedReady = shifted ∧ movedChosen = chosen := by
    obtain ⟨rfl, first⟩ := Prod.mk.inj (Result.ok_injective a)
    obtain ⟨rfl, second⟩ := Prod.mk.inj (Result.ok_injective b)
    exact ⟨rfl, rfl, second.symm.trans first⟩
  unfold select_bif_arithmetic at run other
  rw [← extra, ← atoms] at other
  by_cases foundEdge : core.option.Option.is_none edge
  · simp only [foundEdge, ite_true] at run other
    by_cases two : alloc.vec.Vec.len args = 2#usize
    · simp only [two, ite_true] at run other
      obtain ⟨erlang, erlangAt, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [erlangAt, bind_ok] at other
      by_cases erlangModule : m = erlang
      · simp only [erlangModule, ite_true, lift, bind_ok] at run other
        obtain ⟨atom, atomAt, run⟩ := (bind_eq_ok _ _ _).mp run
        rw [atomAt, bind_ok] at other
        obtain ⟨text, asText, run⟩ := (bind_eq_ok _ _ _).mp run
        rw [asText, bind_ok] at other
        obtain ⟨add, isAdd, run⟩ := (bind_eq_ok _ _ _).mp run
        rw [isAdd, bind_ok] at other
        cases add
        · simp only [Bool.false_eq_true, ite_false] at run other
          obtain ⟨sub, isSub, run⟩ := (bind_eq_ok _ _ _).mp run
          rw [isSub, bind_ok] at other
          cases sub
          · simp only [Bool.false_eq_true, ite_false] at run other
            obtain ⟨mul, isMul, run⟩ := (bind_eq_ok _ _ _).mp run
            rw [isMul, bind_ok] at other
            cases mul
            · simp only [Bool.false_eq_true, ite_false, bind_ok] at run other
              exact finish run other
            · simp only [ite_true, bind_ok] at run other
              exact finish run other
          · exact finish run other
        · exact finish run other
      · simp only [erlangModule, ite_false] at run other
        exact finish run other
    · simp only [two, ite_false] at run other
      exact finish run other
  · simp only [foundEdge] at run other
    exact finish run other

private theorem bif_instruction_fixed {base delta : U32} {d : ssa.ValId} {m f : U32}
    {args : alloc.vec.Vec ssa.ValId} {edge : Option ssa.BlockId}
    {arithmetic : Option ssa.lift.ArithmeticOp} {ins : ssa.SsaInstr}
    (built : ssa.lift.bif_instr d m f args edge arithmetic = ok ins) :
    RebasedInstr base delta ins ins := by
  cases arithmetic with
  | none =>
    obtain rfl := (Result.ok_injective built).symm
    rfl
  | some op =>
    cases op <;> simp only [ssa.lift.bif_instr] at built <;>
      obtain ⟨_, _, built⟩ := (bind_eq_ok _ _ _).mp built <;>
      obtain ⟨_, _, built⟩ := (bind_eq_ok _ _ _).mp built <;>
      obtain rfl := (Result.ok_injective built).symm <;> rfl

private def emit_bif_result (state : FnLift) (input : LiftInput) (m f : U32)
    (args : alloc.vec.Vec ssa.ValId) (edge : Option ssa.BlockId) (dst : beam.BeamArg)
    (index : Usize) : Result (core.result.Result Unit CompileError × FnLift) := do
  let (value, prepared) ← FnLift.new_val state .Term
  let (ready, chosen) ← select_bif_arithmetic prepared input m f args edge
  let ins ← ssa.lift.bif_instr value m f args edge chosen
  let emitted ← FnLift.emit ready ins
  FnLift.write emitted input dst value index

private theorem emit_bif_result_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input movedInput : LiftInput} {m f : U32} {args : alloc.vec.Vec ssa.ValId}
    {edge : Option ssa.BlockId} {dst : beam.BeamArg} {index : Usize}
    (related : RelatedStates base delta source shifted)
    (extra : input.extra = movedInput.extra) (atoms : input.atoms = movedInput.atoms)
    (run : emit_bif_result source input m f args edge dst index = ok (.Ok (), after))
    (other : emit_bif_result shifted movedInput m f args edge dst index = ok (.Ok (), movedAfter)) :
    RelatedStates base delta after movedAfter := by
  unfold emit_bif_result at run other
  obtain ⟨⟨value, allocated⟩, allocate, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨movedValue, movedAllocated⟩, movedAllocate, other⟩ := (bind_eq_ok _ _ _).mp other
  obtain ⟨valueEq, allocatedPair⟩ := new_value_relocated related allocate movedAllocate
  simp only [uncurry_apply_pair] at run other
  rw [valueEq] at other
  obtain ⟨⟨ready, chosen⟩, choose, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨movedReady, movedChosen⟩, movedChoose, other⟩ := (bind_eq_ok _ _ _).mp other
  obtain ⟨readyEq, movedReadyEq, choiceEq⟩ := bif_arithmetic_selection extra atoms choose movedChoose
  simp only [uncurry_apply_pair] at run other
  rw [readyEq] at run
  rw [movedReadyEq, choiceEq] at other
  obtain ⟨ins, build, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [build, bind_ok] at other
  obtain ⟨emitted, emit, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨movedEmitted, movedEmit, other⟩ := (bind_eq_ok _ _ _).mp other
  exact write_register_relocated (emit_relocated allocatedPair (bif_instruction_fixed build) emit movedEmit) run other

private theorem lift_bif_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input movedInput : LiftInput} {failure bifArg dst : beam.BeamArg}
    {operands : Slice beam.BeamArg} {index : Usize}
    (related : RelatedStates base delta source shifted) (sameCode : input.m = movedInput.m)
    (sameContext : input.mc = movedInput.mc) (extra : input.extra = movedInput.extra)
    (atoms : input.atoms = movedInput.atoms)
    (prepared : ∀ state i root, FnLift.lit_root state input i = ok root → root.val < base.val)
    (run : FnLift.lift_bif source input failure bifArg operands dst index = ok (.Ok (), after))
    (other : FnLift.lift_bif shifted movedInput failure bifArg operands dst index = ok (.Ok (), movedAfter)) :
    RelatedStates base delta after movedAfter := by
  unfold FnLift.lift_bif at run other
  rw [← bif_mfa_eq source shifted input movedInput sameCode sameContext bifArg index] at other
  obtain ⟨mfa, resolved, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [resolved, bind_ok] at other
  cases mfa with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok mfa =>
    obtain ⟨m, f⟩ := mfa
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run other
    obtain ⟨⟨status, ready⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨mStatus, movedReady⟩, mRead, other⟩ := (bind_eq_ok _ _ _).mp other
    cases status with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok values =>
      cases mStatus with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at other
      | Ok movedValues =>
        obtain ⟨valuesEq, readPair⟩ := read_list_relocated related sameContext (prepared source) read mRead
        simp only [uncurry_apply_pair, bind_ok] at run other
        rw [valuesEq] at other
        have effects := congrArg FnLift.effs readPair.fields
        have info := congrArg FnLift.fi readPair.fields
        change movedReady.effs = ready.effs at effects
        change movedReady.fi = ready.fi at info
        have effEq : FnLift.eff movedReady index = FnLift.eff ready index := by
          simp only [FnLift.eff, effects, info]
        rw [effEq] at other
        obtain ⟨effect, fetched, run⟩ := (bind_eq_ok _ _ _).mp run
        rw [fetched, bind_ok] at other
        by_cases total : effect.bif_total
        · simp only [total, ite_true] at run other
          change emit_bif_result ready input m f values none dst index = _ at run
          change emit_bif_result movedReady movedInput m f values none dst index = _ at other
          exact emit_bif_result_relocated readPair extra atoms run other
        · simp only [total] at run other
          obtain ⟨⟨status, withEdge⟩, failEdge, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨mStatus, movedWithEdge⟩, movedFailEdge, other⟩ := (bind_eq_ok _ _ _).mp other
          cases status with
          | Err err =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
          | Ok edge =>
            cases mStatus with
            | Err err =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at other
            | Ok movedEdge =>
              obtain ⟨edgeEq, edgePair⟩ := fail_edge_relocated readPair sameCode failEdge movedFailEdge
              simp only [uncurry_apply_pair, bind_ok] at run other
              rw [edgeEq] at other
              change emit_bif_result withEdge input m f values edge dst index = _ at run
              change emit_bif_result movedWithEdge movedInput m f values edge dst index = _ at other
              exact emit_bif_result_relocated edgePair extra atoms run other

private def named_bif_operands (gc : Bool) (args : Slice beam.BeamArg) :
    Result (beam.BeamArg × beam.BeamArg × Slice beam.BeamArg × beam.BeamArg) := do
  let n ← Slice.len args - (if gc then 4#usize else 3#usize)
  let failure ← Slice.index_usize args 0#usize
  let bifArg ← Slice.index_usize args (if gc then 2#usize else 1#usize)
  let start := if gc then 3#usize else 2#usize
  let stop ← start + n
  let values ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice beam.BeamArg)
    args { start, «end» := stop }
  let last ← Slice.len args - 1#usize
  let dst ← Slice.index_usize args last
  ok (failure, bifArg, values, dst)

private theorem named_bif_parts {state after : FnLift} {input : LiftInput}
    {args : Slice beam.BeamArg} {op : U16} {index : Usize} (opcode : NamedBifOpcode op)
    (run : FnLift.lift_named_call state input args op index = ok (.Ok (), after)) :
    ∃ failure bifArg values dst,
      named_bif_operands (op = 124#u16 || op = 125#u16 || op = 152#u16) args =
        ok (failure, bifArg, values, dst) ∧
      FnLift.lift_bif state input failure bifArg values dst index = ok (.Ok (), after) := by
  have shape : FnLift.lift_named_call state input args op index = (do
      let (failure, bifArg, values, dst) ←
        named_bif_operands (op = 124#u16 || op = 125#u16 || op = 152#u16) args
      let (status, next) ← FnLift.lift_bif state input failure bifArg values dst index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch status
      match flow with
      | .Continue _ => ok (core.result.Result.Ok (), next)
      | .Break residual => do
        let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame CompileError) residual
        ok (error, next)) := by
    rcases opcode with which | which | which | which | which | which <;> subst op <;>
      simp only [named_bif_operands, Std.bind_assoc, bind_ok, uncurry_apply_pair] <;> rfl
  rw [shape] at run
  obtain ⟨⟨failure, bifArg, values, dst⟩, operands, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨status, next⟩, lifted, run⟩ := (bind_eq_ok _ _ _).mp run
  cases status with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok value =>
    cases value
    simp [core.result.Result.Insts.CoreOpsTry.branch] at run
    subst next
    exact ⟨failure, bifArg, values, dst, operands, lifted⟩

/-- The BIF1–3 and GC_BIF1–3 dispatch paths preserve emission across
literal relocation, including arithmetic specialization and the failure edge. -/
theorem argument_bif_dispatch_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input movedInput : LiftInput} {index block skip movedSkip : Usize} {ins : beam.BeamInstr}
    (related : RelatedStates base delta source shifted) (sameCode : input.m = movedInput.m)
    (sameContext : input.mc = movedInput.mc) (extra : input.extra = movedInput.extra)
    (atoms : input.atoms = movedInput.atoms)
    (prepared : ∀ state i root, FnLift.lit_root state input i = ok root → root.val < base.val)
    (found : input.m.code.val[index.val]? = some ins)
    (opcode : NamedBifOpcode ins.opcode)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : FnLift.lift_instr shifted movedInput index block = ok (.Ok movedSkip, movedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after movedAfter := by
  obtain ⟨rfl, lifted⟩ := native_call_dispatch_parts found (.inr opcode) run
  obtain ⟨rfl, movedLifted⟩ := native_call_dispatch_parts (sameCode ▸ found) (.inr opcode) movedRun
  obtain ⟨failure, bifArg, values, dst, operands, result⟩ := named_bif_parts opcode lifted
  obtain ⟨mFailure, mBifArg, mValues, mDst, movedOperands, movedResult⟩ := named_bif_parts opcode movedLifted
  obtain ⟨rfl, rfl, rfl, rfl⟩ := Result.ok_injective (operands.symm.trans movedOperands)
  exact ⟨rfl, lift_bif_relocated related sameCode sameContext extra atoms prepared result movedResult⟩

private theorem named_bif0_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input movedInput : LiftInput} {index : Usize} {args : Slice beam.BeamArg}
    (related : RelatedStates base delta source shifted) (sameCode : input.m = movedInput.m)
    (sameContext : input.mc = movedInput.mc)
    (run : FnLift.lift_named_call source input args 9#u16 index = ok (.Ok (), after))
    (other : FnLift.lift_named_call shifted movedInput args 9#u16 index = ok (.Ok (), movedAfter)) :
    RelatedStates base delta after movedAfter := by
  unfold FnLift.lift_named_call at run other
  change Std.bind (Slice.index_usize args 0#usize) _ = _ at run other
  obtain ⟨operand, read, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [read, bind_ok, ← bif_mfa_eq source shifted input movedInput sameCode sameContext operand index] at other
  obtain ⟨mfa, resolved, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [resolved, bind_ok] at other
  cases mfa with
  | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok mfa =>
    obtain ⟨m, f⟩ := mfa
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run other
    obtain ⟨⟨dst, ready⟩, allocated, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨mDst, mReady⟩, mAllocated, other⟩ := (bind_eq_ok _ _ _).mp other
    obtain ⟨sameDst, pair⟩ := new_value_relocated related allocated mAllocated
    subst mDst
    obtain ⟨_, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, mEmitted, other⟩ := (bind_eq_ok _ _ _).mp other
    have pair := emit_relocated pair (by rfl) emitted mEmitted
    obtain ⟨dstOperand, read, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [read, bind_ok] at other
    obtain ⟨⟨status, _⟩, written, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨mStatus, _⟩, mWritten, other⟩ := (bind_eq_ok _ _ _).mp other
    cases status with
    | Err err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok value =>
      cases mStatus with
      | Err err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at other
      | Ok mValue =>
        cases value
        cases mValue
        simp at run other
        subst after movedAfter
        exact write_register_relocated pair written mWritten

/-- The production zero-argument BIF uses the same resolved atom pair and
continues with the same destination register after relocation. -/
theorem bif0_dispatch_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input movedInput : LiftInput} {index block skip movedSkip : Usize} {ins : beam.BeamInstr}
    (related : RelatedStates base delta source shifted) (sameCode : input.m = movedInput.m)
    (sameContext : input.mc = movedInput.mc)
    (found : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 9#u16)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : FnLift.lift_instr shifted movedInput index block = ok (.Ok movedSkip, movedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after movedAfter := by
  obtain ⟨rfl, call⟩ := native_call_dispatch_parts found (.inl (.inr opcode)) run
  obtain ⟨rfl, movedCall⟩ := native_call_dispatch_parts (sameCode ▸ found) (.inl (.inr opcode)) movedRun
  rw [opcode] at call movedCall
  exact ⟨rfl, named_bif0_relocated related sameCode sameContext call movedCall⟩

/-- Both synthetic entry jumps use the same label and ordered SSA arguments.
The new parameter register bindings and reduction check are already related
when the jump replaces the synthetic entry block's terminator. -/
theorem entry_jump_relocated {base delta : U32} {source shifted start movedStart : FnLift}
    {input shiftedInput : LiftInput} {entry : U32} {params : alloc.vec.Vec ssa.ValId}
    (related : RelatedStates base delta source shifted) (sameModule : input.m = shiftedInput.m)
    (run : EntryJump input entry params source start)
    (movedRun : EntryJump shiftedInput entry params shifted movedStart) :
    RelatedStates base delta start movedStart := by
  obtain ⟨blocks, regs, cur, label, target, args, initialized, read, resolved, finished⟩ := run
  obtain ⟨mBlocks, mRegs, mCur, mLabel, mTarget, mArgs, mInitialized, mRead, mResolved, mFinished⟩ := movedRun
  have sameInfo := congrArg FnLift.fi related.fields
  change shifted.fi = source.fi at sameInfo
  simp only [readEntryLabel, ← sameModule, sameInfo] at mRead
  unfold readEntryLabel at read
  obtain rfl := Result.ok_injective (mRead.symm.trans read)
  have entryPair := start_entry_relocated related initialized mInitialized
  change RelatedStates base delta (entryWithRegisters source blocks regs cur)
    (entryWithRegisters shifted mBlocks mRegs mCur) at entryPair
  rw [label_target_relocated entryPair sameModule, sameInfo, resolved] at mResolved
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective mResolved))
  obtain ⟨inside, _⟩ := start_entry_regs initialized
  obtain ⟨active, _, _, _⟩ := LiftEmission.start_entry_check inside initialized
  have current : (entryWithRegisters source blocks regs cur).cur = some entry := active
  exact terminate_relocated entryPair current (terminate_active_in_range current finished) finished mFinished

theorem initial_state_relocated (input shiftedInput : LiftInput) (info : ssa.program.FuncInfo)
    (labels : alloc.vec.Vec U32) {delta : U32}
    (offset : UScalar.cast .U32 (Slice.len shiftedInput.lits) -
      UScalar.cast .U32 (Slice.len input.lits) = ok delta) :
    RelatedStates (UScalar.cast .U32 (Slice.len input.lits)) delta
      (LiftFunction.initialState input info labels) (LiftFunction.initialState shiftedInput info labels) := by
  have arithmetic := UScalar.sub_equiv (UScalar.cast .U32 (Slice.len shiftedInput.lits))
    (UScalar.cast .U32 (Slice.len input.lits))
  rw [offset] at arithmetic
  refine ⟨rfl, arithmetic.2.1.trans (Nat.add_comm _ _),
    rfl, rfl, ?_⟩
  intro i b found
  simp [LiftFunction.initialState, alloc.vec.Vec.new] at found

private def splitBlockArrays (state : FnLift) (input : LiftInput) :=
  FnLift.split_blocks_loop state.new_lits state.lit_base state.fi.module state.fi.start state.fi.info_idx
    state.fi.end state.fi.fun_atom state.fi.arity state.lay state.bstart state.bend state.label_block
    state.effs state.entry_state state.live state.blocks state.val_types state.ssa_of state.param_regs
    state.regs state.cur state.hstack input.atoms input.extra input.m input.mc input.lits state.fi.start

theorem split_blocks_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput}
    (state : RelatedStates base delta source shifted) (sameModule : input.m = shiftedInput.m)
    (run : FnLift.split_blocks source input = ok (.Ok (), after))
    (shiftedRun : FnLift.split_blocks shifted shiftedInput = ok (.Ok (), shiftedAfter)) :
    RelatedStates base delta after shiftedAfter := by
  have sameSplit : splitBlockArrays shifted shiftedInput = splitBlockArrays source input := by
    unfold splitBlockArrays FnLift.split_blocks_loop
    rw [state.fields, ← sameModule]
    congr 1
  change Std.bind (splitBlockArrays source input) _ = _ at run
  change Std.bind (splitBlockArrays shifted shiftedInput) _ = _ at shiftedRun
  obtain ⟨⟨result, starts, ends, labels⟩, split, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [sameSplit, split, bind_ok] at shiftedRun
  obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2
  obtain rfl := (Prod.mk.inj (Result.ok_injective shiftedRun)).2
  exact ⟨state.originalBase, state.shiftedBase,
    congrArg (fun s : FnLift => { s with bstart := starts, bend := ends, label_block := labels }) state.fields,
    state.blockCount, state.blocks⟩

/-- Register layout depends on the same bytecode and function bounds in
both runs. It does not inspect the prepared or local literal pools. -/
theorem layout_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput}
    (state : RelatedStates base delta source shifted) (sameModule : input.m = shiftedInput.m)
    (run : FnLift.compute_layout source input = ok after)
    (shiftedRun : FnLift.compute_layout shifted shiftedInput = ok shiftedAfter) :
    RelatedStates base delta after shiftedAfter := by
  have sameInfo := congrArg FnLift.fi state.fields
  change shifted.fi = source.fi at sameInfo
  unfold FnLift.compute_layout at run shiftedRun
  rw [sameInfo, ← sameModule] at shiftedRun
  obtain ⟨mx, selected, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [selected, bind_ok] at shiftedRun
  obtain ⟨⟨x, y, f⟩, measured, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [measured, bind_ok] at shiftedRun
  change Std.bind (beam.MAX_REG + 2#u32) _ = _ at shiftedRun
  obtain ⟨cap, max, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [max, bind_ok] at shiftedRun
  obtain ⟨nx, clampX, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [clampX, bind_ok] at shiftedRun
  obtain ⟨ny, clampY, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [clampY, bind_ok] at shiftedRun
  by_cases large : f > cap
  · rw [ite_eq_left large] at run shiftedRun
    obtain rfl := (Result.ok_injective run).symm
    obtain rfl := (Result.ok_injective shiftedRun).symm
    exact ⟨state.originalBase, state.shiftedBase,
      congrArg (fun s : FnLift => { s with fi := source.fi, lay := ⟨nx, ny, cap⟩ }) state.fields,
      state.blockCount, state.blocks⟩
  · rw [ite_eq_right large] at run shiftedRun
    obtain rfl := (Result.ok_injective run).symm
    obtain rfl := (Result.ok_injective shiftedRun).symm
    exact ⟨state.originalBase, state.shiftedBase,
      congrArg (fun s : FnLift => { s with fi := source.fi, lay := ⟨nx, ny, f⟩ }) state.fields,
      state.blockCount, state.blocks⟩

private def livenessRows (state : FnLift) (live : alloc.vec.Vec U64) (width count : Usize) :=
  FnLift.liveness_loop0 state.new_lits state.lit_base state.fi state.lay state.bstart state.bend
    state.label_block state.effs state.entry_state live state.blocks state.val_types state.ssa_of
    state.param_regs state.regs state.cur state.hstack width count true

theorem liveness_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    (state : RelatedStates base delta source shifted)
    (run : FnLift.liveness source = ok after) (shiftedRun : FnLift.liveness shifted = ok shiftedAfter) :
    RelatedStates base delta after shiftedAfter := by
  have sameRows (live : alloc.vec.Vec U64) (width count : Usize) :
      livenessRows shifted live width count = livenessRows source live width count := by
    unfold livenessRows
    rw [state.fields]
    rfl
  have sameLayout := congrArg FnLift.lay state.fields
  have sameCount := congrArg FnLift.bstart state.fields
  have sameLive := congrArg FnLift.live state.fields
  change shifted.lay = source.lay at sameLayout
  change shifted.bstart = source.bstart at sameCount
  change shifted.live = source.live at sameLive
  unfold FnLift.liveness at run shiftedRun
  rw [sameLayout] at shiftedRun
  obtain ⟨width, words, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [words, bind_ok] at shiftedRun
  dsimp only at shiftedRun
  rw [sameCount] at shiftedRun
  obtain ⟨count, capacity, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [capacity, bind_ok, sameLive] at shiftedRun
  obtain ⟨initial, resized, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [resized, bind_ok] at shiftedRun
  rw [← sameLayout, ← sameCount] at shiftedRun
  have sameSize := congrArg alloc.vec.Vec.len sameCount
  change Std.bind (livenessRows source initial width (alloc.vec.Vec.len source.bstart)) _ = _ at run
  change Std.bind (livenessRows shifted initial width (alloc.vec.Vec.len shifted.bstart)) _ = _ at shiftedRun
  obtain ⟨live, analyzed, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [sameRows, sameSize, analyzed, bind_ok] at shiftedRun
  obtain rfl := (Result.ok_injective run).symm
  obtain rfl := (Result.ok_injective shiftedRun).symm
  exact ⟨state.originalBase, state.shiftedBase,
    congrArg (fun s : FnLift => { s with live }) state.fields, state.blockCount, state.blocks⟩

private def instructionEffects (state : FnLift) (input : LiftInput) :=
  FnLift.compute_effects_loop state.new_lits state.lit_base state.fi.module state.fi.start state.fi.info_idx
    state.fi.end state.fi.fun_atom state.fi.arity state.lay state.bstart state.bend state.label_block
    state.effs state.entry_state state.live state.blocks state.val_types state.ssa_of state.param_regs
    state.regs state.cur state.hstack input.atoms input.extra input.m input.mc input.lits state.fi.start

set_option maxHeartbeats 700000 in
theorem effects_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput}
    (state : RelatedStates base delta source shifted) (sameModule : input.m = shiftedInput.m)
    (run : FnLift.compute_effects source input = ok (.Ok (), after))
    (shiftedRun : FnLift.compute_effects shifted shiftedInput = ok (.Ok (), shiftedAfter)) :
    RelatedStates base delta after shiftedAfter := by
  have sameEffects : instructionEffects shifted shiftedInput = instructionEffects source input := by
    unfold instructionEffects
    rw [state.fields, ← sameModule]
    rfl
  change Std.bind (instructionEffects source input) _ = _ at run
  change Std.bind (instructionEffects shifted shiftedInput) _ = _ at shiftedRun
  obtain ⟨⟨result, effects⟩, computed, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [sameEffects, computed, bind_ok] at shiftedRun
  obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2
  obtain rfl := (Prod.mk.inj (Result.ok_injective shiftedRun)).2
  exact ⟨state.originalBase, state.shiftedBase, congrArg (fun s : FnLift => { s with effs := effects }) state.fields,
    state.blockCount, state.blocks⟩

private theorem emission_index_monotone {input : LiftInput} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input start finish) : start.2.val ≤ finish.2.val := by
  induction steps with
  | refl => exact Nat.le_refl _
  | skip _ _ advance ih => simp only [advance]; exact Nat.le_succ_of_le ih
  | emit _ _ _ advance ih => simp only [advance]; exact Nat.le_succ_of_le ih

/-- The real per-function schedules use the same blocks once their
initial states agree. A retained block is the only place where an
additional relocation proof is needed. -/
theorem scheduled_blocks_relocated {base delta : U32} {input shiftedInput : LiftInput}
    {start shiftedStart finish shiftedFinish : FnLift × Usize}
    (initial : RelatedStates base delta start.1 shiftedStart.1)
    (startIndex : start.2.val = shiftedStart.2.val)
    (finalIndex : finish.2.val = shiftedFinish.2.val)
    (first : LiftCfgSim.FunctionEmissionSteps input start finish)
    (second : LiftCfgSim.FunctionEmissionSteps shiftedInput shiftedStart shiftedFinish)
    (blockStep : ∀ (b : Usize) before moved after movedAfter,
      RelatedStates base delta before moved →
      FnLift.lift_block before input b = ok (.Ok (), after) →
      FnLift.lift_block moved shiftedInput b = ok (.Ok (), movedAfter) →
      RelatedStates base delta after movedAfter) :
    RelatedStates base delta finish.1 shiftedFinish.1 := by
  induction first generalizing shiftedFinish with
  | refl =>
    cases second with
    | refl => exact initial
    | skip prior _ next =>
      have monotone := emission_index_monotone prior
      simp only at *
      omega
    | emit prior _ _ next =>
      have monotone := emission_index_monotone prior
      simp only at *
      omega
  | @skip before b next previous absent advance ih =>
    cases second with
    | refl =>
      have monotone := emission_index_monotone previous
      simp only at *
      omega
    | @skip moved j jnext prior _ movedAdvance =>
      exact ih (shiftedFinish := (moved, j)) (by simp only at *; omega) prior
    | @emit moved movedAfter j jnext prior present _ movedAdvance =>
      have same : b.val = j.val := by simp only at *; omega
      have state := ih (shiftedFinish := (moved, j)) same prior
      have table := congrArg FnLift.ssa_of state.fields
      change moved.ssa_of = before.ssa_of at table
      obtain ⟨id, available, live⟩ := present
      rw [table, ← same, absent] at available
      exact (live (Option.some.inj available).symm).elim
  | @emit before after b next previous present emitted advance ih =>
    cases second with
    | refl =>
      have monotone := emission_index_monotone previous
      simp only at *
      omega
    | @skip moved j jnext prior absent movedAdvance =>
      have same : b.val = j.val := by simp only at *; omega
      have state := ih (shiftedFinish := (moved, j)) same prior
      have table := congrArg FnLift.ssa_of state.fields
      change moved.ssa_of = before.ssa_of at table
      obtain ⟨id, available, live⟩ := present
      rw [table, ← same, available] at absent
      exact (live (Option.some.inj absent)).elim
    | @emit moved movedAfter j jnext prior _ movedEmitted movedAdvance =>
      have same : b.val = j.val := by simp only at *; omega
      have state := ih (shiftedFinish := (moved, j)) same prior
      have blockEq : j = b := UScalar.eq_of_val_eq same.symm
      subst j
      exact blockStep _ _ _ _ _ state emitted movedEmitted

private def handlerColumns (effect : BeamcCore.Lift.ssa.lift.Eff) :=
  (effect.push, effect.pop, effect.trim)

private def handlerRows (effects : alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff) := effects.val.map handlerColumns

/-- The function-relative indexing and the three handler fields used by
the emission-time stack transition. -/
def HandlerEffects (state : FnLift) := (state.fi.start, handlerRows state.effs)

private theorem zero_rebase_states (state : FnLift) : RelatedStates state.lit_base 0#u32 state state := by
  refine ⟨rfl, by simp, rfl, rfl, ?_⟩
  intro i row found
  refine ⟨row, found, rfl, rfl, ?_⟩
  intro j instr item
  refine ⟨instr, item, ?_⟩
  cases instr <;> simp [RebasedInstr]

private abbrev HandlerStack := alloc.vec.Vec (U32 × U32 × Bool)

private theorem handler_label_relocated {base delta : U32} {source shifted : FnLift}
    {input shiftedInput : LiftInput} (related : RelatedStates base delta source shifted)
    (sameModule : input.m = shiftedInput.m) (label : U32) (index : Usize) :
    FnLift.block_of_label shifted shiftedInput label index = FnLift.block_of_label source input label index := by
  have labels := congrArg FnLift.label_block related.fields
  change shifted.label_block = source.label_block at labels
  simp only [FnLift.block_of_label, FnLift.err, labels, ← sameModule]

/-- Enqueueing a handler successor consults only its existing entry stack.
The scheduled row and entry-table update are shared by the paired runs. -/
theorem propagate_handler_relocated {base delta : U32} {source shifted after : FnLift}
    {input shiftedInput : LiftInput} {work nextWork : alloc.vec.Vec U32} {block index : Usize}
    {stack : HandlerStack} (related : RelatedStates base delta source shifted)
    (run : FnLift.propagate source input work block stack index = ok (.Ok (), after, nextWork)) :
    ∃ moved, FnLift.propagate shifted shiftedInput work block stack index = ok (.Ok (), moved, nextWork) ∧
      RelatedStates base delta after moved ∧ HandlerEffects after = HandlerEffects source := by
  have entries := congrArg FnLift.entry_state related.fields
  change shifted.entry_state = source.entry_state at entries
  unfold FnLift.propagate at run
  obtain ⟨stored, read, run⟩ := (bind_eq_ok _ _ _).mp run
  cases stored with
  | none =>
    obtain ⟨saved, cloned, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, writeBack⟩, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [lift, bind_ok] at run
    obtain ⟨actualWork, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    have final : ({ source with entry_state := writeBack (some saved) }, actualWork) = (after, nextWork) :=
      (congrArg Prod.snd (Result.ok_injective run))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj final
    refine ⟨{ shifted with entry_state := writeBack (some saved) }, ?_, RelatedStates.mk
      related.originalBase related.shiftedBase
      (congrArg (fun s : FnLift => { s with entry_state := writeBack (some saved) }) related.fields)
      related.blockCount related.blocks, rfl⟩
    simp only [FnLift.propagate, entries, read, cloned, indexed, pushed, lift, bind_ok]
    rfl
  | some existing =>
    obtain ⟨different, comparison, run⟩ := (bind_eq_ok _ _ _).mp run
    cases different
    · have final : (source, work) = (after, nextWork) := congrArg Prod.snd (Result.ok_injective run)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj final
      exact ⟨shifted, by simp only [FnLift.propagate, entries, read, bind_ok, comparison,
        Bool.false_eq_true, ite_false], related, rfl⟩
    · simp [bind_eq_ok] at run

private abbrev HandlerWorkCursor := FnLift × alloc.vec.Vec U32 × Usize
private abbrev HandlerWorkResult := core.result.Result Unit CompileError × FnLift × alloc.vec.Vec U32

private def handlerEdgeBody (input : LiftInput) (edges : Slice U32) (stack : HandlerStack)
    (index : Usize) (cursor : HandlerWorkCursor) :=
  FnLift.propagate_edges_loop.body input.atoms input.extra input.m input.mc input.lits edges stack index
    cursor.1 cursor.2.1 cursor.2.2

private theorem handler_edge_progress {input : LiftInput} {edges : Slice U32} {stack : HandlerStack}
    {index cursorIndex : Usize} {state : FnLift} {work : alloc.vec.Vec U32}
    {flow : ControlFlow HandlerWorkCursor HandlerWorkResult}
    (inside : cursorIndex < Slice.len edges)
    (run : handlerEdgeBody input edges stack index (state, work, cursorIndex) = ok flow) :
    (∃ label block after nextWork nextIndex,
      Slice.index_usize edges cursorIndex = ok label ∧
      FnLift.block_of_label state input label index = ok (.Ok block) ∧
      FnLift.propagate state input work block stack index = ok (.Ok (), after, nextWork) ∧
      cursorIndex + 1#usize = ok nextIndex ∧ flow = .cont (after, nextWork, nextIndex)) ∨
    ∃ err after nextWork, flow = .done (.Err err, after, nextWork) := by
  simp only [handlerEdgeBody, FnLift.propagate_edges_loop.body, ite_eq_left inside] at run
  obtain ⟨label, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨resolved, labelAt, run⟩ := (bind_eq_ok _ _ _).mp run
  cases resolved with
  | Err err =>
    exact .inr ⟨err, state, work, by
      simpa [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] using run.symm⟩
  | Ok block =>
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue block)) _ = _ at run
    rw [bind_ok] at run
    obtain ⟨⟨added, after, nextWork⟩, scheduled, run⟩ := (bind_eq_ok _ _ _).mp run
    cases added with
    | Err err =>
      exact .inr ⟨err, after, nextWork, by
        simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] using run.symm⟩
    | Ok accepted =>
      cases accepted
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at run
      rw [bind_ok] at run
      obtain ⟨next, increment, run⟩ := (bind_eq_ok _ _ _).mp run
      exact .inl ⟨label, block, after, nextWork, next, indexed, labelAt, scheduled, increment,
        (Result.ok_injective run).symm⟩

/-- The actual handler-edge walk enqueues the same blocks in the same
order, even when relocation already changed the function's block rows. -/
theorem handler_edges_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput} {work nextWork movedWork : alloc.vec.Vec U32}
    {edges : Slice U32} {stack : HandlerStack} {index : Usize}
    (related : RelatedStates base delta source shifted) (sameModule : input.m = shiftedInput.m)
    (run : FnLift.propagate_edges source input work edges stack index = ok (.Ok (), after, nextWork))
    (movedRun : FnLift.propagate_edges shifted shiftedInput work edges stack index =
      ok (.Ok (), shiftedAfter, movedWork)) :
    RelatedStates base delta after shiftedAfter ∧ nextWork = movedWork ∧
      HandlerEffects after = HandlerEffects source := by
  let left := handlerEdgeBody input edges stack index
  let right := handlerEdgeBody shiftedInput edges stack index
  let inv (cursor : HandlerWorkCursor) := ∃ moved, RelatedStates base delta cursor.1 moved ∧
    loop right (moved, cursor.2.1, cursor.2.2) = ok (.Ok (), shiftedAfter, movedWork) ∧
      HandlerEffects cursor.1 = HandlerEffects source
  let post (out : HandlerWorkResult) := out.1 = .Ok () →
    RelatedStates base delta out.2.1 shiftedAfter ∧ out.2.2 = movedWork ∧
      HandlerEffects out.2.1 = HandlerEffects source
  have leftRun : loop left (source, work, 0#usize) = ok (.Ok (), after, nextWork) := run
  have rightRun : loop right (shifted, work, 0#usize) = ok (.Ok (), shiftedAfter, movedWork) := movedRun
  apply loop_success left inv post ?_ ?_ (source, work, 0#usize) (.Ok (), after, nextWork)
    ⟨shifted, related, rightRun, rfl⟩ leftRun rfl
  · rintro ⟨state, work, k⟩ next ⟨moved, aligned, other, preserved⟩ one
    change RelatedStates base delta state moved at aligned
    change loop right (moved, work, k) = _ at other
    by_cases inside : k < Slice.len edges
    · rcases handler_edge_progress inside one with
        ⟨label, block, after, nextWork, nextIndex, indexed, resolved, scheduled, added, flow⟩ | ⟨_, _, _, no⟩
      · obtain rfl := ControlFlow.cont.inj flow
        obtain ⟨movedAfter, movedScheduled, nextPair, stable⟩ :=
          propagate_handler_relocated (shiftedInput := shiftedInput) aligned scheduled
        have movedLabel := (handler_label_relocated aligned sameModule label index).trans resolved
        have nextStep : right (moved, work, k) = ok (.cont (movedAfter, nextWork, nextIndex)) := by
          simp only [right, handlerEdgeBody, FnLift.propagate_edges_loop.body, ite_eq_left inside,
            indexed, movedLabel, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, movedScheduled]
          change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
          rw [bind_ok, added, bind_ok]
        rw [loop.eq_1, nextStep, bind_ok] at other
        exact ⟨movedAfter, nextPair, other, stable.trans preserved⟩
      · cases no
    · simp only [left, handlerEdgeBody, FnLift.propagate_edges_loop.body, ite_eq_right inside] at one
      cases Result.ok_injective one
  · rintro ⟨state, work, k⟩ out ⟨moved, aligned, other, preserved⟩ one success
    change RelatedStates base delta state moved at aligned
    change loop right (moved, work, k) = _ at other
    by_cases inside : k < Slice.len edges
    · rcases handler_edge_progress inside one with ⟨_, _, _, _, _, _, _, _, _, impossible⟩ | ⟨_, _, _, err⟩
      · cases impossible
      · cases ControlFlow.done.inj err
        cases success
    · have terminal : right (moved, work, k) = ok (.done (.Ok (), moved, work)) := by
        simp only [right, handlerEdgeBody, FnLift.propagate_edges_loop.body, ite_eq_right inside]
      rw [loop.eq_1, terminal, bind_ok] at other
      have pair := congrArg Prod.snd (Result.ok_injective other)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
      simp only [left, handlerEdgeBody, FnLift.propagate_edges_loop.body, ite_eq_right inside] at one
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective one)).symm
      exact ⟨aligned, rfl, preserved⟩

/-- One real handler-analysis instruction propagates its normal successors
and its pushed handler, with equal pending work and stack on both runs. -/
theorem handler_instruction_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput} {work nextWork movedWork : alloc.vec.Vec U32}
    {stack nextStack movedStack : HandlerStack} {index : Usize} {keep movedKeep : Bool}
    (related : RelatedStates base delta source shifted) (sameModule : input.m = shiftedInput.m)
    (run : FnLift.handler_instruction source input work stack index = ok (.Ok keep, after, nextWork, nextStack))
    (movedRun : FnLift.handler_instruction shifted shiftedInput work stack index =
      ok (.Ok movedKeep, shiftedAfter, movedWork, movedStack)) :
    keep = movedKeep ∧ RelatedStates base delta after shiftedAfter ∧ nextWork = movedWork ∧
      nextStack = movedStack ∧ HandlerEffects after = HandlerEffects source := by
  have info := congrArg FnLift.fi related.fields
  have effects := congrArg FnLift.effs related.fields
  change shifted.fi = source.fi at info
  change shifted.effs = source.effs at effects
  have eff : FnLift.eff shifted index = FnLift.eff source index := by
    simp only [FnLift.eff, info, effects]
  unfold FnLift.handler_instruction at run movedRun
  obtain ⟨effect, read, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [eff, read, bind_ok] at movedRun
  obtain ⟨copy, cloned, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [cloned, bind_ok] at movedRun
  obtain ⟨⟨valid, stack'⟩, applied, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [applied, bind_ok] at movedRun
  cases valid
  · simp [bind_eq_ok] at run
  · change Std.bind (FnLift.propagate_edges source input work (alloc.vec.Vec.deref copy.edges) stack' index)
        _ = _ at run
    change Std.bind (FnLift.propagate_edges shifted shiftedInput work (alloc.vec.Vec.deref copy.edges) stack' index)
        _ = _ at movedRun
    obtain ⟨⟨status, state, pending⟩, scheduled, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨movedStatus, movedState, movedPending⟩, movedScheduled, movedRun⟩ :=
      (bind_eq_ok _ _ _).mp movedRun
    cases status with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
    | Ok status =>
      cases status
      cases movedStatus with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at movedRun
      | Ok status =>
        cases status
        obtain ⟨states, rfl, preserved⟩ := handler_edges_relocated related sameModule scheduled movedScheduled
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at run movedRun
        rw [bind_ok] at run movedRun
        cases catches : copy.push with
        | none =>
          rw [catches] at run movedRun
          have left := Result.ok_injective run
          have right := Result.ok_injective movedRun
          simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at left right
          obtain ⟨rfl, rfl, rfl, rfl⟩ := left
          obtain ⟨rfl, rfl, rfl, rfl⟩ := right
          exact ⟨rfl, states, rfl, rfl, preserved⟩
        | some entry =>
          obtain ⟨slot, lab, kind⟩ := entry
          rw [catches] at run movedRun
          have resolved := handler_label_relocated states sameModule lab index
          obtain ⟨result, labelAt, run⟩ := (bind_eq_ok _ _ _).mp run
          change Std.bind (FnLift.block_of_label movedState shiftedInput lab index) _ = _ at movedRun
          rw [resolved, labelAt, bind_ok] at movedRun
          cases result with
          | Err err =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
          | Ok block =>
            change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue block)) _ = _ at run movedRun
            rw [bind_ok] at run movedRun
            obtain ⟨⟨result, final, pending'⟩, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
            cases result with
            | Err err =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
            | Ok status =>
              cases status
              obtain ⟨movedFinal, movedPushed, finalPair, stable⟩ :=
                propagate_handler_relocated (shiftedInput := shiftedInput) states pushed
              change Std.bind (FnLift.propagate movedState shiftedInput pending block stack' index) _ = _ at movedRun
              rw [movedPushed, bind_ok] at movedRun
              change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at run movedRun
              rw [bind_ok] at run movedRun
              have left := Result.ok_injective run
              have right := Result.ok_injective movedRun
              simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at left right
              obtain ⟨rfl, rfl, rfl, rfl⟩ := left
              obtain ⟨rfl, rfl, rfl, rfl⟩ := right
              exact ⟨rfl, finalPair, rfl, rfl, stable.trans preserved⟩

private abbrev HandlerBlockCursor := FnLift × alloc.vec.Vec U32 × HandlerStack × Usize

private abbrev HandlerBlockResult :=
  core.result.Result Bool CompileError × FnLift × alloc.vec.Vec U32 × HandlerStack

private def handlerBlockBody (input : LiftInput) (stop : Usize) (cursor : HandlerBlockCursor) :=
  FnLift.handler_reaches_block_end_loop.body input.atoms input.extra input.m input.mc input.lits stop
    cursor.1 cursor.2.1 cursor.2.2.1 cursor.2.2.2

/-- The production block walker processes equal pending handler work until
the same terminator or bytecode boundary, with related lifter states. -/
theorem handler_reaches_end_relocated {base delta : U32} {original shifted final movedFinal : FnLift}
    {input movedInput : LiftInput} {work finalWork movedWork : alloc.vec.Vec U32}
    {handlers finalStack movedStack : HandlerStack} {start stop : Usize} {reached movedReached : Bool}
    (related : RelatedStates base delta original shifted) (sameModule : input.m = movedInput.m)
    (forward : FnLift.handler_reaches_block_end original input work handlers start stop =
      ok (.Ok reached, final, finalWork, finalStack))
    (shiftedRun : FnLift.handler_reaches_block_end shifted movedInput work handlers start stop =
      ok (.Ok movedReached, movedFinal, movedWork, movedStack)) :
    reached = movedReached ∧ RelatedStates base delta final movedFinal ∧
      finalWork = movedWork ∧ finalStack = movedStack ∧ HandlerEffects final = HandlerEffects original := by
  let first := handlerBlockBody input stop
  let second := handlerBlockBody movedInput stop
  let goal : HandlerBlockResult := (.Ok movedReached, movedFinal, movedWork, movedStack)
  let inv (cursor : HandlerBlockCursor) := ∃ moved, RelatedStates base delta cursor.1 moved ∧
    loop second (moved, cursor.2.1, cursor.2.2.1, cursor.2.2.2) = ok goal ∧
      HandlerEffects cursor.1 = HandlerEffects original
  let post (out : HandlerBlockResult) := ∀ reached, out.1 = .Ok reached →
    reached = movedReached ∧ RelatedStates base delta out.2.1 movedFinal ∧
      out.2.2.1 = movedWork ∧ out.2.2.2 = movedStack ∧ HandlerEffects out.2.1 = HandlerEffects original
  have sameAdvance (moved : FnLift) (work : alloc.vec.Vec U32)
      (stack : HandlerStack) (index : Usize) (inside : ¬ stop ≤ index)
      (more : loop second (moved, work, stack, index) = ok goal) :
      ∃ keep after pending handlers,
        FnLift.handler_instruction moved movedInput work stack index = ok (.Ok keep, after, pending, handlers) ∧
        (keep = true → ∀ next, index + 1#usize = ok next →
          loop second (after, pending, handlers, next) = ok goal) ∧
        (keep = false → goal = (.Ok false, after, pending, handlers)) := by
    rw [loop.eq_1] at more
    simp only [second, handlerBlockBody, FnLift.handler_reaches_block_end_loop.body,
      ge_iff_le, ite_eq_right inside] at more
    obtain ⟨flow, one, more⟩ := (bind_eq_ok _ _ _).mp more
    obtain ⟨⟨status, after, pending, handlers⟩, emitted, one⟩ := (bind_eq_ok _ _ _).mp one
    cases status with
    | Err err =>
      obtain rfl := (Result.ok_injective one).symm
      cases congrArg Prod.fst (Result.ok_injective more)
    | Ok keep =>
      cases keep with
      | false =>
        obtain rfl := (Result.ok_injective one).symm
        exact ⟨false, after, pending, handlers, emitted, by simp,
          fun _ => (Result.ok_injective more).symm⟩
      | true =>
        refine ⟨true, after, pending, handlers, emitted, ?_, by simp⟩
        intro _ next added
        change Std.bind (index + 1#usize) _ = _ at one
        rw [added, bind_ok] at one
        obtain rfl := (Result.ok_injective one).symm
        exact more
  have left : loop first (original, work, handlers, start) = ok (.Ok reached, final, finalWork, finalStack) := forward
  have right : loop second (shifted, work, handlers, start) = ok goal := shiftedRun
  apply loop_success first inv post ?_ ?_ (original, work, handlers, start) _
    ⟨shifted, related, right, rfl⟩ left reached rfl
  · rintro ⟨state, work, stack, index⟩ next ⟨moved, related, more, preserved⟩ step
    simp only [first, handlerBlockBody, FnLift.handler_reaches_block_end_loop.body, ge_iff_le] at step
    split at step
    · cases Result.ok_injective step
    · rename_i inside
      obtain ⟨⟨status, after, pending, handlers⟩, emitted, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err => cases Result.ok_injective step
      | Ok keep =>
        cases keep with
        | false => cases Result.ok_injective step
        | true =>
          obtain ⟨cursor, increment, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := ControlFlow.cont.inj (Result.ok_injective step)
          obtain ⟨movedKeep, movedAfter, movedPending, movedHandlers, movedStep, continues, _⟩ :=
            sameAdvance moved work stack index inside more
          obtain ⟨rfl, relation, rfl, rfl, stable⟩ := handler_instruction_relocated related sameModule emitted movedStep
          exact ⟨movedAfter, relation, continues rfl cursor increment, stable.trans preserved⟩
  · rintro ⟨state, work, stack, index⟩ out ⟨moved, related, more, preserved⟩ step reached closed
    simp only [first, handlerBlockBody, FnLift.handler_reaches_block_end_loop.body, ge_iff_le] at step
    split at step
    · rename_i boundary
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      cases closed
      rw [loop.eq_1] at more
      simp only [second, handlerBlockBody, FnLift.handler_reaches_block_end_loop.body, ge_iff_le,
        ite_eq_left boundary, bind_ok] at more
      have same := Result.ok_injective more
      change (core.result.Result.Ok true, moved, work, stack) = (core.result.Result.Ok movedReached, movedFinal, movedWork, movedStack) at same
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at same
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same
      exact ⟨rfl, related, rfl, rfl, preserved⟩
    · rename_i inside
      obtain ⟨⟨status, after, pending, handlers⟩, emitted, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
        cases closed
      | Ok keep =>
        cases keep with
        | true =>
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        | false =>
          obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
          cases closed
          obtain ⟨movedKeep, movedAfter, movedPending, movedHandlers, movedStep, _, ends⟩ :=
            sameAdvance moved work stack index inside more
          obtain ⟨rfl, relation, rfl, rfl, stable⟩ := handler_instruction_relocated related sameModule emitted movedStep
          have same := ends rfl
          change (core.result.Result.Ok movedReached, movedFinal, movedWork, movedStack) = (core.result.Result.Ok false, movedAfter, pending, handlers) at same
          simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at same
          obtain ⟨rfl, rfl, rfl, rfl⟩ := same
          exact ⟨rfl, relation, rfl, rfl, stable.trans preserved⟩

/-- Relocation preserves one full pop from the handler-analysis worklist:
the entry lookup, intra-block walk and possible fallthrough enqueue. -/
theorem handler_block_relocated {base delta : U32} {source moved after movedAfter : FnLift}
    {input movedInput : LiftInput} {work nextWork movedWork : alloc.vec.Vec U32} {block : Usize}
    (related : RelatedStates base delta source moved) (sameModule : input.m = movedInput.m)
    (run : FnLift.handler_block source input work block = ok (.Ok (), after, nextWork))
    (movedRun : FnLift.handler_block moved movedInput work block = ok (.Ok (), movedAfter, movedWork)) :
    RelatedStates base delta after movedAfter ∧ nextWork = movedWork ∧
      HandlerEffects after = HandlerEffects source := by
  have entryEq := congrArg FnLift.entry_state related.fields
  have startEq := congrArg FnLift.bstart related.fields
  have endEq := congrArg FnLift.bend related.fields
  change moved.entry_state = source.entry_state at entryEq
  change moved.bstart = source.bstart at startEq
  change moved.bend = source.bend at endEq
  unfold FnLift.handler_block at run movedRun
  rw [entryEq] at movedRun
  obtain ⟨entry, found, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [found, bind_ok] at movedRun
  cases entry with
  | none =>
    have left := Result.ok_injective run
    have right := Result.ok_injective movedRun
    cases (Prod.mk.inj left).2
    cases (Prod.mk.inj right).2
    exact ⟨related, rfl, rfl⟩
  | some stack =>
    dsimp only at movedRun
    obtain ⟨initial, cloned, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [cloned, bind_ok] at movedRun
    obtain ⟨start, startAt, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [startEq, startAt, bind_ok] at movedRun
    obtain ⟨stop, stopAt, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [endEq, stopAt, bind_ok] at movedRun
    obtain ⟨⟨status, current, pending, last⟩, walked, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨movedStatus, movedCurrent, movedPending, movedLast⟩, movedWalked, movedRun⟩ :=
      (bind_eq_ok _ _ _).mp movedRun
    cases status with
    | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
    | Ok finished =>
      cases movedStatus with
      | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at movedRun
      | Ok movedFinished =>
        obtain ⟨rfl, paired, rfl, rfl, preserved⟩ := handler_reaches_end_relocated related sameModule walked movedWalked
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue finished)) _ = _ at run movedRun
        rw [bind_ok] at run movedRun
        cases finished
        · have left := Result.ok_injective run
          have right := Result.ok_injective movedRun
          cases (Prod.mk.inj left).2
          cases (Prod.mk.inj right).2
          exact ⟨paired, rfl, preserved⟩
        · dsimp only at movedRun
          obtain ⟨next, advance, run⟩ := (bind_eq_ok _ _ _).mp run
          rw [advance, bind_ok] at movedRun
          have startEq := congrArg FnLift.bstart paired.fields
          have endEq := congrArg FnLift.bend paired.fields
          change movedCurrent.bstart = current.bstart at startEq
          change movedCurrent.bend = current.bend at endEq
          rw [startEq] at movedRun
          by_cases inside : next < alloc.vec.Vec.len current.bstart
          · simp only [ite_eq_left inside] at run movedRun
            obtain ⟨index, found, run⟩ := (bind_eq_ok _ _ _).mp run
            rw [endEq, found, bind_ok] at movedRun
            obtain ⟨⟨status, state, pending⟩, scheduled, run⟩ := (bind_eq_ok _ _ _).mp run
            cases status with
            | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
            | Ok unitValue =>
              cases unitValue
              obtain ⟨movedState, scheduledMoved, finalPair, stable⟩ :=
                propagate_handler_relocated (shiftedInput := movedInput) paired scheduled
              rw [scheduledMoved, bind_ok] at movedRun
              change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at run movedRun
              rw [bind_ok] at run movedRun
              cases (Prod.mk.inj (Result.ok_injective run)).2
              cases (Prod.mk.inj (Result.ok_injective movedRun)).2
              exact ⟨finalPair, rfl, stable.trans preserved⟩
          · simp only [ite_eq_right inside] at run movedRun
            cases (Prod.mk.inj (Result.ok_injective run)).2
            cases (Prod.mk.inj (Result.ok_injective movedRun)).2
            exact ⟨paired, rfl, preserved⟩

private def handlerAnalysisBody (input : LiftInput) (cursor : HandlerWorkCursor) :=
  FnLift.handler_analysis_loop.body input.atoms input.extra input.m.name input.m.atoms input.m.exports
    input.m.imports input.m.funs input.m.literals input.m.records input.m.lines input.m.type_chunk
    input.m.code input.m.max_opcode input.m.label_count input.m.function_count input.m.locals
    input.m.strings input.m.line_files input.m.meta_chunk input.m.attr_chunk input.m.cinf_chunk
    input.m.on_load input.m.nifs input.m.code_format input.mc input.lits cursor.1 cursor.2.1 cursor.2.2

/-- The production outer analysis loop consumes the same sequence of block
indices in both runs, even when a normal or exceptional edge extends the queue. -/
theorem handler_analysis_walk_relocated {base delta : U32} {source moved after movedAfter : FnLift}
    {input movedInput : LiftInput} {work : alloc.vec.Vec U32} {index : Usize}
    (related : RelatedStates base delta source moved) (sameModule : input.m = movedInput.m)
    (run : loop (handlerAnalysisBody input) (source, work, index) = ok (.Ok (), after))
    (movedRun : loop (handlerAnalysisBody movedInput) (moved, work, index) = ok (.Ok (), movedAfter)) :
    RelatedStates base delta after movedAfter ∧ HandlerEffects after = HandlerEffects source := by
  let first := handlerAnalysisBody input
  let second := handlerAnalysisBody movedInput
  let inv (cursor : HandlerWorkCursor) := ∃ shifted, RelatedStates base delta cursor.1 shifted ∧
    loop second (shifted, cursor.2.1, cursor.2.2) = ok (.Ok (), movedAfter) ∧
      HandlerEffects cursor.1 = HandlerEffects source
  let post (out : core.result.Result Unit CompileError × FnLift) := out.1 = .Ok () →
    RelatedStates base delta out.2 movedAfter ∧ HandlerEffects out.2 = HandlerEffects source
  refine loop_success first inv post ?_ ?_ (source, work, index) (.Ok (), after)
    ⟨moved, related, movedRun, rfl⟩ run rfl
  · rintro ⟨state, pending, wi⟩ next ⟨shifted, relation, more, preserved⟩ step
    simp only [first, handlerAnalysisBody, FnLift.handler_analysis_loop.body] at step
    split at step
    · rename_i inside
      obtain ⟨item, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨wi', advanced, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨status, current, work'⟩, visited, step⟩ := (bind_eq_ok _ _ _).mp step
      have visited' : FnLift.handler_block state input pending (UScalar.cast .Usize item) =
        ok (status, current, work') := visited
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
      | Ok unitValue =>
        cases unitValue
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at step
        rw [bind_ok] at step
        obtain rfl := ControlFlow.cont.inj (Result.ok_injective step)
        rw [loop.eq_1] at more
        simp only [second, handlerAnalysisBody, FnLift.handler_analysis_loop.body,
          ite_eq_left inside, indexed, lift, advanced, bind_ok] at more
        obtain ⟨flow, call, more⟩ := (bind_eq_ok _ _ _).mp more
        obtain ⟨⟨status, shiftedCurrent, shiftedWork⟩, shiftedVisited, call⟩ :=
          (bind_eq_ok _ _ _).mp call
        have shiftedVisited' : FnLift.handler_block shifted movedInput pending (UScalar.cast .Usize item) =
          ok (status, shiftedCurrent, shiftedWork) := shiftedVisited
        cases status with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at call
          subst flow
          cases congrArg Prod.fst (Result.ok_injective more)
        | Ok unitValue =>
          cases unitValue
          obtain ⟨pair, rfl, stable⟩ := handler_block_relocated relation sameModule visited' shiftedVisited'
          change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at call
          rw [bind_ok] at call
          obtain rfl := (Result.ok_injective call).symm
          exact ⟨shiftedCurrent, pair, more, stable.trans preserved⟩
    · cases Result.ok_injective step
  · rintro ⟨state, pending, wi⟩ out ⟨shifted, relation, more, preserved⟩ step closed
    simp only [first, handlerAnalysisBody, FnLift.handler_analysis_loop.body] at step
    split at step
    · obtain ⟨item, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨status, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        subst out
        cases closed
      | Ok unitValue =>
        cases unitValue
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at step
        rw [bind_ok] at step
        cases Result.ok_injective step
    · rename_i done
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      rw [loop.eq_1] at more
      simp only [second, handlerAnalysisBody, FnLift.handler_analysis_loop.body, ite_eq_right done, bind_ok] at more
      cases (Prod.mk.inj (Result.ok_injective more)).2
      exact ⟨relation, preserved⟩

/-- Pair the actual function-entry seeding and handler worklist through the
end of production handler analysis. -/
theorem handler_analysis_relocated {base delta : U32} {source shifted after shiftedAfter : FnLift}
    {input shiftedInput : LiftInput}
    (related : RelatedStates base delta source shifted) (sameModule : input.m = shiftedInput.m)
    (run : FnLift.handler_analysis source input = ok (.Ok (), after))
    (shiftedRun : FnLift.handler_analysis shifted shiftedInput = ok (.Ok (), shiftedAfter)) :
    RelatedStates base delta after shiftedAfter ∧ HandlerEffects after = HandlerEffects source := by
  have entries := congrArg FnLift.entry_state related.fields
  have begins := congrArg FnLift.bstart related.fields
  have function := congrArg FnLift.fi related.fields
  change shifted.entry_state = source.entry_state at entries
  change shifted.bstart = source.bstart at begins
  change shifted.fi = source.fi at function
  unfold FnLift.handler_analysis at run shiftedRun
  obtain ⟨initial, resized, run⟩ := (bind_eq_ok _ _ _).mp run
  let inst := core.option.Option.Insts.CoreCloneClone
    (core.clone.CloneallocvecVec (BuiltinClone (U32 × U32 × Bool)))
  have shiftedResize : alloc.vec.Vec.resize inst shifted.entry_state shifted.bstart.len none = ok initial := by
    rw [entries, begins]
    exact resized
  change Std.bind (alloc.vec.Vec.resize inst shifted.entry_state shifted.bstart.len none) _ = _ at shiftedRun
  rw [shiftedResize, bind_ok] at shiftedRun
  let left := { source with entry_state := initial }
  let right := { shifted with entry_state := initial }
  have initialization : RelatedStates base delta left right :=
    ⟨related.originalBase, related.shiftedBase,
      congrArg (fun state : FnLift => { state with entry_state := initial }) related.fields,
      related.blockCount, related.blocks⟩
  change Std.bind (FnLift.propagate left input (alloc.vec.Vec.new U32) 0#usize
    (alloc.vec.Vec.new (U32 × U32 × Bool)) source.fi.start) _ = _ at run
  change Std.bind (FnLift.propagate right shiftedInput (alloc.vec.Vec.new U32) 0#usize
    (alloc.vec.Vec.new (U32 × U32 × Bool)) shifted.fi.start) _ = _ at shiftedRun
  rw [function] at shiftedRun
  obtain ⟨⟨status, seeded, work⟩, seededRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases status with
  | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
  | Ok unitValue =>
    cases unitValue
    obtain ⟨shiftedSeeded, movedSeed, pair, stableSeed⟩ :=
      propagate_handler_relocated (shiftedInput := shiftedInput) initialization seededRun
    rw [movedSeed, bind_ok] at shiftedRun
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at run shiftedRun
    rw [bind_ok] at run shiftedRun
    have info := congrArg FnLift.fi pair.fields
    change shiftedSeeded.fi = seeded.fi at info
    rw [info, ← sameModule] at shiftedRun
    obtain ⟨index, next, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [next, bind_ok] at shiftedRun
    obtain ⟨ins, read, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [read, bind_ok] at shiftedRun
    obtain ⟨arg, atArg, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [atArg, bind_ok] at shiftedRun
    obtain ⟨label, decoded, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [decoded, bind_ok] at shiftedRun
    simp only [lift, bind_ok] at run shiftedRun
    obtain ⟨result, atBlock, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [handler_label_relocated pair sameModule, atBlock, bind_ok] at shiftedRun
    cases result with
    | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
    | Ok block =>
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue block)) _ = _ at run shiftedRun
      rw [bind_ok] at run shiftedRun
      obtain ⟨⟨status, started, pending⟩, enqueued, run⟩ := (bind_eq_ok _ _ _).mp run
      cases status with
      | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
      | Ok unitValue =>
        cases unitValue
        obtain ⟨shiftedStarted, movedEnqueue, complete, stableEntry⟩ :=
          propagate_handler_relocated (shiftedInput := shiftedInput) pair enqueued
        change Std.bind (FnLift.propagate shiftedSeeded shiftedInput work block
          (alloc.vec.Vec.new (U32 × U32 × Bool)) seeded.fi.info_idx) _ = _ at shiftedRun
        rw [movedEnqueue, bind_ok] at shiftedRun
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at run shiftedRun
        rw [bind_ok] at run shiftedRun
        rw [sameModule] at shiftedRun
        obtain ⟨paired, stableWalk⟩ := handler_analysis_walk_relocated complete sameModule run shiftedRun
        exact ⟨paired, stableWalk.trans (stableEntry.trans stableSeed)⟩

private def emissionEffects (state : FnLift) := (state.fi.start, state.effs)

private theorem loop_preserves_fields {A B P : Type} (body : A → Result (ControlFlow A B))
    (field : A → P) (output : B → P)
    (done : ∀ a result, body a = ok (.done result) → output result = field a)
    (next : ∀ a result, body a = ok (.cont result) → field result = field a)
    {initial : A} {result : B} (run : loop body initial = ok result) :
    output result = field initial := by
  exact loop_success body (fun a => field a = field initial) (fun b => output b = field initial)
    (fun a b same step => (next a b step).trans same)
    (fun a b same step => (done a b step).trans same) initial result rfl run

private theorem entry_new_value_effects {state after : FnLift} {ty : ssa.ValType} {id : ssa.ValId}
    (run : FnLift.new_val state ty = ok (id, after)) : emissionEffects after = emissionEffects state := by
  simp only [FnLift.new_val, lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
  rfl

private theorem entry_new_block_effects {state after : FnLift} {id : U32}
    (run : FnLift.new_block state = ok (id, after)) : emissionEffects after = emissionEffects state := by
  simp only [FnLift.new_block, lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
  rfl

private theorem entry_parameter_loop_effects {state after : FnLift} {params args : alloc.vec.Vec ssa.ValId}
    {i : U32} (run : FnLift.lift_all_loop0 state params i = ok (entryParameters after args)) :
    emissionEffects after = emissionEffects state := by
  let body (cursor : FnLift × alloc.vec.Vec ssa.ValId × U32) :=
    FnLift.lift_all_loop0.body cursor.1 cursor.2.1 cursor.2.2
  refine loop_preserves_fields body (fun a => emissionEffects a.1)
    (fun (_, _, _, start, _, _, _, _, _, _, _, _, effs, _, _, _, _, _, _, _, _, _, _) => (start, effs))
    ?_ ?_ (initial := (state, params, i)) run
  · rintro ⟨before, parameters, j⟩ result step
    unfold body FnLift.lift_all_loop0.body at step
    split at step
    · obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      rfl
  · rintro ⟨before, parameters, j⟩ result step
    unfold body FnLift.lift_all_loop0.body at step
    split at step
    · obtain ⟨⟨_, _⟩, newValue, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      exact entry_new_value_effects newValue
    · cases Result.ok_injective step

private theorem live_parameter_loop_effects {state after : FnLift} {total i : U32} {block : Usize}
    {slots outSlots : alloc.vec.Vec U32} {args outArgs : alloc.vec.Vec ssa.ValId}
    (run : FnLift.lift_all_loop1_loop0 state total block slots args i = ok (after, outSlots, outArgs)) :
    emissionEffects after = emissionEffects state := by
  let body (cursor : FnLift × alloc.vec.Vec U32 × alloc.vec.Vec ssa.ValId × U32) :=
    FnLift.lift_all_loop1_loop0.body total block cursor.1 cursor.2.1 cursor.2.2.1 cursor.2.2.2
  refine loop_preserves_fields body (fun a => emissionEffects a.1) (fun a => emissionEffects a.1)
    ?_ ?_ (initial := (state, slots, args, i)) run
  · rintro ⟨_, _, _, _⟩ result step
    unfold body FnLift.lift_all_loop1_loop0.body at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      rfl
  · rintro ⟨_, _, _, _⟩ result step
    unfold body FnLift.lift_all_loop1_loop0.body at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _, _⟩, assign, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      split at assign
      · obtain ⟨_, _, assign⟩ := (bind_eq_ok _ _ _).mp assign
        obtain ⟨_, _, assign⟩ := (bind_eq_ok _ _ _).mp assign
        obtain ⟨_, _, assign⟩ := (bind_eq_ok _ _ _).mp assign
        obtain ⟨⟨_, _⟩, newValue, assign⟩ := (bind_eq_ok _ _ _).mp assign
        obtain ⟨_, _, assign⟩ := (bind_eq_ok _ _ _).mp assign
        obtain rfl := (Prod.mk.inj (Result.ok_injective assign)).1.symm
        exact entry_new_value_effects newValue
      · obtain rfl := (Prod.mk.inj (Result.ok_injective assign)).1.symm
        rfl
    · cases Result.ok_injective step

private theorem entry_schedule_effects {state after : FnLift} {nb b : Usize} {total : U32}
    (run : entrySchedule state nb total b = ok (entryScheduleFields after)) :
    emissionEffects after = emissionEffects state := by
  refine loop_preserves_fields (entryScheduleBody nb total)
    (fun (_, _, fi, _, _, _, _, effs, _, _, _, _, _, _, _, _, _, _) => (fi.start, effs))
    (fun (_, _, fi, _, _, _, _, effs, _, _, _, _, _, _, _, _, _) => (fi.start, effs))
    ?_ ?_ (initial := entryScheduleCursor state b) run
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ result step
    dsimp only [entryScheduleBody] at step
    unfold FnLift.lift_all_loop1.body at step
    split at step
    · obtain ⟨slot, _, step⟩ := (bind_eq_ok _ _ _).mp step
      by_cases reachable : core.option.Option.is_some slot = true
      · simp only [ite_eq_left reachable, lift, bind_ok] at step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · simp only [ite_eq_right reachable] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      rfl
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ result step
    dsimp only [entryScheduleBody] at step
    unfold FnLift.lift_all_loop1.body at step
    split at step
    · obtain ⟨slot, _, step⟩ := (bind_eq_ok _ _ _).mp step
      by_cases reachable : core.option.Option.is_some slot = true
      · simp only [ite_eq_left reachable, lift, bind_ok] at step
        obtain ⟨⟨_, _⟩, newBlock, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _, _⟩, params, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        exact (live_parameter_loop_effects params).trans (entry_new_block_effects newBlock)
      · simp only [ite_eq_right reachable] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        rfl
    · cases Result.ok_injective step

/-- The production `lift_all` prefix up to the block emission schedule:
synthetic entry allocation, formal parameters, their installation, the
live-in parameters of every reachable block, and the entry jump. The start
of the schedule retains the actual handler effects. -/
theorem lift_all_start_run {state emitted : FnLift} {input : LiftInput}
    (run : FnLift.lift_all state input = ok (.Ok (), emitted)) :
    ∃ (start : FnLift) (entry : U32) (initialized params : FnLift) (args : alloc.vec.Vec ssa.ValId)
      (before scheduled : FnLift) (total : U32),
      allocateEntryBlock state = ok (entry, initialized) ∧
      FnLift.lift_all_loop0 initialized (alloc.vec.Vec.with_capacity ssa.ValId
        (UScalar.cast .Usize initialized.fi.arity)) 0#u32 = ok (entryParameters params args) ∧
      installEntryParams params entry args (alloc.vec.Vec.len state.bstart) = ok before ∧
      entrySchedule before (alloc.vec.Vec.len state.bstart) total 0#usize = ok (entryScheduleFields scheduled) ∧
      EntryJump input entry args scheduled start ∧
      HandlerEffects start = HandlerEffects state ∧
      LiftCfgSim.FunctionEmissionSteps input (start, 0#usize) (emitted, alloc.vec.Vec.len state.bstart) := by
  obtain ⟨entry, initialized, _, params, _, args, allocated, _, arguments, _, _⟩ :=
    lift_all_entry_parameters_relocated (zero_rebase_states state) run run
  obtain ⟨total, before, out, _, installed, scheduled, tail⟩ := lift_all_schedule_run run allocated arguments
  obtain ⟨plan, _, rfl, _, _⟩ := entry_schedule_relocated (zero_rebase_states before) scheduled
  obtain ⟨start, jump, walk⟩ := tail plan rfl
  have initial : emissionEffects initialized = emissionEffects state := by
    unfold allocateEntryBlock at allocated
    obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
    obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
    have retained := entry_new_block_effects allocated
    exact retained
  have install : emissionEffects before = emissionEffects params := by
    unfold installEntryParams at installed
    obtain ⟨_, _, installed⟩ := (bind_eq_ok _ _ _).mp installed
    obtain ⟨⟨_, _⟩, _, installed⟩ := (bind_eq_ok _ _ _).mp installed
    obtain ⟨_, _, installed⟩ := (bind_eq_ok _ _ _).mp installed
    obtain rfl := (Result.ok_injective installed).symm
    rfl
  have started : emissionEffects start = emissionEffects plan := by
    obtain ⟨_, _, _, _, _, _, _, _, _, finished⟩ := jump
    simp only [FnLift.terminate, lift, bind_ok] at finished
    obtain ⟨⟨_, _⟩, _, finished⟩ := (bind_eq_ok _ _ _).mp finished
    obtain rfl := (Result.ok_injective finished).symm
    rfl
  have preserved := started.trans ((entry_schedule_effects scheduled).trans
    (install.trans ((entry_parameter_loop_effects arguments).trans initial)))
  exact ⟨start, entry, initialized, params, args, before, plan, total, allocated, arguments, installed,
    scheduled, jump, congrArg (fun x => (x.1, handlerRows x.2)) preserved, walk⟩


/-- Synthetic entry allocation, parameter installation and the entry jump
retain the actual handler effects when the block emission schedule begins. -/
theorem lift_all_start_effects {state emitted : FnLift} {input : LiftInput}
    (run : FnLift.lift_all state input = ok (.Ok (), emitted)) :
    ∃ start, HandlerEffects start = HandlerEffects state ∧
      LiftCfgSim.FunctionEmissionSteps input (start, 0#usize) (emitted, alloc.vec.Vec.len state.bstart) := by
  obtain ⟨start, _, _, _, _, _, _, _, _, _, _, _, _, effects, walk⟩ := lift_all_start_run run
  exact ⟨start, effects, walk⟩

/-- The handler analysis worklist changes the block entry stacks while
preserving the effect rows used by the emission-time stack transition. -/
theorem handler_analysis_effects {state after : FnLift} {input : LiftInput}
    (run : FnLift.handler_analysis state input = ok (.Ok (), after)) :
    HandlerEffects after = HandlerEffects state :=
  (handler_analysis_relocated (zero_rebase_states state) rfl run run).2

theorem liveness_handler_effects {state after : FnLift}
    (run : FnLift.liveness state = ok after) : HandlerEffects after = HandlerEffects state := by
  unfold FnLift.liveness at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := (Result.ok_injective run).symm
  rfl

private theorem related_effect_update {base delta : U32} {source shifted : FnLift}
    (related : RelatedStates base delta source shifted) (effects : alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff) :
    RelatedStates base delta { source with effs := effects } { shifted with effs := effects } :=
  ⟨related.originalBase, related.shiftedBase, congrArg (fun (s : FnLift) => { s with effs := effects }) related.fields,
    related.blockCount, related.blocks⟩

private theorem transfer_types_relocated {base delta : U32} {source shifted : FnLift}
    {input shiftedInput : LiftInput} (related : RelatedStates base delta source shifted)
    (sameModule : input.m = shiftedInput.m) (index : Usize)
    (e : BeamcCore.Lift.ssa.lift.Eff) (types : Slice U16) :
    FnLift.transfer_types shifted shiftedInput index e types = FnLift.transfer_types source input index e types := by
  rw [related.fields]
  simp only [FnLift.transfer_types, FnLift.move_source_type, FnLift.move_destination,
    FnLift.tested_register, FnLift.rid, ← sameModule]

private abbrev GuardEntries := Slice (Option (alloc.vec.Vec U16))
private abbrev GuardQueue := alloc.vec.Vec Usize
private abbrev InstructionTypeCursor := GuardEntries × GuardQueue × Usize
private abbrev GuardEffect := BeamcCore.Lift.ssa.lift.Eff

private def instructionTypesBody (state : FnLift) (input : LiftInput) (index : Usize)
    (unknown types : Slice U16) (ei : Usize) (effect : GuardEffect) (total : Bool)
    (branchTypes : Slice U16) (cursor : InstructionTypeCursor) :=
  FnLift.propagate_instruction_types_loop.body state.new_lits state.lit_base state.fi.module
    state.fi.start state.fi.info_idx state.fi.end state.fi.fun_atom state.fi.arity state.lay
    state.bstart state.bend state.label_block state.effs state.entry_state state.live state.blocks
    state.val_types state.ssa_of state.param_regs state.regs state.cur state.hstack
    input.atoms input.extra input.m input.mc input.lits index unknown types ei effect.uses
    effect.defs effect.kills effect.kill_x effect.kill_y effect.trim effect.edges effect.raises
    effect.bif_type effect.bif_total effect.terminator effect.push effect.pop total branchTypes
    cursor.1 cursor.2.1 cursor.2.2

private theorem instruction_types_body_relocated {base delta : U32} {source shifted : FnLift}
    {input shiftedInput : LiftInput} (related : RelatedStates base delta source shifted)
    (sameModule : input.m = shiftedInput.m) (index : Usize) (unknown types : Slice U16)
    (ei : Usize) (effect : GuardEffect) (total : Bool) (branchTypes : Slice U16) :
    instructionTypesBody shifted shiftedInput index unknown types ei effect total branchTypes =
      instructionTypesBody source input index unknown types ei effect total branchTypes := by
  funext cursor
  have effects := congrArg FnLift.effs related.fields
  change shifted.effs = source.effs at effects
  have label := fun lab => handler_label_relocated related sameModule lab index
  have transfer := fun e => transfer_types_relocated related sameModule index e types
  simp only [instructionTypesBody, FnLift.propagate_instruction_types_loop.body]
  simp only [label, transfer]
  rw [effects]

/-- The actual instruction transfer visits the same failure labels, updates
the same type facts and writes the same guard-total flag in both runs. -/
theorem propagate_instruction_types_relocated {base delta : U32} {source shifted after : FnLift}
    {input shiftedInput : LiftInput} {index : Usize} {unknown types nextTypes : Slice U16}
    {entries nextEntries : GuardEntries} {work nextWork : GuardQueue} {status}
    (related : RelatedStates base delta source shifted) (sameModule : input.m = shiftedInput.m)
    (run : FnLift.propagate_instruction_types source input index unknown types entries work =
      ok (status, after, nextTypes, nextEntries, nextWork)) :
    ∃ moved, FnLift.propagate_instruction_types shifted shiftedInput index unknown types entries work =
      ok (status, moved, nextTypes, nextEntries, nextWork) ∧ RelatedStates base delta after moved := by
  have effects := congrArg FnLift.effs related.fields
  change shifted.effs = source.effs at effects
  have info := congrArg FnLift.fi related.fields
  change shifted.fi = source.fi at info
  unfold FnLift.propagate_instruction_types at run ⊢
  rw [info, effects]
  obtain ⟨ei, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [indexed, bind_ok]
  obtain ⟨effect, effectAt, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [effectAt, bind_ok]
  obtain ⟨⟨bifType, total⟩, checked, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [checked, bind_ok]
  dsimp only at ⊢
  obtain ⟨branchTypes, branch, run⟩ := (bind_eq_ok _ _ _).mp run
  let row : GuardEffect := { effect with bif_type := bifType }
  let first := instructionTypesBody source input index unknown types ei row total branchTypes
  let second := instructionTypesBody shifted shiftedInput index unknown types ei row total branchTypes
  change Std.bind (loop first (entries, work, 0#usize)) _ = _ at run
  have aligned : first = second :=
    (instruction_types_body_relocated related sameModule index unknown types ei row total branchTypes).symm
  obtain ⟨⟨result, facts, types', entries', work'⟩, evaluated, final⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective final
  refine ⟨{ shifted with effs := facts }, ?_, related_effect_update related facts⟩
  have movedRun : loop second (entries, work, 0#usize) =
      ok (status, facts, nextTypes, nextEntries, nextWork) := aligned ▸ evaluated
  unfold second instructionTypesBody at movedRun
  rw [info, effects] at movedRun
  exact (bind_eq_ok _ _ _).mpr ⟨branchTypes, branch,
    (bind_eq_ok _ _ _).mpr ⟨(status, facts, nextTypes, nextEntries, nextWork), movedRun, by rw [info]; rfl⟩⟩

private inductive RelatedFlow {α β : Type} (cursor : α → α → Prop) (result : β → β → Prop) :
    ControlFlow α β → ControlFlow α β → Prop
  | cont {a b} : cursor a b → RelatedFlow cursor result (.cont a) (.cont b)
  | done {a b} : result a b → RelatedFlow cursor result (.done a) (.done b)

section

unseal Result

private theorem paired_loop_success {α β : Type} (first second : α → Result (ControlFlow α β))
    (cursor : α → α → Prop) (result : β → β → Prop)
    (step : ∀ x x' flow, cursor x x' → first x = ok flow →
      ∃ flow', second x' = ok flow' ∧ RelatedFlow cursor result flow flow')
    {start shifted : α} {out : β} (related : cursor start shifted)
    (run : loop first start = ok out) :
    ∃ movedOut, loop second shifted = ok movedOut ∧ result out movedOut := by
  have liftRun : ∀ x x' y, cursor x x' → loop first x = ok y →
      ∃ y', loop second x' = ok y' ∧ result y y' := by
    refine loop.fixpoint_induct first (fun run => ∀ x x' y, cursor x x' → run x = ok y →
      ∃ y', loop second x' = ok y' ∧ result y y') ?_ ?_
    · refine Lean.Order.admissible_pi_apply
        (fun x (r : Result β) => ∀ x' y, cursor x x' → r = ok y →
          ∃ y', loop second x' = ok y' ∧ result y y') ?_
      intro x chain hchain good x' y rel run'
      have member := Aeneas.Data.Coinductive.ITree.csup_ret_mem
        (E := RustEffect) (R := β) (c := chain) (value := y) hchain run'
      exact good _ member x' y rel rfl
    · intro recursive ih x x' y rel run'
      obtain ⟨flow, took, run'⟩ := (bind_eq_ok _ _ _).mp run'
      obtain ⟨flow', took', same⟩ := step x x' flow rel took
      cases same with
      | cont more =>
        obtain ⟨y', rest, matched⟩ := ih _ _ y more run'
        refine ⟨y', ?_, matched⟩
        rw [loop.eq_1, took', bind_ok]
        exact rest
      | done final =>
        cases Result.ok_injective run'
        refine ⟨_, ?_, final⟩
        rw [loop.eq_1, took', bind_ok]
  exact liftRun start shifted out related run

end

private abbrev BlockTypeCursor := FnLift × GuardEntries × GuardQueue × alloc.vec.Vec U16 × Usize × Bool
private abbrev BlockTypeResult := core.result.Result Unit CompileError × FnLift × GuardEntries × GuardQueue

private def blockTypesBody (input : LiftInput) (block : Usize) (unknown : Slice U16)
    (cursor : BlockTypeCursor) :=
  FnLift.propagate_types_loop.body input.atoms input.extra input.m input.mc input.lits block unknown
    cursor.1 cursor.2.1 cursor.2.2.1 cursor.2.2.2.1 cursor.2.2.2.2.1 cursor.2.2.2.2.2

private def BlockTypeCursor.Rel (base delta : U32) (a b : BlockTypeCursor) : Prop :=
  RelatedStates base delta a.1 b.1 ∧ a.2 = b.2

private def BlockTypeResult.Rel (base delta : U32) (a b : BlockTypeResult) : Prop :=
  a.1 = b.1 ∧ RelatedStates base delta a.2.1 b.2.1 ∧ a.2.2 = b.2.2

private theorem block_types_body_relocated {base delta : U32} {input shiftedInput : LiftInput}
    (sameModule : input.m = shiftedInput.m) (block : Usize) (unknown : Slice U16)
    (a b : BlockTypeCursor) (flow : ControlFlow BlockTypeCursor BlockTypeResult)
    (rel : BlockTypeCursor.Rel base delta a b) (step : blockTypesBody input block unknown a = ok flow) :
    ∃ moved, blockTypesBody shiftedInput block unknown b = ok moved ∧
      RelatedFlow (BlockTypeCursor.Rel base delta) (BlockTypeResult.Rel base delta) flow moved := by
  rcases a with ⟨source, shared⟩
  rcases b with ⟨shifted, movedShared⟩
  obtain ⟨paired, rfl⟩ := rel
  rcases shared with ⟨entries, work, types, i, fallthrough⟩
  have ends := congrArg FnLift.bend paired.fields
  change shifted.bend = source.bend at ends
  simp only [blockTypesBody, FnLift.propagate_types_loop.body] at step ⊢
  obtain ⟨limit, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
  rw [ends, indexed, bind_ok]
  cases fallthrough with
  | false =>
    simp only [Bool.false_eq_true, ite_false, ite_self] at step ⊢
    obtain rfl := (Result.ok_injective step).symm
    exact ⟨.done (.Ok (), shifted, entries, work), rfl, .done ⟨rfl, paired, rfl⟩⟩
  | true =>
    by_cases inside : i < limit
    · simp only [ite_eq_left inside, ite_true, lift, bind_ok] at step ⊢
      rcases deref : alloc.vec.Vec.deref_mut types with ⟨view, back⟩
      simp only [deref] at step ⊢
      obtain ⟨⟨status, current, facts, entries', nextWork⟩, ran, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨movedState, aligned, statePair⟩ :=
        propagate_instruction_types_relocated (input := input) (shiftedInput := shiftedInput)
          paired sameModule ran
      cases status with
      | Err err =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Break
          (.Err err : core.result.Result Never CompileError))) _ = _ at step
        rw [bind_ok] at step
        change Std.bind (Std.bind (ok err) (fun e => ok (.Err e : core.result.Result Unit CompileError))) _ =
          _ at step
        simp only [bind_ok] at step
        obtain rfl := (Result.ok_injective step).symm
        refine ⟨.done (.Err err, movedState, entries', nextWork), ?_, .done ⟨rfl, statePair, rfl⟩⟩
        refine (bind_eq_ok _ _ _).mpr ⟨_, aligned, ?_⟩
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Break
          (.Err err : core.result.Result Never CompileError))) _ = _
        rw [bind_ok]
        change Std.bind (Std.bind (ok err) (fun e => ok (.Err e : core.result.Result Unit CompileError))) _ = _
        simp only [bind_ok]
      | Ok cont =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue cont :
          core.ops.control_flow.ControlFlow _ _)) _ = _ at step
        rw [bind_ok] at step
        change Std.bind (i + 1#usize) _ = _ at step
        obtain ⟨next, increment, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (Result.ok_injective step).symm
        refine ⟨.cont (movedState, entries', nextWork, back facts, next, cont),
          ?_, .cont ⟨statePair, rfl⟩⟩
        refine (bind_eq_ok _ _ _).mpr ⟨_, aligned, ?_⟩
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue cont :
          core.ops.control_flow.ControlFlow _ _)) _ = _
        rw [bind_ok]
        change Std.bind (i + 1#usize) _ = _
        rw [increment, bind_ok]
    · simp only [ite_eq_right inside, ite_true] at step ⊢
      obtain ⟨next, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
      rw [advanced, bind_ok]
      by_cases existsEntry : next < Slice.len entries
      · simp only [ite_eq_left existsEntry] at step ⊢
        obtain ⟨⟨old, back⟩, entryAt, step⟩ := (bind_eq_ok _ _ _).mp step
        rw [entryAt, bind_ok]
        obtain ⟨⟨updated, scheduled⟩, merged, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (Result.ok_injective step).symm
        refine ⟨.done (.Ok (), shifted, back updated, scheduled), ?_, .done ⟨rfl, paired, rfl⟩⟩
        exact (bind_eq_ok _ _ _).mpr ⟨_, merged, rfl⟩
      · simp only [ite_eq_right existsEntry] at step ⊢
        obtain rfl := (Result.ok_injective step).symm
        exact ⟨.done (.Ok (), shifted, entries, work), rfl, .done ⟨rfl, paired, rfl⟩⟩

private theorem propagate_types_relocated {base delta : U32} {source shifted after : FnLift}
    {input shiftedInput : LiftInput} {block : Usize} {unknown : Slice U16}
    {entries nextEntries : GuardEntries} {work nextWork : GuardQueue} {status}
    (related : RelatedStates base delta source shifted) (sameModule : input.m = shiftedInput.m)
    (run : FnLift.propagate_types source input block unknown entries work =
      ok (status, after, nextEntries, nextWork)) :
    ∃ moved, FnLift.propagate_types shifted shiftedInput block unknown entries work =
      ok (status, moved, nextEntries, nextWork) ∧ RelatedStates base delta after moved := by
  have start := congrArg FnLift.bstart related.fields
  change shifted.bstart = source.bstart at start
  unfold FnLift.propagate_types at run ⊢
  rw [start]
  obtain ⟨entry, entryAt, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [entryAt, bind_ok]
  obtain ⟨present, presentAt, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [presentAt, bind_ok]
  obtain ⟨facts, factsAt, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [factsAt, bind_ok]
  obtain ⟨cloned, cloneRun, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [cloneRun, bind_ok]
  obtain ⟨index, indexAt, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [indexAt, bind_ok]
  change loop (blockTypesBody input block unknown) (source, entries, work, cloned, index, true) = _ at run
  obtain ⟨⟨status', moved, entries', work'⟩, evaluated, statusEq, statePair, queueEq⟩ := paired_loop_success
    (blockTypesBody input block unknown) (blockTypesBody shiftedInput block unknown)
    (BlockTypeCursor.Rel base delta) (BlockTypeResult.Rel base delta)
    (block_types_body_relocated sameModule block unknown)
    (start := (source, entries, work, cloned, index, true))
    (shifted := (shifted, entries, work, cloned, index, true))
    ⟨related, rfl⟩ run
  change status = status' at statusEq
  change (nextEntries, nextWork) = (entries', work') at queueEq
  cases Prod.mk.inj queueEq with
  | intro first second =>
    subst status' entries' work'
    exact ⟨moved, evaluated, statePair⟩

private def pruneFields (s : FnLift) :=
  (s.new_lits, s.lit_base, s.fi, s.lay, s.bstart, s.bend, s.label_block, s.effs,
    s.entry_state, s.live, s.blocks, s.val_types, s.ssa_of, s.param_regs, s.regs, s.cur, s.hstack)

private def pruneScanFields (s : FnLift) (i : Usize) :=
  (s.new_lits, s.lit_base, s.fi, s.lay, s.bstart, s.bend, s.label_block, s.effs,
    s.entry_state, s.live, s.blocks, s.val_types, s.ssa_of, s.param_regs, s.regs, s.cur, s.hstack, i)

private theorem guard_scan_relocated {base delta : U32} {source moved : FnLift} {i : Usize} {out}
    (related : RelatedStates base delta source moved)
    (run : FnLift.prune_guard_failures_loop0 source i = ok out) :
    ∃ j, out = pruneScanFields source j ∧
      FnLift.prune_guard_failures_loop0 moved i = ok (pruneScanFields moved j) := by
  let post x y := ∃ j, x = pruneScanFields source j ∧ y = pruneScanFields moved j
  have effects := congrArg FnLift.effs related.fields
  change moved.effs = source.effs at effects
  change loop (FnLift.prune_guard_failures_loop0.body source) i = ok out at run
  have pairedStep : ∀ x y flow, x = y → FnLift.prune_guard_failures_loop0.body source x = ok flow →
      ∃ other, FnLift.prune_guard_failures_loop0.body moved y = ok other ∧ RelatedFlow Eq post flow other := by
    intro atIndex movedIndex flow rfl step
    simp only [FnLift.prune_guard_failures_loop0.body] at step ⊢
    rw [effects]
    by_cases inside : atIndex < source.effs.len
    · simp only [ite_eq_left inside] at step ⊢
      obtain ⟨effect, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      rw [indexed, bind_ok]
      by_cases missing : core.option.Option.is_none effect.bif_type = true
      · simp only [ite_eq_left missing] at step ⊢
        obtain ⟨next, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
        rw [advanced, bind_ok]
        obtain rfl := (Result.ok_injective step).symm
        exact ⟨_, rfl, .cont rfl⟩
      · simp only [ite_eq_right missing] at step ⊢
        obtain rfl := (Result.ok_injective step).symm
        refine ⟨.done (pruneScanFields moved atIndex), ?_, .done ⟨atIndex, rfl, rfl⟩⟩
        unfold pruneScanFields
        rw [effects]
    · simp only [ite_eq_right inside] at step ⊢
      obtain rfl := (Result.ok_injective step).symm
      refine ⟨.done (pruneScanFields moved atIndex), ?_, .done ⟨atIndex, rfl, rfl⟩⟩
      unfold pruneScanFields
      rw [effects]
  obtain ⟨movedOut, movedRun, j, original, revised⟩ := paired_loop_success
    (FnLift.prune_guard_failures_loop0.body source) (FnLift.prune_guard_failures_loop0.body moved)
    Eq post pairedStep (start := i) (shifted := i) rfl run
  exact ⟨j, original, revised ▸ movedRun⟩

private theorem guard_erase_relocated {base delta : U32} {source moved : FnLift} {i : Usize} {out}
    (related : RelatedStates base delta source moved)
    (run : FnLift.prune_guard_failures_loop1_loop0 source i = ok out) :
    ∃ after shiftedAfter, out = pruneFields after ∧
      FnLift.prune_guard_failures_loop1_loop0 moved i = ok (pruneFields shiftedAfter) ∧
      RelatedStates base delta after shiftedAfter := by
  let body (p : FnLift × Usize) := FnLift.prune_guard_failures_loop1_loop0.body p.1 p.2
  let inv (x y : FnLift × Usize) := RelatedStates base delta x.1 y.1 ∧ x.2 = y.2
  let post x y := ∃ a b, x = pruneFields a ∧ y = pruneFields b ∧ RelatedStates base delta a b
  change loop body (source, i) = ok out at run
  have pairedStep : ∀ x y flow, inv x y → body x = ok flow →
      ∃ other, body y = ok other ∧ RelatedFlow inv post flow other := by
    rintro ⟨state, j⟩ ⟨shifted, k⟩ flow ⟨paired, indices⟩ step
    change j = k at indices
    subst k
    have effects := congrArg FnLift.effs paired.fields
    change shifted.effs = state.effs at effects
    simp only [body, FnLift.prune_guard_failures_loop1_loop0.body] at step ⊢
    rw [effects]
    by_cases inside : j < state.effs.len
    · simp only [ite_eq_left inside] at step ⊢
      obtain ⟨⟨row, back⟩, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      rw [indexed, bind_ok]
      obtain ⟨⟨edges, raises⟩, updated, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨next, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (Result.ok_injective step).symm
      refine ⟨.cont ({ shifted with effs := back { row with edges, raises } }, next),
        ?_, .cont ⟨related_effect_update paired _, rfl⟩⟩
      exact (bind_eq_ok _ _ _).mpr ⟨_, updated, (bind_eq_ok _ _ _).mpr ⟨_, advanced, rfl⟩⟩
    · simp only [ite_eq_right inside] at step ⊢
      obtain rfl := (Result.ok_injective step).symm
      refine ⟨.done (pruneFields shifted), ?_, .done ⟨state, shifted, rfl, rfl, paired⟩⟩
      unfold pruneFields
      rw [effects]
  obtain ⟨movedOut, checked, after, shiftedAfter, sourceOut, targetOut, final⟩ :=
    paired_loop_success body body inv post pairedStep (start := (source, i)) (shifted := (moved, i)) ⟨related, rfl⟩ run
  exact ⟨after, shiftedAfter, sourceOut, targetOut ▸ checked, final⟩

private abbrev GuardWorkCursor := FnLift × alloc.vec.Vec (Option (alloc.vec.Vec U16)) × GuardQueue × Usize
private abbrev GuardWorkResult := core.result.Result Unit CompileError × FnLift

private def guardWorkBody (input : LiftInput) (unknown : alloc.vec.Vec U16) (cursor : GuardWorkCursor) :=
  FnLift.prune_guard_failures_loop1.body input.atoms input.extra input.m.name input.m.atoms input.m.exports
    input.m.imports input.m.funs input.m.literals input.m.records input.m.lines input.m.type_chunk
    input.m.code input.m.max_opcode input.m.label_count input.m.function_count input.m.locals
    input.m.strings input.m.line_files input.m.meta_chunk input.m.attr_chunk input.m.cinf_chunk
    input.m.on_load input.m.nifs input.m.code_format input.mc input.lits unknown
    cursor.1 cursor.2.1 cursor.2.2.1 cursor.2.2.2

/-- Both production guard-analysis worklists visit the same blocks and agree
on the pruned instruction effects, retaining their respective literal bases. -/
theorem guard_worklist_relocated {base delta : U32} {source moved after : FnLift}
    {input movedInput : LiftInput} {unknown : alloc.vec.Vec U16}
    {entries : alloc.vec.Vec (Option (alloc.vec.Vec U16))} {work : GuardQueue} {i : Usize}
    (related : RelatedStates base delta source moved) (sameModule : input.m = movedInput.m)
    (run : loop (guardWorkBody input unknown) (source, entries, work, i) = ok (.Ok (), after)) :
    ∃ shiftedAfter, loop (guardWorkBody movedInput unknown) (moved, entries, work, i) =
      ok (.Ok (), shiftedAfter) ∧ RelatedStates base delta after shiftedAfter := by
  let inv (a b : GuardWorkCursor) := RelatedStates base delta a.1 b.1 ∧ a.2 = b.2
  let post (a b : GuardWorkResult) := a.1 = b.1 ∧ RelatedStates base delta a.2 b.2
  have pairedStep : ∀ x y flow, inv x y → guardWorkBody input unknown x = ok flow →
      ∃ other, guardWorkBody movedInput unknown y = ok other ∧ RelatedFlow inv post flow other := by
    rintro ⟨state, shared⟩ ⟨shifted, movedShared⟩ flow ⟨paired, sharedEq⟩ step
    change shared = movedShared at sharedEq
    subst movedShared
    rcases shared with ⟨currentEntries, queue, wi⟩
    simp only [guardWorkBody, FnLift.prune_guard_failures_loop1.body] at step ⊢
    by_cases visit : wi < queue.len
    · simp only [ite_eq_left visit] at step ⊢
      obtain ⟨block, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      rw [indexed, bind_ok]
      obtain ⟨next, increment, step⟩ := (bind_eq_ok _ _ _).mp step
      rw [increment, bind_ok]
      simp only [lift, bind_ok] at step ⊢
      obtain ⟨⟨status, current, facts, nextWork⟩, visited, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨movedState, movedVisited, propagated⟩ :=
        propagate_types_relocated (input := input) (shiftedInput := movedInput) paired sameModule visited
      cases status with
      | Ok result =>
        cases result
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue () :
          core.ops.control_flow.ControlFlow _ _)) _ = _ at step
        rw [bind_ok] at step
        obtain rfl := (Result.ok_injective step).symm
        refine ⟨.cont (movedState, (currentEntries.deref_mut).2 facts, nextWork, next),
          ?_, .cont ⟨propagated, rfl⟩⟩
        refine (bind_eq_ok _ _ _).mpr ⟨_, movedVisited, ?_⟩
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue () :
          core.ops.control_flow.ControlFlow _ _)) _ = _
        rw [bind_ok]
        rfl
      | Err err =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Break
          (.Err err : core.result.Result Never CompileError))) _ = _ at step
        rw [bind_ok] at step
        change Std.bind (Std.bind (ok err) (fun e => ok (.Err e : core.result.Result Unit CompileError))) _ =
          _ at step
        simp only [bind_ok] at step
        obtain rfl := (Result.ok_injective step).symm
        refine ⟨.done (.Err err, movedState), ?_, .done ⟨rfl, propagated⟩⟩
        refine (bind_eq_ok _ _ _).mpr ⟨_, movedVisited, ?_⟩
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Break
          (.Err err : core.result.Result Never CompileError))) _ = _
        rw [bind_ok]
        change Std.bind (Std.bind (ok err) (fun e => ok (.Err e : core.result.Result Unit CompileError))) _ = _
        simp only [bind_ok]
    · simp only [ite_eq_right visit] at step ⊢
      obtain ⟨out, erased, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨after, shiftedAfter, rfl, shiftedErased, final⟩ := guard_erase_relocated paired erased
      obtain rfl := (Result.ok_injective step).symm
      refine ⟨.done (.Ok (), shiftedAfter), ?_, .done ⟨rfl, final⟩⟩
      exact (bind_eq_ok _ _ _).mpr ⟨_, shiftedErased, rfl⟩
  obtain ⟨⟨status, shiftedAfter⟩, shiftedRun, sameStatus, relation⟩ := paired_loop_success
    (guardWorkBody input unknown) (guardWorkBody movedInput unknown) inv post pairedStep
    (start := (source, entries, work, i)) (shifted := (moved, entries, work, i)) ⟨related, rfl⟩ run
  change .Ok () = status at sameStatus
  subst status
  exact ⟨shiftedAfter, shiftedRun, relation⟩

/-- Guard pruning depends on the decoded module and shared compiler effects,
and preserves the paired literal layout and emitted blocks. -/
theorem guard_pruning_relocated {base delta : U32} {source shifted after : FnLift}
    {input shiftedInput : LiftInput} (related : RelatedStates base delta source shifted)
    (sameModule : input.m = shiftedInput.m)
    (run : FnLift.prune_guard_failures source input = ok (.Ok (), after)) :
    ∃ moved, FnLift.prune_guard_failures shifted shiftedInput = ok (.Ok (), moved) ∧
      RelatedStates base delta after moved := by
  have effects := congrArg FnLift.effs related.fields
  have layout := congrArg FnLift.lay related.fields
  have begins := congrArg FnLift.bstart related.fields
  have info := congrArg FnLift.fi related.fields
  change shifted.effs = source.effs at effects
  change shifted.lay = source.lay at layout
  change shifted.bstart = source.bstart at begins
  change shifted.fi = source.fi at info
  unfold FnLift.prune_guard_failures at run ⊢
  obtain ⟨scanned, scannedRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨g, rfl, movedScan⟩ := guard_scan_relocated related scannedRun
  simp only [movedScan, bind_ok]
  change (if g = source.effs.len then ok ((.Ok () : core.result.Result Unit CompileError), source) else _) = _ at run
  change ∃ moved, (if g = shifted.effs.len then ok ((.Ok () : core.result.Result Unit CompileError), shifted) else _) =
    ok (.Ok (), moved) ∧ RelatedStates base delta after moved
  by_cases allClear : g = source.effs.len
  · rw [ite_eq_left allClear] at run
    have shiftedClear : g = shifted.effs.len := by rwa [effects]
    simp only [ite_eq_left shiftedClear]
    have stateEq : source = after := congrArg Prod.snd (Result.ok_injective run)
    rw [← stateEq]
    exact ⟨shifted, rfl, related⟩
  · have shiftedGuard : g ≠ shifted.effs.len := by rwa [effects]
    rw [ite_eq_right allClear] at run
    simp only [ite_eq_right shiftedGuard, layout, begins, info, ← sameModule]
    obtain ⟨width, widthRun, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [widthRun, bind_ok]
    simp only [lift, bind_ok] at run ⊢
    obtain ⟨unknown, allocated, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [allocated, bind_ok]
    obtain ⟨entries, allocatedEntries, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [allocatedEntries, bind_ok]
    obtain ⟨entry, entryIndex, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [entryIndex, bind_ok]
    obtain ⟨instr, indexedInstr, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [indexedInstr, bind_ok]
    obtain ⟨arg, indexedArg, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [indexedArg, bind_ok]
    obtain ⟨label, decoded, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [decoded, bind_ok]
    let target := UScalar.cast .U32 label
    have resolves := handler_label_relocated related sameModule target entry
    have movedResolve : FnLift.block_of_label
        { shifted with fi := source.fi, lay := source.lay, bstart := source.bstart }
        shiftedInput target entry = FnLift.block_of_label source input target entry := by
      rw [← info, ← layout, ← begins]
      exact resolves
    have movedResolve' : FnLift.block_of_label
        { shifted with fi := source.fi, lay := source.lay, bstart := source.bstart }
        shiftedInput (UScalar.cast .U32 label) entry =
      FnLift.block_of_label source input (UScalar.cast .U32 label) entry := movedResolve
    erw [movedResolve']
    obtain ⟨status, located, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [located, bind_ok]
    cases status with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
    | Ok block =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
      obtain ⟨⟨first, firstBack⟩, indexedFirst, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨seed, work⟩, seeded, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨entryFacts, entryBack⟩, indexedEntry, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨initialFacts, initialWork⟩, merged, run⟩ := (bind_eq_ok _ _ _).mp run
      change loop (guardWorkBody input unknown) (source, entryBack initialFacts, initialWork, 0#usize) = _ at run
      obtain ⟨moved, computed, final⟩ := guard_worklist_relocated related sameModule run
      refine ⟨moved, ?_, final⟩
      refine (bind_eq_ok _ _ _).mpr ⟨_, indexedFirst, ?_⟩
      refine (bind_eq_ok _ _ _).mpr ⟨_, seeded, ?_⟩
      refine (bind_eq_ok _ _ _).mpr ⟨_, indexedEntry, ?_⟩
      refine (bind_eq_ok _ _ _).mpr ⟨_, merged, ?_⟩
      change loop (guardWorkBody { shiftedInput with m := input.m } unknown)
        ({ shifted with fi := source.fi, lay := source.lay, bstart := source.bstart },
          entryBack initialFacts, initialWork, 0#usize) = _
      rw [← info, ← layout, ← begins, sameModule]
      exact computed

/-- A preserved handler projection recovers the pre-pass row at the same
bytecode index, despite changes to the other effect fields. -/
theorem handler_effect_read_before {before after : FnLift} {index : Usize} {effect : GuardEffect}
    (preserved : HandlerEffects after = HandlerEffects before)
    (read : FnLift.eff after index = ok effect) :
    ∃ prior, FnLift.eff before index = ok prior ∧
      prior.push = effect.push ∧ prior.pop = effect.pop ∧ prior.trim = effect.trim := by
  have start : after.fi.start = before.fi.start := congrArg Prod.fst preserved
  have rows : handlerRows after.effs = handlerRows before.effs := congrArg Prod.snd preserved
  unfold FnLift.eff at read
  obtain ⟨relative, subtract, selected⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨inside, atIndex⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ selected
  have item : after.effs.val[relative.val]? = some effect :=
    (List.getElem?_eq_getElem inside).trans (congrArg some atIndex.symm)
  have paired := congrArg (fun list => list[relative.val]?) rows
  simp only [handlerRows, List.getElem?_map, item, Option.map_some] at paired
  cases previous : before.effs.val[relative.val]? with
  | none => simp [previous] at paired
  | some prior =>
    simp only [previous, Option.map_some, Option.some.injEq] at paired
    refine ⟨prior, ?_, ?_⟩
    · unfold FnLift.eff
      rw [← start, subtract, bind_ok]
      exact LiftRegisters.indexed_of_getElem? before.effs relative prior previous
    · simpa only [handlerColumns, Prod.mk.injEq] using paired.symm

private theorem handler_update_preserved {rows : alloc.vec.Vec GuardEffect} {index : Usize}
    {old new : GuardEffect} {back : GuardEffect → alloc.vec.Vec GuardEffect}
    (read : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice GuardEffect)
      rows index = ok (old, back))
    (unchanged : handlerColumns new = handlerColumns old) :
    handlerRows (back new) = handlerRows rows := by
  rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, ← alloc.vec.Vec.index_slice_index] at read
  obtain ⟨actual, indexed, read⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
  obtain ⟨inside, atIndex⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ indexed
  unfold handlerRows
  rw [alloc.vec.Vec.set_val_eq]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map]
  by_cases same : index.val = i
  · subst i
    rw [List.getElem?_set_self inside, List.getElem?_eq_getElem inside, ← atIndex]
    exact congrArg some unchanged
  · rw [List.getElem?_set_ne same]

private theorem instruction_type_loop_handlers {state : FnLift} {input : LiftInput}
    {index ei : Usize} {unknown types branchTypes : Slice U16} {effect : GuardEffect} {total : Bool}
    {cursor : InstructionTypeCursor} {out}
    (run : loop (instructionTypesBody state input index unknown types ei effect total branchTypes) cursor = ok out) :
    handlerRows out.2.1 = handlerRows state.effs := by
  refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
    (fun out => handlerRows out.2.1 = handlerRows state.effs) (by intros; trivial) ?_ _ _ True.intro run
  rintro ⟨entries, work, i⟩ finished _ step
  simp only [instructionTypesBody, FnLift.propagate_instruction_types_loop.body] at step
  split at step
  · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
    cases status with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
      subst finished
      rfl
    | Ok block =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
      obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
  · cases pushed : effect.push with
    | none =>
      simp only [pushed] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact handler_update_preserved read rfl
    | some item =>
      obtain ⟨slot, label, isCatch⟩ := item
      simp only [pushed] at step
      obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        subst finished
        rfl
      | Ok block =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, read, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact handler_update_preserved read rfl

private theorem instruction_type_handlers {state after : FnLift} {input : LiftInput} {i : Usize}
    {unknown types types' : Slice U16} {entries entries' : GuardEntries} {work work' : GuardQueue} {status}
    (run : FnLift.propagate_instruction_types state input i unknown types entries work =
      ok (status, after, types', entries', work')) :
    HandlerEffects after = HandlerEffects state := by
  unfold FnLift.propagate_instruction_types at run
  obtain ⟨ei, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨row, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨bifType, total⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨branchTypes, _, run⟩ := (bind_eq_ok _ _ _).mp run
  change Std.bind (loop (instructionTypesBody state input i unknown types ei
    { row with bif_type := bifType } total branchTypes) (entries, work, 0#usize)) _ = _ at run
  obtain ⟨⟨_, _, _, _, _⟩, loops, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl, _, _, _⟩ := Result.ok_injective run
  exact congrArg (state.fi.start, ·) (instruction_type_loop_handlers loops)

private theorem block_type_step_handlers {input : LiftInput} {b : Usize} {unknown : Slice U16}
    (cursor : BlockTypeCursor) (flow : ControlFlow BlockTypeCursor BlockTypeResult)
    (run : blockTypesBody input b unknown cursor = ok flow) :
    HandlerEffects (match flow with | .cont next => next.1 | .done out => out.2.1) =
      HandlerEffects cursor.1 := by
  rcases cursor with ⟨state, entries, work, types, i, fallthrough⟩
  simp only [blockTypesBody, FnLift.propagate_types_loop.body] at run
  obtain ⟨limit, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases fallthrough with
  | false =>
    simp only [Bool.false_eq_true, ite_false, ite_self] at run
    obtain rfl := (Result.ok_injective run).symm
    rfl
  | true =>
    by_cases inside : i < limit
    · simp only [ite_eq_left inside, ite_true, lift, bind_ok] at run
      rcases deref : alloc.vec.Vec.deref_mut types with ⟨_, _⟩
      simp only [deref] at run
      obtain ⟨⟨status, _, _, _, _⟩, transfer, run⟩ := (bind_eq_ok _ _ _).mp run
      have same := instruction_type_handlers transfer
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
        subst flow
        exact same
      | Ok falls =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue falls)) _ = _ at run
        rw [bind_ok] at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain rfl := (Result.ok_injective run).symm
        exact same
    · simp only [ite_eq_right inside, ite_true] at run
      obtain ⟨next, _, run⟩ := (bind_eq_ok _ _ _).mp run
      by_cases existsEntry : next < Slice.len entries
      · simp only [ite_eq_left existsEntry] at run
        obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain rfl := (Result.ok_injective run).symm
        rfl
      · simp only [ite_eq_right existsEntry] at run
        obtain rfl := (Result.ok_injective run).symm
        rfl

private theorem block_type_handlers {state after : FnLift} {input : LiftInput} {b : Usize}
    {unknown : Slice U16} {entries entries' : GuardEntries} {work work' : GuardQueue} {status}
    (run : FnLift.propagate_types state input b unknown entries work = ok (status, after, entries', work')) :
    HandlerEffects after = HandlerEffects state := by
  unfold FnLift.propagate_types at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold FnLift.propagate_types_loop at run
  change loop (blockTypesBody input b unknown) _ = _ at run
  exact BeamcProofs.Opt.Escape.loop_success _ (fun (c : BlockTypeCursor) =>
    HandlerEffects c.1 = HandlerEffects state)
    (fun out => HandlerEffects out.2.1 = HandlerEffects state)
    (fun cursor next invariant step => (block_type_step_handlers cursor (.cont next) step).trans invariant)
    (fun cursor out invariant step => (block_type_step_handlers cursor (.done out) step).trans invariant)
    _ _ rfl run

private theorem guard_erase_handlers {state : FnLift} {i : Usize} {out}
    (run : FnLift.prune_guard_failures_loop1_loop0 state i = ok out) :
    ∃ after, out = pruneFields after ∧ HandlerEffects after = HandlerEffects state := by
  unfold FnLift.prune_guard_failures_loop1_loop0 at run
  refine BeamcProofs.Opt.Escape.loop_success _ (fun (c : FnLift × Usize) =>
    HandlerEffects c.1 = HandlerEffects state)
    (fun out => ∃ after, out = pruneFields after ∧ HandlerEffects after = HandlerEffects state) ?_ ?_ _ _ rfl run
  · rintro ⟨prior, i⟩ next invariant step
    simp only [FnLift.prune_guard_failures_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨effect, back⟩, atIndex, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨edges, raises⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      have preserves := handler_update_preserved (new := { effect with edges, raises }) atIndex rfl
      exact (congrArg (prior.fi.start, ·) preserves).trans invariant
    · cases Result.ok_injective step
  · rintro ⟨prior, i⟩ final invariant step
    simp only [FnLift.prune_guard_failures_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact ⟨prior, rfl, invariant⟩

private theorem guard_worklist_handlers {state after : FnLift} {input : LiftInput} {unknown : alloc.vec.Vec U16}
    {entries : alloc.vec.Vec (Option (alloc.vec.Vec U16))} {work : GuardQueue} {i : Usize}
    (run : loop (guardWorkBody input unknown) (state, entries, work, i) = ok (.Ok (), after)) :
    HandlerEffects after = HandlerEffects state := by
  refine (BeamcProofs.Opt.Escape.loop_success _ (fun (c : GuardWorkCursor) =>
    HandlerEffects c.1 = HandlerEffects state)
    (fun (out : GuardWorkResult) => out.1 = .Ok () → HandlerEffects out.2 = HandlerEffects state)
    ?_ ?_ _ _ rfl run) rfl
  · rintro ⟨prior, entries, work, i⟩ next invariant step
    simp only [guardWorkBody, FnLift.prune_guard_failures_loop1.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨⟨status, _, _, _⟩, visit, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
      | Ok value =>
        cases value
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at step
        rw [bind_ok] at step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        exact (block_type_handlers visit).trans invariant
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
  · rintro ⟨prior, entries, work, i⟩ final invariant step success
    simp only [guardWorkBody, FnLift.prune_guard_failures_loop1.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨⟨status, _, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        subst final
        cases success
      | Ok value =>
        cases value
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at step
        rw [bind_ok] at step
        cases Result.ok_injective step
    · obtain ⟨_, erased, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨after, rfl, preserved⟩ := guard_erase_handlers erased
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact preserved.trans invariant

private theorem guard_scan_fields {state : FnLift} {i : Usize} {out}
    (run : FnLift.prune_guard_failures_loop0 state i = ok out) :
    ∃ j, out = pruneScanFields state j := by
  unfold FnLift.prune_guard_failures_loop0 at run
  exact BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
    (fun out => ∃ j, out = pruneScanFields state j) (by intros; trivial)
    (by
      intro i out _ step
      simp only [FnLift.prune_guard_failures_loop0.body] at step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        · exact ⟨i, (ControlFlow.done.inj (Result.ok_injective step)).symm⟩
      · exact ⟨i, (ControlFlow.done.inj (Result.ok_injective step)).symm⟩)
    _ _ True.intro run

/-- The pruning worklists update guard facts and failure edges while
preserving the function-relative handler effect table. -/
theorem guard_pruning_handler_effects {state after : FnLift} {input : LiftInput}
    (run : FnLift.prune_guard_failures state input = ok (.Ok (), after)) :
    HandlerEffects after = HandlerEffects state := by
  unfold FnLift.prune_guard_failures at run
  obtain ⟨out, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨g, rfl⟩ := guard_scan_fields scanned
  change (if g = state.effs.len then ok ((.Ok () : core.result.Result Unit CompileError), state) else _) = _ at run
  split at run
  · obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2
    rfl
  · simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨status, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases status with
    | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
    | Ok block =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, back⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨facts, pending⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      change loop (guardWorkBody input _) (state, back facts, pending, 0#usize) = _ at run
      exact guard_worklist_handlers run

/-- Successful runs of the production preparation pipeline preserve literal
relocation through layout, effects, guard pruning, handler analysis and liveness. -/
theorem prepared_states_relocated {input shiftedInput : LiftInput} {info : ssa.program.FuncInfo}
    {ready movedReady : FnLift} {delta : U32}
    (sameModule : input.m = shiftedInput.m)
    (offset : UScalar.cast .U32 (Slice.len shiftedInput.lits) -
      UScalar.cast .U32 (Slice.len input.lits) = ok delta)
    (prepared : LiftFunction.Prepared input info ready)
    (shiftedPrepared : LiftFunction.Prepared shiftedInput info movedReady) :
    RelatedStates (UScalar.cast .U32 (Slice.len input.lits)) delta ready movedReady := by
  obtain ⟨labels, split, layout, effects, pruned, handled, labelRun, splitRun, layoutRun, effectRun,
    pruneRun, handlerRun, liveRun⟩ := prepared
  obtain ⟨movedLabels, movedSplit, movedLayout, movedEffects, movedPruned, movedHandled, movedLabelRun,
    movedSplitRun, movedLayoutRun, movedEffectRun, movedPruneRun, movedHandlerRun, movedLiveRun⟩ := shiftedPrepared
  rw [← sameModule, labelRun] at movedLabelRun
  obtain rfl := Result.ok_injective movedLabelRun
  have initialized := initial_state_relocated input shiftedInput info labels offset
  have splitAgreement := split_blocks_relocated initialized sameModule splitRun movedSplitRun
  have layoutAgreement := layout_relocated splitAgreement sameModule layoutRun movedLayoutRun
  have effectAgreement := effects_relocated layoutAgreement sameModule effectRun movedEffectRun
  obtain ⟨shiftedPruned, shiftedPrune, pruneAgreement⟩ :=
    guard_pruning_relocated (shiftedInput := shiftedInput) effectAgreement sameModule pruneRun
  rw [movedPruneRun] at shiftedPrune
  obtain rfl := (Prod.mk.inj (Result.ok_injective shiftedPrune)).2
  have handlerAgreement := (handler_analysis_relocated pruneAgreement sameModule handlerRun movedHandlerRun).1
  exact liveness_relocated handlerAgreement liveRun movedLiveRun

private def resetBlockFields (state : FnLift) (regs : alloc.vec.Vec (Option ssa.ValId)) :=
  (state.new_lits, state.lit_base, state.fi, state.lay, state.bstart, state.bend,
    state.label_block, state.effs, state.entry_state, state.live, state.blocks,
    state.val_types, state.ssa_of, state.param_regs, regs)

private theorem block_reset_registers {state : FnLift} {out}
    (run : FnLift.lift_block_loop0 state 0#usize = ok out) :
    ∃ regs, out = resetBlockFields state regs ∧ regs.val.length = state.regs.val.length ∧
      ∀ i < regs.val.length, regs.val[i]? = some none := by
  let body (cursor : FnLift × Usize) := FnLift.lift_block_loop0.body cursor.1 cursor.2
  let inv (cursor : FnLift × Usize) :=
    cursor.1 = { state with regs := cursor.1.regs } ∧
    cursor.1.regs.val.length = state.regs.val.length ∧
    ∀ i < cursor.2.val, cursor.1.regs.val[i]? = some none
  let post out := ∃ regs, out = resetBlockFields state regs ∧ regs.val.length = state.regs.val.length ∧
      ∀ i < regs.val.length, regs.val[i]? = some none
  change loop body (state, 0#usize) = _ at run
  apply loop_success body inv post ?_ ?_ _ _ ⟨rfl, rfl, by simp⟩ run
  · rintro ⟨current, i⟩ next ⟨same, length, prefixCleared⟩ step
    simp only [body, FnLift.lift_block_loop0.body] at step
    split at step
    · obtain ⟨⟨_, writeBack⟩, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨nextIndex, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      obtain ⟨inside, _, rfl⟩ := vidx_mut_ok _ _ _ _ indexed
      have increment := BeamcProofs.Ssa.add1_ok _ _ advanced
      refine ⟨congrArg (fun s : FnLift => { s with regs := current.regs.set i none }) same,
        by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using length, ?_⟩
      intro j earlier
      change j < nextIndex.val at earlier
      change (current.regs.set i none).val[j]? = _
      rw [alloc.vec.Vec.set_val_eq]
      by_cases sameIndex : j = i.val
      · subst j
        exact List.getElem?_set_self inside
      · rw [List.getElem?_set_ne (Ne.symm sameIndex)]
        exact prefixCleared j (show j < i.val by omega)
    · cases Result.ok_injective step
  · rintro ⟨current, i⟩ result ⟨same, length, prefixCleared⟩ step
    simp only [body, FnLift.lift_block_loop0.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i done
      change ¬ i.val < current.regs.val.length at done
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      have fields := congrArg (fun s : FnLift => resetBlockFields s current.regs) same
      exact ⟨current.regs, fields, length, fun j inside =>
        prefixCleared j (show j < i.val by omega)⟩

private abbrev BlockCursor := FnLift × Usize
private abbrev BlockOut := core.result.Result Unit CompileError × FnLift

private def enteredBlock (state : FnLift) (regs : alloc.vec.Vec (Option ssa.ValId))
    (current : U32) (hstack : alloc.vec.Vec (U32 × U32 × Bool)) : FnLift :=
  { state with regs, cur := some current, hstack }

private def initializeBlock (state : FnLift) (b : Usize) (cleared : alloc.vec.Vec (Option ssa.ValId)) :
    Result BlockCursor := do
  let number ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) state.ssa_of b
  let slot ← lift (UScalar.cast .Usize number)
  let row ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) state.blocks slot
  let params ← alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone row.params
  let regs ← FnLift.lift_block_loop1 state.param_regs cleared b params 0#usize
  let handlers ← alloc.vec.Vec.index
    (core.slice.index.SliceIndexUsizeSlice (Option (alloc.vec.Vec (U32 × U32 × Bool)))) state.entry_state b
  let hstack ← match handlers with
    | none => ok (alloc.vec.Vec.new (U32 × U32 × Bool))
    | some stack => alloc.vec.CloneVec.clone (BuiltinClone (U32 × U32 × Bool)) stack
  let current ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) state.ssa_of b
  let label ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) state.bstart b
  let index ← label + 1#usize
  ok (enteredBlock state regs current hstack, index)

/-- The loop cursor after the actual block reset, parameter and handler
installation, and initial label skip. -/
def BlockStarts (state : FnLift) (block : Usize) (start : FnLift × Usize) : Prop :=
  ∃ cleared, FnLift.lift_block_loop0 state 0#usize = ok (resetBlockFields state cleared) ∧
    initializeBlock state block cleared = ok start

theorem block_start_effect_table {state : FnLift} {block : Usize} {start : BlockCursor}
    (started : BlockStarts state block start) :
    start.1.fi.start = state.fi.start ∧ start.1.effs = state.effs := by
  obtain ⟨_, _, setup⟩ := started
  simp only [initializeBlock, lift, bind_ok] at setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain rfl := (Result.ok_injective setup).symm
  exact ⟨rfl, rfl⟩

theorem block_start_effects {state : FnLift} {block : Usize} {start : BlockCursor}
    (started : BlockStarts state block start) : HandlerEffects start.1 = HandlerEffects state := by
  obtain ⟨index, effects⟩ := block_start_effect_table started
  unfold HandlerEffects
  rw [index, effects]

private theorem lift_block_parts {state after : FnLift} {input : LiftInput} {block : Usize}
    (run : FnLift.lift_block state input block = ok (.Ok (), after)) :
    ∃ (cleared : alloc.vec.Vec (Option ssa.ValId)) (start : BlockCursor),
      cleared.val.length = state.regs.val.length ∧
      (∀ i < cleared.val.length, cleared.val[i]? = some none) ∧
      FnLift.lift_block_loop0 state 0#usize = ok (resetBlockFields state cleared) ∧
      initializeBlock state block cleared = ok start ∧
      FnLift.lift_block_loop2 start.1 input.atoms input.extra input.m input.mc input.lits
        block start.2 = ok (.Ok (), after) := by
  unfold FnLift.lift_block at run
  obtain ⟨out, reset, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨regs, rfl, width, cleared⟩ := block_reset_registers reset
  have initialized :
      (do
        let start ← initializeBlock state block regs
        FnLift.lift_block_loop2 start.1 input.atoms input.extra input.m input.mc input.lits
          block start.2) = ok (.Ok (), after) := by
    simp only [initializeBlock, enteredBlock, Std.bind_assoc, bind_ok]
    exact run
  obtain ⟨start, setup, walked⟩ := (bind_eq_ok _ _ _).mp initialized
  exact ⟨regs, start, width, cleared, reset, setup, walked⟩

/-- Every successful production block run starts at its own initialized
cursor and has a complete trace from that cursor to the exact output. -/
theorem block_start_emission {state emitted : FnLift} {input : LiftInput} {block : Usize}
    (run : FnLift.lift_block state input block = ok (.Ok (), emitted)) :
    ∃ (start finish : FnLift × Usize), BlockStarts state block start ∧
      LiftCfgSim.EmissionSteps input block start finish ∧
      FnLift.lift_block_loop2.body input.atoms input.extra input.m input.mc input.lits block
        finish.1 finish.2 = ok (.done (.Ok (), emitted)) := by
  obtain ⟨regs, start, _, _, reset, setup, walked⟩ := lift_block_parts run
  obtain ⟨finish, steps, last⟩ := LiftCfgSim.block_loop_emission (input := input) (start := start) walked
  exact ⟨start, finish, ⟨regs, reset, setup⟩, steps, last⟩

/-- The real block parameter loop binds each live BEAM register to the SSA
name at the same parameter position. Distinct destination registers keep
earlier bindings intact, and registers outside the row are untouched. -/
theorem block_parameter_registers
    {table : alloc.vec.Vec (alloc.vec.Vec U32)} {block : Usize} {slots : alloc.vec.Vec U32}
    {params : alloc.vec.Vec ssa.ValId} {regs after : alloc.vec.Vec (Option ssa.ValId)}
    (atBlock : table.val[block.val]? = some slots) (distinct : slots.val.Nodup)
    (run : FnLift.lift_block_loop1 table regs block params 0#usize = ok after) :
    (∀ (i : Nat) (slot : U32) (valId : ssa.ValId), slots.val[i]? = some slot → params.val[i]? = some valId →
      after.val[slot.val]? = some (some valId)) ∧
    (∀ slot : U32, slot ∉ slots.val → after.val[slot.val]? = regs.val[slot.val]?) ∧
    (∀ (position : Nat) valId, after.val[position]? = some (some valId) →
      regs.val[position]? = some (some valId) ∨
        ∃ (i : Nat) (slot : U32), slot.val = position ∧ slots.val[i]? = some slot ∧
          params.val[i]? = some valId) := by
  let body (cursor : alloc.vec.Vec (Option ssa.ValId) × Usize) :=
    FnLift.lift_block_loop1.body table block params cursor.1 cursor.2
  let invariant (cursor : alloc.vec.Vec (Option ssa.ValId) × Usize) :=
    (∀ i < cursor.2.val, ∀ slot valId, slots.val[i]? = some slot → params.val[i]? = some valId →
      cursor.1.val[slot.val]? = some (some valId)) ∧
    (∀ slot : U32, slot ∉ slots.val → cursor.1.val[slot.val]? = regs.val[slot.val]?) ∧
    (∀ (position : Nat) valId, cursor.1.val[position]? = some (some valId) →
      regs.val[position]? = some (some valId) ∨
        ∃ (i : Nat) (slot : U32), slot.val = position ∧ slots.val[i]? = some slot ∧
          params.val[i]? = some valId)
  let post (current : alloc.vec.Vec (Option ssa.ValId)) :=
    (∀ (i : Nat) (slot : U32) (valId : ssa.ValId), slots.val[i]? = some slot → params.val[i]? = some valId →
      current.val[slot.val]? = some (some valId)) ∧
    (∀ slot : U32, slot ∉ slots.val → current.val[slot.val]? = regs.val[slot.val]?) ∧
    (∀ (position : Nat) valId, current.val[position]? = some (some valId) →
      regs.val[position]? = some (some valId) ∨
        ∃ (i : Nat) (slot : U32), slot.val = position ∧ slots.val[i]? = some slot ∧
          params.val[i]? = some valId)
  have tableIndex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U32))
      table block = ok slots := by simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, atBlock]
  change loop body (regs, 0#usize) = _ at run
  exact loop_success body invariant post (by
    rintro ⟨current, k⟩ next ⟨boundPrefix, outside, fromParameter⟩ one
    simp only [body, FnLift.lift_block_loop1.body] at one
    split at one
    · obtain ⟨valId, nameAt, one⟩ := (bind_eq_ok _ _ _).mp one
      rw [tableIndex, bind_ok] at one
      obtain ⟨slot, slotAt, one⟩ := (bind_eq_ok _ _ _).mp one
      simp only [lift, bind_ok] at one
      obtain ⟨⟨_, write⟩, written, one⟩ := (bind_eq_ok _ _ _).mp one
      obtain ⟨k', increment, one⟩ := (bind_eq_ok _ _ _).mp one
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective one)).symm
      obtain ⟨inside, _, rfl⟩ := vidx_mut_ok _ _ _ _ written
      have address := cast_usize slot
      have kStep := BeamcProofs.Ssa.add1_ok _ _ increment
      obtain ⟨slotBound, slotEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ slotAt
      obtain ⟨paramBound, paramEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ nameAt
      have atSlot : slots.val[k.val]? = some slot := (List.getElem?_eq_getElem slotBound).trans (congrArg some slotEq.symm)
      have atName : params.val[k.val]? = some valId := (List.getElem?_eq_getElem paramBound).trans (congrArg some paramEq.symm)
      constructor
      · intro i within destination value dst atValue
        change i < k'.val at within
        change (current.set (UScalar.cast .Usize slot) (some valId)).val[destination.val]? = _
        rw [alloc.vec.Vec.set_val_eq, address]
        by_cases same : i = k.val
        · subst i
          have equalDst := Option.some.inj (dst.symm.trans atSlot)
          have equalValue := Option.some.inj (atValue.symm.trans atName)
          subst destination value
          exact List.getElem?_set_self (address ▸ inside)
        · have separate : slot.val ≠ destination.val := by
            intro valueEq
            have identical : slot = destination := UScalar.eq_of_val_eq valueEq
            have equal : slots.val[i]? = slots.val[k.val]? := dst.trans (by rw [identical] at atSlot; exact atSlot.symm)
            exact same (distinct.eq_of_getElem?_eq slotBound equal.symm).symm
          rw [List.getElem?_set_ne separate]
          exact boundPrefix i (show i < k.val by omega) destination value dst atValue
      · constructor
        · intro reg independent
          change (current.set (UScalar.cast .Usize slot) (some valId)).val[reg.val]? = _
          rw [alloc.vec.Vec.set_val_eq, address, List.getElem?_set_ne]
          · exact outside reg independent
          · intro same
            exact independent ((UScalar.eq_of_val_eq same : slot = reg) ▸
              List.mem_of_getElem? atSlot)
        · intro position value binding
          change (current.set (UScalar.cast .Usize slot) (some valId)).val[position]? = _ at binding
          rw [alloc.vec.Vec.set_val_eq, address] at binding
          by_cases same : slot.val = position
          · rw [← same, List.getElem?_set_self (address ▸ inside)] at binding
            have equalValue := Option.some.inj (Option.some.inj binding)
            subst value
            exact .inr ⟨k.val, slot, same, atSlot, atName⟩
          · rw [List.getElem?_set_ne same] at binding
            exact fromParameter position value binding
    · cases Result.ok_injective one) (by
    rintro ⟨current, k⟩ result ⟨boundPrefix, outside, fromParameter⟩ one
    simp only [body, FnLift.lift_block_loop1.body] at one
    split at one
    · obtain ⟨_, _, one⟩ := (bind_eq_ok _ _ _).mp one
      obtain ⟨_, _, one⟩ := (bind_eq_ok _ _ _).mp one
      obtain ⟨_, _, one⟩ := (bind_eq_ok _ _ _).mp one
      simp only [lift, bind_ok] at one
      obtain ⟨_, _, one⟩ := (bind_eq_ok _ _ _).mp one
      obtain ⟨_, _, one⟩ := (bind_eq_ok _ _ _).mp one
      cases Result.ok_injective one
    · rename_i done
      change ¬ k.val < params.val.length at done
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective one)).symm
      refine ⟨fun i slot valId found atName => ?_, outside, fromParameter⟩
      have inside := (List.getElem?_eq_some_iff.mp atName).1
      exact boundPrefix i (show i < k.val by omega) slot valId found atName)
    _ _ ⟨by simp, fun _ _ => rfl, fun _ _ bound => .inl bound⟩ run

/-- The initialized cursor has the register bindings installed by the actual
block parameter loop, before the first bytecode instruction is dispatched. -/
theorem block_start_registers {state : FnLift} {block : Usize} {start : BlockCursor}
    {id : U32} {row : ssa.SsaBlock} {slots : alloc.vec.Vec U32}
    (started : BlockStarts state block start)
    (numbered : state.ssa_of.val[block.val]? = some id)
    (atRow : state.blocks.val[id.val]? = some row)
    (atSlots : state.param_regs.val[block.val]? = some slots) (distinct : slots.val.Nodup) :
    start.1.lay = state.lay ∧
    (∀ (i : Nat) (slot : U32) (valId : ssa.ValId), slots.val[i]? = some slot → row.params.val[i]? = some valId →
      start.1.regs.val[slot.val]? = some (some valId)) ∧
    (∀ (position : Nat) valId, start.1.regs.val[position]? = some (some valId) →
      ∃ (i : Nat) (slot : U32), slot.val = position ∧ slots.val[i]? = some slot ∧
        row.params.val[i]? = some valId) := by
  obtain ⟨regs, reset, setup⟩ := started
  obtain ⟨clearedRegs, shape, _, allClear⟩ := block_reset_registers reset
  have regsEq := congrArg (fun (_, _, _, _, _, _, _, _, _, _, _, _, _, _, regs) => regs) shape
  change regs = clearedRegs at regsEq
  subst clearedRegs
  have number : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) state.ssa_of block = ok id := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, numbered]
  have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
      state.blocks (UScalar.cast .Usize id) = ok row := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, atRow]
  simp only [initializeBlock, number, bind_ok, lift, indexed] at setup
  obtain ⟨params, clone, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨active, bound, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain rfl := (Result.ok_injective setup).symm
  have paramsEq := Result.ok_injective ((MergeBlocks.clone_vals row.params).symm.trans clone)
  subst params
  obtain ⟨forward, _, reverse⟩ := block_parameter_registers atSlots distinct bound
  refine ⟨rfl, forward, ?_⟩
  intro slot valId binding
  rcases reverse slot valId binding with original | fromParameter
  · have inside := (List.getElem?_eq_some_iff.mp original).1
    rw [allClear _ inside] at original
    cases Option.some.inj original
  · exact fromParameter

private theorem block_entries_relocated {base delta : U32} {state shifted : FnLift}
    {b : Usize} {regs : alloc.vec.Vec (Option ssa.ValId)} {start moved : BlockCursor}
    (related : RelatedStates base delta state shifted)
    (original : initializeBlock state b regs = ok start)
    (extended : initializeBlock shifted b regs = ok moved) :
    start.2 = moved.2 ∧ RelatedStates base delta start.1 moved.1 := by
  have sameStart := congrArg FnLift.bstart related.fields
  have sameNumber := congrArg FnLift.ssa_of related.fields
  have sameParams := congrArg FnLift.param_regs related.fields
  have sameHandlers := congrArg FnLift.entry_state related.fields
  change shifted.bstart = state.bstart at sameStart
  change shifted.ssa_of = state.ssa_of at sameNumber
  change shifted.param_regs = state.param_regs at sameParams
  change shifted.entry_state = state.entry_state at sameHandlers
  unfold initializeBlock at original extended
  rw [sameStart, sameNumber, sameParams, sameHandlers] at extended
  obtain ⟨labelId, indexedLabel, original⟩ := (bind_eq_ok _ _ _).mp original
  rw [indexedLabel, bind_ok] at extended
  simp only [lift, bind_ok] at original extended
  obtain ⟨row, indexedRow, original⟩ := (bind_eq_ok _ _ _).mp original
  obtain ⟨movedRow, movedIndexedRow, extended⟩ := (bind_eq_ok _ _ _).mp extended
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ indexedRow
  obtain ⟨_, movedAt, blockRel⟩ := related.blocks _ _ (List.getElem?_eq_getElem inside)
  obtain ⟨movedInside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ movedIndexedRow
  rw [List.getElem?_eq_getElem movedInside] at movedAt
  obtain rfl := Option.some.inj movedAt
  have params := congrArg ssa.SsaBlock.params blockRel.1
  dsimp only at params
  rw [params] at extended
  obtain ⟨paramNames, cloneParams, original⟩ := (bind_eq_ok _ _ _).mp original
  rw [cloneParams, bind_ok] at extended
  obtain ⟨activeRegs, bindParams, original⟩ := (bind_eq_ok _ _ _).mp original
  rw [bindParams, bind_ok] at extended
  obtain ⟨handlerEntry, handlerAt, original⟩ := (bind_eq_ok _ _ _).mp original
  rw [handlerAt, bind_ok] at extended
  obtain ⟨hstack, handlerStack, original⟩ := (bind_eq_ok _ _ _).mp original
  rw [handlerStack, bind_ok] at extended
  simp only [indexedLabel, bind_ok] at original extended
  obtain ⟨first, labelAt, original⟩ := (bind_eq_ok _ _ _).mp original
  rw [labelAt, bind_ok] at extended
  obtain ⟨index, advanced, original⟩ := (bind_eq_ok _ _ _).mp original
  rw [advanced, bind_ok] at extended
  obtain rfl := (Result.ok_injective original).symm
  obtain rfl := (Result.ok_injective extended).symm
  exact ⟨rfl, related.originalBase, related.shiftedBase,
    congrArg (fun s : FnLift => { s with regs := activeRegs, cur := some labelId, hstack }) related.fields,
    related.blockCount, related.blocks⟩

private def blockIteration (input : LiftInput) (block : Usize) (cursor : BlockCursor) :=
  FnLift.lift_block_loop2.body input.atoms input.extra input.m input.mc input.lits block cursor.1 cursor.2

private def BlockStepRelated (base delta : U32) :
    ControlFlow BlockCursor BlockOut → ControlFlow BlockCursor BlockOut → Prop
  | .cont (state, idx), .cont (moved, movedIdx) =>
    idx = movedIdx ∧ RelatedStates base delta state moved
  | .done (.Ok (), state), .done (.Ok (), moved) => RelatedStates base delta state moved
  | .done (.Err _, _), _ => True
  | _, _ => False

private theorem block_iteration_relocated {base delta : U32} {input shiftedInput : LiftInput}
    {before moved : FnLift} {index block : Usize} {left right}
    (related : RelatedStates base delta before moved) (sameModule : input.m = shiftedInput.m)
    (dispatch : ∀ before moved output movedOutput skip movedSkip,
      RelatedStates base delta before moved →
      FnLift.lift_instr before input index block = ok (.Ok skip, output) →
      FnLift.lift_instr moved shiftedInput index block = ok (.Ok movedSkip, movedOutput) →
      skip = movedSkip ∧ RelatedStates base delta output movedOutput)
    (run : blockIteration input block (before, index) = ok left)
    (shiftedRun : blockIteration shiftedInput block (moved, index) = ok right)
    (rightOk : ∀ err state, right ≠ .done (.Err err, state)) :
    BlockStepRelated base delta left right := by
  have sameEnd := congrArg FnLift.bend related.fields
  have sameStart := congrArg FnLift.bstart related.fields
  have sameNumber := congrArg FnLift.ssa_of related.fields
  have sameActive := congrArg FnLift.cur related.fields
  change moved.bend = before.bend at sameEnd
  change moved.bstart = before.bstart at sameStart
  change moved.ssa_of = before.ssa_of at sameNumber
  change moved.cur = before.cur at sameActive
  simp only [blockIteration, FnLift.lift_block_loop2.body] at run shiftedRun
  rw [sameEnd] at shiftedRun
  obtain ⟨last, counted, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [counted, bind_ok] at shiftedRun
  let fallThrough (state : FnLift) (input : LiftInput) : Result (ControlFlow BlockCursor BlockOut) := do
    let next ← block + 1#usize
    if next ≥ alloc.vec.Vec.len state.bstart then do
      let err ← FnLift.err state input (toStr "control falls off the end of the function") last
      ok (.done (.Err err, state))
    else
      let id ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) state.ssa_of next
      if id = BeamcCore.Lift.ssa.program.NONE then do
        let err ← FnLift.err state input (toStr "control falls off the end of the function") last
        ok (.done (.Err err, state))
      else
        let args ← FnLift.edge_args state input next none last
        let flow ← core.result.Result.Insts.CoreOpsTry.branch args
        match flow with
        | .Continue values =>
          let target ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) state.ssa_of next
          let finished ← FnLift.terminate state (.Jump target values)
          ok (.done (.Ok (), finished))
        | .Break residual =>
          let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame CompileError) residual
          ok (.done (err, state))
  have fallthrough : ∀ left right,
      fallThrough before input = ok left → fallThrough moved shiftedInput = ok right →
      ∀ current, before.cur = some current → BlockStepRelated base delta left right := by
    intro left right one two current active
    unfold fallThrough at one two
    obtain ⟨successor, advanced, one⟩ := (bind_eq_ok _ _ _).mp one
    change Std.bind (block + 1#usize) _ = _ at two
    rw [advanced, bind_ok, sameStart, sameNumber] at two
    by_cases outside : successor ≥ alloc.vec.Vec.len before.bstart
    · rw [ite_eq_left outside] at one
      obtain ⟨_, _, one⟩ := (bind_eq_ok _ _ _).mp one
      obtain rfl := (Result.ok_injective one).symm
      trivial
    · rw [ite_eq_right outside] at one two
      obtain ⟨target, targetAt, one⟩ := (bind_eq_ok _ _ _).mp one
      change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) before.ssa_of successor) _ = _ at two
      rw [targetAt, bind_ok] at two
      by_cases empty : target = BeamcCore.Lift.ssa.program.NONE
      · rw [ite_eq_left empty] at one
        obtain ⟨_, _, one⟩ := (bind_eq_ok _ _ _).mp one
        obtain rfl := (Result.ok_injective one).symm
        trivial
      · rw [ite_eq_right empty] at one two
        obtain ⟨args, resolved, one⟩ := (bind_eq_ok _ _ _).mp one
        change Std.bind (FnLift.edge_args moved shiftedInput successor none last) _ = _ at two
        rw [edge_arguments_relocated related sameModule, resolved, bind_ok] at two
        cases args with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at one
          obtain rfl := one.symm
          trivial
        | Ok values =>
          change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
            (core.result.Result.Ok (E := CompileError) values)) _ = _ at one two
          rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at one two
          dsimp only at one two
          simp only [targetAt, bind_ok] at one two
          obtain ⟨output, terminated, doneFirst⟩ := (bind_eq_ok _ _ _).mp one
          obtain ⟨movedOutput, movedTerminated, doneSecond⟩ := (bind_eq_ok _ _ _).mp two
          obtain rfl := (Result.ok_injective doneFirst).symm
          obtain rfl := (Result.ok_injective doneSecond).symm
          exact terminate_relocated related active (terminate_active_in_range active terminated)
            terminated movedTerminated
  by_cases inside : index < last
  · rw [ite_eq_left inside] at run shiftedRun
    cases active : before.cur with
    | none =>
      simp only [active, sameActive, core.option.Option.is_some] at run shiftedRun
      obtain rfl := (Result.ok_injective run).symm
      obtain rfl := (Result.ok_injective shiftedRun).symm
      exact related
    | some current =>
      simp only [active, sameActive, core.option.Option.is_some] at run shiftedRun
      obtain ⟨⟨outcome, output⟩, lifted, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨movedOutcome, movedOutput⟩, movedLifted, shiftedRun⟩ := (bind_eq_ok _ _ _).mp shiftedRun
      cases outcome with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
        obtain rfl := run.symm
        trivial
      | Ok skip =>
        change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
          (core.result.Result.Ok (E := CompileError) skip)) _ = _ at run
        rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        obtain ⟨width, widthRun, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨next, numbered, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain rfl := (Result.ok_injective run).symm
        cases movedOutcome with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at shiftedRun
          exact (rightOk err movedOutput shiftedRun.symm).elim
        | Ok movedSkip =>
          obtain ⟨rfl, advanced⟩ := dispatch _ _ _ _ _ _ related lifted movedLifted
          change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
            (core.result.Result.Ok (E := CompileError) skip)) _ = _ at shiftedRun
          rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at shiftedRun
          dsimp only at shiftedRun
          rw [widthRun, bind_ok, numbered, bind_ok] at shiftedRun
          obtain rfl := (Result.ok_injective shiftedRun).symm
          exact ⟨rfl, advanced⟩
  · rw [ite_eq_right inside] at run shiftedRun
    cases active : before.cur with
    | none =>
      simp only [sameActive, active, core.option.Option.is_some] at run shiftedRun
      obtain rfl := (Result.ok_injective run).symm
      obtain rfl := (Result.ok_injective shiftedRun).symm
      exact related
    | some current =>
      simp only [sameActive, active, core.option.Option.is_some] at run shiftedRun
      exact fallthrough _ _ run shiftedRun current active

/-- A real block's dispatch loop preserves relocation when each dispatched
opcode preserves it. This handles arbitrary instruction counts, consumed
operands, terminated blocks and the synthesized fall-through jump. -/
theorem block_loop_relocated {base delta : U32} {input shiftedInput : LiftInput}
    {before moved after movedAfter : FnLift} {index block : Usize}
    (related : RelatedStates base delta before moved) (sameModule : input.m = shiftedInput.m)
    (dispatch : ∀ index before moved output movedOutput skip movedSkip,
      RelatedStates base delta before moved →
      FnLift.lift_instr before input index block = ok (.Ok skip, output) →
      FnLift.lift_instr moved shiftedInput index block = ok (.Ok movedSkip, movedOutput) →
      skip = movedSkip ∧ RelatedStates base delta output movedOutput)
    (run : FnLift.lift_block_loop2 before input.atoms input.extra input.m input.mc input.lits
      block index = ok (.Ok (), after))
    (shiftedRun : FnLift.lift_block_loop2 moved shiftedInput.atoms shiftedInput.extra shiftedInput.m
      shiftedInput.mc shiftedInput.lits block index = ok (.Ok (), movedAfter)) :
    RelatedStates base delta after movedAfter := by
  let right := blockIteration shiftedInput block
  let inv (cursor : BlockCursor) := ∃ shifted, RelatedStates base delta cursor.1 shifted ∧
    loop right (shifted, cursor.2) = ok (.Ok (), movedAfter)
  let post (out : BlockOut) := match out.1 with
    | .Err _ => True
    | .Ok _ => RelatedStates base delta out.2 movedAfter
  have matchIteration {s shifted : FnLift} {i : Usize} {left : ControlFlow BlockCursor BlockOut}
      (relation : RelatedStates base delta s shifted)
      (head : blockIteration input block (s, i) = ok left)
      (tail : loop right (shifted, i) = ok (.Ok (), movedAfter)) :
      ∃ flow, BlockStepRelated base delta left flow ∧
        (match flow with
         | .cont next => loop right next
         | .done final => ok final) = ok (.Ok (), movedAfter) := by
    rw [loop.eq_1] at tail
    obtain ⟨flow, headRight, tail⟩ := (bind_eq_ok _ _ _).mp tail
    have success : ∀ err state, flow ≠ .done (.Err err, state) := by
      intro err state errRun
      rw [errRun] at tail
      cases Result.ok_injective tail
    refine ⟨flow, block_iteration_relocated relation sameModule (dispatch i) head headRight success, ?_⟩
    cases flow <;> exact tail
  change loop (blockIteration input block) (before, index) = _ at run
  change loop right (moved, index) = _ at shiftedRun
  exact loop_success (blockIteration input block) inv post
    (by
      rintro ⟨s, i⟩ ⟨out, j⟩ ⟨shifted, relation, tail⟩ head
      obtain ⟨flow, step, tail⟩ := matchIteration relation head tail
      cases flow with
      | done => exact False.elim step
      | cont cursor =>
        rcases cursor with ⟨movedOut, movedIndex⟩
        obtain ⟨equal, advanced⟩ := step
        subst movedIndex
        exact ⟨movedOut, advanced, tail⟩)
    (by
      rintro ⟨s, i⟩ ⟨outcome, out⟩ ⟨shifted, relation, tail⟩ head
      cases outcome with
      | Err _ => trivial
      | Ok value =>
        cases value
        obtain ⟨flow, step, tail⟩ := matchIteration relation head tail
        cases flow with
        | cont => exact False.elim step
        | done final =>
          obtain rfl := Result.ok_injective tail
          exact step)
    _ _ ⟨moved, related, shiftedRun⟩ run

/-- The production block entry and the complete block loop commute with
relocation once the real dispatcher preserves it for each executed opcode. -/
theorem lift_block_relocated {base delta : U32} {input shiftedInput : LiftInput}
    {before shifted after shiftedAfter : FnLift} {block : Usize}
    (related : RelatedStates base delta before shifted) (sameModule : input.m = shiftedInput.m)
    (dispatch : ∀ index before moved output movedOutput skip movedSkip,
      RelatedStates base delta before moved →
      FnLift.lift_instr before input index block = ok (.Ok skip, output) →
      FnLift.lift_instr moved shiftedInput index block = ok (.Ok movedSkip, movedOutput) →
      skip = movedSkip ∧ RelatedStates base delta output movedOutput)
    (run : FnLift.lift_block before input block = ok (.Ok (), after))
    (shiftedRun : FnLift.lift_block shifted shiftedInput block = ok (.Ok (), shiftedAfter)) :
    RelatedStates base delta after shiftedAfter := by
  obtain ⟨beforeRegs, ⟨start, index⟩, length, clear, _, prepared, body⟩ := lift_block_parts run
  obtain ⟨shiftedRegs, ⟨moved, movedIndex⟩, movedLength, movedClear, _, movedPrepared, movedBody⟩ :=
    lift_block_parts shiftedRun
  have inputRegs := congrArg FnLift.regs related.fields
  change shifted.regs = before.regs at inputRegs
  have width : shiftedRegs.val.length = beforeRegs.val.length :=
    movedLength.trans ((congrArg (fun regs : alloc.vec.Vec (Option ssa.ValId) => regs.val.length) inputRegs).trans length.symm)
  have sameRegs : shiftedRegs = beforeRegs := by
    apply alloc.vec.Vec.ext
    apply List.ext_getElem?
    intro i
    by_cases inside : i < beforeRegs.val.length
    · rw [clear i inside, movedClear i (width.symm ▸ inside)]
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt inside),
        List.getElem?_eq_none (width.symm ▸ Nat.le_of_not_gt inside)]
  subst shiftedRegs
  obtain ⟨equalIndex, starts⟩ := block_entries_relocated related prepared movedPrepared
  change index = movedIndex at equalIndex
  subst movedIndex
  exact block_loop_relocated starts sameModule dispatch body movedBody

/-- Once the initialized function states agree, all remaining per-function
relocation obligations are at the executed production dispatch arms. -/
theorem function_schedule_relocated {base delta : U32} {input shiftedInput : LiftInput}
    {start shiftedStart finish shiftedFinish : FnLift × Usize}
    (initial : RelatedStates base delta start.1 shiftedStart.1)
    (startIndex : start.2.val = shiftedStart.2.val) (finalIndex : finish.2.val = shiftedFinish.2.val)
    (first : LiftCfgSim.FunctionEmissionSteps input start finish)
    (second : LiftCfgSim.FunctionEmissionSteps shiftedInput shiftedStart shiftedFinish)
    (sameModule : input.m = shiftedInput.m)
    (dispatch : ∀ index block before moved output movedOutput skip movedSkip,
      RelatedStates base delta before moved →
      FnLift.lift_instr before input index block = ok (.Ok skip, output) →
      FnLift.lift_instr moved shiftedInput index block = ok (.Ok movedSkip, movedOutput) →
      skip = movedSkip ∧ RelatedStates base delta output movedOutput) :
    RelatedStates base delta finish.1 shiftedFinish.1 :=
  scheduled_blocks_relocated initial startIndex finalIndex first second
    (fun block _ _ _ _ related left right =>
      lift_block_relocated related sameModule (fun index => dispatch index block) left right)

/-- A pair of successful dispatcher runs keeps its cursor advance and its
emitted state related at the two literal pool bases. -/
def DispatchRelocated (input shiftedInput : LiftInput) (base delta : U32) : Prop :=
  ∀ index block before moved output movedOutput skip movedSkip,
    RelatedStates base delta before moved →
    FnLift.lift_instr before input index block = ok (.Ok skip, output) →
    FnLift.lift_instr moved shiftedInput index block = ok (.Ok movedSkip, movedOutput) →
    skip = movedSkip ∧ RelatedStates base delta output movedOutput

def unaryGuardOpcode : Option ssa.TypeTest → U16
  | none => 58#u16
  | some .Integer => 45#u16
  | some .Float => 46#u16
  | some .Number => 47#u16
  | some .Atom => 48#u16
  | some .Pid => 49#u16
  | some .Reference => 50#u16
  | some .Port => 51#u16
  | some .Nil => 52#u16
  | some .Binary => 53#u16
  | some .Bitstring => 129#u16
  | some .List => 55#u16
  | some .NonEmptyList => 56#u16
  | some .Tuple => 57#u16
  | some .Map => 156#u16
  | some .Function => 77#u16
  | some .Boolean => 114#u16
  | some .AnyNativeRecord => 186#u16

private def guardPrimitive (kind : Option ssa.TypeTest) (args : Slice beam.BeamArg) : Result ssa.PrimOp := do
  match kind with
  | some test => ok (.TypeTest test)
  | none =>
    let arityArg ← Slice.index_usize args 2#usize
    let arity ← BeamcCore.Lift.ssa.lift.uval arityArg
    let count ← lift (UScalar.cast .U32 arity)
    ok (.TestArity count)

private def liftUnaryGuard (state : FnLift) (input : LiftInput) (args : Slice beam.BeamArg)
    (kind : Option ssa.TypeTest) (index : Usize) : Result (core.result.Result Unit CompileError × FnLift) := do
  let arg ← Slice.index_usize args 1#usize
  let (result, readState) ← FnLift.read state input arg index
  let flow ← core.result.Result.Insts.CoreOpsTry.branch result
  match flow with
  | .Continue value =>
    let operation ← guardPrimitive kind args
    let operands ← lift (Array.to_slice (Array.make 1#usize [value]))
    let failure ← Slice.index_usize args 0#usize
    let label ← BeamcCore.Lift.ssa.lift.label_of failure
    let (status, after) ← FnLift.test readState input operation (alloc.slice.Slice.into_vec operands) label index
    let flow ← core.result.Result.Insts.CoreOpsTry.branch status
    match flow with
    | .Continue _ => ok (.Ok (), after)
    | .Break residual =>
      let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame CompileError) residual
      ok (err, after)
  | .Break residual =>
    let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame CompileError) residual
    ok (err, readState)

private theorem lift_unary_guard_eq (state : FnLift) (input : LiftInput) (args : Slice beam.BeamArg)
    (kind : Option ssa.TypeTest) (index : Usize) :
    FnLift.lift_guard state input args (unaryGuardOpcode kind) index =
      liftUnaryGuard state input args kind index := by
  let sourceAction (finish : FnLift → ssa.ValId → Result (core.result.Result Unit CompileError × FnLift)) := do
    let arg ← Slice.index_usize args 1#usize
    let (result, readState) ← FnLift.read state input arg index
    let flow ← core.result.Result.Insts.CoreOpsTry.branch result
    match flow with
    | .Continue value => finish readState value
    | .Break residual =>
      let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame CompileError) residual
      ok (err, readState)
  let suffix (operation : ssa.PrimOp) (readState : FnLift) (value : ssa.ValId) :
      Result (core.result.Result Unit CompileError × FnLift) := do
    let operands ← lift (Std.Array.to_slice (Array.make 1#usize [value]))
    let failure ← Slice.index_usize args 0#usize
    let label ← BeamcCore.Lift.ssa.lift.label_of failure
    let (status, after) ← FnLift.test readState input operation (alloc.slice.Slice.into_vec operands) label index
    let flow ← core.result.Result.Insts.CoreOpsTry.branch status
    match flow with
    | .Continue _ => ok (.Ok (), after)
    | .Break residual =>
      let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame CompileError) residual
      ok (err, after)
  have unary (test : ssa.TypeTest) : FnLift.lift_guard state input args (unaryGuardOpcode (some test)) index =
      Std.bind (ok test) (fun resolved => sourceAction (suffix (.TypeTest resolved))) := by
    cases test <;> rfl
  have arity : FnLift.lift_guard state input args (unaryGuardOpcode none) index =
      sourceAction (fun readState value => do
        let arityArg ← Slice.index_usize args 2#usize
        let arity ← BeamcCore.Lift.ssa.lift.uval arityArg
        let count ← lift (UScalar.cast .U32 arity)
        suffix (.TestArity count) readState value) := rfl
  cases kind
  case' some test => rw [unary, bind_ok]
  case' none => rw [arity]
  all_goals
    simp only [sourceAction, suffix, liftUnaryGuard, guardPrimitive, Std.bind_assoc, bind_ok]
    congr 1

private theorem unary_guard_dispatch_fields {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {ins : beam.BeamInstr} {kind : Option ssa.TypeTest}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = unaryGuardOpcode kind)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ liftUnaryGuard state input (alloc.vec.Vec.deref ins.args) kind index = ok (.Ok (), after) := by
  let args := alloc.vec.Vec.deref ins.args
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  have dispatched : FnLift.lift_instr state input index block = (do
      let (r, next) ← FnLift.lift_guard state input args (unaryGuardOpcode kind) index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch r
      match flow with
      | .Continue _ => ok (.Ok 0#usize, next)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame CompileError) residual
        ok (err, next)) := by
    rw [FnLift.lift_instr, indexed, bind_ok, opcode]
    cases kind with
    | none => rfl
    | some test => cases test <;> rfl
  rw [dispatched] at run
  obtain ⟨⟨status, next⟩, guard, run⟩ := (bind_eq_ok _ _ _).mp run
  cases status with
  | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
  | Ok value =>
    cases value
    simp [core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨skipEq, rfl⟩ := run
    refine ⟨skipEq.symm, ?_⟩
    exact (lift_unary_guard_eq state input args kind index) ▸ guard

private theorem unary_guard_reads {state after : FnLift} {input : LiftInput}
    {args : Slice beam.BeamArg} {kind : Option ssa.TypeTest} {index : Usize}
    (run : liftUnaryGuard state input args kind index = ok (.Ok (), after)) :
    ∃ arg value readState op label,
      Slice.index_usize args 1#usize = ok arg ∧
      FnLift.read state input arg index = ok (.Ok value, readState) ∧
      guardPrimitive kind args = ok op ∧
      (do let fail ← Slice.index_usize args 0#usize; BeamcCore.Lift.ssa.lift.label_of fail) = ok label ∧
      FnLift.test readState input op (LiftGuard.singletonArgument value) label index = ok (.Ok (), after) := by
  unfold liftUnaryGuard at run
  obtain ⟨arg, argAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨status, readState⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  cases status with
  | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
  | Ok value =>
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue value)) _ = _ at run
    rw [bind_ok] at run
    simp only [lift, bind_ok] at run
    obtain ⟨op, chosen, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨fail, failAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨label, decoded, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨status, next⟩, tested, run⟩ := (bind_eq_ok _ _ _).mp run
    cases status with
    | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
    | Ok value' =>
      cases value'
      simp [core.result.Result.Insts.CoreOpsTry.branch] at run
      subst next
      exact ⟨arg, value, readState, op, label, argAt, read, chosen,
        (bind_eq_ok _ _ _).mpr ⟨_, failAt, decoded⟩, tested⟩

/-- All unary type tests and tuple-arity tests preserve literal relocation
through the actual read, boolean primitive, and conditional edge. -/
theorem unary_guard_dispatch_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {index block skip movedSkip : Usize} {ins : beam.BeamInstr}
    {kind : Option ssa.TypeTest} (related : RelatedStates base delta source shifted)
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ i root, FnLift.lit_root source input i = ok root → root.val < base.val)
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = unaryGuardOpcode kind)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok movedSkip, movedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after movedAfter := by
  obtain ⟨rfl, body⟩ := unary_guard_dispatch_fields found opcode run
  obtain ⟨rfl, movedBody⟩ := unary_guard_dispatch_fields (sameCode ▸ found) opcode movedRun
  obtain ⟨arg, value, readState, op, label, argAt, read, chosen, fail, test⟩ := unary_guard_reads body
  obtain ⟨arg', value', readState', op', label', argAt', read', chosen', fail', test'⟩ := unary_guard_reads movedBody
  obtain rfl := Result.ok_injective (argAt'.symm.trans argAt)
  obtain rfl := Result.ok_injective (chosen'.symm.trans chosen)
  obtain rfl := Result.ok_injective (fail'.symm.trans fail)
  obtain ⟨rfl, reads⟩ := read_relocated related sameContext prepared read read'
  unfold FnLift.test at test test'
  obtain ⟨⟨_, _⟩, prim, branch⟩ := (bind_eq_ok _ _ _).mp test
  obtain ⟨⟨_, _⟩, movedPrim, movedBranch⟩ := (bind_eq_ok _ _ _).mp test'
  obtain ⟨rfl, emitted⟩ := prim1_relocated reads prim movedPrim
  exact ⟨rfl, branch_on_relocated emitted sameCode branch movedBranch⟩

inductive ExtendedGuard where
  | functionArity | taggedTuple | nativeRecord | recordAccessible | mapFields

def extendedGuardOpcode : ExtendedGuard → U16
  | .functionArity => 115#u16
  | .taggedTuple => 159#u16
  | .nativeRecord => 187#u16
  | .recordAccessible => 190#u16
  | .mapFields => 157#u16

/-- An extracted compiler result paired with the updated function state. -/
abbrev LiftResult (α : Type) := Result (core.result.Result α CompileError × FnLift)

/-- The extracted success branch passes both the result and the updated state. -/
def continueLift (first : LiftResult α) (next : α → FnLift → LiftResult β) :
    LiftResult β := do
  let (status, state) ← first
  let flow ← core.result.Result.Insts.CoreOpsTry.branch status
  match flow with
  | .Continue value => next value state
  | .Break residual =>
    let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      β (core.convert.FromSame CompileError) residual
    ok (error, state)

theorem lift_continue_success {first : LiftResult α} {next : α → FnLift → LiftResult β}
    {value : β} {after : FnLift} (run : continueLift first next = ok (.Ok value, after)) :
    ∃ operand state, first = ok (.Ok operand, state) ∧ next operand state = ok (.Ok value, after) := by
  unfold continueLift at run
  obtain ⟨⟨status, state⟩, stepped, run⟩ := (bind_eq_ok _ _ _).mp run
  cases status with
  | Ok operand =>
    exact ⟨operand, state, stepped, by
      simpa only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using run⟩
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

private def readGuardArg (state : FnLift) (input : LiftInput) (args : Slice beam.BeamArg)
    (position index : Usize) : LiftResult ssa.ValId := do
  let operand ← Slice.index_usize args position
  FnLift.read state input operand index

private def readGuardAtom (state : FnLift) (input : LiftInput) (args : Slice beam.BeamArg)
    (position index : Usize) : LiftResult U32 := do
  let operand ← Slice.index_usize args position
  let atom ← FnLift.global_atom state input operand index
  ok (atom, state)

private def readGuardKeys (state : FnLift) (input : LiftInput) (args : Slice beam.BeamArg)
    (index : Usize) : LiftResult (alloc.vec.Vec ssa.ValId) := do
  let operand ← Slice.index_usize args 2#usize
  let keys ← BeamcCore.Lift.ssa.lift.list_of operand
  FnLift.read_list state input keys index

def finishGuard (state : FnLift) (input : LiftInput) (args : Slice beam.BeamArg)
    (index : Usize) (op : ssa.PrimOp) (operands : alloc.vec.Vec ssa.ValId) : LiftResult Unit := do
  let failArg ← Slice.index_usize args 0#usize
  let label ← BeamcCore.Lift.ssa.lift.label_of failArg
  continueLift (FnLift.test state input op operands label index) (fun _ after => ok (.Ok (), after))

private def twoGuardArgs (first second : ssa.ValId) : alloc.vec.Vec ssa.ValId :=
  alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [first, second]))

private def badRecordScope (state : FnLift) (input : LiftInput) (index : Usize) :
    LiftResult Unit :=
  Std.bind (FnLift.err state input (toStr "invalid record accessibility scope") index)
    fun ce => ok (.Err ce, state)

private def recordAccessibleGuard (state : FnLift) (input : LiftInput)
    (args : Slice beam.BeamArg) (index : Usize) (first : ssa.ValId) :
    beam.BeamArg → LiftResult Unit
  | .LiteralInt _ => badRecordScope state input index
  | .BigInt _ => badRecordScope state input index
  | .Atom i =>
    Std.bind (FnLift.atom_name state input (.Atom i)) fun atomName =>
    Std.bind (Str.Insts.CoreCmpPartialEqStr.eq atomName (toStr "external")) fun external =>
    if external then
      finishGuard state input args index (.IsRecordAccessible .External)
        (LiftGuard.singletonArgument first)
    else
      finishGuard state input args index (.IsRecordAccessible (.Module input.mc.mod_atom))
        (LiftGuard.singletonArgument first)
  | .XReg _ => badRecordScope state input index
  | .YReg _ => badRecordScope state input index
  | .FReg _ => badRecordScope state input index
  | .Label _ => badRecordScope state input index
  | .LiteralRef _ => badRecordScope state input index
  | .FloatBits _ => badRecordScope state input index
  | .List _ => badRecordScope state input index
  | .AllocList _ => badRecordScope state input index
  | .TypedReg _ _ _ => badRecordScope state input index
  | .Unsigned _ => badRecordScope state input index
  | .Nil => badRecordScope state input index
  | .Char _ => badRecordScope state input index

private def extendGuard (kind : ExtendedGuard) (state : FnLift) (input : LiftInput)
    (args : Slice beam.BeamArg) (index : Usize) (first : ssa.ValId) : LiftResult Unit :=
  match kind with
  | .functionArity =>
    continueLift (readGuardArg state input args 2#usize index) fun second after =>
      finishGuard after input args index .IsFunctionArity (twoGuardArgs first second)
  | .recordAccessible =>
    -- The scope is a static atom (`emu/ops.tab`, `erl_record.c:452-468`): `external` tests
    -- for an exported record, any other atom for one of the current module.
    Std.bind (Slice.index_usize args 2#usize) fun scopeArg =>
      recordAccessibleGuard state input args index first scopeArg
  | .taggedTuple =>
    continueLift (readGuardAtom state input args 3#usize index) fun atom after => do
      let countArg ← Slice.index_usize args 2#usize
      let count ← BeamcCore.Lift.ssa.lift.uval countArg
      let arity ← lift (UScalar.cast .U32 count)
      finishGuard after input args index (.IsTaggedTuple arity atom) (LiftGuard.singletonArgument first)
  | .nativeRecord =>
    continueLift (readGuardAtom state input args 2#usize index) fun moduleAtom after =>
    continueLift (readGuardAtom after input args 3#usize index) fun nameAtom after =>
      finishGuard after input args index (.IsNativeRecord ⟨moduleAtom, nameAtom⟩)
        (LiftGuard.singletonArgument first)
  | .mapFields =>
    continueLift (readGuardKeys state input args index) fun keys after => do
      let operands ← alloc.vec.Vec.extend_from_slice ssa.ValId.Insts.CoreCloneClone
        (LiftGuard.singletonArgument first) (alloc.vec.Vec.deref keys)
      finishGuard after input args index .HasMapFields operands

-- Reduce only the selected production branch, leaving the Result bind intact.
open Lean Meta Elab Tactic in
scoped elab "beamc_lift_reduce_head" : tactic => withMainContext do
  let goal ← getMainGoal
  let some (_, left, right) := (← goal.getType).eq? | throwError "expected equality"
  let selected ← withTransparency .all <| withCanUnfoldPred
    (fun _ i => pure (i.name != ``Aeneas.Std.bind && i.name != ``Bind.bind)) <| whnf left
  replaceMainGoal [← goal.replaceTargetDefEq (← mkEq selected right)]
theorem bind_cont_congr {a : Result α} {f g : α → Result β}
    (same : ∀ x, f x = g x) : Std.bind a f = Std.bind a g :=
  congrArg (Std.bind a) (funext same)

private theorem lift_extended_guard_eq (kind : ExtendedGuard) (state : FnLift) (input : LiftInput)
    (args : Slice beam.BeamArg) (index : Usize) :
    FnLift.lift_guard state input args (extendedGuardOpcode kind) index =
      continueLift (readGuardArg state input args 1#usize index) (fun value ready =>
        extendGuard kind ready input args index value) := by
  cases kind <;> simp only [extendedGuardOpcode] <;> unfold FnLift.lift_guard <;>
    beamc_lift_reduce_head <;>
    simp only [extendGuard, continueLift, readGuardArg, readGuardAtom, readGuardKeys,
      finishGuard, twoGuardArgs, recordAccessibleGuard, badRecordScope, LiftGuard.singletonArgument,
      Std.bind_assoc, bind_ok, lift,
      alloc.boxed.Box.new_uninit, alloc.boxed.BoxMaybeUninit.write, uncurry_apply_pair]
  all_goals repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | split

private theorem extended_guard_dispatch_fields {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {ins : beam.BeamInstr} {kind : ExtendedGuard}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = extendedGuardOpcode kind)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ continueLift (readGuardArg state input ins.args.deref 1#usize index)
      (fun value ready => extendGuard kind ready input ins.args.deref index value) = ok (.Ok (), after) := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  have dispatched : FnLift.lift_instr state input index block = continueLift
      (FnLift.lift_guard state input ins.args.deref (extendedGuardOpcode kind) index)
        (fun _ next => ok (.Ok 0#usize, next)) := by
    rw [FnLift.lift_instr, indexed, bind_ok, opcode]
    cases kind <;> dsimp only [extendedGuardOpcode] <;> beamc_lift_reduce_head <;>
      unfold continueLift
    all_goals repeat' first
      | rfl
      | (apply bind_cont_congr; intro value)
      | split
  rw [dispatched, lift_extended_guard_eq] at run
  obtain ⟨⟨⟩, next, guarded, ran⟩ := lift_continue_success run
  obtain ⟨sameSkip, rfl⟩ := Prod.mk.inj (Result.ok_injective ran)
  exact ⟨(core.result.Result.Ok.inj sameSkip).symm, guarded⟩

private theorem read_guard_arg_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {args : Slice beam.BeamArg} {position index : Usize}
    {first second : ssa.ValId} (related : RelatedStates base delta source shifted)
    (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (run : readGuardArg source input args position index = ok (.Ok first, after))
    (movedRun : readGuardArg shifted shiftedInput args position index = ok (.Ok second, movedAfter)) :
    second = first ∧ RelatedStates base delta after movedAfter := by
  obtain ⟨arg, picked, read⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨movedArg, movedPicked, movedRead⟩ := (bind_eq_ok _ _ _).mp movedRun
  obtain rfl := Result.ok_injective (picked.symm.trans movedPicked)
  exact read_relocated related sameContext (prepared _) read movedRead

private theorem read_guard_atom_agrees {input shiftedInput : LiftInput} {source shifted after movedAfter : FnLift}
    {args : Slice beam.BeamArg} {position index : Usize} {first second : U32}
    (sameContext : input.mc = shiftedInput.mc)
    (run : readGuardAtom source input args position index = ok (.Ok first, after))
    (movedRun : readGuardAtom shifted shiftedInput args position index = ok (.Ok second, movedAfter)) :
    second = first ∧ after = source ∧ movedAfter = shifted := by
  obtain ⟨arg, picked, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨movedArg, movedPicked, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  obtain rfl := Result.ok_injective (picked.symm.trans movedPicked)
  obtain ⟨status, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨movedStatus, movedRead, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective movedRun)
  refine ⟨?_, rfl, rfl⟩
  cases arg
  case' Atom atom =>
    simp only [FnLift.global_atom, sameContext, lift, bind_ok] at read movedRead
    rw [read] at movedRead
    exact core.result.Result.Ok.inj (Result.ok_injective movedRead).symm
  all_goals
    simp only [FnLift.global_atom] at read
    obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp read
    cases Result.ok_injective impossible

theorem finish_guard_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {args : Slice beam.BeamArg} {index : Usize}
    {op : ssa.PrimOp} {operands : alloc.vec.Vec ssa.ValId}
    (related : RelatedStates base delta source shifted) (sameCode : input.m = shiftedInput.m)
    (run : finishGuard source input args index op operands = ok (.Ok (), after))
    (movedRun : finishGuard shifted shiftedInput args index op operands = ok (.Ok (), movedAfter)) :
    RelatedStates base delta after movedAfter := by
  obtain ⟨branch, found, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨movedBranch, movedFound, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  obtain rfl := Result.ok_injective (found.symm.trans movedFound)
  obtain ⟨label, decoded, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨movedLabel, movedDecoded, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  obtain rfl := Result.ok_injective (decoded.symm.trans movedDecoded)
  obtain ⟨⟨⟩, _, step, ran⟩ := lift_continue_success run
  obtain ⟨⟨⟩, _, movedStep, movedRan⟩ := lift_continue_success movedRun
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective ran)
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective movedRan)
  obtain ⟨⟨_, _⟩, prim, branch⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨⟨_, _⟩, movedPrim, movedBranch⟩ := (bind_eq_ok _ _ _).mp movedStep
  obtain ⟨rfl, emitted⟩ := prim1_relocated related prim movedPrim
  exact branch_on_relocated emitted sameCode branch movedBranch

/-- Guards with multiple operands, record references and map keys relocate
their actual reads before reaching the common test and failure edge. -/
theorem extended_guard_dispatch_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {index block skip movedSkip : Usize} {ins : beam.BeamInstr}
    {kind : ExtendedGuard} (related : RelatedStates base delta source shifted)
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = extendedGuardOpcode kind)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok movedSkip, movedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after movedAfter := by
  obtain ⟨rfl, body⟩ := extended_guard_dispatch_fields found opcode run
  obtain ⟨rfl, movedBody⟩ := extended_guard_dispatch_fields (sameCode ▸ found) opcode movedRun
  obtain ⟨first, readState, read, guard⟩ := lift_continue_success body
  obtain ⟨movedFirst, movedReadState, movedRead, movedGuard⟩ := lift_continue_success movedBody
  obtain ⟨rfl, reads⟩ := read_guard_arg_relocated related sameContext prepared read movedRead
  refine ⟨rfl, ?_⟩
  cases kind
  case' functionArity =>
    change continueLift _ _ = _ at guard movedGuard
  case' recordAccessible =>
    change Std.bind (Slice.index_usize _ 2#usize) _ = _ at guard movedGuard
    obtain ⟨scopeArg, scopeFound, guard⟩ := (bind_eq_ok _ _ _).mp guard
    obtain ⟨movedScopeArg, movedScopeFound, movedGuard⟩ := (bind_eq_ok _ _ _).mp movedGuard
    obtain rfl := Result.ok_injective (scopeFound.symm.trans movedScopeFound)
    cases scopeArg
    case' Atom atom =>
      simp only [recordAccessibleGuard] at guard movedGuard
      obtain ⟨atomName, named, guard⟩ := (bind_eq_ok _ _ _).mp guard
      obtain ⟨movedAtomName, movedNamed, movedGuard⟩ := (bind_eq_ok _ _ _).mp movedGuard
      -- `atom_name` reads only the module's atom table, which relocation leaves alone.
      have sameName : readState.atom_name input (.Atom atom) =
          movedReadState.atom_name shiftedInput (.Atom atom) := by
        simp only [FnLift.atom_name, sameCode]
      rw [sameName] at named
      obtain rfl := Result.ok_injective (named.symm.trans movedNamed)
      obtain ⟨external, compared, guard⟩ := (bind_eq_ok _ _ _).mp guard
      obtain ⟨movedExternal, movedCompared, movedGuard⟩ := (bind_eq_ok _ _ _).mp movedGuard
      obtain rfl := Result.ok_injective (compared.symm.trans movedCompared)
      rw [sameContext] at guard
      cases external <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at guard movedGuard <;>
        exact finish_guard_relocated reads sameCode guard movedGuard
    all_goals
      simp only [recordAccessibleGuard, badRecordScope] at guard
      obtain ⟨_, _, guard⟩ := (bind_eq_ok _ _ _).mp guard
      cases Result.ok_injective guard
  case' taggedTuple =>
    obtain ⟨atom, _, tag, test⟩ := lift_continue_success guard
    obtain ⟨movedAtom, _, movedTag, movedTest⟩ := lift_continue_success movedGuard
    obtain ⟨rfl, rfl, rfl⟩ := read_guard_atom_agrees sameContext tag movedTag
    simp only [lift, bind_ok] at test movedTest
    obtain ⟨arity, selected, test⟩ := (bind_eq_ok _ _ _).mp test
    obtain ⟨movedArity, movedSelected, movedTest⟩ := (bind_eq_ok _ _ _).mp movedTest
    obtain rfl := Result.ok_injective (selected.symm.trans movedSelected)
    obtain ⟨count, decoded, test⟩ := (bind_eq_ok _ _ _).mp test
    obtain ⟨movedCount, movedDecoded, movedTest⟩ := (bind_eq_ok _ _ _).mp movedTest
    obtain rfl := Result.ok_injective (decoded.symm.trans movedDecoded)
    exact finish_guard_relocated reads sameCode test movedTest
  case' nativeRecord =>
    obtain ⟨modAtom, _, picked, nameStep⟩ := lift_continue_success guard
    obtain ⟨movedModAtom, _, movedPicked, movedName⟩ := lift_continue_success movedGuard
    obtain ⟨rfl, rfl, rfl⟩ := read_guard_atom_agrees sameContext picked movedPicked
    obtain ⟨nameAtom, _, named, test⟩ := lift_continue_success nameStep
    obtain ⟨movedNameAtom, _, movedNamed, movedTest⟩ := lift_continue_success movedName
    obtain ⟨rfl, rfl, rfl⟩ := read_guard_atom_agrees sameContext named movedNamed
    exact finish_guard_relocated reads sameCode test movedTest
  case' mapFields =>
    obtain ⟨keys, _, loaded, test⟩ := lift_continue_success guard
    obtain ⟨movedKeys, _, movedLoaded, movedTest⟩ := lift_continue_success movedGuard
    obtain ⟨operandsArg, foundKeys, loaded⟩ := (bind_eq_ok _ _ _).mp loaded
    obtain ⟨movedOperandsArg, movedFoundKeys, movedLoaded⟩ := (bind_eq_ok _ _ _).mp movedLoaded
    obtain rfl := Result.ok_injective (foundKeys.symm.trans movedFoundKeys)
    obtain ⟨operands, listed, loaded⟩ := (bind_eq_ok _ _ _).mp loaded
    obtain ⟨movedOperands, movedListed, movedLoaded⟩ := (bind_eq_ok _ _ _).mp movedLoaded
    obtain rfl := Result.ok_injective (listed.symm.trans movedListed)
    obtain ⟨rfl, aligned⟩ := read_list_relocated reads sameContext (prepared _) loaded movedLoaded
    obtain ⟨combined, joined, test⟩ := (bind_eq_ok _ _ _).mp test
    obtain ⟨movedCombined, movedJoined, movedTest⟩ := (bind_eq_ok _ _ _).mp movedTest
    obtain rfl := Result.ok_injective (joined.symm.trans movedJoined)
    exact finish_guard_relocated aligned sameCode test movedTest
  all_goals
    obtain ⟨second, _, read, tested⟩ := lift_continue_success guard
    obtain ⟨movedSecond, _, movedRead, movedTested⟩ := lift_continue_success movedGuard
    obtain ⟨rfl, aligned⟩ := read_guard_arg_relocated reads sameContext prepared read movedRead
    exact finish_guard_relocated aligned sameCode tested movedTested

/-- Preparation, synthetic entry, and the complete production block loop
reduce paired `lift_all` relocation to the executed opcode dispatches. -/
theorem lift_all_relocated {base delta : U32} {input shiftedInput : LiftInput}
    {ready shiftedReady finish shiftedFinish : FnLift}
    (readyPair : RelatedStates base delta ready shiftedReady) (sameModule : input.m = shiftedInput.m)
    (dispatch : DispatchRelocated input shiftedInput base delta)
    (run : FnLift.lift_all ready input = ok (.Ok (), finish))
    (movedRun : FnLift.lift_all shiftedReady shiftedInput = ok (.Ok (), shiftedFinish)) :
    RelatedStates base delta finish shiftedFinish := by
  obtain ⟨_, _, _, _, _, _, _, _, _, start, movedStart, _, _, _, _, paired, entry, shiftedEntry, schedule, shiftedSchedule⟩ :=
    lift_all_schedule_relocated readyPair run movedRun
  have starts := entry_jump_relocated paired sameModule entry shiftedEntry
  have sameStarts := congrArg FnLift.bstart readyPair.fields
  change shiftedReady.bstart = ready.bstart at sameStarts
  have finalIndex : (alloc.vec.Vec.len ready.bstart).val = (alloc.vec.Vec.len shiftedReady.bstart).val := by
    rw [sameStarts]
  exact function_schedule_relocated (start := (start, 0#usize)) (shiftedStart := (movedStart, 0#usize))
    starts rfl finalIndex schedule shiftedSchedule sameModule dispatch

/-- Relocation at the end of emission for the module and context selected
by the production function lookup. -/
def EmissionsRelocated (prog : BeamcCore.Lift.beam.BeamProgram) (ctx : BeamcCore.Lift.ssa.program.ProgCtx)
    (id : ssa.FuncId) (lits movedLits : Slice ssa.LitNode) (base delta : U32) : Prop :=
  ∀ (first second : FnLift) info m mc,
    ctx.funcs.val[id.val]? = some info →
    prog.modules.val[info.module.val]? = some m →
    ctx.mods.val[info.module.val]? = some mc →
    let input := { atoms := alloc.vec.Vec.deref ctx.atoms.names, extra := ctx.extra, m, mc, lits : LiftInput }
    let shiftedInput := { input with lits := movedLits }
    ∀ before movedBefore,
      LiftFunction.Prepared input info before →
      LiftFunction.Prepared shiftedInput info movedBefore →
      FnLift.lift_all before input = ok (.Ok (), first) →
      FnLift.lift_all movedBefore shiftedInput = ok (.Ok (), second) →
      RelatedStates base delta first second

set_option maxHeartbeats 800000 in
/-- The real preparation and synthetic entry discharge every obligation
before the paired dispatcher induction. -/
theorem emissions_relocated_of_dispatch {prog : BeamcCore.Lift.beam.BeamProgram}
    {ctx : BeamcCore.Lift.ssa.program.ProgCtx} {id : ssa.FuncId}
    {lits movedLits : Slice ssa.LitNode} {delta : U32}
    (offset : UScalar.cast .U32 (Slice.len movedLits) - UScalar.cast .U32 (Slice.len lits) = ok delta)
    (dispatcher : ∀ info m mc,
      ctx.funcs.val[id.val]? = some info →
      prog.modules.val[info.module.val]? = some m →
      ctx.mods.val[info.module.val]? = some mc →
      let input := { atoms := alloc.vec.Vec.deref ctx.atoms.names, extra := ctx.extra, m, mc, lits : LiftInput }
      DispatchRelocated input { input with lits := movedLits } (UScalar.cast .U32 (Slice.len lits)) delta) :
    EmissionsRelocated prog ctx id lits movedLits (UScalar.cast .U32 (Slice.len lits)) delta := by
  unfold EmissionsRelocated
  intro first second info m mc foundInfo foundModule foundCtx
  dsimp only
  intro before movedBefore prepared movedPrepared run movedRun
  let input : LiftInput := ⟨alloc.vec.Vec.deref ctx.atoms.names, ctx.extra, m, mc, lits⟩
  let movedInput : LiftInput := { input with lits := movedLits }
  have related := prepared_states_relocated (input := input) (shiftedInput := movedInput)
    rfl offset prepared movedPrepared
  exact lift_all_relocated (input := input) (shiftedInput := movedInput)
    related rfl (dispatcher info m mc foundInfo foundModule foundCtx) run movedRun

/-- The per-function relocation proof can stop at the final emission state.
Function metadata, local literals, edge numbering and loop checks then
follow from the two real `lift_function` runs. -/
theorem lift_function_relocated_of_emission
    {prog : BeamcCore.Lift.beam.BeamProgram} {ctx : BeamcCore.Lift.ssa.program.ProgCtx}
    {lits movedLits : Slice ssa.LitNode} {id : ssa.FuncId}
    {f moved : ssa.SsaFunction} {locals movedLocals : alloc.vec.Vec ssa.LitNode}
    {base delta : U32}
    (source : BeamcCore.Lift.ssa.lift.lift_function prog ctx lits id = ok (.Ok (f, locals)))
    (shifted : BeamcCore.Lift.ssa.lift.lift_function prog ctx movedLits id = ok (.Ok (moved, movedLocals)))
    (emission : EmissionsRelocated prog ctx id lits movedLits base delta) :
    movedLocals = locals ∧ moved = { f with blocks := moved.blocks } ∧
    moved.blocks.val.length = f.blocks.val.length ∧
    ∀ (i : Nat) b, f.blocks.val[i]? = some b →
      ∃ updated, moved.blocks.val[i]? = some updated ∧ RebasedBlock base delta b updated := by
  obtain ⟨info, m, mc, foundInfo, foundModule, foundCtx, sameId, modAtom, funAtom, arity, conv,
    params, rets, ready, emitted, prepared, lifted, compacted, types, added⟩ := LiftFunction.lift_function_emission source
  obtain ⟨movedInfo, shiftedModule, shiftedCtx, movedFoundInfo, movedFoundModule, movedFoundCtx,
    movedId, movedModAtom, movedFunAtom, movedArity, movedConv, movedParams, movedRets,
    movedReady, movedEmitted, movedPrepared, movedLifted, movedCompacted, movedTypes, movedAdded⟩ :=
    LiftFunction.lift_function_emission shifted
  rw [foundInfo] at movedFoundInfo
  obtain rfl := Option.some.inj movedFoundInfo
  rw [foundModule] at movedFoundModule
  obtain rfl := Option.some.inj movedFoundModule
  rw [foundCtx] at movedFoundCtx
  obtain rfl := Option.some.inj movedFoundCtx
  have related := emission emitted movedEmitted info m mc foundInfo foundModule foundCtx
    ready movedReady prepared movedPrepared lifted movedLifted
  have sameLocals : movedLocals = locals := movedAdded.trans ((congrArg FnLift.new_lits related.fields).trans added.symm)
  have sameTypes : moved.val_types = f.val_types := movedTypes.trans ((congrArg FnLift.val_types related.fields).trans types.symm)
  have paramEq := (alloc.vec.Vec.eq_iff _ _).mpr (movedParams.trans params.symm)
  have retEq := (alloc.vec.Vec.eq_iff _ _).mpr (movedRets.trans rets.symm)
  refine ⟨sameLocals, ?_, relocated_compaction related.blockCount related.blocks compacted movedCompacted⟩
  cases f
  cases moved
  simp only [ssa.SsaFunction.mk.injEq] at *
  exact ⟨movedId.trans sameId.symm, movedModAtom.trans modAtom.symm, movedFunAtom.trans funAtom.symm,
    movedArity.trans arity.symm, movedConv.trans conv.symm, paramEq, retEq, True.intro, sameTypes⟩

end BeamcProofs.Sim.BeamToSsa.LiftLiteral
