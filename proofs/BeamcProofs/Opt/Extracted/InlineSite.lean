import BeamcProofs.Opt.Extracted.InlineValues

namespace BeamcProofs.Opt.Extracted.InlineSite

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open InlineLayout InlineValues

/-- The common suffix of the four generated inlining branches. Different
branches supply the already-validated parameter map and jump arguments. -/
private def splice (program : ssa.SsaProgram) (functions : Functions) (facts : opt.facts.Facts) (caller block index : Usize)
    (callee : ssa.SsaFunction) (vmap : Values) (entryHasPreds : Bool)
    (destinations jumpArgs : Values) : Result (Bool × ssa.SsaProgram × opt.facts.Facts) := do
  let (f, writeFn) ← alloc.vec.Vec.index_mut
    (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) functions caller
  let continuation ← lift (UScalar.cast .U32 f.blocks.len)
  let base ← continuation + 1#u32
  let (row, writeRow) ← alloc.vec.Vec.index_mut
    (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) f.blocks block
  let (head, empty) := core.mem.replace row.instrs (alloc.vec.Vec.new ssa.SsaInstr)
  let next ← index + 1#usize
  let rows := writeRow {row with instrs := empty}
  let tail ← opt.inline.inline_site_loop2 head (alloc.vec.Vec.new _) next
  let headCode ← alloc.vec.Vec.resize ssa.SsaInstr.Insts.CoreCloneClone head index .RecvRemove
  let (row', writeRow') ← alloc.vec.Vec.index_mut
    (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) rows block
  let (oldTerm, jump) := core.mem.replace row'.term (ssa.SsaTerm.Jump base jumpArgs)
  let rows' := writeRow' {row' with term := jump}
  let (row'', writeRow'') ← alloc.vec.Vec.index_mut
    (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) rows' block
  let installed := writeRow'' {row'' with instrs := headCode}
  let withContinuation ← alloc.vec.Vec.push installed ⟨continuation, destinations, tail, oldTerm⟩
  let bmap ← opt.inline.inline_site_loop3 callee.blocks base
    (alloc.vec.Vec.with_capacity _ callee.blocks.len) 0#usize
  let withCallee ← opt.inline.inline_site_loop4 callee.blocks vmap entryHasPreds
    withContinuation continuation base bmap 0#usize
  let beforeTails := writeFn {f with blocks := withCallee}
  let (afterTails, updatedFacts) ← opt.inline.inline_site_loop5 beforeTails facts caller callee.blocks continuation base 0#usize
  ok (true, {program with functions := afterTails}, updatedFacts)

structure Splice (functions : Functions) (facts : opt.facts.Facts) (caller block index : Usize)
    (callee : ssa.SsaFunction) (map : Values) (entryHasPreds : Bool) (dests jumpArgs : Values)
    (finished : Functions) (updatedFacts : opt.facts.Facts) where
  originalFn : ssa.SsaFunction
  original : ssa.SsaBlock
  callerAt : functions.val[caller.val]? = some originalFn
  originalAt : originalFn.blocks.val[block.val]? = some original
  continuation : U32
  base : U32
  continuationId : continuation = UScalar.cast .U32 originalFn.blocks.len
  baseId : continuation + 1#u32 = ok base
  headCode : Instructions
  rest : Instructions
  callerCode : headCode.val = original.instrs.val.take index.val
  continuationCode : rest.val = original.instrs.val.drop (index.val + 1)
  oldWithContinuation : Blocks
  split : oldWithContinuation.val =
    (originalFn.blocks.val.set block.val {original with instrs := headCode, term := .Jump base jumpArgs}) ++
      [⟨continuation, dests, rest, original.term⟩]
  blockMap : alloc.vec.Vec U32
  blockNumbers : opt.inline.inline_site_loop3 callee.blocks base
    (alloc.vec.Vec.with_capacity _ callee.blocks.len) 0#usize = ok blockMap
  withCallee : Blocks
  copies : CopyHistory callee.blocks oldWithContinuation map blockMap entryHasPreds
    continuation base callee.blocks.len withCallee
  finishedTails : opt.inline.inline_site_loop5 (functions.set caller {originalFn with blocks := withCallee})
    facts caller callee.blocks continuation base 0#usize = ok (finished, updatedFacts)

private theorem splice_layout {program result : ssa.SsaProgram} {functions : Functions} {facts updated : opt.facts.Facts}
    {caller block index : Usize} {callee : ssa.SsaFunction} {map dests jumpArgs : Values}
    {entryHasPreds : Bool}
    (within : ∀ f row, functions.val[caller.val]? = some f → f.blocks.val[block.val]? = some row →
      index.val < row.instrs.val.length)
    (run : splice program functions facts caller block index callee map entryHasPreds dests jumpArgs =
      ok (true, result, updated)) :
    Nonempty (Splice functions facts caller block index callee map entryHasPreds dests jumpArgs result.functions updated) ∧
      result = { program with functions := result.functions } := by
  unfold splice at run
  obtain ⟨⟨f, writeFn⟩, fn, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨contId, contCast, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨base, baseId, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨row, writeRow⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨fnIdx, callerEq, rfl⟩ := vidx_mut_ok _ _ _ _ fn
  obtain ⟨rowIdx, readEq, rfl⟩ := vidx_mut_ok _ _ _ _ read
  have atCaller := (List.getElem?_eq_getElem fnIdx).trans (congrArg some callerEq.symm)
  have atRow := (List.getElem?_eq_getElem rowIdx).trans (congrArg some readEq.symm)
  let blank : ssa.SsaBlock := {row with instrs := alloc.vec.Vec.new _}
  let rows := f.blocks.set block blank
  change (do
    let next ← index + 1#usize
    let tail ← opt.inline.inline_site_loop2 row.instrs (alloc.vec.Vec.new _) next
    let headCode ← alloc.vec.Vec.resize ssa.SsaInstr.Insts.CoreCloneClone row.instrs index .RecvRemove
    let (row', writeRow') ← alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) rows block
    let rows' := writeRow' {row' with term := .Jump base jumpArgs}
    let (row'', writeRow'') ← alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) rows' block
    let installed := writeRow'' {row'' with instrs := headCode}
    let withContinuation ← alloc.vec.Vec.push installed ⟨contId, dests, tail, row'.term⟩
    let bmap ← opt.inline.inline_site_loop3 callee.blocks base
      (alloc.vec.Vec.with_capacity _ callee.blocks.len) 0#usize
    let withCallee ← opt.inline.inline_site_loop4 callee.blocks map entryHasPreds
      withContinuation contId base bmap 0#usize
    let (afterTails, updatedFacts) ← opt.inline.inline_site_loop5
      (functions.set caller {f with blocks := withCallee}) facts caller callee.blocks contId base 0#usize
    ok (true, { program with functions := afterTails }, updatedFacts)) = _ at run
  obtain ⟨next, incremented, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨tail, copiedTail, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨head, resized, run⟩ := (bind_eq_ok _ _ _).mp run
  have indexOk := within f row atCaller atRow
  have nextPos := add1_ok _ _ incremented
  have copied : tail.val = row.instrs.val.drop (index.val + 1) := by
    simpa [nextPos] using copy_continuation (by omega) copiedTail
  have resizedSpec := alloc.vec.Vec.resize_spec ssa.SsaInstr.Insts.CoreCloneClone
    row.instrs index .RecvRemove (by rfl)
  rw [resized] at resizedSpec
  have prefixCode : head.val = row.instrs.val.take index.val := by
    simpa [List.resize, Nat.sub_eq_zero_of_le (Nat.le_of_lt indexOk)] using
      (WP.spec_ok head).mp resizedSpec
  obtain ⟨⟨row', write⟩, second, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, position, rfl⟩ := vidx_mut_ok _ _ _ _ second
  have atBlank : rows.val[block.val]? = some blank := by
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self rowIdx]
  have secondRow := Option.some.inj (((List.getElem?_eq_getElem inside).trans
    (congrArg some position.symm)).symm.trans atBlank)
  rw [secondRow] at run
  obtain ⟨⟨row'', write⟩, third, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, position, rfl⟩ := vidx_mut_ok _ _ _ _ third
  have atChanged :
      (rows.set block {blank with term := .Jump base jumpArgs}).val[block.val]? =
        some {blank with term := .Jump base jumpArgs} := by
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self]
    simpa [alloc.vec.Vec.set_val_eq, rows] using rowIdx
  have thirdRow := Option.some.inj (((List.getElem?_eq_getElem inside).trans
    (congrArg some position.symm)).symm.trans atChanged)
  rw [thirdRow] at run
  obtain ⟨withContinuation, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨blockMap, numbers, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨withCallee, emission, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨revised, finalFacts⟩, tails, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  refine ⟨⟨f, row, atCaller, atRow, contId, base,
    (Result.ok_injective (by simpa only [lift] using contCast)).symm,
    baseId, head, tail, prefixCode, copied, withContinuation, ?_, blockMap, numbers,
    withCallee, copy_history emission, tails⟩, rfl⟩
  rw [push_ok _ _ _ pushed]
  simp [rows, blank, alloc.vec.Vec.set_val_eq, List.set_set]

private theorem read_index {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (run : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ run
  exact List.getElem?_eq_getElem inside

inductive EntryWiring (callee : Blocks) (args fresh : Values) : Bool → Values → Values → Prop where
  | loopEntry : EntryWiring callee args fresh true fresh args
  | direct {entry : ssa.SsaBlock} {rewritten : Values} :
      callee.val[0]? = some entry →
      AliasHistory args entry.params fresh entry.params.len rewritten →
      EntryWiring callee args fresh false rewritten (alloc.vec.Vec.new _)

/-- The branch after a production call match allocates fresh values and
selects one of the two entry bindings before the common splice. -/
private def selected (program : ssa.SsaProgram) (facts : opt.facts.Facts)
    (caller calleeIndex block index : Usize) (callee : ssa.SsaFunction)
    (dsts args : Values) : Result (Bool × ssa.SsaProgram × opt.facts.Facts) := do
  let dstsCopy ← alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone dsts
  let argsCopy ← alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone args
  let (functions, facts', map) ← opt.inline.inline_site_loop0 program.functions facts caller calleeIndex
    callee.val_types (alloc.vec.Vec.with_capacity _ callee.val_types.len) 0#usize
  let entryHasPreds ← opt.inline.inline_site_loop1 callee.blocks false 0#usize
  let jumpArgs ← alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone argsCopy
  if entryHasPreds then
    splice program functions facts' caller block index callee map entryHasPreds dstsCopy jumpArgs
  else
    let entry ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) callee.blocks 0#usize
    let aliases ← opt.inline.inline_site_loop6 argsCopy map entry.params 0#usize
    splice program functions facts' caller block index callee aliases entryHasPreds dstsCopy (alloc.vec.Vec.new _)

structure Selected (program output : ssa.SsaProgram) (inputFacts outputFacts : opt.facts.Facts)
    (caller calleeIndex block index : Usize) (callee : ssa.SsaFunction) (dsts args : Values) where
  allocated : Functions
  allocatedFacts : opt.facts.Facts
  fresh : Values
  entryHasPreds : Bool
  map : Values
  jumpArgs : Values
  allocation : Allocations program.functions caller calleeIndex callee.val_types callee.val_types.len
    allocated allocatedFacts fresh
  predecessors : opt.inline.inline_site_loop1 callee.blocks false 0#usize = ok entryHasPreds
  wiring : EntryWiring callee.blocks args fresh entryHasPreds map jumpArgs
  result : Splice allocated allocatedFacts caller block index callee map entryHasPreds dsts jumpArgs
    output.functions outputFacts
  /-- Inlining rewrites only the function vector. -/
  metadata : output = { program with functions := output.functions }

private theorem selected_layout {program output : ssa.SsaProgram} {facts outputFacts : opt.facts.Facts}
    {caller calleeIndex block index : Usize} {callee : ssa.SsaFunction} {dsts args : Values}
    {beforeCaller : ssa.SsaFunction} {beforeRow : ssa.SsaBlock}
    (callerRow : program.functions.val[caller.val]? = some beforeCaller)
    (sourceRow : beforeCaller.blocks.val[block.val]? = some beforeRow)
    (inside : index.val < beforeRow.instrs.val.length)
    (run : selected program facts caller calleeIndex block index callee dsts args = ok (true, output, outputFacts)) :
    Nonempty (Selected program output facts outputFacts caller calleeIndex block index callee dsts args) := by
  unfold selected at run
  simp only [MergeBlocks.clone_vals, bind_ok] at run
  obtain ⟨⟨allocated, allocatedFacts, fresh⟩, allocation, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨entryHasPreds, preds, run⟩ := (bind_eq_ok _ _ _).mp run
  have history := allocation_history allocation
  have bound (f row) (atFn : allocated.val[caller.val]? = some f)
      (atRow : f.blocks.val[block.val]? = some row) : index.val < row.instrs.val.length := by
    have mapped := congrArg (fun fs : List Blocks => fs[caller.val]?) history.blocks.1
    have equal : f.blocks = beforeCaller.blocks := by
      simpa only [List.getElem?_map, atFn, callerRow, Option.map_some, Option.some.injEq] using mapped
    rw [equal, sourceRow] at atRow
    cases Option.some.inj atRow
    exact inside
  have finish {map jumpArgs : Values} {entry : Bool}
      (choice : EntryWiring callee.blocks args fresh entry map jumpArgs)
      (pred : opt.inline.inline_site_loop1 callee.blocks false 0#usize = ok entry)
      (run : splice program allocated allocatedFacts caller block index callee map entry dsts jumpArgs =
        ok (true, output, outputFacts)) :
      Nonempty (Selected program output facts outputFacts caller calleeIndex block index callee dsts args) := by
    obtain ⟨⟨layout⟩, metadata⟩ := splice_layout bound run
    exact ⟨⟨allocated, allocatedFacts, fresh, entry, map, jumpArgs, history, pred, choice, layout, metadata⟩⟩
  cases entryHasPreds
  · simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨entry, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨map, aliased, run⟩ := (bind_eq_ok _ _ _).mp run
    exact finish (.direct (read_index read) (alias_history aliased)) preds run
  · exact finish .loopEntry preds run

/-- Link the successful production entry to its validated caller and its
actual sequence of fresh allocation, entry binding, copying and tail-call
repair. -/
structure Production (input output : ssa.SsaProgram) (facts updatedFacts : opt.facts.Facts)
    (key : opt.inline.InlineKey) where
  block : Usize
  index : Usize
  caller : ssa.SsaFunction
  source : ssa.SsaBlock
  callee : ssa.SsaFunction
  dsts : Values
  args : Values
  located : opt.inline.find_call input key = ok (some (block, index))
  callerRow : input.functions.val[key.caller.val]? = some caller
  calleeRow : input.functions.val[key.callee.val]? = some callee
  sourceRow : caller.blocks.val[block.val]? = some source
  call : source.instrs.val[index.val]? = some (.CallDirect dsts key.callee args none)
  first : dsts.val.head? = some key.dst0
  sameCaller : caller.mod_atom = callee.mod_atom ∨ opt.inline.loads_nif callee input.atom_table.deref = ok false
  steps : Selected input output facts updatedFacts (UScalar.cast .Usize key.caller)
    (UScalar.cast .Usize key.callee) block index callee dsts args

private theorem loop7_shared : @opt.inline.inline_site_loop7 = @opt.inline.inline_site_loop2 := rfl
private theorem loop8_shared : @opt.inline.inline_site_loop8 = @opt.inline.inline_site_loop3 := rfl
private theorem loop9_shared : @opt.inline.inline_site_loop9 = @opt.inline.inline_site_loop4 := rfl
private theorem loop10_shared : @opt.inline.inline_site_loop10 = @opt.inline.inline_site_loop5 := rfl
private theorem loop11_shared : @opt.inline.inline_site_loop11 = @opt.inline.inline_site_loop0 := rfl
private theorem loop12_shared : @opt.inline.inline_site_loop12 = @opt.inline.inline_site_loop1 := rfl
private theorem loop13_shared : @opt.inline.inline_site_loop13 = @opt.inline.inline_site_loop2 := rfl
private theorem loop14_shared : @opt.inline.inline_site_loop14 = @opt.inline.inline_site_loop3 := rfl
private theorem loop15_shared : @opt.inline.inline_site_loop15 = @opt.inline.inline_site_loop4 := rfl
private theorem loop16_shared : @opt.inline.inline_site_loop16 = @opt.inline.inline_site_loop5 := rfl
private theorem loop17_shared : @opt.inline.inline_site_loop17 = @opt.inline.inline_site_loop6 := rfl
private theorem loop18_shared : @opt.inline.inline_site_loop18 = @opt.inline.inline_site_loop2 := rfl
private theorem loop19_shared : @opt.inline.inline_site_loop19 = @opt.inline.inline_site_loop3 := rfl
private theorem loop20_shared : @opt.inline.inline_site_loop20 = @opt.inline.inline_site_loop4 := rfl
private theorem loop21_shared : @opt.inline.inline_site_loop21 = @opt.inline.inline_site_loop5 := rfl

set_option maxHeartbeats 2500000 in
theorem production {input output : ssa.SsaProgram} {facts updatedFacts : opt.facts.Facts}
    {key : opt.inline.InlineKey}
    (run : opt.inline.inline_site input facts key = ok (true, output, updatedFacts)) :
    Nonempty (Production input output facts updatedFacts key) := by
  obtain ⟨block, index, caller, source, dsts, args, located, callerRow, sourceRow, call, first⟩ :=
    source_of_success run
  have callerPos : (UScalar.cast .Usize key.caller).val = key.caller.val :=
    BeamcProofs.Ssa.cast_usize _
  have calleePos : (UScalar.cast .Usize key.callee).val = key.callee.val :=
    BeamcProofs.Ssa.cast_usize _
  have inside := (List.getElem?_eq_some_iff.mp call).1
  simp only [opt.inline.inline_site, lift, bind_ok, located] at run
  obtain ⟨actualCaller, readCaller, run⟩ := (bind_eq_ok _ _ _).mp run
  have found := read_index readCaller
  rw [callerPos, callerRow] at found
  have same := Option.some.inj found
  subst actualCaller
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨callee, readCallee, run⟩ := (bind_eq_ok _ _ _).mp run
  have calleeRow := read_index readCallee
  rw [calleePos] at calleeRow
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  have finish (sameMod : caller.mod_atom = callee.mod_atom ∨
        opt.inline.loads_nif callee input.atom_table.deref = ok false)
      (run : selected input facts (UScalar.cast .Usize key.caller) (UScalar.cast .Usize key.callee)
        block index callee dsts args = ok (true, output, updatedFacts)) :
      Nonempty (Production input output facts updatedFacts key) := by
    have selectedCaller : input.functions.val[(UScalar.cast .Usize key.caller).val]? = some caller := by
      rwa [callerPos]
    obtain ⟨stages⟩ := selected_layout selectedCaller sourceRow inside run
    exact ⟨⟨block, index, caller, source, callee, dsts, args,
      located, callerRow, calleeRow, sourceRow, call, first, sameMod, stages⟩⟩
  split at run
  · cases congrArg Prod.fst (Result.ok_injective run)
  · split at run
    · obtain ⟨loads, guarded, run⟩ := (bind_eq_ok _ _ _).mp run
      cases loads
      · simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨copied, clone, run⟩ := (bind_eq_ok _ _ _).mp run
        have same := Result.ok_injective ((MergeBlocks.clone_function callee).symm.trans clone)
        subst copied
        obtain ⟨row, read, run⟩ := (bind_eq_ok _ _ _).mp run
        have same := Option.some.inj (sourceRow.symm.trans (read_index read))
        subst row
        obtain ⟨instr, read, run⟩ := (bind_eq_ok _ _ _).mp run
        have same := Option.some.inj (call.symm.trans (read_index read))
        subst instr
        apply finish (.inr guarded)
        simpa only [selected, splice, lift, bind_ok, loop7_shared, loop8_shared,
          loop9_shared, loop10_shared] using run
      · cases congrArg Prod.fst (Result.ok_injective run)
    · rename_i sameModule
      obtain ⟨copied, clone, run⟩ := (bind_eq_ok _ _ _).mp run
      have same := Result.ok_injective ((MergeBlocks.clone_function callee).symm.trans clone)
      subst copied
      obtain ⟨row, read, run⟩ := (bind_eq_ok _ _ _).mp run
      have same := Option.some.inj (sourceRow.symm.trans (read_index read))
      subst row
      obtain ⟨instr, read, run⟩ := (bind_eq_ok _ _ _).mp run
      have same := Option.some.inj (call.symm.trans (read_index read))
      subst instr
      apply finish (.inl (UScalar.eq_of_val_eq (by simpa using sameModule)))
      simpa only [selected, splice, lift, bind_ok, loop11_shared, loop12_shared, loop13_shared,
        loop14_shared, loop15_shared, loop16_shared, loop17_shared, loop18_shared, loop19_shared,
        loop20_shared, loop21_shared] using run

end BeamcProofs.Opt.Extracted.InlineSite
