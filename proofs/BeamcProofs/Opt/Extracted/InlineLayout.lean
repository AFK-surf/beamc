import BeamcProofs.Opt.Extracted.Inline
import BeamcProofs.Opt.Extracted.MergeBlocks

namespace BeamcProofs.Opt.Extracted.InlineLayout

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok vidx_ok)

abbrev Instructions := alloc.vec.Vec ssa.SsaInstr
abbrev Blocks := alloc.vec.Vec ssa.SsaBlock

/-- The production continuation copy keeps the suffix in the original
order. The cursor advances exactly once for each copied instruction. -/
theorem copy_continuation {original initial finished : Instructions} {start : Usize}
    (valid : start.val ≤ original.val.length)
    (copied : opt.inline.inline_site_loop2 original initial start = ok finished) :
    finished.val = initial.val ++ original.val.drop start.val := by
  unfold opt.inline.inline_site_loop2 at copied
  refine loop_partial _
    (fun (tailCode, index) => index.val ≤ original.val.length ∧
      tailCode.val ++ original.val.drop index.val = initial.val ++ original.val.drop start.val)
    (fun tailCode => tailCode.val = initial.val ++ original.val.drop start.val) ?_ _
    ⟨valid, rfl⟩ _ copied
  rintro ⟨tailCode, index⟩ ⟨within, prefixEq⟩
  constructor
  · intro result exit
    simp only [opt.inline.inline_site_loop2.body] at exit
    split at exit
    · simp [bind_eq_ok] at exit
    · rename_i past
      cases Result.ok_injective exit
      have notInside : ¬ index.val < original.val.length := past
      have atEnd : index.val = original.val.length := by omega
      simpa [atEnd] using prefixEq
  · rintro ⟨nextCode, nextIndex⟩ advance
    simp only [opt.inline.inline_site_loop2.body] at advance
    split at advance
    · obtain ⟨line, read, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨lineCopy, cloned, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨appended, pushed, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨following, increment, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      have same := Result.ok_injective (cloned.symm.trans (MergeBlocks.clone_instr line))
      subst lineCopy
      obtain ⟨inside, readOf⟩ := vidx_ok _ _ _ read
      have nextVal := add1_ok _ _ increment
      refine ⟨by omega, ?_⟩
      rw [push_ok _ _ _ pushed, List.append_assoc, nextVal, readOf, List.singleton_append]
      rwa [← List.drop_eq_getElem_cons inside]
    · cases Result.ok_injective advance

/-- At a stable locator, scanning skips precisely the selected call and
holds the rest of the block for the newly appended continuation. -/
theorem located_continuation {p : ssa.SsaProgram} {key : opt.inline.InlineKey}
    {block index nextIndex : Usize} {output : Instructions}
    (located : opt.inline.find_call p key = ok (some (block, index)))
    (next : index + 1#usize = ok nextIndex)
    (copied : ∀ (row : ssa.SsaBlock),
      (p.functions.val[key.caller.val]?).bind (fun f => f.blocks.val[block.val]?) = some row →
      opt.inline.inline_site_loop2 row.instrs (alloc.vec.Vec.new _) nextIndex = ok output) :
    ∃ row dsts args, (p.functions.val[key.caller.val]?).bind (fun f => f.blocks.val[block.val]?) =
      some row ∧ row.instrs.val[index.val]? = some (.CallDirect dsts key.callee args none) ∧
      output.val = row.instrs.val.drop (index.val + 1) := by
  obtain ⟨f, row, dsts, args, functionRow, blockRow, instruction, _⟩ := Inline.find_call_sound located
  have atRow : (p.functions.val[key.caller.val]?).bind (fun f => f.blocks.val[block.val]?) = some row := by
    simp only [functionRow, Option.bind_some, blockRow]
  have atCall := (List.getElem?_eq_some_iff.mp instruction).1
  have nextPos := add1_ok _ _ next
  have bound : nextIndex.val ≤ row.instrs.val.length := by omega
  exact ⟨row, dsts, args, atRow, instruction, by simpa [nextPos] using copy_continuation bound (copied row atRow)⟩

/-- Successful production inlining always starts at a call resolved by
the real stable-key scan. Its current caller can have been changed by
previous inlinings. -/
theorem source_of_success {p updated : ssa.SsaProgram} {facts updatedFacts : opt.facts.Facts}
    {key : opt.inline.InlineKey}
    (run : opt.inline.inline_site p facts key = ok (true, updated, updatedFacts)) :
    ∃ (block index : Usize) (caller : ssa.SsaFunction) (row : ssa.SsaBlock)
        (dsts args : alloc.vec.Vec ssa.ValId),
      opt.inline.find_call p key = ok (some (block, index)) ∧
      p.functions.val[key.caller.val]? = some caller ∧ caller.blocks.val[block.val]? = some row ∧
      row.instrs.val[index.val]? = some (.CallDirect dsts key.callee args none) ∧
      dsts.val.head? = some key.dst0 := by
  unfold opt.inline.inline_site at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨found, located, run⟩ := (bind_eq_ok _ _ _).mp run
  cases found with
  | none =>
    have conflict := congrArg Prod.fst (Result.ok_injective run)
    cases conflict
  | some site =>
    obtain ⟨block, index⟩ := site
    obtain ⟨caller, row, dsts, args, fn, atBlock, call, first⟩ := Inline.find_call_sound located
    exact ⟨block, index, caller, row, dsts, args, located, fn, atBlock, call, first⟩

private theorem accessed_row {α : Type} {v : alloc.vec.Vec α} {index : Usize} {value : α}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v index = ok value) :
    v.val[index.val]? = some value := by
  obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ read
  exact List.getElem?_eq_getElem inside

def copyTerm (continuation : U32) : ssa.SsaTerm → ssa.SsaTerm
  | .Return values => .Jump continuation values
  | term => term

/-- The production block copy is recorded before its tail-call pass. Every
emitted instruction and the final edge come from the old row through the
actual generated value and block remapping functions. -/
structure CopiedBlock (callee : Blocks) (values : alloc.vec.Vec ssa.ValId)
    (blockMap : alloc.vec.Vec U32) (entryHasPreds : Bool) (continuation base : U32)
    (index : Usize) (emitted : ssa.SsaBlock) where
  original : ssa.SsaBlock
  read : callee.val[index.val]? = some original
  headerParams : alloc.vec.Vec ssa.ValId
  selectedParams : headerParams =
    if index = 0#usize ∧ entryHasPreds = false then alloc.vec.Vec.new _ else original.params
  params : opt.inline.inline_site_loop4_loop0 values headerParams 0#usize = ok emitted.params
  checkedCount : Usize
  checked : original.instrs.len + 1#usize = ok checkedCount
  copied : opt.inline.inline_site_loop4_loop1 values blockMap original.instrs
    (alloc.vec.Vec.with_capacity _ checkedCount)
    (if index = 0#usize then !entryHasPreds else false) 0#usize = ok emitted.instrs
  rewritten : ssa.SsaTerm
  remapped : ssa.SsaTerm
  uses : opt.ir.term_subst_uses original.term values.deref = ok rewritten
  edges : opt.ir.term_remap_blocks rewritten blockMap.deref = ok remapped
  term : emitted.term = copyTerm continuation remapped
  id : base + UScalar.cast .U32 index = ok emitted.id

/-- Stored callee returns skip the extra source frame in the new control
flow. The arguments are precisely the result of production renaming. -/
theorem CopiedBlock.return_jump {callee : Blocks} {values : alloc.vec.Vec ssa.ValId}
    {blockMap : alloc.vec.Vec U32} {preds : Bool} {continuation base : U32}
    {index : Usize} {emitted : ssa.SsaBlock}
    (block : CopiedBlock callee values blockMap preds continuation base index emitted)
    {returns : alloc.vec.Vec ssa.ValId} (ret : block.original.term = .Return returns) :
    ∃ renamed, opt.ir.term_subst_uses (.Return returns) values.deref = ok (.Return renamed) ∧
      emitted.term = .Jump continuation renamed := by
  have names := block.uses
  rw [ret, opt.ir.term_subst_uses] at names
  obtain ⟨⟨_, _⟩, _, names⟩ := (bind_eq_ok _ _ _).mp names
  obtain ⟨_, _, names⟩ := (bind_eq_ok _ _ _).mp names
  have shape := Result.ok_injective names
  have blocks := block.edges
  rw [← shape] at blocks
  have same := Result.ok_injective blocks
  have uses := block.uses
  rw [ret, ← shape] at uses
  exact ⟨_, uses, by rw [block.term, ← same]; rfl⟩

set_option maxHeartbeats 850000 in
theorem copied_block_step {callee before after : Blocks} {values : alloc.vec.Vec ssa.ValId}
    {blockMap : alloc.vec.Vec U32} {entryHasPreds : Bool} {continuation base : U32}
    {q next : Usize}
    (run : opt.inline.inline_site_loop4.body callee values entryHasPreds continuation base
      blockMap before q = ok (cont (after, next))) :
    ∃ emitted, Nonempty (CopiedBlock callee values blockMap entryHasPreds continuation base q emitted) ∧
      after.val = before.val ++ [emitted] ∧ next.val = q.val + 1 := by
  simp only [opt.inline.inline_site_loop4.body] at run
  split at run
  · obtain ⟨row, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨readRow, rawParams⟩, selected, run⟩ := (bind_eq_ok _ _ _).mp run
    have choice : readRow = row ∧ rawParams =
        if q = 0#usize ∧ entryHasPreds = false then alloc.vec.Vec.new _ else row.params := by
      by_cases atEntry : q = 0#usize <;> cases entryHasPreds <;>
        simp [atEntry, MergeBlocks.clone_vals, bind_ok] at selected ⊢ <;> exact ⟨selected.1.symm, selected.2.symm⟩
    obtain ⟨rowEq, pending⟩ := choice
    subst readRow
    change Std.bind (opt.inline.inline_site_loop4_loop0 values rawParams 0#usize) _ = _ at run
    obtain ⟨params, renamed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨n, capacity, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨skip, selectSkip, run⟩ := (bind_eq_ok _ _ _).mp run
    have skipEq : skip = (if q = 0#usize then !entryHasPreds else false) := by
      by_cases isEntry : q = 0#usize <;> cases entryHasPreds <;>
        simpa [isEntry] using selectSkip.symm
    subst skip
    obtain ⟨instrs, code, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨termCopy, termCopied, run⟩ := (bind_eq_ok _ _ _).mp run
    have termEq := Result.ok_injective ((MergeBlocks.clone_term row.term).symm.trans termCopied)
    subst termCopy
    obtain ⟨termUses, uses, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨termBlocks, edges, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨term, redirected, run⟩ := (bind_eq_ok _ _ _).mp run
    have edgeEq : term = copyTerm continuation termBlocks := by
      cases termBlocks <;> exact (Result.ok_injective redirected).symm
    obtain ⟨offset, cast, run⟩ := (bind_eq_ok _ _ _).mp run
    have offsetEq : offset = UScalar.cast .U32 q :=
      (Result.ok_injective (by simpa only [lift] using cast)).symm
    subst offset
    obtain ⟨id, number, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, increment, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    exact ⟨⟨id, params, instrs, term⟩, ⟨⟨row, accessed_row read, rawParams, pending,
      renamed, n, capacity, code, termUses, termBlocks, uses, edges, edgeEq, number⟩⟩,
      push_ok _ _ _ pushed, add1_ok _ _ increment⟩
  · cases Result.ok_injective run

/-- The callee copy appends one block for each original block and leaves
the split caller and its newly appended continuation in place. -/
inductive CopyHistory (callee initial : Blocks) (values : alloc.vec.Vec ssa.ValId)
    (blockMap : alloc.vec.Vec U32) (entryHasPreds : Bool) (continuation base : U32) :
    Usize → Blocks → Prop where
  | initial : CopyHistory callee initial values blockMap entryHasPreds continuation base 0#usize initial
  | next {before after q q' row} :
      CopyHistory callee initial values blockMap entryHasPreds continuation base q before →
      CopiedBlock callee values blockMap entryHasPreds continuation base q row →
      after.val = before.val ++ [row] → q'.val = q.val + 1 →
      CopyHistory callee initial values blockMap entryHasPreds continuation base q' after

theorem copy_history {callee initial final : Blocks} {values : alloc.vec.Vec ssa.ValId}
    {blockMap : alloc.vec.Vec U32} {entryHasPreds : Bool} {continuation base : U32}
    (run : opt.inline.inline_site_loop4 callee values entryHasPreds initial continuation
      base blockMap 0#usize = ok final) :
    CopyHistory callee initial values blockMap entryHasPreds continuation base callee.len final := by
  unfold opt.inline.inline_site_loop4 at run
  refine loop_partial _
    (fun (rows, q) => q ≤ callee.len ∧
      CopyHistory callee initial values blockMap entryHasPreds continuation base q rows)
    (fun rows => CopyHistory callee initial values blockMap entryHasPreds continuation base callee.len rows)
    ?_ _ ⟨by scalar_tac, .initial⟩ _ run
  rintro ⟨rows, q⟩ ⟨bound, history⟩
  constructor
  · intro stopped exit
    simp only [opt.inline.inline_site_loop4.body] at exit
    split at exit
    · simp [bind_eq_ok] at exit
    · rename_i past
      have endIndex : q = callee.len := le_antisymm bound (le_of_not_gt past)
      cases Result.ok_injective exit
      simpa only [endIndex] using history
  · rintro ⟨updated, q'⟩ advance
    obtain ⟨row, ⟨copied⟩, appended, increment⟩ := copied_block_step advance
    have inside := (List.getElem?_eq_some_iff.mp copied.read).1
    exact ⟨by scalar_tac, history.next copied appended increment⟩

theorem CopyHistory.layout {callee initial final : Blocks} {values : alloc.vec.Vec ssa.ValId}
    {blockMap : alloc.vec.Vec U32} {entryHasPreds : Bool} {continuation base : U32} {index : Usize}
    (history : CopyHistory callee initial values blockMap entryHasPreds continuation base index final) :
    final.val.length = initial.val.length + index.val ∧
    (∀ k < initial.val.length, final.val[k]? = initial.val[k]?) ∧
    (∀ k : Usize, k.val < index.val →
      ∃ row, final.val[initial.val.length + k.val]? = some row ∧
        Nonempty (CopiedBlock callee values blockMap entryHasPreds continuation base k row)) := by
  induction history with
  | initial =>
    exact ⟨by simp, fun _ _ => rfl, fun k h => (Nat.not_lt_zero k.val h).elim⟩
  | @next before after previous following installed past copied append advance ih =>
    obtain ⟨count, prefixRows, previousRows⟩ := ih
    constructor
    · rw [append, List.length_append, count, advance]
      rfl
    constructor
    · intro k inside
      rw [append, List.getElem?_append_left (by omega)]
      exact prefixRows k inside
    · intro k inside
      by_cases old : k.val < previous.val
      · obtain ⟨row, atRow, evidence⟩ := previousRows k old
        rw [append, List.getElem?_append_left (by omega)]
        exact ⟨row, atRow, evidence⟩
      · have indexEq : k = previous := UScalar.eq_of_val_eq (by omega)
        subst k
        rw [append, ← count, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        exact ⟨installed, rfl, ⟨copied⟩⟩

end BeamcProofs.Opt.Extracted.InlineLayout
