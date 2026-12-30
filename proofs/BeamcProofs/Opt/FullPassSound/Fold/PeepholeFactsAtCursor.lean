import BeamcProofs.Opt.FullPassSound.Fold.PeepholeAliasScan
import BeamcProofs.Opt.FullPassSound.Fold.FactUpdates
import BeamcProofs.Opt.FactsCheck.Base

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize)

theorem PeepholeRowEntry.value_facts_extend {input output fi initial final}
    {run : PeepholeExecution input output fi initial final}
    {row : U32} {block : ssa.SsaBlock} {start cursor : PeepholeRowState}
    (entry : PeepholeRowEntry run row start)
    (visited : PeepholeRow input.literals.deref fi block.instrs 0#usize start column cursor) :
    PeepholeFactRowsExtend initial cursor.facts := by
  obtain ⟨_, _, _, _, _, _, _, _, _, started, preceding, _, _⟩ := entry
  rw [started] at visited
  exact PeepholeFactRowsExtend.trans preceding.value_facts_extend visited.instruction_frame.valueFacts

/-- The scan appends facts for allocated slots. A read within the
initial fact row still obtains the original claim for that slot. -/
theorem PeepholeFactRowsExtend.original_read {initial current : opt.facts.Facts} {fi : Usize}
    (extension : PeepholeFactRowsExtend initial current)
    {table : alloc.vec.Vec witness.ValFact} (stored : initial.vals.val[fi.val]? = some table)
    {id : ssa.ValId} (inside : id.val < table.val.length) {fact : witness.ValFact}
    (read : opt.facts.Facts.val current fi id = ok fact) :
    table.val[id.val]? = some fact := by
  obtain ⟨updated, atTable, carried⟩ := extension stored
  unfold opt.facts.Facts.val at read
  rw [bind_eq_ok] at read
  obtain ⟨row, indexed, lookup⟩ := read
  cases Option.some.inj ((vector_index.mp indexed).symm.trans atTable)
  rw [FactsCheckProofs.get_eq, FactsCheckProofs.deref_val, FactsCheckProofs.getP,
    List.getD_eq_getElem?_getD, List.prefix_iff_getElem?.mp carried id.val inside] at lookup
  have same : table.val[id.val] = fact := Result.ok_injective lookup
  rw [List.getElem?_eq_getElem inside, same]

/-- The type arena and the selected value-fact row grow in lockstep.
An allocation consequently puts its fact at the ID it returns. -/
theorem PeepholeRowEntry.matched_fact_width {input output fi initial final}
    {run : PeepholeExecution input output fi initial final}
    {row : U32} {block : ssa.SsaBlock} {start cursor : PeepholeRowState} {column : Nat}
    (entry : PeepholeRowEntry run row start)
    (visited : PeepholeRow input.literals.deref fi block.instrs 0#usize start column cursor)
    (initialWidth : PeepholeFactRowMatches run.original initial fi) :
    PeepholeFactRowMatches cursor.fn cursor.facts fi := by
  obtain ⟨_, _, _, _, _, _, _, _, _, started, preceding, _, _⟩ := entry
  rw [started] at visited
  exact visited.instruction_frame.matchedWidth (preceding.matched_fact_width initialWidth)

/-- Facts attached to IDs that already exist at the cursor survive all
later instructions and rows of the same production invocation. -/
theorem PeepholeRowEntry.value_facts_to_final {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {row : U32}
    {start cursor : PeepholeRowState} {sourceBlock : ssa.SsaBlock} {column : Nat}
    (entry : PeepholeRowEntry run row start)
    (atRow : run.original.blocks.val[row.val]? = some sourceBlock)
    (reached : PeepholeRow input.literals.deref fi sourceBlock.instrs 0#usize start column cursor)
    (inside : column ≤ sourceBlock.instrs.val.length) :
    PeepholeFactRowsExtend cursor.facts final := by
  obtain ⟨index, next, before, after, origins, block, atRpo, _, originalAt, stateAt,
    earlier, changed, later⟩ := entry
  cases Option.some.inj (atRow.symm.trans originalAt)
  have unique := Gvn.production_block_rpo_nodup (Gvn.production_cfg_rpo run.built)
  have originalRow : before.fn.blocks.val[(UScalar.cast .Usize row).val]? = some sourceBlock := by
    rw [cast_usize, earlier.unvisited_row]
    · exact atRow
    · intro position _ past found
      have equal := unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp atRpo).1
        (atRpo.trans found.symm)
      omega
  have following : PeepholeFactRowsExtend after.facts final := later.value_facts_extend
  cases changed with
  | @change old restored processed term found sweep _ _ =>
    cases Option.some.inj (originalRow.symm.trans found)
    cases stateAt
    have capacity : sourceBlock.instrs.val.length ≤ Usize.max := sourceBlock.instrs.slice.property
    let position : Usize := UScalar.ofNatCore column (by scalar_tac)
    have atPosition : position.val = column := UScalar.ofNatCore_val_eq ..
    obtain ⟨middle, through, suffix⟩ := sweep.split_at (atIndex := position) (by simp)
      (by rwa [atPosition])
    cases through.deterministic reached atPosition
    have remainder : PeepholeFactRowsExtend cursor.facts processed.facts := suffix.instruction_frame.valueFacts
    intro function row found
    obtain ⟨updated, atRow, prior⟩ := remainder found
    obtain ⟨last, atLast, carried⟩ := following atRow
    exact ⟨last, atLast, prior.trans carried⟩

/-- The eventual read at an already initialized slot gives the same
fact after any number of later allocations. -/
theorem PeepholeFactRowsExtend.keeps_read {before after : opt.facts.Facts} {fi : Usize}
    (extension : PeepholeFactRowsExtend before after)
    {row : alloc.vec.Vec witness.ValFact} (table : before.vals.val[fi.val]? = some row)
    {id : ssa.ValId} {fact : witness.ValFact} (found : row.val[id.val]? = some fact) :
    opt.facts.Facts.val after fi id = ok fact := by
  obtain ⟨updated, atRow, carried⟩ := extension table
  unfold opt.facts.Facts.val
  have indexed := vector_index.mpr atRow
  have inside := (List.getElem?_eq_some_iff.mp found).1
  have preserved : updated.val[id.val]? = row.val[id.val]? :=
    (List.prefix_iff_getElem?.mp carried id.val inside).trans (List.getElem?_eq_getElem inside).symm
  rw [indexed, bind_ok, FactsCheckProofs.get_eq, FactsCheckProofs.deref_val,
    FactsCheckProofs.getP, List.getD_eq_getElem?_getD, preserved, found]
  rfl

theorem PeepholeFactRowsExtend.keeps_non_any {before after : opt.facts.Facts} {fi : Usize}
    (extension : PeepholeFactRowsExtend before after) {id : ssa.ValId} {fact : witness.ValFact}
    (read : opt.facts.Facts.val before fi id = ok fact) (informative : fact ≠ .Any) :
    opt.facts.Facts.val after fi id = ok fact := by
  unfold opt.facts.Facts.val at read
  rw [bind_eq_ok] at read
  obtain ⟨row, atRow, found⟩ := read
  rw [FactsCheckProofs.get_eq, FactsCheckProofs.deref_val, FactsCheckProofs.getP,
    List.getD_eq_getElem?_getD] at found
  cases entry : row.val[id.val]? with
  | none =>
    rw [entry, Option.getD_none] at found
    exact (informative (Result.ok_injective found).symm).elim
  | some existing =>
    rw [entry, Option.getD_some] at found
    exact extension.keeps_read (vector_index.mp atRow) (Result.ok_injective found ▸ entry)


/-- The value allocation writes the fact at exactly the returned fresh ID
when the selected row matches its type arena. -/
theorem allocated_value_fact {f updated : ssa.SsaFunction} {facts learned : opt.facts.Facts}
    {fi : Usize} {ty : ssa.ValType} {fact : witness.ValFact} {id : ssa.ValId}
    (allocated : opt.rewrite.new_val f facts fi ty fact = ok (id, updated, learned))
    (matched : PeepholeFactRowMatches f facts fi)
    (fits : f.val_types.val.length < 2 ^ 32) :
    ∃ row, learned.vals.val[fi.val]? = some row ∧ row.val[id.val]? = some fact := by
  obtain ⟨inputRow, inputAt, width⟩ := matched
  obtain ⟨idAt, types, _, old, row, oldAt, values, rfl⟩ := new_value_shape allocated
  cases Option.some.inj (oldAt.symm.trans inputAt)
  have exactId : id.val = f.val_types.val.length := by
    rw [idAt]
    exact InterfProofs.cast_u32 f.val_types.len (by
      change f.val_types.val.length ≤ U32.max
      scalar_tac)
  refine ⟨row, ?_, ?_⟩
  · change (facts.vals.set fi row).val[fi.val]? = some row
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp inputAt).1]
  · rw [exactId, ← width, values, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl

end BeamcProofs.Opt.FullPassSound.Fold
