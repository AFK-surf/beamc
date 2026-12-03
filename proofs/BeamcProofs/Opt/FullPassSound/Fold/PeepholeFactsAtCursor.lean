import BeamcProofs.Opt.FullPassSound.Fold.PeepholeRowEmission
import BeamcProofs.Opt.FullPassSound.Fold.FactUpdates
import BeamcProofs.Opt.FactsCheck.Base

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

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

end BeamcProofs.Opt.FullPassSound.Fold
