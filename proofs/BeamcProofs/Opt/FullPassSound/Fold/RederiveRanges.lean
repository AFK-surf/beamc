import BeamcProofs.Opt.FullPassSound.Fold.Rederive
import BeamcProofs.Opt.FullPassSound.Fold.RederiveTransferRanges

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullSsa Gvn

/-- All intervals read by materialization remain within fixnum after the
actual transfer, branch refinements and parameter joins. -/
theorem production_rederive_ranges {realized : Nat → Nat → FullVal → Prop}
    {p : ssa.SsaProgram} {fi : Usize} {before after : opt.facts.Facts}
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base)
    (located : p.functions.val[fi.val]? = some f)
    (constants : ∀ {row column : Nat} {block : ssa.SsaBlock} {dst : ssa.ValId} {n : I64},
      f.blocks.val[row]? = some block → block.instrs.val[column]? = some (.ConstSmall dst n) →
      fixMin ≤ n.val ∧ n.val ≤ fixMax)
    (transfers : RederiveTransfers realized p fi before)
    (known : ValueFacts realized before.vals) (initial : FactsWellFormed before)
    (run : opt.fold.rederive p fi before = ok after) :
    ValueFacts realized after.vals ∧ FactsWellFormed after := by
  have invariant : RederiveInvariant realized p fi FactsWellFormed := by
    constructor
    · intro selected row block a b found atRow step _ ranges
      cases Option.some.inj (located.symm.trans found)
      obtain ⟨instruction, table, atInstruction, atFacts, computed, _, updates, returns, _, _⟩ := step.transfer
      have tableFits : ∀ item ∈ table.val, FactWellFormed item := by
        intro item member
        obtain ⟨index, atSlot⟩ := List.mem_iff_getElem?.mp member
        exact ranges.1 atFacts atSlot
      refine ⟨merge_instruction_slot_facts (holds := fun _ _ => FactWellFormed) ranges.1
        ?_ meet_well_formed updates, returns.symm ▸ ranges.2⟩
      intro index destination fact defined atResult
      exact rederive_transfer_ranges (code := code) atRow atInstruction
        (fun _ _ shape => constants atRow (shape ▸ atInstruction)) tableFits ranges.2 computed atResult
    · intro selected cfg defs edges row block a b found atRow computed untouched ranges
      exact rederive_parameter_ranges (f := selected) (cfg := cfg) ranges computed
  obtain ⟨values, ranges, _⟩ := production_rederive_keep transfers known initial invariant run
  exact ⟨values.1, ranges⟩

end BeamcProofs.Opt.FullPassSound.Fold
