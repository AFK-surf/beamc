import BeamcProofs.Opt.FullPassSound.Gvn.ReachableHistory

namespace BeamcProofs.Opt.FullPassSound.Fold

open Spec FullMachine FullSsa
open Gvn (ReferenceRun ReferenceTransfer ReachableReferenceRun)

/-- A register read in one reference activation comes either from the
actual entry arguments or from a concrete write in that activation. -/
theorem reference_register_origin {cfg : FunctionCfg} {runtime : Runtime World} {program : Program}
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (history : ReferenceRun cfg runtime program process args callers state) {slot : Nat}
    {value : FullVal} (read : state.frame.regs slot = some value) :
    args[slot]? = some value ∨
      ∃ earlier later writes,
        ReferenceRun cfg runtime program process args callers earlier ∧
        ReferenceTransfer runtime program earlier later writes ∧
        cfg.edge earlier.frame.point.pc later.frame.point.pc writes ∧
        slot ∈ writes ∧ later.frame.regs slot = some value := by
  induction history with
  | entry => exact .inl read
  | @take earlier later writes previous transfer edge ih =>
    by_cases written : slot ∈ writes
    · exact .inr ⟨earlier, later, writes, previous, transfer, edge, written, read⟩
    · exact ih ((transfer.registers.registers.unchanged slot written).symm.trans read)

/-- A verifier-dominated read is initialized and satisfies a property
established by the entry or by each actual execution of its definition.
Side exits cannot substitute for a definition that is required to commit. -/
theorem reference_dominating_read {cfg : FunctionCfg} {runtime : Runtime World} {program : Program}
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    {slot writer : Nat} {valid : FullVal → Prop}
    (history : ReachableReferenceRun cfg runtime program process args callers state)
    (dominates : Gvn.DominatesFrom (Gvn.CfgSuccessor cfg) cfg.entry writer state.frame.point.pc)
    (entry : writer = cfg.entry → ∃ value, args[slot]? = some value ∧ valid value)
    (commits : ∀ {earlier later writes}, ReachableReferenceRun cfg runtime program process args callers earlier →
      ReferenceTransfer runtime program earlier later writes →
      cfg.edge earlier.frame.point.pc later.frame.point.pc writes →
      later.frame.point.pc = writer → slot ∈ writes)
    (checks : ∀ {earlier later writes}, ReachableReferenceRun cfg runtime program process args callers earlier →
      ProgramReachable runtime program earlier →
      ReferenceTransfer runtime program earlier later writes →
      cfg.edge earlier.frame.point.pc later.frame.point.pc writes →
      slot ∈ writes → ∀ value, later.frame.regs slot = some value → valid value) :
    ∃ value, state.frame.regs slot = some value ∧ valid value := by
  induction history with
  | entry =>
    rcases dominates with root | forced
    · exact entry root
    · exact False.elim (forced .refl)
  | @take earlier later writes reached reachable transition _ edge ih =>
    by_cases writesSlot : slot ∈ writes
    · obtain ⟨value, read⟩ := transition.registers.registers.defined slot writesSlot
      exact ⟨value, read, checks reached reachable transition edge writesSlot value read⟩
    · have skips : later.frame.point.pc ≠ writer := fun arrival =>
        writesSlot (commits reached transition edge arrival)
      have previous : Gvn.DominatesFrom (Gvn.CfgSuccessor cfg) cfg.entry writer
          earlier.frame.point.pc := by
        rcases dominates with root | forced
        · exact .inl root
        · exact .inr (fun avoids => forced (avoids.tail ⟨⟨writes, edge⟩, skips⟩))
      obtain ⟨value, before, result⟩ := ih previous
      exact ⟨value, (transition.registers.registers.unchanged slot writesSlot).trans before, result⟩

/-- A real source primitive commits its result on every arrival at its
sequential continuation, as opposed to the checked side exit. -/
theorem primitive_continuation_commits {program : Program} {f : BeamcCore.Opt.ssa.SsaFunction}
    {base row index slot : Nat} {block : BeamcCore.Opt.ssa.SsaBlock}
    {instruction : BeamcCore.Opt.ssa.SsaInstr} {body : PrimBlock}
    (code : Gvn.ReferenceFunctionCode program f base)
    (rowAt : f.blocks.val[row]? = some block) (sourceAt : block.instrs.val[index]? = some instruction)
    (lowered : Extracted.CoreToFullSsa.instr f base code.entry.params.val instruction code.link =
      some (.prim body))
    (destination : slot ∈ body.replacements)
    {fromPc : Nat} {writes : List Nat} (inside : code.cfg.contains fromPc)
    (edge : code.cfg.edge fromPc
      (Extracted.CoreToFullSsa.blockPc f base row + (index + 1)) writes) : slot ∈ writes := by
  have predecessor := code.instruction_predecessor rowAt (List.getElem?_eq_some_iff.mp sourceAt).1
    inside edge
  obtain ⟨actual, placed, translated⟩ := code.instruction_at rowAt sourceAt
  have bodyAt := Option.some.inj (translated.symm.trans lowered)
  rw [bodyAt] at placed
  rw [predecessor, ← Nat.add_assoc] at edge
  rw [code.primitive_edge_commits rowAt sourceAt placed lowered edge]
  exact destination

end BeamcProofs.Opt.FullPassSound.Fold
