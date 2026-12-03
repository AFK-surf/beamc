import BeamcProofs.Opt.FullPassSound.Fold.CheckedResume

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (slot)
open FactsCheckProofs (getP)

/-- If the checker learns nothing at a destination, its validated claim is
unrestricted even when the instruction returns through a callee. -/
theorem checked_unknown_destination
    {literals : Slice ssa.LitNode} {f : ssa.SsaFunction} {returns : Slice (alloc.vec.Vec witness.ValFact)} {opcode : ssa.SsaInstr}
    {table : alloc.vec.Vec witness.ValFact} {id : ssa.ValId}
    (checked : LocalDefinitionFacts f literals table.deref returns opcode)
    (dest : id ∈ verifierDestinations opcode)
    (unrestricted : ∀ {outputs : alloc.vec.Vec witness.ValFact},
      opt.facts.transfer f literals opcode table.deref returns
        (alloc.vec.Vec.new witness.ValFact) = ok outputs → ∀ fact ∈ outputs.val, fact = .Any) :
    getP table.val id = .Any := by
  have inspected := checked
  obtain ⟨outputs, destinations, transfer, defines, _⟩ := inspected
  have actual : id ∈ destinations.val := by
    rw [Dce.production_destinations defines]
    exact dest
  obtain ⟨index, atDest⟩ := List.mem_iff_getElem?.mp actual
  have atClaim : opt.facts.get table.deref id = ok (getP table.val id) := by
    rw [FactsCheckProofs.get_eq, FactsCheckProofs.deref_val]
  have covered := checked.covers_transfer atDest transfer defines atClaim
  have noFact : outputs.val.getD index .Any = .Any := by
    rw [List.getD_eq_getElem?_getD]
    cases output : outputs.val[index]? with
    | none => rfl
    | some fact => exact unrestricted transfer fact (List.mem_of_getElem? output)
  rw [noFact] at covered
  generalize getP table.val id = claim at covered ⊢
  cases claim <;> first | rfl | cases covered

/-- On a successful instruction continuation only SSA destinations need
their facts re-established. The actual register effect carries the others. -/
theorem ScopedValues.commit_observed
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : Licm.SourcePoint f}
    {opcode : ssa.SsaInstr} {predicate : ssa.ValId → FullVal → Prop}
    {before after : State World} {runtime : Runtime World}
    (rows : f.blocks.val.length ≤ 2 ^ 32)
    (found : site.block.instrs.val[site.column]? = some opcode)
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc
      ((verifierDestinations opcode).map (slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after
      ((verifierDestinations opcode).map (slot code.entry.params.val)))
    (known : ScopedValues code predicate before.frame.point.pc before.frame.regs)
    (updated : ∀ {id value}, id ∈ verifierDestinations opcode →
      ReferenceValueInScope code id after.frame.point.pc →
      (CoreToFullSsa.operand code.entry.params.val id).read after.frame.regs = some value →
      predicate id value) :
    ScopedValues code predicate after.frame.point.pc after.frame.regs := by
  refine fun {_ _} scope read => known.move edge transfer.registers.registers ?_ scope read
  intro id value scope refreshed read
  have defined : id ∈ verifierDestinations opcode := by
    rcases refreshed with writer | written
    · rw [adjacent] at writer
      exact reference_write_at_instruction rows found writer
    · obtain ⟨dest, knownDest, foundDest⟩ := List.mem_map.mp written
      cases CoreToFullSsa.slot_injective code.entry.params.val foundDest
      exact knownDest
  exact updated defined scope read

theorem ScopedFacts.commit_observed
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : Licm.SourcePoint f}
    {opcode : ssa.SsaInstr} {table : Slice witness.ValFact}
    {before after : State World} {runtime : Runtime World}
    (rows : f.blocks.val.length ≤ 2 ^ 32)
    (found : site.block.instrs.val[site.column]? = some opcode)
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc
      ((verifierDestinations opcode).map (slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after
      ((verifierDestinations opcode).map (slot code.entry.params.val)))
    (known : ScopedFacts code table before.frame.point.pc before.frame.regs)
    (updated : ∀ {id value}, id ∈ verifierDestinations opcode →
      ReferenceValueInScope code id after.frame.point.pc →
      (CoreToFullSsa.operand code.entry.params.val id).read after.frame.regs = some value →
      FactsProofs.gamma (getP table.val id) (factValue value)) :
    ScopedFacts code table after.frame.point.pc after.frame.regs :=
  ScopedValues.commit_observed rows found adjacent edge transfer known updated


/-- Unrestricted call or primitive results require no property of the
runtime value. -/
theorem ScopedFacts.commit_unknown
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : Licm.SourcePoint f}
    {opcode : ssa.SsaInstr} {table : Slice witness.ValFact}
    {before after : State World} {runtime : Runtime World}
    (rows : f.blocks.val.length ≤ 2 ^ 32)
    (found : site.block.instrs.val[site.column]? = some opcode)
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc
      ((verifierDestinations opcode).map (slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after
      ((verifierDestinations opcode).map (slot code.entry.params.val)))
    (known : ScopedFacts code table before.frame.point.pc before.frame.regs)
    (unrestricted : ∀ id ∈ verifierDestinations opcode, getP table.val id = .Any) :
    ScopedFacts code table after.frame.point.pc after.frame.regs :=
  fun {_ _} scope read => known.commit_observed rows found adjacent edge transfer
    (fun {_ _} defined _ _ => by rw [unrestricted _ defined]; trivial) scope read

end BeamcProofs.Opt.FullPassSound.Fold
