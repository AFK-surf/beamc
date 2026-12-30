import BeamcProofs.Opt.FullPassSound.Fold.CheckedWrites
import BeamcProofs.Opt.FullPassSound.Fold.ReturnFacts
import BeamcProofs.Opt.FullPassSound.Fold.ScopedFacts
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceWalk

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (operand slot)
open Licm (SourcePoint)

/-- The definition site at a successful instruction continuation
names precisely a destination of that instruction. -/
theorem reference_write_at_instruction {f : ssa.SsaFunction} {base : Nat}
    {site : SourcePoint f} {opcode : ssa.SsaInstr} {id : ssa.ValId}
    (rows : f.blocks.val.length ≤ 2 ^ 32)
    (found : site.block.instrs.val[site.column]? = some opcode)
    (writer : ReferenceWriteSite f base id (site.pc base + 1)) :
    id ∈ verifierDestinations opcode := by
  obtain ⟨row, offset, block, destinations, atRow, atOffset, member, pc⟩ := writer
  change (block.params.val :: block.instrs.val.map verifierDestinations)[offset]? = some destinations at atOffset
  have rowFits := (List.getElem?_eq_some_iff.mp atRow).1.trans_le rows
  let rowId : U32 := UScalar.ofNatCore row (by
    simpa only [UScalarTy.U32_numBits_eq] using rowFits)
  have rowValue : rowId.val = row := UScalar.ofNatCore_val_eq ..
  have offsetFits : offset ≤ block.instrs.val.length := by
    have bound := (List.getElem?_eq_some_iff.mp atOffset).1
    simp only [List.length_cons, List.length_map] at bound
    omega
  let written : SourcePoint f := ⟨rowId, block, by rwa [rowValue], offset, offsetFits⟩
  let next : SourcePoint f := ⟨site.row, site.block, site.atRow, site.column + 1,
    (List.getElem?_eq_some_iff.mp found).1⟩
  have atSame : written.pc base = next.pc base := by
    dsimp only [SourcePoint.pc, written, next]
    rw [rowValue, ← pc]
    simp only [SourcePoint.pc, Nat.add_assoc]
  have positions := SourcePoint.pc_injective atSame
  have sameBlock : block = site.block := congrArg SourcePoint.block positions
  have offsets : offset = site.column + 1 := congrArg SourcePoint.column positions
  subst block offset
  simp only [List.getElem?_cons_succ, List.getElem?_map,
    found, Option.map_some] at atOffset
  exact (Option.some.inj atOffset).symm ▸ member

private theorem writeMany_length {before after : RegFile} {slots : List Nat} {values : List FullVal}
    (written : before.writeMany slots values = some after) : slots.length = values.length := by
  induction slots generalizing before values with
  | nil =>
    cases values <;> first | rfl | cases written
  | cons slot rest ih =>
    cases values with
    | nil => cases written
    | cons value values =>
      change (before.write slot value).writeMany rest values = some after at written
      simp only [List.length_cons, ih written]

/-- A successful instruction writes its destinations in order. All other
initialized values continue to obey the table on the new CFG point. -/
theorem ScopedValues.commit
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : SourcePoint f} {opcode : ssa.SsaInstr}
    {oldPc newPc : Nat} {before after : RegFile} {predicate : ssa.ValId → FullVal → Prop}
    {destinations : List ssa.ValId} {results : List FullVal}
    (rows : f.blocks.val.length ≤ 2 ^ 32)
    (found : site.block.instrs.val[site.column]? = some opcode)
    (definition : destinations = verifierDestinations opcode)
    (afterPc : newPc = site.pc base + 1)
    (unique : destinations.Nodup)
    (edge : code.cfg.edge oldPc newPc (destinations.map (slot code.entry.params.val)))
    (updated : before.writeMany (destinations.map (slot code.entry.params.val)) results = some after)
    (known : ScopedValues code predicate oldPc before)
    (resultFacts : ∀ {index : Nat} {id : ssa.ValId} {value : FullVal},
      destinations[index]? = some id → results[index]? = some value →
      predicate id value) :
    ScopedValues code predicate newPc after := by
  refine fun {_ _} scope read => known.move edge (RegisterEffect.writeMany updated) ?_ scope read
  intro id value _ written observed
  have isDestination : id ∈ destinations := by
    rcases written with writer | mapped
    · rw [afterPc] at writer
      exact definition.symm ▸ reference_write_at_instruction rows found writer
    · obtain ⟨other, member, eq⟩ := List.mem_map.mp mapped
      cases CoreToFullSsa.slot_injective code.entry.params.val eq
      exact member
  obtain ⟨index, atDst⟩ := List.mem_iff_getElem?.mp isDestination
  have atSlot : (destinations.map (slot code.entry.params.val))[index]? =
      some (slot code.entry.params.val id) := by rw [List.getElem?_map, atDst, Option.map_some]
  have width : destinations.length = results.length := by
    simpa only [List.length_map] using writeMany_length updated
  have inside : index < results.length := width ▸ (List.getElem?_eq_some_iff.mp atDst).1
  have atResult : results[index]? = some results[index] := List.getElem?_eq_getElem inside
  have pair : (slot code.entry.params.val id, results[index]) ∈
      (destinations.map (slot code.entry.params.val)).zip results :=
    List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨atSlot, atResult⟩)
  have uniqueSlots := unique.map (CoreToFullSsa.slot_injective code.entry.params.val)
  have valueAt := writeMany_read_result updated uniqueSlots pair
  change after (slot code.entry.params.val id) = some value at observed
  cases Option.some.inj (valueAt.symm.trans observed)
  exact resultFacts atDst atResult

theorem ScopedFacts.commit
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : SourcePoint f} {opcode : ssa.SsaInstr}
    {oldPc newPc : Nat} {before after : RegFile} {table : Slice witness.ValFact}
    {destinations : List ssa.ValId} {results : List FullVal}
    (rows : f.blocks.val.length ≤ 2 ^ 32)
    (found : site.block.instrs.val[site.column]? = some opcode)
    (definition : destinations = verifierDestinations opcode)
    (afterPc : newPc = site.pc base + 1)
    (unique : destinations.Nodup)
    (edge : code.cfg.edge oldPc newPc (destinations.map (slot code.entry.params.val)))
    (updated : before.writeMany (destinations.map (slot code.entry.params.val)) results = some after)
    (known : ScopedFacts code table oldPc before)
    (resultFacts : ∀ {index : Nat} {id : ssa.ValId} {value : FullVal},
      destinations[index]? = some id → results[index]? = some value →
      FactsProofs.gamma (FactsCheckProofs.getP table.val id) (factValue value)) :
    ScopedFacts code table newPc after :=
  ScopedValues.commit rows found definition afterPc unique edge updated known resultFacts


/-- A resumed direct call transports the scoped caller facts. Its new
destinations use the actual values in the return tuple in destination order. -/
theorem ScopedFacts.resume_checked_direct
    {literals : Slice ssa.LitNode} {returns : Slice (alloc.vec.Vec witness.ValFact)}
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : SourcePoint f}
    {before after callee : State World} {saved : Continuation} {trace : Trace}
    {destinations arguments : alloc.vec.Vec ssa.ValId} {function : ssa.FuncId}
    {failure : Option ssa.BlockId} {table : alloc.vec.Vec witness.ValFact}
    {results : List FullVal}
    (rows : f.blocks.val.length ≤ 2 ^ 32)
    (found : site.block.instrs.val[site.column]? = some (.CallDirect destinations function arguments failure))
    (current : before.frame.point.pc = site.pc base)
    (unique : destinations.val.Nodup)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc
      (destinations.val.map (slot code.entry.params.val)))
    (frame : saved.frame = before.advance.frame)
    (slots : saved.workerDsts.getD [saved.dst] = destinations.val.map (slot code.entry.params.val))
    (stack : callee.stack = saved :: before.stack)
    (returned : returnValues callee results = .next trace after)
    (known : ScopedFacts code table.deref before.frame.point.pc before.frame.regs)
    (validated : LocalDefinitionFacts f literals table.deref returns (.CallDirect destinations function arguments failure))
    (resultFacts : ∀ {index : Nat} {value : FullVal}, results[index]? = some value →
      FactsProofs.gamma (directReturnFact returns function.val index) (factValue value)) :
    ScopedFacts code table.deref after.frame.point.pc after.frame.regs := by
  have effect := returnValues_register_effect callee results stack returned
  have afterPc : after.frame.point.pc = site.pc base + 1 := by
    rw [congrArg Point.pc effect.1, frame]
    change before.frame.point.pc + 1 = _
    rw [current]
  have updated : before.frame.regs.writeMany (destinations.val.map (slot code.entry.params.val)) results =
      some after.frame.regs := by
    cases installed : before.advance.frame.regs.writeMany
        (destinations.val.map (slot code.entry.params.val)) results with
    | none => simp [returnValues, stack, slots, frame, installed] at returned
    | some regs =>
      simp only [returnValues, stack, slots, frame, installed, TracedStep.next.injEq] at returned
      obtain ⟨_, rfl⟩ := returned
      exact installed
  refine fun {_ _} scope read => known.commit (table := table.deref) rows found rfl afterPc unique edge updated
    ?_ scope read
  intro index id value atDst atValue
  rw [BeamcProofs.Ssa.deref_val]
  exact checked_direct_return_destination validated atDst (resultFacts atValue)

end BeamcProofs.Opt.FullPassSound.Fold
