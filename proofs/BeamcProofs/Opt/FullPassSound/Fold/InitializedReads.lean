import BeamcProofs.Opt.FullPassSound.Fold.RegisterHistory
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceWalk

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)
open Licm (SourcePoint SourceTransfer)

variable {program : Program} {f : ssa.SsaFunction} {base : Nat}
  {code : ReferenceFunctionCode program f base} {runtime : Runtime World}
  {graph : opt.cfg.Cfg} {id : ssa.ValId}

private theorem entry_argument {args : List FullVal}
    (count : args.length = code.entry.params.val.length) (member : id ∈ code.entry.params.val) :
    ∃ value, args[slot code.entry.params.val id]? = some value := by
  unfold slot
  cases atEntry : code.entry.params.val.idxOf? id with
  | none => simp [List.idxOf?_eq_none_iff, member] at atEntry
  | some index =>
    have inside := (List.idxOf?_eq_some_iff.mp atEntry).1
    have within : index < args.length := count.symm ▸ inside
    exact ⟨args[index], List.getElem?_eq_getElem within⟩

private theorem arriving_definition_writes {previous arriving : SourcePoint f} {writes : List Nat}
    {destinations : List ssa.ValId}
    (defines : (arriving.block.params.val :: arriving.block.instrs.val.map verifierDestinations)[arriving.column]? = some destinations)
    (belongs : id ∈ destinations)
    (transfer : SourceTransfer code.entry.params.val previous arriving writes) :
    slot code.entry.params.val id ∈ writes := by
  rcases transfer with ⟨sameRow, next, opcode, found, stored⟩ |
      ⟨entry, empty, _, _, _, noParams⟩ | ⟨entry, _, _, stored⟩
  · have sameBlock : arriving.block = previous.block := by
      have atRow := arriving.atRow
      rw [sameRow] at atRow
      exact Option.some.inj (atRow.symm.trans previous.atRow)
    rw [sameBlock, next, List.getElem?_cons_succ, List.getElem?_map, found, Option.map_some] at defines
    cases Option.some.inj defines
    rw [stored]
    exact List.mem_map_of_mem belongs
  · rw [entry, List.getElem?_cons_zero, noParams] at defines
    cases Option.some.inj defines
    cases belongs
  · rw [entry, List.getElem?_cons_zero] at defines
    cases Option.some.inj defines
    rw [stored]
    exact List.mem_map_of_mem belongs

/-- Use the dominating definition of an initialized operand to carry a
property proved at the real entry and at every write in its activation. -/
theorem reference_scoped_read_valid
    {state : State World} {initial : Process World} {args : List FullVal} {stack : List Continuation}
    {valid : FullVal → Prop}
    (built : opt.cfg.build f = ok graph)
    (rowsFit : f.blocks.val.length < 2 ^ 32)
    (arity : args.length = code.entry.params.val.length)
    (history : ReachableReferenceRun code.cfg runtime program initial args stack state)
    (scope : ReferenceValueInScope code id state.frame.point.pc)
    (initialValid : ∀ value, id ∈ code.entry.params.val →
      args[slot code.entry.params.val id]? = some value → valid value)
    (writeValid : ∀ {earlier later writes}, ReachableReferenceRun code.cfg runtime program initial args stack earlier →
      ProgramReachable runtime program earlier → ReferenceTransfer runtime program earlier later writes →
      code.cfg.edge earlier.frame.point.pc later.frame.point.pc writes →
      slot code.entry.params.val id ∈ writes → ∀ value,
        later.frame.regs (slot code.entry.params.val id) = some value → valid value) :
    ∃ value, (operand code.entry.params.val id).read state.frame.regs = some value ∧ valid value := by
  obtain ⟨writer, ⟨row, offset, block, defs, atRow, defines, belongs, writerAt⟩, dominates⟩ := scope
  have rowFit := (List.getElem?_eq_some_iff.mp atRow).1.trans rowsFit
  let rowId := (UScalar.ofNatCore row rowFit : U32)
  have rowEq : rowId.val = row := UScalar.ofNatCore_val_eq ..
  have within : offset ≤ block.instrs.val.length := by
    have h := (List.getElem?_eq_some_iff.mp defines).1
    change offset < (block.params.val :: block.instrs.val.map verifierDestinations).length at h
    simp only [List.length_cons, List.length_map] at h
    omega
  let point : SourcePoint f := ⟨rowId, block, by simpa only [rowEq] using atRow, offset, within⟩
  have atPoint : point.pc base = writer := by
    change blockPc f base rowId.val + offset = writer
    rw [rowEq, writerAt]
  have entry : writer = code.cfg.entry → ∃ v, args[slot code.entry.params.val id]? = some v ∧ valid v := by
    intro atEntry
    let first : SourcePoint f := ⟨0#u32, code.entry, by
      change f.blocks.val[0]? = some code.entry
      simpa only [List.head?_eq_getElem?] using code.entryRead, 0, Nat.zero_le _⟩
    have same : point = first := SourcePoint.pc_injective (atPoint.trans atEntry)
    have member : id ∈ code.entry.params.val := by
      change (point.block.params.val :: point.block.instrs.val.map verifierDestinations)[point.column]? =
        some defs at defines
      rw [same] at defines
      change some code.entry.params.val = some defs at defines
      exact (Option.some.inj defines).symm ▸ belongs
    obtain ⟨value, found⟩ := entry_argument arity member
    exact ⟨value, found, initialValid value member found⟩
  have commits {earlier later : State World} {writes : List Nat}
      (prior : ReachableReferenceRun code.cfg runtime program initial args stack earlier)
      (_ : ReferenceTransfer runtime program earlier later writes)
      (edge : code.cfg.edge earlier.frame.point.pc later.frame.point.pc writes)
      (arrives : later.frame.point.pc = writer) : slot code.entry.params.val id ∈ writes := by
    obtain ⟨_, walk, _⟩ := prior.run.functionRun.reaching
    obtain ⟨before, beforePc, _⟩ := Licm.ReferenceFunctionCode.projects_walk code built rowsFit walk
    obtain ⟨after, afterPc, transfer⟩ :=
      Licm.ReferenceFunctionCode.source_transfer code before (beforePc.symm ▸ edge)
    have same := SourcePoint.pc_injective (afterPc.trans (arrives.trans atPoint.symm))
    rw [same] at transfer
    exact arriving_definition_writes (code := code) (arriving := point) defines belongs transfer
  exact reference_dominating_read history dominates entry commits writeValid

/-- A verified operand with a dominating source definition always has
an initialized reference register. Normal edges write all their block
parameters, and a side exit writes none of the instruction's destinations. -/
theorem reference_scoped_read_initialized
    {state : State World} {initial : Process World} {args : List FullVal} {stack : List Continuation}
    (built : opt.cfg.build f = ok graph)
    (rowsFit : f.blocks.val.length < 2 ^ 32)
    (arity : args.length = code.entry.params.val.length)
    (history : ReachableReferenceRun code.cfg runtime program initial args stack state)
    (scope : ReferenceValueInScope code id state.frame.point.pc) :
    ∃ value, (operand code.entry.params.val id).read state.frame.regs = some value := by
  obtain ⟨value, observed, _⟩ := reference_scoped_read_valid (valid := fun _ => True)
    built rowsFit arity history scope (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
  exact ⟨value, observed⟩

end BeamcProofs.Opt.FullPassSound.Fold
