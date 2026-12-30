import BeamcProofs.Opt.FullPassSound.Fold.CheckedDirectTransition

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)
open FactsProofs (gamma)

variable {program : Program} {f : ssa.SsaFunction} {base : Nat}
  {code : ReferenceFunctionCode program f base} {returns : FactRows}

/-- In-scope direct-call results still satisfy the callee's actual return
row, even when the caller has weaker claims for those slots. -/
def ScopedCallReturns (code : ReferenceFunctionCode program f base)
    (returns : FactRows) (pc : Nat) (regs : RegFile) : Prop :=
  ∀ {row column : Nat} {block : ssa.SsaBlock} {dsts args : alloc.vec.Vec ssa.ValId}
    {id : ssa.FuncId} {failure : Option ssa.BlockId} {index : Nat} {dst : ssa.ValId}
    {value : FullVal},
    f.blocks.val[row]? = some block →
    block.instrs.val[column]? = some (.CallDirect dsts id args failure) →
    dsts.val[index]? = some dst →
    ReferenceValueInScope code dst pc →
    (operand code.entry.params.val dst).read regs = some value →
    gamma (directReturnFact returns.deref id.val index) (factValue value)

private theorem direct_result_write_site
    {row column : Nat} {block : ssa.SsaBlock} {dsts args : alloc.vec.Vec ssa.ValId}
    {id : ssa.FuncId} {failure : Option ssa.BlockId} {index : Nat} {dst : ssa.ValId}
    (atRow : f.blocks.val[row]? = some block)
    (atCall : block.instrs.val[column]? = some (.CallDirect dsts id args failure))
    (destination : dsts.val[index]? = some dst) :
    ReferenceWriteSite f base dst (blockPc f base row + (column + 1)) :=
  ReferenceWriteSite.instruction atRow atCall (List.mem_of_getElem? destination)

theorem ScopedCallReturns.entry {registers : RegFile}
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32) :
    ScopedCallReturns code returns base registers := by
  intro row column block dsts args callee fail index dst value atRow atCall found scope _
  obtain ⟨writer, declared, dominates⟩ := scope
  have exactWriter := declared.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits)
    (direct_result_write_site atRow atCall found)
  rcases dominates with entry | forced
  · rw [exactWriter, reference_blockPc_add_base] at entry
    omega
  · exact (forced .refl).elim

/-- A write to an in-scope direct result can only arrive immediately
after that precise source call. Every other edge preserves the register. -/
def DirectCallCommit (code : ReferenceFunctionCode program f base) (returns : FactRows)
    (pc : Nat) (regs : RegFile) : Prop :=
  ∀ {row column : Nat} {block : ssa.SsaBlock} {dsts args : alloc.vec.Vec ssa.ValId}
      {id : ssa.FuncId} {failure : Option ssa.BlockId} {index : Nat} {dst : ssa.ValId}
      {value : FullVal},
      f.blocks.val[row]? = some block →
      block.instrs.val[column]? = some (.CallDirect dsts id args failure) →
      dsts.val[index]? = some dst →
      pc = blockPc f base row + column →
      (operand code.entry.params.val dst).read regs = some value →
      gamma (directReturnFact returns.deref id.val index) (factValue value)

theorem ScopedCallReturns.move {before after : State World} {writes : List Nat}
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (known : ScopedCallReturns code returns before.frame.point.pc before.frame.regs)
    (inside : code.cfg.contains before.frame.point.pc)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc writes)
    (effect : RegisterEffect before.frame.regs after.frame.regs writes)
    (committed : DirectCallCommit code returns before.frame.point.pc after.frame.regs) :
    ScopedCallReturns code returns after.frame.point.pc after.frame.regs := by
  intro row column block dsts args callee fail index dst value atRow atCall found scope read
  have definition : ReferenceWriteSite f base dst (blockPc f base row + (column + 1)) :=
    direct_result_write_site atRow atCall found
  have atWrite (writer : ReferenceWriteSite f base dst after.frame.point.pc) :
      gamma (directReturnFact returns.deref callee.val index) (factValue value) := by
    have exactWriter := writer.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits) definition
    exact committed atRow atCall found
      (code.instruction_predecessor atRow (List.getElem?_eq_some_iff.mp atCall).1 inside (exactWriter ▸ edge)) read
  rcases scope_before_or_written edge scope with earlier | writer
  · by_cases wrote : slot code.entry.params.val dst ∈ writes
    · obtain ⟨written, same, defined⟩ := code.write_site inside edge wrote
      cases CoreToFullSsa.slot_injective code.entry.params.val same
      exact atWrite defined
    · have unchanged : before.frame.regs (slot code.entry.params.val dst) = some value :=
        (effect.unchanged _ wrote).symm.trans read
      exact known atRow atCall found earlier unchanged
  · exact atWrite writer

theorem call_opcode_at_same_pc {site : Licm.SourcePoint f} {row column : Nat} {block : ssa.SsaBlock}
    {opcode : ssa.SsaInstr} (rows : f.blocks.val.length ≤ 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block) (found : block.instrs.val[column]? = some opcode)
    (samePc : site.pc base = blockPc f base row + column) :
    site.block.instrs.val[site.column]? = some opcode := by
  let index : U32 := UScalar.ofNatCore row (by
    have inside := (List.getElem?_eq_some_iff.mp atRow).1
    scalar_tac)
  let other : Licm.SourcePoint f := ⟨index, block, atRow, column, (List.getElem?_eq_some_iff.mp found).1.le⟩
  change site.pc base = other.pc base at samePc
  rw [Licm.SourcePoint.pc_injective samePc]
  exact found

private theorem writeMany_width {before after : RegFile} {slots : List Nat} {values : List FullVal}
    (written : before.writeMany slots values = some after) : slots.length = values.length := by
  induction slots generalizing before values with
  | nil => cases values <;> first | rfl | cases written
  | cons slot rest ih =>
    cases values with
    | nil => cases written
    | cons value values =>
      change (before.write slot value).writeMany rest values = some after at written
      simp only [List.length_cons, ih written]

/-- A resumed call's destination reads the exact position in the tuple
returned by its callee, using the verifier's unique destination slots. -/
theorem direct_return_value_at {before returning after : State World} {trace : Trace}
    {facts : opt.facts.Facts} {callee : ssa.FuncId} {dsts : alloc.vec.Vec ssa.ValId}
    {values : List FullVal} {index : Nat} {dst : ssa.ValId} {value : FullVal}
    (unique : dsts.val.Nodup)
    (stack : returning.stack = directCallStack before (.keepMany (dsts.val.map (slot code.entry.params.val))))
    (returned : returnValues returning values = .next trace after)
    (factsFromCallee : ReturnedFacts facts callee.val values)
    (found : dsts.val[index]? = some dst)
    (read : (operand code.entry.params.val dst).read after.frame.regs = some value) :
    gamma (directReturnFact facts.rets.deref callee.val index) (factValue value) := by
  let slots := dsts.val.map (slot code.entry.params.val)
  have stacked : returning.stack = ⟨before.advance.frame, 0, some slots, none⟩ :: before.stack := stack
  have committed : before.frame.regs.writeMany slots values = some after.frame.regs := by
    cases written : before.advance.frame.regs.writeMany slots values with
    | none => simp [returnValues, stacked, written] at returned
    | some registers =>
      simp only [returnValues, stacked, Option.getD_some, written, TracedStep.next.injEq] at returned
      obtain ⟨_, rfl⟩ := returned
      exact written
  have width : dsts.val.length = values.length := by
    simpa only [slots, List.length_map] using writeMany_width committed
  have inside : index < values.length := width ▸ (List.getElem?_eq_some_iff.mp found).1
  have atValue : values[index]? = some values[index] := List.getElem?_eq_getElem inside
  have atSlot : slots[index]? = some (slot code.entry.params.val dst) := by
    change (dsts.val.map (slot code.entry.params.val))[index]? = _
    rw [List.getElem?_map, found, Option.map_some]
  have pair : (slot code.entry.params.val dst, values[index]) ∈ slots.zip values :=
    List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨atSlot, atValue⟩)
  have observed := writeMany_read_result committed (unique.map (CoreToFullSsa.slot_injective _)) pair
  change after.frame.regs (slot code.entry.params.val dst) = some value at read
  cases Option.some.inj (observed.symm.trans read)
  exact factsFromCallee atValue

end BeamcProofs.Opt.FullPassSound.Fold
