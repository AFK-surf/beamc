import BeamcProofs.Mach.SelectFunctionCfg
import BeamcProofs.Mach.SelectBranchWitnessSelect
import BeamcProofs.Mach.SelectBranchWitnessStages
import BeamcProofs.Mach.SelectBranchWitnessTrace

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Sim (MState LabelAt)
open BeamcProofs.Spec.Mach (Star)

private theorem labelLocations {label : U32} {pc : Nat} (atLabel : LabelAt rawRows label pc) :
    (pc = 2 ∧ label = 0#u32) ∨ (pc = 5 ∧ label = 2#u32) ∨ (pc = 7 ∧ label = 1#u32) := by
  have bound := BeamcProofs.Sim.getSome_lt atLabel
  change pc < 10 at bound
  interval_cases pc <;> simp [LabelAt, rawRows] at atLabel ⊢ <;> exact atLabel.symm

private theorem uniqueLabels (label : U32) (i j : Nat)
    (left : LabelAt rawRows label i) (right : LabelAt rawRows label j) : i = j := by
  rcases labelLocations left with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases labelLocations right with ⟨rfl, tag⟩ | ⟨rfl, tag⟩ | ⟨rfl, tag⟩ <;>
    first | rfl | contradiction

private def removeLabel (label : U32) : Bool := label != 1#u32

private theorem removedUnused (label : U32) (removed : removeLabel label = true) (pc : Nat) :
    rawRows[pc]? ≠ some (mach.MachOp.Jmp label) ∧
      ∀ cc, rawRows[pc]? ≠ some (mach.MachOp.Jcc cc label) := by
  constructor
  · intro found
    have bound := BeamcProofs.Sim.getSome_lt found
    change pc < 10 at bound
    interval_cases pc <;> cases found
  · intro cc found
    have bound := BeamcProofs.Sim.getSome_lt found
    change pc < 10 at bound
    interval_cases pc <;> simp [rawRows] at found
    have same : label = 1#u32 := found.2.symm
    subst label
    simp [removeLabel] at removed

/-- The extracted selector compiles the three-block subtraction witness.
    From PC zero, both ABI return paths preserve memory through the actual
    branch selection, label cleanup, and x86 return barriers. -/
theorem select_branch_from_entry (m : MState) (entry : m.pc = 0) :
    mach.select_function subtractProgram 0#usize .LinuxX86_64 subtractWitnesses flags false =
      ok (.Ok machine) ∧
    ∃ finish, Star (functionLTS .LinuxX86_64 stackRegister machine.ops.val) m [] finish ∧
      machine.ops.val[finish.pc]? = some .Ret ∧ finish.regs 0 = resultValue m ∧ finish.mem = m.mem := by
  refine ⟨selected_function, ?_⟩
  apply select_function_cfg_return_refines entry selected_function (ri := mach.X86_REGS) rfl
    (Q := fun last => last.regs 0 = resultValue m ∧ last.mem = m.mem)
  · rintro a b agree ⟨value, memory⟩
    exact ⟨(agree.2 0 (AbiExitRegister.firstReturn _ _)).trans value, agree.1.trans memory⟩
  · intro s start selected grow count live starts merged points init abi _ targetAt
      _ _ _ _ prologueAt blocks merge pointCount post
    have registers : s.ri = mach.X86_REGS := Result.ok_injective abi.symm
    have initialAt : s = initial := congrArg Prod.fst (Result.ok_injective (init.symm.trans initRun))
    have actual := selected_rows init prologueAt blocks merge pointCount
    have mergeAt : merged = mergedOps := congrArg PostInput.ops actual
    have noPropagation : selected.propagate_used = false := congrArg PostInput.propagation actual
    have noSkipped : selected.skipped_safepoints.val = [] := congrArg PostInput.skipped actual
    have rejoin : selected.rejoin = vec ([] : List (U32 × U64)) := congrArg PostInput.rejoin actual
    have tableVec : selected.jump_tables = vec ([] : List mach.JumpTable) := congrArg PostInput.tables actual
    have numLabels : selected.next_label = 6#u32 := congrArg PostInput.labels actual
    have tableRead : selected.jump_tables.deref = tables := by rw [tableVec]; rfl
    have tableMut : selected.jump_tables.deref_mut.1 = tables := by rw [tableVec]; rfl
    subst merged
    have frameAt : finishSelectedFrame s machine.saved_csr_mask mergedOps =
        ok (machine.frame_size, raw) := by
      rw [initialAt]
      simpa only [finishSelectedFrame, initial, machine, webMultiply, bind_ok, saturatingZero]
        using frameOpsRun
    have forward : mach.forward_spill_loads raw.deref s.ri selected.rejoin.deref selected.next_label
        selected.jump_tables.deref = ok raw := by
      rw [registers, rejoin, numLabels, tableRead]
      exact actual_forwarding
    have peephole : mach.peephole.run raw.deref selected.jump_tables.deref_mut.1 selected.next_label
        s.ri s.target = ok (clean, tables, 6#u32) := by
      rw [registers, targetAt, numLabels, tableMut]
      exact actual_peephole
    obtain ⟨_, layout⟩ := post.layout_of_label_cleanup (remove := removeLabel)
      noPropagation noSkipped frameAt uniqueLabels actual_elision forward rfl peephole rfl removedUnused
    obtain ⟨last, trace, atRet, value⟩ := raw_entry m entry
    refine ⟨raw, last, frameAt, ?_, ?_, atRet, value⟩
    · rw [targetAt, registers]
      exact layout.toCfgRefines
    · rw [targetAt, registers]
      exact trace

end BeamcProofs.Mach.SelectRefinement.BranchWitness
