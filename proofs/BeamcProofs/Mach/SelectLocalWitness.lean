import BeamcProofs.Mach.SelectLocalWitnessPasses
import BeamcProofs.Mach.SelectLocalWitnessRows
import BeamcProofs.Mach.SelectLocalWitnessSelect

namespace BeamcProofs.Mach.SelectRefinement.LocalWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Sim (MState MachStep LabelAt IsGpr)
open BeamcProofs.Spec.Mach (Star)

private theorem raw_labels_unique (label : U32) (i j : Nat)
    (left : LabelAt rawRows label i) (right : LabelAt rawRows label j) : i = j := by
  have atLabel (k : Nat) (found : LabelAt rawRows label k) : k = 0 := by
    have bounded := BeamcProofs.Sim.getSome_lt found
    change k < 3 at bounded
    interval_cases k <;> simp [LabelAt, rawRows] at found ⊢
  exact (atLabel i left).trans (atLabel j right).symm

private abbrev sp := mach.X86_REGS.sp

private theorem raw_entry (m : MState) (entry : m.pc = 0) :
    ∃ last, Star (functionLTS .LinuxX86_64 sp rawRows) m [] last ∧
      rawRows[last.pc]? = some .Ret ∧ last.regs 0 = 383#64 ∧ last.mem = m.mem := by
  let last := (m.adv.set 0 383#64).adv
  have label : MachStep rawRows m m.adv := .label (l := 0#u32) (by rw [entry]; rfl)
  have moved : MachStep rawRows m.adv last :=
    .movRI (d := 0#u8) (imm := 383#u64) (by
      change rawRows[m.pc + 1]? = _
      rw [entry]
      rfl) (by change (0 : Nat) < 32; decide)
  refine ⟨last, .step (e := none) ⟨rfl, .localStep label⟩
    (.single (e := none) ⟨rfl, .localStep moved⟩), ?_, ?_⟩
  · change rawRows[m.pc + 1 + 1]? = some .Ret
    rw [entry]
    rfl
  · simp [last, MState.adv, MState.set]

/-- Actual selection of a nonempty SSA function reaches its ABI return
    through the fixed-point peephole refinement and the target barrier pass. -/
theorem select_local_from_entry (m : MState) (entry : m.pc = 0) :
    mach.select_function answerProgram 0#usize .LinuxX86_64 answerWitnesses flags true =
      ok (.Ok machine) ∧
    (∃ finish, Star (functionLTS .LinuxX86_64 sp machine.ops.val) m [] finish ∧
      machine.ops.val[finish.pc]? = some .Ret ∧ finish.regs 0 = 383#64 ∧ finish.mem = m.mem) := by
  refine ⟨selected_function, ?_⟩
  apply select_function_cfg_return_refines entry selected_function (ri := mach.X86_REGS) rfl
    (Q := fun last => last.regs 0 = 383#64 ∧ last.mem = m.mem)
  · rintro a b agree ⟨value, mem⟩
    exact ⟨(agree.2 0 (AbiExitRegister.firstReturn _ _)).trans value, agree.1.trans mem⟩
  · intro s prologue selected grow count live offsets merged points init abi _ targetAt
      _ _ _ _ prologueRun blocks merge pointsCount post
    have registers : s.ri = mach.X86_REGS := Result.ok_injective abi.symm
    have observedRows := selected_rows init prologueRun blocks merge pointsCount
    have mergedEq : merged = mergedOps := alloc.vec.Vec.ext _ _ (congrArg Rows.ops observedRows)
    have noPropagation : selected.propagate_used = false := congrArg Rows.propagation observedRows
    have noSkipped : selected.skipped_safepoints.val = [] := congrArg Rows.skipped observedRows
    have rejoin : selected.rejoin = vec ([] : List (U32 × U64)) := congrArg Rows.rejoin observedRows
    have tabVec : selected.jump_tables = vec ([] : List mach.JumpTable) := congrArg Rows.tables observedRows
    have numLabels : selected.next_label = 4#u32 := congrArg Rows.labels observedRows
    have tableRead : selected.jump_tables.deref = tables := by rw [tabVec]; rfl
    have tableMut : selected.jump_tables.deref_mut.1 = tables := by rw [tabVec]; rfl
    subst merged
    have frameAt : finishSelectedFrame s machine.saved_csr_mask mergedOps =
        ok (machine.frame_size, raw) := selected_frame init
    have unique : ∀ label i j, LabelAt raw.val label i → LabelAt raw.val label j → i = j :=
      raw_labels_unique
    have forward : mach.forward_spill_loads raw.deref s.ri selected.rejoin.deref selected.next_label
        selected.jump_tables.deref = ok raw := by
      rw [registers, rejoin, numLabels, tableRead]
      exact actual_forwarding
    have peephole : mach.peephole.run raw.deref selected.jump_tables.deref_mut.1 selected.next_label
        s.ri s.target = ok (clean, tables, 4#u32) := by
      rw [registers, targetAt, numLabels, tableMut]
      exact actual_peephole
    have passes : PeepholeSound s.target s.ri valid := by
      rw [targetAt, registers]
      exact sound
    have inputValid : valid raw.val selected.jump_tables.deref_mut.1 selected.next_label := by
      rw [tableMut, numLabels]
      exact ⟨.inl rfl, rfl, rfl⟩
    have refines := post.cfg_refines noPropagation noSkipped frameAt unique actual_elision forward rfl peephole
      passes inputValid
    obtain ⟨last, trace, atRet, result⟩ := raw_entry m entry
    refine ⟨raw, last, frameAt, refines, ?_, atRet, result⟩
    rw [targetAt, registers]
    exact trace

end BeamcProofs.Mach.SelectRefinement.LocalWitness
