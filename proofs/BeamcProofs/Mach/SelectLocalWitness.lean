import BeamcProofs.Mach.SelectLocalWitnessPasses
import BeamcProofs.Mach.SelectLocalWitnessRows
import BeamcProofs.Mach.SelectLocalWitnessSelect

namespace BeamcProofs.Mach.SelectRefinement.LocalWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Sim (MState MachStep LabelAt IsGpr)
open BeamcProofs.Spec.Mach (Star)

private theorem raw_labels_unique (label : U32) (i j : Nat)
    (left : LabelAt rawRows label i) (right : LabelAt rawRows label j) : i = j := by
  have atOne (k : Nat) (found : LabelAt rawRows label k) : k = 1 := by
    have bounded := BeamcProofs.Sim.getSome_lt found
    change k < 5 at bounded
    interval_cases k <;> simp [LabelAt, rawRows] at found ⊢
  exact (atOne i left).trans (atOne j right).symm

private abbrev sp := mach.X86_REGS.sp
private abbrev frame := (8#u32 : U32)

private theorem raw_entry (m : MState) (entry : m.pc = 0) :
    ∃ last, Star (functionLTS .LinuxX86_64 sp rawRows) m [] last ∧
      rawRows[last.pc]? = some (.FrameExit frame) ∧
      rawRows[last.pc + 1]? = some .Ret ∧
      let exited := (frameEffect .LinuxX86_64 sp false frame last).adv
      exited.regs 0 = 383#64 ∧ exited.mem = m.mem := by
  let entered := (frameEffect .LinuxX86_64 sp true frame m).adv
  let last := (entered.adv.set 0 383#64).adv
  have bound : frame ≤ mach.MAX_FRAME_BYTES := by unfold mach.MAX_FRAME_BYTES; scalar_tac
  have start : FunctionStep .LinuxX86_64 sp rawRows m entered :=
    .enterFrame bound (by rw [entry]; rfl)
  have enteredAt : entered.pc = 1 := by
    change (frameEffect .LinuxX86_64 sp true frame m).pc + 1 = 1
    rw [frameEffect_pc, entry]
  have label : MachStep rawRows entered entered.adv :=
    .label (l := 0#u32) (by rw [enteredAt]; rfl)
  have moved : MachStep rawRows entered.adv last :=
    .movRI (d := 0#u8) (imm := 383#u64) (by
      change rawRows[entered.pc + 1]? = _
      rw [enteredAt]
      rfl) (by change (0 : Nat) < 32; decide)
  have atLast : last.pc = 3 := by
    change entered.pc + 1 + 1 = 3
    rw [enteredAt]
  refine ⟨last, .step (e := none) ⟨rfl, start⟩ (.step (e := none) ⟨rfl, .localStep label⟩
    (.single (e := none) ⟨rfl, .localStep moved⟩)), ?_, ?_, ?_⟩
  · rw [atLast]
    rfl
  · rw [atLast]
    rfl
  · simp [last, entered, frameEffect, sp, mach.X86_REGS, MState.adv, MState.set, MState.setFlags]

/-- Actual selection of a nonempty SSA function reaches its ABI return
    through the fixed-point peephole refinement and the target barrier pass. -/
theorem select_local_from_entry (m : MState) (entry : m.pc = 0) :
    mach.select_function answerProgram 0#usize .LinuxX86_64 answerWitnesses flags true =
      ok (.Ok machine) ∧
    (∃ finish, Star (functionLTS .LinuxX86_64 sp machine.ops.val) m [] finish ∧
      machine.ops.val[finish.pc]? = some .Ret ∧ finish.regs 0 = 383#64 ∧ finish.mem = m.mem) := by
  refine ⟨selected_function, ?_⟩
  apply select_function_cfg_refines entry selected_function (ri := mach.X86_REGS) rfl
    (Q := fun last => last.regs 0 = 383#64 ∧ last.mem = m.mem)
  · rintro a b agree ⟨value, mem⟩
    exact ⟨(agree.2 0 (AbiExitRegister.firstReturn _ _)).trans value, agree.1.trans mem⟩
  · intro s prologue selected grow count live offsets merged points init abi _ targetAt
      _ _ _ _ prologueRun blocks merge pointsCount post
    have registers : s.ri = mach.X86_REGS := Result.ok_injective abi.symm
    have frameSize : s.frame = frame := post.frame.symm
    have observedRows := selected_rows init prologueRun blocks merge pointsCount
    have mergedEq : merged = raw := alloc.vec.Vec.ext _ _ (congrArg Rows.ops observedRows)
    have noPropagation : selected.propagate_used = false := congrArg Rows.propagation observedRows
    have noSkipped : selected.skipped_safepoints.val = [] := congrArg Rows.skipped observedRows
    have rejoin : selected.rejoin = vec ([] : List (U32 × U64)) := congrArg Rows.rejoin observedRows
    have tabVec : selected.jump_tables = vec ([] : List mach.JumpTable) := congrArg Rows.tables observedRows
    have numLabels : selected.next_label = 4#u32 := congrArg Rows.labels observedRows
    have tableRead : selected.jump_tables.deref = tables := by rw [tabVec]; rfl
    have tableMut : selected.jump_tables.deref_mut.1 = tables := by rw [tabVec]; rfl
    subst merged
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
    have refines := post.cfg_refines noPropagation noSkipped unique actual_elision forward rfl peephole
      passes inputValid
    obtain ⟨last, trace, atExit, atRet, result⟩ := raw_entry m entry
    rw [targetAt, registers, frameSize]
    exact ⟨last, by simpa only [targetAt, registers] using refines, trace, atExit, atRet, result⟩

end BeamcProofs.Mach.SelectRefinement.LocalWitness
