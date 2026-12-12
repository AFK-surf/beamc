import BeamcProofs.Sim.BeamToSsa.LiftF0Rows
import BeamcProofs.Opt.Extracted.LiftEmission

/-! **The synthetic entry row (Front C, G2b).** After the production `lift_all` prefix the schedule
start holds, at row 0, the synthetic entry: one reduction check and the jump with the formal
arguments to the block of the label after `func_info`; no block is numbered to row 0. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Rows

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok)
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post post_loop flow)

theorem entry_row_start {ready initialized params before scheduled start : FnLift} {input : LiftInput}
    {entry : U32} {args : alloc.vec.Vec ssa.ValId} {total : U32}
    (blocksEmpty : ready.blocks.val = []) (numbersEmpty : ready.ssa_of.val = [])
    (allocated : LiftLiteral.allocateEntryBlock ready = ok (entry, initialized))
    (arguments : FnLift.lift_all_loop0 initialized (alloc.vec.Vec.with_capacity ssa.ValId
      (UScalar.cast .Usize initialized.fi.arity)) 0#u32 = ok (LiftLiteral.entryParameters params args))
    (installed : LiftLiteral.installEntryParams params entry args (alloc.vec.Vec.len ready.bstart) = ok before)
    (planned : LiftLiteral.entrySchedule before (alloc.vec.Vec.len ready.bstart) total 0#usize =
      ok (LiftLiteral.entryScheduleFields scheduled))
    (jump : LiftLiteral.EntryJump input entry args scheduled start) :
    entry.val = 0 ∧ start.cur = none ∧
    (start.blocks.val.length < 2 ^ 32 →
      ∀ (b : Nat) (id : U32), start.ssa_of.val[b]? = some id → id ≠ ssa.program.NONE → 1 ≤ id.val) ∧
    ∃ (target : U32) (args' : alloc.vec.Vec ssa.ValId) (row : ssa.SsaBlock),
      start.blocks.val[0]? = some row ∧ row.instrs.val = [.RedsCheck 1#u32] ∧ row.term = .Jump target args' := by
  -- the synthetic entry row
  unfold LiftLiteral.allocateEntryBlock at allocated
  obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
  obtain ⟨regs, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
  unfold FnLift.new_block at allocated
  simp only [lift, bind_ok] at allocated
  obtain ⟨entryBlocks, entryPushed, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective allocated)
  have entryRows := push_ok _ _ _ entryPushed
  rw [blocksEmpty, List.nil_append] at entryRows
  have entryZero : (UScalar.cast .U32 (alloc.vec.Vec.len ready.blocks)).val = 0 := by
    rw [UScalar.cast_val_eq]
    simp [blocksEmpty]
  -- the formal parameters only allocate values
  have paramsShape : params.blocks = entryBlocks ∧ params.fi.info_idx = ready.fi.info_idx ∧
      params.ssa_of = ready.ssa_of := by
    unfold FnLift.lift_all_loop0 at arguments
    refine LiftEmissionGrowth.post_loop
      (body := fun cursor => FnLift.lift_all_loop0.body cursor.1 cursor.2.1 cursor.2.2)
      (invariant := fun (cursor : FnLift × alloc.vec.Vec ssa.ValId × U32) =>
        cursor.1.blocks = entryBlocks ∧ cursor.1.fi = ready.fi ∧ cursor.1.ssa_of = ready.ssa_of)
      (property := fun out => ∀ first names, out = LiftLiteral.entryParameters first names →
        first.blocks = entryBlocks ∧ first.fi.info_idx = ready.fi.info_idx ∧ first.ssa_of = ready.ssa_of)
      ⟨rfl, rfl, rfl⟩ ?_ _ arguments params args rfl
    rintro ⟨current, names, i⟩ ⟨sameBlocks, sameFi, sameNumbers⟩ step stepped
    dsimp only at sameBlocks sameFi sameNumbers
    dsimp only at stepped
    unfold FnLift.lift_all_loop0.body at stepped
    split at stepped
    · obtain ⟨⟨id, after⟩, fresh, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      obtain ⟨shape, _, _⟩ := LiftStartParams.new_val_shape fresh
      change after.blocks = entryBlocks ∧ after.fi = ready.fi ∧ after.ssa_of = ready.ssa_of
      rw [shape]
      exact ⟨sameBlocks, sameFi, sameNumbers⟩
    · obtain rfl := Result.ok_injective stepped
      intro first names equal
      simp only [LiftLiteral.entryParameters, Prod.mk.injEq] at equal
      obtain ⟨-, -, -, -, info, -, -, -, -, -, -, -, -, -, -, rowsEq, -, numbersEq, -, -, -, -, -⟩ := equal
      exact ⟨rowsEq.symm.trans sameBlocks, info.symm.trans (by rw [sameFi]), numbersEq.symm.trans sameNumbers⟩
  obtain ⟨paramsBlocks, paramsInfo, paramsNumbers⟩ := paramsShape
  -- installing the parameters keeps the entry row blank and leaves no block numbered
  unfold LiftLiteral.installEntryParams at installed
  obtain ⟨copied, _, installed⟩ := (bind_eq_ok _ _ _).mp installed
  obtain ⟨⟨row, put⟩, opened, installed⟩ := (bind_eq_ok _ _ _).mp installed
  obtain ⟨openInside, rowEq, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ opened
  obtain ⟨numbers, resized, installed⟩ := (bind_eq_ok _ _ _).mp installed
  obtain rfl := Result.ok_injective installed
  have beforeBlank : Blank (params.blocks.set (UScalar.cast .Usize (UScalar.cast .U32
      (alloc.vec.Vec.len ready.blocks))) { row with params := copied }).val := by
    rw [alloc.vec.Vec.set_val_eq]
    refine blank_set_params ?_ _ _ (by rw [rowEq]; exact List.getElem?_eq_getElem openInside) _
    rw [paramsBlocks, entryRows]
    intro r member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨rfl, rfl⟩
  have beforeWidth : (params.blocks.set (UScalar.cast .Usize (UScalar.cast .U32
      (alloc.vec.Vec.len ready.blocks))) { row with params := copied }).val.length = 1 := by
    simp [alloc.vec.Vec.set_val_eq, paramsBlocks, entryRows]
  have unset : ∀ id ∈ numbers.val, id = ssa.program.NONE := by
    unfold alloc.vec.Vec.resize at resized
    have empty : params.ssa_of.val = [] := by rw [paramsNumbers, numbersEmpty]
    split at resized
    · obtain rfl := Result.ok_injective resized
      intro id member
      simp only [alloc.vec.Vec.from_val, empty, List.resize, List.take_nil, List.nil_append, List.length_nil,
        Nat.sub_zero, ge_iff_le, Nat.zero_le, ite_true, List.mem_replicate] at member
      exact member.2
    · obtain ⟨value, cloned, resized⟩ := (bind_eq_ok _ _ _).mp resized
      obtain rfl := Result.ok_injective resized
      have same : value = ssa.program.NONE := (Result.ok_injective cloned).symm
      intro id member
      simp only [alloc.vec.Vec.from_val, empty, List.resize, List.take_nil, List.nil_append, List.length_nil,
        Nat.sub_zero, ge_iff_le, Nat.zero_le, ite_true, List.mem_replicate] at member
      exact member.2.trans same
  have schedule := schedule_blank beforeBlank (le_of_eq beforeWidth.symm)
    (fun _ id member present => absurd (unset id member) present) planned
  obtain ⟨schedBlank, _, schedWidth, _, schedFresh, schedFi⟩ := schedule
  -- the entry jump
  obtain ⟨blocks', regs', cur', label, target, args', started, labelRun, targetRun, finished⟩ := jump
  simp only [ssa.lift.start_entry, lift, bind_ok] at started
  obtain ⟨⟨erow, eput⟩, eopened, started⟩ := (bind_eq_ok _ _ _).mp started
  obtain ⟨einstrs, epushed, started⟩ := (bind_eq_ok _ _ _).mp started
  obtain ⟨_, _, started⟩ := (bind_eq_ok _ _ _).mp started
  obtain ⟨rfl, -, rfl⟩ := Prod.mk.inj (Result.ok_injective started) |>.imp_right Prod.mk.inj
  unfold Slice.index_mut_usize at eopened
  obtain ⟨picked, read, eopened⟩ := (bind_eq_ok _ _ _).mp eopened
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eopened)
  obtain ⟨pickInside, pickEq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
  have entryIndex : (UScalar.cast .Usize (UScalar.cast .U32 (alloc.vec.Vec.len ready.blocks))).val = 0 := by
    rw [BeamcProofs.Ssa.cast_usize]; exact entryZero
  have startShape : start.ssa_of = scheduled.ssa_of ∧ start.label_block = scheduled.label_block := by
    simp only [FnLift.terminate, lift, bind_ok] at finished
    obtain ⟨_, _, finished⟩ := (bind_eq_ok _ _ _).mp finished
    obtain rfl := Result.ok_injective finished
    exact ⟨rfl, rfl⟩
  -- the label after `func_info` names a block other than block 0
  obtain ⟨x, xAt, targetAt, targetPresent⟩ := target_shape targetRun
  change scheduled.label_block.val[_]? = some x at xAt
  have pickedBlank := schedBlank picked (by
    have : picked ∈ (alloc.vec.Vec.deref scheduled.blocks).val := by rw [pickEq]; exact List.getElem_mem _
    simpa only [BeamcProofs.Ssa.deref_val] using this)
  have einstrsEq : einstrs.val = [.RedsCheck 1#u32] := by
    rw [push_ok _ _ _ epushed, pickedBlank.1]; rfl
  simp only [FnLift.terminate, lift, bind_ok, LiftLiteral.entryWithRegisters] at finished
  obtain ⟨⟨rows, current⟩, ended, finished⟩ := (bind_eq_ok _ _ _).mp finished
  obtain rfl := Result.ok_injective finished
  have insideSet : (UScalar.cast .U32 (alloc.vec.Vec.len ready.blocks)).val <
      (Slice.set (alloc.vec.Vec.deref scheduled.blocks) (UScalar.cast .Usize (UScalar.cast .U32
        (alloc.vec.Vec.len ready.blocks))) { picked with instrs := einstrs }).val.length := by
    rw [Slice.set_val_eq, List.length_set]
    have := pickInside
    rw [BeamcProofs.Ssa.cast_usize] at this
    exact this
  obtain ⟨out, termRun, outShape⟩ := BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec _ _
    (.Jump target args') insideSet
  have ended' : ssa.lift.terminate_block (Slice.set (alloc.vec.Vec.deref scheduled.blocks)
      (UScalar.cast .Usize (UScalar.cast .U32 (alloc.vec.Vec.len ready.blocks))) { picked with instrs := einstrs })
      (some (UScalar.cast .U32 (alloc.vec.Vec.len ready.blocks))) (.Jump target args') = ok (rows, current) := ended
  rw [termRun] at ended'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ended')
  refine ⟨entryZero, rfl, ?_, target, args', { picked with instrs := einstrs, term := .Jump target args' }, ?_,
    einstrsEq, rfl⟩
  · intro small b id found present
    have sameLength : (Slice.set (alloc.vec.Vec.deref scheduled.blocks) (UScalar.cast .Usize (UScalar.cast .U32
        (alloc.vec.Vec.len ready.blocks))) { picked with instrs := einstrs }).val.length =
        scheduled.blocks.val.length := by
      rw [Slice.set_val_eq, List.length_set, BeamcProofs.Ssa.deref_val]
    have outLength : out.val.length = scheduled.blocks.val.length := by
      rw [outShape, List.length_set, sameLength]
    exact schedFresh (by have := small; change out.val.length < _ at this; omega) id
      (List.mem_of_getElem? (by rw [← startShape.1]; exact found)) present
  · show out.val[0]? = _
    rw [← entryZero, outShape, List.getElem?_set_self insideSet]
    simp only [Slice.set_val_eq, BeamcProofs.Ssa.cast_usize, List.getElem_set_self]

end BeamcProofs.Sim.BeamToSsa.LiftF0Rows
