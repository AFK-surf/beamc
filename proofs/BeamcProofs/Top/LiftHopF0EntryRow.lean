import BeamcProofs.Sim.BeamToSsa.LiftF0Rows
import BeamcProofs.Opt.Extracted.LiftEmission
import BeamcProofs.Sim.BeamToSsa.LiftHandlerAnalysis

/-! **The synthetic entry row (Front C, G2b).** After the production `lift_all` prefix the schedule
start holds, at row 0, the synthetic entry: one reduction check and the jump with the formal
arguments to the block of the label after `func_info`; no block is numbered to row 0. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Rows

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok)
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post post_loop flow)

/-- The entry schedule keeps row 0 (while the rows fit a block number): it only appends rows and
sets the parameters of the new ones. -/
theorem schedule_entry_row {before scheduled : FnLift} {nb : Usize} {total : U32}
    (entryRow : 1 ≤ before.blocks.val.length)
    (run : LiftLiteral.entrySchedule before nb total 0#usize = ok (LiftLiteral.entryScheduleFields scheduled))
    (small : scheduled.blocks.val.length < 2 ^ 32) :
    scheduled.blocks.val[0]? = before.blocks.val[0]? := by
  change loop (LiftLiteral.entryScheduleBody nb total) (LiftLiteral.entryScheduleCursor before 0#usize) = _ at run
  have result := post_loop (body := LiftLiteral.entryScheduleBody nb total)
    (invariant := fun c => 1 ≤ c.2.2.2.2.2.2.2.2.2.2.1.val.length ∧
      (c.2.2.2.2.2.2.2.2.2.2.1.val.length < 2 ^ 32 →
        c.2.2.2.2.2.2.2.2.2.2.1.val[0]? = before.blocks.val[0]?))
    (property := fun c => 1 ≤ c.2.2.2.2.2.2.2.2.2.2.1.val.length ∧
      (c.2.2.2.2.2.2.2.2.2.2.1.val.length < 2 ^ 32 →
        c.2.2.2.2.2.2.2.2.2.2.1.val[0]? = before.blocks.val[0]?))
    (start := LiftLiteral.entryScheduleCursor before 0#usize)
    ⟨entryRow, fun _ => rfl⟩ ?_ _ run
  · exact result.2 small
  rintro ⟨v, i, fi, l, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, o, v12, index⟩ held step stepped
  change 1 ≤ v7.val.length ∧ (v7.val.length < 2 ^ 32 → v7.val[0]? = before.blocks.val[0]?) at held
  obtain ⟨nonempty, row0⟩ := held
  dsimp only [LiftLiteral.entryScheduleBody] at stepped
  unfold FnLift.lift_all_loop1.body at stepped
  split at stepped
  · obtain ⟨slot, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    by_cases reachable : core.option.Option.is_some slot = true
    · simp only [ite_eq_left reachable, lift, bind_ok] at stepped
      obtain ⟨⟨id, made⟩, newBlock, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨⟨_, numbered⟩, opening, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨⟨live, regs, params⟩, allocated, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨⟨row, put⟩, opened, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨next, nextRun, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      have liveShape := live_shape allocated
      obtain ⟨openInside, rowEq, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ opened
      obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ opening
      unfold FnLift.new_block at newBlock
      simp only [lift, bind_ok] at newBlock
      obtain ⟨blocks, pushed, newBlock⟩ := (bind_eq_ok _ _ _).mp newBlock
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective newBlock)
      have appended := push_ok _ _ _ pushed
      clear stepped
      have liveBlocks : live.blocks = blocks := by rw [liveShape]
      have size : blocks.val.length = v7.val.length + 1 := by
        rw [appended, List.length_append, List.length_singleton]
      change 1 ≤ (live.blocks.set _ _).val.length ∧
        ((live.blocks.set _ _).val.length < 2 ^ 32 → (live.blocks.set _ _).val[0]? = before.blocks.val[0]?)
      simp only [alloc.vec.Vec.set_val_eq, List.length_set, liveBlocks, size]
      refine ⟨by omega, fun fits => ?_⟩
      rw [List.getElem?_set_ne ?_, appended, List.getElem?_append_left (by omega)]
      · exact row0 (by omega)
      · rw [BeamcProofs.Ssa.cast_usize, UScalar.cast_val_eq]
        have length : (alloc.vec.Vec.len v7).val = v7.val.length := by simp
        rw [length, Nat.mod_eq_of_lt (by simp; omega)]
        omega
    · simp only [ite_eq_right reachable] at stepped
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨next, nextRun, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      exact ⟨nonempty, row0⟩
  · obtain rfl := Result.ok_injective stepped
    exact ⟨nonempty, row0⟩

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
      start.blocks.val[0]? = some row ∧ row.instrs.val = [.RedsCheck 1#u32] ∧ row.term = .Jump target args' ∧
      ∃ (blocks' : Slice ssa.SsaBlock) (regs' : Slice (Option ssa.ValId)) (cur' : Option U32) (label : U32),
        ssa.lift.start_entry (alloc.vec.Vec.deref scheduled.blocks) (alloc.vec.Vec.deref scheduled.regs)
          scheduled.cur entry (alloc.vec.Vec.deref args) = ok (blocks', regs', cur') ∧
        LiftLiteral.readEntryLabel input scheduled.fi.info_idx = ok label ∧
        FnLift.target (LiftLiteral.entryWithRegisters scheduled blocks' regs' cur') input label
          scheduled.fi.info_idx = ok (.Ok (target, args')) ∧
        scheduled.fi.info_idx = ready.fi.info_idx ∧ start.ssa_of = scheduled.ssa_of ∧
        start.label_block = scheduled.label_block ∧ start.lay = scheduled.lay ∧
        (∀ (r : Nat) (blk : ssa.SsaBlock), r ≠ 0 → start.blocks.val[r]? = some blk → blk.instrs.val = []) ∧
        (start.blocks.val.length < 2 ^ 32 → row.params = args) := by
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
  obtain ⟨copied, cloned, installed⟩ := (bind_eq_ok _ _ _).mp installed
  have copiedEq : copied = args := by
    rw [LiftEmissionGrowth.clone_names] at cloned
    exact (Result.ok_injective cloned).symm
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
  have startedRun := started
  have targetRun' := targetRun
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
  have startShape : start.ssa_of = scheduled.ssa_of ∧ start.label_block = scheduled.label_block ∧
      start.lay = scheduled.lay := by
    simp only [FnLift.terminate, lift, bind_ok] at finished
    obtain ⟨_, _, finished⟩ := (bind_eq_ok _ _ _).mp finished
    obtain rfl := Result.ok_injective finished
    exact ⟨rfl, rfl, rfl⟩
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
    einstrsEq, rfl, _, _, _, label, startedRun, labelRun, targetRun', by rw [schedFi]; exact paramsInfo,
    startShape.1, startShape.2.1, startShape.2.2, ?_, ?_⟩
  rotate_left 2
  pick_goal 2
  · intro small
    show picked.params = args
    have outLength : out.val.length = scheduled.blocks.val.length := by
      rw [outShape, List.length_set, Slice.set_val_eq, List.length_set, BeamcProofs.Ssa.deref_val]
    have kept := schedule_entry_row (by rw [beforeWidth]) planned (by
      change out.val.length < _ at small; omega)
    have pickAt : scheduled.blocks.val[0]? = some picked := by
      rw [pickEq]
      have idx : (UScalar.cast .Usize (UScalar.cast .U32 (alloc.vec.Vec.len ready.blocks))).val = 0 := by
        rw [BeamcProofs.Ssa.cast_usize]; exact entryZero
      simp only [idx, BeamcProofs.Ssa.deref_val]
      exact List.getElem?_eq_getElem _
    rw [pickAt, alloc.vec.Vec.set_val_eq] at kept
    have idx' : (UScalar.cast .Usize (UScalar.cast .U32 (alloc.vec.Vec.len ready.blocks))).val = 0 := by
      rw [BeamcProofs.Ssa.cast_usize]; exact entryZero
    rw [idx', List.getElem?_set_self (by rw [paramsBlocks, entryRows]; simp)] at kept
    rw [← copiedEq]
    exact (congrArg ssa.SsaBlock.params (Option.some.inj kept))
  · intro r blk ne at'
    change out.val[r]? = some blk at at'
    have idx0 : (UScalar.cast .U32 (alloc.vec.Vec.len ready.blocks)).val = 0 := entryZero
    rw [outShape, List.getElem?_set_ne (by omega), Slice.set_val_eq,
      List.getElem?_set_ne (by rw [BeamcProofs.Ssa.cast_usize]; omega)] at at'
    have member : blk ∈ (alloc.vec.Vec.deref scheduled.blocks).val := List.mem_of_getElem? at'
    simp only [BeamcProofs.Ssa.deref_val] at member
    exact (schedBlank blk member).1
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

/-- `FnLift.target` names the label's block, its row number and the edge arguments into it. -/
theorem target_edge {t : FnLift} {input : LiftInput} {label : U32} {at' : Usize} {target : U32}
    {args : alloc.vec.Vec ssa.ValId}
    (run : FnLift.target t input label at' = ok (.Ok (target, args))) :
    ∃ b : Usize, BeamcProofs.Sim.BeamToSsa.LiftHandlerAnalysis.LabelBlock t label b ∧ t.ssa_of.val[b.val]? = some target ∧
      target ≠ ssa.program.NONE ∧ FnLift.edge_args t input b none at' = ok (.Ok args) := by
  unfold FnLift.target at run
  obtain ⟨r, blockRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases r with val | _
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨i, iRun, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    · rename_i present
      obtain ⟨r1, edgeRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨cf1, cf1Run, run⟩ := (bind_eq_ok _ _ _).mp run
      rcases r1 with val1 | _
      · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
        obtain rfl := Result.ok_injective cf1Run
        reduce_at run
        have same := Result.ok_injective run
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at same
        obtain ⟨rfl, rfl⟩ := same
        obtain ⟨iInside, iEq⟩ := vidx_ok _ _ _ iRun
        refine ⟨val, (BeamcProofs.Sim.BeamToSsa.LiftHandlerAnalysis.block_of_label_ok blockRun).1, ?_, present, edgeRun⟩
        rw [iEq]
        exact List.getElem?_eq_getElem iInside
      · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
        obtain rfl := Result.ok_injective cf1Run
        reduce_at run
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

/-- The synthetic entry row's successors include its jump target. -/
theorem entry_row_successor {b : ssa.SsaBlock} {target : U32} {args : alloc.vec.Vec ssa.ValId}
    (instrs : b.instrs.val = [.RedsCheck 1#u32]) (term : b.term = .Jump target args) :
    ∃ edges, ssa.verify.block_succs b (alloc.vec.Vec.new U32) = ok edges ∧ target ∈ edges.val := by
  have l1 : (alloc.vec.Vec.len b.instrs).val = 1 := by
    have h := alloc.vec.Vec.len_val b.instrs
    simp only [alloc.vec.Vec.length, instrs] at h
    simpa using h
  have get0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) b.instrs 0#usize =
      ok (.RedsCheck 1#u32) := by
    rw [alloc.vec.Vec.index_slice_index]
    unfold alloc.vec.Vec.index_usize
    simp [instrs]
  have increment : (0#usize : Usize) + 1#usize = ok 1#usize := by
    obtain ⟨sum, added, value⟩ :=
      (BeamcProofs.Ssa.spec_iff_ok _ _).mp
        (UScalar.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have equal : sum = 1#usize := UScalar.eq_of_val_eq value
    simpa only [equal] using added
  obtain ⟨ts, pushedTs, tsVal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (alloc.vec.Vec.push_spec (alloc.vec.Vec.new (ssa.BlockId × Usize)) (target, alloc.vec.Vec.len args)
      (by simp; scalar_tac))
  obtain ⟨es, pushedEs, esVal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (alloc.vec.Vec.push_spec (alloc.vec.Vec.new U32) target (by simp; scalar_tac))
  have ts0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (ssa.BlockId × Usize)) ts 0#usize =
      ok (target, alloc.vec.Vec.len args) := by
    rw [alloc.vec.Vec.index_slice_index]
    unfold alloc.vec.Vec.index_usize
    simp [tsVal]
  have tsLen : (alloc.vec.Vec.len ts).val = 1 := by
    have h := alloc.vec.Vec.len_val ts
    simp only [alloc.vec.Vec.length, tsVal] at h
    simpa using h
  unfold ssa.verify.block_succs ssa.verify.block_succs_loop0
  rw [loop]
  simp only [ssa.verify.block_succs_loop0.body]
  rw [if_pos (by scalar_tac)]
  simp only [get0, bind_ok, ssa.verify.instr_edge]
  simp only [increment, bind_ok]
  rw [loop]
  dsimp only
  rw [if_neg (by simp [instrs])]
  simp only [bind_ok, term, ssa.verify.term_succs, ssa.verify.block_succs_loop1]
  simp only [Aeneas.Std.uncurry_apply_pair]
  simp only [pushedTs, bind_ok]
  rw [loop]
  simp only [ssa.verify.block_succs_loop1.body]
  rw [if_pos (by scalar_tac)]
  simp only [ts0, bind_ok, Aeneas.Std.uncurry_apply_pair]
  simp only [pushedEs, bind_ok, increment]
  rw [loop]
  simp only [ssa.verify.block_succs_loop1.body]
  rw [if_neg (by scalar_tac)]
  simp [esVal]

/-- **The entry label's block enters with no handler.** `handler_analysis` propagates the empty
stack to the block of the label after `func_info`; the analysis never overwrites a recorded stack. -/
theorem analysis_entry {self fin : FnLift} {input : LiftInput}
    (fresh : self.entry_state.val = []) (width : self.bstart.val.length ≤ U32.max)
    (run : FnLift.handler_analysis self input = ok (.Ok (), fin))
    {label : U32} (read : LiftLiteral.readEntryLabel input self.fi.info_idx = ok label) :
    ∃ t, BeamcProofs.Sim.BeamToSsa.LiftHandlerAnalysis.LabelBlock self label t ∧
      ∃ st : BeamcProofs.Sim.BeamToSsa.LiftHandlerAnalysis.Stack,
        BeamcProofs.Sim.BeamToSsa.LiftHandlerAnalysis.Recorded fin t.val st ∧ st.val = [] := by
  open BeamcProofs.Sim.BeamToSsa.LiftHandlerAnalysis in
  unfold FnLift.handler_analysis at run
  obtain ⟨v, resize, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v', resized, vVal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (alloc.vec.Vec.resize_spec (core.option.Option.Insts.CoreCloneClone
      (core.clone.CloneallocvecVec (BuiltinClone (U32 × U32 × Bool)))) self.entry_state
      (alloc.vec.Vec.len self.bstart) none (by
        simp [core.option.Option.Insts.CoreCloneClone.clone]))
  obtain rfl := Result.ok_injective (resize.symm.trans resized)
  rw [fresh] at vVal
  let start : FnLift := { self with entry_state := v }
  have startWidth : start.entry_state.val.length ≤ U32.max := by
    change v.val.length ≤ U32.max
    rw [vVal]
    simpa [List.resize] using width
  have empty : ∀ b st, ¬Recorded start b st := by
    intro b st held
    change v.val[b]? = some (some st) at held
    rw [vVal] at held
    simp [List.resize, List.getElem?_replicate] at held
  have listed0 : Listed start (alloc.vec.Vec.new U32) := fun b st held => (empty b st held).elim
  have pending0 : Pending start (alloc.vec.Vec.new U32) := fun j w at' => by simp at at'
  obtain ⟨⟨r, self1, work⟩, first, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨keeps1, _⟩ := propagate_keeps (by simp [U32.max]) first
  have frozen1 : self1 = { start with entry_state := self1.entry_state } := keeps1.grows.frozen
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
    simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨i, iRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨bi, biRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨ba, baRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨i1, i1Run, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [lift, bind_ok] at run
    have fiEq : self1.fi = self.fi := by rw [frozen1]
    have labelEq : label = UScalar.cast .U32 i1 := by
      unfold LiftLiteral.readEntryLabel at read
      rw [← fiEq, iRun, bind_ok, biRun, bind_ok, baRun, bind_ok, i1Run, bind_ok] at read
      exact (Result.ok_injective read).symm
    subst labelEq
    obtain ⟨result, blockRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases result with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok target =>
      simp only [bind_ok] at run
      obtain ⟨⟨r2, self2, work2⟩, second, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨named, small⟩ := block_of_label_ok blockRun
      obtain ⟨keeps2, recorded⟩ := propagate_keeps small second
      cases r2 with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok _ =>
        simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at run
        have keeps := keeps1.trans keeps2
        have width2 : self2.entry_state.val.length ≤ U32.max := by
          rw [keeps.grows.width]; exact startWidth
        obtain ⟨grows, _⟩ := worklist_facts width2 (keeps.listed listed0) (keeps.pending pending0)
          (fun j w low _ => absurd low (by simp)) run
        have namedSelf : LabelBlock self (UScalar.cast .U32 i1) target := by
          obtain ⟨number, at', ne, eq⟩ := named
          refine ⟨number, ?_, ne, eq⟩
          have lb : self1.label_block = self.label_block := by rw [frozen1]
          rw [lb] at at'
          exact at'
        exact ⟨target, namedSelf, _, grows.kept _ _ (recorded rfl), rfl⟩

end BeamcProofs.Sim.BeamToSsa.LiftF0Rows
