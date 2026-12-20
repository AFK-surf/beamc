import BeamcProofs.Sim.BeamToSsa.LiftF0Start
import BeamcProofs.Opt.FullPassSound.TypedRegs

/-! # F0 rows of the lifter

For a function of the F0 fragment (`F0Function`: F0 opcodes, `move` from an
x register or an immediate, `func_info` once, between a leading label and the
entry label), the production `lift_function` output

* has only F0 rows (`lift_function_f0_rows`) and F0 terminators (`lift_function_f0_terms`); the
  only `Raise` is `func_info`'s `function_clause` row, class `error`, kept by
  `compact_and_mark_loops` when a clause that does not match jumps to it (`REFERENCE-F0-RAISE`).

The premises are the shape `scan_functions` and `validate_module` give every
decoded function; without the entry label right after `func_info` the entry
jump can land on the raise row (`move {integer,1} x0` after `func_info` of
label 1), and without the `move` restriction the lifter emits `ConstLiteral`. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Rows

set_option maxHeartbeats 3000000
set_option maxRecDepth 2048

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput lift_function)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok)
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post)
open BeamcProofs.Sim.BeamToSsa.LiftF0Compact (F0Emit F0TermOk RowsOk)
open BeamcProofs.Sim.BeamToSsa.LiftF0Split (Boundaries EntryLabeled opAt)

variable {direct made : ssa.FuncId → Nat → Prop}

/-- The shape of an F0 function in its module, as `scan_functions` and
`validate_module` give it. -/
structure F0Function (m : beam.BeamModule) (info : ssa.program.FuncInfo) : Prop where
  code : ∀ ins ∈ m.code.val, LiftAdmit.Admitted ins
  noLabel : ∀ p, info.start.val < p → p ≤ info.info_idx.val → opAt m.code p ≠ some beam.opcodes.OP_LABEL
  entryLabel : opAt m.code (info.info_idx.val + 1) = some beam.opcodes.OP_LABEL
  order : info.start.val < info.info_idx.val ∧ info.info_idx.val + 1 < info.end.val
  fits : info.end.val + 2 < 2 ^ 32
  infoOnly : ∀ (i : Nat) ins, info.start.val ≤ i → i < info.end.val → m.code.val[i]? = some ins →
    ins.opcode = 2#u16 → i = info.info_idx.val
  /-- Between the leading label and `func_info` only line annotations (`range_ok`): the head block
  lifts nothing that opens a block before `func_info` raises. -/
  headLines : ∀ (i : Nat) ins, info.start.val < i → i < info.info_idx.val → m.code.val[i]? = some ins →
    LineOp ins.opcode

/-! ## The entry jump -/

theorem target_shape {t : FnLift} {input : LiftInput} {label : U32} {at' : Usize} {target : U32}
    {args : alloc.vec.Vec ssa.ValId}
    (run : FnLift.target t input label at' = ok (.Ok (target, args))) :
    ∃ x : U32, t.label_block.val[(UScalar.cast .Usize label).val]? = some x ∧
      t.ssa_of.val[x.val]? = some target ∧ target ≠ ssa.program.NONE := by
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
      obtain ⟨r1, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨cf1, cf1Run, run⟩ := (bind_eq_ok _ _ _).mp run
      rcases r1 with val1 | _
      · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
        obtain rfl := Result.ok_injective cf1Run
        reduce_at run
        have same := Result.ok_injective run
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at same
        obtain ⟨rfl, rfl⟩ := same
        -- the block of the label
        unfold FnLift.block_of_label at blockRun
        split at blockRun
        · obtain ⟨_, _, blockRun⟩ := (bind_eq_ok _ _ _).mp blockRun
          cases Result.ok_injective blockRun
        · simp only [lift, bind_ok] at blockRun
          split at blockRun
          · obtain ⟨_, _, blockRun⟩ := (bind_eq_ok _ _ _).mp blockRun
            cases Result.ok_injective blockRun
          · obtain ⟨i3, i3Run, blockRun⟩ := (bind_eq_ok _ _ _).mp blockRun
            split at blockRun
            · obtain ⟨_, _, blockRun⟩ := (bind_eq_ok _ _ _).mp blockRun
              cases Result.ok_injective blockRun
            · obtain ⟨i5, i5Run, blockRun⟩ := (bind_eq_ok _ _ _).mp blockRun
              have value := Result.ok_injective blockRun
              simp only [core.result.Result.Ok.injEq] at value
              subst value
              obtain ⟨i5Inside, i5Eq⟩ := vidx_ok _ _ _ i5Run
              obtain ⟨iInside, iEq⟩ := vidx_ok _ _ _ iRun
              refine ⟨i5, by rw [i5Eq]; exact List.getElem?_eq_getElem i5Inside, ?_, present⟩
              rw [iEq, ← BeamcProofs.Ssa.cast_usize i5]
              exact List.getElem?_eq_getElem iInside
      · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
        obtain rfl := Result.ok_injective cf1Run
        reduce_at run
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

/-- A label read as `u64` and narrowed to `u32` names the same label-table
entry when the wide one is a valid index into a table of 32-bit size. -/
theorem label_cast {v : U64} (small : (UScalar.cast .Usize v).val < 2 ^ 32) :
    (UScalar.cast .Usize (UScalar.cast .U32 v)).val = (UScalar.cast .Usize v).val := by
  simp only [UScalar.cast_val_eq] at small ⊢
  rcases System.Platform.numBits_eq with bits | bits <;>
    simp only [UScalarTy.Usize_numBits_eq, UScalarTy.U32_numBits_eq, bits] at small ⊢ <;> omega

/-! ## No handler in F0 code -/

/-- **The handler analysis of an F0 function records only empty stacks.** Every recorded row was
pushed by a `try` (104) or `catch` (62) of the module (`LiftHandlerOrigin.handler_analysis_ok`),
and F0 code has neither. -/
theorem prepared_no_handlers {input : LiftInput} {info : ssa.program.FuncInfo} {ready : FnLift}
    (prepared : LiftFunction.Prepared input info ready) (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Admitted ins) :
    ∀ (k : Nat) st, ready.entry_state.val[k]? = some (some st) → st.val = [] := by
  obtain ⟨labels, split, layout, effects, pruned, handlers, _, splitRun, layoutRun, effectsRun, pruneRun,
    handlerRun, liveRun⟩ := prepared
  have splitEntries : split.entry_state = (alloc.vec.Vec.new _ : alloc.vec.Vec (Option LiftHandlerOrigin.Rows)) := by
    unfold FnLift.split_blocks at splitRun
    obtain ⟨⟨_, _, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp splitRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have splitEffs : split.effs.val = [] := by
    unfold FnLift.split_blocks at splitRun
    obtain ⟨⟨_, _, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp splitRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have layoutShape := LiftEmissionGrowth.Worker.compute_layout_shape split input _ layoutRun
  have layoutEffs : layout.effs.val = [] := by rw [layoutShape]; exact splitEffs
  have effectsShape : effects = { layout with effs := effects.effs } := by
    unfold FnLift.compute_effects at effectsRun
    obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp effectsRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have pruneShape := LiftPreparedFrames.guard_pruning_frame pruneRun
  have fresh : pruned.entry_state.val = [] := by
    rw [pruneShape, effectsShape, layoutShape, splitEntries]
    rfl
  have recorded := LiftHandlerOrigin.handler_analysis_ok fresh
    (LiftHandlerOrigin.pushOk_of_computed layoutEffs effectsRun
      (LiftLiteral.guard_pruning_handler_effects pruneRun)) handlerRun
  have liveShape : ready = { handlers with live := ready.live } := by
    unfold FnLift.liveness at liveRun
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp liveRun
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [← Result.ok_injective run]
  intro k st held
  have rows := recorded k st (by
    unfold LiftHandlerAnalysis.Recorded
    rw [liveShape] at held
    exact held)
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r member
  obtain ⟨j, ins, _, atJ, op, _⟩ := rows r member
  have other := admitted_not_handler (code ins (List.mem_of_getElem? atJ))
  rcases op with o | o <;> (rw [o] at other; exact absurd other (by decide))

/-! ## `lift_all` -/

theorem lift_all_f0 {ready emitted : FnLift} {input : LiftInput}
    (blocksEmpty : ready.blocks.val = []) (numbersEmpty : ready.ssa_of.val = [])
    (bounds : Boundaries input.m.code ready.fi ready.bstart ready.bend ready.label_block)
    (labelsSmall : ready.label_block.val.length < 2 ^ 32) (fits : ready.fi.end.val + 2 < 2 ^ 32)
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Admitted ins) (calls : CallsDirect direct made input)
    (infoOnly : ∀ (i : Nat) ins, ready.fi.info_idx.val < i → i < ready.fi.end.val →
      input.m.code.val[i]? = some ins → ins.opcode ≠ 2#u16)
    (headLines : ∀ (i : Nat) ins, ready.fi.start.val < i → i < ready.fi.info_idx.val →
      input.m.code.val[i]? = some ins → LineOp ins.opcode)
    (infoAt : ∀ (i : Nat) ins, ready.fi.start.val ≤ i → i < ready.fi.end.val →
      input.m.code.val[i]? = some ins → ins.opcode = 2#u16 → i = ready.fi.info_idx.val)
    (noHandlers : ∀ (k : Nat) st, ready.entry_state.val[k]? = some (some st) → st.val = [])
    (run : FnLift.lift_all ready input = ok (.Ok (), emitted)) :
    ∃ avoid, avoid ≠ 0 ∧ RowsOk direct made avoid emitted.blocks.val := by
  obtain ⟨start, entry, initialized, params, args, before, scheduled, total, allocated, arguments, installed,
    planned, jump, _, walk⟩ := LiftLiteral.lift_all_start_run run
  have tables := LiftStartTables.lift_all_start_tables allocated arguments installed planned jump
  simp only [LiftStartTables.tables, Prod.mk.injEq] at tables
  obtain ⟨_, _, sameStarts, sameEnds, sameLabels, sameEntries, _⟩ := tables
  have numbersFit := LiftStartParams.schedule_numbers
    (LiftStartParams.entry_numbers allocated arguments installed numbersEmpty) planned
  obtain ⟨jumpNumbers, jumpWidth⟩ := LiftStartParams.entry_jump_numbers jump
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
  replace schedWidth : scheduled.blocks.val.length ≤ 1 + (alloc.vec.Vec.len ready.bstart).val := by
    have width := schedWidth
    change _ ≤ (params.blocks.set _ _).val.length + _ at width
    rw [beforeWidth] at width
    exact width
  have nbBound : (alloc.vec.Vec.len ready.bstart).val ≤ ready.fi.end.val := by
    have := bounds.count
    simpa using this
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
  change scheduled.ssa_of.val[x.val]? = some target at targetAt
  unfold LiftLiteral.readEntryLabel at labelRun
  obtain ⟨pc, pcRun, labelRun⟩ := (bind_eq_ok _ _ _).mp labelRun
  obtain ⟨instruction, instructionRun, labelRun⟩ := (bind_eq_ok _ _ _).mp labelRun
  obtain ⟨arg, argRun, labelRun⟩ := (bind_eq_ok _ _ _).mp labelRun
  obtain ⟨wide, wideRun, labelRun⟩ := (bind_eq_ok _ _ _).mp labelRun
  obtain rfl := Result.ok_injective labelRun
  have pcVal := add1_ok _ _ pcRun
  obtain ⟨insInside, insEq⟩ := vidx_ok _ _ _ instructionRun
  obtain ⟨argInside, argEq⟩ := vidx_ok _ _ _ argRun
  have infoSame : scheduled.fi.info_idx.val = ready.fi.info_idx.val := by
    rw [schedFi]
    exact congrArg UScalar.val paramsInfo
  obtain ⟨x0, x0At, x0Nonzero⟩ := bounds.entry instruction arg wide
    (by rw [← infoSame, ← pcVal, insEq]; exact List.getElem?_eq_getElem insInside)
    (by rw [argEq]; exact List.getElem?_eq_getElem argInside) wideRun
  have labelsSame : scheduled.label_block = ready.label_block := startShape.2.symm.trans sameLabels
  rw [← labelsSame] at x0At
  have castSame := label_cast (v := wide) (by
    have := (List.getElem?_eq_some_iff.mp x0At).1
    rw [labelsSame] at this
    omega)
  rw [castSame] at xAt
  obtain rfl : x = x0 := Option.some.inj (xAt.symm.trans x0At)
  have xPos : 1 ≤ x.val := by
    rcases Nat.eq_zero_or_pos x.val with zero | pos
    · exact absurd (UScalar.eq_of_val_eq (by simp [zero])) x0Nonzero
    · exact pos
  -- the avoided row: the number of block 0
  let avoid := (start.ssa_of.val[0]?.getD ssa.program.NONE).val
  have noneVal : ssa.program.NONE.val = 2 ^ 32 - 1 := by
    unfold ssa.program.NONE; simp [core.num.U32.MAX, U32.rMax]
  have schedSmall : scheduled.blocks.val.length < 2 ^ 32 := by omega
  have away : ∀ (k : Nat) y, 1 ≤ k → start.ssa_of.val[k]? = some y → y ≠ ssa.program.NONE → y.val ≠ avoid := by
    intro k y pos found present same
    rw [startShape.1] at found
    have avoidEq : avoid = (scheduled.ssa_of.val[0]?.getD ssa.program.NONE).val := by
      simp only [avoid, startShape.1]
    rw [avoidEq] at same
    cases first : scheduled.ssa_of.val[0]? with
    | none =>
      rw [first] at same
      exact present (UScalar.eq_of_val_eq same)
    | some z =>
      rw [first] at same
      have yz : y = z := UScalar.eq_of_val_eq same
      subst yz
      have distinct := (numbersFit (by rw [← jumpWidth]; omega)).2
      have := distinct k (List.getElem?_eq_some_iff.mp found).1 0 (List.getElem?_eq_some_iff.mp first).1
        (found.trans first.symm) (by rw [found]; exact fun h => present (Option.some.inj h))
      omega
  -- the rows before the block loop
  have rowsStart : Good direct made avoid start.blocks.val.length start := by
    have entryRows : RowsOk direct made avoid (LiftLiteral.entryWithRegisters scheduled
        (Slice.set (alloc.vec.Vec.deref scheduled.blocks) (UScalar.cast .Usize (UScalar.cast .U32
          (alloc.vec.Vec.len ready.blocks))) { picked with instrs := einstrs })
        regs' (some (UScalar.cast .U32 (alloc.vec.Vec.len ready.blocks)))).blocks.val := by
      change RowsOk direct made avoid (Slice.set _ _ _).val
      rw [Slice.set_val_eq, BeamcProofs.Ssa.deref_val]
      have blankRows : RowsOk direct made avoid scheduled.blocks.val := by
        intro k blk found
        obtain ⟨noInstrs, unreachable⟩ := schedBlank blk (List.mem_of_getElem? found)
        refine ⟨fun ins member => ?_, by rw [unreachable]; trivial⟩
        rw [noInstrs] at member
        cases member
      have pickedAt : scheduled.blocks.val[(UScalar.cast .Usize (UScalar.cast .U32
          (alloc.vec.Vec.len ready.blocks))).val]? = some picked := by
        have atPicked : (alloc.vec.Vec.deref scheduled.blocks).val[(UScalar.cast .Usize (UScalar.cast .U32
            (alloc.vec.Vec.len ready.blocks))).val]? = some picked := by
          rw [List.getElem?_eq_getElem pickInside, pickEq]
        simpa only [BeamcProofs.Ssa.deref_val] using atPicked
      refine rows_set_instrs blankRows pickedAt ?_ rfl
      intro ins member
      change ins ∈ einstrs.val at member
      rw [push_ok _ _ _ epushed] at member
      rcases List.mem_append.mp member with old | new
      · rw [(schedBlank picked (List.mem_of_getElem? pickedAt)).1] at old
        cases old
      · obtain rfl := List.mem_singleton.mp new
        trivial
    have good := terminate_good _ (.Jump target args')
      ⟨entryRows, le_refl _⟩ (fun _ _ => by trivial) _ finished
    exact ⟨good.1.1, le_refl _⟩
  -- the block loop
  have loopFacts : ∀ cursor, LiftCfgSim.FunctionEmissionSteps input (start, 0#usize) cursor →
      Good direct made avoid start.blocks.val.length cursor.1 ∧ Frame start cursor.1 := by
    intro cursor steps
    induction steps with
    | refl => exact ⟨rowsStart, Frame.refl _⟩
    | skip _ _ _ ih => exact ih
    | @emit state _ b _ pre _ lifted _ ih =>
      obtain ⟨good, frame⟩ := ih
      have entries : state.entry_state = ready.entry_state :=
        (LiftEmissionEffects.function_emission_frame pre).entries.trans sameEntries
      have facts : BlockFacts direct made avoid input state b := by
        refine ⟨code, calls, fun y found => ?_, fun k y pos found present => ?_,
          fun pos i p q ins atP atQ low high atIns => ?_, fun k st held => noHandlers k st (entries ▸ held),
          ⟨ready.fi.info_idx.val, fun _ i p q ins atP atQ low high atIns => ?_⟩⟩
        · rw [frame.1] at found
          simp only [avoid, found, Option.getD_some]
        · rw [frame.1] at found
          exact away k y pos found present
        · rw [frame.2.1, sameStarts] at atP
          rw [frame.2.2.1, sameEnds] at atQ
          exact infoOnly i ins (lt_trans (bounds.after_info _ p pos atP) low)
            (lt_of_lt_of_le high (bounds.ends_inside _ q atQ)) atIns
        · rw [frame.2.1, sameStarts] at atP
          rw [frame.2.2.1, sameEnds] at atQ
          have lowP := bounds.starts_low 0 p atP
          have highQ := bounds.ends_inside 0 q atQ
          exact ⟨fun before => headLines i ins (by omega) before atIns,
            fun isInfo => le_of_eq (infoAt i ins (by omega) (by omega) atIns isInfo)⟩
      have step := lift_block_f0 state input b good facts _ lifted
      exact ⟨step.1, frame.trans step.2⟩
  obtain ⟨⟨rowsOut, -⟩, _⟩ := loopFacts _ walk
  refine ⟨avoid, ?_, rowsOut⟩
  · intro zero
    cases first : start.ssa_of.val[0]? with
    | none =>
      have value : avoid = ssa.program.NONE.val := by simp only [avoid, first, Option.getD_none]
      rw [value, noneVal] at zero
      omega
    | some z =>
      simp only [avoid, first, Option.getD_some] at zero
      by_cases present : z = ssa.program.NONE
      · rw [present, noneVal] at zero
        omega
      · rw [startShape.1] at first
        have := schedFresh schedSmall z (List.mem_of_getElem? first) present
        omega

/-! ## `lift_function` -/

/-- The production lift of an F0 function: every row of the output is an F0
row and no block raises. The `func_info` raise row is unreachable from the
entry, so `compact_and_mark_loops` drops it. -/
theorem lift_function_f0 {prog : beam.BeamProgram} {ctx : ssa.program.ProgCtx} {lits : Slice ssa.LitNode}
    {fid : ssa.FuncId} {f : ssa.SsaFunction} {lits' : alloc.vec.Vec ssa.LitNode}
    (shape : ∀ info m, ctx.funcs.val[fid.val]? = some info → prog.modules.val[info.module.val]? = some m →
      F0Function m info)
    (calls : ∀ info m mc, ctx.funcs.val[fid.val]? = some info → prog.modules.val[info.module.val]? = some m →
      ctx.mods.val[info.module.val]? = some mc →
      CallsDirect direct made ⟨alloc.vec.Vec.deref ctx.atoms.names, ctx.extra, m, mc, lits⟩)
    (lifted : lift_function prog ctx lits fid = ok (.Ok (f, lits'))) :
    ∀ blk ∈ f.blocks.val, (∀ ins ∈ blk.instrs.val, F0Emit direct made ins) ∧ LiftF0Compact.F0TermOut direct blk.term := by
  obtain ⟨info, m, mc, atInfo, atModule, atMc, _, _, _, _, _, _, _, ready, emitted, prepared, emission,
    compacted, _, _⟩ := LiftFunction.lift_function_emission lifted
  have f0 := shape info m atInfo atModule
  obtain ⟨labels, split, labelRun, splitRun, blocksEmpty, numbersEmpty, sameStarts, sameEnds, sameLabels,
    sameFi, _⟩ := LiftF0Split.prepared_frame prepared
  obtain ⟨_, labelsWidth, bounds⟩ := LiftF0Split.split_boundaries
    (self := LiftFunction.initialState ⟨alloc.vec.Vec.deref ctx.atoms.names, ctx.extra, m, mc, lits⟩ info labels)
    (input := ⟨alloc.vec.Vec.deref ctx.atoms.names, ctx.extra, m, mc, lits⟩)
    ⟨rfl, rfl⟩ f0.noLabel f0.entryLabel f0.order (by have := f0.fits; change info.end.val < 2 ^ 32; omega) splitRun
  have resizeSpec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
    (UScalar.cast .Usize m.label_count) BeamcCore.Lift.ssa.program.NONE rfl
  rw [labelRun] at resizeSpec
  have labelsLength : labels.val.length = (UScalar.cast .Usize m.label_count).val := by
    have contents := (WP.spec_ok labels).mp resizeSpec
    simp [List.resize] at contents
    rw [contents]
    simp
  have labelsSmall : ready.label_block.val.length < 2 ^ 32 := by
    rw [sameLabels, labelsWidth]
    change labels.val.length < 2 ^ 32
    rw [labelsLength, UScalar.cast_val_eq]
    have := m.label_count.hBounds
    have := Nat.mod_le m.label_count.val (2 ^ UScalarTy.Usize.numBits)
    simp only [UScalarTy.U32_numBits_eq] at *
    omega
  rw [← sameStarts, ← sameEnds, ← sameLabels] at bounds
  change Boundaries m.code info ready.bstart ready.bend ready.label_block at bounds
  rw [← sameFi] at bounds
  -- the block-id bound comes once, from the final `ids_fit_u32` (blocks are only appended)
  have width : emitted.blocks.val.length < ssa.verify.NONE.val :=
    (LiftFunction.lengths_fit_of_lift_function lifted atInfo atModule atMc prepared emission).2.1
  obtain ⟨avoid, _, rows⟩ := lift_all_f0 blocksEmpty numbersEmpty bounds labelsSmall
    (by rw [sameFi]; exact f0.fits) f0.code (calls info m mc atInfo atModule atMc)
    (fun i ins after before atIns isInfo => by
      rw [sameFi] at after before
      have := f0.infoOnly i ins (by have := f0.order; omega) before atIns isInfo
      omega)
    (fun i ins low high atIns => by
      rw [sameFi] at low high; exact f0.headLines i ins low high atIns)
    (fun i ins low high atIns isInfo => by
      rw [sameFi] at low high ⊢; exact f0.infoOnly i ins low high atIns isInfo)
    (prepared_no_handlers prepared f0.code)
    emission
  exact LiftF0Compact.compacted_f0 width compacted rows

/-- The terminators of the lift of an F0 function: `Return`, `Jump`, `TailCallDirect`,
`TailCallBif`, `TailCallApply`, `Unreachable`, or the `func_info` block's `Raise` of class
`error`. -/
theorem lift_function_f0_terms {prog : beam.BeamProgram} {ctx : ssa.program.ProgCtx}
    {lits : Slice ssa.LitNode} {fid : ssa.FuncId} {f : ssa.SsaFunction} {lits' : alloc.vec.Vec ssa.LitNode}
    (shape : ∀ info m, ctx.funcs.val[fid.val]? = some info → prog.modules.val[info.module.val]? = some m →
      F0Function m info)
    (lifted : lift_function prog ctx lits fid = ok (.Ok (f, lits'))) :
    ∀ blk ∈ f.blocks.val, LiftF0Compact.F0TermOut (fun _ _ => True) blk.term :=
  fun blk member => (lift_function_f0 shape (fun _ _ _ _ _ _ => callsDirect_true _) lifted blk member).2

/-- (a) Every row of the lift of an F0 function is an F0 row, a non-tail direct call with no
exception edge (`call`, 4), a closure creation (`make_fun3`, 171), a non-tail closure call with
no exception edge (`call_fun` / `call_fun2`, 75 / 178), a module literal's constant
(`move {literal, i}`), a call of an `F0Prim` primitive with no exception edge (`nif_start`, 179),
or a cons head (`get_hd`, 162). -/
theorem lift_function_f0_rows {prog : beam.BeamProgram} {ctx : ssa.program.ProgCtx}
    {lits : Slice ssa.LitNode} {fid : ssa.FuncId} {f : ssa.SsaFunction} {lits' : alloc.vec.Vec ssa.LitNode}
    (shape : ∀ info m, ctx.funcs.val[fid.val]? = some info → prog.modules.val[info.module.val]? = some m →
      F0Function m info)
    (lifted : lift_function prog ctx lits fid = ok (.Ok (f, lits'))) :
    ∀ blk ∈ f.blocks.val, ∀ ins ∈ blk.instrs.val,
      BeamcProofs.SsaSym.F0Row ins ∨ (∃ dsts c args, ins = .CallDirect dsts c args none) ∨
        (∃ d c free, ins = .MakeFun d c free) ∨ (∃ d fn args, ins = .CallFun d fn args none) ∨
        (∃ d id, ins = .ConstLiteral d id) ∨
        (∃ d op args, ins = .Prim d op args none ∧ LiftF0Compact.F0Prim op) ∨ ∃ d src, ins = .ConsHead d src := by
  intro blk member ins inside
  have row := (lift_function_f0 (direct := fun _ _ => True) shape
    (fun _ _ _ _ _ _ => callsDirect_true _) lifted blk member).1 ins inside
  unfold BeamcProofs.SsaSym.F0Row
  cases ins <;> try simp only [F0Emit] at row
  all_goals first
    | exact .inl (.inl ⟨_, _, rfl⟩)
    | exact .inl (.inr (.inl ⟨_, _, rfl⟩))
    | exact .inl (.inr (.inr (.inl ⟨_, rfl⟩)))
    | exact .inl (.inr (.inr (.inr rfl)))
    | exact .inr (.inr (.inl ⟨_, _, _, rfl⟩))
    | exact .inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩))))
    | exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, rfl⟩)))))
    | (rename_i dsts c args exc
       cases exc
       · exact .inr (.inl ⟨dsts, c, args, rfl⟩)
       · simp only [F0Emit] at row)
    | (rename_i d fn args exc
       cases exc
       · exact .inr (.inr (.inr (.inl ⟨d, fn, args, rfl⟩)))
       · simp only [F0Emit] at row)
    | (rename_i d op args exc
       cases exc
       · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨d, op, args, rfl, row⟩)))))
       · simp only [F0Emit] at row)

end BeamcProofs.Sim.BeamToSsa.LiftF0Rows
