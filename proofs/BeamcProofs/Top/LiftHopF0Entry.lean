import BeamcProofs.Sim.BeamToSsa.LiftVisibleExports
import BeamcProofs.Top.LiftHopF0PlacedOrLabel
import BeamcProofs.Top.LiftHopF0EntryRow
import BeamcProofs.Sim.BeamToSsa.LiftPushed

/-! **`ENTRY-AGREE-F0` building blocks (Front C, G2b).** Every numbered block of a linked lift is
emitted on its schedule, so its start is an emission cursor (`LinkedLift.emits_block`). -/

open private LiftedRows from BeamcProofs.Sim.BeamToSsa.LiftProgram
open private placed_function_member from BeamcProofs.Sim.BeamToSsa.LiftSsaExt

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- **Schedule split.** A numbered block inside a function schedule is emitted on it: the
schedule reaches it, runs `lift_block` on it, and continues to its end. -/
theorem schedule_split {input : LiftInput} {s0 : FnLift × Usize} {fin : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input s0 fin) {b : Usize}
    (lo : s0.2.val ≤ b.val) (hi : b.val < fin.2.val)
    (numbered : ∃ id, s0.1.ssa_of.val[b.val]? = some id ∧ id ≠ BeamcCore.Lift.ssa.program.NONE) :
    ∃ (blockIn blockOut : FnLift) (next : Usize),
      LiftCfgSim.FunctionEmissionSteps input s0 (blockIn, b) ∧
      FnLift.lift_block blockIn input b = ok (.Ok (), blockOut) ∧ next.val = b.val + 1 ∧
      LiftCfgSim.FunctionEmissionSteps input (blockOut, next) fin := by
  induction steps with
  | refl => exact absurd hi (by omega)
  | @skip state b' next' prev none step ih =>
    have frame := (LiftEmissionEffects.function_emission_frame prev).numbers
    by_cases here : b.val = b'.val
    · exfalso
      obtain ⟨id, at0, ne⟩ := numbered
      change state.ssa_of = s0.1.ssa_of at frame
      rw [← frame, here] at at0
      rw [at0] at none
      exact ne (Option.some.inj none)
    · obtain ⟨blockIn, blockOut, next, pre, run, nextEq, post⟩ :=
        ih (by show b.val < b'.val; have h1 : b.val < next'.val := hi; omega)
      exact ⟨blockIn, blockOut, next, pre, run, nextEq, .skip post none step⟩
  | @emit state emitted b' next' prev named run step ih =>
    by_cases here : b.val = b'.val
    · have bEq : b = b' := UScalar.eq_of_val_eq here
      subst bEq
      exact ⟨state, emitted, next', prev, run, step, .refl⟩
    · obtain ⟨blockIn, blockOut, next, pre, run', nextEq, post⟩ :=
        ih (by show b.val < b'.val; have h1 : b.val < next'.val := hi; omega)
      exact ⟨blockIn, blockOut, next, pre, run', nextEq, .emit post named run step⟩

/-- **A numbered block of a linked lift starts an emission cursor.** -/
theorem LinkedLift.emits_block {core : ssa.SsaProgram} [ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {b : Usize} (hi : b.val < lifted.stop.val)
    (numbered : ∃ id, lifted.start.ssa_of.val[b.val]? = some id ∧ id ≠ BeamcCore.Lift.ssa.program.NONE) :
    ∃ (blockIn : FnLift) (start : FnLift × Usize) (blockOut : FnLift) (next : Usize),
      LiftCfgSim.FunctionEmissionSteps lifted.input (lifted.start, 0#usize) (blockIn, b) ∧
      LiftLiteral.BlockStarts blockIn b start ∧ lifted.emitsIn b start.2 start.1 ∧
      FnLift.lift_block blockIn lifted.input b = ok (.Ok (), blockOut) ∧ next.val = b.val + 1 ∧
      LiftCfgSim.FunctionEmissionSteps lifted.input (blockOut, next) (lifted.emitted, lifted.stop) := by
  obtain ⟨blockIn, blockOut, next, pre, run, nextEq, post⟩ :=
    schedule_split lifted.schedule (b := b) (by simp) hi numbered
  obtain ⟨start, finish, started, steps, last⟩ := LiftLiteral.block_start_emission run
  exact ⟨blockIn, start, blockOut, next, pre, started,
    ⟨next, blockIn, blockOut, start, finish, pre, run, nextEq, post, started, .refl, steps, last⟩, run, nextEq, post⟩

/-- `linked_lift` that also keeps the schedule start's synthetic entry. -/
theorem linked_lift_entry {core : ssa.SsaProgram}
    [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    {ctx : BeamcCore.Lift.ssa.program.ProgCtx}
    {lits : Slice ssa.LitNode} {id : ssa.FuncId} {locals : alloc.vec.Vec ssa.LitNode}
    {src : BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgSource} {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    (progNamed : BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf.prog core = some src)
    (prepared : BeamcCore.Lift.ssa.program.lift_prepare src.beam = ok (.Ok plan))
    (context : ctx = plan.ctx)
    (run : BeamcCore.Lift.ssa.lift.lift_function src.beam ctx lits id = ok (.Ok (f, locals)))
    (installed : f ∈ core.functions.val)
    -- the lift ran against the pool before this function and appended its literals unchanged
    -- (`LiftProgram.lift_program_functions_pooled`)
    (pooled : lits.val ++ locals.val <+: core.literals.val)
    (begun : plan.literals.val <+: lits.val) :
    ∃ lifted : LiftMixed.LinkedLift core f, ∃ (entry : U32) (initialized params : FnLift)
      (args : alloc.vec.Vec ssa.ValId) (before scheduled : FnLift) (total : U32),
      LiftLiteral.allocateEntryBlock lifted.ready = ok (entry, initialized) ∧
      FnLift.lift_all_loop0 initialized (alloc.vec.Vec.with_capacity ssa.ValId
        (UScalar.cast .Usize initialized.fi.arity)) 0#u32 = ok (LiftLiteral.entryParameters params args) ∧
      LiftLiteral.installEntryParams params entry args (alloc.vec.Vec.len lifted.ready.bstart) = ok before ∧
      LiftLiteral.entrySchedule before (alloc.vec.Vec.len lifted.ready.bstart) total 0#usize =
        ok (LiftLiteral.entryScheduleFields scheduled) ∧
      LiftLiteral.EntryJump lifted.input entry args scheduled lifted.start ∧
      lifted.stop = alloc.vec.Vec.len lifted.ready.bstart ∧
      ∃ info, plan.ctx.funcs.val[f.id.val]? = some info ∧ lifted.ready.fi = info ∧
        src.beam.modules.val[info.module.val]? = some lifted.input.m := by
  obtain ⟨info, m, mc, infoAt, moduleAt, contextAt, sameId, _, _, _, _, _, _, ready, emitted, prepared', all, compact, types, pushed⟩ :=
    LiftFunction.lift_function_emission run
  obtain ⟨values, rows, literals⟩ :=
    LiftFunction.lengths_fit_of_lift_function run infoAt moduleAt contextAt prepared' all
  obtain ⟨_, _, _, _, _, _, _, _, _, readyFi, _⟩ := LiftF0Split.prepared_frame prepared'
  obtain ⟨start, named, slots, effects, tables, schedule, numbers, entry, initialized, params, args, before,
    scheduled, total, allocated, arguments, installedParams, planned, jump⟩ :=
    LiftStartParams.lift_all_start_entry all (LiftStartParams.prepared_named prepared')
      (LiftStartParams.prepared_slots prepared') (LiftStartParams.prepared_numbers prepared')
  obtain ⟨_, _, _, _, blocksEmpty, numbersEmpty, _, _, _, _, _⟩ := LiftF0Split.prepared_frame prepared'
  obtain ⟨_, startCur, freshIds, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, blankRows, _⟩ :=
    LiftF0Rows.entry_row_start blocksEmpty numbersEmpty allocated arguments installedParams planned jump
  have startSmall : start.blocks.val.length < 2 ^ 32 := by
    have grown := (LiftEmissionGrowth.function_steps_grow schedule).2.2.length_le
    have noneVal : ssa.verify.NONE.val = 2 ^ 32 - 1 := by
      rw [BeamcProofs.Ssa.none_val]; simp [U32.max, U32.numBits]
    simp only at grown
    omega
  have startFresh : start.cur = none ∧
      (start.ssa_of.val.all fun id => id == BeamcCore.Lift.ssa.program.NONE || decide (1 ≤ id.val)) = true ∧
      ((start.blocks.val.drop 1).all fun row => row.instrs.val.isEmpty) = true := by
    refine ⟨startCur, List.all_eq_true.mpr fun id mem => ?_, List.all_eq_true.mpr fun row mem => ?_⟩
    · obtain ⟨b, atB⟩ := List.mem_iff_getElem?.mp mem
      by_cases none : id = BeamcCore.Lift.ssa.program.NONE
      · simp [none]
      · simp [freshIds startSmall b id atB none]
    · obtain ⟨r, atR⟩ := List.mem_iff_getElem?.mp mem
      rw [List.getElem?_drop] at atR
      simp [blankRows (1 + r) row (by omega) atR]
  have startEntered : LiftMixed.enteredRows start = true := by
    refine LiftMixed.enteredRows_of fun b x found present => ?_
    have unset := LiftStartParams.entry_unset allocated arguments installedParams
      (LiftStartParams.prepared_numbers prepared')
    have scheduledEntered := LiftStartParams.schedule_entered
      (fun b x found present => (present (unset x (List.mem_of_getElem? found))).elim) planned
    rw [(LiftStartParams.entry_jump_numbers jump).1] at found
    rw [LiftStartParams.entry_jump_entries jump]
    exact scheduledEntered b x found present
  subst context
  exact ⟨⟨⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, m, mc, lits⟩,
    ready, emitted, installed,
    ⟨info, prepared', fun prog' named' => by
      obtain rfl := Option.some.inj (named'.symm.trans progNamed)
      exact ⟨plan, prepared, List.mem_of_getElem? infoAt, moduleAt, contextAt, readyFi⟩⟩,
    all, compact, start, effects,
    alloc.vec.Vec.len ready.bstart, schedule, named, slots, tables, numbers, types,
    ⟨values, by omega⟩, rows, rfl, startFresh, startEntered,
    LiftPushed.pushed_of_pool prepared' all (by show lits.val.length < 2 ^ 32; omega)
      (by show lits.val ++ emitted.new_lits.val <+: core.literals.val; rw [← pushed]; exact pooled),
    fun prog' named' => by
      obtain rfl := Option.some.inj (named'.symm.trans progNamed)
      exact ⟨plan, prepared, rfl, rfl, begun, List.IsPrefix.trans (List.prefix_append _ _) pooled⟩⟩,
    entry, initialized, params, args, before, scheduled, total, allocated, arguments, installedParams, planned, jump,
    rfl, info, by rw [sameId]; exact infoAt, readyFi, moduleAt⟩


/-- **A function of a real lifter output has a linked lift.** -/
theorem real_linked_lift {World : Type} {runtime : BeamcProofs.Spec.Runtime World} {core : ssa.SsaProgram}
    [ProgOf core] {real : BeamcProofs.Top.LiftHopGeneric.RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram}
    (setting : BeamcProofs.Top.LiftHopGeneric.Setting runtime core real lifted folded)
    {id : ssa.FuncId} {f : ssa.SsaFunction} (row : core.functions.val[id.val]? = some f) :
    ∃ lifted : LinkedLift core f, ∃ (entry : U32) (initialized params : FnLift)
      (args : alloc.vec.Vec ssa.ValId) (before scheduled : FnLift) (total : U32),
      LiftLiteral.allocateEntryBlock lifted.ready = ok (entry, initialized) ∧
      FnLift.lift_all_loop0 initialized (alloc.vec.Vec.with_capacity ssa.ValId
        (UScalar.cast .Usize initialized.fi.arity)) 0#u32 = ok (LiftLiteral.entryParameters params args) ∧
      LiftLiteral.installEntryParams params entry args (alloc.vec.Vec.len lifted.ready.bstart) = ok before ∧
      LiftLiteral.entrySchedule before (alloc.vec.Vec.len lifted.ready.bstart) total 0#usize =
        ok (LiftLiteral.entryScheduleFields scheduled) ∧
      LiftLiteral.EntryJump lifted.input entry args scheduled lifted.start ∧
      lifted.stop = alloc.vec.Vec.len lifted.ready.bstart ∧
      ∃ info, real.plan.ctx.funcs.val[f.id.val]? = some info ∧ lifted.ready.fi = info ∧
        real.beam.modules.val[info.module.val]? = some lifted.input.m := by
  obtain ⟨plan, prepared, _, functionsRun, _⟩ := LiftProgram.lift_program_tables real.lifts
  have planEq : plan = real.plan := by
    have h := prepared
    rw [real.prepares] at h
    have e := Result.ok_injective h
    injection e with e
    exact e.symm
  subst planEq
  obtain ⟨_, rows⟩ := LiftProgram.lift_program_functions_pooled functionsRun
  have idxRow : core.functions.val[(UScalar.cast .Usize id).val]? = some f := by
    rw [BeamcProofs.Ssa.cast_usize]; exact row
  obtain ⟨pool, newLits, run, begun, inside⟩ := rows _ f idxRow
  have castBack : UScalar.cast .U32 (UScalar.cast .Usize id) = id := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, BeamcProofs.Ssa.cast_usize]
    exact Nat.mod_eq_of_lt id.hBounds
  rw [castBack] at run
  exact linked_lift_entry setting.prog prepared rfl run (List.mem_of_getElem? row)
    (by simpa only [BeamcProofs.Ssa.deref_val] using inside)
    (by simpa only [BeamcProofs.Ssa.deref_val] using begun)

/-- **A row no block is numbered to survives the schedule unchanged** (while the rows fit a block
number): every block start opens its own numbered row, and a block's emission leaves the other rows
alone (`Grows.frozen`). -/
theorem schedule_keeps_row {input : LiftInput} {s0 fin : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input s0 fin) {r : U32} {row : ssa.SsaBlock}
    (rowAt : s0.1.blocks.val[r.val]? = some row) (notCur : s0.1.cur ≠ some r)
    (other : ∀ (b : Nat) (id : U32), s0.1.ssa_of.val[b]? = some id → id ≠ r)
    (small : fin.1.blocks.val.length < 2 ^ 32) :
    fin.1.blocks.val[r.val]? = some row ∧ fin.1.cur ≠ some r := by
  induction steps with
  | refl => exact ⟨rowAt, notCur⟩
  | skip _ _ _ ih => exact ih small
  | @emit state emitted b next prev _ run _ ih =>
    obtain ⟨start, finish, started, walked, last⟩ := LiftLiteral.block_start_emission run
    have grows := (LiftEmissionGrowth.emission_steps_grow walked).trans
      (LiftEmissionGrowth.block_finish_grows last)
    have startBlocks := (LiftEmissionGrowth.block_start_fields started).2.2.1
    have stateSmall : state.blocks.val.length < 2 ^ 32 := by
      have len := grows.rows.length_le
      rw [startBlocks] at len
      have : emitted.blocks.val.length < 2 ^ 32 := small
      omega
    obtain ⟨keep, _⟩ := ih stateSmall
    obtain ⟨number, _, regs, hstack, numberAt, _, _, startShape, _⟩ := block_start_shape started
    have sameNumbers : state.ssa_of = s0.1.ssa_of := (LiftEmissionEffects.function_emission_frame prev).numbers
    have numberNe : number ≠ r := other b.val number (by rw [← sameNumbers]; exact numberAt)
    rcases grows.frozen with full | frozen
    · have : emitted.blocks.val.length < 2 ^ 32 := small
      omega
    · have inside : r.val < start.1.blocks.val.length := by
        rw [startBlocks]; exact (List.getElem?_eq_some_iff.mp keep).1
      have startCur : start.1.cur = some number := by rw [startShape]
      obtain ⟨curOk, same⟩ := frozen r inside (by
        rw [startCur]; intro h; exact numberNe (Option.some.inj h))
      refine ⟨?_, curOk⟩
      show emitted.blocks.val[r.val]? = some row
      rw [same, startBlocks]
      exact keep

/-- `schedule_keeps_row` on a prefix of the schedule: only the blocks before the prefix's end must
be numbered to other rows. -/
theorem prefix_keeps_row {input : LiftInput} {s0 fin : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input s0 fin) {r : U32} {row : ssa.SsaBlock}
    (rowAt : s0.1.blocks.val[r.val]? = some row) (notCur : s0.1.cur ≠ some r) :
    (∀ (b : Nat) (id : U32), b < fin.2.val → s0.1.ssa_of.val[b]? = some id → id ≠ r) →
    fin.1.blocks.val.length < 2 ^ 32 →
    fin.1.blocks.val[r.val]? = some row ∧ fin.1.cur ≠ some r := by
  induction steps with
  | refl => exact fun _ _ => ⟨rowAt, notCur⟩
  | skip _ _ nextEq ih =>
    intro other small
    exact ih (fun c id lt => other c id (by simp only at lt ⊢; omega)) small
  | @emit state emitted b next prev _ run nextEq ih =>
    intro other small
    obtain ⟨start, finish, started, walked, last⟩ := LiftLiteral.block_start_emission run
    have grows := (LiftEmissionGrowth.emission_steps_grow walked).trans
      (LiftEmissionGrowth.block_finish_grows last)
    have startBlocks := (LiftEmissionGrowth.block_start_fields started).2.2.1
    have stateSmall : state.blocks.val.length < 2 ^ 32 := by
      have len := grows.rows.length_le
      rw [startBlocks] at len
      have : emitted.blocks.val.length < 2 ^ 32 := small
      omega
    obtain ⟨keep, _⟩ := ih (fun c id lt => other c id (by simp only at lt ⊢; omega)) stateSmall
    obtain ⟨number, _, regs, hstack, numberAt, _, _, startShape, _⟩ := block_start_shape started
    have sameNumbers : state.ssa_of = s0.1.ssa_of := (LiftEmissionEffects.function_emission_frame prev).numbers
    have numberNe : number ≠ r := other b.val number (by simp only; omega) (by rw [← sameNumbers]; exact numberAt)
    rcases grows.frozen with full | frozen
    · have : emitted.blocks.val.length < 2 ^ 32 := small
      omega
    · have inside : r.val < start.1.blocks.val.length := by
        rw [startBlocks]; exact (List.getElem?_eq_some_iff.mp keep).1
      have startCur : start.1.cur = some number := by rw [startShape]
      obtain ⟨curOk, same⟩ := frozen r inside (by
        rw [startCur]; intro h; exact numberNe (Option.some.inj h))
      refine ⟨?_, curOk⟩
      show emitted.blocks.val[r.val]? = some row
      rw [same, startBlocks]
      exact keep

theorem zero_ne_lift_none : (0#u32 : U32) ≠ BeamcCore.Lift.ssa.program.NONE := by
  unfold BeamcCore.Lift.ssa.program.NONE
  intro h
  have := congrArg UScalar.val h
  simp [core.num.U32.MAX, U32.rMax] at this

/-- **The linked function's row 0 is the synthetic entry**: one reduction check and the jump, with
the compactor's renumbered target, to the block the entry label opens. -/
theorem LinkedLift.entry_compacted {core : ssa.SsaProgram} [ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {entry : U32} {initialized params : FnLift}
    {args : alloc.vec.Vec ssa.ValId} {before scheduled : FnLift} {total : U32}
    (allocated : LiftLiteral.allocateEntryBlock lifted.ready = ok (entry, initialized))
    (arguments : FnLift.lift_all_loop0 initialized (alloc.vec.Vec.with_capacity ssa.ValId
      (UScalar.cast .Usize initialized.fi.arity)) 0#u32 = ok (LiftLiteral.entryParameters params args))
    (installed : LiftLiteral.installEntryParams params entry args (alloc.vec.Vec.len lifted.ready.bstart) = ok before)
    (planned : LiftLiteral.entrySchedule before (alloc.vec.Vec.len lifted.ready.bstart) total 0#usize =
      ok (LiftLiteral.entryScheduleFields scheduled))
    (jump : LiftLiteral.EntryJump lifted.input entry args scheduled lifted.start)
    (fits : lifted.emitted.blocks.val.length < ssa.verify.NONE.val) :
    ∃ (target pad : U32) (args' : alloc.vec.Vec ssa.ValId) (entryRow : ssa.SsaBlock),
      f.blocks.val[0]? = some entryRow ∧ entryRow.instrs.val = [.RedsCheck 1#u32] ∧
      entryRow.term = .Jump pad args' := by
  obtain ⟨info, prepared⟩ := lifted.prepared
  obtain ⟨_, _, _, _, blocksEmpty, numbersEmpty, _⟩ := LiftF0Split.prepared_frame prepared
  obtain ⟨_, startCur, fresh, target, args', row, rowAt, rowInstrs, rowTerm, -⟩ :=
    LiftF0Rows.entry_row_start blocksEmpty numbersEmpty allocated arguments installed planned jump
  have noneVal : ssa.verify.NONE.val = 2 ^ 32 - 1 := by
    rw [BeamcProofs.Ssa.none_val]; simp [U32.max, U32.rMax, U32.numBits]
  have small : lifted.emitted.blocks.val.length < 2 ^ 32 := by omega
  have startSmall : lifted.start.blocks.val.length < 2 ^ 32 := by
    have := (LiftEmissionGrowth.function_steps_grow lifted.schedule).2.2.length_le
    simp only at this
    omega
  obtain ⟨kept, _⟩ := schedule_keeps_row lifted.schedule (r := 0#u32) rowAt (by rw [startCur]; simp)
    (fun b id found => by
      intro same
      subst same
      have := fresh startSmall b 0#u32 found zero_ne_lift_none
      simp at this)
    small
  obtain ⟨visited, ids, count, _, _, _, _, _, retained⟩ :=
    BeamcProofs.Opt.Extracted.LiftLayout.compacted_retained_block fits lifted.compaction
  obtain ⟨id0, moved, final, header, _, rank0, remapped, finalAt, _, _, finalTerm, finalInstrs⟩ :=
    retained 0 row kept .entry
  have idZero : id0.val = 0 := by rw [rank0]; simp [BeamcProofs.Opt.Extracted.LiftNumbering.reachableRank]
  obtain ⟨_, _, instrRun, termRun⟩ := remapped
  rw [rowTerm] at termRun
  obtain ⟨pad, _, termEq⟩ := BeamcProofs.Opt.Extracted.LiftEdges.remap_jump termRun
  obtain ⟨width, rows⟩ := BeamcProofs.Opt.Extracted.LiftEdges.remap_instructions instrRun
  have movedInstrs : moved.instrs.val = [.RedsCheck 1#u32] := by
    rw [rowInstrs] at width rows
    obtain ⟨updated, atZero, remapStep⟩ := rows 0 (.RedsCheck 1#u32) rfl
    rcases remapStep.1 with ⟨_, same⟩ | ⟨_, _, edge, _, _⟩
    · subst same
      match hm : moved.instrs.val, width, atZero with
      | [x], _, h => simp at h; rw [h]
    · simp [ssa.verify.instr_edge] at edge
  refine ⟨target, pad, args', final, by rw [← idZero]; exact finalAt, ?_, finalTerm.trans termEq⟩
  rw [finalInstrs, movedInstrs]
  cases header <;> rfl

/-- **A function export of the linked program is a placed function of `core`**, when the external
exports resolve to no function. -/
theorem programExt_export_function {core : ssa.SsaProgram} {external : BeamcProofs.Spec.FullMachine.Exports}
    (outside : ∀ m n a pc, external m n a ≠ .function pc) {input : BeamcProofs.Spec.FullSsa.Program}
    (built : BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt core external funIndex = some input)
    {m n a pc : Nat} (found : input.exports m n a = .function pc) :
    ∃ f, f ∈ core.functions.val ∧ f.mod_atom.val = m ∧
      BeamcProofs.Opt.Extracted.CoreToFullSsa.ModuleFunctionAt core f pc := by
  unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt at built
  obtain ⟨code, _, built⟩ := Option.bind_eq_some_iff.mp built
  cases Option.some.inj built
  simp only at found
  split at found
  · rename_i id _
    cases hf : BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.findEntry
        (BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.moduleLayout core m) id with
    | none => rw [hf] at found; cases found
    | some base =>
      rw [hf] at found
      cases found
      obtain ⟨⟨g, start⟩, placed, resolved⟩ := List.exists_of_findSome?_eq_some hf
      dsimp only at resolved
      split at resolved
      · obtain rfl := Option.some.inj resolved
        have member := List.mem_filter.mp (placed_function_member placed)
        have modEq : g.mod_atom.val = m := by simpa using member.2
        refine ⟨g, member.1, modEq, ?_⟩
        unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.ModuleFunctionAt
        rw [modEq]
        exact placed
      · cases resolved
  · exact (outside _ _ _ _ found).elim

/-- **A function export of a real linked program names a lifted function at its export base**: the
export id is the function's own index, the function lies in the requested module, and the link's callee
of that id is the function at the exported base. -/
theorem real_export_callee {core : ssa.SsaProgram} [ProgOf core]
    {real : BeamcProofs.Top.LiftHopGeneric.RealLift core} {input : BeamcProofs.Spec.FullSsa.Program}
    (built : BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt core
      (BeamcProofs.Top.linkExternal real.link) funIndex = some input)
    {m n a pc : Nat} (found : input.exports m n a = .function pc) :
    ∃ (id : ssa.FuncId) (g : ssa.SsaFunction) (info : BeamcCore.Opt.ssa.program.FuncInfo),
      core.functions.val[id.val]? = some g ∧ g.id = id ∧
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).exportId m n a = some id ∧
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).callee id = some (g, pc) ∧
      g.mod_atom.val = m ∧ real.plan.ctx.funcs.val[id.val]? = some info := by
  unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt at built
  obtain ⟨code, _, built⟩ := Option.bind_eq_some_iff.mp built
  cases Option.some.inj built
  simp only at found
  split at found
  · rename_i id hid
    have entryAt : BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.findEntry
        (BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.moduleLayout core m) id = some pc := by
      cases hf : BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.findEntry
          (BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.moduleLayout core m) id with
      | none => rw [hf] at found; cases found
      | some base => rw [hf] at found; cases found; rfl
    obtain ⟨plan, prepared, _, functionsRun, _, _, ⟨_, exportsRun, visibleRun⟩, _⟩ := LiftProgram.lift_program_tables real.lifts
    have planEq : plan = real.plan := by
      have h := prepared
      rw [real.prepares] at h
      have e := Result.ok_injective h
      injection e with e
      exact e.symm
    subst planEq
    obtain ⟨_, key, info, mc, _, infoAt, mcAt, mcAtom, _, _⟩ :=
      BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.programLink_export_source_visible exportsRun visibleRun hid
    obtain ⟨lenEq, rows⟩ := LiftProgram.lift_program_functions_rows functionsRun
    have idInside : id.val < core.functions.val.length := by
      rw [lenEq]
      have := (List.getElem?_eq_some_iff.mp infoAt).1
      simpa using this
    obtain ⟨g, gAt⟩ : ∃ g, core.functions.val[id.val]? = some g := ⟨_, List.getElem?_eq_getElem idInside⟩
    obtain ⟨pool, newLits, run, _⟩ := rows (UScalar.cast .Usize id) g (by
      rw [BeamcProofs.Ssa.cast_usize]; exact gAt)
    obtain ⟨info', m', mc', infoAt', _, mcAt', gid, gmod, _⟩ := LiftFunction.lift_function_emission run
    have castBack : UScalar.cast .U32 (UScalar.cast .Usize id) = id := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq, BeamcProofs.Ssa.cast_usize]
      exact Nat.mod_eq_of_lt id.hBounds
    rw [castBack] at gid infoAt'
    have infoSame : info' = info := by
      simp only [BeamcProofs.Ssa.deref_val] at infoAt
      exact Option.some.inj (infoAt'.symm.trans infoAt)
    subst infoSame
    have mcSame : mc' = mc := by
      simp only [BeamcProofs.Ssa.deref_val] at mcAt
      exact Option.some.inj (mcAt'.symm.trans mcAt)
    subst mcSame
    have gModule : g.mod_atom.val = m := by rw [gmod]; exact mcAtom
    refine ⟨id, g, info', gAt, gid, hid, ?_, gModule, by simpa using infoAt⟩
    change BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.callee core id = some (g, pc)
    unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.callee
    simp only [gAt]
    simp [gid, gModule, entryAt]
  · exact absurd found (by unfold BeamcProofs.Top.linkExternal; split <;> simp)

/-- `real_linked_lift` for a member of the function table. -/
theorem real_linked_lift_mem {World : Type} {runtime : BeamcProofs.Spec.Runtime World} {core : ssa.SsaProgram}
    [ProgOf core] {real : BeamcProofs.Top.LiftHopGeneric.RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram}
    (setting : BeamcProofs.Top.LiftHopGeneric.Setting runtime core real lifted folded)
    {f : ssa.SsaFunction} (member : f ∈ core.functions.val) :
    ∃ lifted : LinkedLift core f, ∃ (entry : U32) (initialized params : FnLift)
      (args : alloc.vec.Vec ssa.ValId) (before scheduled : FnLift) (total : U32),
      LiftLiteral.allocateEntryBlock lifted.ready = ok (entry, initialized) ∧
      FnLift.lift_all_loop0 initialized (alloc.vec.Vec.with_capacity ssa.ValId
        (UScalar.cast .Usize initialized.fi.arity)) 0#u32 = ok (LiftLiteral.entryParameters params args) ∧
      LiftLiteral.installEntryParams params entry args (alloc.vec.Vec.len lifted.ready.bstart) = ok before ∧
      LiftLiteral.entrySchedule before (alloc.vec.Vec.len lifted.ready.bstart) total 0#usize =
        ok (LiftLiteral.entryScheduleFields scheduled) ∧
      LiftLiteral.EntryJump lifted.input entry args scheduled lifted.start ∧
      lifted.stop = alloc.vec.Vec.len lifted.ready.bstart ∧
      ∃ info, real.plan.ctx.funcs.val[f.id.val]? = some info ∧ lifted.ready.fi = info ∧
        real.beam.modules.val[info.module.val]? = some lifted.input.m := by
  obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp member
  have inside : i < core.functions.val.length := (List.getElem?_eq_some_iff.mp atIndex).1
  have bound : i < 2 ^ UScalarTy.Usize.numBits := by
    have length := core.functions.property
    rw [Usize.max_def, Usize.numBits_def] at length
    have := Nat.two_pow_pos UScalarTy.Usize.numBits
    omega
  obtain ⟨plan, prepared, _, functionsRun, _⟩ := LiftProgram.lift_program_tables real.lifts
  have planEq : plan = real.plan := by
    have h := prepared
    rw [real.prepares] at h
    have e := Result.ok_injective h
    injection e with e
    exact e.symm
  subst planEq
  obtain ⟨_, rows⟩ := LiftProgram.lift_program_functions_pooled functionsRun
  obtain ⟨pool, newLits, run, begun, inside⟩ := rows (UScalar.ofNatCore i bound) f
    (by rw [UScalar.ofNatCore_val_eq]; exact atIndex)
  exact linked_lift_entry setting.prog prepared rfl run member
    (by simpa only [BeamcProofs.Ssa.deref_val] using inside)
    (by simpa only [BeamcProofs.Ssa.deref_val] using begun)

end BeamcProofs.Sim.BeamToSsa.LiftMixed
