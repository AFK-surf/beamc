import BeamcProofs.Sim.BeamToSsa.LiftLiteral

/-! The analysis phases before the handler analysis leave its tables alone.

Guard pruning only rewrites effect rows. The proofs follow `LiftLiteral`'s
for the handler columns, with the whole state but `effs` as the frame. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

/-- `after` differs from `before` at most in its effect rows. -/
def EffsOnly (before after : FnLift) : Prop := after = { before with effs := after.effs }

theorem EffsOnly.refl (s : FnLift) : EffsOnly s s := rfl

theorem EffsOnly.trans {s t u : FnLift} (first : EffsOnly s t) (second : EffsOnly t u) : EffsOnly s u := by
  unfold EffsOnly at *
  rw [second, first]

abbrev GuardEntries := Slice (Option (alloc.vec.Vec U16))
abbrev GuardQueue := alloc.vec.Vec Usize
abbrev InstructionTypeCursor := GuardEntries × GuardQueue × Usize
abbrev GuardEffect := BeamcCore.Lift.ssa.lift.Eff

def instructionTypesBody (state : FnLift) (input : LiftInput) (index : Usize)
    (unknown types : Slice U16) (ei : Usize) (effect : GuardEffect) (total : Bool)
    (branchTypes : Slice U16) (cursor : InstructionTypeCursor) :=
  FnLift.propagate_instruction_types_loop.body state.new_lits state.lit_base state.fi.module
    state.fi.start state.fi.info_idx state.fi.end state.fi.fun_atom state.fi.arity state.lay
    state.bstart state.bend state.label_block state.effs state.entry_state state.live state.blocks
    state.val_types state.ssa_of state.param_regs state.regs state.cur state.hstack
    input.atoms input.extra input.m input.mc input.lits index unknown types ei effect.uses
    effect.defs effect.kills effect.kill_x effect.kill_y effect.trim effect.edges effect.raises
    effect.bif_type effect.bif_total effect.terminator effect.push effect.pop total branchTypes
    cursor.1 cursor.2.1 cursor.2.2

abbrev BlockTypeCursor := FnLift × GuardEntries × GuardQueue × alloc.vec.Vec U16 × Usize × Bool
abbrev BlockTypeResult := core.result.Result Unit CompileError × FnLift × GuardEntries × GuardQueue

def blockTypesBody (input : LiftInput) (block : Usize) (unknown : Slice U16)
    (cursor : BlockTypeCursor) :=
  FnLift.propagate_types_loop.body input.atoms input.extra input.m input.mc input.lits block unknown
    cursor.1 cursor.2.1 cursor.2.2.1 cursor.2.2.2.1 cursor.2.2.2.2.1 cursor.2.2.2.2.2

def pruneFields (s : FnLift) :=
  (s.new_lits, s.lit_base, s.fi, s.lay, s.bstart, s.bend, s.label_block, s.effs,
    s.entry_state, s.live, s.blocks, s.val_types, s.ssa_of, s.param_regs, s.regs, s.cur, s.hstack)

def pruneScanFields (s : FnLift) (i : Usize) :=
  (s.new_lits, s.lit_base, s.fi, s.lay, s.bstart, s.bend, s.label_block, s.effs,
    s.entry_state, s.live, s.blocks, s.val_types, s.ssa_of, s.param_regs, s.regs, s.cur, s.hstack, i)

abbrev GuardWorkCursor := FnLift × alloc.vec.Vec (Option (alloc.vec.Vec U16)) × GuardQueue × Usize
abbrev GuardWorkResult := core.result.Result Unit CompileError × FnLift

def guardWorkBody (input : LiftInput) (unknown : alloc.vec.Vec U16) (cursor : GuardWorkCursor) :=
  FnLift.prune_guard_failures_loop1.body input.atoms input.extra input.m.name input.m.atoms input.m.exports
    input.m.imports input.m.funs input.m.literals input.m.records input.m.lines input.m.type_chunk
    input.m.code input.m.max_opcode input.m.label_count input.m.function_count input.m.locals
    input.m.strings input.m.line_files input.m.meta_chunk input.m.attr_chunk input.m.cinf_chunk
    input.m.on_load input.m.nifs input.m.code_format input.mc input.lits unknown
    cursor.1 cursor.2.1 cursor.2.2.1 cursor.2.2.2




theorem instruction_type_frame {state after : FnLift} {input : LiftInput} {i : Usize}
    {unknown types types' : Slice U16} {entries entries' : GuardEntries} {work work' : GuardQueue} {status}
    (run : FnLift.propagate_instruction_types state input i unknown types entries work =
      ok (status, after, types', entries', work')) :
    EffsOnly state after := by
  unfold FnLift.propagate_instruction_types at run
  obtain ⟨ei, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨row, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨bifType, total⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨branchTypes, _, run⟩ := (bind_eq_ok _ _ _).mp run
  change Std.bind (loop (instructionTypesBody state input i unknown types ei
    { row with bif_type := bifType } total branchTypes) (entries, work, 0#usize)) _ = _ at run
  obtain ⟨⟨_, _, _, _, _⟩, loops, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl, _, _, _⟩ := Result.ok_injective run
  rfl

theorem block_type_step_frame {input : LiftInput} {b : Usize} {unknown : Slice U16}
    (cursor : BlockTypeCursor) (flow : ControlFlow BlockTypeCursor BlockTypeResult)
    (run : blockTypesBody input b unknown cursor = ok flow) :
    EffsOnly cursor.1 (match flow with | .cont next => next.1 | .done out => out.2.1) := by
  rcases cursor with ⟨state, entries, work, types, i, fallthrough⟩
  simp only [blockTypesBody, FnLift.propagate_types_loop.body] at run
  obtain ⟨limit, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases fallthrough with
  | false =>
    simp only [Bool.false_eq_true, ite_false, ite_self] at run
    obtain rfl := (Result.ok_injective run).symm
    rfl
  | true =>
    by_cases inside : i < limit
    · simp only [ite_eq_left inside, ite_true, lift, bind_ok] at run
      rcases deref : alloc.vec.Vec.deref_mut types with ⟨_, _⟩
      simp only [deref] at run
      obtain ⟨⟨status, _, _, _, _⟩, transfer, run⟩ := (bind_eq_ok _ _ _).mp run
      have same := instruction_type_frame transfer
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
        subst flow
        exact same
      | Ok falls =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue falls)) _ = _ at run
        rw [bind_ok] at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain rfl := (Result.ok_injective run).symm
        exact same
    · simp only [ite_eq_right inside, ite_true] at run
      obtain ⟨next, _, run⟩ := (bind_eq_ok _ _ _).mp run
      by_cases existsEntry : next < Slice.len entries
      · simp only [ite_eq_left existsEntry] at run
        obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain rfl := (Result.ok_injective run).symm
        rfl
      · simp only [ite_eq_right existsEntry] at run
        obtain rfl := (Result.ok_injective run).symm
        rfl

theorem block_type_frame {state after : FnLift} {input : LiftInput} {b : Usize}
    {unknown : Slice U16} {entries entries' : GuardEntries} {work work' : GuardQueue} {status}
    (run : FnLift.propagate_types state input b unknown entries work = ok (status, after, entries', work')) :
    EffsOnly state after := by
  unfold FnLift.propagate_types at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold FnLift.propagate_types_loop at run
  change loop (blockTypesBody input b unknown) _ = _ at run
  exact BeamcProofs.Opt.Escape.loop_success _ (fun (c : BlockTypeCursor) => EffsOnly state c.1)
    (fun out => EffsOnly state out.2.1)
    (fun cursor next invariant step => invariant.trans (block_type_step_frame cursor (.cont next) step))
    (fun cursor out invariant step => invariant.trans (block_type_step_frame cursor (.done out) step))
    _ _ (EffsOnly.refl _) run

theorem guard_erase_frame {state : FnLift} {i : Usize} {out}
    (run : FnLift.prune_guard_failures_loop1_loop0 state i = ok out) :
    ∃ after, out = pruneFields after ∧ EffsOnly state after := by
  unfold FnLift.prune_guard_failures_loop1_loop0 at run
  refine BeamcProofs.Opt.Escape.loop_success _ (fun (c : FnLift × Usize) => EffsOnly state c.1)
    (fun out => ∃ after, out = pruneFields after ∧ EffsOnly state after) ?_ ?_ _ _ (EffsOnly.refl _) run
  · rintro ⟨prior, i⟩ next invariant step
    simp only [FnLift.prune_guard_failures_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨effect, back⟩, atIndex, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨edges, raises⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      exact invariant.trans rfl
    · cases Result.ok_injective step
  · rintro ⟨prior, i⟩ final invariant step
    simp only [FnLift.prune_guard_failures_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact ⟨prior, rfl, invariant⟩

theorem guard_worklist_frame {state after : FnLift} {input : LiftInput} {unknown : alloc.vec.Vec U16}
    {entries : alloc.vec.Vec (Option (alloc.vec.Vec U16))} {work : GuardQueue} {i : Usize}
    (run : loop (guardWorkBody input unknown) (state, entries, work, i) = ok (.Ok (), after)) :
    EffsOnly state after := by
  refine (BeamcProofs.Opt.Escape.loop_success _ (fun (c : GuardWorkCursor) => EffsOnly state c.1)
    (fun (out : GuardWorkResult) => out.1 = .Ok () → EffsOnly state out.2)
    ?_ ?_ _ _ (EffsOnly.refl _) run) rfl
  · rintro ⟨prior, entries, work, i⟩ next invariant step
    simp only [guardWorkBody, FnLift.prune_guard_failures_loop1.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨⟨status, _, _, _⟩, visit, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
      | Ok value =>
        cases value
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at step
        rw [bind_ok] at step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        exact invariant.trans (block_type_frame visit)
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
  · rintro ⟨prior, entries, work, i⟩ final invariant step success
    simp only [guardWorkBody, FnLift.prune_guard_failures_loop1.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨⟨status, _, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        subst final
        cases success
      | Ok value =>
        cases value
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at step
        rw [bind_ok] at step
        cases Result.ok_injective step
    · obtain ⟨_, erased, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨after, rfl, preserved⟩ := guard_erase_frame erased
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact invariant.trans preserved

theorem guard_scan_fields {state : FnLift} {i : Usize} {out}
    (run : FnLift.prune_guard_failures_loop0 state i = ok out) :
    ∃ j, out = pruneScanFields state j := by
  unfold FnLift.prune_guard_failures_loop0 at run
  exact BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
    (fun out => ∃ j, out = pruneScanFields state j) (by intros; trivial)
    (by
      intro i out _ step
      simp only [FnLift.prune_guard_failures_loop0.body] at step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        · exact ⟨i, (ControlFlow.done.inj (Result.ok_injective step)).symm⟩
      · exact ⟨i, (ControlFlow.done.inj (Result.ok_injective step)).symm⟩)
    _ _ True.intro run

/-- Guard pruning only rewrites effect rows. -/
theorem guard_pruning_frame {state after : FnLift} {input : LiftInput}
    (run : FnLift.prune_guard_failures state input = ok (.Ok (), after)) :
    EffsOnly state after := by
  unfold FnLift.prune_guard_failures at run
  obtain ⟨out, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨g, rfl⟩ := guard_scan_fields scanned
  change (if g = state.effs.len then ok ((.Ok () : core.result.Result Unit CompileError), state) else _) = _ at run
  split at run
  · obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2
    rfl
  · simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨status, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases status with
    | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
    | Ok block =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, back⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨facts, pending⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      change loop (guardWorkBody input _) (state, back facts, pending, 0#usize) = _ at run
      exact guard_worklist_frame run

end BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames
