import BeamcProofs.Sim.BeamToSsa.LiftBranchTrace
import BeamcProofs.Sim.BeamToSsa.LiftCall
import BeamcProofs.Sim.BeamToSsa.LiftData
import BeamcProofs.Sim.BeamToSsa.LiftFrame
import BeamcProofs.Sim.BeamToSsa.LiftFrameOps
import BeamcProofs.Sim.BeamToSsa.LiftGuard
import BeamcProofs.Sim.BeamToSsa.LiftIndirect
import BeamcProofs.Sim.BeamToSsa.LiftEmissionEffects
import BeamcProofs.Opt.FullPassSound.ReachingDefs

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput lift_function)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.FullPassSound (Segment eraseInternalEvents eraseInternalEvents_append)
open ProgramSimulation (Steps)

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- The tables the handler analysis reads and writes: function start,
effects, block bounds, label table and block entry stacks. -/
def analysisTables (state : FnLift) :=
  (state.fi.start, state.effs, state.bstart, state.bend, state.label_block, state.entry_state, state.lay)

/-- Block numbers name distinct existing rows while the rows fit a block
number. -/
abbrev NumbersFitIn (blocks : List ssa.SsaBlock) (numbers : List U32) : Prop :=
  blocks.length < 2 ^ 32 →
    (∀ id ∈ numbers, id ≠ BeamcCore.Lift.ssa.program.NONE → id.val < blocks.length) ∧
    ∀ i, i < numbers.length → ∀ j, j < numbers.length → numbers[i]? = numbers[j]? →
      numbers[i]? ≠ some BeamcCore.Lift.ssa.program.NONE → i = j

abbrev NumbersFit (state : FnLift) : Prop := NumbersFitIn state.blocks.val state.ssa_of.val

/-- **The BEAM program a lifted core is relative to (`LIFT-PLACEMENT-ORIGIN`).** Every placement
in a simulation relation over `core` lifts a function of this program (`LinkedLift.origin`), so the
placement's bytecode is the program's own. `Setting` (`Top/LiftHopGeneric.lean`) instantiates it
with `some ⟨real.beam, real.link, moduleLiterals real.link real.beam.modules.val⟩`; a hand-built fixture that claims no source program uses `none`, which makes
`origin` vacuous. -/
structure ProgSource where
  /-- The source BEAM program. -/
  beam : BeamcCore.Lift.beam.BeamProgram
  /-- The linkage the reference front end decodes it under. -/
  link : Frontend.Linkage
  /-- The literal table of each module, by module index. -/
  literals : Nat → List (Option FullVal)

class ProgOf (core : ssa.SsaProgram) where
  prog : Option ProgSource

/-- Block number `u32::MAX` is the `verify::NONE` sentinel. -/
theorem verify_none_val : ssa.verify.NONE.val = 2 ^ 32 - 1 := by
  unfold ssa.verify.NONE core.num.U32.MAX; rfl

/-- Every numbered block has a recorded handler-analysis entry stack (checkable form). -/
def enteredRows (s : FnLift) : Bool :=
  (List.range s.ssa_of.val.length).all fun b =>
    s.ssa_of.val[b]? == some BeamcCore.Lift.ssa.program.NONE || (s.entry_state.val[b]?.join).isSome

theorem enteredRows_spec {s : FnLift} (h : enteredRows s = true) {b : Nat} {x : U32}
    (at_ : s.ssa_of.val[b]? = some x) (ne : x ≠ BeamcCore.Lift.ssa.program.NONE) :
    ∃ st, s.entry_state.val[b]? = some (some st) := by
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  have held := List.all_eq_true.mp h b (List.mem_range.mpr inside)
  simp only [at_, Bool.or_eq_true, beq_iff_eq, Option.some.injEq, ne, false_or] at held
  cases hb : s.entry_state.val[b]? with
  | none => simp [hb] at held
  | some o =>
    cases o with
    | none => simp [hb] at held
    | some st => exact ⟨st, rfl⟩

theorem enteredRows_of {s : FnLift}
    (h : ∀ (b : Nat) (x : U32), s.ssa_of.val[b]? = some x → x ≠ BeamcCore.Lift.ssa.program.NONE →
      ∃ st, s.entry_state.val[b]? = some (some st)) : enteredRows s = true := by
  refine List.all_eq_true.mpr fun b mem => ?_
  have inside := List.mem_range.mp mem
  obtain ⟨x, hx⟩ : ∃ x, s.ssa_of.val[b]? = some x := ⟨_, List.getElem?_eq_getElem inside⟩
  by_cases ne : x = BeamcCore.Lift.ssa.program.NONE
  · simp [hx, ne]
  · obtain ⟨st, hst⟩ := h b x hx ne
    simp [hst]

/-- The compiled rows, including blocks with no emitted instructions, come
from the original `lift_function` execution and the production compactor. -/
structure LinkedLift (core : ssa.SsaProgram) [ProgOf core] (f : ssa.SsaFunction) where
  input : LiftInput
  ready : FnLift
  emitted : FnLift
  installed : f ∈ core.functions.val
  /-- `ready` is prepared from a function row `info`, and when `ProgOf.prog core` names a program,
  that same `info` is a row of the program's `lift_prepare` plan, read with `input`'s module and module
  context (`LinkedLift.prepared`, `LinkedLift.origin`, `LinkedLift.fi_end`). -/
  preparedRow : ∃ info, LiftFunction.Prepared input info ready ∧
    ∀ src, ProgOf.prog core = some src →
      ∃ plan, BeamcCore.Lift.ssa.program.lift_prepare src.beam = ok (.Ok plan) ∧
        info ∈ plan.ctx.funcs.val ∧ src.beam.modules.val[info.module.val]? = some input.m ∧
        plan.ctx.mods.val[info.module.val]? = some input.mc ∧ ready.fi = info
  liftAll : FnLift.lift_all ready input = ok (.Ok (), emitted)
  compaction : ssa.verify.compact_and_mark_loops_core emitted.blocks = ok (.Ok f.blocks)
  start : FnLift
  startEffects : LiftLiteral.HandlerEffects start = LiftLiteral.HandlerEffects ready
  stop : Usize
  schedule : LiftCfgSim.FunctionEmissionSteps input (start, 0#usize) (emitted, stop)
  /-- Every block parameter at the start of the schedule is an allocated value. -/
  startNamed : LiftLiteral.ParamsBelow start
  /-- Every block lists its parameter registers without repetition. -/
  startSlots : ∀ row ∈ start.param_regs.val, row.val.Nodup
  /-- The schedule start has the analysed state's tables. -/
  startTables : analysisTables start = analysisTables ready
  /-- The block numbers at the schedule start name distinct rows that exist. -/
  startNumbers : NumbersFit start := by with_unfolding_all decide
  /-- The installed function's value types are the emitted state's (`lift_function` copies them;
  `LiftFunction.lift_function_emission`). -/
  types : f.val_types = emitted.val_types := by first | rfl | with_unfolding_all decide
  /-- The emitted value and literal counts fit `u32`: the lift checks them fail-closed after
  emission (`ids_fit_u32`; `LiftFunction.lengths_fit_of_lift_function`). -/
  fits : emitted.val_types.val.length < 2 ^ 32 ∧ emitted.new_lits.val.length < 2 ^ 32 := by
    refine ⟨?_, ?_⟩ <;> first | (rw [← types]; with_unfolding_all decide) | with_unfolding_all decide | exact of_decide_eq_true (by with_unfolding_all rfl) | (simp; done)
  /-- The emitted block count is below the `verify::NONE` sentinel, so every real block number
  differs from it: the lift checks it fail-closed after emission (`ids_fit_u32`;
  `LiftFunction.lengths_fit_of_lift_function`). -/
  rows : emitted.blocks.val.length < ssa.verify.NONE.val := by
    first | with_unfolding_all decide | exact of_decide_eq_true (by with_unfolding_all rfl) | (rw [verify_none_val]; simp; done)
  /-- The schedule walks the whole block table: `lift_all` lifts every block in order (`stop` is the
  table length, so every numbered block after the first is emitted on the schedule). -/
  stopAll : stop = alloc.vec.Vec.len ready.bstart := by first | rfl | with_unfolding_all decide
  /-- The schedule starts from `lift_all`'s entry: no block is current, every block number names a row
  other than the synthetic entry row `0`, and every other row is still blank. -/
  startFresh : start.cur = none ∧
    (start.ssa_of.val.all fun id => id == BeamcCore.Lift.ssa.program.NONE || decide (1 ≤ id.val)) = true ∧
    ((start.blocks.val.drop 1).all fun row => row.instrs.val.isEmpty) = true := by
    first | exact ⟨rfl, by with_unfolding_all decide, by with_unfolding_all decide⟩ | with_unfolding_all decide
  /-- Every numbered block's entry stack is recorded: `lift_all` numbers a block only when the handler
  analysis entered it (`entry_state[b]` is some, `LiftStartParams.schedule_entered`). -/
  startEntered : enteredRows start = true := by
    first | rfl | with_unfolding_all decide | with_unfolding_all rfl
  /-- **`LINKED-PUSHED`.** The program's literal arena holds the function's pushed literals at its
  literal base: the lift ran against the pool `lift_program` had before this function, and appended
  its literals unchanged (`LiftPushed.pushed_of_pool`, from `LiftProgram.lift_program_functions_pooled`
  in `linked_lift_entry`). A fixture that pushes nothing proves it from its empty literal list. -/
  pushed : ∀ (k : Nat) (node : ssa.LitNode), emitted.new_lits.val[k]? = some node →
      core.literals.val[emitted.lit_base.val + k]? = some node := by
    intro k node pushedAt
    exfalso
    have inside := (List.getElem?_eq_some_iff.mp pushedAt).1
    exact absurd (Nat.lt_of_lt_of_le inside (Nat.le_of_eq (by first | with_unfolding_all decide | exact of_decide_eq_true (by with_unfolding_all rfl) | rfl | (simp; done)))) (Nat.not_lt_zero k)
  /-- **`LINKED-POOL`.** When `ProgOf.prog core` names a program, the lift read the plan's atom names,
  its extra atoms and a literal pool that extends the plan's prepared pool and is a prefix of the program's pool
  (`lift_program` lifts each function against the pool before it, `LiftProgram.lift_program_functions_pooled`,
  in `linked_lift_entry`). A hand-built fixture names no program. -/
  pool : ∀ src, ProgOf.prog core = some src →
      ∃ plan, BeamcCore.Lift.ssa.program.lift_prepare src.beam = ok (.Ok plan) ∧
        input.atoms = alloc.vec.Vec.deref plan.ctx.atoms.names ∧ input.extra = plan.ctx.extra ∧
        plan.literals.val <+: input.lits.val ∧ input.lits.val <+: core.literals.val := by
    intro _ named
    exact nomatch named

/-- `ready` is prepared from a function row. -/
theorem LinkedLift.prepared {core : ssa.SsaProgram} [ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) : ∃ info, LiftFunction.Prepared lifted.input info lifted.ready := by
  obtain ⟨info, prepared, _⟩ := lifted.preparedRow
  exact ⟨info, prepared⟩

/-- The lifted function is a function of the program `ProgOf.prog core` (when it names one): its
module and module context are those `lift_prepare` assigns to one of the program's functions. -/
theorem LinkedLift.origin {core : ssa.SsaProgram} [ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) : ∀ src, ProgOf.prog core = some src →
      ∃ plan info, BeamcCore.Lift.ssa.program.lift_prepare src.beam = ok (.Ok plan) ∧
        info ∈ plan.ctx.funcs.val ∧ src.beam.modules.val[info.module.val]? = some lifted.input.m ∧
        plan.ctx.mods.val[info.module.val]? = some lifted.input.mc ∧ lifted.ready.fi = info := by
  intro src named
  obtain ⟨info, _, origin⟩ := lifted.preparedRow
  obtain ⟨plan, prepared, mem, moduleAt, contextAt, readyFi⟩ := origin src named
  exact ⟨plan, info, prepared, mem, moduleAt, contextAt, readyFi⟩

/-- The source bytecode index occurs in a block on the actual function
emission schedule. The prefix determines its register bindings. -/
def LinkedLift.emitsIn {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction} (lifted : LinkedLift core f)
    (block index : Usize) (state : FnLift) : Prop :=
  ∃ (next : Usize) (blockIn blockOut : FnLift) (start finish : FnLift × Usize),
    LiftCfgSim.FunctionEmissionSteps lifted.input (lifted.start, 0#usize) (blockIn, block) ∧
    FnLift.lift_block blockIn lifted.input block = ok (.Ok (), blockOut) ∧ next.val = block.val + 1 ∧
    LiftCfgSim.FunctionEmissionSteps lifted.input (blockOut, next) (lifted.emitted, lifted.stop) ∧
    LiftLiteral.BlockStarts blockIn block start ∧
    LiftCfgSim.EmissionSteps lifted.input block start (state, index) ∧
    LiftCfgSim.EmissionSteps lifted.input block (state, index) finish ∧
    FnLift.lift_block_loop2.body lifted.input.atoms lifted.input.extra lifted.input.m lifted.input.mc
      lifted.input.lits block finish.1 finish.2 = ok (.done (.Ok (), blockOut))

def LinkedLift.emitsAt {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction} (lifted : LinkedLift core f)
    (index : Usize) (state : FnLift) : Prop := ∃ block, lifted.emitsIn block index state

/-- A live emission cursor has the same analyzed handler fields as the
start of the genuine function schedule. -/
theorem LinkedLift.emitsIn_handler_effects {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {block index : Usize} {state : FnLift}
    (emission : lifted.emitsIn block index state) :
    LiftLiteral.HandlerEffects state = LiftLiteral.HandlerEffects lifted.start := by
  obtain ⟨_, _, _, _, _, blocks, _, _, _, setup, instructions, _, _⟩ := emission
  exact (LiftEmissionEffects.emission_steps_handler_effects instructions).trans
    ((LiftLiteral.block_start_effects setup).trans
      (LiftEmissionEffects.function_emission_handler_effects blocks))

/-- The handler pop is recovered from the operand in the effect table
computed by the real analysis and retained at the live bytecode cursor. -/
theorem LinkedLift.computed_handler_end_effect {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {block index : Usize} {state : FnLift}
    {ins : beam.BeamInstr} {effect : BeamcCore.Lift.ssa.lift.Eff}
    (emission : lifted.emitsIn block index state)
    (atIndex : lifted.input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 63#u16 ∨ ins.opcode = 105#u16 ∨ ins.opcode = 106#u16)
    (read : FnLift.eff state index = ok effect) :
    ∃ operand slot, ins.args.val[0]? = some operand ∧ FnLift.y_num state operand = ok slot ∧
      effect.push = none ∧ effect.pop = some slot ∧ effect.trim = 0#u32 := by
  obtain ⟨_, _, split, layout, effects, pruned, _, _, splitRun, layoutRun, computed, prune, handlers, liveness⟩ :=
    lifted.prepared
  have splitEmpty : split.effs.val = [] := by
    unfold FnLift.split_blocks at splitRun
    obtain ⟨⟨_, _, _, _⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp splitRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have layoutEmpty : layout.effs.val = [] := by
    unfold FnLift.compute_layout at layoutRun
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp layoutRun
    obtain ⟨⟨_, _, _⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    split at run <;> obtain rfl := (Result.ok_injective run).symm <;> exact splitEmpty
  have preserved := (lifted.emitsIn_handler_effects emission).trans
    (lifted.startEffects.trans ((LiftLiteral.liveness_handler_effects liveness).trans
      ((LiftLiteral.handler_analysis_effects handlers).trans (LiftLiteral.guard_pruning_handler_effects prune))))
  obtain ⟨prior, readPrior, push, pop, trim⟩ := LiftLiteral.handler_effect_read_before preserved read
  obtain ⟨operand, slot, atArg, ySlot, fields⟩ :=
    LiftFrame.computed_handler_end_effect_fields layoutEmpty atIndex opcode computed readPrior
  refine ⟨operand, slot, atArg, ?_, ?_⟩
  · cases operand <;> exact ySlot
  · rwa [← push, ← pop, ← trim]

/-- The `trim` effect read at the live bytecode cursor has no handler push or pop and trims by
the instruction's N: it is `effect_of`'s row (`LiftFrame.trim_effect_fields`), kept by every later pass. -/
theorem LinkedLift.computed_trim_effect {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {block index : Usize} {state : FnLift}
    {ins : beam.BeamInstr} {effect : BeamcCore.Lift.ssa.lift.Eff} {count remaining : U64}
    (emission : lifted.emitsIn block index state)
    (atIndex : lifted.input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 136#u16)
    (operands : ins.args.val = [.Unsigned count, .Unsigned remaining])
    (read : FnLift.eff state index = ok effect) :
    effect.push = none ∧ effect.pop = none ∧ effect.trim = UScalar.cast .U32 count := by
  obtain ⟨_, _, split, layout, effects, pruned, _, _, splitRun, layoutRun, computed, prune, handlers, liveness⟩ :=
    lifted.prepared
  have splitEmpty : split.effs.val = [] := by
    unfold FnLift.split_blocks at splitRun
    obtain ⟨⟨_, _, _, _⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp splitRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have layoutEmpty : layout.effs.val = [] := by
    unfold FnLift.compute_layout at layoutRun
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp layoutRun
    obtain ⟨⟨_, _, _⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    split at run <;> obtain rfl := (Result.ok_injective run).symm <;> exact splitEmpty
  have preserved := (lifted.emitsIn_handler_effects emission).trans
    (lifted.startEffects.trans ((LiftLiteral.liveness_handler_effects liveness).trans
      ((LiftLiteral.handler_analysis_effects handlers).trans (LiftLiteral.guard_pruning_handler_effects prune))))
  obtain ⟨prior, readPrior, push, pop, trim⟩ := LiftLiteral.handler_effect_read_before preserved read
  obtain ⟨priorPush, priorPop, priorTrim⟩ :=
    LiftFrame.computed_trim_effect_fields layoutEmpty atIndex opcode operands computed readPrior
  exact ⟨push ▸ priorPush, pop ▸ priorPop, trim ▸ priorTrim⟩

/-- An in-block dispatch has a unique successor cursor in the actual
emission. The final fall-through iteration cannot stand in for that step. -/
theorem LinkedLift.emitsIn_successor {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {block index skip : Usize} {state after : FnLift}
    {current : U32} {stop : Usize}
    (emission : lifted.emitsIn block index state)
    (active : state.cur = some current) (stopAt : state.bend.val[block.val]? = some stop)
    (within : index < stop)
    (dispatch : FnLift.lift_instr state lifted.input index block = ok (.Ok skip, after)) :
    ∃ nextIndex : Usize, nextIndex.val = index.val + 1 + skip.val ∧ lifted.emitsIn block nextIndex after := by
  obtain ⟨next, blockIn, blockOut, start, finish, path, blockRun, step, suffix, initialized,
    before, remaining, last⟩ := emission
  rcases remaining.first with equal | ⟨⟨nextState, nextIndex⟩, consumed, loopStep, nextRun, width, rest⟩
  · subst finish
    have stopIndexed : alloc.vec.Vec.index (Aeneas.Std.core.slice.index.SliceIndexUsizeSlice Usize)
        state.bend block = ok stop := by
      simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, stopAt]
    simp only [FnLift.lift_block_loop2.body, stopIndexed, bind_ok,
      ite_eq_left within, active, Aeneas.Std.core.option.Option.is_some] at last
    obtain ⟨⟨result, liftedState⟩, actual, last⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp last
    have equal : (result, liftedState) = (.Ok skip, after) :=
      Result.ok_injective (actual.symm.trans dispatch)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
    change Std.bind (ok (Aeneas.Std.core.ops.control_flow.ControlFlow.Continue skip)) _ = _ at last
    rw [bind_ok] at last
    obtain ⟨_, _, last⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp last
    obtain ⟨_, _, last⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp last
    cases Result.ok_injective last
  · have equal := Prod.mk.inj (Result.ok_injective (nextRun.symm.trans dispatch))
    obtain rfl := (Aeneas.Std.core.result.Result.Ok.inj equal.1).symm
    obtain rfl := equal.2.symm
    exact ⟨nextIndex, width, next, blockIn, blockOut, start, finish, path, blockRun, step,
      suffix, initialized, .next before loopStep dispatch width, rest, last⟩

/-- A control terminator that has no intra-function edge is fetched at the
end of its actual retained block. This includes returns and all tail-call
forms supported by the projection. -/
theorem LinkedLift.terminal_site {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {external : Exports} {target : LiftSsaExt.Program}
    (projected : LiftSsaExt.program core external funIndex = some target)
    (fits : lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {i : Nat} {original : ssa.SsaBlock}
    (row : lifted.emitted.blocks.val[i]? = some original)
    (reached : LiftReachability.Reachable lifted.emitted.blocks i)
    (same : ∀ ids, ssa.verify.remap_term original.term ids = ok original.term) :
    ∃ (base : Nat) (dense : U32) (final : ssa.SsaBlock) (entry : List ssa.ValId) (terminal : LiftSsaExt.Block),
      f.blocks.val[dense.val]? = some final ∧
      f.blocks.val.head?.map (·.params.val) = some entry ∧
      LiftSsaExt.termBlock f base entry original.term (CoreToFullSsa.programLink core funIndex) =
        some terminal ∧
      target.fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base dense.val + final.instrs.val.length⟩ =
        some terminal := by
  obtain ⟨_, ids, _, _, _, _, _, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits lifted.compaction
  obtain ⟨dense, moved, final, _, _, _, remapped, finalRow, _, _, finalTerm, _⟩ :=
    retained i original row reached
  have unchanged := Result.ok_injective (remapped.2.2.2.symm.trans (same (alloc.vec.Vec.deref ids)))
  obtain ⟨base, entry, term, entryRow, translated, placed, _⟩ :=
    LiftSsaExt.linked_row projected lifted.installed finalRow
  rw [finalTerm, unchanged] at translated
  exact ⟨base, dense, final, entry.params.val, term, finalRow, by simp [entryRow], translated, placed⟩

/-- A production raise terminator has no block target to renumber. Its
exception payload is read from the actual linked function's SSA operand. -/
theorem LinkedLift.raise_site {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {external : Exports} {target : LiftSsaExt.Program}
    (projected : LiftSsaExt.program core external funIndex = some target)
    (fits : lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {i : Nat} {original : ssa.SsaBlock} {tag : U64} {reason : ssa.ValId} {cls : ExcClass}
    (row : lifted.emitted.blocks.val[i]? = some original)
    (reached : LiftReachability.Reachable lifted.emitted.blocks i)
    (shape : original.term = .Raise tag reason) (kind : LiftSsaExt.exceptionClass tag = some cls) :
    ∃ (base : Nat) (dense : U32) (final : ssa.SsaBlock) (entry : List ssa.ValId),
      f.blocks.val[dense.val]? = some final ∧ f.blocks.val.head?.map (·.params.val) = some entry ∧
      target.fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base dense.val + final.instrs.val.length⟩ =
        some (.reference (.control (.throwException cls (CoreToFullSsa.operand entry reason) (.constant .nil)))) := by
  have same : ∀ ids, ssa.verify.remap_term original.term ids = ok original.term := by
    intro ids
    rw [shape]
    rfl
  obtain ⟨base, dense, final, entry, term, finalRow, entryRow, translated, placed⟩ :=
    lifted.terminal_site projected fits row reached same
  rw [shape] at translated
  simp [LiftSsaExt.termBlock, LiftSsaExt.term, kind] at translated
  subst term
  exact ⟨base, dense, final, entry, finalRow, entryRow, placed⟩

private theorem advance_jump (runtime : Runtime World) (state : State World) (pc : Nat) :
    ∃ trace next, jump runtime state pc = .next trace next ∧
      eraseInternalEvents trace = [] ∧ next.frame = (state.atPc pc).frame ∧
      next.stack = state.stack ∧ next.process = { state.process with reds := next.process.reds } := by
  unfold jump
  split
  · exact ⟨(state.charge runtime 1).1, (state.charge runtime 1).2.atPc pc, rfl,
      by simp only [State.charge, Spec.charge]; split <;> rfl, rfl, rfl, rfl⟩
  · exact ⟨[], state.atPc pc, rfl, rfl, rfl, rfl, by cases state; rfl⟩

private theorem charge_events (runtime : Runtime World) (state : State World) :
    eraseInternalEvents (state.charge runtime 1).1 = [] := by
  simp only [State.charge, Spec.charge]
  split <;> rfl

private theorem observed_jump (runtime : Runtime World) (state : State World) {pc : Nat}
    {trace : Trace} {next : State World} (run : jump runtime state pc = .next trace next) :
    eraseInternalEvents trace = [] := by
  obtain ⟨_, _, actual, observed, _⟩ := advance_jump runtime state pc
  rw [run] at actual
  exact (TracedStep.next.inj actual).1.symm ▸ observed

/-- An unconditional edge copies all block arguments from the predecessor
register file before charging reductions, whether it goes forward or back. -/
theorem jump_with_arguments (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (program : LiftSsaExt.Program)
    (before target : State World) (pc : Nat) (edge : FullSsa.Edge)
    {writes : List (Nat × FullVal)}
    (sourceAt : source.fetch before.frame.point = some (.reference (.jump pc)))
    (atCode : program.fetch target.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) edge edge))))
    (arguments : edge.arguments.mapM (fun (slot, value) =>
      (value.read target.frame.regs).map (slot, ·)) = some writes) :
    let written := target.withRegs (writes.foldl (fun rs (slot, value) => rs.write slot value) target.frame.regs)
    ∃ (left right : Trace) (sourceNext targetNext : State World),
      LiftGuard.sourceStep runtime source before = .next left sourceNext ∧
      LiftSsaExt.step runtime program target = .next right targetNext ∧
      eraseInternalEvents left = eraseInternalEvents right ∧
      sourceNext.frame = (before.atPc pc).frame ∧ targetNext.frame = (written.atPc edge.target).frame ∧
      sourceNext.stack = before.stack ∧ targetNext.stack = target.stack ∧
      sourceNext.process = { before.process with reds := sourceNext.process.reds } ∧
      targetNext.process = { target.process with reds := targetNext.process.reds } := by
  dsimp only
  obtain ⟨left, sourceNext, jumpSource, silent, sourceFrame, sourceStack, sourceProcess⟩ :=
    advance_jump runtime before pc
  let written := target.withRegs (writes.foldl (fun rs (slot, value) => rs.write slot value) target.frame.regs)
  obtain ⟨right, targetNext, jumpTarget, silentTarget, targetFrame, targetStack, targetProcess⟩ :=
    advance_jump runtime written edge.target
  have targetStep : LiftSsaExt.step runtime program target = jump runtime written edge.target := by
    simp only [LiftSsaExt.step_of_fetch runtime program target atCode, LiftSsaExt.exec, FullSsa.exec, FullSsa.execTerm]
    change FullSsa.execEdge runtime target edge = _
    unfold FullSsa.execEdge
    rw [arguments]
  have sourceStep := LiftGuard.source_fetch_reference runtime source before sourceAt
  exact ⟨left, right, sourceNext, targetNext, sourceStep.trans jumpSource, targetStep.trans jumpTarget,
    silent.trans silentTarget.symm, sourceFrame, targetFrame, sourceStack, targetStack,
    sourceProcess, targetProcess⟩

private theorem edge_values (registers : RegFile) (entry : List ssa.ValId)
    {params args : List ssa.ValId} {values : List FullVal}
    (arity : params.length = args.length)
    (read : args.mapM (fun id => (CoreToFullSsa.operand entry id).read registers) = some values) :
    ((params.zip args).map fun (dst, arg) => (CoreToFullSsa.slot entry dst,
        CoreToFullSsa.operand entry arg)).mapM (fun (slot, operand) =>
          (operand.read registers).map (slot, ·)) = some ((params.map (CoreToFullSsa.slot entry)).zip values) ∧
    params.length = values.length := by
  induction params generalizing args values with
  | nil =>
    cases args with
    | nil =>
      obtain rfl : [] = values := Option.some.inj read
      exact ⟨rfl, rfl⟩
    | cons _ _ => simp at arity
  | cons dst params ih =>
    cases args with
    | nil => simp at arity
    | cons src args =>
      simp only [List.mapM_cons] at read
      obtain ⟨v, readValue, readTail⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨rest, readRest, result⟩ := Option.bind_eq_some_iff.mp readTail
      obtain rfl := Option.some.inj result
      obtain ⟨restValues, count⟩ := ih (Nat.succ.inj arity) readRest
      exact ⟨by simp [List.mapM_cons, readValue, restValues], by simp [count]⟩

private theorem write_edge_values (regs : RegFile) {slots : List Nat} {values : List FullVal}
    (width : slots.length = values.length) :
    regs.writeMany slots values = some ((slots.zip values).foldl
      (fun rs (dst, value) => rs.write dst value) regs) := by
  induction slots generalizing regs values with
  | nil => cases values <;> simp_all [RegFile.writeMany]
  | cons s ss ih =>
    cases values with
    | nil => simp at width
    | cons v vs => exact ih (regs.write s v) (Nat.succ.inj width)

/-- The exact projected edge transfers the predecessor bindings in parameter
order. Distinct CoreSSA parameters give distinct target slots, so each
slot reads the value of its paired argument after the parallel transfer. -/
theorem linked_edge_bindings {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dest : ssa.BlockId} {block : ssa.SsaBlock} {args : List ssa.ValId}
    {edge : FullSsa.Edge} {values : List FullVal} (registers : RegFile)
    (atDest : f.blocks.val[dest.val]? = some block)
    (lowered : CoreToFullSsa.edge f base entry dest args = some edge)
    (read : args.mapM (fun id => (CoreToFullSsa.operand entry id).read registers) = some values)
    (distinct : block.params.val.Nodup) :
    ∃ writes, edge.arguments.mapM (fun (slot, operand) => (operand.read registers).map (slot, ·)) = some writes ∧
      ∀ id value, (id, value) ∈ block.params.val.zip values →
        (writes.foldl (fun rs (slot, v) => rs.write slot v) registers) (CoreToFullSsa.slot entry id) = some value := by
  by_cases arity : block.params.val.length = args.length
  · simp [CoreToFullSsa.edge, atDest, arity] at lowered
    obtain rfl := lowered
    obtain ⟨collected, width⟩ := edge_values registers entry arity read
    refine ⟨_, collected, ?_⟩
    intro id value paired
    have slotPair : (CoreToFullSsa.slot entry id, value) ∈
        (block.params.val.map (CoreToFullSsa.slot entry)).zip values := by
      rw [List.zip_map_left]
      exact List.mem_map.mpr ⟨(id, value), paired, rfl⟩
    exact BeamcProofs.Opt.FullPassSound.writeMany_read_result
      (write_edge_values registers (by simpa using width))
      (distinct.map (CoreToFullSsa.slot_injective entry)) slotPair
  · simp [CoreToFullSsa.edge, atDest, arity] at lowered

private theorem arithmetic_outcome (runtime : Runtime World) (caller : Nat)
    (process : Process World) (kind : ssa.lift.ArithmeticOp) (lhs rhs : FullVal) :
    (LiftControl.arithmeticPrim kind).eval runtime caller process [lhs, rhs] =
      match arithClass (LiftControl.arithmeticResult kind lhs rhs) with
      | .ok value => .values [value] process []
      | .error exception => .failed exception process [] := by
  rw [LiftControl.arithmeticPrim_eval, arithOutcome_eq_class]
  cases arithClass (LiftControl.arithmeticResult kind lhs rhs) <;> rfl

private theorem nil_prepend (step : TracedStep (State World)) : TracedStep.prepend [] step = step := by
  cases step <;> rfl

/-- Both machines use the same result, or raise the same exception: `badarith`
on a non-number operand, `system_limit` on an integer result that is not a term. On failure the machines unwind their respective
frames. The caller must relate their handlers and saved frames to extend
this local theorem through an exception. -/
theorem arithmetic_steps (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (program : LiftSsaExt.Program)
    (before target : State World) (kind : ssa.lift.ArithmeticOp)
    (src : List FullBeam.Src) (operands : List FullSsa.Operand)
    (sourceDst targetDst : Nat) (lhs rhs : FullVal)
    (sourceAt : source.fetch before.frame.point =
      some (.reference (.exec (LiftControl.arithmeticPrim kind) src [sourceDst])))
    (targetAt : program.fetch target.frame.point = some (.reference
      (.prim ⟨LiftControl.arithmeticPrim kind, operands, [targetDst], none⟩)))
    (sourceRead : src.mapM (FullBeam.Src.read before.frame.regs) = some [lhs, rhs])
    (targetRead : operands.mapM (FullSsa.Operand.read target.frame.regs) = some [lhs, rhs]) :
    match arithClass (LiftControl.arithmeticResult kind lhs rhs) with
    | .ok value =>
      LiftGuard.sourceStep runtime source before =
        .next [] (before.advance.withRegs (before.frame.regs.write sourceDst value)) ∧
      LiftSsaExt.step runtime program target =
        .next [] (target.advance.withRegs (target.frame.regs.write targetDst value))
    | .error exception =>
      LiftGuard.sourceStep runtime source before = before.raise exception ∧
      LiftSsaExt.step runtime program target = target.raise exception := by
  have beamStep := LiftGuard.source_fetch_reference runtime source before sourceAt
  simp only [beamStep, FullBeam.exec, sourceRead, LiftSsaExt.step_of_fetch runtime program target targetAt, LiftSsaExt.exec,
    FullSsa.exec, FullSsa.execPrim, targetRead, arithmetic_outcome]
  cases arithClass (LiftControl.arithmeticResult kind lhs rhs) with
  | error exception => constructor <;> simp [nil_prepend]
  | ok value =>
    constructor <;> simp [nil_prepend, RegFile.writeMany,
      FullSsa.bindResults, State.advance, State.atPc, State.withRegs]

private theorem unwind_unhandled (process : Process World) (exception : Exception)
    (frame : Frame) (stack : List Continuation) (unhandled : frame.handlers = [])
    (savedUnhandled : ∀ caller ∈ stack, caller.frame.handlers = [] ∧ caller.callHandler = none) :
    unwind process exception frame stack = .done [.evExit exception] (.exited exception) := by
  induction stack generalizing frame with
  | nil => simp [unwind, unhandled]
  | cons caller rest ih =>
    rw [unwind, unhandled]
    simp only [(savedUnhandled caller (List.mem_cons_self)).2]
    exact ih caller.frame (savedUnhandled caller (List.mem_cons_self)).1
      (fun c mem => savedUnhandled c (List.mem_cons_of_mem _ mem))

/-- With no handler in either active or saved frame, the corresponding
arithmetic failure exits both machines with the exact same event and reason. -/
theorem unhandled_badarith (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (program : LiftSsaExt.Program)
    (s t : State World) (kind : ssa.lift.ArithmeticOp)
    (src : List FullBeam.Src) (operands : List FullSsa.Operand)
    (sourceDst targetDst : Nat) (lhs rhs : FullVal)
    (sourceAt : source.fetch s.frame.point =
      some (.reference (.exec (LiftControl.arithmeticPrim kind) src [sourceDst])))
    (targetAt : program.fetch t.frame.point = some (.reference
      (.prim ⟨LiftControl.arithmeticPrim kind, operands, [targetDst], none⟩)))
    (sourceRead : src.mapM (FullBeam.Src.read s.frame.regs) = some [lhs, rhs])
    (targetRead : operands.mapM (FullSsa.Operand.read t.frame.regs) = some [lhs, rhs])
    (fails : LiftControl.arithmeticResult kind lhs rhs = none)
    (noSourceHandler : s.frame.handlers = []) (noTargetHandler : t.frame.handlers = [])
    (noSourceSaved : ∀ caller ∈ s.stack, caller.frame.handlers = [] ∧ caller.callHandler = none)
    (noTargetSaved : ∀ caller ∈ t.stack, caller.frame.handlers = [] ∧ caller.callHandler = none) :
    let exception : Exception := ⟨.error, .atom atomBadarith, .nil⟩
    LiftGuard.sourceStep runtime source s = .done [.evExit exception] (.exited exception) ∧
    LiftSsaExt.step runtime program t = .done [.evExit exception] (.exited exception) := by
  have step := arithmetic_steps runtime source program s t kind src operands
    sourceDst targetDst lhs rhs sourceAt targetAt sourceRead targetRead
  let exception : Exception := ⟨.error, .atom atomBadarith, .nil⟩
  have finish (failure : LiftGuard.sourceStep runtime source s = s.raise exception ∧
      LiftSsaExt.step runtime program t = t.raise exception) :
      LiftGuard.sourceStep runtime source s = .done [.evExit exception] (.exited exception) ∧
      LiftSsaExt.step runtime program t = .done [.evExit exception] (.exited exception) :=
    ⟨failure.1.trans (unwind_unhandled _ _ _ _ noSourceHandler noSourceSaved),
      failure.2.trans (unwind_unhandled _ _ _ _ noTargetHandler noTargetSaved)⟩
  simp only [fails, arithClass] at step
  exact finish step

/-- Match the source guard's pass or fail transition with the real boolean
slot and the compiled parameter transfer. Backward branches may charge
either machine, independently of the other machine's remaining budget. -/
theorem guard_transfer (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (program : LiftSsaExt.Program)
    (before target : State World) {op : LiftSsaExt.Primitive} {inputs : List FullSsa.Operand}
    {terms : List FullVal} {dst failure : Nat} {yes no : FullSsa.Edge} {passes : Bool}
    {values : List (Nat × FullVal)} {test : LiftSsaExt.Block}
    (beamStep : LiftGuard.sourceStep runtime source before =
      if passes then .next [] before.advance else jump runtime before failure)
    (testAt : program.fetch target.frame.point = some test)
    (testShape : LiftSsaExt.PrimitiveBlock op inputs [dst] none test)
    (branchAt : program.fetch target.advance.frame.point =
      some (.reference (.control (.condBr (.param (dst + 1)) yes no))))
    (readInputs : inputs.mapM (FullSsa.Operand.read target.frame.regs) = some terms)
    (eval : op.eval runtime target.currentModule target.process terms = .values [.bool passes] target.process [])
    (readEdge : (if passes then yes else no).arguments.mapM (fun (slot, operand) =>
      (operand.read (target.frame.regs.write dst (.bool passes))).map (slot, ·)) = some values) :
    ∃ (left right : Trace) (s t : State World),
      LiftGuard.sourceStep runtime source before = .next left s ∧
      Steps (LiftSsaExt.step runtime program) target right t ∧
      eraseInternalEvents left = eraseInternalEvents right ∧
      (if passes then s = before.advance else jump runtime before failure = .next left s) ∧
      jump runtime (target.advance.withRegs (values.foldl (fun rs (slot, value) => rs.write slot value)
        (target.frame.regs.write dst (.bool passes)))) (if passes then yes else no).target = .next right t ∧
      EmissionSpan (LiftSsaExt.step runtime program) target right t := by
  obtain ⟨right, next, jumped, targetSteps, compared, first, second⟩ :=
    LiftSsaExt.boolean_branch_transfer runtime program target testAt testShape branchAt readInputs eval readEdge
  have observed := observed_jump runtime _ jumped
  have span : EmissionSpan (LiftSsaExt.step runtime program) target right next := by
    have tail : Steps (LiftSsaExt.step runtime program) compared right next := by
      simpa only [List.append_nil] using Steps.next second (.refl next)
    exact EmissionSpan.emit first tail observed
  cases passes
  · obtain ⟨left, s, step, silent, _⟩ := advance_jump runtime before failure
    exact ⟨left, right, s, next, beamStep.trans step, targetSteps, silent.trans observed.symm, step, jumped, span⟩
  · exact ⟨[], right, before.advance, next, beamStep, targetSteps, observed.symm, rfl, jumped, span⟩

/-- `guard_transfer` for a test that updates the process when it holds (`bsMatchBits`): the source
advances on `sourceProcess`, the target's test returns `targetProcess`. -/
theorem guard_transfer_process (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (program : LiftSsaExt.Program)
    (before target : State World) {op : LiftSsaExt.Primitive} {inputs : List FullSsa.Operand}
    {terms : List FullVal} {dst failure : Nat} {yes no : FullSsa.Edge} {passes : Bool}
    {values : List (Nat × FullVal)} {test : LiftSsaExt.Block}
    {sourceProcess targetProcess : Process World}
    (beamStep : LiftGuard.sourceStep runtime source before =
      if passes then .next [] { before.advance with process := sourceProcess } else jump runtime before failure)
    (testAt : program.fetch target.frame.point = some test)
    (testShape : LiftSsaExt.PrimitiveBlock op inputs [dst] none test)
    (branchAt : program.fetch target.advance.frame.point =
      some (.reference (.control (.condBr (.param (dst + 1)) yes no))))
    (readInputs : inputs.mapM (FullSsa.Operand.read target.frame.regs) = some terms)
    (eval : op.eval runtime target.currentModule target.process terms = .values [.bool passes] targetProcess [])
    (readEdge : (if passes then yes else no).arguments.mapM (fun (slot, operand) =>
      (operand.read (target.frame.regs.write dst (.bool passes))).map (slot, ·)) = some values) :
    ∃ (left right : Trace) (s t : State World),
      LiftGuard.sourceStep runtime source before = .next left s ∧
      Steps (LiftSsaExt.step runtime program) target right t ∧
      eraseInternalEvents left = eraseInternalEvents right ∧
      (if passes then s = { before.advance with process := sourceProcess }
        else jump runtime before failure = .next left s) ∧
      jump runtime ({ target with process := targetProcess }.advance.withRegs (values.foldl (fun rs (slot, value) => rs.write slot value)
        (target.frame.regs.write dst (.bool passes)))) (if passes then yes else no).target = .next right t ∧
      EmissionSpan (LiftSsaExt.step runtime program) target right t := by
  obtain ⟨right, next, jumped, targetSteps, compared, first, second⟩ :=
    LiftSsaExt.boolean_branch_transfer_process runtime program target testAt testShape branchAt readInputs eval readEdge
  have observed := observed_jump runtime _ jumped
  have span : EmissionSpan (LiftSsaExt.step runtime program) target right next := by
    have tail : Steps (LiftSsaExt.step runtime program) compared right next := by
      simpa only [List.append_nil] using Steps.next second (.refl next)
    exact EmissionSpan.emit first tail observed
  cases passes
  · obtain ⟨left, s, step, silent, _⟩ := advance_jump runtime before failure
    exact ⟨left, right, s, next, beamStep.trans step, targetSteps, silent.trans observed.symm, step, jumped, span⟩
  · exact ⟨[], right, { before.advance with process := sourceProcess }, next, beamStep, targetSteps,
      observed.symm, rfl, jumped, span⟩

theorem source_comparison_guard (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (before : State World) {names : List String} {kind : ssa.CmpOp} {lhs rhs : FullBeam.Src}
    {x y : FullVal} {passes : Bool} {failure : Nat}
    (fetched : source.fetch before.frame.point = some (.reference
      (.exec (LiftCompare.comparisonPrim names kind) [lhs, rhs] [] (some failure))))
    (readLhs : lhs.read before.frame.regs = some x) (readRhs : rhs.read before.frame.regs = some y)
    (decides : LiftCompare.comparisonResult names x y kind = some passes) :
    LiftGuard.sourceStep runtime source before =
      if passes then .next [] before.advance else jump runtime before failure := by
  have step := LiftGuard.source_fetch_reference runtime source before fetched
  have decision := LiftCompare.comparison_eval runtime before.currentModule before.process names kind x y passes decides
  cases passes <;> simp [step, FullBeam.exec, readLhs, readRhs, decision,
    RegFile.writeMany, nil_prepend, State.withRegs, State.advance, State.atPc]

inductive CallSite where
  | direct
  | resolved (m f : Nat)
  | fallback (m f : Nat) (modOperand funOperand : FullSsa.Operand)
  /-- A named import of a boxed function of the caller's own module: production links it as a
  direct call (`CoreToFullSsa.directCall`). -/
  | selfImport (m f : Nat)

def CallSite.source (site : CallSite) (pc : Nat) (args : List FullBeam.Src) (mode : CallMode) : FullBeam.Instr :=
  match site with
  | .direct => .callLocal pc args mode
  | .resolved m f | .fallback m f _ _ | .selfImport m f => .callExt m f args mode

def CallSite.target (site : CallSite) (pc : Nat) (args : List FullSsa.Operand) (mode : CallMode) : FullSsa.Term :=
  match site with
  | .direct => .callDirect pc args mode
  | .resolved m f => .callImport m f args mode
  | .fallback _ _ m f => .callApply m f args mode
  | .selfImport _ _ => .callDirect pc args mode

def CallSite.module (site : CallSite) (s : State World) : Nat :=
  match site with
  | .direct => s.currentModule
  | .resolved m _ | .fallback m _ _ _ | .selfImport m _ => m

def CallSite.extraEvents (site : CallSite) (values : List FullVal) : Trace :=
  match site with
  | .direct | .resolved _ _ | .selfImport _ _ => []
  | .fallback m f _ _ => [.evApply m f values]

def CallSite.resolves (site : CallSite) (runtime : Runtime World) (source : FullBeam.Program)
    (target : FullSsa.Program) (t : State World) (sourcePc targetPc arity : Nat) : Prop :=
  match site with
  | .direct => True
  | .resolved m f => source.exports m f arity = .function sourcePc ∧
      target.exports m f arity = .function targetPc ∧ runtime.isApply m f arity = false
  | .fallback m f modOperand funOperand =>
      modOperand.read t.frame.regs = some (.atom m) ∧ funOperand.read t.frame.regs = some (.atom f) ∧
      source.exports m f arity = .function sourcePc ∧ target.exports m f arity = .function targetPc ∧
      runtime.isApply m f arity = false
  | .selfImport m f => source.exports m f arity = .function sourcePc ∧ t.currentModule = m ∧
      runtime.isApply m f arity = false

def afterCall (s : State World) (point : Point) (values : List FullVal) (mode : CallMode) : State World :=
  ⟨⟨point, fun i => values[i]?, [], none⟩,
    match mode with
    | .tail => s.stack
    | .keep dst => ⟨s.advance.frame, dst, none, none⟩ :: s.stack
    | .keepMany dest => ⟨s.advance.frame, 0, some dest, none⟩ :: s.stack,
    s.process⟩

/-- Ordinary and tail entries preserve the same passed values with their
own PCs and continuations. Only the exact fallback site emits an extra
`evApply`, after the target's charge. -/
theorem call_entry_steps (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (program : LiftSsaExt.Program)
    (s t : State World) (site : CallSite) {sourcePc targetPc : Nat}
    {args : List FullBeam.Src} {operands : List FullSsa.Operand} {values : List FullVal}
    {sourceMode targetMode : CallMode}
    (sourceAt : source.fetch s.frame.point = some (.reference (site.source sourcePc args sourceMode)))
    (targetAt : program.fetch t.frame.point =
      some (.reference (.control (site.target targetPc operands targetMode))))
    (sourceArgs : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (targetArgs : operands.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (resolves : site.resolves runtime source.tables program.tables t sourcePc targetPc values.length) :
    LiftGuard.sourceStep runtime source s = .next (s.charge runtime 1).1
      (afterCall (s.charge runtime 1).2 ⟨site.module s, sourcePc⟩ values sourceMode) ∧
    LiftSsaExt.step runtime program t =
      .next ((t.charge runtime 1).1 ++ site.extraEvents values)
      (afterCall (t.charge runtime 1).2 ⟨site.module t, targetPc⟩ values targetMode) := by
  rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
  simp only [LiftSsaExt.step_of_fetch runtime program t targetAt, LiftSsaExt.exec, FullSsa.exec]
  cases site with
  | direct =>
    simp [CallSite.source, CallSite.target, CallSite.module, CallSite.extraEvents,
      FullBeam.exec, FullSsa.execTerm, sourceArgs, targetArgs, callLocal, enterCall, afterCall, TracedStep.prepend,
      State.currentModule, State.charge]
    exact ⟨rfl, rfl⟩
  | resolved m f =>
    obtain ⟨resolvedSource, resolvedTarget, notApply⟩ := resolves
    constructor
    · cases sourceMode <;> simp [CallSite.source, CallSite.module, FullBeam.exec, sourceArgs, callExt,
        invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, resolvedSource, enterCall, afterCall,
        TracedStep.prepend]
    · cases targetMode <;> simp [CallSite.target, CallSite.module, CallSite.extraEvents, FullSsa.execTerm, targetArgs, callExt,
        invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, resolvedTarget,
        enterCall, afterCall, TracedStep.prepend, State.charge]
  | fallback m f modOperand funOperand =>
    obtain ⟨mRead, fRead, resolvedSource, resolvedTarget, notApply⟩ := resolves
    constructor
    · cases sourceMode <;> simp [CallSite.source, CallSite.module, FullBeam.exec, sourceArgs, callExt,
        invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, resolvedSource, enterCall, afterCall,
        TracedStep.prepend]
    · cases targetMode <;> simp [CallSite.target, CallSite.module, CallSite.extraEvents, FullSsa.execTerm, targetArgs, apply, mRead, fRead,
        invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, resolvedTarget, enterCall, afterCall,
        TracedStep.prepend, State.charge]
  | selfImport m f =>
    obtain ⟨resolvedSource, sameModule, notApply⟩ := resolves
    constructor
    · cases sourceMode <;> simp [CallSite.source, CallSite.module, FullBeam.exec, sourceArgs, callExt,
        invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, resolvedSource, enterCall, afterCall,
        TracedStep.prepend]
    · subst sameModule
      simp [CallSite.target, CallSite.module, CallSite.extraEvents, FullSsa.execTerm, targetArgs, callLocal,
        enterCall, afterCall, TracedStep.prepend, State.currentModule, State.charge]
      all_goals first | rfl | exact ⟨rfl, rfl⟩

theorem stack_reset_step (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (s t : State World) {state after : FnLift} {entry : List ssa.ValId}
    {input : LiftInput} {index block : Usize} {instruction : beam.BeamInstr}
    (bytecode : input.m.code.val[index.val]? = some instruction)
    (opcode : instruction.opcode = 12#u16 ∨ instruction.opcode = 18#u16)
    (reset : FnLift.kill_y state = ok after)
    (fetched : source.fetch s.frame.point = some (.reference (.jump (s.frame.point.pc + 1))))
    (agree : LiftFrame.RegistersAgree state entry s.frame.regs t.frame.regs) :
    FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) ∧
    LiftGuard.sourceStep runtime source s = .next [] s.advance ∧
    LiftFrame.RegistersAgree after entry s.advance.frame.regs t.frame.regs := by
  have run := LiftGuard.source_fetch_reference runtime source s fetched
  refine ⟨LiftFrame.stack_reset_dispatch state after input index block bytecode opcode reset, ?_,
    LiftFrame.registers_agree_after_reset reset agree⟩
  rw [run]
  simp [FullBeam.exec, jump, State.advance]

theorem return_to_caller (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (program : LiftSsaExt.Program) (s t : State World)
    {beamCaller : Frame} {ssaCaller : Continuation} {beamStack ssaStack : List Continuation}
    {dst : Nat} {operand : FullSsa.Operand} {value : FullVal} {callerHandler : Option Handler}
    (sourceAt : source.fetch s.frame.point = some (.reference (.ret (.reg 0))))
    (targetAt : program.fetch t.frame.point = some (.reference (.control (.retMany [operand]))))
    (sourceRead : s.frame.regs 0 = some value) (targetRead : operand.read t.frame.regs = some value)
    (sourceStack : s.stack = ⟨beamCaller, 0, none, callerHandler⟩ :: beamStack)
    (targetStack : t.stack = ssaCaller :: ssaStack)
    (targetDsts : ssaCaller.workerDsts.getD [ssaCaller.dst] = [dst]) :
    LiftGuard.sourceStep runtime source s =
      .next [] ⟨{ beamCaller with regs := beamCaller.regs.write 0 value }, beamStack, s.process⟩ ∧
    LiftSsaExt.step runtime program t =
      .next [] ⟨{ (program.returnCaller ssaCaller).frame with
        regs := (program.returnCaller ssaCaller).frame.regs.write dst value },
        ssaStack, t.process⟩ := by
  rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
  simp [FullBeam.exec, FullBeam.Src.read, sourceRead, LiftSsaExt.step_of_fetch runtime program t targetAt,
    LiftSsaExt.exec, FullSsa.execTerm, targetRead, returnValue, returnValues, sourceStack,
    LiftSsaExt.Program.returnInput, targetStack, RegFile.writeMany, LiftSsaExt.Program.returnCaller_workerDsts, LiftSsaExt.Program.returnCaller_dst, targetDsts]

theorem top_return (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (program : LiftSsaExt.Program) (s t : State World)
    {operand : FullSsa.Operand} {value : FullVal}
    (sourceAt : source.fetch s.frame.point = some (.reference (.ret (.reg 0))))
    (targetAt : program.fetch t.frame.point = some (.reference (.control (.retMany [operand]))))
    (sourceRead : s.frame.regs 0 = some value) (targetRead : operand.read t.frame.regs = some value)
    (sourceStack : s.stack = []) (targetStack : t.stack = []) :
    LiftGuard.sourceStep runtime source s = .done [.evReturn value] (.returned value) ∧
    LiftSsaExt.step runtime program t = .done [.evReturn value] (.returned value) := by
  rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
  simp [FullBeam.exec, FullBeam.Src.read, sourceRead, LiftSsaExt.step_of_fetch runtime program t targetAt, LiftSsaExt.exec,
    FullSsa.execTerm, LiftSsaExt.Program.returnInput, targetRead, returnValue, returnValues, sourceStack, targetStack]

def HandlerRow (ctx : Frontend.Context) (handler : Handler) (row : U32 × U32 × Bool) : Prop :=
  handler.slot = 1024 + row.1.val ∧ ctx.pc row.2.1.val = some handler.target ∧
    handler.kind = if row.2.2 then .catchHandler else .tryHandler

private def caughtPayload (frame : Frame) : Option (HandlerKind × Exception) :=
  frame.caught.map fun (handler, exc) => (handler.kind, exc)

/-- **The handlers at a placement**: nothing is caught, and the source's open handlers are the rows of the lifter's
stack. The target uses no dynamic handler stack for these static edges. A frame that has just caught an exception is
placed as it was before the unwind, with its handler still open (`caughtFrame`). -/
def FrameHandlersAgree (ctx : Frontend.Context) (state : FnLift) (source target : Frame) : Prop :=
  List.Forall₂ (HandlerRow ctx)
    ((source.caught.map Prod.fst).toList ++ source.handlers) state.hstack.val.reverse ∧
  target.handlers = [] ∧ source.caught = none ∧ target.caught = none

theorem FrameHandlersAgree.uncaught {ctx : Frontend.Context} {state : FnLift} {source target : Frame}
    (agreement : FrameHandlersAgree ctx state source target) : source.caught = none := agreement.2.2.1

theorem FrameHandlersAgree.rows {ctx : Frontend.Context} {state : FnLift} {source target : Frame}
    (agreement : FrameHandlersAgree ctx state source target) :
    List.Forall₂ (HandlerRow ctx) source.handlers state.hstack.val.reverse := by
  simpa [agreement.uncaught] using agreement.1

/-- On arrival at a handler the source has popped that handler into `caught`.
The static lifter still has its row at the top until the landing opcode
applies its stack effect. The target carries an exception independently of
its register file. -/
def LandedHandlersAgree (ctx : Frontend.Context) (state : FnLift) (source target : Frame) : Prop :=
  List.Forall₂ (HandlerRow ctx)
    ((source.caught.map Prod.fst).toList ++ source.handlers) state.hstack.val.reverse ∧
  target.handlers = [] ∧ caughtPayload source = caughtPayload target

/-- The frame of a caught exception before its unwind: the handler that caught it is still open. -/
def caughtFrame (frame : Frame) (handler : Handler) : Frame :=
  { frame with caught := none, handlers := handler :: frame.handlers }

theorem FrameHandlersAgree.unwind_head {ctx : Frontend.Context} {state : FnLift}
    {source target : Frame} {handler : Handler} {handlers : List Handler} (exc : Exception)
    (agreement : FrameHandlersAgree ctx state source target)
    (active : source.handlers = handler :: handlers) :
    LandedHandlersAgree ctx state
      { source with point := { source.point with pc := handler.target }, handlers, caught := some (handler, exc) }
      { target with caught := some (handler, exc) } := by
  refine ⟨?_, agreement.2.1, rfl⟩
  simpa [active] using agreement.rows

private abbrev HandlerRows := alloc.vec.Vec (U32 × U32 × Bool)

private theorem copied_handler_prefix {handlers result : HandlerRows} {limit : Usize}
    (run : FnLift.apply_stack_loop1 handlers limit (alloc.vec.Vec.with_capacity _ limit) 0#usize = ok result) :
    result.val = handlers.val.take limit.val := by
  let body (cursor : HandlerRows × Usize) := FnLift.apply_stack_loop1.body handlers limit cursor.1 cursor.2
  let inv (cursor : HandlerRows × Usize) := cursor.2.val ≤ limit.val ∧
    cursor.1.val = handlers.val.take cursor.2.val
  refine BeamcProofs.Opt.Escape.loop_success body inv (fun out => out.val = handlers.val.take limit.val)
    ?_ ?_ _ _ ?_ run
  · rintro ⟨copiedRows, index⟩ next ⟨_, copied⟩ step
    simp only [body, FnLift.apply_stack_loop1.body] at step
    split at step
    · rename_i inside
      obtain ⟨row, read, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨updated, appended, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨advanced, added, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      obtain ⟨bound, rowAt⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
      have advance := BeamcProofs.Ssa.add1_ok _ _ added
      have room : index.val < limit.val := inside
      refine ⟨by change advanced.val ≤ limit.val; omega, ?_⟩
      change updated.val = _
      rw [BeamcProofs.Ssa.push_ok _ _ _ appended, show copiedRows.val = handlers.val.take index.val from copied,
        show advanced.val = index.val + 1 from advance, List.take_succ_eq_append_getElem bound, rowAt]
    · cases Result.ok_injective step
  · rintro ⟨copiedRows, index⟩ out ⟨within, copied⟩ step
    simp only [body, FnLift.apply_stack_loop1.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i endReached
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      have cursor : index.val = limit.val := Nat.le_antisymm within (Nat.le_of_not_gt endReached)
      simpa only [cursor] using copied
  · exact ⟨by simp, by rfl⟩

/-- A successful pop with no push or frame trim removes exactly the top
row, which is the delayed compiler effect of a landing opcode. -/
theorem handler_pop_reverse {before after : HandlerRows} {effect : BeamcCore.Lift.ssa.lift.Eff}
    {y : U32} (noPush : effect.push = none) (pop : effect.pop = some y) (noTrim : effect.trim = 0#u32)
    (run : FnLift.apply_stack before effect = ok (true, after)) :
    after.val.reverse = before.val.reverse.tail := by
  simp only [FnLift.apply_stack, noPush, pop, bind_ok, alloc.vec.Vec.is_empty] at run
  split at run
  · cases Result.ok_injective run
  · obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨⟨slot, _, _⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    have untrimmed : ¬ effect.trim > 0#u32 := by rw [noTrim]; exact lt_irrefl _
    change (if (slot != y) = true then ok (false, before) else _) = _ at run
    by_cases different : (slot != y) = true
    · simp only [ite_eq_left different] at run
      cases Result.ok_injective run
    · simp only [ite_eq_right different, ite_eq_right untrimmed] at run
      obtain ⟨n, computed, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
      obtain ⟨copied, copiedRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
      have h := UScalar.sub_equiv (alloc.vec.Vec.len before) 1#usize
      rw [computed] at h
      have index := h.2.1
      change before.val.length = n.val + 1 at index
      have size : n.val = before.val.length - 1 := by omega
      have same : copied = after := congrArg Prod.snd (Result.ok_injective run)
      rw [← same, copied_handler_prefix copiedRun, size, ← List.dropLast_eq_take]
      exact List.tail_reverse.symm

/-- A normal handler end pops the active source handler and the
corresponding compiler row, with no pending exception to consume. -/
theorem FrameHandlersAgree.normal_pop {ctx : Frontend.Context} {before after : FnLift}
    {source target : Frame} {handler : Handler} {rest : List Handler}
    {effect : BeamcCore.Lift.ssa.lift.Eff} {y : U32}
    (agreement : FrameHandlersAgree ctx before source target) (active : source.handlers = handler :: rest)
    (noPush : effect.push = none) (pop : effect.pop = some y) (noTrim : effect.trim = 0#u32)
    (popped : FnLift.apply_stack before.hstack effect = ok (true, after.hstack)) :
    FrameHandlersAgree ctx after { source with handlers := rest } target := by
  have paired := agreement.rows
  rw [active] at paired
  refine ⟨?_, agreement.2⟩
  have tail := handler_pop_reverse noPush pop noTrim popped
  change List.Forall₂ (HandlerRow ctx) ((source.caught.map Prod.fst).toList ++ rest) _
  rw [tail, agreement.uncaught]
  simp only [Option.map_none, Option.toList_none, List.nil_append]
  cases rows : before.hstack.val.reverse with
  | nil => rw [rows] at paired; cases paired
  | cons _ _ =>
    rw [rows] at paired
    exact (List.forall₂_cons.mp paired).2

private theorem exception_edge_top {state after : FnLift} {input : LiftInput}
    {index : Usize} {edge : ssa.BlockId}
    (emitted : FnLift.exc_edge state input index = ok (.Ok (some edge), after)) :
    ∃ y label isCatch, state.hstack.val.getLast? = some (y, label, isCatch) := by
  simp only [FnLift.exc_edge, alloc.vec.Vec.is_empty, bind_ok] at emitted
  split at emitted
  · cases Result.ok_injective emitted
  · obtain ⟨last, minusOne, emitted⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp emitted
    obtain ⟨⟨y, label, isCatch⟩, indexed, _⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp emitted
    have offset := UScalar.sub_equiv (alloc.vec.Vec.len state.hstack) 1#usize
    rw [minusOne] at offset
    have rawOffset := offset.2.1
    change state.hstack.val.length = last.val + 1 at rawOffset
    have atLast : last.val = state.hstack.val.length - 1 := by omega
    obtain ⟨inside, read⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ indexed
    refine ⟨y, label, isCatch, ?_⟩
    rw [List.getLast?_eq_getElem?, ← atLast, List.getElem?_eq_getElem inside, read]

/-- The handler chosen by the actual exception edge is the source's active
handler, including its original Y slot. Unwinding retains that row at the
top of the compiler stack until the emitted landing operation consumes it. -/
theorem emitted_exception_handler {ctx : Frontend.Context}
    {state after : FnLift} {input : LiftInput} {index : Usize} {edge : ssa.BlockId}
    {s t : State World} (exc : Exception)
    (emitted : FnLift.exc_edge state input index = ok (.Ok (some edge), after))
    (agreement : FrameHandlersAgree ctx state s.frame t.frame) :
    ∃ (handler : Handler) (rest : List Handler) (y label : U32) (isCatch : Bool),
      state.hstack.val.getLast? = some (y, label, isCatch) ∧ HandlerRow ctx handler (y, label, isCatch) ∧
      s.raise exc = .next [] { s with frame := LiftSsaExt.handlerLanding s.frame handler rest exc } ∧
      LandedHandlersAgree ctx state (LiftSsaExt.handlerLanding s.frame handler rest exc)
        { t.frame with caught := some (handler, exc) } := by
  obtain ⟨y, label, isCatch, top⟩ := exception_edge_top emitted
  have active : List.Forall₂ (HandlerRow ctx) s.frame.handlers state.hstack.val.reverse := agreement.rows
  have topRev : state.hstack.val.reverse.head? = some (y, label, isCatch) := by simpa using top
  cases static : state.hstack.val.reverse with
  | nil => rw [static] at topRev; cases topRev
  | cons row rows =>
    rw [static] at active
    rw [static] at topRev
    have same : row = (y, label, isCatch) := Option.some.inj topRev
    subst row
    cases sourceStack : s.frame.handlers with
    | nil => rw [sourceStack] at active; cases active
    | cons handler rest =>
      rw [sourceStack] at active
      obtain ⟨matched, _⟩ := List.forall₂_cons.mp active
      exact ⟨handler, rest, y, label, isCatch, top, matched,
        by
          rcases s with ⟨⟨point, registers, activeHandlers, pending⟩, saved, process⟩
          change activeHandlers = _ at sourceStack
          subst activeHandlers
          rw [State.raise, unwind.eq_def]
          rfl,
        agreement.unwind_head exc sourceStack⟩

/-- The landing instruction consumes the same pending try exception on both
machines. The compiled destination slots need not be the BEAM X registers. -/
theorem caught_try_steps {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {s t : State World}
    {handler targetHandler : Handler} {exc targetExc : Exception} {slot : Nat}
    {writes : List Nat} {regs : RegFile}
    (payload : caughtPayload s.frame = caughtPayload t.frame)
    (caught : s.frame.caught = some (handler, exc))
    (targetCaught : t.frame.caught = some (targetHandler, targetExc))
    (slotEq : handler.slot = slot) (kind : handler.kind = .tryHandler)
    (sourceAt : source.fetch s.frame.point = some (.reference (.tryCase slot)))
    (targetAt : program.fetch t.frame.point = some (.landing .tryHandler writes))
    (written : FullSsa.bindResults t.frame.regs writes (LiftSsaExt.landingValues runtime .tryHandler exc) = some regs) :
    let sourceRegs := (s.frame.regs.write 0 (.atom (Beam.classAtom exc.cls))).write 1 exc.reason
    let landed := sourceRegs.write 2 (.rawStacktrace exc.cls exc.stacktrace)
    LiftGuard.sourceStep runtime source s = .next [] { s.advance with frame :=
      { s.advance.frame with regs := landed, caught := none } } ∧
    LiftSsaExt.step runtime program t = .next [] { t.advance with frame :=
      { t.advance.frame with regs, caught := none } } := by
  dsimp only
  have same := payload
  simp only [caughtPayload, caught, targetCaught, Option.map_some, Option.some.injEq, Prod.mk.injEq] at same
  obtain ⟨sameKind, rfl⟩ := same
  refine ⟨?_, LiftSsaExt.landing_step runtime program t targetAt targetCaught (sameKind.symm.trans kind) written⟩
  rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
  simp [FullBeam.exec, tryCase, caught, slotEq, kind]

/-- The caught BEAM `catch_end` and the compiled `CatchValue` reader produce
the same X0 value and clear the pending exception. -/
theorem caught_catch_steps {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {s t : State World}
    {handler targetHandler : Handler} {exc targetExc : Exception} {slot dst : Nat}
    (payload : caughtPayload s.frame = caughtPayload t.frame)
    (caught : s.frame.caught = some (handler, exc))
    (targetCaught : t.frame.caught = some (targetHandler, targetExc))
    (slotEq : handler.slot = slot) (kind : handler.kind = .catchHandler)
    (sourceAt : source.fetch s.frame.point = some (.reference (.catchEnd slot)))
    (targetAt : program.fetch t.frame.point = some (.landing .catchHandler [dst])) :
    ∃ value, LiftSsaExt.landingValues runtime .catchHandler exc = [value] ∧
      LiftGuard.sourceStep runtime source s = .next [] { s.advance with frame :=
        { s.advance.frame with regs := s.frame.regs.write 0 value, caught := none } } ∧
      LiftSsaExt.step runtime program t = .next [] { t.advance with frame :=
        { t.advance.frame with regs := t.frame.regs.write dst value, caught := none } } := by
  have same := payload
  simp only [caughtPayload, caught, targetCaught, Option.map_some, Option.some.injEq, Prod.mk.injEq] at same
  obtain ⟨sameKind, rfl⟩ := same
  let value := match exc.cls with
    | .throw => exc.reason
    | .exit => .tuple [.atom runtime.exceptionExitAtom, exc.reason]
    | .error => .tuple [.atom runtime.exceptionExitAtom, .tuple [exc.reason, exc.stacktrace]]
  refine ⟨value, rfl, ?_, ?_⟩
  · rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
    simp [FullBeam.exec, catchEnd, caught, slotEq, kind, value]
    rfl
  · exact LiftSsaExt.landing_step runtime program t targetAt targetCaught (sameKind.symm.trans kind) rfl

/-- A live source point and a live SSA point in the same installed function.
The compiler state comes from the actual emission schedule. -/
structure FramePlacement (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (source target : Frame) where
  fn : ssa.SsaFunction
  lifted : LinkedLift core fn
  context : Frontend.Context
  block : Usize
  bytecode : Usize
  state : FnLift
  base : Nat
  offset : Nat
  current : U32
  dense : U32
  original : ssa.SsaBlock
  prefixRow : ssa.SsaBlock
  row : ssa.SsaBlock
  entry : ssa.SsaBlock
  visited : alloc.vec.Vec U32
  sameModule : context.module = lifted.input.m
  sourcePc : context.offsets[bytecode.val]? = some source.point.pc
  emission : lifted.emitsIn block bytecode state
  active : state.cur = some current
  prefixAt : state.blocks.val[current.val]? = some prefixRow
  originalAt : lifted.emitted.blocks.val[current.val]? = some original
  reachable : LiftReachability.Reachable lifted.emitted.blocks current.val
  visitedWidth : visited.val.length = lifted.emitted.blocks.val.length
  visitedRows : ∀ i, BeamcProofs.Ssa.marked visited.val i ↔ LiftReachability.Reachable lifted.emitted.blocks i
  rank : dense.val = LiftNumbering.reachableRank visited.val current.val
  sourceMod : source.point.modAtom = context.modAtom
  functionMod : context.modAtom = fn.mod_atom.val
  linked : (CoreToFullSsa.programLink (funIndex := none) core).callee fn.id = some (fn, base)
  rowAt : fn.blocks.val[dense.val]? = some row
  entryAt : fn.blocks.val.head? = some entry
  instructionPrefix : prefixRow.instrs.val <+: original.instrs.val
  widthLower : original.instrs.val.length ≤ row.instrs.val.length
  widthUpper : row.instrs.val.length ≤ original.instrs.val.length + 1
  offsetEq : offset = prefixRow.instrs.val.length + (row.instrs.val.length - original.instrs.val.length)
  targetPc : target.point = ⟨fn.mod_atom.val, CoreToFullSsa.blockPc fn base dense.val + offset⟩
  registers : LiftFrame.RegistersAgree state entry.params.val source.regs target.regs
  registerWidth : LiftFrame.RegistersSized state
  handlers : FrameHandlersAgree context state source target
  /-- The placement's front-end context is the reference decoding of the lifted module in the
  program `ProgOf.prog core` (when it names one): same linkage, the module's own literals. -/
  contextOrigin : ∀ src, ProgOf.prog core = some src →
    ∃ i, src.beam.modules.val[i]? = some lifted.input.m ∧
      Frontend.moduleContext src.link lifted.input.m (src.literals i) = some context

def FrameSite (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (source target : Frame) : Prop :=
  Nonempty (FramePlacement core source target)

/-- A checked production exception edge executes at the projected failure
instruction. The BEAM retains the actual Y slot from the lifter stack; SSA
transports the kind and pending value at its linked PC. -/
theorem matched_emitted_failure {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {state : FnLift} {edge : ssa.BlockId} {op : LiftSsaExt.Primitive}
    {args : List FullSsa.Operand} {writes : List Nat} {handler : LiftSsaExt.ExceptionTarget}
    {values : List FullVal} {exc : Exception} {events : Trace} {sProcess tProcess : Process World}
    (emitted : FnLift.exc_edge site.state site.lifted.input site.bytecode = ok (.Ok (some edge), state))
    (kind : ∀ y label isCatch, site.state.hstack.val.getLast? = some (y, label, isCatch) →
      handler.kind = if isCatch then .catchHandler else .tryHandler)
    (beamRun : LiftGuard.sourceStep runtime source s =
      (({ s with process := sProcess } : State World).raise exc).prepend events)
    (atCode : program.fetch t.frame.point = some (.caughtPrimitive op args writes handler))
    (read : args.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (failed : op.eval runtime t.currentModule t.process values = .failed exc tProcess events) :
    ∃ s' t', LiftGuard.sourceStep runtime source s = .next events s' ∧
      LiftSsaExt.step runtime program t = .next events t' ∧
      LandedHandlersAgree site.context site.state s'.frame t'.frame ∧
      s'.stack = s.stack ∧ t'.stack = t.stack ∧ s'.process = sProcess ∧ t'.process = tProcess ∧
      s'.frame.regs = s.frame.regs ∧ t'.frame.regs = t.frame.regs ∧
      t'.frame.point = ⟨t.currentModule, handler.pc⟩ := by
  obtain ⟨beamHandler, rest, y, label, isCatch, top, handlerRow, raised, paired⟩ :=
    emitted_exception_handler (s := { s with process := sProcess }) (t := t)
      exc emitted site.handlers
  let s' : State World := ⟨LiftSsaExt.handlerLanding s.frame beamHandler rest exc, s.stack, sProcess⟩
  let arrival := t.atPc handler.pc
  let t' : State World := ⟨{ arrival.frame with caught := some (handler.handler, exc) }, t.stack, tProcess⟩
  have sameKind : handler.handler.kind = beamHandler.kind := (kind _ _ _ top).trans handlerRow.2.2.symm
  refine ⟨s', t', ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [beamRun, raised]
    simp [TracedStep.prepend, s']
  · rw [LiftSsaExt.caught_primitive_step runtime program t atCode read failed]
    simp [LiftSsaExt.exceptionEdge, TracedStep.prepend, t', arrival, State.atPc]
  · exact ⟨paired.1, paired.2.1, by simp [caughtPayload, s', t', LiftSsaExt.handlerLanding, sameKind]⟩

private theorem FramePlacement.advance_source {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source target nextSource nextTarget : Frame}
    (site : FramePlacement core source target) {next : Usize} {after : FnLift}
    (sourcePoint : nextSource.point = { source.point with pc := source.point.pc + 1 })
    (targetPoint : nextTarget.point = target.point)
    (offset : site.context.offsets[next.val]? = some (source.point.pc + 1))
    (emission : site.lifted.emitsIn site.block next after)
    (active : after.cur = some site.current)
    (row : after.blocks.val[site.current.val]? = some site.prefixRow)
    (registerWidth : LiftFrame.RegistersSized after)
    (registers : LiftFrame.RegistersAgree after site.entry.params.val nextSource.regs nextTarget.regs)
    (handlers : FrameHandlersAgree site.context after nextSource nextTarget) :
    FrameSite core nextSource nextTarget := by
  exact ⟨{
    fn := site.fn
    lifted := site.lifted
    context := site.context
    block := site.block
    bytecode := next
    state := after
    base := site.base
    offset := site.offset
    current := site.current
    dense := site.dense
    original := site.original
    prefixRow := site.prefixRow
    row := site.row
    entry := site.entry
    visited := site.visited
    sameModule := site.sameModule
    sourcePc := by rwa [sourcePoint]
    emission
    active
    prefixAt := row
    originalAt := site.originalAt
    reachable := site.reachable
    visitedWidth := site.visitedWidth
    visitedRows := site.visitedRows
    rank := site.rank
    sourceMod := by rw [sourcePoint]; exact site.sourceMod
    functionMod := site.functionMod
    linked := site.linked
    rowAt := site.rowAt
    entryAt := site.entryAt
    instructionPrefix := site.instructionPrefix
    widthLower := site.widthLower
    widthUpper := site.widthUpper
    offsetEq := site.offsetEq
    targetPc := targetPoint.trans site.targetPc
    registers
    registerWidth
    handlers
    contextOrigin := site.contextOrigin }⟩

private theorem FramePlacement.after_register_step {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {source target : Frame}
    (site : FramePlacement core source target) {next : Usize} {after : FnLift} (regs : RegFile)
    (offset : site.context.offsets[next.val]? = some (source.point.pc + 1))
    (emission : site.lifted.emitsIn site.block next after)
    (shape : after = { site.state with regs := after.regs })
    (width : after.regs.val.length = site.state.regs.val.length)
    (registers : LiftFrame.RegistersAgree after site.entry.params.val regs target.regs) :
    FrameSite core { source with point := { source.point with pc := source.point.pc + 1 }, regs } target := by
  refine site.advance_source rfl rfl offset emission ?_ ?_ ?_ registers ?_
  · rw [shape]
    exact site.active
  · rw [shape]
    exact site.prefixAt
  · have sameLayout := congrArg FnLift.lay shape
    change after.lay = site.state.lay at sameLayout
    unfold LiftFrame.RegistersSized
    rw [sameLayout, width]
    exact site.registerWidth
  · rw [shape]
    exact site.handlers

theorem FramePlacement.after_handler_stack {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source target nextSource nextTarget : Frame} (site : FramePlacement core source target)
    {ins : beam.BeamInstr} {stop skip : Usize} {after : FnLift}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : LiftFrame.HandlerStackOpcode ins.opcode)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (source.point.pc + 1))
    (sourcePoint : nextSource.point = { source.point with pc := source.point.pc + 1 })
    (targetPoint : nextTarget.point = target.point)
    (sourceRegs : nextSource.regs = source.regs) (targetRegs : nextTarget.regs = target.regs)
    (handlers : ∀ effect, FnLift.eff site.state site.bytecode = ok effect →
      FnLift.apply_stack site.state.hstack effect = ok (true, after.hstack) →
      FrameHandlersAgree site.context after nextSource nextTarget) :
    FrameSite core nextSource nextTarget := by
  obtain ⟨skipEq, _, slot, _, _, bounded, applied⟩ :=
    LiftFrame.handler_stack_dispatch_fields bytecode opcode dispatch
  subst skip
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have nextIndex : next.val = site.bytecode.val + 1 := by simpa using width
  let cleared := match slot with
    | none => site.state
    | some r => { site.state with regs := site.state.regs.set (UScalar.cast .Usize r) none }
  change FnLift.apply_hstack cleared site.lifted.input site.bytecode = ok (.Ok (), after) at applied
  obtain ⟨shape, effect, analyzed, stack⟩ := LiftFrame.apply_hstack_fields applied
  have stackSame : cleared.hstack = site.state.hstack := by cases slot <;> rfl
  have effectSame : FnLift.eff cleared site.bytecode = FnLift.eff site.state site.bytecode := by
    cases slot <;> rfl
  have sameLayout : after.lay = site.state.lay := by
    rw [shape]
    cases slot <;> rfl
  have sizedAndSurviving :
      after.regs.val.length = site.state.regs.val.length ∧
      ∀ (i : Nat) (id : ssa.ValId), after.regs.val[i]? = some (some id) →
        site.state.regs.val[i]? = some (some id) := by
    rw [shape]
    cases slot with
    | none => exact ⟨rfl, fun _ _ h => h⟩
    | some slot =>
      have registerShape : cleared.regs.val = site.state.regs.val.set slot.val none := by
        simp [cleared, alloc.vec.Vec.set_val_eq]
      change cleared.regs.val.length = _ ∧ ∀ i id, cleared.regs.val[i]? = _ → _
      rw [registerShape, List.length_set]
      refine ⟨rfl, fun i id bound => ?_⟩
      by_cases equal : slot.val = i
      · subst i
        rw [List.getElem?_set_self (bounded slot rfl)] at bound
        cases bound
      · rwa [List.getElem?_set_ne equal] at bound
  refine site.advance_source sourcePoint targetPoint (by rwa [nextIndex]) emission ?_ ?_ ?_ ?_ ?_
  · rw [shape]
    cases slot <;> exact site.active
  · rw [shape]
    cases slot <;> exact site.prefixAt
  · unfold LiftFrame.RegistersSized
    rw [sameLayout, sizedAndSurviving.1]
    exact site.registerWidth
  · rw [sourceRegs, targetRegs]
    constructor
    · intro i inX id bound
      rw [sameLayout] at inX
      exact site.registers.1 i inX id (sizedAndSurviving.2 _ _ bound)
    · intro i inY id bound
      rw [sameLayout] at inY bound
      exact site.registers.2 i inY id (sizedAndSurviving.2 _ _ bound)
    · intro i inX id bound
      rw [sameLayout] at inX
      exact site.registers.x_defined i inX id (sizedAndSurviving.2 _ _ bound)
    · intro i inY id bound
      rw [sameLayout] at inY bound
      exact site.registers.y_defined i inY id (sizedAndSurviving.2 _ _ bound)
    · intro i inF id bound
      rw [sameLayout] at inF bound
      exact site.registers.f_agree i inF id (sizedAndSurviving.2 _ _ bound)
    · intro i inF id bound
      rw [sameLayout] at inF bound
      exact site.registers.f_defined i inF id (sizedAndSurviving.2 _ _ bound)
  · exact handlers effect (effectSame ▸ analyzed) (stackSame ▸ stack)

/-- The cursor after a handler end (`FramePlacement.after_handler_stack` for `catch_end` and `try_end`). -/
theorem FramePlacement.after_handler_end {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source target nextSource nextTarget : Frame} (site : FramePlacement core source target)
    {ins : beam.BeamInstr} {stop skip : Usize} {after : FnLift}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 63#u16 ∨ ins.opcode = 105#u16)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (source.point.pc + 1))
    (sourcePoint : nextSource.point = { source.point with pc := source.point.pc + 1 })
    (targetPoint : nextTarget.point = target.point)
    (sourceRegs : nextSource.regs = source.regs) (targetRegs : nextTarget.regs = target.regs)
    (handlers : ∀ effect, FnLift.eff site.state site.bytecode = ok effect →
      FnLift.apply_stack site.state.hstack effect = ok (true, after.hstack) →
      FrameHandlersAgree site.context after nextSource nextTarget) :
    FrameSite core nextSource nextTarget :=
  site.after_handler_stack bytecode (.inr opcode) dispatch stopAt within offset sourcePoint targetPoint
    sourceRegs targetRegs handlers

/-- A normal `catch_end` or `try_end` changes only the source point and
handler list. The compiler's static pop has no linked SSA instruction. -/
theorem production_normal_handler_end_site {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {source target : Frame}
    (site : FramePlacement core source target)
    {ins : beam.BeamInstr} {stop skip : Usize} {handler : Handler} {rest : List Handler}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 63#u16 ∨ ins.opcode = 105#u16) {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (source.point.pc + 1))
    (uncaught : source.caught = none) (active : source.handlers = handler :: rest) :
    FrameSite core { source with point := { source.point with pc := source.point.pc + 1 }, handlers := rest } target := by
  refine site.after_handler_end bytecode opcode dispatch stopAt within offset rfl rfl rfl rfl ?_
  intro effect analyzed stack
  obtain ⟨_, _, _, _, noPush, pop, noTrim⟩ := site.lifted.computed_handler_end_effect site.emission
    bytecode (opcode.imp_right Or.inl) analyzed
  exact site.handlers.normal_pop active noPush pop noTrim stack

/-- Paired unwinding skips frames without a handler and stops at the same
saved call on both sides. The BEAM keeps its own Y slot and outer handlers. -/
inductive SavedCallProtection (source target : Continuation) : Prop
  | unprotected : source.frame.handlers = [] → target.frame.handlers = [] →
      source.callHandler = none → target.callHandler = none →
      SavedCallProtection source target
  | guarded (beam ssa : Handler) (outer : List Handler) :
      source.frame.handlers = beam :: outer → target.frame.handlers = [ssa] →
      beam.kind = ssa.kind → source.callHandler = none → target.callHandler = none →
      SavedCallProtection source target

/-- An exception arriving at a linked landing can still be in a synthetic
catch row, before the usual paired bytecode and compiler cursor resumes. The
source is at its handler's label or, after passing it, just past it. -/
def PendingLanding (source target : Frame) : Prop :=
  ∃ (beam ssa : Handler) (exc : Exception),
    source.caught = some (beam, exc) ∧ target.caught = some (ssa, exc) ∧
      beam.kind = ssa.kind ∧ (source.point.pc = beam.target ∨ source.point.pc = beam.target + 1) ∧
      target.point.pc = ssa.target ∧ target.handlers = []

/-- A branch or call can land on a BEAM label skipped by the compiled
block initializer. Its first emitted bytecode cursor is already linked. -/
def PendingBlockLabel (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (source target : Frame) : Prop :=
  ∃ site : FramePlacement core { source with point := { source.point with pc := source.point.pc + 1 } } target,
    ∃ (index : Usize) (instruction : beam.BeamInstr),
      site.state.bstart.val[site.block.val]? = some index ∧
      index.val + 1 = site.bytecode.val ∧
      site.context.offsets[index.val]? = some source.point.pc ∧
      site.lifted.input.m.code.val[index.val]? = some instruction ∧ instruction.opcode = 1#u16

/-- Silent linked instructions before a function body or around an exception
reader. The path follows inserted reduction checks and heap-check GC safepoints, and
transfers edge arguments to the next block's parameters, preserving any pending exception. -/
inductive LandingPrefixAt (program : LiftSsaExt.Program) : Frame → Frame → Nat → Prop
  | done (frame : Frame) : LandingPrefixAt program frame frame 0
  | check {frame final : Frame} {cost count : Nat} :
      program.fetch frame.point = some (.reference (.control (.checkReductions cost))) →
      LandingPrefixAt program { frame with point := { frame.point with pc := frame.point.pc + 1 } } final count →
      LandingPrefixAt program frame final (count + 1)
  | safepoint {frame final : Frame} {words count : Nat} :
      program.fetch frame.point = some (.reference (.prim ⟨.gcSafepoint words, [], [], none⟩)) →
      LandingPrefixAt program { frame with point := { frame.point with pc := frame.point.pc + 1 } } final count →
      LandingPrefixAt program frame final (count + 1)
  | jump {frame final : Frame} {edge : FullSsa.Edge} {writes : List (Nat × FullVal)} {count : Nat} :
      program.fetch frame.point = some (.reference (.control (.condBr (.constant (.bool true)) edge edge))) →
      edge.arguments.mapM (fun (slot, operand) => (operand.read frame.regs).map (slot, ·)) = some writes →
      LandingPrefixAt program
        { frame with
          point := { frame.point with pc := edge.target }
          regs := writes.foldl (fun regs (slot, value) => regs.write slot value) frame.regs } final count →
      LandingPrefixAt program frame final (count + 1)

def LandingPrefix (program : LiftSsaExt.Program) (first last : Frame) : Prop :=
  ∃ count, LandingPrefixAt program first last count

/-- **The row of an exception edge leads to the handler's label.** From the target's landing in `ssa`:
* `try`: a silent path to the label's block, where the pair is at a skipped label;
* `catch`: a silent path to the `CatchValue` row, whose jump, for any caught value, leads silently to the label's block,
  where the pair is at a skipped label with the value in X0 on the source side.
The pair at the label is the one before the unwind (`caughtFrame`): the lifter's stack still has the handler's row.
Only the registers and modules of `source` and `target` count, not their program counters. -/
def HandlerLands (core : ssa.SsaProgram) [ProgOf core] (program : LiftSsaExt.Program) (beam : Handler)
    (outer : List Handler) (ssa : Handler) (source target : Frame) : Prop :=
  ∀ exc : Exception,
    (beam.kind = .tryHandler → ∃ landing,
      LandingPrefix program (LiftSsaExt.handlerLanding target ssa [] exc) landing ∧
      PendingBlockLabel core (caughtFrame (LiftSsaExt.handlerLanding source beam outer exc) beam)
        { landing with caught := none }) ∧
    (beam.kind = .catchHandler → ∃ (landing : Frame) (dst : Nat) (edge : FullSsa.Edge),
      LandingPrefix program (LiftSsaExt.handlerLanding target ssa [] exc) landing ∧
      landing.regs = target.regs ∧
      program.fetch landing.point = some (.landing .catchHandler [dst]) ∧
      program.fetch { landing.point with pc := landing.point.pc + 1 } =
        some (.reference (.control (.condBr (.constant (.bool true)) edge edge))) ∧
      ∀ value, ∃ (writes : List (Nat × FullVal)) (resumed : Frame),
        edge.arguments.mapM (fun (slot, operand) =>
          (operand.read (target.regs.write dst value)).map (slot, ·)) = some writes ∧
        (∀ caught, LandingPrefix program
          { landing with
            point := { landing.point with pc := edge.target }
            regs := writes.foldl (fun rs (slot, value) => rs.write slot value) (target.regs.write dst value)
            caught := caught } { resumed with caught := caught }) ∧
        PendingBlockLabel core
          { caughtFrame (LiftSsaExt.handlerLanding source beam outer exc) beam with regs := source.regs.write 0 value }
          resumed)

/-- `HandlerLands` reads only the modules and registers of the two frames. -/
theorem HandlerLands.of_same {core : ssa.SsaProgram} [ProgOf core] {program : LiftSsaExt.Program} {beam ssa : Handler}
    {outer : List Handler} {source target source' target' : Frame}
    (lands : HandlerLands core program beam outer ssa source target)
    (sourceMod : source'.point.modAtom = source.point.modAtom) (sourceRegs : source'.regs = source.regs)
    (targetMod : target'.point.modAtom = target.point.modAtom) (targetRegs : target'.regs = target.regs) :
    HandlerLands core program beam outer ssa source' target' := by
  obtain ⟨⟨_, _⟩, _, _, _⟩ := source
  obtain ⟨⟨_, _⟩, _, _, _⟩ := source'
  obtain ⟨⟨_, _⟩, _, _, _⟩ := target
  obtain ⟨⟨_, _⟩, _, _, _⟩ := target'
  dsimp only at sourceMod sourceRegs targetMod targetRegs
  subst sourceMod sourceRegs targetMod targetRegs
  exact lands

/-- **An exception edge meets the source's innermost handler**: the same kind, and its row leads to the
handler's label (`HandlerLands`). -/
def HandlersMeet (core : ssa.SsaProgram) [ProgOf core] (program : LiftSsaExt.Program) (beam : Handler)
    (outer : List Handler) (ssa : Handler) (source target : Frame) : Prop :=
  beam.kind = ssa.kind ∧ HandlerLands core program beam outer ssa source target

/-- **The landing relation of a run.** Both sides carry the same exception at their handlers
(`PendingLanding`), and the target's handler row leads to the label of the source's handler. -/
def CaughtLanding (core : ssa.SsaProgram) [ProgOf core] (program : LiftSsaExt.Program) (source target : Frame) : Prop :=
  PendingLanding source target ∧
    ∀ beam ssa exc exc', source.caught = some (beam, exc) → target.caught = some (ssa, exc') →
      HandlerLands core program beam source.handlers ssa source target

/-- Unwinding both sides into handlers that meet gives a landing pair. -/
theorem HandlersMeet.landing {core : ssa.SsaProgram} [ProgOf core] {program : LiftSsaExt.Program} {beam ssa : Handler}
    {outer : List Handler} {source target : Frame} (meet : HandlersMeet core program beam outer ssa source target)
    (exc : Exception) :
    CaughtLanding core program (LiftSsaExt.handlerLanding source beam outer exc)
      (LiftSsaExt.handlerLanding target ssa [] exc) := by
  refine ⟨⟨beam, ssa, exc, rfl, rfl, meet.1, .inl rfl, rfl, rfl⟩, fun beam' ssa' _ _ sourceCaught targetCaught => ?_⟩
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj sourceCaught)
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj targetCaught)
  exact meet.2.of_same rfl rfl rfl rfl

/-- The handlers of a saved pair of frames meet at the source's label (`HandlerLands`). -/
def SavedLanding (core : ssa.SsaProgram) [ProgOf core] (program : LiftSsaExt.Program) (source target : Frame) : Prop :=
  ∀ beam outer ssa, source.handlers = beam :: outer → target.handlers = [ssa] →
    HandlerLands core program beam outer ssa source target

theorem SavedLanding.clear {core : ssa.SsaProgram} [ProgOf core] {program : LiftSsaExt.Program} {source target : Frame}
    (clear : source.handlers = []) : SavedLanding core program source target :=
  fun _ _ _ handlers => nomatch clear.symm.trans handlers

theorem HandlersMeet.saved {core : ssa.SsaProgram} [ProgOf core] {program : LiftSsaExt.Program} {beam ssa : Handler}
    {outer : List Handler} {source target source' target' : Frame}
    (meet : HandlersMeet core program beam outer ssa source target)
    (active : source'.handlers = beam :: outer) (guard : target'.handlers = [ssa])
    (sourceMod : source'.point.modAtom = source.point.modAtom := by rfl)
    (sourceRegs : source'.regs = source.regs := by rfl)
    (targetMod : target'.point.modAtom = target.point.modAtom := by rfl)
    (targetRegs : target'.regs = target.regs := by rfl) :
    SavedLanding core program source' target' := by
  intro beam' outer' ssa' active' guard'
  obtain ⟨rfl, rfl⟩ := List.cons.inj (active.symm.trans active')
  obtain ⟨rfl, _⟩ := List.cons.inj (guard.symm.trans guard')
  exact meet.2.of_same sourceMod sourceRegs targetMod targetRegs

/-- A raise may first materialize its arguments. The resulting exception
either enters a linked local handler or uses the shared saved-frame unwind. -/
inductive RaiseTarget (runtime : Runtime World) (program : LiftSsaExt.Program) (core : ssa.SsaProgram) [ProgOf core]
    (s t : State World) (exception : Exception) : Prop
  | saved {ready : State World} {setupEvents : Trace} :
      LiftBranchTrace.Prefix runtime program t ready setupEvents →
      s.frame.handlers = [] → t.frame.handlers = [] →
      LiftBranchTrace.RaiseInstruction runtime program ready exception none →
      RaiseTarget runtime program core s t exception
  | current {ready : State World} {setupEvents : Trace}
      {handler : Handler} {outer : List Handler} {edge : LiftSsaExt.ExceptionTarget} :
      LiftBranchTrace.Prefix runtime program t ready setupEvents →
      s.frame.handlers = handler :: outer → t.frame.handlers = [] →
      LiftBranchTrace.RaiseInstruction runtime program ready exception (some edge) →
      HandlersMeet core program handler outer edge.handler s.frame ready.frame →
      RaiseTarget runtime program core s t exception

/-- A saved caller stores both its resume PCs and the respective result
slots. The register agreement holds after placing any returned value. -/
def SavedFramesAgree (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (program : LiftSsaExt.Program) (source target : Continuation) : Prop :=
  ∃ dst, source.dst = 0 ∧ source.workerDsts = none ∧ target.workerDsts.getD [target.dst] = [dst] ∧
    (∀ value, FrameSite core
      { source.frame with regs := source.frame.regs.write 0 value }
      { (program.returnCaller target).frame with regs := (program.returnCaller target).frame.regs.write dst value }) ∧
    SavedLanding core program source.frame target.frame ∧ SavedCallProtection source target

/-- `count` iterations of the lifter's `bs_match` command loop (`lift_bs_match_loop`) from the
cursor `(state, k)`: each iteration finds `k` inside the command list and lifts one command with
`lift_bs_match_command`, which returns the index of the next command. -/
inductive BsMatchCommands (input : LiftInput) (commands : Slice beam.BeamArg) (context : ssa.ValId)
    (fail : U32) (index : Usize) : FnLift × Usize → Nat → FnLift × Usize → Prop
  | nil (cursor : FnLift × Usize) : BsMatchCommands input commands context fail index cursor 0 cursor
  | cons {state next : FnLift} {k k' : Usize} {count : Nat} {last : FnLift × Usize} :
      k.val < commands.val.length →
      FnLift.lift_bs_match_command state input commands k context fail index = ok (.Ok k', next) →
      BsMatchCommands input commands context fail index (next, k') count last →
      BsMatchCommands input commands context fail index (state, k) (count + 1) last

/-- **A source frame inside a combined bit match (`bs_match`, opcode 182).** The reference front
end lowers `bs_match` to a context snapshot `move Context → 2048` followed by one piece per
command (`Frontend.lowerInstruction`). `site` places the start of the instruction; the source has
run the snapshot and the first `done` commands and stands on piece `done + 1`, which is the
command at `cursor`; the target stands at the lifter's cursor after emitting those `done`
commands. Registers agree under the lifter's register map at that cursor, and the snapshot slot
holds the value the lifter read for the match context. -/
structure MatchPiecePlacement (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (source target : Frame) where
  sourceStart : Frame
  targetStart : Frame
  site : FramePlacement core sourceStart targetStart
  instruction : beam.BeamInstr
  failArg : beam.BeamArg
  contextArg : beam.BeamArg
  commandsArg : beam.BeamArg
  fail : U32
  commands : Slice beam.BeamArg
  context : ssa.ValId
  afterRead : FnLift
  state : FnLift
  cursor : Usize
  done : Nat
  current : U32
  dense : U32
  original : ssa.SsaBlock
  prefixRow : ssa.SsaBlock
  row : ssa.SsaBlock
  offset : Nat
  fetched : site.lifted.input.m.code.val[site.bytecode.val]? = some instruction
  opcode : instruction.opcode = 182#u16
  arguments : instruction.args.val = [failArg, contextArg, commandsArg]
  failLabel : BeamcCore.Lift.ssa.lift.label_of failArg = ok fail
  commandList : BeamcCore.Lift.ssa.lift.list_of commandsArg = ok commands
  contextRead : FnLift.read site.state site.lifted.input contextArg site.bytecode = ok (.Ok context, afterRead)
  emitted : BsMatchCommands site.lifted.input commands context fail site.bytecode (afterRead, 0#usize) done
    (state, cursor)
  pending : cursor.val < commands.val.length
  sourcePoint : source.point = { sourceStart.point with pc := sourceStart.point.pc + (done + 1) }
  active : state.cur = some current
  prefixAt : state.blocks.val[current.val]? = some prefixRow
  originalAt : site.lifted.emitted.blocks.val[current.val]? = some original
  reachable : LiftReachability.Reachable site.lifted.emitted.blocks current.val
  rank : dense.val = LiftNumbering.reachableRank site.visited.val current.val
  rowAt : site.fn.blocks.val[dense.val]? = some row
  instructionPrefix : prefixRow.instrs.val <+: original.instrs.val
  widthLower : original.instrs.val.length ≤ row.instrs.val.length
  widthUpper : row.instrs.val.length ≤ original.instrs.val.length + 1
  offsetEq : offset = prefixRow.instrs.val.length + (row.instrs.val.length - original.instrs.val.length)
  targetPc : target.point = ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val + offset⟩
  registers : LiftFrame.RegistersAgree state site.entry.params.val source.regs target.regs
  registerWidth : LiftFrame.RegistersSized state
  handlers : FrameHandlersAgree site.context state source target
  snapshot : source.regs 2048 = target.regs (CoreToFullSsa.slot site.entry.params.val context)
  /-- Every SSA id bound to a register is already allocated at the piece's cursor. -/
  bindingsBelow : ∀ (i : Nat) (id : ssa.ValId), state.regs.val[i]? = some (some id) →
    id.val < state.val_types.val.length
  /-- The piece's cursor keeps the function's literal base. -/
  litBase : state.lit_base = site.lifted.emitted.lit_base
  /-- The piece's row is the instruction's starting row or a row opened after the function state was
  built (`LiftClosedRows.row_final`'s origin). -/
  origin : site.lifted.start.ssa_of.val[site.block.val]? = some current ∨
    site.lifted.start.blocks.val.length ≤ current.val

/-- **A source frame strictly inside a multi-piece lowering.** Exactly two opcodes lower to more
than one source piece (`Frontend.instructionWidth`): `loop_rec_end` (24: `recvNext ; jump L`) and
`bs_match` (182: `move Context → 2048` then one piece per command). Between their pieces the
source pc is no bytecode start, so no `FrameSite` holds there.
* `recvEnd`: both sides have done the receive step of a `loop_rec_end` placed by `site`. The
  source stands on its second piece `jump L`, the target on the lifter's `goto` right after its
  `recvNext` row, with the same registers and handlers as at the start. The next pair of steps is
  an ordinary jump (`jump L` against the `goto` edge), whose landing may be a `FrameSite` or a
  `PendingBlockLabel`.
* `matchPiece`: the source stands on a command of a `bs_match` (`MatchPiecePlacement`). -/
inductive PendingPieces (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (source target : Frame) : Prop
  | recvEnd {sourceStart targetStart : Frame} {instruction : beam.BeamInstr} {label : beam.BeamArg}
      {jumpTo : Nat} (site : FramePlacement core sourceStart targetStart) :
      site.lifted.input.m.code.val[site.bytecode.val]? = some instruction → instruction.opcode = 24#u16 →
      instruction.args.val = [label] → site.context.jumpTarget label = some jumpTo →
      source = { sourceStart with point := { sourceStart.point with pc := sourceStart.point.pc + 1 } } →
      target = { targetStart with point := { targetStart.point with pc := targetStart.point.pc + 1 } } →
      PendingPieces core source target
  | matchPiece : MatchPiecePlacement core source target → PendingPieces core source target

/-- **`recvEnd` start (G0b).** After the receive step of a placed `loop_rec_end` (no operands, no
results, so registers are unchanged), both frames are one piece further: `PendingPieces.recvEnd`.
This is the `PendingPieces` premise of `LocalStepSite.valuesPiece` for opcode 24 (with `ready = t`,
`writes = []`). -/
theorem PendingPieces.recvEnd_start {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    {instruction : beam.BeamInstr} {label : beam.BeamArg} {jumpTo : Nat}
    (site : FramePlacement core s.frame t.frame)
    (fetched : site.lifted.input.m.code.val[site.bytecode.val]? = some instruction)
    (opcode : instruction.opcode = 24#u16) (arguments : instruction.args.val = [label])
    (target : site.context.jumpTarget label = some jumpTo) :
    PendingPieces core (s.advance.withRegs s.frame.regs).frame (t.advance.withRegs t.frame.regs).frame :=
  .recvEnd site fetched opcode arguments target rfl rfl

structure StatesAgree (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (program : LiftSsaExt.Program) (s t : State World) : Prop where
  active : FrameSite core s.frame t.frame ∨ CaughtLanding core program s.frame t.frame ∨
    PendingBlockLabel core s.frame t.frame ∨ PendingPieces core s.frame t.frame
  saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack
  process : { s.process with reds := 0 } = { t.process with reds := 0 }

theorem PendingPieces.uncaught {core : ssa.SsaProgram} [ProgOf core] {source target : Frame}
    (pieces : PendingPieces core source target) : source.caught = none := by
  cases pieces with
  | recvEnd site _ _ _ _ sourceEq _ =>
    subst sourceEq
    exact site.handlers.uncaught
  | matchPiece piece => exact piece.handlers.uncaught

/-- A frame with a caught exception agrees only as a landing: every placement is free of one. -/
theorem StatesAgree.caught_landing {core : ssa.SsaProgram} [ProgOf core] {program : LiftSsaExt.Program} {s t : State World}
    (agreement : StatesAgree core program s t) {pair : Handler × Exception} (caught : s.frame.caught = some pair) :
    CaughtLanding core program s.frame t.frame := by
  rcases agreement.active with ⟨⟨site⟩⟩ | landing | ⟨site, _⟩ | pieces
  · cases site.handlers.uncaught.symm.trans caught
  · exact landing
  · have uncaught : s.frame.caught = none := site.handlers.uncaught
    cases uncaught.symm.trans caught
  · cases pieces.uncaught.symm.trans caught

/-- When the current frames have no handler, a continuing source unwind
finds the same protected caller on the linked stack. -/
theorem paired_saved_unwind {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program}
    {left right : List Continuation}
    (saved : List.Forall₂ (SavedFramesAgree core program) left right)
    (leftProcess rightProcess : Process World) (exception : Exception)
    (sourceFrame targetFrame : Frame)
    (sourceClear : sourceFrame.handlers = []) (targetClear : targetFrame.handlers = [])
    {trace : Trace} {arrived : State World}
    (ran : unwind leftProcess exception sourceFrame left = .next trace arrived) :
    ∃ targetArrival, unwind rightProcess exception targetFrame right = .next trace targetArrival ∧
      CaughtLanding core program arrived.frame targetArrival.frame ∧
      List.Forall₂ (SavedFramesAgree core program) arrived.stack targetArrival.stack ∧
      arrived.process = leftProcess ∧ targetArrival.process = rightProcess := by
  induction saved generalizing sourceFrame targetFrame with
  | nil =>
    rw [unwind.eq_def] at ran
    simp only [sourceClear] at ran
    cases ran
  | @cons beam ssa beamRest ssaRest head tail ih =>
    obtain ⟨_, _, _, _, _, lands, protection⟩ := head
    cases protection with
    | unprotected beamClear ssaClear beamPlain ssaPlain =>
      rw [unwind.eq_def] at ran
      simp only [sourceClear, beamPlain] at ran
      obtain ⟨next, moved, landing, suffix, beamProcess, ssaProcess⟩ :=
        ih beam.frame ssa.frame beamClear ssaClear ran
      refine ⟨next, ?_, landing, suffix, beamProcess, ssaProcess⟩
      rw [unwind.eq_def]
      simpa only [targetClear, ssaPlain] using moved
    | guarded beamHandler ssaHandler outer beamHandlers ssaHandlers kind beamPlain ssaPlain =>
      have beamRun := LiftSsaExt.unwind_to_saved_handler leftProcess exception sourceFrame []
        beamRest beam beamHandler outer sourceClear (by simp) (by simp) beamPlain beamHandlers
      have ssaRun := LiftSsaExt.unwind_to_saved_handler rightProcess exception targetFrame []
        ssaRest ssa ssaHandler [] targetClear (by simp) (by simp) ssaPlain ssaHandlers
      simp only [List.nil_append] at beamRun ssaRun
      obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic ran beamRun
      exact ⟨_, ssaRun, HandlersMeet.landing ⟨kind, lands _ _ _ beamHandlers ssaHandlers⟩ exception,
        tail, rfl, rfl⟩

inductive CallContinuationsAgree (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (program : LiftSsaExt.Program) (s t : State World) : CallMode → CallMode → Prop
  | tail : CallContinuationsAgree core program s t .tail .tail
  | resume (dst : Nat) : SavedFramesAgree core program ⟨s.advance.frame, 0, none, none⟩
      ⟨t.advance.frame, 0, some [dst], none⟩ → CallContinuationsAgree core program s t (.keep 0) (.keepMany [dst])
  | resumeSingle (dst : Nat) : SavedFramesAgree core program ⟨s.advance.frame, 0, none, none⟩
      ⟨t.advance.frame, dst, none, none⟩ → CallContinuationsAgree core program s t (.keep 0) (.keep dst)

theorem call_preserves_agreement {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program} (runtime : Runtime World)
    (s t : State World) (sourceEntry targetEntry : Point) (values : List FullVal)
    {sourceMode targetMode : CallMode}
    (agreement : StatesAgree core program s t)
    (continuations : CallContinuationsAgree core program s t sourceMode targetMode)
    (callee : FrameSite core ⟨sourceEntry, fun i => values[i]?, [], none⟩
      ⟨targetEntry, fun i => values[i]?, [], none⟩) :
    StatesAgree core program (afterCall (s.charge runtime 1).2 sourceEntry values sourceMode)
      (afterCall (t.charge runtime 1).2 targetEntry values targetMode) := by
  have sourceProcess : { (s.charge runtime 1).2.process with reds := 0 } = { s.process with reds := 0 } := rfl
  have targetProcess : { (t.charge runtime 1).2.process with reds := 0 } = { t.process with reds := 0 } := rfl
  refine ⟨.inl callee, ?_, sourceProcess.trans (agreement.process.trans targetProcess.symm)⟩
  cases continuations with
  | tail => exact agreement.saved
  | resume dst current | resumeSingle dst current => exact .cons current agreement.saved

/-- Popping paired continuations restores their frame relation with the
actual return value. The machine budgets need not agree. -/
theorem return_preserves_agreement {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program} (s t : State World)
    {beamCaller : Frame} {ssaCaller : Continuation} {beamStack ssaStack : List Continuation}
    {dst : Nat} (value : FullVal) (agreement : StatesAgree core program s t)
    (sourceStack : s.stack = ⟨beamCaller, 0, none, none⟩ :: beamStack)
    (targetStack : t.stack = ssaCaller :: ssaStack)
    (targetDsts : ssaCaller.workerDsts.getD [ssaCaller.dst] = [dst]) :
    StatesAgree core program ⟨{ beamCaller with regs := beamCaller.regs.write 0 value }, beamStack, s.process⟩
      ⟨{ (program.returnCaller ssaCaller).frame with
        regs := (program.returnCaller ssaCaller).frame.regs.write dst value },
        ssaStack, t.process⟩ := by
  have saved := agreement.saved
  rw [sourceStack, targetStack] at saved
  obtain ⟨head, rest⟩ := List.forall₂_cons.mp saved
  obtain ⟨dest, _, _, same, resume, _⟩ := head
  have id : dst = dest := List.singleton_inj.mp (targetDsts.symm.trans same)
  subst dest
  exact ⟨.inl (resume value), rest, agreement.process⟩

/-- A fallback application can be fetched as a plain control or with the
production exception edge at the same execution point. -/
def ApplyFetch (target : LiftSsaExt.Program) (point : Point) (modOp funOp : FullSsa.Operand)
    (operands : List FullSsa.Operand) (mode : CallMode) : Prop :=
  let call := FullSsa.Term.callApply modOp funOp operands mode
  target.fetch point = some (.reference (.control call)) ∨
    ∃ edge, target.fetch point = some (.caughtCall call edge)

/-- Extra events shared by the source and target export call. Entry into
compiled code leaves no suffix; a synchronous BIF records its outcome. -/
inductive ExportCallEvents (atoms : CallerSensitiveAtoms) (caller m f : Nat)
    (values : List FullVal) : Trace → Prop
  | entry : ExportCallEvents atoms caller m f values []
  | builtin (outcome : BifOutcome) :
      ExportCallEvents atoms caller m f values [(BifRequest.at atoms caller m f values).event outcome]

/-- Paired executions carry both real traces and both source and target
endpoints. A fallback can omit its application event only at a paired
source external call with the same module, function and arguments. -/
inductive ObservedSteps (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (runtime : Runtime World)
    (source : LiftGuard.SourceProgram) (target : LiftSsaExt.Program) :
    State World → State World → Trace → Trace → State World → State World → Prop where
  | ordinary {beam s beam' t : State World} {left right : Trace} :
      Steps (LiftGuard.sourceStep runtime source) beam left beam' →
      Steps (LiftSsaExt.step runtime target) s right t →
      eraseInternalEvents left = eraseInternalEvents right →
      ObservedSteps core runtime source target beam s left right beam' t
  | fallback {beam s0 s beam' t : State World} {m f : Nat} {args : List FullBeam.Src}
      {mode targetMode : CallMode} {modOperand funOperand : FullSsa.Operand}
      {operands : List FullSsa.Operand} {values : List FullVal} {events pre : Trace} :
      StatesAgree core target beam s0 → LiftBranchTrace.Prefix runtime target s0 s pre →
      source.fetch beam.frame.point = some (.reference (.callExt m f args mode)) →
      ApplyFetch target s.frame.point modOperand funOperand operands targetMode →
      args.mapM (FullBeam.Src.read beam.frame.regs) = some values →
      operands.mapM (FullSsa.Operand.read s.frame.regs) = some values →
      modOperand.read s.frame.regs = some (.atom m) →
      funOperand.read s.frame.regs = some (.atom f) →
      ExportCallEvents runtime.atoms beam.currentModule m f values events →
      LiftGuard.sourceStep runtime source beam = .next ((beam.charge runtime 1).1 ++ events) beam' →
      LiftSsaExt.step runtime target s = .next ((s.charge runtime 1).1 ++ [.evApply m f values] ++ events) t →
      ObservedSteps core runtime source target beam s ((beam.charge runtime 1).1 ++ events)
        ((s.charge runtime 1).1 ++ [.evApply m f values] ++ events) beam' t
  | append {beam s beam' t beam'' u : State World} {left right leftRest rightRest : Trace} :
      ObservedSteps core runtime source target beam s left right beam' t →
      ObservedSteps core runtime source target beam' t leftRest rightRest beam'' u →
      ObservedSteps core runtime source target beam s (left ++ leftRest) (right ++ rightRest) beam'' u

theorem ObservedSteps.runs {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {target : LiftSsaExt.Program}
    {beam s beam' t : State World} {left right : Trace}
    (observed : ObservedSteps core runtime source target beam s left right beam' t) :
    Steps (LiftGuard.sourceStep runtime source) beam left beam' ∧
      Steps (LiftSsaExt.step runtime target) s right t := by
  induction observed with
  | ordinary actual raw _ => exact ⟨actual, raw⟩
  | fallback _ _ _ _ _ _ _ _ _ sourceRun targetRun =>
    exact ⟨by simpa only [List.append_nil] using Steps.next sourceRun (.refl _),
      by simpa only [List.append_nil] using Steps.next targetRun (.refl _)⟩
  | append _ _ ih rest => exact ⟨ih.1.append rest.1, ih.2.append rest.2⟩

private theorem ObservedSteps.pair_step {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {target : LiftSsaExt.Program}
    {beam s beam' t : State World} {left right : Trace}
    (sourceStep : LiftGuard.sourceStep runtime source beam = .next left beam')
    (targetStep : LiftSsaExt.step runtime target s = .next right t)
    (observed : eraseInternalEvents left = eraseInternalEvents right) :
    ObservedSteps core runtime source target beam s left right beam' t :=
  .ordinary
    (by simpa only [List.append_nil] using Steps.next sourceStep (.refl _))
    (by simpa only [List.append_nil] using Steps.next targetStep (.refl _)) observed

/-- An ordinary linked return realizes a silent target segment and restores
the saved caller's whole-state relation. -/
theorem matched_return (runtime : Runtime World) {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (source : LiftGuard.SourceProgram)
    (program : LiftSsaExt.Program) (s t : State World)
    {beamCaller : Frame} {ssaCaller : Continuation} {beamStack ssaStack : List Continuation}
    {dst : Nat} {operand : FullSsa.Operand} {value : FullVal}
    (sourceAt : source.fetch s.frame.point = some (.reference (.ret (.reg 0))))
    (targetAt : program.fetch t.frame.point = some (.reference (.control (.retMany [operand]))))
    (sourceRead : s.frame.regs 0 = some value) (targetRead : operand.read t.frame.regs = some value)
    (sourceStack : s.stack = ⟨beamCaller, 0, none, none⟩ :: beamStack)
    (targetStack : t.stack = ssaCaller :: ssaStack)
    (targetDsts : ssaCaller.workerDsts.getD [ssaCaller.dst] = [dst])
    (agreement : StatesAgree core program s t) :
    let s' := ⟨{ beamCaller with regs := beamCaller.regs.write 0 value }, beamStack, s.process⟩
    let restored := (program.returnCaller ssaCaller).frame
    let t' := ⟨{ restored with regs := restored.regs.write dst value }, ssaStack, t.process⟩
    LiftGuard.sourceStep runtime source s = .next [] s' ∧
      ObservedSteps core runtime source program s t [] [] s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t [] t' ∧
      StatesAgree core program s' t' := by
  dsimp only
  obtain ⟨left, right⟩ := return_to_caller runtime source program s t sourceAt targetAt
    sourceRead targetRead sourceStack targetStack targetDsts
  exact ⟨left, ObservedSteps.pair_step left right rfl, .single right,
    return_preserves_agreement s t value agreement sourceStack targetStack targetDsts⟩

theorem observed_call (runtime : Runtime World) {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (source : LiftGuard.SourceProgram)
    (program : LiftSsaExt.Program)
    (s t : State World) (site : CallSite) {sourcePc targetPc : Nat}
    {args : List FullBeam.Src} {operands : List FullSsa.Operand} {values : List FullVal}
    {sourceMode targetMode : CallMode}
    (sourceAt : source.fetch s.frame.point = some (.reference (site.source sourcePc args sourceMode)))
    (targetAt : program.fetch t.frame.point =
      some (.reference (.control (site.target targetPc operands targetMode))))
    (sourceArgs : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (targetArgs : operands.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (resolves : site.resolves runtime source.tables program.tables t sourcePc targetPc values.length)
    (agreement : StatesAgree core program s t) :
    LiftGuard.sourceStep runtime source s = .next (s.charge runtime 1).1
      (afterCall (s.charge runtime 1).2 ⟨site.module s, sourcePc⟩ values sourceMode) ∧
    ObservedSteps core runtime source program s t (s.charge runtime 1).1
      ((t.charge runtime 1).1 ++ site.extraEvents values)
      (afterCall (s.charge runtime 1).2 ⟨site.module s, sourcePc⟩ values sourceMode)
      (afterCall (t.charge runtime 1).2 ⟨site.module t, targetPc⟩ values targetMode) ∧
    EmissionSpan (LiftSsaExt.step runtime program) t
      ((t.charge runtime 1).1 ++ site.extraEvents values)
      (afterCall (t.charge runtime 1).2 ⟨site.module t, targetPc⟩ values targetMode) := by
  obtain ⟨sourceStep, targetStep⟩ :=
    call_entry_steps runtime source program s t site sourceAt targetAt sourceArgs targetArgs resolves
  refine ⟨sourceStep, ?_, .single targetStep⟩
  cases site with
  | direct =>
    rw [show CallSite.direct.extraEvents values = [] from rfl, List.append_nil] at targetStep ⊢
    exact ObservedSteps.pair_step sourceStep targetStep
      ((charge_events runtime s).trans (charge_events runtime t).symm)
  | resolved m f =>
    rw [show (CallSite.resolved m f).extraEvents values = [] from rfl, List.append_nil] at targetStep ⊢
    exact ObservedSteps.pair_step sourceStep targetStep
      ((charge_events runtime s).trans (charge_events runtime t).symm)
  | selfImport m f =>
    rw [show (CallSite.selfImport m f).extraEvents values = [] from rfl, List.append_nil] at targetStep ⊢
    exact ObservedSteps.pair_step sourceStep targetStep
      ((charge_events runtime s).trans (charge_events runtime t).symm)
  | fallback m f modOperand funOperand =>
    obtain ⟨mRead, fRead, _, _, _⟩ := resolves
    simpa only [List.append_nil, CallSite.extraEvents] using
      (ObservedSteps.fallback agreement (LiftBranchTrace.Prefix.refl _ _ _) sourceAt (.inl targetAt) sourceArgs targetArgs mRead fRead .entry
        (by simpa only [List.append_nil] using sourceStep)
        (by simpa only [List.append_nil, CallSite.extraEvents] using targetStep))

private theorem ObservedSteps.pair_charged_step {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t s' t' : State World} {events : Trace}
    (left : LiftGuard.sourceStep runtime source s = .next ((s.charge runtime 1).1 ++ events) s')
    (right : LiftSsaExt.step runtime program t = .next ((t.charge runtime 1).1 ++ events) t') :
    ObservedSteps core runtime source program s t ((s.charge runtime 1).1 ++ events)
      ((t.charge runtime 1).1 ++ events) s' t' :=
  ObservedSteps.pair_step left right (by rw [eraseInternalEvents_append, eraseInternalEvents_append,
    charge_events runtime s, charge_events runtime t])

/-- **An uncharged source step against a silent target prefix and one target step that first
charges one reduction.** The prefix's events and the charge's events are runtime events
(`charge_events`), which `eraseInternalEvents` drops, so both sides observe the same events; the
reduction count itself is outside `StatesAgree` (its `process` field compares processes with
`reds := 0`). -/
theorem ObservedSteps.prefixed_target_charged_step {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {core : ssa.SsaProgram}
    [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t ready s' t' : State World} {setup events : Trace}
    (left : LiftGuard.sourceStep runtime source s = .next events s')
    (prelude : Steps (LiftSsaExt.step runtime program) t setup ready) (quiet : eraseInternalEvents setup = [])
    (right : LiftSsaExt.step runtime program ready = .next ((ready.charge runtime 1).1 ++ events) t') :
    ObservedSteps core runtime source program s t events (setup ++ ((ready.charge runtime 1).1 ++ events)) s' t' :=
  .ordinary (by simpa only [List.append_nil] using Steps.next left (.refl _))
    (prelude.append (by simpa only [List.append_nil] using Steps.next right (.refl _)))
    (by rw [eraseInternalEvents_append, quiet, List.nil_append, eraseInternalEvents_append,
      charge_events runtime ready, List.nil_append])

/-- Source and target operand reads for the three ways to reach an exported
function. Fetching the target is separate because the same instruction can
have an exception edge or be a plain control. -/
inductive ExportCallPair (runtime : Runtime World) (source : LiftGuard.SourceProgram) (s t : State World)
    (m f : Nat) (values : List FullVal) (dst : Nat) : FullSsa.Term → Trace → Trace → Prop
  | imported (args : List FullBeam.Src) (operands : List FullSsa.Operand) :
      source.fetch s.frame.point = some (.reference (.callExt m f args (.keep 0))) →
      args.mapM (FullBeam.Src.read s.frame.regs) = some values →
      operands.mapM (FullSsa.Operand.read t.frame.regs) = some values →
      runtime.isApply m f values.length = false →
      ExportCallPair runtime source s t m f values dst (.callImport m f operands (.keep dst)) [] []
  | fallback (args : List FullBeam.Src) (operands : List FullSsa.Operand)
      (modOp funOp : FullSsa.Operand) :
      source.fetch s.frame.point = some (.reference (.callExt m f args (.keep 0))) →
      args.mapM (FullBeam.Src.read s.frame.regs) = some values →
      operands.mapM (FullSsa.Operand.read t.frame.regs) = some values →
      modOp.read t.frame.regs = some (.atom m) →
      funOp.read t.frame.regs = some (.atom f) →
      runtime.isApply m f values.length = false →
      ExportCallPair runtime source s t m f values dst (.callApply modOp funOp operands (.keep dst)) [] [.evApply m f values]
  | applied (modArg funArg : FullBeam.Src) (args : List FullBeam.Src)
      (modOp funOp : FullSsa.Operand) (operands : List FullSsa.Operand) :
      source.fetch s.frame.point = some (.reference (.apply modArg funArg args (.keep 0))) →
      modArg.read s.frame.regs = some (.atom m) → funArg.read s.frame.regs = some (.atom f) →
      args.mapM (FullBeam.Src.read s.frame.regs) = some values →
      modOp.read t.frame.regs = some (.atom m) → funOp.read t.frame.regs = some (.atom f) →
      operands.mapM (FullSsa.Operand.read t.frame.regs) = some values →
      runtime.isApply m f values.length = false →
      ExportCallPair runtime source s t m f values dst (.callApply modOp funOp operands (.keep dst))
        [.evApply m f values] [.evApply m f values]
  | closure (fn : FullBeam.Src) (targetFn : FullSsa.Operand) (args : List FullBeam.Src)
      (operands : List FullSsa.Operand) (captures : List FullVal) :
      source.fetch s.frame.point = some (.reference (.callFun fn args (.keep 0))) →
      args.mapM (FullBeam.Src.read s.frame.regs) = some values →
      operands.mapM (FullSsa.Operand.read t.frame.regs) = some values →
      fn.read s.frame.regs = some (.fn (.exported m f values.length) captures) →
      targetFn.read t.frame.regs = some (.fn (.exported m f values.length) captures) →
      runtime.isApply m f values.length = false →
      ExportCallPair runtime source s t m f values dst (.callClosure targetFn operands (.keep dst))
        [.evFunCall (.exported m f values.length) values] [.evFunCall (.exported m f values.length) values]

theorem ExportCallPair.notApply {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {s t : State World} {m f dst : Nat} {values : List FullVal} {term : FullSsa.Term} {left right : Trace}
    (site : ExportCallPair runtime source s t m f values dst term left right) :
    runtime.isApply m f values.length = false := by
  cases site <;> assumption

theorem ExportCallPair.source_step {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {s t : State World} {m f dst : Nat} {values : List FullVal} {term : FullSsa.Term} {left right : Trace}
    (site : ExportCallPair runtime source s t m f values dst term left right) :
    LiftGuard.sourceStep runtime source s =
      (((invokeExport runtime source.tables.exports source.tables.funs (s.charge runtime 1).2 m f values
        (.keep 0)).prepend left).prepend (s.charge runtime 1).1) := by
  cases site with
  | imported args operands fetched read _
  | fallback args operands _ _ fetched read _ _ _ =>
    rw [LiftGuard.source_fetch_reference runtime source s fetched]
    simp [FullBeam.exec, read, callExt, TracedStep.prepend]
    cases invokeExport runtime source.tables.exports source.tables.funs (s.charge runtime 1).2 m f values
      (.keep 0) <;> rfl
  | applied _ _ _ _ _ _ fetched readMod readFun read _ _ _ =>
    rw [LiftGuard.source_fetch_reference runtime source s fetched]
    simp only [FullBeam.exec, readMod, readFun, read, apply]
  | closure fn targetFn args operands captures fetched read _ funRead _ =>
    rw [LiftGuard.source_fetch_reference runtime source s fetched]
    simp [FullBeam.exec, read, funRead, callFun]

theorem ExportCallPair.target_site {source : LiftGuard.SourceProgram} {s t : State World}
    {m f dst : Nat} {values : List FullVal} {term : FullSsa.Term} {left right : Trace}
    (site : ExportCallPair runtime source s t m f values dst term left right) :
    LiftSsaExt.ExportCallSite t.frame.regs m f values (.keep dst) term right := by
  cases site with
  | imported _ operands _ _ read => exact .imported operands read
  | fallback _ operands modOp funOp _ _ read mRead fRead => exact .applied modOp funOp operands mRead fRead read
  | applied _ _ _ modOp funOp operands _ _ _ _ mRead fRead read =>
    exact .applied modOp funOp operands mRead fRead read
  | closure _ targetFn _ operands captures _ _ read _ funRead => exact .closure targetFn operands captures funRead read

theorem ExportCallPair.observe {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t s' t' : State World}
    {m f dst : Nat} {values : List FullVal} {term : FullSsa.Term} {left right suffix : Trace}
    (site : ExportCallPair runtime source s t m f values dst term left right)
    (agreement : StatesAgree core program s t)
    (fetched : program.fetch t.frame.point = some (.reference (.control term)) ∨
      ∃ edge, program.fetch t.frame.point = some (.caughtCall term edge))
    (events : ExportCallEvents runtime.atoms s.currentModule m f values suffix)
    (beam : LiftGuard.sourceStep runtime source s = .next ((s.charge runtime 1).1 ++ left ++ suffix) s')
    (ssa : LiftSsaExt.step runtime program t = .next ((t.charge runtime 1).1 ++ right ++ suffix) t') :
    ObservedSteps core runtime source program s t
      ((s.charge runtime 1).1 ++ left ++ suffix) ((t.charge runtime 1).1 ++ right ++ suffix) s' t' := by
  cases site with
  | imported | applied | closure =>
    simp only [List.append_assoc] at beam ssa ⊢
    exact ObservedSteps.pair_charged_step beam ssa
  | fallback _ _ _ _ sourceAt sourceRead targetRead readMod readFun =>
    simp only [List.append_nil] at beam ⊢
    exact .fallback agreement (LiftBranchTrace.Prefix.refl _ _ _) sourceAt fetched sourceRead targetRead readMod readFun events beam ssa

/-- A fetched protected call enters a linked function with the decoded
arguments and, for local closures, the original captured environment. -/
inductive ProtectedCallSite (runtime : Runtime World) (source : LiftGuard.SourceProgram) (program : LiftSsaExt.Program)
    (s t : State World) (edge : LiftSsaExt.ExceptionTarget) :
    List FullVal → Point → Point → Nat → Option (List Nat) → Trace → Trace → Prop
  | direct (sourcePc targetPc : Nat) (dsts : List Nat)
      {args : List FullBeam.Src} {operands : List FullSsa.Operand} {values : List FullVal} :
      source.fetch s.frame.point = some (.reference (.callLocal sourcePc args (.keep 0))) →
      program.fetch t.frame.point = some (.caughtCall (.callDirect targetPc operands (.keepMany dsts)) edge) →
      args.mapM (FullBeam.Src.read s.frame.regs) = some values →
      operands.mapM (FullSsa.Operand.read t.frame.regs) = some values →
      ProtectedCallSite runtime source program s t edge values
        ⟨s.currentModule, sourcePc⟩ ⟨t.currentModule, targetPc⟩ 0 (some dsts) [] []
  | exported (m f sourcePc targetPc dst : Nat)
      {values : List FullVal} {term : FullSsa.Term} {left right : Trace} :
      ExportCallPair runtime source s t m f values dst term left right →
      program.fetch t.frame.point = some (.caughtCall term edge) →
      source.tables.exports m f values.length = .function sourcePc →
      program.tables.exports m f values.length = .function targetPc →
      ProtectedCallSite runtime source program s t edge values ⟨m, sourcePc⟩ ⟨m, targetPc⟩ dst none left right
  | localClosure (m index sourcePc targetPc dst : Nat)
      {fn : FullBeam.Src} {targetFn : FullSsa.Operand}
      {args : List FullBeam.Src} {operands : List FullSsa.Operand} {values captures : List FullVal} :
      source.fetch s.frame.point = some (.reference (.callFun fn args (.keep 0))) →
      program.fetch t.frame.point = some (.caughtCall (.callClosure targetFn operands (.keep dst)) edge) →
      args.mapM (FullBeam.Src.read s.frame.regs) = some values →
      operands.mapM (FullSsa.Operand.read t.frame.regs) = some values →
      fn.read s.frame.regs = some (.fn (.local m index values.length) captures) →
      targetFn.read t.frame.regs = some (.fn (.local m index values.length) captures) →
      source.tables.funs m index = some ⟨sourcePc, ⟨values.length, captures.length⟩⟩ →
      program.tables.funs m index = some ⟨targetPc, ⟨values.length, captures.length⟩⟩ →
      ProtectedCallSite runtime source program s t edge (values ++ captures) ⟨m, sourcePc⟩ ⟨m, targetPc⟩ dst none
        [.evFunCall (.local m index values.length) values] [.evFunCall (.local m index values.length) values]

theorem observed_protected_call {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t : State World}
    {edge : LiftSsaExt.ExceptionTarget} {values : List FullVal} {left right : Trace}
    {sourceEntry targetEntry : Point} {dst : Nat} {workerDsts : Option (List Nat)}
    (site : ProtectedCallSite runtime source program s t edge values sourceEntry targetEntry dst workerDsts left right)
    (clear : t.frame.handlers = []) (agreement : StatesAgree core program s t) :
    let s' := afterCall (s.charge runtime 1).2 sourceEntry values (.keep 0)
    let t' : State World := ⟨⟨targetEntry, fun i => values[i]?, [], none⟩,
      LiftSsaExt.protectedContinuation t edge dst workerDsts :: t.stack, (t.charge runtime 1).2.process⟩
    LiftGuard.sourceStep runtime source s = .next ((s.charge runtime 1).1 ++ left) s' ∧
      ObservedSteps core runtime source program s t ((s.charge runtime 1).1 ++ left)
        ((t.charge runtime 1).1 ++ right) s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t ((t.charge runtime 1).1 ++ right) t' := by
  intro s' t'
  have ran : LiftGuard.sourceStep runtime source s = .next ((s.charge runtime 1).1 ++ left) s' := by
    cases site with
    | direct _ _ _ sourceAt _ sourceRead _ =>
      rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
      simp [FullBeam.exec, callLocal, sourceRead, enterCall, afterCall, TracedStep.prepend, s',
        State.currentModule, State.charge]
    | exported _ _ _ _ _ pair _ sourceExport _ =>
      rw [pair.source_step, invokeExport_of_not_apply _ _ _ _ _ pair.notApply, invokeResolved, sourceExport]
      simp [enterCall, afterCall, TracedStep.prepend, s']
    | localClosure _ _ _ _ _ sourceAt _ sourceRead _ sourceFn _ sourceLookup _ =>
      rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
      simp [FullBeam.exec, callFun, sourceRead, sourceFn, sourceLookup, enterCall,
        afterCall, TracedStep.prepend, s']
  refine ⟨ran, ?_⟩
  cases site with
  | direct _ _ _ _ targetAt _ targetRead =>
    have targetRun := LiftSsaExt.caught_direct_entry runtime program t targetAt clear targetRead
    have ranTarget : LiftSsaExt.step runtime program t = .next ((t.charge runtime 1).1 ++ []) t' := by
      rwa [List.append_nil]
    exact ⟨ObservedSteps.pair_charged_step ran ranTarget, .single ranTarget⟩
  | exported _ _ _ _ _ pair targetAt _ targetExport =>
    have targetRun := LiftSsaExt.caught_export_entry runtime program t pair.target_site targetAt clear
      pair.notApply targetExport
    have observed := pair.observe agreement (.inr ⟨edge, targetAt⟩) .entry
      (by simpa only [List.append_nil] using ran) (by simpa only [List.append_nil] using targetRun)
    exact ⟨by simpa only [List.append_nil] using observed, .single targetRun⟩
  | localClosure _ _ _ _ _ _ targetAt _ targetRead _ targetFn _ targetLookup =>
    have targetRun := LiftSsaExt.caught_local_closure_entry runtime program t targetAt clear targetFn targetRead targetLookup
    exact ⟨ObservedSteps.pair_charged_step ran targetRun, .single targetRun⟩

theorem paired_sync_bif {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {program : LiftSsaExt.Program} {s t : State World} {m f : Nat} {args : List FullVal}
    {outcome : BifOutcome} {world : World} {bifTrace : Trace}
    (agreement : StatesAgree core program s t) (sameModule : s.currentModule = t.currentModule)
    (invoked : runtime.bifCall s.process s.currentModule m f args = (outcome, world, bifTrace)) :
    let sourceProcess := { (s.charge runtime 1).2.process with world }
    let targetProcess := { (t.charge runtime 1).2.process with world }
    runtime.callBif (s.charge runtime 1).2.process s.currentModule m f args =
      (outcome, sourceProcess, bifTrace) ∧
    runtime.callBif (t.charge runtime 1).2.process t.currentModule m f args =
      (outcome, targetProcess, bifTrace) ∧
    { sourceProcess with reds := 0 } = { targetProcess with reds := 0 } := by
  intro sourceProcess targetProcess
  refine ⟨?_, ?_, congrArg (fun (p : Process World) => { p with world }) agreement.process⟩
  · exact Runtime.callBif_of_bifStep invoked
  · apply Runtime.callBif_of_bifStep
    show runtime.bifCall t.process t.currentModule m f args = _
    rw [← sameModule, ← Runtime.bifCall_reds agreement.process, invoked]

/-- The events of a BIF call are those of an export call: none for a `pureOutcome` MFA, its
`evBif` otherwise. -/
theorem exportCallEvents_of_bifStep {runtime : Runtime World} {p : Process World} {w' : World} {caller m f : Nat}
    {values : List FullVal} {outcome : BifOutcome} {bifTrace : Trace}
    (h : runtime.bifCall p caller m f values = (outcome, w', bifTrace)) :
    ExportCallEvents runtime.atoms caller m f values bifTrace := by
  rcases Runtime.bifCall_trace_of h with rfl | rfl
  · exact .entry
  · exact .builtin _

/-- A protected export dispatch observes the same synchronous BIF outcome
and updated world. On failure each machine enters the handler captured by
that call, with the exact fallback application event accounted for. -/
theorem matched_protected_builtin {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t : State World}
    {m f dst : Nat} {values : List FullVal} {term : FullSsa.Term} {left right : Trace}
    {edge : LiftSsaExt.ExceptionTarget} {handler : Handler} {outer : List Handler}
    {outcome : BifOutcome} {world : World} {bifTrace : Trace}
    (site : ExportCallPair runtime source s t m f values dst term left right)
    (fetched : program.fetch t.frame.point = some (.caughtCall term edge))
    (agreement : StatesAgree core program s t)
    (sameModule : s.currentModule = t.currentModule)
    (sourceBuiltin : source.tables.exports m f values.length = .builtin)
    (targetBuiltin : program.tables.exports m f values.length = .builtin)
    (sourceHandler : s.frame.handlers = handler :: outer) (targetClear : t.frame.handlers = [])
    (kind : HandlersMeet core program handler outer edge.handler s.frame t.frame)
    (invoked : runtime.bifCall s.process s.currentModule m f values =
      (outcome, world, bifTrace))
    (resume : ∀ value, outcome = .returned value →
      FrameSite core (s.advance.withRegs (s.frame.regs.write 0 value)).frame
        (t.advance.withRegs (t.frame.regs.write dst value)).frame) :
    ∃ s' t', LiftGuard.sourceStep runtime source s = .next ((s.charge runtime 1).1 ++ left ++ bifTrace) s' ∧
      ObservedSteps core runtime source program s t ((s.charge runtime 1).1 ++ left ++ bifTrace)
        ((t.charge runtime 1).1 ++ right ++ bifTrace) s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t ((t.charge runtime 1).1 ++ right ++ bifTrace) t' ∧
      StatesAgree core program s' t' := by
  let sourceProcess := { (s.charge runtime 1).2.process with world }
  let targetProcess := { (t.charge runtime 1).2.process with world }
  obtain ⟨sourceCall, targetCall, process⟩ := paired_sync_bif agreement sameModule invoked
  have sourceRun := site.source_step (runtime := runtime)
  rw [invokeExport_of_not_apply _ _ _ _ _ site.notApply, invokeResolved, sourceBuiltin,
    show (s.charge runtime 1).2.currentModule = s.currentModule from rfl,
    sourceCall] at sourceRun
  have targetRun := LiftSsaExt.caught_export_builtin runtime program t site.target_site fetched targetClear
    site.notApply targetBuiltin targetCall
  have observedEvent : ExportCallEvents runtime.atoms s.currentModule m f values bifTrace :=
    exportCallEvents_of_bifStep invoked
  cases outcome with
  | returned value =>
    let next : State World := { s.advance.withRegs (s.frame.regs.write 0 value) with process := sourceProcess }
    have ran : LiftGuard.sourceStep runtime source s = .next ((s.charge runtime 1).1 ++ left ++ bifTrace) next := by
      change _ = (((TracedStep.next [] next).prepend bifTrace).prepend left).prepend
        (s.charge runtime 1).1 at sourceRun
      simpa only [TracedStep.prepend, List.append_nil, List.append_assoc] using sourceRun
    exact ⟨next, _, ran, site.observe agreement (.inr ⟨edge, fetched⟩) observedEvent ran targetRun, .single targetRun,
      .inl (resume value rfl), agreement.saved, process⟩
  | raised exception =>
    let next : State World :=
      ⟨LiftSsaExt.handlerLanding s.frame handler outer exception, s.stack, sourceProcess⟩
    let arrived : State World :=
      ⟨LiftSsaExt.handlerLanding t.frame edge.handler [] exception, t.stack, targetProcess⟩
    have raised : ({ (s.charge runtime 1).2 with process := sourceProcess } : State World).raise exception =
        .next [] next := by
      rw [State.raise, unwind.eq_def]
      dsimp only
      rw [show (s.charge runtime 1).2.frame.handlers = handler :: outer from sourceHandler]
      rfl
    have ran : LiftGuard.sourceStep runtime source s = .next ((s.charge runtime 1).1 ++ left ++ bifTrace) next := by
      change _ = (((({ (s.charge runtime 1).2 with process := sourceProcess } : State World).raise exception).prepend
        bifTrace).prepend left).prepend (s.charge runtime 1).1 at sourceRun
      rw [raised] at sourceRun
      simpa only [TracedStep.prepend, List.append_nil, List.append_assoc] using sourceRun
    have landed : LiftSsaExt.step runtime program t = .next ((t.charge runtime 1).1 ++ right ++ bifTrace) arrived := by
      simpa [LiftSsaExt.exceptionEdge, LiftSsaExt.handlerLanding, LiftSsaExt.ExceptionTarget.handler,
        State.atPc, TracedStep.prepend, targetClear, arrived] using targetRun
    exact ⟨next, arrived, ran, site.observe agreement (.inr ⟨edge, fetched⟩) observedEvent ran landed, .single landed,
      .inr (.inl (kind.landing exception)), agreement.saved, process⟩

/-- A synchronous non-tail BIF takes the same fallthrough on both sides,
writing to X0 and the actual SSA result slot respectively. A named
fallback omits exactly the extra apply event from the paired observation. -/
theorem matched_unprotected_builtin {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t : State World}
    {m f dst : Nat} {args : List FullVal} {term : FullSsa.Term} {left right : Trace}
    {value : FullVal} {world : World} {bifTrace : Trace}
    (site : ExportCallPair runtime source s t m f args dst term left right)
    (fetched : program.fetch t.frame.point = some (.reference (.control term)))
    (agreement : StatesAgree core program s t)
    (sameModule : s.currentModule = t.currentModule)
    (sourceBuiltin : source.tables.exports m f args.length = .builtin)
    (targetBuiltin : program.tables.exports m f args.length = .builtin)
    (invoked : runtime.bifCall s.process s.currentModule m f args =
      (.returned value, world, bifTrace))
    (resume : FrameSite core (s.advance.withRegs (s.frame.regs.write 0 value)).frame
      (t.advance.withRegs (t.frame.regs.write dst value)).frame) :
    ∃ s' t', LiftGuard.sourceStep runtime source s = .next ((s.charge runtime 1).1 ++ left ++ bifTrace) s' ∧
      ObservedSteps core runtime source program s t ((s.charge runtime 1).1 ++ left ++ bifTrace)
        ((t.charge runtime 1).1 ++ right ++ bifTrace) s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t ((t.charge runtime 1).1 ++ right ++ bifTrace) t' ∧
      StatesAgree core program s' t' := by
  let sourceProcess := { (s.charge runtime 1).2.process with world }
  let targetProcess := { (t.charge runtime 1).2.process with world }
  obtain ⟨sourceCall, targetCall, process⟩ := paired_sync_bif agreement sameModule invoked
  have beam := site.source_step (runtime := runtime)
  have ssa := site.target_site.step_keep runtime program fetched
  rw [invokeExport_of_not_apply _ _ _ _ _ site.notApply, invokeResolved, sourceBuiltin,
    show (s.charge runtime 1).2.currentModule = s.currentModule from rfl,
    sourceCall] at beam
  rw [invokeExport_of_not_apply _ _ _ _ _ site.notApply, invokeResolved, targetBuiltin,
    show (t.charge runtime 1).2.currentModule = t.currentModule from rfl,
    targetCall] at ssa
  let sourceNext : State World := { s.advance.withRegs (s.frame.regs.write 0 value) with process := sourceProcess }
  let targetNext : State World := { t.advance.withRegs (t.frame.regs.write dst value) with process := targetProcess }
  change _ = (((TracedStep.next [] sourceNext).prepend bifTrace).prepend left).prepend
    (s.charge runtime 1).1 at beam
  change _ = (((TracedStep.next [] targetNext).prepend bifTrace).prepend right).prepend
    (t.charge runtime 1).1 at ssa
  simp only [TracedStep.prepend, List.append_nil, ← List.append_assoc] at beam ssa
  exact ⟨sourceNext, targetNext, beam, site.observe agreement (.inl fetched) (exportCallEvents_of_bifStep invoked) beam ssa, .single ssa,
    .inl resume, agreement.saved, process⟩

/-- An unprotected synchronous BIF exception can reach a saved handler.
The target consumes the paired saved handler and preserves the BIF event,
including when the target used named apply fallback. -/
theorem matched_unprotected_builtin_raise {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t s' : State World}
    {m f dst : Nat} {args : List FullVal} {term : FullSsa.Term} {left right trace : Trace}
    {exception : Exception} {world : World} {bifTrace : Trace}
    (site : ExportCallPair runtime source s t m f args dst term left right)
    (fetched : program.fetch t.frame.point = some (.reference (.control term)))
    (agreement : StatesAgree core program s t) (sameModule : s.currentModule = t.currentModule)
    (sourceBuiltin : source.tables.exports m f args.length = .builtin)
    (targetBuiltin : program.tables.exports m f args.length = .builtin)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (invoked : runtime.bifCall s.process s.currentModule m f args =
      (.raised exception, world, bifTrace))
    (step : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ raw t', ObservedSteps core runtime source program s t trace raw s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw t' ∧
      StatesAgree core program s' t' := by
  let sourceProcess := { (s.charge runtime 1).2.process with world }
  let targetProcess := { (t.charge runtime 1).2.process with world }
  obtain ⟨sourceCall, targetCall, process⟩ := paired_sync_bif agreement sameModule invoked
  have beam := site.source_step (runtime := runtime)
  have ssa := site.target_site.step_keep runtime program fetched
  rw [invokeExport_of_not_apply _ _ _ _ _ site.notApply, invokeResolved, sourceBuiltin,
    show (s.charge runtime 1).2.currentModule = s.currentModule from rfl,
    sourceCall] at beam
  rw [invokeExport_of_not_apply _ _ _ _ _ site.notApply, invokeResolved, targetBuiltin,
    show (t.charge runtime 1).2.currentModule = t.currentModule from rfl,
    targetCall] at ssa
  change _ = (((unwind sourceProcess exception s.frame s.stack).prepend bifTrace).prepend left).prepend
    (s.charge runtime 1).1 at beam
  change _ = (((unwind targetProcess exception t.frame t.stack).prepend bifTrace).prepend right).prepend
    (t.charge runtime 1).1 at ssa
  cases sourceRun : unwind sourceProcess exception s.frame s.stack with
  | next events arrived =>
    obtain rfl := LiftSsaExt.unwind_next_silent sourceRun
    rw [sourceRun] at beam
    obtain ⟨targetArrival, targetRun, pending, saved, beamProcess, ssaProcess⟩ :=
      paired_saved_unwind agreement.saved sourceProcess targetProcess exception s.frame t.frame
        sourceClear targetClear sourceRun
    rw [targetRun] at ssa
    simp only [TracedStep.prepend, List.append_nil, ← List.append_assoc] at beam ssa
    obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic beam step
    exact ⟨_, _, site.observe agreement (.inl fetched) (exportCallEvents_of_bifStep invoked) beam ssa, .single ssa,
      .inr (.inl pending), saved, by simpa only [beamProcess, ssaProcess] using process⟩
  | done events value => rw [beam, sourceRun] at step; cases step
  | blocked events suspended => rw [beam, sourceRun] at step; cases step
  | stuck => rw [beam, sourceRun] at step; cases step

/-- The prefix before a BIF row keeps the world and the process up to its reduction count, so the
row's charged BIF call is the source's uncharged one, up to `reds`. -/
private theorem prefix_bif_call {runtime : Runtime World} {core : ssa.SsaProgram}
    [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program}
    {s t ready : State World} {events : Trace} {m f : Nat} {values : List FullVal}
    {outcome : BifOutcome} {world : World} {bifTrace : Trace}
    (agreement : StatesAgree core program s t) (setup : LiftBranchTrace.Prefix runtime program t ready events)
    (sameModule : s.currentModule = ready.currentModule)
    (invoked : runtime.bifCall s.process s.currentModule m f values = (outcome, world, bifTrace)) :
    runtime.callBif s.process s.currentModule m f values = (outcome, { s.process with world }, bifTrace) ∧
    runtime.callBif (ready.charge runtime 1).2.process ready.currentModule m f values =
      (outcome, { (ready.charge runtime 1).2.process with world }, bifTrace) ∧
    { ({ s.process with world } : Process World) with reds := 0 } =
      { ({ (ready.charge runtime 1).2.process with world } : Process World) with reds := 0 } := by
  have readyProcess := setup.process
  have reads : runtime.bifCall ready.process ready.currentModule m f values =
      runtime.bifCall s.process ready.currentModule m f values :=
    (Runtime.bifCall_reds (by rw [readyProcess]; exact agreement.process) _ _ _ _).symm
  refine ⟨Runtime.callBif_of_bifStep invoked, ?_, ?_⟩
  · apply Runtime.callBif_of_bifStep
    show runtime.bifCall ready.process ready.currentModule m f values = _
    rw [reads, ← sameModule, invoked]
  · have base := congrArg (fun (p : Process World) => { p with world }) agreement.process
    simp only [State.charge] at base ⊢
    rw [readyProcess]
    exact base

/-- **An edge-free BIF call (`CallBif … none`), returning.** The source instruction
`.exec (.callBif m f) args [dst] fail`, or a primitive `sop` that runs as that call does (`runs`), with any fail
label (a returning call never takes it; the lifter drops the edge of a call its analysis proves total), calls the
BIF directly, without a reduction charge, and writes the result to `dst`. The target first runs the silent operand prefix, then the linked row
`callImport m f operands (.keep slot)`, which charges one reduction and reaches the same
`Runtime.callBif` through the `.builtin` export (`ExportCallSite.step_keep`). Only the reduction
count differs, which neither the observation (`ObservedSteps.pair_target_charged_step`'s erasure)
nor `StatesAgree.process` sees. -/
theorem matched_bif_import {runtime : Runtime World} {core : ssa.SsaProgram}
    [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t ready : State World}
    {events : Trace} {sop : Prim} {m f dst slot : Nat} {fail : Option Nat} {args : List FullBeam.Src}
    {operands : List FullSsa.Operand} {values : List FullVal} {value : FullVal} {world : World}
    {bifTrace : Trace} {sourceRegs : RegFile}
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec sop args [dst] fail)))
    (sourceRead : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (runs : sop.eval runtime s.currentModule s.process values =
      (Prim.callBif m f).eval runtime s.currentModule s.process values)
    (setup : LiftBranchTrace.Prefix runtime program t ready events)
    (targetAt : program.fetch ready.frame.point =
      some (.reference (.control (.callImport m f operands (.keep slot)))))
    (targetRead : operands.mapM (FullSsa.Operand.read ready.frame.regs) = some values)
    (agreement : StatesAgree core program s t) (sameModule : s.currentModule = ready.currentModule)
    (targetBuiltin : program.tables.exports m f values.length = .builtin)
    (notApply : runtime.isApply m f values.length = false)
    (invoked : runtime.bifCall s.process s.currentModule m f values = (.returned value, world, bifTrace))
    (written : s.frame.regs.writeMany [dst] [value] = some sourceRegs)
    (resume : FrameSite core (s.advance.withRegs sourceRegs).frame
      (ready.advance.withRegs (ready.frame.regs.write slot value)).frame) :
    ∃ s' t', LiftGuard.sourceStep runtime source s = .next bifTrace s' ∧
      ObservedSteps core runtime source program s t bifTrace
        (events ++ ((ready.charge runtime 1).1 ++ bifTrace)) s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t (events ++ ((ready.charge runtime 1).1 ++ bifTrace)) t' ∧
      StatesAgree core program s' t' := by
  obtain ⟨sourceCall, targetCall, processes⟩ := prefix_bif_call agreement setup sameModule invoked
  let sourceNext : State World := { s.advance.withRegs sourceRegs with process := { s.process with world } }
  let targetNext : State World :=
    { ready.advance.withRegs (ready.frame.regs.write slot value) with
      process := { (ready.charge runtime 1).2.process with world } }
  have sourceEval : sop.eval runtime s.currentModule s.process values =
      .values [value] { s.process with world } bifTrace := by
    rw [runs]; simp only [Prim.eval, sourceCall]
  have beam : LiftGuard.sourceStep runtime source s = .next bifTrace sourceNext := by
    rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
    simp [FullBeam.exec, sourceRead, sourceEval, written, sourceNext]
  have ssa := (LiftSsaExt.ExportCallSite.imported (m := m) (f := f) (mode := .keep slot) operands
    targetRead).step_keep runtime program targetAt
  rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, targetBuiltin,
    show (ready.charge runtime 1).2.currentModule = ready.currentModule from rfl,
    targetCall] at ssa
  change _ = (((TracedStep.next [] targetNext).prepend bifTrace).prepend []).prepend
    (ready.charge runtime 1).1 at ssa
  simp only [TracedStep.prepend, List.append_nil, List.nil_append] at ssa
  refine ⟨sourceNext, targetNext, beam,
    ObservedSteps.prefixed_target_charged_step beam setup.steps setup.silent ssa,
    .before setup.steps setup.silent (.single ssa), ⟨.inl resume, ?_, processes⟩⟩
  change List.Forall₂ _ s.stack ready.stack
  rw [setup.stack]
  exact agreement.saved

/-- **An edge-free BIF call, raising, with no handler in either frame.** As `matched_bif_import`;
the exception unwinds both stacks to paired saved handlers (`paired_saved_unwind`). -/
theorem matched_bif_import_raise {runtime : Runtime World} {core : ssa.SsaProgram}
    [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t ready s' : State World}
    {events : Trace} {sop : Prim} {m f dst slot : Nat} {args : List FullBeam.Src} {operands : List FullSsa.Operand}
    {values : List FullVal} {exception : Exception} {world : World} {bifTrace trace : Trace}
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec sop args [dst] none)))
    (sourceRead : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (runs : sop.eval runtime s.currentModule s.process values =
      (Prim.callBif m f).eval runtime s.currentModule s.process values)
    (setup : LiftBranchTrace.Prefix runtime program t ready events)
    (targetAt : program.fetch ready.frame.point =
      some (.reference (.control (.callImport m f operands (.keep slot)))))
    (targetRead : operands.mapM (FullSsa.Operand.read ready.frame.regs) = some values)
    (agreement : StatesAgree core program s t) (sameModule : s.currentModule = ready.currentModule)
    (targetBuiltin : program.tables.exports m f values.length = .builtin)
    (notApply : runtime.isApply m f values.length = false)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (invoked : runtime.bifCall s.process s.currentModule m f values =
      (.raised exception, world, bifTrace))
    (step : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ raw t', ObservedSteps core runtime source program s t trace raw s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw t' ∧
      StatesAgree core program s' t' := by
  obtain ⟨sourceCall, targetCall, processes⟩ := prefix_bif_call agreement setup sameModule invoked
  let sourceProcess : Process World := { s.process with world }
  let targetProcess : Process World := { (ready.charge runtime 1).2.process with world }
  have readyClear : ready.frame.handlers = [] := setup.handlers.trans targetClear
  have sourceEval : sop.eval runtime s.currentModule s.process values =
      .failed exception { s.process with world } bifTrace := by
    rw [runs]; simp only [Prim.eval, sourceCall]
  have beam : LiftGuard.sourceStep runtime source s =
      (unwind sourceProcess exception s.frame s.stack).prepend bifTrace := by
    rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
    simp [FullBeam.exec, sourceRead, sourceEval, State.raise, sourceProcess]
  have ssa := (LiftSsaExt.ExportCallSite.imported (m := m) (f := f) (mode := .keep slot) operands
    targetRead).step_keep runtime program targetAt
  rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, targetBuiltin,
    show (ready.charge runtime 1).2.currentModule = ready.currentModule from rfl,
    targetCall] at ssa
  change _ = (((unwind targetProcess exception ready.frame ready.stack).prepend bifTrace).prepend []).prepend
    (ready.charge runtime 1).1 at ssa
  have savedReady : List.Forall₂ (SavedFramesAgree core program) s.stack ready.stack := by
    rw [setup.stack]; exact agreement.saved
  cases sourceRun : unwind sourceProcess exception s.frame s.stack with
  | next unwound arrived =>
    obtain rfl := LiftSsaExt.unwind_next_silent sourceRun
    rw [sourceRun] at beam
    obtain ⟨targetArrival, targetRun, pending, saved, beamProcess, ssaProcess⟩ :=
      paired_saved_unwind savedReady sourceProcess targetProcess exception s.frame ready.frame
        sourceClear readyClear sourceRun
    rw [targetRun] at ssa
    simp only [TracedStep.prepend, List.append_nil, List.nil_append] at beam ssa
    obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic beam step
    exact ⟨_, _, ObservedSteps.prefixed_target_charged_step beam setup.steps setup.silent ssa,
      .before setup.steps setup.silent (.single ssa),
      ⟨.inr (.inl pending), saved, by simpa only [beamProcess, ssaProcess] using processes⟩⟩
  | done unwound value => rw [beam, sourceRun] at step; cases step
  | blocked unwound suspended => rw [beam, sourceRun] at step; cases step
  | stuck => rw [beam, sourceRun] at step; cases step

/-- **A BIF call inside a `try`/`catch` (`CallBif … (some handler)`).** The source instruction
`.exec (.callBif m f) args [dst] none` calls the BIF directly; its frame has the protecting handler
on top. Any source primitive `sop` that runs as that call does (`runs`) will do: the decoder reads `erlang:'+'/2`
as `.add`. The target runs the silent operand prefix, then the linked row
`caughtCall (callImport m f operands (.keep slot)) edge`, which reaches the same `Runtime.callBif`
through the `.builtin` export (`LiftSsaExt.caught_export_builtin`). A returned value is written on
both sides; a raised exception lands on the paired handler (`PendingLanding`). -/
theorem matched_bif_import_caught {runtime : Runtime World} {core : ssa.SsaProgram}
    [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t ready : State World}
    {events : Trace} {sop : Prim} {m f dst slot : Nat} {args : List FullBeam.Src}
    {operands : List FullSsa.Operand} {values : List FullVal} {outcome : BifOutcome} {world : World}
    {bifTrace : Trace} {edge : LiftSsaExt.ExceptionTarget} {handler : Handler} {outer : List Handler}
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec sop args [dst] none)))
    (sourceRead : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (runs : sop.eval runtime s.currentModule s.process values =
      (Prim.callBif m f).eval runtime s.currentModule s.process values)
    (setup : LiftBranchTrace.Prefix runtime program t ready events)
    (targetAt : program.fetch ready.frame.point =
      some (.caughtCall (.callImport m f operands (.keep slot)) edge))
    (targetRead : operands.mapM (FullSsa.Operand.read ready.frame.regs) = some values)
    (agreement : StatesAgree core program s t) (sameModule : s.currentModule = ready.currentModule)
    (targetBuiltin : program.tables.exports m f values.length = .builtin)
    (notApply : runtime.isApply m f values.length = false)
    (sourceHandler : s.frame.handlers = handler :: outer) (targetClear : t.frame.handlers = [])
    (kind : HandlersMeet core program handler outer edge.handler s.frame ready.frame)
    (invoked : runtime.bifCall s.process s.currentModule m f values = (outcome, world, bifTrace))
    (resume : ∀ value, outcome = .returned value → ∃ sourceRegs,
      s.frame.regs.writeMany [dst] [value] = some sourceRegs ∧
      FrameSite core (s.advance.withRegs sourceRegs).frame
        (ready.advance.withRegs (ready.frame.regs.write slot value)).frame) :
    ∃ s' t', LiftGuard.sourceStep runtime source s = .next bifTrace s' ∧
      ObservedSteps core runtime source program s t bifTrace
        (events ++ ((ready.charge runtime 1).1 ++ bifTrace)) s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t (events ++ ((ready.charge runtime 1).1 ++ bifTrace)) t' ∧
      StatesAgree core program s' t' := by
  obtain ⟨sourceCall, targetCall, processes⟩ := prefix_bif_call agreement setup sameModule invoked
  have readyClear : ready.frame.handlers = [] := setup.handlers.trans targetClear
  have savedReady : List.Forall₂ (SavedFramesAgree core program) s.stack ready.stack := by
    rw [setup.stack]; exact agreement.saved
  have ssa := LiftSsaExt.caught_export_builtin runtime program ready
    (LiftSsaExt.ExportCallSite.imported (m := m) (f := f) (mode := .keep slot) operands targetRead)
    targetAt readyClear notApply targetBuiltin targetCall
  cases outcome with
  | returned value =>
    obtain ⟨sourceRegs, written, frameOk⟩ := resume value rfl
    have sourceEval : sop.eval runtime s.currentModule s.process values =
        .values [value] { s.process with world } bifTrace := by
      rw [runs]; simp only [Prim.eval, sourceCall]
    let sourceNext : State World := { s.advance.withRegs sourceRegs with process := { s.process with world } }
    let targetNext : State World :=
      { ready.advance.withRegs (ready.frame.regs.write slot value) with
        process := { (ready.charge runtime 1).2.process with world } }
    have beam : LiftGuard.sourceStep runtime source s = .next bifTrace sourceNext := by
      rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
      simp [FullBeam.exec, sourceRead, sourceEval, written, sourceNext]
    have ran : LiftSsaExt.step runtime program ready = .next ((ready.charge runtime 1).1 ++ bifTrace) targetNext := by
      simpa only [List.append_nil] using ssa
    exact ⟨sourceNext, targetNext, beam,
      ObservedSteps.prefixed_target_charged_step beam setup.steps setup.silent ran,
      .before setup.steps setup.silent (.single ran), ⟨.inl frameOk, savedReady, processes⟩⟩
  | raised exception =>
    have sourceEval : sop.eval runtime s.currentModule s.process values =
        .failed exception { s.process with world } bifTrace := by
      rw [runs]; simp only [Prim.eval, sourceCall]
    let sourceProcess : Process World := { s.process with world }
    let targetProcess : Process World := { (ready.charge runtime 1).2.process with world }
    let next : State World := ⟨LiftSsaExt.handlerLanding s.frame handler outer exception, s.stack, sourceProcess⟩
    let arrived : State World :=
      ⟨LiftSsaExt.handlerLanding ready.frame edge.handler [] exception, ready.stack, targetProcess⟩
    have unwound : unwind sourceProcess exception s.frame s.stack = .next [] next := by
      rw [unwind.eq_def]
      dsimp only
      rw [sourceHandler]
      rfl
    have beam : LiftGuard.sourceStep runtime source s = .next bifTrace next := by
      have raw : LiftGuard.sourceStep runtime source s =
          (unwind sourceProcess exception s.frame s.stack).prepend bifTrace := by
        rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
        simp [FullBeam.exec, sourceRead, sourceEval, State.raise, sourceProcess]
      rw [raw, unwound]
      simp only [TracedStep.prepend, List.append_nil]
    have ran : LiftSsaExt.step runtime program ready = .next ((ready.charge runtime 1).1 ++ bifTrace) arrived := by
      simpa [LiftSsaExt.exceptionEdge, LiftSsaExt.handlerLanding, LiftSsaExt.ExceptionTarget.handler,
        State.atPc, TracedStep.prepend, readyClear, arrived, targetProcess] using ssa
    exact ⟨next, arrived, beam, ObservedSteps.prefixed_target_charged_step beam setup.steps setup.silent ran,
      .before setup.steps setup.silent (.single ran),
      ⟨.inr (.inl (kind.landing exception)), savedReady, processes⟩⟩

/-- Matched exceptions use the real machine's `raise`, preserve all the
observable events of the fault, and re-enter the mixed driver at the paired
landing. The two faults may have incurred different reduction charges. -/
theorem matched_saved_raise {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t s' : State World}
    {left right trace : Trace} {beamProcess ssaProcess : Process World} {exception : Exception}
    (agreement : StatesAgree core program s t)
    (beamClear : s.frame.handlers = []) (ssaClear : t.frame.handlers = [])
    (sourceFault : LiftGuard.sourceStep runtime source s =
      (({ s with process := beamProcess } : State World).raise exception).prepend left)
    (targetFault : LiftSsaExt.step runtime program t =
      (({ t with process := ssaProcess } : State World).raise exception).prepend right)
    (visible : eraseInternalEvents left = eraseInternalEvents right)
    (process : { beamProcess with reds := 0 } = { ssaProcess with reds := 0 })
    (step : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ raw t', ObservedSteps core runtime source program s t trace raw s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw t' ∧
      StatesAgree core program s' t' := by
  rw [sourceFault, State.raise] at step
  change (unwind beamProcess exception s.frame s.stack).prepend left = _ at step
  cases beamRun : unwind beamProcess exception s.frame s.stack with
  | next events arrived =>
    rw [beamRun, TracedStep.prepend] at step
    cases step
    obtain ⟨arrival, targetRun, landing, suffix, leftProcess, rightProcess⟩ :=
      paired_saved_unwind agreement.saved beamProcess ssaProcess exception s.frame t.frame
        beamClear ssaClear beamRun
    have beam : LiftGuard.sourceStep runtime source s = .next (left ++ events) s' := by
      rw [sourceFault, State.raise]
      change (unwind beamProcess exception s.frame s.stack).prepend left = _
      rw [beamRun, TracedStep.prepend]
    have ssa : LiftSsaExt.step runtime program t = .next (right ++ events) arrival := by
      rw [targetFault, State.raise]
      change (unwind ssaProcess exception t.frame t.stack).prepend right = _
      rw [targetRun, TracedStep.prepend]
    exact ⟨_, arrival, ObservedSteps.pair_step beam ssa
      (by rw [eraseInternalEvents_append, eraseInternalEvents_append, visible]), .single ssa,
      .inr (.inl landing), suffix, by simpa only [leftProcess, rightProcess] using process⟩
  | done events final => rw [beamRun] at step; cases step
  | blocked events suspended => rw [beamRun] at step; cases step
  | stuck => rw [beamRun] at step; cases step

private theorem restore_frame_agreement {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program} {s t s' t' : State World}
    (agreement : StatesAgree core program s t) (active : FrameSite core s'.frame t'.frame)
    (sourceStack : s'.stack = s.stack) (targetStack : t'.stack = t.stack)
    (sourceProcess : s'.process = { s.process with reds := s'.process.reds })
    (targetProcess : t'.process = { t.process with reds := t'.process.reds }) :
    StatesAgree core program s' t' := by
  refine ⟨.inl active, ?_, ?_⟩
  · rw [sourceStack, targetStack]
    exact agreement.saved
  · rw [sourceProcess, targetProcess]
    exact agreement.process

/-- Parameter writing and reduction charging in a linked jump preserve the
stack and process relation. Only the destination's frame bindings change. -/
theorem matched_jump (runtime : Runtime World) {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (source : LiftGuard.SourceProgram)
    (program : LiftSsaExt.Program)
    (s t : State World) (pc : Nat) (edge : FullSsa.Edge) {writes : List (Nat × FullVal)}
    (sourceAt : source.fetch s.frame.point = some (.reference (.jump pc)))
    (targetAt : program.fetch t.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) edge edge))))
    (arguments : edge.arguments.mapM (fun (slot, value) =>
      (value.read t.frame.regs).map (slot, ·)) = some writes)
    (agreement : StatesAgree core program s t)
    (destination : FrameSite core (s.atPc pc).frame
      ((t.withRegs (writes.foldl (fun rs (slot, value) => rs.write slot value) t.frame.regs)).atPc edge.target).frame) :
    ∃ (left right : Trace) (s' t' : State World),
      LiftGuard.sourceStep runtime source s = .next left s' ∧
      ObservedSteps core runtime source program s t left right s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t right t' ∧
      StatesAgree core program s' t' := by
  obtain ⟨left, right, s', t', beamRun, ssaRun, observe, sourceFrame, targetFrame,
    sourceStack, targetStack, sourceProcess, targetProcess⟩ :=
    jump_with_arguments runtime source program s t pc edge sourceAt targetAt arguments
  have active : FrameSite core s'.frame t'.frame := by rwa [sourceFrame, targetFrame]
  exact ⟨left, right, s', t', beamRun, ObservedSteps.pair_step beamRun ssaRun observe, .single ssaRun,
    restore_frame_agreement agreement active sourceStack targetStack sourceProcess targetProcess⟩

private theorem jump_state_fields (runtime : Runtime World) {before after : State World}
    {pc : Nat} {trace : Trace} (run : jump runtime before pc = .next trace after) :
    after.frame = (before.atPc pc).frame ∧ after.stack = before.stack ∧
      after.process = { before.process with reds := after.process.reds } := by
  obtain ⟨_, _, actual, _, frame, stack, process⟩ := advance_jump runtime before pc
  rw [run] at actual
  obtain rfl := (TracedStep.next.inj actual).2
  exact ⟨frame, stack, process⟩

/-- The two linked guard steps retain the same saved frames and process world.
The successor agreement is about the registers after the boolean write and
the parallel edge arguments have both been installed. -/
theorem matched_guard (runtime : Runtime World) {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    (source : LiftGuard.SourceProgram) (program : LiftSsaExt.Program)
    (s t : State World) {op : LiftSsaExt.Primitive} {inputs : List FullSsa.Operand}
    {terms : List FullVal} {dst failure : Nat} {yes no : FullSsa.Edge} {passes : Bool}
    {values : List (Nat × FullVal)} {test : LiftSsaExt.Block}
    (beamStep : LiftGuard.sourceStep runtime source s =
      if passes then .next [] s.advance else jump runtime s failure)
    (testAt : program.fetch t.frame.point = some test)
    (testShape : LiftSsaExt.PrimitiveBlock op inputs [dst] none test)
    (branchAt : program.fetch t.advance.frame.point =
      some (.reference (.control (.condBr (.param (dst + 1)) yes no))))
    (readInputs : inputs.mapM (FullSsa.Operand.read t.frame.regs) = some terms)
    (eval : op.eval runtime t.currentModule t.process terms = .values [.bool passes] t.process [])
    (readEdge : (if passes then yes else no).arguments.mapM (fun (slot, operand) =>
      (operand.read (t.frame.regs.write dst (.bool passes))).map (slot, ·)) = some values)
    (agreement : StatesAgree core program s t)
    (active : FrameSite core (s.atPc (if passes then s.frame.point.pc + 1 else failure)).frame
      ((t.withRegs (values.foldl (fun rs (slot, value) => rs.write slot value)
        (t.frame.regs.write dst (.bool passes)))).atPc (if passes then yes else no).target).frame) :
    ∃ (left right : Trace) (s' t' : State World),
      LiftGuard.sourceStep runtime source s = .next left s' ∧
      ObservedSteps core runtime source program s t left right s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t right t' ∧
      StatesAgree core program s' t' := by
  obtain ⟨left, right, s', t', beamRun, targetRun, observe, sourceStep, targetStep, span⟩ :=
    guard_transfer runtime source program s t beamStep testAt testShape branchAt readInputs eval readEdge
  obtain ⟨targetFrame, targetStack, targetProcess⟩ := jump_state_fields runtime targetStep
  have sourceFields :
      s'.frame = (s.atPc (if passes then s.frame.point.pc + 1 else failure)).frame ∧
      s'.stack = s.stack ∧ s'.process = { s.process with reds := s'.process.reds } := by
    cases passes
    · exact jump_state_fields runtime sourceStep
    · subst s'
      exact ⟨rfl, rfl, by cases s; rfl⟩
  obtain ⟨sourceFrame, sourceStack, sourceProcess⟩ := sourceFields
  refine ⟨left, right, s', t', beamRun, ?_, span, ?_⟩
  · exact .ordinary
      (by simpa only [List.append_nil] using Steps.next beamRun (.refl _)) targetRun observe
  · apply restore_frame_agreement agreement _ sourceStack targetStack sourceProcess targetProcess
    rw [sourceFrame, targetFrame]
    exact active

theorem LandingPrefix.done {program : LiftSsaExt.Program} (frame : Frame) :
    LandingPrefix program frame frame :=
  ⟨0, .done frame⟩

theorem LandingPrefix.check {program : LiftSsaExt.Program} {frame final : Frame} {cost : Nat}
    (fetched : program.fetch frame.point = some (.reference (.control (.checkReductions cost))))
    (rest : LandingPrefix program { frame with point := { frame.point with pc := frame.point.pc + 1 } } final) :
    LandingPrefix program frame final := by
  obtain ⟨count, rest⟩ := rest
  exact ⟨count + 1, .check fetched rest⟩

theorem LandingPrefix.safepoint {program : LiftSsaExt.Program} {frame final : Frame} {words : Nat}
    (fetched : program.fetch frame.point = some (.reference (.prim ⟨.gcSafepoint words, [], [], none⟩)))
    (rest : LandingPrefix program { frame with point := { frame.point with pc := frame.point.pc + 1 } } final) :
    LandingPrefix program frame final := by
  obtain ⟨count, rest⟩ := rest
  exact ⟨count + 1, .safepoint fetched rest⟩

theorem LandingPrefix.jump {program : LiftSsaExt.Program} {frame final : Frame}
    {edge : FullSsa.Edge} {writes : List (Nat × FullVal)}
    (fetched : program.fetch frame.point = some (.reference (.control (.condBr (.constant (.bool true)) edge edge))))
    (arguments : edge.arguments.mapM (fun (slot, operand) => (operand.read frame.regs).map (slot, ·)) = some writes)
    (rest : LandingPrefix program
      { frame with point := { frame.point with pc := edge.target }
                   regs := writes.foldl (fun regs (slot, value) => regs.write slot value) frame.regs } final) :
    LandingPrefix program frame final := by
  obtain ⟨count, rest⟩ := rest
  exact ⟨count + 1, .jump fetched arguments rest⟩

theorem LandingPrefix.caught {program : LiftSsaExt.Program} {frame final : Frame}
    (path : LandingPrefix program frame final) : final.caught = frame.caught := by
  obtain ⟨_, path⟩ := path
  induction path with
  | done => rfl
  | check _ _ ih | safepoint _ _ ih | jump _ _ _ ih => exact ih

theorem LandingPrefixAt.run {program : LiftSsaExt.Program} {frame final : Frame} {count : Nat}
    (path : LandingPrefixAt program frame final count) (runtime : Runtime World)
    (state : State World) (start : state.frame = frame) :
    ∃ events finish, Segment (LiftSsaExt.step runtime program) state count events finish ∧
      eraseInternalEvents events = [] ∧ finish.frame = final ∧ finish.stack = state.stack ∧
      finish.process = { state.process with reds := finish.process.reds } := by
  induction path generalizing state with
  | done => exact ⟨[], state, .nil _, rfl, start, rfl, by cases state; rfl⟩
  | @check frame final cost count fetched rest ih =>
    have atCheck : program.fetch state.frame.point = some (.reference (.control (.checkReductions cost))) := by
      rwa [start]
    let arrived := (state.charge runtime cost).2.advance
    have first : LiftSsaExt.step runtime program state = .next (state.charge runtime cost).1 arrived := by
      rw [LiftSsaExt.step_of_fetch runtime program state atCheck]
      rfl
    have frameAt : arrived.frame = { frame with point := { frame.point with pc := frame.point.pc + 1 } } := by
      change (state.advance).frame = _
      rw [State.advance, State.atPc, start]
    obtain ⟨tail, finish, steps, silent, placed, stack, process⟩ := ih arrived frameAt
    refine ⟨_, finish, .cons first steps, ?_, placed, stack, ?_⟩
    · rw [eraseInternalEvents_append, silent]
      simp only [State.charge, Spec.charge]
      split <;> rfl
    · exact process
  | @safepoint frame final words count fetched rest ih =>
    have atSafepoint : program.fetch state.frame.point =
        some (.reference (.prim ⟨.gcSafepoint words, [], [], none⟩)) := by
      rwa [start]
    have first : LiftSsaExt.step runtime program state = .next [.evGcSafepoint words] state.advance := by
      rw [LiftSsaExt.step_of_fetch runtime program state atSafepoint]
      simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execPrim, Prim.eval, FullSsa.bindResults, State.advance,
        State.withRegs, State.atPc]
    have frameAt : state.advance.frame = { frame with point := { frame.point with pc := frame.point.pc + 1 } } := by
      rw [State.advance, State.atPc, start]
    obtain ⟨tail, finish, steps, silent, placed, stack, process⟩ := ih state.advance frameAt
    refine ⟨_, finish, .cons first steps, ?_, placed, stack, ?_⟩
    · rw [eraseInternalEvents_append, silent]
      rfl
    · exact process
  | @jump frame final edge writes count fetched arguments rest ih =>
    have atJump : program.fetch state.frame.point =
        some (.reference (.control (.condBr (.constant (.bool true)) edge edge))) := by
      rwa [start]
    let passed := state.withRegs (writes.foldl (fun regs (slot, value) => regs.write slot value) state.frame.regs)
    have jumped : LiftSsaExt.step runtime program state = FullMachine.jump runtime passed edge.target := by
      rw [LiftSsaExt.step_of_fetch runtime program state atJump]
      change FullSsa.execEdge runtime state edge = _
      have read : edge.arguments.mapM (fun (slot, operand) =>
          (operand.read state.frame.regs).map (slot, ·)) = some writes := by rwa [start]
      unfold FullSsa.execEdge
      rw [read]
    obtain ⟨events, arrived, ran, erased, frameAt, stack, process⟩ := advance_jump runtime passed edge.target
    have actual : arrived.frame = { frame with
        point := { frame.point with pc := edge.target }
        regs := writes.foldl (fun regs (slot, value) => regs.write slot value) frame.regs } := by
      rw [frameAt]
      simp only [passed, State.withRegs, State.atPc, start]
    obtain ⟨tail, finish, steps, silent, placed, saved, outcome⟩ := ih arrived actual
    refine ⟨events ++ tail, finish, .cons (jumped.trans ran) steps, ?_, placed, saved.trans stack, ?_⟩
    · rw [eraseInternalEvents_append, erased, silent, List.nil_append]
    · rw [outcome, process]
      rfl

private theorem steps_of_segment {step : State World → TracedStep (State World)}
    {start finish : State World} {count : Nat} {events : Trace}
    (segment : Segment step start count events finish) : Steps step start events finish := by
  induction segment with
  | nil => exact .refl _
  | cons ran _ ih => exact .next ran ih

theorem LandingPrefix.run {program : LiftSsaExt.Program} {frame final : Frame}
    (path : LandingPrefix program frame final) (runtime : Runtime World)
    (state : State World) (start : state.frame = frame) :
    ∃ events finish, Steps (LiftSsaExt.step runtime program) state events finish ∧
      eraseInternalEvents events = [] ∧ finish.frame = final ∧ finish.stack = state.stack ∧
      finish.process = { state.process with reds := finish.process.reds } := by
  obtain ⟨_, path⟩ := path
  obtain ⟨events, finish, ran, silent, frameAt, saved, process⟩ := path.run runtime state start
  exact ⟨events, finish, steps_of_segment ran, silent, frameAt, saved, process⟩

theorem LandingPrefix.append {program : LiftSsaExt.Program} {first middle last : Frame}
    (left : LandingPrefix program first middle) (right : LandingPrefix program middle last) :
    LandingPrefix program first last := by
  obtain ⟨_, left⟩ := left
  induction left with
  | done => exact right
  | check atCheck _ ih => exact LandingPrefix.check atCheck (ih right)
  | safepoint atSafepoint _ ih => exact LandingPrefix.safepoint atSafepoint (ih right)
  | jump atJump arguments _ ih => exact LandingPrefix.jump atJump arguments (ih right)

theorem LandingPrefixAt.frame_fields {program : LiftSsaExt.Program} {frame final : Frame} {count : Nat}
    (path : LandingPrefixAt program frame final count) :
    final.handlers = frame.handlers ∧ final.caught = frame.caught := by
  induction path with
  | done => exact ⟨rfl, rfl⟩
  | check _ _ ih | safepoint _ _ ih | jump _ _ _ ih => exact ih

/-- A silent target prefix extended by a landing path stays silent and keeps
the saved frames, the process world and the handler state. -/
theorem prefix_landing {runtime : Runtime World} {program : LiftSsaExt.Program} {t next : State World}
    {raw : Trace} {landing : Frame} {count : Nat}
    (silentPrefix : LiftBranchTrace.Prefix runtime program t next raw)
    (path : LandingPrefixAt program next.frame landing count) :
    ∃ events finish, LiftBranchTrace.Prefix runtime program t finish (raw ++ events) ∧ finish.frame = landing ∧
      Segment (LiftSsaExt.step runtime program) next count events finish ∧ eraseInternalEvents events = [] := by
  obtain ⟨events, finish, ran, silent, frameAt, stack, process⟩ := path.run runtime next rfl
  obtain ⟨handlers, caught⟩ := path.frame_fields
  refine ⟨events, finish, ⟨silentPrefix.steps.append (steps_of_segment ran), ?_, ?_, ?_, ?_, ?_⟩, frameAt, ran, silent⟩
  · rw [eraseInternalEvents_append, silentPrefix.silent, silent, List.nil_append]
  · rw [stack, silentPrefix.stack]
  · rw [silentPrefix.process] at process
    exact process
  · rw [frameAt, handlers, silentPrefix.handlers]
  · rw [frameAt, caught, silentPrefix.caught]

/-- A linked jump whose target then follows a landing path: the source takes
one step, the target `count + 1`, and the two endpoints agree at the
destination site or pending label. -/
theorem matched_jump_landing {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World} {pc : Nat}
    {edge : FullSsa.Edge} {writes : List (Nat × FullVal)} {landing : Frame} {count : Nat}
    (sourceAt : source.fetch s.frame.point = some (.reference (.jump pc)))
    (targetAt : program.fetch t.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) edge edge))))
    (arguments : edge.arguments.mapM (fun (slot, value) => (value.read t.frame.regs).map (slot, ·)) = some writes)
    (path : LandingPrefixAt program
      ((t.withRegs (writes.foldl (fun rs (slot, value) => rs.write slot value) t.frame.regs)).atPc
        edge.target).frame landing count)
    (destination : FrameSite core (s.atPc pc).frame landing ∨ PendingBlockLabel core (s.atPc pc).frame landing)
    (agreement : StatesAgree core program s t) :
    ∃ left right s' t', LiftGuard.sourceStep runtime source s = .next left s' ∧
      ObservedSteps core runtime source program s t left right s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t right t' ∧
      StatesAgree core program s' t' ∧ Segment (LiftSsaExt.step runtime program) t (count + 1) right t' := by
  obtain ⟨left, first, s', next, beamRun, ssaRun, observe, sourceFrame, targetFrame,
    sourceStack, targetStack, sourceProcess, targetProcess⟩ :=
    jump_with_arguments runtime source program s t pc edge sourceAt targetAt arguments
  obtain ⟨events, finish, ran, silent, frameAt, stack, process⟩ := path.run runtime next targetFrame
  refine ⟨left, first ++ events, s', finish, beamRun,
    .ordinary ?_ (.next ssaRun (steps_of_segment ran)) ?_, .emit ssaRun (steps_of_segment ran) silent,
    ⟨?_, ?_, ?_⟩, .cons ssaRun ran⟩
  · simpa only [List.append_nil] using Steps.next beamRun (.refl _)
  · rw [eraseInternalEvents_append, silent, List.append_nil]
    exact observe
  · rw [sourceFrame, frameAt]
    exact destination.elim .inl (fun label => .inr (.inr (.inl label)))
  · rw [sourceStack, stack, targetStack]
    exact agreement.saved
  · rw [targetProcess] at process
    rw [sourceProcess, process]
    exact agreement.process

/-- **A guard whose chosen arm then follows a landing path** (`matched_guard` with the
landing of `matched_jump_landing`), after a silent target prefix (operand materialization): the
target runs the prefix to `ready`, the test and the branch, the edge's target walks a silent
`LandingPrefixAt` to `landing`, and the source's destination is placed there or is a pending
label block. The test may update the process (`bsMatchBits` advances the match context when it
holds): the source advances on `sourceProcess` and the target's test returns `targetProcess`, which
agree up to `reds`; a failing test keeps the source's process. The saved frames are taken as given. -/
theorem matched_guard_landing_process (runtime : Runtime World) {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    (source : LiftGuard.SourceProgram) (program : LiftSsaExt.Program)
    (s t : State World) {ready : State World} {events : Trace} {op : LiftSsaExt.Primitive}
    {inputs : List FullSsa.Operand}
    {terms : List FullVal} {dst failure : Nat} {yes no : FullSsa.Edge} {passes : Bool}
    {values : List (Nat × FullVal)} {test : LiftSsaExt.Block} {landing : Frame} {count : Nat}
    {sourceProcess targetProcess : Process World}
    (setup : LiftBranchTrace.Prefix runtime program t ready events)
    (beamStep : LiftGuard.sourceStep runtime source s =
      if passes then .next [] { s.advance with process := sourceProcess } else jump runtime s failure)
    (testAt : program.fetch ready.frame.point = some test)
    (testShape : LiftSsaExt.PrimitiveBlock op inputs [dst] none test)
    (branchAt : program.fetch ready.advance.frame.point =
      some (.reference (.control (.condBr (.param (dst + 1)) yes no))))
    (readInputs : inputs.mapM (FullSsa.Operand.read ready.frame.regs) = some terms)
    (eval : op.eval runtime ready.currentModule ready.process terms = .values [.bool passes] targetProcess [])
    (readEdge : (if passes then yes else no).arguments.mapM (fun (slot, operand) =>
      (operand.read (ready.frame.regs.write dst (.bool passes))).map (slot, ·)) = some values)
    (path : LandingPrefixAt program
      (({ ready with process := targetProcess }.withRegs (values.foldl (fun rs (slot, value) => rs.write slot value)
        (ready.frame.regs.write dst (.bool passes)))).atPc (if passes then yes else no).target).frame
      landing count)
    (destination : FrameSite core (s.atPc (if passes then s.frame.point.pc + 1 else failure)).frame landing ∨
      CaughtLanding core program (s.atPc (if passes then s.frame.point.pc + 1 else failure)).frame landing ∨
      PendingBlockLabel core (s.atPc (if passes then s.frame.point.pc + 1 else failure)).frame landing ∨
      PendingPieces core (s.atPc (if passes then s.frame.point.pc + 1 else failure)).frame landing)
    (agreement : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    (processes : { (if passes then sourceProcess else s.process) with reds := 0 } =
      { targetProcess with reds := 0 }) :
    ∃ (left right : Trace) (s' t' : State World),
      LiftGuard.sourceStep runtime source s = .next left s' ∧
      ObservedSteps core runtime source program s t left right s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t right t' ∧
      StatesAgree core program s' t' := by
  obtain ⟨left, right, s', t', beamRun, targetRun, observe, sourceStep, targetStep, span⟩ :=
    guard_transfer_process runtime source program s ready beamStep testAt testShape branchAt readInputs eval readEdge
  obtain ⟨targetFrame, targetStack, targetProcessEq⟩ := jump_state_fields runtime targetStep
  have sourceFields :
      s'.frame = (s.atPc (if passes then s.frame.point.pc + 1 else failure)).frame ∧
      s'.stack = s.stack ∧
        s'.process = { (if passes then sourceProcess else s.process) with reds := s'.process.reds } := by
    cases passes
    · exact jump_state_fields runtime sourceStep
    · subst s'
      exact ⟨rfl, rfl, by cases sourceProcess; rfl⟩
  obtain ⟨sourceFrame, sourceStack, sourceProcessEq⟩ := sourceFields
  obtain ⟨tail, finish, ran, silent, frameAt, stack, process⟩ :=
    path.run runtime t' (by rw [targetFrame]; rfl)
  refine ⟨left, events ++ (right ++ tail), s', finish, beamRun,
    .ordinary ?_ (setup.steps.append (targetRun.append (steps_of_segment ran))) ?_,
    .before setup.steps setup.silent (span.after (steps_of_segment ran) silent), ⟨?_, ?_, ?_⟩⟩
  · simpa only [List.append_nil] using Steps.next beamRun (.refl _)
  · rw [eraseInternalEvents_append, setup.silent, List.nil_append, eraseInternalEvents_append, silent,
      List.append_nil]
    exact observe
  · rw [sourceFrame, frameAt]
    exact destination
  · have stackEq : finish.stack = t.stack := by
      rw [stack, targetStack]
      exact setup.stack
    rw [sourceStack, stackEq]
    exact agreement
  · rw [targetProcessEq] at process
    rw [sourceProcessEq, process]
    exact processes

/-- A site with a fixed target width can synchronize an independent
target execution at that exact step count. -/
def SpanWidth (width : Option Nat) (step : State World → TracedStep (State World))
    (start : State World) (events : Trace) (finish : State World) : Prop :=
  match width with
  | none => True
  | some count => Segment step start count events finish

/-- A runtime callee starts at its linked ABI entry. Its first paired
bytecode site may follow the synthetic entry instructions. Whoever builds the callee's placement
(`IMPORT-RESOLVES-F0` and the call families) must supply its `contextOrigin`: the callee module's
reference context under the program's linkage and literals (`LIFT-PLACEMENT-ORIGIN`). -/
def CalleeEntry (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (program : LiftSsaExt.Program) (source entry : Frame)
    (width : Option Nat := none) : Prop :=
  ∃ body count, LandingPrefixAt program entry body count ∧
    (FrameSite core source body ∨ PendingBlockLabel core source body) ∧
    (∀ length, width = some length → count + 1 = length)

private theorem finish_callee_entry {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t beam compiled : State World}
    {left right : Trace} {width : Option Nat}
    (entered : ObservedSteps core runtime source program s t left right beam compiled)
    (span : EmissionSpan (LiftSsaExt.step runtime program) t right compiled)
    (head : SpanWidth (width.map (fun _ => 1)) (LiftSsaExt.step runtime program) t right compiled)
    (callee : CalleeEntry core program beam.frame compiled.frame width)
    (saved : List.Forall₂ (SavedFramesAgree core program) beam.stack compiled.stack)
    (process : { beam.process with reds := 0 } = { compiled.process with reds := 0 }) :
    ∃ raw final, ObservedSteps core runtime source program s t left raw beam final ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw final ∧
      StatesAgree core program beam final ∧ SpanWidth width (LiftSsaExt.step runtime program) t raw final := by
  obtain ⟨body, count, path, paired, total⟩ := callee
  obtain ⟨events, final, segment, silent, frame, stack, updated⟩ := path.run runtime compiled rfl
  have ran := steps_of_segment segment
  have tail : ObservedSteps core runtime source program beam compiled [] events beam final :=
    .ordinary (.refl _) ran silent.symm
  have active : FrameSite core beam.frame final.frame ∨ PendingBlockLabel core beam.frame final.frame :=
    frame.symm ▸ paired
  refine ⟨right ++ events, final, by simpa only [List.append_nil] using entered.append tail, span.after ran silent,
    ⟨active.elim Or.inl (fun label => .inr (.inr (.inl label))), by rwa [stack], ?_⟩, ?_⟩
  · rw [updated]
    exact process
  · cases width with
    | none => trivial
    | some length =>
      have size := total length rfl
      have result : Segment (LiftSsaExt.step runtime program) t (1 + count) (right ++ events) final :=
        (show Segment (LiftSsaExt.step runtime program) t 1 right compiled from head).append segment
      rw [Nat.add_comm, size] at result
      exact result

/-- Calls and tail calls enter the paired function body after the linked
entry path. The entry instructions preserve the saved continuations. -/
theorem matched_call_from_entry {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program}
    {s t : State World} (site : CallSite) {sourcePc targetPc : Nat}
    {args : List FullBeam.Src} {operands : List FullSsa.Operand} {values : List FullVal}
    {sourceMode targetMode : CallMode} {width : Option Nat}
    (sourceAt : source.fetch s.frame.point = some (.reference (site.source sourcePc args sourceMode)))
    (targetAt : program.fetch t.frame.point =
      some (.reference (.control (site.target targetPc operands targetMode))))
    (sourceArgs : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (targetArgs : operands.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (resolves : site.resolves runtime source.tables program.tables t sourcePc targetPc values.length)
    (agreement : StatesAgree core program s t)
    (continuations : CallContinuationsAgree core program s t sourceMode targetMode)
    (callee : CalleeEntry core program ⟨⟨site.module s, sourcePc⟩, fun i => values[i]?, [], none⟩
      ⟨⟨site.module t, targetPc⟩, fun i => values[i]?, [], none⟩ width) :
    let next := afterCall (s.charge runtime 1).2 ⟨site.module s, sourcePc⟩ values sourceMode
    LiftGuard.sourceStep runtime source s = .next (s.charge runtime 1).1 next ∧
    ∃ raw final, ObservedSteps core runtime source program s t (s.charge runtime 1).1 raw next final ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw final ∧
      StatesAgree core program next final ∧ SpanWidth width (LiftSsaExt.step runtime program) t raw final := by
  intro next
  obtain ⟨beam, paired, span⟩ := observed_call runtime source program s t site sourceAt targetAt
    sourceArgs targetArgs resolves agreement
  have head := (call_entry_steps runtime source program s t site sourceAt targetAt
    sourceArgs targetArgs resolves).2
  refine ⟨beam, finish_callee_entry paired span ?_ callee ?_ agreement.process⟩
  · cases width
    · trivial
    · simpa only [SpanWidth, Option.map_some, List.append_nil] using Segment.cons head (Segment.nil _)
  · cases continuations with
    | tail => exact agreement.saved
    | resume dst current | resumeSingle dst current => exact .cons current agreement.saved

/-- APPLY and local/exported closures share the same linked-callee
path. Explicit arguments and captured words enter in ABI order. -/
theorem matched_indirect_entry {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t : State World}
    {values passed : List FullVal} {sourceMode targetMode : CallMode} {callee : LiftIndirect.Callee}
    {call : FullSsa.Term} {entry targetEntry : Point}
    (pair : LiftIndirect.CallPair source s t values sourceMode targetMode callee call)
    (fetched : program.fetch t.frame.point = some (.reference (.control call)))
    (beamLookup : LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee (.enter entry passed))
    (ssaLookup : LiftIndirect.Resolution runtime program.tables.exports program.tables.funs values callee
      (.enter targetEntry passed))
    (agreement : StatesAgree core program s t)
    (continuation : CallContinuationsAgree core program s t sourceMode targetMode)
    (linked : CalleeEntry core program ⟨entry, fun i => passed[i]?, [], none⟩
      ⟨targetEntry, fun i => passed[i]?, [], none⟩) :
    let next := afterCall (s.charge runtime 1).2 entry passed sourceMode
    LiftGuard.sourceStep runtime source s = .next ((s.charge runtime 1).1 ++ callee.events values) next ∧
    ∃ raw final, ObservedSteps core runtime source program s t ((s.charge runtime 1).1 ++ callee.events values)
      raw next final ∧ EmissionSpan (LiftSsaExt.step runtime program) t raw final ∧
      StatesAgree core program next final := by
  intro next
  have beam : LiftGuard.sourceStep runtime source s = .next ((s.charge runtime 1).1 ++ callee.events values) next := by
    rw [pair.source_step, beamLookup.execute]
    simp [TracedStep.prepend, enterCall, afterCall, next]
    rfl
  let compiled := afterCall (t.charge runtime 1).2 targetEntry passed targetMode
  have raw : callee.call runtime program.tables.exports program.tables.funs t values targetMode =
      .next ((t.charge runtime 1).1 ++ callee.events values) compiled := by
    rw [ssaLookup.execute]
    simp [TracedStep.prepend, enterCall, afterCall, compiled]
    rfl
  have ssa : LiftSsaExt.step runtime program t = .next ((t.charge runtime 1).1 ++ callee.events values) compiled := by
    rw [pair.target_step fetched, raw]
    cases continuation
    · exact LiftSsaExt.Program.finishTailCall_keeps_stack program t compiled _ _ rfl
    · rfl
    · rfl
  have saved : List.Forall₂ (SavedFramesAgree core program) next.stack compiled.stack := by
    cases continuation with
    | tail => exact agreement.saved
    | resume dst saved | resumeSingle dst saved => exact .cons saved agreement.saved
  obtain ⟨raw, final, observed, span, agrees, _⟩ :=
    finish_callee_entry (width := none) (ObservedSteps.pair_charged_step beam ssa) (.single ssa) True.intro linked saved agreement.process
  exact ⟨beam, raw, final, observed, span, agrees⟩

private theorem charge_events_cost (runtime : Runtime World) (state : State World) (cost : Nat) :
    eraseInternalEvents (state.charge runtime cost).1 = [] := by
  simp only [State.charge, Spec.charge]
  split <;> rfl

/-- **`erlang:apply/2,3` unwrapped into an entry on both sides** (`APPLY-VIA-CALLFUN`): an `apply`
or a call of the exported fun `erlang:apply/2,3` that both sides unwrap (`unwrapApply` reads only
the runtime and the values, so the unwrapped levels' reductions and events agree) to linked
entries. The unwrapped levels' charge is a runtime event and `StatesAgree` ignores reductions, so
the call is matched as `matched_indirect_entry` matches a resolved one. -/
theorem matched_unwrapped_entry {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t : State World}
    {values passed : List FullVal} {sourceMode targetMode : CallMode} {callee : LiftIndirect.Callee}
    {call : FullSsa.Term} {entry targetEntry : Point} {cost : Nat} {evs : Trace}
    (pair : LiftIndirect.CallPair source s t values sourceMode targetMode callee call)
    (fetched : program.fetch t.frame.point = some (.reference (.control call)))
    (beamLookup : LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee
      (.unwrapped cost evs (.enter entry passed)))
    (ssaLookup : LiftIndirect.Resolution runtime program.tables.exports program.tables.funs values callee
      (.unwrapped cost evs (.enter targetEntry passed)))
    (agreement : StatesAgree core program s t)
    (continuation : CallContinuationsAgree core program s t sourceMode targetMode)
    (linked : CalleeEntry core program ⟨entry, fun i => passed[i]?, [], none⟩
      ⟨targetEntry, fun i => passed[i]?, [], none⟩) :
    let charged := ((s.charge runtime 1).2.charge runtime cost)
    let next := afterCall charged.2 entry passed sourceMode
    let events := (s.charge runtime 1).1 ++ (callee.events values ++ (charged.1 ++ evs))
    LiftGuard.sourceStep runtime source s = .next events next ∧
    ∃ raw final, ObservedSteps core runtime source program s t events raw next final ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw final ∧ StatesAgree core program next final := by
  intro charged next events
  have beam : LiftGuard.sourceStep runtime source s = .next events next := by
    rw [pair.source_step, beamLookup.execute]
    simp only [LiftIndirect.Outcome.exec, next, events, charged]
    generalize (s.charge runtime 1).2.charge runtime cost = c
    obtain ⟨tr, mid⟩ := c
    cases sourceMode <;> simp [TracedStep.prepend, enterCall, afterCall] <;> rfl
  let targetCharged := (t.charge runtime 1).2.charge runtime cost
  let compiled := afterCall targetCharged.2 targetEntry passed targetMode
  let targetEvents := (t.charge runtime 1).1 ++ (callee.events values ++ (targetCharged.1 ++ evs))
  have raw : callee.call runtime program.tables.exports program.tables.funs t values targetMode =
      .next targetEvents compiled := by
    rw [ssaLookup.execute]
    simp only [LiftIndirect.Outcome.exec, compiled, targetEvents, targetCharged]
    generalize (t.charge runtime 1).2.charge runtime cost = c
    obtain ⟨tr, mid⟩ := c
    cases targetMode <;> simp [TracedStep.prepend, enterCall, afterCall] <;> rfl
  have ssa : LiftSsaExt.step runtime program t = .next targetEvents compiled := by
    rw [pair.target_step fetched, raw]
    cases continuation
    · exact LiftSsaExt.Program.finishTailCall_keeps_stack program t compiled _ _ rfl
    · rfl
    · rfl
  have saved : List.Forall₂ (SavedFramesAgree core program) next.stack compiled.stack := by
    cases continuation with
    | tail => exact agreement.saved
    | resume dst saved | resumeSingle dst saved => exact .cons saved agreement.saved
  have observed : ObservedSteps core runtime source program s t events targetEvents next compiled :=
    ObservedSteps.pair_step beam ssa (by
      simp only [events, targetEvents, charged, targetCharged, eraseInternalEvents_append, charge_events, charge_events_cost])
  obtain ⟨raw, final, observed, span, agrees, _⟩ :=
    finish_callee_entry (width := none) observed (.single ssa) True.intro linked saved agreement.process
  exact ⟨beam, raw, final, observed, span, agrees⟩

/-- **`erlang:apply/2,3` unwrapped into a returning builtin, kept** (`APPLY-VIA-CALLFUN`): both
sides unwrap alike and call the builtin from the same module with the same arguments, then write
the value and go on. -/
theorem matched_unwrapped_builtin {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t : State World}
    {values xs : List FullVal} {dst m f cost : Nat} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
    {evs : Trace} {value : FullVal} {world : World} {bifTrace : Trace}
    (pair : LiftIndirect.CallPair source s t values (.keep 0) (.keep dst) callee call)
    (fetched : program.fetch t.frame.point = some (.reference (.control call)))
    (beamLookup : LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee
      (.unwrapped cost evs (.builtin m f xs)))
    (ssaLookup : LiftIndirect.Resolution runtime program.tables.exports program.tables.funs values callee
      (.unwrapped cost evs (.builtin m f xs)))
    (agreement : StatesAgree core program s t) (sameModule : s.currentModule = t.currentModule)
    (invoked : runtime.bifCall s.process s.currentModule m f xs = (.returned value, world, bifTrace))
    (resume : FrameSite core (s.advance.withRegs (s.frame.regs.write 0 value)).frame
      (t.advance.withRegs (t.frame.regs.write dst value)).frame) :
    ∃ trace s' raw t', LiftGuard.sourceStep runtime source s = .next trace s' ∧
      ObservedSteps core runtime source program s t trace raw s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw t' ∧ StatesAgree core program s' t' := by
  let sc := (s.charge runtime 1).2.charge runtime cost
  let tc := (t.charge runtime 1).2.charge runtime cost
  have sourceCall : runtime.callBif sc.2.process sc.2.currentModule m f xs =
      (.returned value, { sc.2.process with world }, bifTrace) := Runtime.callBif_of_bifStep invoked
  have targetCall : runtime.callBif tc.2.process tc.2.currentModule m f xs =
      (.returned value, { tc.2.process with world }, bifTrace) :=
    Runtime.callBif_of_bifStep (by
      change runtime.bifCall t.process t.currentModule m f xs = _
      rw [← Runtime.bifCall_reds agreement.process, ← sameModule]; exact invoked)
  let sourceNext : State World :=
    { s.advance.withRegs (s.frame.regs.write 0 value) with process := { sc.2.process with world } }
  let targetNext : State World :=
    { t.advance.withRegs (t.frame.regs.write dst value) with process := { tc.2.process with world } }
  let left := (s.charge runtime 1).1 ++ (callee.events values ++ (sc.1 ++ (evs ++ bifTrace)))
  let right := (t.charge runtime 1).1 ++ (callee.events values ++ (tc.1 ++ (evs ++ bifTrace)))
  have beam : LiftGuard.sourceStep runtime source s = .next left sourceNext := by
    rw [pair.source_step, beamLookup.execute]
    simp only [LiftIndirect.Outcome.exec]
    rw [sourceCall]
    simp [TracedStep.prepend, returnCall, left, sourceNext, sc]
    rfl
  have ssa : LiftSsaExt.step runtime program t = .next right targetNext := by
    rw [pair.target_step fetched]
    change callee.call runtime program.tables.exports program.tables.funs t values (.keep dst) = _
    rw [ssaLookup.execute]
    simp only [LiftIndirect.Outcome.exec]
    rw [targetCall]
    simp [TracedStep.prepend, returnCall, right, targetNext, tc]
    rfl
  refine ⟨left, sourceNext, right, targetNext, beam,
    ObservedSteps.pair_step beam ssa (by
      simp only [left, right, sc, tc, eraseInternalEvents_append, charge_events, charge_events_cost]),
    .single ssa, .inl resume, agreement.saved, ?_⟩
  exact congrArg (fun (p : Process World) => { p with world }) agreement.process

theorem matched_protected_call_from_entry {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t : State World}
    {edge : LiftSsaExt.ExceptionTarget} {values : List FullVal} {left right : Trace}
    {sourceEntry targetEntry : Point} {dst : Nat} {workerDsts : Option (List Nat)}
    (site : ProtectedCallSite runtime source program s t edge values sourceEntry targetEntry dst workerDsts left right)
    (clear : t.frame.handlers = []) (agreement : StatesAgree core program s t)
    (saved : SavedFramesAgree core program ⟨s.advance.frame, 0, none, none⟩
      (LiftSsaExt.protectedContinuation t edge dst workerDsts))
    (callee : CalleeEntry core program ⟨sourceEntry, fun i => values[i]?, [], none⟩
      ⟨targetEntry, fun i => values[i]?, [], none⟩) :
    let next := afterCall (s.charge runtime 1).2 sourceEntry values (.keep 0)
    LiftGuard.sourceStep runtime source s = .next ((s.charge runtime 1).1 ++ left) next ∧
    ∃ raw final, ObservedSteps core runtime source program s t ((s.charge runtime 1).1 ++ left) raw next final ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw final ∧
      StatesAgree core program next final := by
  intro next
  obtain ⟨beam, paired, span⟩ := observed_protected_call site clear agreement
  obtain ⟨raw, final, observed, emitted, agrees, _⟩ :=
    finish_callee_entry (width := none) paired span True.intro callee (.cons saved agreement.saved) agreement.process
  exact ⟨beam, raw, final, observed, emitted, agrees⟩

abbrev LinkedBody (program : LiftSsaExt.Program) (core : ssa.SsaProgram) (funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable) (f : ssa.SsaFunction)
    (base index : Nat) (entry : ssa.SsaBlock) (row : ssa.SsaBlock) :=
  ∀ offset instruction, row.instrs.val[offset]? = some instruction →
    ∃ actual, program.lowerInstr (.ofProgram core) f base entry.params.val instruction
      (CoreToFullSsa.programLink core funIndex) = some actual ∧
      program.fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base index + offset⟩ = some actual

/-- A BEAM try landing consumes the pending payload once. The linked SSA
may cross a zero-parameter trampoline and reduction checks before reading
it. Argument passing in the path uses the actual linked edge operands. -/
theorem matched_try_trampoline {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t : State World}
    (agreement : StatesAgree core program s t)
    {landing : Frame} {handler targetHandler : Handler} {exc : Exception} {slot : Nat}
    {writes : List Nat} {regs : RegFile}
    (path : LandingPrefix program t.frame landing)
    (caught : s.frame.caught = some (handler, exc))
    (targetCaught : t.frame.caught = some (targetHandler, exc))
    (sameKind : handler.kind = targetHandler.kind)
    (slotEq : handler.slot = slot) (kind : handler.kind = .tryHandler)
    (sourceAt : source.fetch s.frame.point = some (.reference (.tryCase slot)))
    (targetAt : program.fetch landing.point = some (.landing .tryHandler writes))
    (written : FullSsa.bindResults landing.regs writes (LiftSsaExt.landingValues runtime .tryHandler exc) = some regs)
    (destination : FrameSite core
      { s.advance.frame with caught := none, regs :=
        (((s.frame.regs.write 0 (.atom (Beam.classAtom exc.cls))).write 1 exc.reason).write 2
          (.rawStacktrace exc.cls exc.stacktrace)) }
      { landing with point := { landing.point with pc := landing.point.pc + 1 }, regs, caught := none }) :
    ∃ raw s' t', LiftGuard.sourceStep runtime source s = .next [] s' ∧
      ObservedSteps core runtime source program s t [] raw s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw t' ∧
      StatesAgree core program s' t' := by
  obtain ⟨raw, arrived, targetSteps, silent, frame, stack, process⟩ := path.run runtime t rfl
  have arrivedCaught : arrived.frame.caught = some (targetHandler, exc) := by
    rw [frame, path.caught, targetCaught]
  have payload : caughtPayload s.frame = caughtPayload arrived.frame := by
    simp [caughtPayload, caught, arrivedCaught, sameKind]
  have landingAt : program.fetch arrived.frame.point = some (.landing .tryHandler writes) := by rwa [frame]
  have bound : FullSsa.bindResults arrived.frame.regs writes
      (LiftSsaExt.landingValues runtime .tryHandler exc) = some regs := by rwa [frame]
  obtain ⟨beam, ssa⟩ := caught_try_steps payload caught arrivedCaught slotEq kind sourceAt landingAt bound
  have targetRun := targetSteps.append (.next ssa (.refl _))
  simp only [List.append_nil] at targetRun
  refine ⟨raw, _, _, beam, .ordinary (.next beam (.refl _)) targetRun silent.symm, ?_, ?_⟩
  · simpa only [List.append_nil] using EmissionSpan.before targetSteps silent (.single ssa)
  · refine restore_frame_agreement agreement ?_ rfl stack ?_ process
    · simpa only [State.advance, State.atPc, frame] using destination
    · cases s
      rfl

/-- A caught BEAM instruction corresponds to the linked catch reader and its
jump. The target transfers the value written by the reader through the
trampoline's actual parameter arguments, then runs any inserted reduction
check before resuming at the catch body. -/
theorem matched_catch_trampoline {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t : State World}
    (agreement : StatesAgree core program s t)
    {landing resumed : Frame} {handler targetHandler : Handler}
    {exc : Exception} {slot dst : Nat} {edge : FullSsa.Edge} {writes : List (Nat × FullVal)}
    (head : LandingPrefix program t.frame landing)
    (caught : s.frame.caught = some (handler, exc))
    (targetCaught : t.frame.caught = some (targetHandler, exc))
    (sameKind : handler.kind = targetHandler.kind)
    (slotEq : handler.slot = slot) (kind : handler.kind = .catchHandler)
    (sourceAt : source.fetch s.frame.point = some (.reference (.catchEnd slot)))
    (targetAt : program.fetch landing.point = some (.landing .catchHandler [dst]))
    (jumpAt : program.fetch { landing.point with pc := landing.point.pc + 1 } =
      some (.reference (.control (.condBr (.constant (.bool true)) edge edge))))
    (arguments : ∀ value, LiftSsaExt.landingValues runtime .catchHandler exc = [value] →
      edge.arguments.mapM (fun (slot, operand) =>
        (operand.read (landing.regs.write dst value)).map (slot, ·)) = some writes)
    (tail : ∀ value, LiftSsaExt.landingValues runtime .catchHandler exc = [value] →
      LandingPrefix program
        { landing with
          point := { landing.point with pc := edge.target }
          regs := writes.foldl (fun rs (slot, value) => rs.write slot value) (landing.regs.write dst value)
          caught := none } resumed)
    (destination : ∀ value, LiftSsaExt.landingValues runtime .catchHandler exc = [value] →
      FrameSite core { s.advance.frame with regs := s.frame.regs.write 0 value, caught := none } resumed) :
    ∃ raw s' t', LiftGuard.sourceStep runtime source s = .next [] s' ∧
      ObservedSteps core runtime source program s t [] raw s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw t' ∧
      StatesAgree core program s' t' := by
  obtain ⟨first, arrived, firstSteps, silentFirst, frame, stack, process⟩ := head.run runtime t rfl
  have arrivedCaught : arrived.frame.caught = some (targetHandler, exc) := by
    rw [frame, head.caught, targetCaught]
  have payload : caughtPayload s.frame = caughtPayload arrived.frame := by
    simp [caughtPayload, caught, arrivedCaught, sameKind]
  have landingAt : program.fetch arrived.frame.point = some (.landing .catchHandler [dst]) := by rwa [frame]
  obtain ⟨value, valueEq, beamRun, landingRun⟩ := caught_catch_steps payload caught arrivedCaught
    slotEq kind sourceAt landingAt
  let read : State World := { arrived.advance with frame := {
    arrived.advance.frame with regs := arrived.frame.regs.write dst value, caught := none } }
  have suffix : LandingPrefix program read.frame resumed := by
    simp only [read, State.advance, State.atPc, frame]
    exact .jump jumpAt (arguments value valueEq) (tail value valueEq)
  obtain ⟨last, final, lastSteps, silentLast, finalFrame, lastStack, lastProcess⟩ := suffix.run runtime read rfl
  have targetSteps := firstSteps.append (Steps.next landingRun lastSteps)
  refine ⟨first ++ last, _, final, beamRun, .ordinary (.next beamRun (.refl _)) targetSteps ?_, ?_, ?_⟩
  · rw [eraseInternalEvents_append, silentFirst, silentLast]
    rfl
  · exact .before firstSteps silentFirst (.emit landingRun lastSteps silentLast)
  · refine restore_frame_agreement agreement ?_ rfl (lastStack.trans stack) ?_ ?_
    · rw [finalFrame]
      exact destination value valueEq
    · cases s
      rfl
    · rw [lastProcess]
      change { arrived.process with reds := final.process.reds } = _
      rw [process]

/-- Integer arithmetic is one continuing step under the common relation,
with its result in the source destination and its actual linked SSA slot. -/
theorem matched_integer_arithmetic (runtime : Runtime World) {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    (source : LiftGuard.SourceProgram) (program : LiftSsaExt.Program)
    (s t : State World) (kind : ssa.lift.ArithmeticOp)
    (src : List FullBeam.Src) (operands : List FullSsa.Operand) (sourceDst targetDst : Nat)
    (lhs rhs : Int)
    (sourceAt : source.fetch s.frame.point =
      some (.reference (.exec (LiftControl.arithmeticPrim kind) src [sourceDst])))
    (targetAt : program.fetch t.frame.point = some (.reference
      (.prim ⟨LiftControl.arithmeticPrim kind, operands, [targetDst], none⟩)))
    (sourceRead : src.mapM (FullBeam.Src.read s.frame.regs) = some [.int lhs, .int rhs])
    (targetRead : operands.mapM (FullSsa.Operand.read t.frame.regs) = some [.int lhs, .int rhs])
    (small : intFits ((LiftControl.arithmeticOp kind).eval lhs rhs) = true)
    (agreement : StatesAgree core program s t)
    (active : FrameSite core
      (s.advance.withRegs (s.frame.regs.write sourceDst (LiftControl.arithmeticValue lhs rhs kind))).frame
      (t.advance.withRegs (t.frame.regs.write targetDst (LiftControl.arithmeticValue lhs rhs kind))).frame) :
    let value := LiftControl.arithmeticValue lhs rhs kind
    let s' := s.advance.withRegs (s.frame.regs.write sourceDst value)
    let t' := t.advance.withRegs (t.frame.regs.write targetDst value)
    LiftGuard.sourceStep runtime source s = .next [] s' ∧
      ObservedSteps core runtime source program s t [] [] s' t' ∧
      LiftSsaExt.step runtime program t = .next [] t' ∧
      StatesAgree core program s' t' := by
  have steps := arithmetic_steps runtime source program s t kind src operands
    sourceDst targetDst (.int lhs) (.int rhs) sourceAt targetAt sourceRead targetRead
  simp only [LiftControl.arithClass_int small] at steps
  obtain ⟨beamRun, ssaRun⟩ := steps
  exact ⟨beamRun, ObservedSteps.pair_step beamRun ssaRun rfl, ssaRun, .inl active, agreement.saved, agreement.process⟩

/-- Register-only instructions consume one bytecode position and preserve
the linked target PC. The next frame comes from the actual emission suffix,
not from a separately supplied successor simulation. -/
theorem matched_in_block_move {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {target : LiftSsaExt.Program} {s t : State World}
    (agreement : StatesAgree core target s t) (site : FramePlacement core s.frame t.frame)
    {ins : beam.BeamInstr} {src dst : LiftFrame.Register} {srcSlot dstSlot : U32}
    {id : ssa.ValId} {value : FullVal} {stop : Usize}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 64#u16) (operands : ins.args.val = [src.operand, dst.operand])
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec .move [.reg src.beamSlot] [dst.beamSlot])))
    (sourceRead : s.frame.regs src.beamSlot = some value)
    (srcRange : src.inRange site.state) (dstRange : dst.inRange site.state)
    (aliasFree : dst.unaliased site.state)
    (srcMapped : FnLift.rid site.state src.operand = ok (some srcSlot))
    (dstMapped : FnLift.rid site.state dst.operand = ok (some dstSlot))
    (binding : site.state.regs.val[srcSlot.val]? = some (some id))
    (inside : dstSlot.val < site.state.regs.val.length)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    let s' := s.advance.withRegs (s.frame.regs.write dst.beamSlot value)
    LiftGuard.sourceStep runtime source s = .next [] s' ∧
      ObservedSteps core runtime source target s t [] [] s' t ∧ StatesAgree core target s' t := by
  dsimp only
  obtain ⟨after, dispatch, shape, regWidth, registers⟩ := LiftFrame.frame_move_registers s.frame.regs t.frame.regs
    site.state site.lifted.input site.bytecode site.block site.entry.params.val bytecode opcode operands
    srcRange dstRange aliasFree srcMapped dstMapped binding inside sourceRead site.registers
  obtain ⟨next, width, emission⟩ :=
    site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have advance : next.val = site.bytecode.val + 1 := by simpa using width
  have active := site.after_register_step _ (by rwa [advance]) emission shape regWidth registers
  have sourceStep : LiftGuard.sourceStep runtime source s =
      .next [] (s.advance.withRegs (s.frame.regs.write dst.beamSlot value)) := by
    rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
    simp [FullBeam.exec, FullBeam.Src.read, sourceRead, Prim.eval, RegFile.writeMany,
      State.advance, State.atPc, State.withRegs]
  exact ⟨sourceStep, .ordinary (.next sourceStep (.refl _)) (.refl _) rfl,
    .inl active, agreement.saved, agreement.process⟩

/-- Ordinary allocation and deallocation clear the compiler's Y names.
The actual subsequent bytecode cursor supplies the target stutter site. -/
theorem matched_in_block_stack_reset {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {target : LiftSsaExt.Program} {s t : State World}
    (agreement : StatesAgree core target s t) (site : FramePlacement core s.frame t.frame)
    {ins : beam.BeamInstr} {stop : Usize} {after : FnLift}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 12#u16 ∨ ins.opcode = 18#u16)
    (sourceAt : source.fetch s.frame.point = some (.reference (.jump (s.frame.point.pc + 1))))
    (reset : FnLift.kill_y site.state = ok after)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    LiftGuard.sourceStep runtime source s = .next [] s.advance ∧
      ObservedSteps core runtime source target s t [] [] s.advance t ∧ StatesAgree core target s.advance t := by
  obtain ⟨dispatch, sourceStep, registers⟩ :=
    stack_reset_step runtime source s t bytecode opcode reset sourceAt site.registers
  obtain ⟨next, width, emission⟩ :=
    site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have advance : next.val = site.bytecode.val + 1 := by simpa using width
  have active := site.after_register_step s.frame.regs (by rwa [advance]) emission
    (LiftFrame.kill_y_fields reset).1 (LiftFrame.kill_y_fields reset).2.1 registers
  exact ⟨sourceStep, .ordinary (.next sourceStep (.refl _)) (.refl _) rfl,
    .inl active, agreement.saved, agreement.process⟩

/-- SWAP between registers of either bank consumes one bytecode position and preserves the linked
target PC: the dispatch exchanges the two compiler bindings (`LiftFrame.frame_swap_registers`). -/
theorem matched_in_block_swap {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {target : LiftSsaExt.Program} {s t : State World}
    (agreement : StatesAgree core target s t) (site : FramePlacement core s.frame t.frame)
    {ins : beam.BeamInstr} {a b : LiftFrame.Register} {aSlot bSlot : U32}
    {ida idb : ssa.ValId} {va vb : FullVal} {stop : Usize}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 169#u16) (operands : ins.args.val = [a.operand, b.operand])
    (sourceAt : source.fetch s.frame.point =
      some (.data ⟨.swap, [.reg a.beamSlot, .reg b.beamSlot], [a.beamSlot, b.beamSlot]⟩))
    (aRead : s.frame.regs a.beamSlot = some va) (bRead : s.frame.regs b.beamSlot = some vb)
    (aRange : a.inRange site.state) (bRange : b.inRange site.state)
    (aSafe : a.unaliased site.state) (bSafe : b.unaliased site.state)
    (aMapped : FnLift.rid site.state a.operand = ok (some aSlot))
    (bMapped : FnLift.rid site.state b.operand = ok (some bSlot))
    (aBinding : site.state.regs.val[aSlot.val]? = some (some ida))
    (bBinding : site.state.regs.val[bSlot.val]? = some (some idb))
    (aInside : aSlot.val < site.state.regs.val.length) (bInside : bSlot.val < site.state.regs.val.length)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    let s' := s.advance.withRegs ((s.frame.regs.write a.beamSlot vb).write b.beamSlot va)
    LiftGuard.sourceStep runtime source s = .next [] s' ∧
      ObservedSteps core runtime source target s t [] [] s' t ∧ StatesAgree core target s' t := by
  dsimp only
  obtain ⟨after, dispatch, shape, regWidth, registers⟩ := LiftFrame.frame_swap_registers s.frame.regs
    t.frame.regs site.state site.lifted.input site.bytecode site.block site.entry.params.val bytecode
    opcode operands aRange bRange aSafe bSafe aMapped bMapped aBinding bBinding aInside bInside
    aRead bRead site.registers
  obtain ⟨next, width, emission⟩ :=
    site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have advance : next.val = site.bytecode.val + 1 := by simpa using width
  have active := site.after_register_step _ (by rwa [advance]) emission shape regWidth registers
  have sourceStep : LiftGuard.sourceStep runtime source s =
      .next [] (s.advance.withRegs ((s.frame.regs.write a.beamSlot vb).write b.beamSlot va)) := by
    rw [LiftGuard.source_fetch_data runtime source s sourceAt]
    simp [LiftGuard.SourceData.step, LiftGuard.SourceDataOp.eval, FullBeam.Src.read, aRead, bRead,
      RegFile.writeMany]
  exact ⟨sourceStep, .ordinary (.next sourceStep (.refl _)) (.refl _) rfl,
    .inl active, agreement.saved, agreement.process⟩

/-- The handler a trimmed row stands for: its catch tag's Y slot drops by N with the row's. -/
private theorem trimmed_handler_row {ctx : Frontend.Context} {count remaining : Nat} {trim : U32}
    (castVal : trim.val = count) {handler : Handler} {row next : U32 × U32 × Bool}
    (agrees : HandlerRow ctx handler row) (trimmed : LiftFrame.TrimmedRow trim row next) :
    HandlerRow ctx ((LiftGuard.SourceTrim.mk count remaining).handler handler) next := by
  obtain ⟨slot, target, kind⟩ := agrees
  obtain ⟨large, lowered, rest⟩ := trimmed
  have shifted : 1024 + count ≤ handler.slot := by omega
  simp only [LiftGuard.SourceTrim.handler, if_pos shifted]
  refine ⟨?_, ?_, ?_⟩
  · show handler.slot - count = 1024 + next.1.val
    omega
  · rw [show next.2.1 = row.2.1 from congrArg Prod.fst rest]
    exact target
  · rw [show next.2.2 = row.2.2 from congrArg Prod.snd rest]
    exact kind

private theorem trimmed_handler_rows {ctx : Frontend.Context} {count remaining : Nat} {trim : U32}
    (castVal : trim.val = count) :
    ∀ {handlers : List Handler} {rows nexts : List (U32 × U32 × Bool)},
      List.Forall₂ (HandlerRow ctx) handlers rows → List.Forall₂ (LiftFrame.TrimmedRow trim) rows nexts →
      List.Forall₂ (HandlerRow ctx) (handlers.map (LiftGuard.SourceTrim.mk count remaining).handler) nexts
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons agrees more, .cons trimmed rest =>
    .cons (trimmed_handler_row castVal agrees trimmed) (trimmed_handler_rows castVal more rest)

/-- After `trim N`, the shifted source handlers (`LiftGuard.SourceTrim.shift`) agree with the
lifter's trimmed handler rows (`apply_stack`). -/
private theorem trim_handlers_agree {ctx : Frontend.Context} {state after : FnLift} {source target : Frame}
    {count remaining : Nat} {trim : U32} (castVal : trim.val = count)
    (agreement : FrameHandlersAgree ctx state source target)
    (trimmed : List.Forall₂ (LiftFrame.TrimmedRow trim) state.hstack.val after.hstack.val) :
    FrameHandlersAgree ctx after ((LiftGuard.SourceTrim.mk count remaining).shift source) target := by
  have rows := agreement.rows
  obtain ⟨_, targetHandlers, sourceFree, targetFree⟩ := agreement
  refine ⟨?_, targetHandlers, ?_, targetFree⟩
  · simpa [LiftGuard.SourceTrim.shift, sourceFree] using
      trimmed_handler_rows (remaining := remaining) castVal rows (List.forall₂_reverse_iff.mpr trimmed)
  · simp [LiftGuard.SourceTrim.shift, sourceFree]

/-- `trim N` consumes one bytecode position and preserves the linked target PC: the dispatch
shifts the compiler's Y bindings down by N (`LiftFrame.trim_shift`) and lowers the slot of every
handler row by N (`LiftFrame.apply_stack_trim`); the reference machine shifts its Y window and
its handlers' catch tags (`LiftGuard.SourceTrim.shift`). -/
theorem matched_in_block_trim {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {target : LiftSsaExt.Program} {s t : State World}
    (agreement : StatesAgree core target s t) (site : FramePlacement core s.frame t.frame)
    {ins : beam.BeamInstr} {count remaining : U64} {stop skip : Usize} {after : FnLift}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 136#u16) (operands : ins.args.val = [.Unsigned count, .Unsigned remaining])
    (sourceAt : source.fetch s.frame.point = some (.trim ⟨count.val, remaining.val⟩))
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (effects : ∀ effect, FnLift.eff site.state site.bytecode = ok effect →
      effect.push = none ∧ effect.pop = none ∧ effect.trim = UScalar.cast .U32 count)
    (countSmall : count.val ≤ 1024)
    (nyNarrow : site.state.lay.ny.val ≤ 1024) (xNarrow : site.state.lay.nx.val ≤ 1024)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    let s' : State World := { s.advance with frame := (LiftGuard.SourceTrim.mk count.val remaining.val).shift s.advance.frame }
    LiftGuard.sourceStep runtime source s = .next [] s' ∧
      ObservedSteps core runtime source target s t [] [] s' t ∧ StatesAgree core target s' t := by
  dsimp only
  obtain ⟨skipZero, ba, count', v, baAt, countAt, loopRun, applyRun⟩ :=
    LiftFrame.trim_parts bytecode opcode dispatch
  subst skipZero
  have baIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok (.Unsigned count) := by
    simp [Slice.index_usize, operands]
  obtain rfl := Result.ok_injective (baAt.symm.trans baIs)
  have countEq : count' = count := by
    simp [BeamcCore.Lift.ssa.lift.uval] at countAt
    exact countAt.symm
  subst countEq
  have castVal : (UScalar.cast .U32 count').val = count'.val := by
    have : count'.val < 2 ^ 32 := by omega
    first
      | scalar_tac
      | (simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]; omega)
  have sized := site.registerWidth
  obtain ⟨vLen, fixed, shifted⟩ := LiftFrame.trim_shift site.state.regs site.state.lay.nx site.state.lay.ny
    (UScalar.cast .U32 count') (by rw [sized.1]; omega) (by have := sized.2; rw [sized.1] at this; omega) loopRun
  obtain ⟨afterShape, effect, effectRead, applied⟩ := LiftFrame.apply_hstack_fields applyRun
  obtain ⟨noPush, noPop, trimIs⟩ := effects effect effectRead
  have rowsTrimmed := LiftFrame.apply_stack_trim noPush noPop applied
  rw [trimIs] at rowsTrimmed
  have registers := LiftFrame.trim_registers site.state site.entry.params.val s.frame.regs t.frame.regs
    (UScalar.cast .U32 count') count'.val remaining.val castVal fixed shifted nyNarrow xNarrow site.registers
  obtain ⟨next, width, emission⟩ :=
    site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have advance : next.val = site.bytecode.val + 1 := by simpa using width
  have afterRegs : after.regs = v := by rw [afterShape]
  have afterLay : after.lay = site.state.lay := by rw [afterShape]
  have active := site.advance_source (nextSource := (LiftGuard.SourceTrim.mk count'.val remaining.val).shift
      s.advance.frame) (nextTarget := t.frame) rfl rfl (by rwa [advance]) emission
    (by rw [afterShape]; exact site.active) (by rw [afterShape]; exact site.prefixAt)
    (by
      unfold LiftFrame.RegistersSized
      rw [afterLay, afterRegs, vLen]
      exact site.registerWidth)
    (by
      have frameRegs : ((LiftGuard.SourceTrim.mk count'.val remaining.val).shift s.advance.frame).regs =
          (LiftGuard.SourceTrim.mk count'.val remaining.val).regs s.frame.regs := rfl
      rw [frameRegs, afterShape]
      exact registers.transport rfl rfl)
    (by
      have handlers := trim_handlers_agree (remaining := remaining.val) (state := site.state) (after := after)
        castVal site.handlers rowsTrimmed
      exact handlers)
  have sourceStep : LiftGuard.sourceStep runtime source s =
      .next [] { s.advance with frame := (LiftGuard.SourceTrim.mk count'.val remaining.val).shift s.advance.frame } := by
    rw [LiftGuard.source_fetch_trim runtime source s sourceAt]
    rfl
  exact ⟨sourceStep, .ordinary (.next sourceStep (.refl _)) (.refl _) rfl,
    .inl active, agreement.saved, agreement.process⟩

/-- The actual decoded operand has the compiler slot determined by its
register bank. Only the numeric address needs to fit. -/
private theorem register_address (state : FnLift) (r : LiftFrame.Register)
    (fits : r.liftSlot state ≤ U32.max) :
    ∃ slot : U32, FnLift.rid state r.operand = ok (some slot) ∧ slot.val = r.liftSlot state := by
  cases r with
  | x index => exact ⟨index, rfl, rfl⟩
  | y index =>
    obtain ⟨slot, added, address⟩ := BeamcProofs.uadd_ok state.lay.nx index
      (by simpa only [LiftFrame.Register.liftSlot, UScalar.max_UScalarTy_U32_eq] using fits)
    exact ⟨slot, by simp only [LiftFrame.Register.operand, FnLift.rid, added, bind_ok], address⟩

/-- Coverage for the two register-only operations whose successors are
constructed from the actual emission. Each case describes the current
decoded instruction, live source values and its bytecode boundaries. -/
inductive RegisterStepSite (source : LiftGuard.SourceProgram) {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    (s : State World) {target : Frame} (site : FramePlacement core s.frame target) : Prop
  | move {ins : beam.BeamInstr} {src dst : LiftFrame.Register} {id : ssa.ValId}
      {value : FullVal} {stop : Usize} :
      site.lifted.input.m.code.val[site.bytecode.val]? = some ins →
      ins.opcode = 64#u16 → ins.args.val = [src.operand, dst.operand] →
      source.fetch s.frame.point = some (.reference (.exec .move [.reg src.beamSlot] [dst.beamSlot])) →
      s.frame.regs src.beamSlot = some value →
      src.inRange site.state → dst.inRange site.state → dst.unaliased site.state →
      site.state.regs.val[src.liftSlot site.state]? = some (some id) →
      site.state.bend.val[site.block.val]? = some stop → site.bytecode < stop →
      site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1) →
      RegisterStepSite source s site
  | reset {ins : beam.BeamInstr} {stop : Usize} :
      site.lifted.input.m.code.val[site.bytecode.val]? = some ins →
      (ins.opcode = 12#u16 ∨ ins.opcode = 18#u16) →
      source.fetch s.frame.point = some (.reference (.jump (s.frame.point.pc + 1))) →
      site.state.bend.val[site.block.val]? = some stop → site.bytecode < stop →
      site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1) →
      RegisterStepSite source s site
  | swap {ins : beam.BeamInstr} {a b : LiftFrame.Register} {ida idb : ssa.ValId}
      {va vb : FullVal} {stop : Usize} :
      site.lifted.input.m.code.val[site.bytecode.val]? = some ins →
      ins.opcode = 169#u16 → ins.args.val = [a.operand, b.operand] →
      source.fetch s.frame.point =
        some (.data ⟨.swap, [.reg a.beamSlot, .reg b.beamSlot], [a.beamSlot, b.beamSlot]⟩) →
      s.frame.regs a.beamSlot = some va → s.frame.regs b.beamSlot = some vb →
      a.inRange site.state → b.inRange site.state →
      a.unaliased site.state → b.unaliased site.state →
      site.state.regs.val[a.liftSlot site.state]? = some (some ida) →
      site.state.regs.val[b.liftSlot site.state]? = some (some idb) →
      site.state.bend.val[site.block.val]? = some stop → site.bytecode < stop →
      site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1) →
      RegisterStepSite source s site
  | trim {ins : beam.BeamInstr} {count remaining : U64} {stop skip : Usize} {after : FnLift} :
      site.lifted.input.m.code.val[site.bytecode.val]? = some ins →
      ins.opcode = 136#u16 → ins.args.val = [.Unsigned count, .Unsigned remaining] →
      source.fetch s.frame.point = some (.trim ⟨count.val, remaining.val⟩) →
      FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after) →
      (∀ effect, FnLift.eff site.state site.bytecode = ok effect →
        effect.push = none ∧ effect.pop = none ∧ effect.trim = UScalar.cast .U32 count) →
      count.val ≤ 1024 →
      site.state.lay.ny.val ≤ 1024 → site.state.lay.nx.val ≤ 1024 →
      site.state.bend.val[site.block.val]? = some stop → site.bytecode < stop →
      site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1) →
      RegisterStepSite source s site

/-- An erased instruction stays in its source module and advances from
an actual fetched instruction to the next source PC. -/
structure SourceAdvance (source : LiftGuard.SourceProgram) (s next : State World) : Prop where
  fetched : ∃ instruction, source.fetch s.frame.point = some instruction
  point : next.frame.point = s.advance.frame.point

/-- The local simulation either erases a forward source step or provides
a nonempty target path with a single group of visible events. -/
inductive LocalSpan (source : LiftGuard.SourceProgram) (targetStep : State World → TracedStep (State World))
    (s next t : State World) : Trace → State World → Prop
  | erased (advance : SourceAdvance source s next) : LocalSpan source targetStep s next t [] t
  | emitted {events : Trace} {finish : State World}
      (span : EmissionSpan targetStep t events finish) : LocalSpan source targetStep s next t events finish

theorem LocalSpan.of_silent {source : LiftGuard.SourceProgram} {targetStep : State World → TracedStep (State World)}
    {s next t finish : State World} (steps : Steps targetStep t [] finish)
    (advance : SourceAdvance source s next) : LocalSpan source targetStep s next t [] finish := by
  rcases EmissionSpan.of_silent steps rfl with ⟨_, rfl⟩ | span
  · exact .erased advance
  · exact .emitted span

theorem RegisterStepSite.simulate {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {target : LiftSsaExt.Program} {s t s' : State World} {tr : Trace}
    {site : FramePlacement core s.frame t.frame}
    (coverage : RegisterStepSite source s site) (agreement : StatesAgree core target s t)
    (step : LiftGuard.sourceStep runtime source s = .next tr s') :
    ObservedSteps core runtime source target s t tr [] s' t ∧
      SourceAdvance source s s' ∧ StatesAgree core target s' t := by
  have finish {next : State World} (ran : LiftGuard.sourceStep runtime source s = .next [] next)
      (observed : ObservedSteps core runtime source target s t [] [] next t)
      (agrees : StatesAgree core target next t)
      (advance : SourceAdvance source s next) :
      ObservedSteps core runtime source target s t tr [] s' t ∧
      SourceAdvance source s s' ∧ StatesAgree core target s' t := by
    rw [ran] at step
    cases step
    exact ⟨observed, advance, agrees⟩
  cases coverage with
  | @move ins src dst id value stop bytecode opcode operands fetched read srcRange dstRange aliasFree
      binding stopAt within offset =>
    have srcInside := site.registerWidth.slot_inside srcRange
    have inside := site.registerWidth.slot_inside dstRange
    obtain ⟨srcSlot, srcMapped, srcAddress⟩ := register_address site.state src
      ((Nat.le_of_lt srcInside).trans site.registerWidth.2)
    obtain ⟨dstSlot, dstMapped, dstAddress⟩ := register_address site.state dst
      ((Nat.le_of_lt inside).trans site.registerWidth.2)
    obtain ⟨ran, observed, agrees⟩ := matched_in_block_move (target := target) agreement site
      bytecode opcode operands fetched read srcRange dstRange aliasFree srcMapped dstMapped
      (by simpa only [srcAddress] using binding) (by simpa only [dstAddress] using inside) stopAt within offset
    exact finish ran observed agrees ⟨⟨_, fetched⟩, rfl⟩
  | reset bytecode opcode fetched stopAt within offset =>
    obtain ⟨_, reset⟩ := site.registerWidth.kill_y
    obtain ⟨ran, observed, agrees⟩ := matched_in_block_stack_reset (target := target) agreement site
      bytecode opcode fetched reset stopAt within offset
    exact finish ran observed agrees ⟨⟨_, fetched⟩, rfl⟩
  | @swap ins a b ida idb va vb stop bytecode opcode operands fetched aRead bRead aRange bRange aSafe
      bSafe aBinding bBinding stopAt within offset =>
    have aIn := site.registerWidth.slot_inside aRange
    have bIn := site.registerWidth.slot_inside bRange
    obtain ⟨aSlot, aMapped, aAddress⟩ := register_address site.state a
      ((Nat.le_of_lt aIn).trans site.registerWidth.2)
    obtain ⟨bSlot, bMapped, bAddress⟩ := register_address site.state b
      ((Nat.le_of_lt bIn).trans site.registerWidth.2)
    obtain ⟨ran, observed, agrees⟩ := matched_in_block_swap (target := target) agreement site
      bytecode opcode operands fetched aRead bRead aRange bRange aSafe bSafe aMapped bMapped
      (by simpa only [aAddress] using aBinding) (by simpa only [bAddress] using bBinding)
      (by simpa only [aAddress] using aIn) (by simpa only [bAddress] using bIn) stopAt within offset
    exact finish ran observed agrees ⟨⟨_, fetched⟩, rfl⟩
  | trim bytecode opcode operands fetched dispatch effects countSmall nyNarrow xNarrow
      stopAt within offset =>
    obtain ⟨ran, observed, agrees⟩ := matched_in_block_trim (target := target) agreement site
      bytecode opcode operands fetched dispatch effects countSmall nyNarrow xNarrow
      stopAt within offset
    exact finish ran observed agrees ⟨⟨_, fetched⟩, rfl⟩

/-- An in-block bytecode label advances the source and the actual emission
cursor, while keeping the target execution position and bindings. -/
theorem matched_in_block_label {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program} {s t : State World}
    (agreement : StatesAgree core program s t) (site : FramePlacement core s.frame t.frame)
    {instruction : beam.BeamInstr} {stop : Usize}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some instruction)
    (opcode : instruction.opcode = 1#u16)
    (sourceAt : source.fetch s.frame.point = some (.reference (.jump (s.frame.point.pc + 1))))
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    LiftGuard.sourceStep runtime source s = .next [] s.advance ∧
      ObservedSteps core runtime source program s t [] [] s.advance t ∧ StatesAgree core program s.advance t := by
  have dispatch := LiftRegisters.inert_metadata_dispatch (state := site.state) (block := site.block)
    bytecode (.inl opcode)
  obtain ⟨next, width, emission⟩ :=
    site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have advance : next.val = site.bytecode.val + 1 := by simpa using width
  have active := site.after_register_step s.frame.regs (by rwa [advance]) emission rfl rfl site.registers
  have step : LiftGuard.sourceStep runtime source s = .next [] s.advance := by
    rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
    simp [FullBeam.exec, jump, State.advance]
  exact ⟨step, .ordinary (.next step (.refl _)) (.refl _) rfl, .inl active, agreement.saved, agreement.process⟩

/-- A bytecode whose dispatch leaves the compiler state unchanged advances the source and the
emission cursor, keeping the target position and bindings (`matched_in_block_label` for any inert
dispatch). -/
theorem matched_inert {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program} {s t : State World}
    (agreement : StatesAgree core program s t) (site : FramePlacement core s.frame t.frame)
    {stop : Usize}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok 0#usize, site.state))
    (sourceAt : source.fetch s.frame.point = some (.reference (.jump (s.frame.point.pc + 1))))
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    LiftGuard.sourceStep runtime source s = .next [] s.advance ∧
      ObservedSteps core runtime source program s t [] [] s.advance t ∧ StatesAgree core program s.advance t := by
  obtain ⟨next, width, emission⟩ :=
    site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have advance : next.val = site.bytecode.val + 1 := by simpa using width
  have active := site.after_register_step s.frame.regs (by rwa [advance]) emission rfl rfl site.registers
  have step : LiftGuard.sourceStep runtime source s = .next [] s.advance := by
    rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
    simp [FullBeam.exec, jump, State.advance]
  exact ⟨step, .ordinary (.next step (.refl _)) (.refl _) rfl, .inl active, agreement.saved, agreement.process⟩

/-- The return operand is reconstructed from the actual emission binding for
X0. The saved-frame relation provides the resumed SSA slot and its live frame. -/
theorem matched_return_site {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t : State World}
    (agreement : StatesAgree core program s t) (site : FramePlacement core s.frame t.frame)
    {id : ssa.ValId} {value : FullVal} (binding : site.state.regs.val[0]? = some (some id))
    (inX : 0 < site.state.lay.nx.val)
    (sourceAt : source.fetch s.frame.point = some (.reference (.ret (.reg 0))))
    (targetAt : program.fetch t.frame.point = some (.reference
      (.control (.retMany [CoreToFullSsa.operand site.entry.params.val id]))))
    (sourceRead : s.frame.regs 0 = some value) (caller : s.stack ≠ []) :
    ∃ s' t', LiftGuard.sourceStep runtime source s = .next [] s' ∧
      ObservedSteps core runtime source program s t [] [] s' t' ∧
      LiftSsaExt.step runtime program t = .next [] t' ∧
      StatesAgree core program s' t' := by
  have targetRead : (CoreToFullSsa.operand site.entry.params.val id).read t.frame.regs = some value :=
    (site.registers.1 0 inX id binding).symm.trans sourceRead
  cases sourceStack : s.stack with
  | nil => exact (caller sourceStack).elim
  | cons saved rest =>
    have pairedStack := agreement.saved
    rw [sourceStack] at pairedStack
    cases targetStack : t.stack with
    | nil => rw [targetStack] at pairedStack; cases pairedStack
    | cons targetSaved targetRest =>
      rw [targetStack] at pairedStack
      obtain ⟨savedPair, _⟩ := List.forall₂_cons.mp pairedStack
      obtain ⟨dst, sourceDst, sourceMode, targetMode, _, _, protection⟩ := savedPair
      have sourcePlain : saved.callHandler = none := by
        cases protection with
        | unprotected _ _ plain _ => exact plain
        | guarded _ _ _ _ _ _ plain _ => exact plain
      have sourceFrame : s.stack = ⟨saved.frame, 0, none, none⟩ :: rest := by
        rw [sourceStack]
        cases saved
        simp_all only
      obtain ⟨left, right⟩ := return_to_caller runtime source program s t sourceAt targetAt
        sourceRead targetRead sourceFrame targetStack targetMode
      exact ⟨_, _, left, ObservedSteps.pair_step left right rfl, right,
        return_preserves_agreement s t value agreement sourceFrame targetStack targetMode⟩

/-- The source handler entry selected by the corresponding production opcode. -/
def handlerEnterInstruction (isCatch : Bool) (slot target : Nat) : FullBeam.Instr :=
  if isCatch then .catchEnter slot target else .tryEnter slot target

/-- A handler entry pushes its handler and goes to the next instruction. -/
theorem handler_enter_result {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {s : State World} {isCatch : Bool} {slot target : Nat}
    (sourceAt : source.fetch s.frame.point = some (.reference (handlerEnterInstruction isCatch slot target))) :
    LiftGuard.sourceStep runtime source s = .next []
      { s.advance with frame := { s.advance.frame with
        handlers := ⟨slot, target, if isCatch then .catchHandler else .tryHandler⟩ :: s.frame.handlers } } := by
  rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
  cases isCatch <;> rfl

/-- The source handler end selected by the corresponding production opcode. -/
def handlerEndInstruction (isCatch : Bool) (slot : Nat) : FullBeam.Instr :=
  if isCatch then .catchEnd slot else .tryEnd slot

private theorem normal_handler_end_result {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {s after : State World} {trace : Trace} {isCatch : Bool} {slot : Nat}
    (sourceAt : source.fetch s.frame.point = some (.reference (handlerEndInstruction isCatch slot)))
    (uncaught : s.frame.caught = none)
    (run : LiftGuard.sourceStep runtime source s = .next trace after) :
    ∃ handler rest, s.frame.handlers = handler :: rest ∧ trace = [] ∧
      after = { s.advance with frame := { s.advance.frame with handlers := rest } } := by
  rw [LiftGuard.source_fetch_reference runtime source s sourceAt] at run
  let kind : HandlerKind := if isCatch then .catchHandler else .tryHandler
  have exec : FullBeam.exec runtime source.tables s (handlerEndInstruction isCatch slot) =
      (match s.frame.handlers with
      | [] => .stuck
      | handler :: rest =>
        if handler.slot == slot && handler.kind == kind then
          .next [] { s.advance with frame := { s.advance.frame with handlers := rest } }
        else .stuck) := by
    rcases s with ⟨⟨point, regs, handlers, caught⟩, stack, process⟩
    change caught = none at uncaught
    subst caught
    cases isCatch <;> cases handlers <;> rfl
  rw [exec] at run
  cases active : s.frame.handlers with
  | nil => simp [active] at run
  | cons handler rest =>
    simp only [active] at run
    split at run
    · obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic run rfl
      exact ⟨handler, rest, rfl, rfl, rfl⟩
    · cases run

/-- The matched source pop advances the production cursor without an SSA
step. Source success itself identifies the active handler and outer stack. -/
theorem matched_normal_handler_end {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program} {s t afterSource : State World} {trace : Trace}
    (agreement : StatesAgree core program s t) (site : FramePlacement core s.frame t.frame)
    {isCatch : Bool} {ins : beam.BeamInstr} {slot : Nat} {stop skip : Usize} {after : FnLift}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = if isCatch then 63#u16 else 105#u16)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (sourceAt : source.fetch s.frame.point = some (.reference (handlerEndInstruction isCatch slot)))
    (uncaught : s.frame.caught = none)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (step : LiftGuard.sourceStep runtime source s = .next trace afterSource) :
    ObservedSteps core runtime source program s t trace [] afterSource t ∧
      StatesAgree core program afterSource t := by
  obtain ⟨handler, rest, active, rfl, rfl⟩ := normal_handler_end_result sourceAt uncaught step
  have family : ins.opcode = 63#u16 ∨ ins.opcode = 105#u16 := by
    cases isCatch
    · exact .inr opcode
    · exact .inl opcode
  have next := production_normal_handler_end_site site bytecode family dispatch stopAt within
    offset uncaught active
  exact ⟨.ordinary (.next step (.refl _)) (.refl _) rfl, .inl next, agreement.saved, agreement.process⟩

/-- The trace driver can check continuing register steps and caller returns
from decoded sites, their emitted bindings, and the fetched target control. -/
theorem reachable_rank_congr {left right : List U32} {n : Nat}
    (li : n ≤ left.length) (ri : n ≤ right.length)
    (same : ∀ i, BeamcProofs.Ssa.marked left i ↔ BeamcProofs.Ssa.marked right i) :
    LiftNumbering.reachableRank left n = LiftNumbering.reachableRank right n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    have lin : i < left.length := by omega
    have rin : i < right.length := by omega
    have agrees := same i
    simp only [BeamcProofs.Ssa.marked, BeamcProofs.Ssa.slot_of_lt lin, BeamcProofs.Ssa.slot_of_lt rin] at agrees
    rw [LiftNumbering.rank_step _ _ lin, LiftNumbering.rank_step _ _ rin, ih (by omega) (by omega)]
    by_cases empty : left[i] = ssa.verify.NONE
    · have other : right[i] = ssa.verify.NONE := by
        by_contra nonempty
        exact (agrees.mpr nonempty) empty
      simp only [empty, other, ite_true]
    · simp only [ite_eq_right empty, ite_eq_right (agrees.mp empty)]

/-- A data instruction has no remapped exception edge. Its location is the
actual emission prefix plus the reduction header, at the original linked base. -/
theorem FramePlacement.fetch_data_instruction {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {instruction : ssa.SsaInstr} {i : Nat}
    (emitted : site.original.instrs.val[site.prefixRow.instrs.val.length + i]? = some instruction)
    (noEdge : ssa.verify.instr_edge instruction = ok none) :
    ∃ body, program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val instruction
      (CoreToFullSsa.programLink core funIndex) = some body ∧
      program.fetch { t.point with pc := t.point.pc + i } = some body := by
  obtain ⟨visited, _, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, final, header, _, rank, remapped, row, _, _, _, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have inside := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  have finalEq : final = site.row := by
    rw [denseEq, site.rowAt] at row
    exact (Option.some.inj row).symm
  obtain ⟨movedWidth, same⟩ := LiftEdges.remap_instructions remapped.2.2.1
  obtain ⟨updated, movedAt, operation⟩ := same _ _ emitted
  have shape : updated = instruction := by
    rcases operation.1 with ⟨_, equal⟩ | ⟨_, _, edge, _, _⟩
    · exact equal
    · rw [noEdge] at edge
      cases Result.ok_injective edge
  subst updated
  obtain ⟨shift, _, kept, finalWidth⟩ := LiftCfgSim.retained_header_instruction header movedAt
  rw [← instructions, finalEq] at kept finalWidth
  have position : site.prefixRow.instrs.val.length + i + shift = site.offset + i := by
    rw [site.offsetEq, finalWidth, movedWidth]
    omega
  rw [position] at kept
  obtain ⟨entry, _, entryAt, _, _, bodyAt⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed located site.dense.val site.row site.rowAt
  rw [site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  obtain ⟨body, translated, fetched⟩ := bodyAt _ _ kept
  refine ⟨body, translated, ?_⟩
  rw [site.targetPc]
  simpa only [Nat.add_assoc] using fetched

/-- A covered data instruction has an actual successful production
dispatch and an active successor prefix. The operands and register
relation are the live machine facts used by the data simulation. -/
structure DataStepSite (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (program : LiftSsaExt.Program) {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) where
  external : Exports
  funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable
  projected : LiftSsaExt.program core external funIndex = some program
  uniqueFunctionIds : (core.functions.val.map (fun f => f.id.val)).Nodup
  fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val
  ins : beam.BeamInstr
  operation : LiftData.Instruction
  bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins
  opcode : ins.opcode = operation.opcode
  after : FnLift
  dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok 0#usize, after)
  stop : Usize
  stopAt : site.state.bend.val[site.block.val]? = some stop
  within : site.bytecode < stop
  sourceOffset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)
  prelude : List ssa.SsaInstr
  emitted : LiftData.Emission site.lifted.input site.bytecode after operation
  allocatedRow : ssa.SsaBlock
  allocatedActive : emitted.allocated.cur = some site.current
  allocatedAt : emitted.allocated.blocks.val[site.current.val]? = some allocatedRow
  priorBody : allocatedRow.instrs.val = site.prefixRow.instrs.val ++ prelude
  nextPrefix : site.prefixRow.instrs.val ++ prelude ++ operation.emitted <+: site.original.instrs.val
  ready : State World
  readOperands : Steps (LiftSsaExt.step runtime program) t [] ready
  readyPoint : ready.frame.point = { t.frame.point with pc := t.frame.point.pc + prelude.length }
  readyStack : ready.stack = t.stack
  readyProcess : ready.process = { t.process with reds := ready.process.reds }
  sourceArgs : List FullBeam.Src
  sourceWrites : List Nat
  sourceFetch : source.fetch s.frame.point = some (operation.source sourceArgs sourceWrites)
  args : List FullVal
  values : List FullVal
  computed : LiftData.Values operation args values
  readSource : sourceArgs.mapM (FullBeam.Src.read s.frame.regs) = some args
  readTarget : (operation.inputs.map (CoreToFullSsa.operand site.entry.params.val)).mapM
    (FullSsa.Operand.read ready.frame.regs) = some args
  inputStable : operation.readSlotStable site.entry.params.val
  sourceRegs : RegFile
  putSource : s.frame.regs.writeMany sourceWrites values = some sourceRegs
  sized : LiftFrame.RegistersSized after
  registers : LiftFrame.RegistersAgree after site.entry.params.val sourceRegs
    (operation.targetRegisters site.entry.params.val ready.frame.regs values)
  handlers : FrameHandlersAgree site.context after (s.advance.withRegs sourceRegs).frame
    ((ready.atPc (ready.frame.point.pc + operation.emitted.length)).withRegs
      (operation.targetRegisters site.entry.params.val ready.frame.regs values)).frame

theorem DataStepSite.simulate {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program} {s t s' : State World} {trace : Trace}
    {site : FramePlacement core s.frame t.frame}
    (data : DataStepSite runtime source program site) (agreement : StatesAgree core program s t)
    (step : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ t', ObservedSteps core runtime source program s t trace [] s' t' ∧
      LocalSpan source (LiftSsaExt.step runtime program) s s' t [] t' ∧ StatesAgree core program s' t' := by
  obtain ⟨nextRow, active, nextAt, nextBody⟩ := data.emitted.row data.allocatedActive data.allocatedAt
  rw [data.priorBody] at nextBody
  let targetFinish := (data.ready.atPc (data.ready.frame.point.pc + data.operation.emitted.length)).withRegs
    (data.operation.targetRegisters site.entry.params.val data.ready.frame.regs data.values)
  have fetched (i : Nat) (body : LiftSsaExt.Block) (atBody : (data.operation.blocks site.entry.params.val)[i]? =
      some body) : program.fetch ⟨data.ready.currentModule, data.ready.frame.point.pc + i⟩ = some body := by
    have inside := (List.getElem?_eq_some_iff.mp atBody).1
    rw [data.operation.blocks_length] at inside
    let emitted := data.operation.emitted[i]
    have emittedAt : data.operation.emitted[i]? = some emitted := List.getElem?_eq_getElem inside
    obtain ⟨suffix, complete⟩ := data.nextPrefix
    have inOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length + (data.prelude.length + i)]? =
        some emitted := by
      let before := site.prefixRow.instrs.val ++ data.prelude
      have address : site.prefixRow.instrs.val.length + (data.prelude.length + i) = before.length + i := by
        simp [before, Nat.add_assoc]
      have bounded : before.length + i < (before ++ data.operation.emitted).length := by
        simp only [List.length_append]
        omega
      rw [← complete, address]
      change ((before ++ data.operation.emitted) ++ suffix)[before.length + i]? = _
      rw [List.getElem?_append_left bounded, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact emittedAt
    obtain ⟨actual, lowered, atCode⟩ := site.fetch_data_instruction data.projected (LiftSsaExt.module_function_at_of_callee data.uniqueFunctionIds site.linked) data.fits
      inOriginal (data.operation.emitted_no_edge emittedAt)
    have aligned := Option.some.inj ((data.operation.lowered_block emittedAt lowered).symm.trans atBody)
    rw [← aligned]
    have point : (⟨data.ready.currentModule, data.ready.frame.point.pc + i⟩ : Point) =
        { t.frame.point with pc := t.frame.point.pc + (data.prelude.length + i) } := by
      simp [State.currentModule, data.readyPoint, Nat.add_assoc]
    rwa [point]
  have sourceStep := data.computed.source_step (runtime := runtime) data.sourceFetch data.readSource data.putSource
  have targetSteps := data.readOperands.append (data.computed.target_steps fetched data.readTarget
    data.inputStable (data.computed.target_write site.entry.params.val data.ready.frame.regs))
  rw [sourceStep] at step
  cases step
  refine ⟨targetFinish, .ordinary (.next sourceStep (.refl _)) targetSteps rfl,
    .of_silent targetSteps ⟨⟨_, data.sourceFetch⟩, rfl⟩, ?_⟩
  have nextSite : FrameSite core (s.advance.withRegs data.sourceRegs).frame targetFinish.frame := by
    obtain ⟨next, inc, emission⟩ := site.lifted.emitsIn_successor site.emission site.active data.stopAt
      data.within data.dispatch
    refine ⟨{ site with
      bytecode := next
      state := data.after
      offset := site.offset + (data.prelude.length + data.operation.emitted.length)
      prefixRow := nextRow
      sourcePc := ?_
      sourceMod := site.sourceMod
      emission := emission
      active := active
      prefixAt := nextAt
      instructionPrefix := by rw [nextBody]; exact data.nextPrefix
      offsetEq := ?_
      targetPc := ?_
      registers := data.registers
      registerWidth := data.sized
      handlers := data.handlers }⟩
    · rw [inc]
      exact data.sourceOffset
    · rw [site.offsetEq, nextBody]
      simp only [List.length_append]
      omega
    · simp [targetFinish, State.atPc, State.withRegs, data.readyPoint, site.targetPc, Nat.add_assoc]
  refine ⟨.inl nextSite, ?_, ?_⟩
  · change List.Forall₂ _ s.stack data.ready.stack
    rw [data.readyStack]
    exact agreement.saved
  · change { s.process with reds := 0 } = { data.ready.process with reds := 0 }
    rw [data.readyProcess]
    exact agreement.process

private theorem matched_select_path {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    {instruction : LiftGuard.SourceSelect} {value : FullVal} {cases : List (FullVal × Nat)}
    {finish : Frame} {width : Option Nat}
    (atSource : source.fetch s.frame.point = some (.select instruction))
    (subject : instruction.operand.read s.frame.regs = some value)
    (keys : instruction.readCases s.frame.regs = some cases)
    (selected : ∃ events after, LiftBranchTrace.Prefix runtime program t after events ∧ after.frame = finish ∧
      EmissionSpan (LiftSsaExt.step runtime program) t events after ∧
      SpanWidth width (LiftSsaExt.step runtime program) t events after)
    (destination :
      let frame := (s.atPc (LiftSsaExt.selectDestination instruction.kind value cases instruction.fallback)).frame
      FrameSite core frame finish ∨ PendingBlockLabel core frame finish)
    (agreement : StatesAgree core program s t) :
    ∃ left right s' t', LiftGuard.sourceStep runtime source s = .next left s' ∧
      ObservedSteps core runtime source program s t left right s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t right t' ∧
      StatesAgree core program s' t' ∧ SpanWidth width (LiftSsaExt.step runtime program) t right t' := by
  obtain ⟨left, s', ran, silent, sourceFrame, sourceStack, sourceProcess⟩ :=
    advance_jump runtime s (LiftSsaExt.selectDestination instruction.kind value cases instruction.fallback)
  obtain ⟨right, t', path, targetFrame, span, count⟩ := selected
  have beam : LiftGuard.sourceStep runtime source s = .next left s' := by
    rw [LiftGuard.source_fetch_select runtime source s atSource]
    simpa only [LiftGuard.SourceSelect.step, subject, keys] using ran
  refine ⟨left, right, s', t', beam, .ordinary ?_ path.steps (silent.trans path.silent.symm), span, ?_, count⟩
  · simpa only [List.append_nil] using Steps.next beam (.refl _)
  · refine ⟨?_, ?_, ?_⟩
    · rw [sourceFrame, targetFrame]
      exact destination.elim .inl (fun label => .inr (.inr (.inl label)))
    · rw [sourceStack, path.stack]
      exact agreement.saved
    · rw [sourceProcess, path.process]
      exact agreement.process

/-- Both production SELECT forms resume at the frame bound by the selected
edge. A fallback chain can take several target steps for one BEAM step. -/
theorem matched_select_to_entry {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    {instruction : LiftGuard.SourceSelect} {value : FullVal} {cases : List (FullVal × Nat)}
    {finish : Frame}
    (atSource : source.fetch s.frame.point = some (.select instruction))
    (subject : instruction.operand.read s.frame.regs = some value)
    (keys : instruction.readCases s.frame.regs = some cases)
    (selected : LiftBranchTrace.SelectTarget runtime program instruction.kind value cases instruction.fallback t finish)
    (destination :
      let frame := (s.atPc (LiftSsaExt.selectDestination instruction.kind value cases instruction.fallback)).frame
      FrameSite core frame finish ∨ PendingBlockLabel core frame finish)
    (agreement : StatesAgree core program s t) :
    ∃ left right s' t', LiftGuard.sourceStep runtime source s = .next left s' ∧
      ObservedSteps core runtime source program s t left right s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t right t' ∧
      StatesAgree core program s' t' := by
  obtain ⟨events, after, path, frame, span⟩ := selected.run
  obtain ⟨left, right, s', t', ran, observed, steps, agrees, _⟩ := matched_select_path
    (width := none) atSource subject keys ⟨events, after, path, frame, span, trivial⟩ destination agreement
  exact ⟨left, right, s', t', ran, observed, steps, agrees⟩

theorem matched_select {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    {instruction : LiftGuard.SourceSelect} {value : FullVal} {cases : List (FullVal × Nat)}
    {finish : Frame}
    (atSource : source.fetch s.frame.point = some (.select instruction))
    (subject : instruction.operand.read s.frame.regs = some value)
    (keys : instruction.readCases s.frame.regs = some cases)
    (selected : LiftBranchTrace.SelectTarget runtime program instruction.kind value cases instruction.fallback t finish)
    (destination : FrameSite core
      (s.atPc (LiftSsaExt.selectDestination instruction.kind value cases instruction.fallback)).frame finish)
    (agreement : StatesAgree core program s t) :
    ∃ left right s' t', LiftGuard.sourceStep runtime source s = .next left s' ∧
      ObservedSteps core runtime source program s t left right s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t right t' ∧
      StatesAgree core program s' t' :=
  matched_select_to_entry atSource subject keys selected (.inl destination) agreement

/-- **`APPLY-CALLEE-AGREE` (named row, V5's link contract)**: where an external call the lifter
lowers to `apply` (`Callee::Apply`) goes when the source's call continues, as
`LiftB0FunCalls.ClosureCallee` for closures. The source's `callExt m f` and the target's
`callApply` of the atoms `m`, `f` resolve the same key through `invokeExport`
(`LiftIndirect.Resolution.invokeExport_apply`); only the target emits `evApply`, which the
observation erases (`eraseInternalEvents`). Both sides enter code (the two resolutions of the
`apply` callee and the callee entry), or both export tables classify the name as a builtin that
returns, or both unwrap `erlang:apply/2,3` into one of those. -/
inductive ApplyCallee (runtime : Runtime World) (core : ssa.SsaProgram)
    [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (source : LiftGuard.SourceProgram)
    (program : LiftSsaExt.Program) (s ready : State World) (m f : Nat) (values : List FullVal) : Prop
  | enters {entry targetEntry : Point} {passed : List FullVal} :
      LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values
        (.apply (.atom m) (.atom f)) (.enter entry passed) →
      LiftIndirect.Resolution runtime program.tables.exports program.tables.funs values
        (.apply (.atom m) (.atom f)) (.enter targetEntry passed) →
      CalleeEntry core program ⟨entry, fun i => passed[i]?, [], none⟩
        ⟨targetEntry, fun i => passed[i]?, [], none⟩ →
      ApplyCallee runtime core source program s ready m f values
  | builtin {value : FullVal} {world : World} {bifTrace : Trace} :
      source.tables.exports m f values.length = .builtin →
      program.tables.exports m f values.length = .builtin →
      runtime.isApply m f values.length = false →
      s.currentModule = ready.currentModule →
      runtime.bifCall s.process s.currentModule m f values = (.returned value, world, bifTrace) →
      ApplyCallee runtime core source program s ready m f values
  | unwrapEnters {entry targetEntry : Point} {passed : List FullVal} {cost : Nat} {evs : Trace} :
      LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values
        (.apply (.atom m) (.atom f)) (.unwrapped cost evs (.enter entry passed)) →
      LiftIndirect.Resolution runtime program.tables.exports program.tables.funs values
        (.apply (.atom m) (.atom f)) (.unwrapped cost evs (.enter targetEntry passed)) →
      CalleeEntry core program ⟨entry, fun i => passed[i]?, [], none⟩
        ⟨targetEntry, fun i => passed[i]?, [], none⟩ →
      ApplyCallee runtime core source program s ready m f values
  | unwrapBuiltin {m' f' cost : Nat} {xs : List FullVal} {evs : Trace} {value : FullVal} {world : World}
      {bifTrace : Trace} :
      LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values
        (.apply (.atom m) (.atom f)) (.unwrapped cost evs (.builtin m' f' xs)) →
      LiftIndirect.Resolution runtime program.tables.exports program.tables.funs values
        (.apply (.atom m) (.atom f)) (.unwrapped cost evs (.builtin m' f' xs)) →
      s.currentModule = ready.currentModule →
      runtime.bifCall s.process s.currentModule m' f' xs = (.returned value, world, bifTrace) →
      ApplyCallee runtime core source program s ready m f values

/-- The continuation of an `apply` call: a tail call, or a kept call whose saved frames agree. -/
inductive ApplyContinuation (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    (program : LiftSsaExt.Program) (s ready : State World) : CallMode → CallMode → Prop
  | tail : ApplyContinuation core program s ready .tail .tail
  | resume (dst : Nat) : SavedFramesAgree core program ⟨s.advance.frame, 0, none, none⟩
      ⟨ready.advance.frame, dst, none, none⟩ → ApplyContinuation core program s ready (.keep 0) (.keep dst)

/-- The facts of a target state `ready` reached from `t` by a silent prefix that the matched
`apply` call reads instead of `StatesAgree core program s ready`. -/
structure ReadyAgree (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    (program : LiftSsaExt.Program) (s ready : State World) : Prop where
  saved : List.Forall₂ (SavedFramesAgree core program) s.stack ready.stack
  process : { s.process with reds := 0 } = { ready.process with reds := 0 }
  clear : ready.frame.handlers = []

theorem ReadyAgree.world {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {program : LiftSsaExt.Program} {s ready : State World} (agrees : ReadyAgree core program s ready) :
    ready.process.world = s.process.world :=
  (congrArg Process.world agrees.process).symm

private theorem erase_evApply (m f : Nat) (values : List FullVal) :
    eraseInternalEvents [.evApply m f values] = [] := rfl

/-- The source step of an external call: charge, then the export (no `evApply`). -/
theorem ext_call_source {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s : State World}
    {m f : Nat} {args : List FullBeam.Src} {values : List FullVal} {mode : CallMode}
    (fetched : source.fetch s.frame.point = some (.reference (.callExt m f args mode)))
    (read : args.mapM (FullBeam.Src.read s.frame.regs) = some values) :
    LiftGuard.sourceStep runtime source s =
      ((invokeExport runtime source.tables.exports source.tables.funs (s.charge runtime 1).2 m f values
        mode).prepend []).prepend (s.charge runtime 1).1 := by
  rw [LiftGuard.source_fetch_reference runtime source s fetched]
  simp [FullBeam.exec, read, callExt, TracedStep.prepend]
  cases invokeExport runtime source.tables.exports source.tables.funs (s.charge runtime 1).2 m f values mode <;> rfl

/-- The target step of a `callApply` row on the atoms `m`, `f`, kept or tail: charge, `evApply`,
then the export (`ExportCallSite.applied`). -/
theorem ext_apply_target_keep {runtime : Runtime World} {program : LiftSsaExt.Program} {ready : State World}
    {m f dst : Nat} {modOp funOp : FullSsa.Operand} {operands : List FullSsa.Operand} {values : List FullVal}
    (targetAt : program.fetch ready.frame.point =
      some (.reference (.control (.callApply modOp funOp operands (.keep dst)))))
    (targetArgs : operands.mapM (FullSsa.Operand.read ready.frame.regs) = some values)
    (mRead : modOp.read ready.frame.regs = some (.atom m)) (fRead : funOp.read ready.frame.regs = some (.atom f)) :
    LiftSsaExt.step runtime program ready =
      (((invokeExport runtime program.tables.exports program.tables.funs (ready.charge runtime 1).2 m f values
        (.keep dst)).prepend [.evApply m f values]).prepend (ready.charge runtime 1).1) :=
  LiftSsaExt.ExportCallSite.step_keep runtime program (.applied modOp funOp operands mRead fRead targetArgs) targetAt

theorem ext_apply_target_tail {runtime : Runtime World} {program : LiftSsaExt.Program} {ready : State World}
    {m f : Nat} {modOp funOp : FullSsa.Operand} {operands : List FullSsa.Operand} {values : List FullVal}
    (targetAt : program.fetch ready.frame.point =
      some (.reference (.control (.callApply modOp funOp operands .tail))))
    (targetArgs : operands.mapM (FullSsa.Operand.read ready.frame.regs) = some values)
    (mRead : modOp.read ready.frame.regs = some (.atom m)) (fRead : funOp.read ready.frame.regs = some (.atom f)) :
    LiftSsaExt.step runtime program ready = program.finishTailCall ready
      (LiftSsaExt.builtinReturns runtime program.tables.exports (ready.charge runtime 1).2 m f values)
      (((invokeExport runtime program.tables.exports program.tables.funs (ready.charge runtime 1).2 m f values
        .tail).prepend [.evApply m f values]).prepend (ready.charge runtime 1).1) :=
  LiftSsaExt.TailExportSite.step runtime program (.applied modOp funOp operands mRead fRead targetArgs) targetAt

/-- **An external call lowered to `apply` entering linked code on both sides**, directly or after
unwrapping `erlang:apply/2,3`: from `s` and the `callApply` state `ready`, the paired steps reach
agreeing states after the callee's entry prefix. -/
theorem ext_apply_entry {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s ready s' : State World}
    {m f : Nat} {args : List FullBeam.Src} {modOp funOp : FullSsa.Operand} {operands : List FullSsa.Operand}
    {values passed : List FullVal} {sourceMode targetMode : CallMode} {entry targetEntry : Point}
    {cost : Nat} {evs : Trace} {unwrap : Bool} {trace : Trace}
    (sourceAt : source.fetch s.frame.point = some (.reference (.callExt m f args sourceMode)))
    (targetAt : program.fetch ready.frame.point =
      some (.reference (.control (.callApply modOp funOp operands targetMode))))
    (sourceArgs : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (targetArgs : operands.mapM (FullSsa.Operand.read ready.frame.regs) = some values)
    (mRead : modOp.read ready.frame.regs = some (.atom m)) (fRead : funOp.read ready.frame.regs = some (.atom f))
    (beamLookup : LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values
      (.apply (.atom m) (.atom f))
      (if unwrap then .unwrapped cost evs (.enter entry passed) else .enter entry passed))
    (ssaLookup : LiftIndirect.Resolution runtime program.tables.exports program.tables.funs values
      (.apply (.atom m) (.atom f))
      (if unwrap then .unwrapped cost evs (.enter targetEntry passed) else .enter targetEntry passed))
    (agrees : ReadyAgree core program s ready)
    (continuation : ApplyContinuation core program s ready sourceMode targetMode)
    (linked : CalleeEntry core program ⟨entry, fun i => passed[i]?, [], none⟩
      ⟨targetEntry, fun i => passed[i]?, [], none⟩)
    (step : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ raw final, ObservedSteps core runtime source program s ready trace raw s' final ∧
      EmissionSpan (LiftSsaExt.step runtime program) ready raw final ∧ StatesAgree core program s' final := by
  -- the charged states the two outcomes enter from
  let sc := if unwrap then ((s.charge runtime 1).2.charge runtime cost) else ([], (s.charge runtime 1).2)
  let tc := if unwrap then ((ready.charge runtime 1).2.charge runtime cost) else ([], (ready.charge runtime 1).2)
  let extra : Trace := if unwrap then evs else []
  let next := afterCall sc.2 entry passed sourceMode
  let compiled := afterCall tc.2 targetEntry passed targetMode
  let left := (s.charge runtime 1).1 ++ (sc.1 ++ extra)
  let right := (ready.charge runtime 1).1 ++ ([.evApply m f values] ++ (tc.1 ++ extra))
  have enterOf : ∀ (st : State World) (point : Point) (mode : CallMode) (pre : Trace),
      (enterCall st point passed mode).prepend pre = .next pre (afterCall st point passed mode) := by
    intro st point mode pre
    cases mode <;> simp [TracedStep.prepend, enterCall, afterCall] <;> rfl
  have beam : LiftGuard.sourceStep runtime source s = .next left next := by
    rw [ext_call_source sourceAt sourceArgs, beamLookup.invokeExport_apply]
    cases unwrap with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, LiftIndirect.Outcome.exec] at *
      rw [enterOf]
      simp [TracedStep.prepend, left, sc, extra, next]
    | true =>
      simp only [↓reduceIte, LiftIndirect.Outcome.exec] at *
      rw [enterOf]
      simp [TracedStep.prepend, left, sc, extra, next]
  have raw : ((invokeExport runtime program.tables.exports program.tables.funs (ready.charge runtime 1).2 m f values
      targetMode).prepend [.evApply m f values]).prepend (ready.charge runtime 1).1 = .next right compiled := by
    rw [ssaLookup.invokeExport_apply]
    cases unwrap with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, LiftIndirect.Outcome.exec] at *
      rw [enterOf]
      simp [TracedStep.prepend, right, tc, extra, compiled]
    | true =>
      simp only [↓reduceIte, LiftIndirect.Outcome.exec] at *
      rw [enterOf]
      simp [TracedStep.prepend, right, tc, extra, compiled]
  have ssa : LiftSsaExt.step runtime program ready = .next right compiled := by
    cases continuation with
    | tail =>
      rw [ext_apply_target_tail targetAt targetArgs mRead fRead, raw]
      exact LiftSsaExt.Program.finishTailCall_keeps_stack program ready compiled _ _ (by
        cases unwrap <;> rfl)
    | resume dst _ => rw [ext_apply_target_keep targetAt targetArgs mRead fRead, raw]
  have saved : List.Forall₂ (SavedFramesAgree core program) next.stack compiled.stack := by
    cases continuation with
    | tail => cases unwrap <;> exact agrees.saved
    | resume dst saved => cases unwrap <;> exact .cons saved agrees.saved
  have process : { next.process with reds := 0 } = { compiled.process with reds := 0 } := by
    cases unwrap <;> exact agrees.process
  have observed : ObservedSteps core runtime source program s ready left right next compiled :=
    ObservedSteps.pair_step beam ssa (by
      cases unwrap <;>
        simp only [left, right, sc, tc, extra, Bool.false_eq_true, ↓reduceIte, eraseInternalEvents_append,
          charge_events, charge_events_cost, erase_evApply, List.nil_append, List.append_nil] <;> rfl)
  obtain ⟨raw', final, observedFinal, span, agreesFinal, _⟩ :=
    finish_callee_entry (width := none) observed (.single ssa) True.intro linked saved process
  obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic step beam
  exact ⟨raw', final, observedFinal, span, agreesFinal⟩

/-- A key that is not `erlang:apply/2,3` and that the export table classifies as a builtin runs the
builtin outcome. -/
theorem invokeExport_builtin {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {m f : Nat} {values : List FullVal} (notApply : runtime.isApply m f values.length = false)
    (builtin : exports m f values.length = .builtin) (st : State World) (mode : CallMode) :
    invokeExport runtime exports funs st m f values mode =
      (LiftIndirect.Outcome.builtin m f values).exec runtime st mode := by
  simp only [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, builtin, LiftIndirect.Outcome.exec]
  rfl

/-- The outcome of an `apply` call to a builtin, directly or after unwrapping `erlang:apply/2,3`. -/
def builtinOutcome (unwrap : Bool) (cost : Nat) (evs : Trace) (m f : Nat) (xs : List FullVal) :
    LiftIndirect.Outcome :=
  if unwrap then .unwrapped cost evs (.builtin m f xs) else .builtin m f xs

/-- **An external call lowered to `apply` calling a returning builtin on both sides** (kept call),
directly or after unwrapping `erlang:apply/2,3`. -/
theorem ext_apply_builtin_keep {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s ready s' : State World}
    {m f dst : Nat} {args : List FullBeam.Src} {modOp funOp : FullSsa.Operand} {operands : List FullSsa.Operand}
    {values : List FullVal} {trace : Trace} {unwrap : Bool} {m' f' cost : Nat} {xs : List FullVal} {evs : Trace}
    {value : FullVal} {world : World} {bifTrace : Trace}
    (sourceAt : source.fetch s.frame.point = some (.reference (.callExt m f args (.keep 0))))
    (targetAt : program.fetch ready.frame.point =
      some (.reference (.control (.callApply modOp funOp operands (.keep dst)))))
    (sourceArgs : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (targetArgs : operands.mapM (FullSsa.Operand.read ready.frame.regs) = some values)
    (mRead : modOp.read ready.frame.regs = some (.atom m)) (fRead : funOp.read ready.frame.regs = some (.atom f))
    (beamCall : ∀ (st : State World) (mode : CallMode),
      invokeExport runtime source.tables.exports source.tables.funs st m f values mode =
        (builtinOutcome unwrap cost evs m' f' xs).exec runtime st mode)
    (ssaCall : ∀ (st : State World) (mode : CallMode),
      invokeExport runtime program.tables.exports program.tables.funs st m f values mode =
        (builtinOutcome unwrap cost evs m' f' xs).exec runtime st mode)
    (agrees : ReadyAgree core program s ready)
    (sameModule : s.currentModule = ready.currentModule)
    (invoked : runtime.bifCall s.process s.currentModule m' f' xs = (.returned value, world, bifTrace))
    (saved : SavedFramesAgree core program ⟨s.advance.frame, 0, none, none⟩
      ⟨ready.advance.frame, dst, none, none⟩)
    (step : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ raw final, ObservedSteps core runtime source program s ready trace raw s' final ∧
      EmissionSpan (LiftSsaExt.step runtime program) ready raw final ∧ StatesAgree core program s' final := by
  let sc := if unwrap then (s.charge runtime 1).2.charge runtime cost else ([], (s.charge runtime 1).2)
  let tc := if unwrap then (ready.charge runtime 1).2.charge runtime cost else ([], (ready.charge runtime 1).2)
  let extra : Trace := if unwrap then evs else []
  have srcCall : ∀ st : State World, { st.process with reds := 0 } = { s.process with reds := 0 } →
      st.currentModule = s.currentModule →
      runtime.callBif st.process st.currentModule m' f' xs = (.returned value, { st.process with world }, bifTrace) :=
    fun st hw hm => Runtime.callBif_of_bifStep (by rw [Runtime.bifCall_reds hw, hm]; exact invoked)
  have tgtCall : ∀ st : State World, { st.process with reds := 0 } = { ready.process with reds := 0 } →
      st.currentModule = ready.currentModule →
      runtime.callBif st.process st.currentModule m' f' xs = (.returned value, { st.process with world }, bifTrace) :=
    fun st hw hm => Runtime.callBif_of_bifStep (by
      rw [Runtime.bifCall_reds hw, hm, ← Runtime.bifCall_reds agrees.process, ← sameModule]; exact invoked)
  let sourceNext : State World :=
    { s.advance.withRegs (s.frame.regs.write 0 value) with process := { sc.2.process with world } }
  let targetNext : State World :=
    { ready.advance.withRegs (ready.frame.regs.write dst value) with process := { tc.2.process with world } }
  let left := (s.charge runtime 1).1 ++ (sc.1 ++ (extra ++ bifTrace))
  let right := (ready.charge runtime 1).1 ++ ([.evApply m f values] ++ (tc.1 ++ (extra ++ bifTrace)))
  have beam : LiftGuard.sourceStep runtime source s = .next left sourceNext := by
    rw [ext_call_source sourceAt sourceArgs, beamCall]
    cases unwrap with
    | false =>
      simp only [builtinOutcome, Bool.false_eq_true, ↓reduceIte, LiftIndirect.Outcome.exec]
      rw [srcCall (s.charge runtime 1).2 rfl rfl]
      simp [TracedStep.prepend, returnCall, left, sourceNext, sc, extra]
      rfl
    | true =>
      simp only [builtinOutcome, ↓reduceIte, LiftIndirect.Outcome.exec]
      rw [srcCall ((s.charge runtime 1).2.charge runtime cost).2 rfl rfl]
      simp [TracedStep.prepend, returnCall, left, sourceNext, sc, extra]
      rfl
  have ssa : LiftSsaExt.step runtime program ready = .next right targetNext := by
    rw [ext_apply_target_keep targetAt targetArgs mRead fRead, ssaCall]
    cases unwrap with
    | false =>
      simp only [builtinOutcome, Bool.false_eq_true, ↓reduceIte, LiftIndirect.Outcome.exec]
      rw [tgtCall (ready.charge runtime 1).2 rfl rfl]
      simp [TracedStep.prepend, returnCall, right, targetNext, tc, extra]
      rfl
    | true =>
      simp only [builtinOutcome, ↓reduceIte, LiftIndirect.Outcome.exec]
      rw [tgtCall ((ready.charge runtime 1).2.charge runtime cost).2 rfl rfl]
      simp [TracedStep.prepend, returnCall, right, targetNext, tc, extra]
      rfl
  obtain ⟨dst', _, _, getD, frames, _⟩ := saved
  have dstEq : dst' = dst := by simpa using getD.symm
  subst dstEq
  have clearAdvance : (⟨ready.advance.frame, dst', none, none⟩ : Continuation).frame.handlers = [] := agrees.clear
  have resume := frames value
  rw [LiftSsaExt.Program.returnCaller_clear program _ clearAdvance] at resume
  obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic step beam
  refine ⟨right, targetNext, ObservedSteps.pair_step beam ssa ?_, .single ssa,
    ⟨.inl resume, agrees.saved, ?_⟩⟩
  · cases unwrap <;>
      simp only [left, right, sc, tc, extra, Bool.false_eq_true, ↓reduceIte, eraseInternalEvents_append,
        charge_events, charge_events_cost, erase_evApply, List.nil_append, List.append_nil] <;> rfl
  · cases unwrap <;> exact congrArg (fun (p : Process World) => { p with world }) agrees.process

/-- **An external tail call lowered to `apply` calling a returning builtin on both sides**: both pop
and resume their paired callers. -/
theorem ext_apply_builtin_tail {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s ready s' : State World}
    {m f : Nat} {args : List FullBeam.Src} {modOp funOp : FullSsa.Operand} {operands : List FullSsa.Operand}
    {values : List FullVal} {trace : Trace} {unwrap : Bool} {m' f' cost : Nat} {xs : List FullVal} {evs : Trace}
    {value : FullVal} {world : World} {bifTrace : Trace}
    (sourceAt : source.fetch s.frame.point = some (.reference (.callExt m f args .tail)))
    (targetAt : program.fetch ready.frame.point =
      some (.reference (.control (.callApply modOp funOp operands .tail))))
    (sourceArgs : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (targetArgs : operands.mapM (FullSsa.Operand.read ready.frame.regs) = some values)
    (mRead : modOp.read ready.frame.regs = some (.atom m)) (fRead : funOp.read ready.frame.regs = some (.atom f))
    (beamCall : ∀ (st : State World) (mode : CallMode),
      invokeExport runtime source.tables.exports source.tables.funs st m f values mode =
        (builtinOutcome unwrap cost evs m' f' xs).exec runtime st mode)
    (ssaCall : ∀ (st : State World) (mode : CallMode),
      invokeExport runtime program.tables.exports program.tables.funs st m f values mode =
        (builtinOutcome unwrap cost evs m' f' xs).exec runtime st mode)
    (loud : LiftSsaExt.builtinReturns runtime program.tables.exports (ready.charge runtime 1).2 m f values = true)
    (agrees : ReadyAgree core program s ready)
    (sameModule : s.currentModule = ready.currentModule)
    (invoked : runtime.bifCall s.process s.currentModule m' f' xs = (.returned value, world, bifTrace))
    (step : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ raw final, ObservedSteps core runtime source program s ready trace raw s' final ∧
      EmissionSpan (LiftSsaExt.step runtime program) ready raw final ∧ StatesAgree core program s' final := by
  let sc := if unwrap then (s.charge runtime 1).2.charge runtime cost else ([], (s.charge runtime 1).2)
  let tc := if unwrap then (ready.charge runtime 1).2.charge runtime cost else ([], (ready.charge runtime 1).2)
  let extra : Trace := if unwrap then evs else []
  have srcCall : ∀ st : State World, { st.process with reds := 0 } = { s.process with reds := 0 } →
      st.currentModule = s.currentModule →
      runtime.callBif st.process st.currentModule m' f' xs = (.returned value, { st.process with world }, bifTrace) :=
    fun st hw hm => Runtime.callBif_of_bifStep (by rw [Runtime.bifCall_reds hw, hm]; exact invoked)
  have tgtCall : ∀ st : State World, { st.process with reds := 0 } = { ready.process with reds := 0 } →
      st.currentModule = ready.currentModule →
      runtime.callBif st.process st.currentModule m' f' xs = (.returned value, { st.process with world }, bifTrace) :=
    fun st hw hm => Runtime.callBif_of_bifStep (by
      rw [Runtime.bifCall_reds hw, hm, ← Runtime.bifCall_reds agrees.process, ← sameModule]; exact invoked)
  let left := (s.charge runtime 1).1 ++ (sc.1 ++ (extra ++ bifTrace))
  let right := (ready.charge runtime 1).1 ++ ([.evApply m f values] ++ (tc.1 ++ (extra ++ bifTrace)))
  have beam : LiftGuard.sourceStep runtime source s =
      (returnValue ({ s with process := { sc.2.process with world } } : State World) value).prepend left := by
    rw [ext_call_source sourceAt sourceArgs, beamCall]
    cases unwrap with
    | false =>
      simp only [builtinOutcome, Bool.false_eq_true, ↓reduceIte, LiftIndirect.Outcome.exec]
      rw [srcCall (s.charge runtime 1).2 rfl rfl]
      simp only [LiftIndirect.prepend_twice, left, sc, extra]
      rfl
    | true =>
      simp only [builtinOutcome, ↓reduceIte, LiftIndirect.Outcome.exec]
      rw [srcCall ((s.charge runtime 1).2.charge runtime cost).2 rfl rfl]
      simp only [LiftIndirect.prepend_twice, left, sc, extra]
      rfl
  have raw : ((invokeExport runtime program.tables.exports program.tables.funs (ready.charge runtime 1).2 m f values
      .tail).prepend [.evApply m f values]).prepend (ready.charge runtime 1).1 =
      (returnValue ({ ready with process := { tc.2.process with world } } : State World) value).prepend right := by
    rw [ssaCall]
    cases unwrap with
    | false =>
      simp only [builtinOutcome, Bool.false_eq_true, ↓reduceIte, LiftIndirect.Outcome.exec]
      rw [tgtCall (ready.charge runtime 1).2 rfl rfl]
      simp only [LiftIndirect.prepend_twice, right, tc, extra]
      rfl
    | true =>
      simp only [builtinOutcome, ↓reduceIte, LiftIndirect.Outcome.exec]
      rw [tgtCall ((ready.charge runtime 1).2.charge runtime cost).2 rfl rfl]
      simp only [LiftIndirect.prepend_twice, right, tc, extra]
      rfl
  cases stack : s.stack with
  | nil =>
    have exited : returnValue ({ s with process := { sc.2.process with world } } : State World) value =
        .done [.evReturn value] (.returned value) := by
      simp [returnValue, returnValues, stack]
    rw [beam, exited] at step
    cases step
  | cons caller rest =>
    cases targetStack : ready.stack with
    | nil =>
      have impossible := agrees.saved
      rw [stack, targetStack] at impossible
      cases impossible
    | cons targetCaller tail =>
      have saved := agrees.saved
      rw [stack, targetStack] at saved
      obtain ⟨relation, remaining⟩ := List.forall₂_cons.mp saved
      obtain ⟨dst, sourceDst, sourceWorker, targetDst, resume, _⟩ := relation
      let arrived : State World :=
        ⟨{ caller.frame with regs := caller.frame.regs.write 0 value }, rest, { sc.2.process with world }⟩
      have didReturn : returnValue ({ s with process := { sc.2.process with world } } : State World) value =
          .next [] arrived := by
        simp [returnValue, returnValues, stack, sourceDst, sourceWorker, RegFile.writeMany, arrived]
      rw [didReturn] at beam
      simp only [TracedStep.prepend, List.append_nil] at beam
      obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic step beam
      let landed : State World :=
        ⟨{ (program.returnCaller targetCaller).frame with
            regs := (program.returnCaller targetCaller).frame.regs.write dst value }, tail,
          { tc.2.process with world }⟩
      have targetReturn : returnValue ({ ready with process := { tc.2.process with world } } : State World) value =
          .next [] ⟨{ targetCaller.frame with regs := targetCaller.frame.regs.write dst value }, tail,
            { tc.2.process with world }⟩ := by
        simp [returnValue, returnValues, targetStack, targetDst, RegFile.writeMany]
      have returned : LiftSsaExt.step runtime program ready = .next right landed := by
        rw [ext_apply_target_tail targetAt targetArgs mRead fRead, loud, raw, targetReturn]
        simp only [TracedStep.prepend, List.append_nil, LiftSsaExt.Program.finishTailCall, targetStack,
          ↓reduceIte]
        rw [LiftSsaExt.Program.returnCaller_write]
      refine ⟨_, _, ObservedSteps.pair_step beam returned ?_, .single returned, .inl (resume value), remaining, ?_⟩
      · cases unwrap <;>
          simp only [left, right, sc, tc, extra, Bool.false_eq_true, ↓reduceIte, eraseInternalEvents_append,
            charge_events, charge_events_cost, erase_evApply, List.nil_append, List.append_nil] <;> rfl
      · cases unwrap <;> exact congrArg (fun (p : Process World) => { p with world }) agrees.process

/-- **A placed external call lowered to `apply`** (`LocalStepSite.applyCall`): the target first
materializes the atoms (a silent prefix from `t` to `ready`), then calls `callApply`; where the call
goes is `ApplyCallee`. -/
theorem matched_ext_apply {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t ready s' : State World}
    {setupEvents trace : Trace} {m f : Nat} {args : List FullBeam.Src} {modOp funOp : FullSsa.Operand}
    {operands : List FullSsa.Operand} {values : List FullVal} {sourceMode targetMode : CallMode}
    (sourceAt : source.fetch s.frame.point = some (.reference (.callExt m f args sourceMode)))
    (setup : LiftBranchTrace.Prefix runtime program t ready setupEvents)
    (targetAt : program.fetch ready.frame.point =
      some (.reference (.control (.callApply modOp funOp operands targetMode))))
    (sourceArgs : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (targetArgs : operands.mapM (FullSsa.Operand.read ready.frame.regs) = some values)
    (mRead : modOp.read ready.frame.regs = some (.atom m)) (fRead : funOp.read ready.frame.regs = some (.atom f))
    (agreement : StatesAgree core program s t) (clear : t.frame.handlers = [])
    (continuation : ApplyContinuation core program s ready sourceMode targetMode)
    (callee : ApplyCallee runtime core source program s ready m f values)
    (step : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ raw final, ObservedSteps core runtime source program s t trace raw s' final ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw final ∧ StatesAgree core program s' final := by
  have agrees : ReadyAgree core program s ready :=
    ⟨by rw [setup.stack]; exact agreement.saved,
     by rw [setup.process]; exact agreement.process,
     setup.handlers.trans clear⟩
  suffices ready_level : ∃ raw final, ObservedSteps core runtime source program s ready trace raw s' final ∧
      EmissionSpan (LiftSsaExt.step runtime program) ready raw final ∧ StatesAgree core program s' final by
    obtain ⟨raw, final, observed, span, agreesFinal⟩ := ready_level
    have head : ObservedSteps core runtime source program s t [] setupEvents s ready :=
      .ordinary (.refl _) setup.steps setup.silent.symm
    exact ⟨setupEvents ++ raw, final, by simpa only [List.nil_append] using head.append observed,
      .before setup.steps setup.silent span, agreesFinal⟩
  cases callee with
  | enters beamLookup ssaLookup linked =>
    exact ext_apply_entry (unwrap := false) (cost := 0) (evs := []) sourceAt targetAt sourceArgs targetArgs mRead fRead
      beamLookup ssaLookup agrees continuation linked step
  | unwrapEnters beamLookup ssaLookup linked =>
    exact ext_apply_entry (unwrap := true) sourceAt targetAt sourceArgs targetArgs mRead fRead
      beamLookup ssaLookup agrees continuation linked step
  | @builtin value world bifTrace sourceBuiltin targetBuiltin notApply sameModule invoked =>
    have beamCall := invokeExport_builtin (funs := source.tables.funs) notApply sourceBuiltin
    have ssaCall := invokeExport_builtin (funs := program.tables.funs) notApply targetBuiltin
    cases continuation with
    | tail =>
      have targetCall : runtime.callBif (ready.charge runtime 1).2.process (ready.charge runtime 1).2.currentModule
          m f values = (.returned value, { (ready.charge runtime 1).2.process with world }, bifTrace) :=
        Runtime.callBif_of_bifStep (by
          change runtime.bifCall ready.process ready.currentModule m f values = _
          rw [← Runtime.bifCall_reds agrees.process, ← sameModule]; exact invoked)
      have loud := (LiftSsaExt.builtinReturns_eq_true (exports := program.tables.exports)
        (next := (ready.charge runtime 1).2) notApply).mpr ⟨targetBuiltin, value, by rw [targetCall]⟩
      exact ext_apply_builtin_tail (unwrap := false) (cost := 0) (evs := []) sourceAt targetAt sourceArgs
        targetArgs mRead fRead (fun st mode => beamCall st mode) (fun st mode => ssaCall st mode) loud agrees
        sameModule invoked step
    | resume dst saved =>
      exact ext_apply_builtin_keep (unwrap := false) (cost := 0) (evs := []) sourceAt targetAt sourceArgs
        targetArgs mRead fRead (fun st mode => beamCall st mode) (fun st mode => ssaCall st mode) agrees
        sameModule invoked saved step
  | @unwrapBuiltin m' f' cost xs evs value world bifTrace beamLookup ssaLookup sameModule invoked =>
    have beamCall := fun st mode => beamLookup.invokeExport_apply st mode
    have ssaCall := fun st mode => ssaLookup.invokeExport_apply st mode
    cases continuation with
    | tail =>
      have targetCall : runtime.callBif ((ready.charge runtime 1).2.charge runtime cost).2.process
          ((ready.charge runtime 1).2.charge runtime cost).2.currentModule m' f' xs =
          (.returned value, { ((ready.charge runtime 1).2.charge runtime cost).2.process with world }, bifTrace) :=
        Runtime.callBif_of_bifStep (by
          change runtime.bifCall ready.process ready.currentModule m' f' xs = _
          rw [← Runtime.bifCall_reds agrees.process, ← sameModule]; exact invoked)
      have loud : LiftSsaExt.builtinReturns runtime program.tables.exports (ready.charge runtime 1).2 m f values =
          true := by
        cases ssaLookup with
        | appliedUnwrap isApply unwraps =>
          cases unwraps with
          | builtin unwrapped resolved =>
            simp_all [LiftSsaExt.builtinReturns, LiftSsaExt.resolvedReturns]
      exact ext_apply_builtin_tail (unwrap := true) sourceAt targetAt sourceArgs targetArgs mRead fRead
        (fun st mode => beamCall st mode) (fun st mode => ssaCall st mode) loud agrees sameModule invoked step
    | resume dst saved =>
      exact ext_apply_builtin_keep (unwrap := true) sourceAt targetAt sourceArgs targetArgs mRead fRead
        (fun st mode => beamCall st mode) (fun st mode => ssaCall st mode) agrees sameModule invoked saved step

inductive LocalStepSite (runtime : Runtime World) (source : LiftGuard.SourceProgram) (program : LiftSsaExt.Program)
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (s t : State World) (site : FramePlacement core s.frame t.frame) : (width : Option Nat := none) → Prop
  | registers : RegisterStepSite source s site → LocalStepSite runtime source program s t site (some 0)
  | data : DataStepSite runtime source program site → LocalStepSite runtime source program s t site
  | indirectWrite {sourceDst : Nat} {value : FullVal} {finish : Frame} :
      LiftIndirect.WriteSite runtime source program s t sourceDst value finish →
      FrameSite core (s.advance.withRegs (s.frame.regs.write sourceDst value)).frame finish →
      LocalStepSite runtime source program s t site
  /-- **A cross-block step that writes no BEAM register** (the Placed cross-block site, #1930):
  the source moves to the next instruction with no event, the target runs a silent prefix of
  internal rows (for `nif_start`: the query row and the `Branch` into the fresh row), and the two
  successors are placed (`FramePlacement.advanceFresh`). -/
  | quietAdvance {raw : Trace} {after : State World} :
      LiftGuard.sourceStep runtime source s = .next [] s.advance →
      LiftBranchTrace.Prefix runtime program t after raw →
      EmissionSpan (LiftSsaExt.step runtime program) t raw after →
      FrameSite core s.advance.frame after.frame →
      LocalStepSite runtime source program s t site
  | label {instruction : beam.BeamInstr} {stop : Usize} :
      site.lifted.input.m.code.val[site.bytecode.val]? = some instruction → instruction.opcode = 1#u16 →
      source.fetch s.frame.point = some (.reference (.jump (s.frame.point.pc + 1))) →
      site.state.bend.val[site.block.val]? = some stop → site.bytecode < stop →
      site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1) →
      LocalStepSite runtime source program s t site
  | handlerEnd {isCatch : Bool} {instruction : beam.BeamInstr} {slot : Nat} {stop skip : Usize}
      {after : FnLift} :
      site.lifted.input.m.code.val[site.bytecode.val]? = some instruction →
      instruction.opcode = (if isCatch then 63#u16 else 105#u16) →
      FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after) →
      source.fetch s.frame.point = some (.reference (handlerEndInstruction isCatch slot)) →
      s.frame.caught = none →
      site.state.bend.val[site.block.val]? = some stop → site.bytecode < stop →
      site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1) →
      LocalStepSite runtime source program s t site
  /-- **A handler entry** (`catch` 62, `try` 104): the source pushes the handler and goes on; the target, whose
  handlers are static, stands still. -/
  | handlerEnter {isCatch : Bool} {slot target : Nat} :
      source.fetch s.frame.point = some (.reference (handlerEnterInstruction isCatch slot target)) →
      FrameSite core { s.advance.frame with
        handlers := ⟨slot, target, if isCatch then .catchHandler else .tryHandler⟩ :: s.frame.handlers } t.frame →
      LocalStepSite runtime source program s t site (some 0)
  | returning {id : ssa.ValId} {value : FullVal} :
      site.state.regs.val[0]? = some (some id) → 0 < site.state.lay.nx.val →
      source.fetch s.frame.point = some (.reference (.ret (.reg 0))) →
      program.fetch t.frame.point = some (.reference
        (.control (.retMany [CoreToFullSsa.operand site.entry.params.val id]))) →
      s.frame.regs 0 = some value → s.stack ≠ [] → LocalStepSite runtime source program s t site (some 1)
  | jump {pc : Nat} {edge : FullSsa.Edge} {writes : List (Nat × FullVal)} :
      source.fetch s.frame.point = some (.reference (.jump pc)) →
      program.fetch t.frame.point = some (.reference (.control (.condBr (.constant (.bool true)) edge edge))) →
      edge.arguments.mapM (fun (slot, value) => (value.read t.frame.regs).map (slot, ·)) = some writes →
      FrameSite core (s.atPc pc).frame
        ((t.withRegs (writes.foldl (fun rs (slot, value) => rs.write slot value) t.frame.regs)).atPc edge.target).frame →
      LocalStepSite runtime source program s t site
  | select {instruction : LiftGuard.SourceSelect} {value : FullVal} {cases : List (FullVal × Nat)}
      {destination : Frame} :
      source.fetch s.frame.point = some (.select instruction) →
      instruction.operand.read s.frame.regs = some value →
      instruction.readCases s.frame.regs = some cases →
      LiftBranchTrace.SelectTarget runtime program instruction.kind value cases instruction.fallback t destination →
      FrameSite core
        (s.atPc (LiftSsaExt.selectDestination instruction.kind value cases instruction.fallback)).frame destination →
      LocalStepSite runtime source program s t site
  | selectToLabel {instruction : LiftGuard.SourceSelect} {value : FullVal} {cases : List (FullVal × Nat)}
      {selector : FullSsa.Operand} {targetCases : List (FullVal × FullSsa.Edge)}
      {fallback : FullSsa.Edge} {writes : List (Nat × FullVal)} {landing : Frame} {count : Nat} :
      source.fetch s.frame.point = some (.select instruction) →
      instruction.operand.read s.frame.regs = some value →
      instruction.readCases s.frame.regs = some cases →
      program.fetch t.frame.point = some (.select instruction.kind selector targetCases fallback) →
      selector.read t.frame.regs = some value →
      List.Forall₂ (fun (beam : FullVal × Nat) (ssa : FullVal × FullSsa.Edge) => beam.1 = ssa.1)
        cases targetCases →
      LiftBranchTrace.EdgeWrites t (LiftSsaExt.selectDestination instruction.kind value targetCases fallback) writes →
      LandingPrefixAt program ((LiftBranchTrace.writeEdge t writes).atPc
        (LiftSsaExt.selectDestination instruction.kind value targetCases fallback).target).frame landing count →
      PendingBlockLabel core
        (s.atPc (LiftSsaExt.selectDestination instruction.kind value cases instruction.fallback)).frame landing →
      LocalStepSite runtime source program s t site (some (count + 1))
  /-- As `selectToLabel`, after a silent prefix that reads the subject (a literal subject is one `move`). -/
  | selectAfterRead {instruction : LiftGuard.SourceSelect} {value : FullVal} {cases : List (FullVal × Nat)}
      {ready : State World} {events : Trace} {selector : FullSsa.Operand}
      {targetCases : List (FullVal × FullSsa.Edge)} {fallback : FullSsa.Edge} {writes : List (Nat × FullVal)}
      {landing : Frame} {count : Nat} :
      source.fetch s.frame.point = some (.select instruction) →
      instruction.operand.read s.frame.regs = some value →
      instruction.readCases s.frame.regs = some cases →
      LiftBranchTrace.Prefix runtime program t ready events →
      program.fetch ready.frame.point = some (.select instruction.kind selector targetCases fallback) →
      selector.read ready.frame.regs = some value →
      List.Forall₂ (fun (beam : FullVal × Nat) (ssa : FullVal × FullSsa.Edge) => beam.1 = ssa.1)
        cases targetCases →
      LiftBranchTrace.EdgeWrites ready
        (LiftSsaExt.selectDestination instruction.kind value targetCases fallback) writes →
      LandingPrefixAt program ((LiftBranchTrace.writeEdge ready writes).atPc
        (LiftSsaExt.selectDestination instruction.kind value targetCases fallback).target).frame landing count →
      PendingBlockLabel core
        (s.atPc (LiftSsaExt.selectDestination instruction.kind value cases instruction.fallback)).frame landing →
      LocalStepSite runtime source program s t site
  | jumpToLabel {pc : Nat} {edge : FullSsa.Edge} {writes : List (Nat × FullVal)} {landing : Frame}
      {count : Nat} :
      source.fetch s.frame.point = some (.reference (.jump pc)) →
      program.fetch t.frame.point = some (.reference (.control (.condBr (.constant (.bool true)) edge edge))) →
      edge.arguments.mapM (fun (slot, value) => (value.read t.frame.regs).map (slot, ·)) = some writes →
      LandingPrefixAt program
        ((t.withRegs (writes.foldl (fun rs (slot, value) => rs.write slot value) t.frame.regs)).atPc
          edge.target).frame landing count →
      (FrameSite core (s.atPc pc).frame landing ∨ PendingBlockLabel core (s.atPc pc).frame landing) →
      LocalStepSite runtime source program s t site (some (count + 1))
  | literalMove {value : FullVal} {sourceDst targetDst : Nat} :
      source.fetch s.frame.point = some (.reference (.exec .move [.lit value] [sourceDst])) →
      program.fetch t.frame.point = some (.reference
        (.prim ⟨.move, [.constant value], [targetDst], none⟩)) →
      FrameSite core
        (s.advance.withRegs (s.frame.regs.write sourceDst value)).frame
        (t.advance.withRegs (t.frame.regs.write targetDst value)).frame →
      LocalStepSite runtime source program s t site (some 1)
  | indirectCall {values passed : List FullVal} {sourceMode targetMode : CallMode}
      {callee : LiftIndirect.Callee} {call : FullSsa.Term} {entry targetEntry : Point} :
      LiftIndirect.CallPair source s t values sourceMode targetMode callee call →
      program.fetch t.frame.point = some (.reference (.control call)) →
      LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee (.enter entry passed) →
      LiftIndirect.Resolution runtime program.tables.exports program.tables.funs values callee (.enter targetEntry passed) →
      CallContinuationsAgree core program s t sourceMode targetMode →
      CalleeEntry core program ⟨entry, fun i => passed[i]?, [], none⟩
        ⟨targetEntry, fun i => passed[i]?, [], none⟩ →
      LocalStepSite runtime source program s t site
  /-- A kept indirect call both sides unwrap as `erlang:apply/2,3` into a returning builtin
  (`APPLY-VIA-CALLFUN`). -/
  | indirectUnwrapBuiltin {values xs : List FullVal} {dst m f cost : Nat} {callee : LiftIndirect.Callee}
      {call : FullSsa.Term} {evs : Trace} {value : FullVal} {world : World} {bifTrace : Trace} :
      LiftIndirect.CallPair source s t values (.keep 0) (.keep dst) callee call →
      program.fetch t.frame.point = some (.reference (.control call)) →
      LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee
        (.unwrapped cost evs (.builtin m f xs)) →
      LiftIndirect.Resolution runtime program.tables.exports program.tables.funs values callee
        (.unwrapped cost evs (.builtin m f xs)) →
      s.currentModule = t.currentModule →
      runtime.bifCall s.process s.currentModule m f xs = (.returned value, world, bifTrace) →
      FrameSite core (s.advance.withRegs (s.frame.regs.write 0 value)).frame
        (t.advance.withRegs (t.frame.regs.write dst value)).frame →
      LocalStepSite runtime source program s t site
  /-- An indirect call both sides unwrap as `erlang:apply/2,3` into linked entries
  (`APPLY-VIA-CALLFUN`). -/
  | indirectUnwrapCall {values passed : List FullVal} {sourceMode targetMode : CallMode}
      {callee : LiftIndirect.Callee} {call : FullSsa.Term} {entry targetEntry : Point} {cost : Nat}
      {evs : Trace} :
      LiftIndirect.CallPair source s t values sourceMode targetMode callee call →
      program.fetch t.frame.point = some (.reference (.control call)) →
      LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee
        (.unwrapped cost evs (.enter entry passed)) →
      LiftIndirect.Resolution runtime program.tables.exports program.tables.funs values callee
        (.unwrapped cost evs (.enter targetEntry passed)) →
      CallContinuationsAgree core program s t sourceMode targetMode →
      CalleeEntry core program ⟨entry, fun i => passed[i]?, [], none⟩
        ⟨targetEntry, fun i => passed[i]?, [], none⟩ →
      LocalStepSite runtime source program s t site
  | guard {op : LiftSsaExt.Primitive} {inputs : List FullSsa.Operand} {terms : List FullVal}
      {dst failure : Nat} {yes no : FullSsa.Edge} {passes : Bool} {test : LiftSsaExt.Block}
      {values : List (Nat × FullVal)} :
      LiftGuard.sourceStep runtime source s = (if passes then .next [] s.advance else FullMachine.jump runtime s failure) →
      program.fetch t.frame.point = some test →
      LiftSsaExt.PrimitiveBlock op inputs [dst] none test →
      program.fetch t.advance.frame.point = some (.reference (.control (.condBr (.param (dst + 1)) yes no))) →
      inputs.mapM (FullSsa.Operand.read t.frame.regs) = some terms →
      op.eval runtime t.currentModule t.process terms = .values [.bool passes] t.process [] →
      (if passes then yes else no).arguments.mapM (fun (slot, operand) =>
        (operand.read (t.frame.regs.write dst (.bool passes))).map (slot, ·)) = some values →
      FrameSite core (s.atPc (if passes then s.frame.point.pc + 1 else failure)).frame
        ((t.withRegs (values.foldl (fun rs (slot, value) => rs.write slot value)
          (t.frame.regs.write dst (.bool passes)))).atPc (if passes then yes else no).target).frame →
      LocalStepSite runtime source program s t site
  | arithmetic (kind : ssa.lift.ArithmeticOp) {src : List FullBeam.Src} {operands : List FullSsa.Operand}
      {sourceDst targetDst : Nat} {lhs rhs : Int} :
      source.fetch s.frame.point = some (.reference (.exec (LiftControl.arithmeticPrim kind) src [sourceDst])) →
      program.fetch t.frame.point = some (.reference
        (.prim ⟨LiftControl.arithmeticPrim kind, operands, [targetDst], none⟩)) →
      src.mapM (FullBeam.Src.read s.frame.regs) = some [.int lhs, .int rhs] →
      operands.mapM (FullSsa.Operand.read t.frame.regs) = some [.int lhs, .int rhs] →
      intFits ((LiftControl.arithmeticOp kind).eval lhs rhs) = true →
      FrameSite core
        (s.advance.withRegs (s.frame.regs.write sourceDst (LiftControl.arithmeticValue lhs rhs kind))).frame
        (t.advance.withRegs (t.frame.regs.write targetDst (LiftControl.arithmeticValue lhs rhs kind))).frame →
      LocalStepSite runtime source program s t site (some 1)
  | call (call : CallSite) {width : Option Nat} {sourcePc targetPc : Nat} {args : List FullBeam.Src}
      {operands : List FullSsa.Operand} {values : List FullVal} {sourceMode targetMode : CallMode} :
      source.fetch s.frame.point = some (.reference (call.source sourcePc args sourceMode)) →
      program.fetch t.frame.point = some (.reference (.control (call.target targetPc operands targetMode))) →
      args.mapM (FullBeam.Src.read s.frame.regs) = some values →
      operands.mapM (FullSsa.Operand.read t.frame.regs) = some values →
      call.resolves runtime source.tables program.tables t sourcePc targetPc values.length →
      CallContinuationsAgree core program s t sourceMode targetMode →
      CalleeEntry core program ⟨⟨call.module s, sourcePc⟩, fun i => values[i]?, [], none⟩
        ⟨⟨call.module t, targetPc⟩, fun i => values[i]?, [], none⟩ width →
      LocalStepSite runtime source program s t site width

  | builtin {m f dst : Nat} {args : List FullVal} {term : FullSsa.Term} {left right : Trace}
      {value : FullVal} {world : World} {bifTrace : Trace} :
      ExportCallPair runtime source s t m f args dst term left right →
      program.fetch t.frame.point = some (.reference (.control term)) →
      s.currentModule = t.currentModule →
      source.tables.exports m f args.length = .builtin →
      program.tables.exports m f args.length = .builtin →
      runtime.bifCall s.process s.currentModule m f args = (.returned value, world, bifTrace) →
      FrameSite core (s.advance.withRegs (s.frame.regs.write 0 value)).frame
        (t.advance.withRegs (t.frame.regs.write dst value)).frame →
      LocalStepSite runtime source program s t site
  /-- One primitive, with or without a fail label (any `op`: maps, records, binaries, a BIF with a
  fail label), that returns: both sides evaluate to the same results and write them (any number,
  zero included); the target first runs a silent prefix (operand materialization). The target row
  is a reference `prim` or an extended `primitive` (`PrimitiveBlock top`). The two sides may read
  different operand values (`args`, `inputs`): a float literal the source unboxes is already
  unboxed in the target's constant row (`LiftFloatFamilySites.float_literal_site`). -/
  | fallibleValues {op : Prim} {src : List FullBeam.Src} {dsts : List Nat} {fail : Option Nat}
      {ready : State World} {events : Trace} {top : LiftSsaExt.Primitive} {body : LiftSsaExt.Block}
      {operands : List FullSsa.Operand} {writes : List Nat}
      {args inputs results : List FullVal} {left right : Trace}
      {beamProcess ssaProcess : Process World} {sourceRegs targetRegs : RegFile} :
      source.fetch s.frame.point = some (.reference (.exec op src dsts fail)) →
      src.mapM (FullBeam.Src.read s.frame.regs) = some args →
      op.eval runtime s.currentModule s.process args = .values results beamProcess left →
      s.frame.regs.writeMany dsts results = some sourceRegs →
      LiftBranchTrace.Prefix runtime program t ready events →
      program.fetch ready.frame.point = some body →
      ((∃ targetFail, LiftSsaExt.PrimitiveBlock top operands writes targetFail body) ∨
        ∃ edge, body = .caughtPrimitive top operands writes edge) →
      operands.mapM (FullSsa.Operand.read ready.frame.regs) = some inputs →
      top.eval runtime ready.currentModule ready.process inputs = .values results ssaProcess right →
      eraseInternalEvents left = eraseInternalEvents right →
      { beamProcess with reds := 0 } = { ssaProcess with reds := 0 } →
      FullSsa.bindResults ready.frame.regs writes results = some targetRegs →
      FrameSite core (s.advance.withRegs sourceRegs).frame (ready.advance.withRegs targetRegs).frame →
      LocalStepSite runtime source program s t site
  /-- One primitive that fails to its fail label: the source jumps to `pc`, the target to its fail
  block (the lifter's trampoline), then follows a landing path to the label's block. The two sides may
  read different operand values, as in `fallibleValues`. -/
  | fallibleJump {op : Prim} {src : List FullBeam.Src} {dsts : List Nat} {pc : Nat}
      {ready : State World} {events : Trace} {top : LiftSsaExt.Primitive} {body : LiftSsaExt.Block}
      {operands : List FullSsa.Operand} {writes : List Nat}
      {label : Nat} {args inputs : List FullVal} {exc exc' : Exception} {left right : Trace}
      {beamProcess ssaProcess : Process World} {landing : Frame} {count : Nat} :
      source.fetch s.frame.point = some (.reference (.exec op src dsts (some pc))) →
      src.mapM (FullBeam.Src.read s.frame.regs) = some args →
      op.eval runtime s.currentModule s.process args = .failed exc beamProcess left →
      LiftBranchTrace.Prefix runtime program t ready events →
      program.fetch ready.frame.point = some body →
      LiftSsaExt.PrimitiveBlock top operands writes (some label) body →
      operands.mapM (FullSsa.Operand.read ready.frame.regs) = some inputs →
      top.eval runtime ready.currentModule ready.process inputs = .failed exc' ssaProcess right →
      eraseInternalEvents left = eraseInternalEvents right →
      { beamProcess with reds := 0 } = { ssaProcess with reds := 0 } →
      LandingPrefixAt program (ready.atPc label).frame landing count →
      (FrameSite core (s.atPc pc).frame landing ∨ PendingBlockLabel core (s.atPc pc).frame landing) →
      LocalStepSite runtime source program s t site
  /-- **The first piece of a multi-piece lowering (G0b).** As `fallibleValues`, but the pair of
  steps ends strictly inside the lowering (`PendingPieces`): the receive step of `loop_rec_end`
  (`recvNext`, no operands, no results) or the context snapshot of `bs_match`. -/
  | valuesPiece {op : Prim} {src : List FullBeam.Src} {dsts : List Nat} {fail : Option Nat}
      {ready : State World} {events : Trace} {top : LiftSsaExt.Primitive} {body : LiftSsaExt.Block}
      {operands : List FullSsa.Operand} {writes : List Nat}
      {targetFail : Option Nat} {args results : List FullVal} {left right : Trace}
      {beamProcess ssaProcess : Process World} {sourceRegs targetRegs : RegFile} :
      source.fetch s.frame.point = some (.reference (.exec op src dsts fail)) →
      src.mapM (FullBeam.Src.read s.frame.regs) = some args →
      op.eval runtime s.currentModule s.process args = .values results beamProcess left →
      s.frame.regs.writeMany dsts results = some sourceRegs →
      LiftBranchTrace.Prefix runtime program t ready events →
      program.fetch ready.frame.point = some body →
      LiftSsaExt.PrimitiveBlock top operands writes targetFail body →
      operands.mapM (FullSsa.Operand.read ready.frame.regs) = some args →
      top.eval runtime ready.currentModule ready.process args = .values results ssaProcess right →
      eraseInternalEvents left = eraseInternalEvents right →
      { beamProcess with reds := 0 } = { ssaProcess with reds := 0 } →
      FullSsa.bindResults ready.frame.regs writes results = some targetRegs →
      PendingPieces core (s.advance.withRegs sourceRegs).frame (ready.advance.withRegs targetRegs).frame →
      LocalStepSite runtime source program s t site
  /-- **The context snapshot of `bs_match` (182, G0b).** The source runs `move Context → 2048`;
  `lift_bs_match` only reads the context and emits no row for it, so the target runs at most a
  silent read prefix (none for a register context, the linked move for a literal one). With an empty
  command list the snapshot is the only piece and the pair ends on a `FrameSite`. -/
  | movePiece {src : FullBeam.Src} {dst : Nat} {value : FullVal} {ready : State World} {events : Trace} :
      source.fetch s.frame.point = some (.reference (.exec .move [src] [dst])) →
      src.read s.frame.regs = some value →
      LiftBranchTrace.Prefix runtime program t ready events →
      (FrameSite core (s.advance.withRegs (s.frame.regs.write dst value)).frame ready.frame ∨
        PendingPieces core (s.advance.withRegs (s.frame.regs.write dst value)).frame ready.frame) →
      LocalStepSite runtime source program s t site
  /-- **An inert bytecode (`line` 153 with an invalid line index, …).** The dispatch leaves the
  compiler state unchanged, so the target stays put while the source steps to `pc + 1`; the
  successor bytecode is placed at the same row (as `label`). -/
  | inert {instruction : beam.BeamInstr} {stop : Usize} :
      site.lifted.input.m.code.val[site.bytecode.val]? = some instruction →
      FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok 0#usize, site.state) →
      source.fetch s.frame.point = some (.reference (.jump (s.frame.point.pc + 1))) →
      site.state.bend.val[site.block.val]? = some stop → site.bytecode < stop →
      site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1) →
      LocalStepSite runtime source program s t site
  /-- **`line` (153) with a valid line index.** The lifter emits `Line`, linked as the silent
  discard of `[]`; source and target each step once, to the next placement. -/
  | lineDiscard :
      source.fetch s.frame.point = some (.reference (.jump (s.frame.point.pc + 1))) →
      program.fetch t.frame.point = some (.reference (.prim ⟨.discard, [.constant .nil], [], none⟩)) →
      FrameSite core s.advance.frame t.advance.frame →
      LocalStepSite runtime source program s t site (some 1)
  /-- **`test_heap` (16).** The source's GC safepoint and the linked `HeapCheck` row (a
  `gcSafepoint` primitive) each step once, with only runtime events, to the next placement. -/
  | heapSafepoint {need words : Nat} :
      source.fetch s.frame.point = some (.reference (.exec (.gcSafepoint need) [] [])) →
      program.fetch t.frame.point = some (.reference (.prim ⟨.gcSafepoint words, [], [], none⟩)) →
      FrameSite core s.advance.frame t.advance.frame →
      LocalStepSite runtime source program s t site (some 1)
  /-- **A guard whose chosen arm lands on a block start** (`guard` after a silent target prefix,
  followed by a landing path, as `jumpToLabel`): the target first materializes the operands
  (`Prefix`), the arm's edge target runs a silent `LandingPrefixAt` to `landing`, where the
  source's destination (the next instruction or the fail label) is placed or is a pending label
  block. A test that updates the process when it holds (`bsMatchBits`) advances on `sourceProcess` and
  returns `targetProcess`; the last premise carries the agreement of the processes over the test. A test
  whose fail label opens a label block (`is_map`, `is_eq_exact`, …) takes this
  form. -/
  | guardToLabel {ready : State World} {events : Trace} {op : LiftSsaExt.Primitive}
      {inputs : List FullSsa.Operand} {terms : List FullVal}
      {dst failure : Nat} {yes no : FullSsa.Edge} {passes : Bool} {test : LiftSsaExt.Block}
      {values : List (Nat × FullVal)} {landing : Frame} {count : Nat}
      {sourceProcess targetProcess : Process World} :
      LiftBranchTrace.Prefix runtime program t ready events →
      LiftGuard.sourceStep runtime source s = (if passes then .next [] { s.advance with process := sourceProcess }
        else FullMachine.jump runtime s failure) →
      program.fetch ready.frame.point = some test →
      LiftSsaExt.PrimitiveBlock op inputs [dst] none test →
      program.fetch ready.advance.frame.point = some (.reference (.control (.condBr (.param (dst + 1)) yes no))) →
      inputs.mapM (FullSsa.Operand.read ready.frame.regs) = some terms →
      op.eval runtime ready.currentModule ready.process terms = .values [.bool passes] targetProcess [] →
      (if passes then yes else no).arguments.mapM (fun (slot, operand) =>
        (operand.read (ready.frame.regs.write dst (.bool passes))).map (slot, ·)) = some values →
      LandingPrefixAt program ((ready.withRegs (values.foldl (fun rs (slot, value) => rs.write slot value)
          (ready.frame.regs.write dst (.bool passes)))).atPc (if passes then yes else no).target).frame
        landing count →
      (FrameSite core (s.atPc (if passes then s.frame.point.pc + 1 else failure)).frame landing ∨
        PendingBlockLabel core (s.atPc (if passes then s.frame.point.pc + 1 else failure)).frame landing) →
      (({ s.process with reds := 0 } : Process World) = { t.process with reds := 0 } →
        ({ (if passes then sourceProcess else s.process) with reds := 0 } : Process World) =
          { targetProcess with reds := 0 }) →
      LocalStepSite runtime source program s t site
  /-- **`init_yregs` (172, F-A).** The source fills the listed Y registers with `[]` in one step
  (`nilFill`); the target runs the lifter's `ConstNil` rows, a silent prefix, to the next
  placement. -/
  | nilFill {dsts : List Nat} {sourceRegs : RegFile} {ready : State World} {events : Trace} :
      source.fetch s.frame.point = some (.reference (.exec (.nilFill dsts.length) [] dsts)) →
      s.frame.regs.writeMany dsts (List.replicate dsts.length .nil) = some sourceRegs →
      LiftBranchTrace.Prefix runtime program t ready events →
      FrameSite core (s.advance.withRegs sourceRegs).frame ready.frame →
      LocalStepSite runtime source program s t site
  /-- **An edge-free BIF call (`bif`/`gc_bif` lifted to `CallBif … none`), returning.** The source
  calls the BIF directly and writes `dst`; the target's linked `callImport` reaches the same BIF
  through the `.builtin` export after one reduction charge (`matched_bif_import`). The source instruction may
  be a primitive `sop` that runs as the call does. -/
  | bifImport {ready : State World} {events : Trace} {sop : Prim} {m f dst slot : Nat} {fail : Option Nat}
      {args : List FullBeam.Src} {operands : List FullSsa.Operand} {values : List FullVal} {value : FullVal}
      {world : World} {bifTrace : Trace} {sourceRegs : RegFile} :
      source.fetch s.frame.point = some (.reference (.exec sop args [dst] fail)) →
      args.mapM (FullBeam.Src.read s.frame.regs) = some values →
      sop.eval runtime s.currentModule s.process values =
        (Prim.callBif m f).eval runtime s.currentModule s.process values →
      LiftBranchTrace.Prefix runtime program t ready events →
      program.fetch ready.frame.point = some (.reference (.control (.callImport m f operands (.keep slot)))) →
      operands.mapM (FullSsa.Operand.read ready.frame.regs) = some values →
      s.currentModule = ready.currentModule →
      program.tables.exports m f values.length = .builtin →
      runtime.bifCall s.process s.currentModule m f values = (.returned value, world, bifTrace) →
      s.frame.regs.writeMany [dst] [value] = some sourceRegs →
      FrameSite core (s.advance.withRegs sourceRegs).frame
        (ready.advance.withRegs (ready.frame.regs.write slot value)).frame →
      runtime.isApply m f values.length = false →
      LocalStepSite runtime source program s t site
  /-- **An external call lowered to `apply` (G4-try, batch 3a).** The target first materializes
  `m` and `f` (a silent prefix to `ready`), then `callApply`, tail or not; where the call goes is
  the named row `APPLY-CALLEE-AGREE`. -/
  | applyCall {ready : State World} {events : Trace} {m f : Nat} {args : List FullBeam.Src}
      {modOp funOp : FullSsa.Operand} {operands : List FullSsa.Operand} {values : List FullVal}
      {sourceMode targetMode : CallMode} :
      source.fetch s.frame.point = some (.reference (.callExt m f args sourceMode)) →
      LiftBranchTrace.Prefix runtime program t ready events →
      program.fetch ready.frame.point =
        some (.reference (.control (.callApply modOp funOp operands targetMode))) →
      args.mapM (FullBeam.Src.read s.frame.regs) = some values →
      operands.mapM (FullSsa.Operand.read ready.frame.regs) = some values →
      modOp.read ready.frame.regs = some (.atom m) → funOp.read ready.frame.regs = some (.atom f) →
      StatesAgree core program s t →
      ApplyContinuation core program s ready sourceMode targetMode →
      ApplyCallee runtime core source program s ready m f values →
      LocalStepSite runtime source program s t site

/-- A primitive row (reference or extended, any failure continuation) that returns values
writes them and advances. -/
private theorem primitive_values_step {runtime : Runtime World} {program : LiftSsaExt.Program}
    {t : State World} {args : List FullSsa.Operand} {values : List FullVal} {op : LiftSsaExt.Primitive}
    {writes : List Nat} {failure : Option Nat} {result : List FullVal} {regs : RegFile}
    {body : LiftSsaExt.Block} {process : Process World} {events : Trace}
    (fetched : program.fetch t.frame.point = some body)
    (shape : LiftSsaExt.PrimitiveBlock op args writes failure body)
    (read : args.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (evaluated : op.eval runtime t.currentModule t.process values = .values result process events)
    (bound : FullSsa.bindResults t.frame.regs writes result = some regs) :
    LiftSsaExt.step runtime program t = .next events ({ t with process }.advance.withRegs regs) := by
  rw [LiftSsaExt.step_of_fetch runtime program t fetched]
  cases shape with
  | reference =>
    change Spec.Prim.eval runtime t.currentModule t.process _ _ = _ at evaluated
    simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execPrim, read, evaluated, bound]
  | extended =>
    -- `LiftSsaExt.execPrimitive` is private: state its unfolding and let `show` check it.
    show (match args.mapM (FullSsa.Operand.read t.frame.regs) with
      | none => TracedStep.stuck
      | some values =>
        match op.eval runtime t.currentModule t.process values with
        | .malformed => .stuck
        | .values defs process events =>
          match FullSsa.bindResults t.frame.regs writes defs with
          | none => .stuck
          | some regs => .next events { t.advance.withRegs regs with process }
        | .failed exception process events => TracedStep.prepend events _) = _
    simp only [read, evaluated, bound]
    rfl

/-- `primitive_values_step` for a primitive under an installed exception edge: on success the
edge is not taken. -/
private theorem caught_primitive_values_step {runtime : Runtime World} {program : LiftSsaExt.Program}
    {t : State World} {args : List FullSsa.Operand} {values : List FullVal} {op : LiftSsaExt.Primitive}
    {writes : List Nat} {edge : LiftSsaExt.ExceptionTarget} {result : List FullVal} {regs : RegFile}
    {process : Process World} {events : Trace}
    (fetched : program.fetch t.frame.point = some (.caughtPrimitive op args writes edge))
    (read : args.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (evaluated : op.eval runtime t.currentModule t.process values = .values result process events)
    (bound : FullSsa.bindResults t.frame.regs writes result = some regs) :
    LiftSsaExt.step runtime program t = .next events ({ t with process }.advance.withRegs regs) := by
  rw [LiftSsaExt.step_of_fetch runtime program t fetched]
  show (match args.mapM (FullSsa.Operand.read t.frame.regs) with
    | none => TracedStep.stuck
    | some values =>
      match op.eval runtime t.currentModule t.process values with
      | .malformed => .stuck
      | .values defs process events =>
        match FullSsa.bindResults t.frame.regs writes defs with
        | none => .stuck
        | some regs => .next events { t.advance.withRegs regs with process }
      | .failed exception process events => TracedStep.prepend events _) = _
  simp only [read, evaluated, bound]
  rfl

/-- A primitive row with or without an installed exception edge, on success. -/
private theorem any_primitive_values_step {runtime : Runtime World} {program : LiftSsaExt.Program}
    {t : State World} {args : List FullSsa.Operand} {values : List FullVal} {op : LiftSsaExt.Primitive}
    {writes : List Nat} {result : List FullVal} {regs : RegFile}
    {body : LiftSsaExt.Block} {process : Process World} {events : Trace}
    (fetched : program.fetch t.frame.point = some body)
    (shape : (∃ failure, LiftSsaExt.PrimitiveBlock op args writes failure body) ∨
      ∃ edge, body = .caughtPrimitive op args writes edge)
    (read : args.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (evaluated : op.eval runtime t.currentModule t.process values = .values result process events)
    (bound : FullSsa.bindResults t.frame.regs writes result = some regs) :
    LiftSsaExt.step runtime program t = .next events ({ t with process }.advance.withRegs regs) := by
  rcases shape with ⟨_, shape⟩ | ⟨_, rfl⟩
  · exact primitive_values_step fetched shape read evaluated bound
  · exact caught_primitive_values_step fetched read evaluated bound

theorem LocalStepSite.simulate {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program} {s t s' : State World} {tr : Trace}
    {site : FramePlacement core s.frame t.frame} {width : Option Nat}
    (coverage : LocalStepSite runtime source program s t site width) (agreement : StatesAgree core program s t)
    (step : LiftGuard.sourceStep runtime source s = .next tr s') :
    ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
      LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
      SpanWidth width (LiftSsaExt.step runtime program) t raw t' := by
  cases coverage with
  | data covered =>
    obtain ⟨next, observed, span, agrees⟩ := covered.simulate agreement step
    exact ⟨[], next, observed, span, agrees, trivial⟩
  | registers covered =>
    obtain ⟨steps, advance, agrees⟩ := covered.simulate agreement step
    exact ⟨[], t, steps, .erased advance, agrees, .nil _⟩
  | indirectWrite writing destination =>
    obtain ⟨beam, raw, after, setup, frame, span⟩ := writing.step
    rw [beam] at step
    cases step
    exact ⟨raw, after, .ordinary (.next beam (.refl _)) setup.steps setup.silent.symm, .emitted span,
      restore_frame_agreement agreement (by rwa [frame]) rfl setup.stack
        (by change s.process = { s.process with reds := s.process.reds }; cases s.process; rfl) setup.process, trivial⟩
  | quietAdvance beam setup span destination =>
    rw [beam] at step
    cases step
    exact ⟨_, _, .ordinary (.next beam (.refl _)) setup.steps setup.silent.symm, .emitted span,
      restore_frame_agreement agreement destination rfl setup.stack
        (by change s.process = { s.process with reds := s.process.reds }; cases s.process; rfl) setup.process, trivial⟩
  | label bytecode opcode sourceAt stopAt within offset =>
    obtain ⟨ran, observed, agrees⟩ := matched_in_block_label (program := program) agreement site
      bytecode opcode sourceAt stopAt within offset
    rw [ran] at step
    cases step
    exact ⟨[], t, observed, .erased ⟨⟨_, sourceAt⟩, rfl⟩, agrees, trivial⟩
  | handlerEnd bytecode opcode dispatch sourceAt uncaught stopAt within offset =>
    obtain ⟨observed, agrees⟩ := matched_normal_handler_end agreement site bytecode opcode dispatch
      sourceAt uncaught stopAt within offset step
    obtain ⟨_, _, _, _, shape⟩ := normal_handler_end_result sourceAt uncaught step
    exact ⟨[], t, observed, .erased ⟨⟨_, sourceAt⟩, by rw [shape]⟩, agrees, trivial⟩
  | handlerEnter sourceAt destination =>
    have ran := handler_enter_result (runtime := runtime) sourceAt
    rw [ran] at step
    cases step
    exact ⟨[], t, .ordinary (.next ran (.refl _)) (.refl _) rfl, .erased ⟨⟨_, sourceAt⟩, rfl⟩,
      ⟨.inl destination, agreement.saved, agreement.process⟩, .nil _⟩
  | returning binding inX sourceAt targetAt sourceRead caller =>
    obtain ⟨left, right, ran, observed, targetStep, agrees⟩ := matched_return_site agreement site
      binding inX sourceAt targetAt sourceRead caller
    rw [ran] at step
    cases step
    exact ⟨[], right, observed, .emitted (.single targetStep), agrees, .cons targetStep (.nil _)⟩
  | jump sourceAt targetAt arguments destination =>
    obtain ⟨_, raw, _, next, ran, observed, span, agrees⟩ :=
      matched_jump runtime source program s t _ _ sourceAt targetAt arguments agreement destination
    rw [ran] at step
    cases step
    exact ⟨raw, next, observed, .emitted span, agrees, trivial⟩
  | select atSource read keys selected destination =>
    obtain ⟨_, raw, _, next, ran, observed, span, agrees⟩ :=
      matched_select atSource read keys selected destination agreement
    rw [ran] at step
    cases step
    exact ⟨raw, next, observed, .emitted span, agrees, trivial⟩
  | @selectToLabel instruction value cases selector targetCases fallback writes landing width atSource read keys
      fetched operand _ bound landingPath destination =>
    have targetStep : LiftSsaExt.step runtime program t =
        FullSsa.execEdge runtime t (LiftSsaExt.selectDestination instruction.kind value targetCases fallback) := by
      rw [LiftSsaExt.step_of_fetch runtime program _ fetched]
      simp only [LiftSsaExt.exec, operand]
    obtain ⟨raw, next, path, frame, ranTarget⟩ := LiftBranchTrace.edge_execution bound targetStep
    rw [← frame] at landingPath
    obtain ⟨events, finish, landed, finishFrame, segment, silent⟩ := prefix_landing path landingPath
    have length : SpanWidth (some (width + 1)) (LiftSsaExt.step runtime program) t (raw ++ events) finish := by
      simpa only [SpanWidth] using Segment.cons ranTarget segment
    obtain ⟨_, right, _, after, ran, observed, span, agrees, count⟩ := matched_select_path atSource read keys
      ⟨raw ++ events, finish, landed, finishFrame, .emit ranTarget (steps_of_segment segment) silent, length⟩
      (.inr destination) agreement
    rw [ran] at step
    cases step
    exact ⟨right, after, observed, .emitted span, agrees, count⟩
  | @selectAfterRead instruction value cases ready setupEvents selector targetCases fallback writes landing width
      atSource read keys setup fetched operand _ bound landingPath destination =>
    have targetStep : LiftSsaExt.step runtime program ready =
        FullSsa.execEdge runtime ready
          (LiftSsaExt.selectDestination instruction.kind value targetCases fallback) := by
      rw [LiftSsaExt.step_of_fetch runtime program _ fetched]
      simp only [LiftSsaExt.exec, operand]
    obtain ⟨raw, next, path, frame, ranTarget⟩ := LiftBranchTrace.edge_execution bound targetStep
    rw [← frame] at landingPath
    obtain ⟨events, finish, landed, finishFrame, segment, silent⟩ := prefix_landing path landingPath
    obtain ⟨_, right, _, after, ran, observed, span, agrees, -⟩ := matched_select_path (width := none)
      atSource read keys
      ⟨setupEvents ++ (raw ++ events), finish, setup.append landed, finishFrame,
        .before setup.steps setup.silent (.emit ranTarget (steps_of_segment segment) silent), trivial⟩
      (.inr destination) agreement
    rw [ran] at step
    cases step
    exact ⟨right, after, observed, .emitted span, agrees, trivial⟩
  | jumpToLabel sourceAt targetAt arguments path destination =>
    obtain ⟨_, raw, _, after, ran, observed, span, agrees, length⟩ :=
      matched_jump_landing sourceAt targetAt arguments path destination agreement
    rw [ran] at step
    cases step
    exact ⟨raw, after, observed, .emitted span, agrees, length⟩
  | @literalMove value sourceDst targetDst atSource atTarget destination =>
    let beam := s.advance.withRegs (s.frame.regs.write sourceDst value)
    let ssa := t.advance.withRegs (t.frame.regs.write targetDst value)
    have beamRun : LiftGuard.sourceStep runtime source s = .next [] beam :=
      (LiftGuard.source_fetch_reference runtime source s atSource).trans rfl
    have ssaRun : LiftSsaExt.step runtime program t = .next [] ssa :=
      (LiftSsaExt.step_of_fetch runtime program t atTarget).trans rfl
    obtain ⟨traceEq, stateEq⟩ := TracedStep.next_deterministic step beamRun
    rw [traceEq, stateEq]
    refine ⟨[], ssa, ObservedSteps.pair_step beamRun ssaRun rfl, .emitted (.single ssaRun),
      ⟨.inl destination, agreement.saved, agreement.process⟩, ?_⟩
    exact .cons ssaRun (.nil _)
  | indirectCall pair fetched beamLookup targetLookup saved linked =>
    obtain ⟨ran, raw, final, observed, span, agrees⟩ :=
      matched_indirect_entry pair fetched beamLookup targetLookup agreement saved linked
    rw [ran] at step
    cases step
    exact ⟨raw, final, observed, .emitted span, agrees, trivial⟩
  | indirectUnwrapBuiltin pair fetched beamLookup targetLookup sameModule invoked resume =>
    obtain ⟨_, _, raw, final, ran, observed, span, agrees⟩ :=
      matched_unwrapped_builtin pair fetched beamLookup targetLookup agreement sameModule invoked resume
    rw [ran] at step
    cases step
    exact ⟨raw, final, observed, .emitted span, agrees, trivial⟩
  | indirectUnwrapCall pair fetched beamLookup targetLookup saved linked =>
    obtain ⟨ran, raw, final, observed, span, agrees⟩ :=
      matched_unwrapped_entry pair fetched beamLookup targetLookup agreement saved linked
    rw [ran] at step
    cases step
    exact ⟨raw, final, observed, .emitted span, agrees, trivial⟩
  | guard beamStep testAt testShape branchAt readInputs eval readEdge active =>
    obtain ⟨_, raw, _, next, ran, observed, span, agrees⟩ :=
      matched_guard runtime source program s t beamStep testAt testShape branchAt readInputs eval readEdge agreement active
    rw [ran] at step
    cases step
    exact ⟨raw, next, observed, .emitted span, agrees, trivial⟩
  | arithmetic kind sourceAt targetAt sourceRead targetRead small active =>
    obtain ⟨ran, observed, targetStep, agrees⟩ := matched_integer_arithmetic runtime source program s t
      kind _ _ _ _ _ _ sourceAt targetAt sourceRead targetRead small agreement active
    rw [ran] at step
    cases step
    exact ⟨[], _, observed, .emitted (.single targetStep), agrees, .cons targetStep (.nil _)⟩
  | call call sourceAt targetAt sourceArgs targetArgs resolves continuations callee =>
    obtain ⟨ran, raw, final, observed, span, agrees, count⟩ := matched_call_from_entry call
      sourceAt targetAt sourceArgs targetArgs resolves agreement continuations callee
    rw [ran] at step
    cases step
    exact ⟨raw, final, observed, .emitted span, agrees, count⟩

  | builtin call fetched sameModule sourceBuiltin targetBuiltin invoked resume =>
    obtain ⟨_, next, ran, observed, span, agrees⟩ := matched_unprotected_builtin call fetched agreement
      sameModule sourceBuiltin targetBuiltin invoked resume
    rw [ran] at step
    cases step
    exact ⟨_, next, observed, .emitted span, agrees, trivial⟩
  | @fallibleValues op src dsts fail ready events top body operands writes args inputs results left right
      beamProcess ssaProcess sourceRegs targetRegs sourceAt sourceRead sourceEval sourceWrite setup
      targetAt shape targetRead targetEval observe processes bound destination =>
    have beamRun : LiftGuard.sourceStep runtime source s =
        .next left { s.advance.withRegs sourceRegs with process := beamProcess } := by
      rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
      simp only [FullBeam.exec, sourceRead, sourceEval, sourceWrite]
    have ssaRun : LiftSsaExt.step runtime program ready =
        .next right ({ ready with process := ssaProcess }.advance.withRegs targetRegs) := by
      exact any_primitive_values_step targetAt shape targetRead targetEval bound
    obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic step beamRun
    refine ⟨events ++ right, _, .ordinary
      (by simpa only [List.append_nil] using Steps.next beamRun (.refl _))
      (by simpa only [List.append_nil] using setup.steps.append (Steps.next ssaRun (.refl _)))
      (by rw [eraseInternalEvents_append, setup.silent, List.nil_append]; exact observe),
      .emitted (.before setup.steps setup.silent (.single ssaRun)), ⟨.inl destination, ?_, processes⟩,
      trivial⟩
    change List.Forall₂ _ s.stack ready.stack
    rw [setup.stack]
    exact agreement.saved
  | @fallibleJump op src dsts pc ready events top body operands writes label args inputs exc exc' left right
      beamProcess ssaProcess landing count sourceAt sourceRead sourceEval setup targetAt shape targetRead
      targetEval observe processes path destination =>
    obtain ⟨beamTrace, beamNext, beamJump, beamSilent, beamFrame, beamStack, beamProcessEq⟩ :=
      advance_jump runtime { s with process := beamProcess } pc
    obtain ⟨ssaTrace, ssaNext, ssaJump, ssaSilent, ssaFrame, ssaStack, ssaProcessEq⟩ :=
      advance_jump runtime { ready with process := ssaProcess } label
    have beamRun : LiftGuard.sourceStep runtime source s = .next (left ++ beamTrace) beamNext := by
      rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
      simp only [FullBeam.exec, sourceRead, sourceEval, beamJump, TracedStep.prepend]
    have ssaRun : LiftSsaExt.step runtime program ready = .next (right ++ ssaTrace) ssaNext := by
      rw [LiftSsaExt.ordinary_failure_step runtime program ready targetAt shape targetRead targetEval, ssaJump]
      rfl
    obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic step beamRun
    obtain ⟨landed, finish, ran, silent, frameAt, stack, process⟩ :=
      path.run runtime ssaNext ssaFrame
    refine ⟨events ++ ((right ++ ssaTrace) ++ landed), finish, .ordinary
      (by simpa only [List.append_nil] using Steps.next beamRun (.refl _))
      (setup.steps.append (.next ssaRun (steps_of_segment ran))) ?_,
      .emitted (.before setup.steps setup.silent (.emit ssaRun (steps_of_segment ran) silent)),
      ⟨?_, ?_, ?_⟩, trivial⟩
    · simp only [eraseInternalEvents_append, setup.silent, beamSilent, ssaSilent, silent,
        List.nil_append, List.append_nil]
      exact observe
    · rw [beamFrame, frameAt]
      exact destination.elim .inl (fun label => .inr (.inr (.inl label)))
    · rw [beamStack, stack, ssaStack]
      change List.Forall₂ _ s.stack ready.stack
      rw [setup.stack]
      exact agreement.saved
    · rw [ssaProcessEq] at process
      rw [beamProcessEq, process]
      simpa using processes
  | @valuesPiece op src dsts fail ready events top body operands writes targetFail args results left right
      beamProcess ssaProcess sourceRegs targetRegs sourceAt sourceRead sourceEval sourceWrite setup
      targetAt shape targetRead targetEval observe processes bound destination =>
    have beamRun : LiftGuard.sourceStep runtime source s =
        .next left { s.advance.withRegs sourceRegs with process := beamProcess } := by
      rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
      simp only [FullBeam.exec, sourceRead, sourceEval, sourceWrite]
    have ssaRun : LiftSsaExt.step runtime program ready =
        .next right ({ ready with process := ssaProcess }.advance.withRegs targetRegs) := by
      exact primitive_values_step targetAt shape targetRead targetEval bound
    obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic step beamRun
    refine ⟨events ++ right, _, .ordinary
      (by simpa only [List.append_nil] using Steps.next beamRun (.refl _))
      (by simpa only [List.append_nil] using setup.steps.append (Steps.next ssaRun (.refl _)))
      (by rw [eraseInternalEvents_append, setup.silent, List.nil_append]; exact observe),
      .emitted (.before setup.steps setup.silent (.single ssaRun)), ⟨.inr (.inr (.inr destination)), ?_, processes⟩,
      trivial⟩
    change List.Forall₂ _ s.stack ready.stack
    rw [setup.stack]
    exact agreement.saved
  | inert _ dispatch sourceAt stopAt within offset =>
    obtain ⟨ran, observed, agrees⟩ := matched_inert (program := program) agreement site
      dispatch sourceAt stopAt within offset
    rw [ran] at step
    cases step
    exact ⟨[], t, observed, .erased ⟨⟨_, sourceAt⟩, rfl⟩, agrees, trivial⟩
  | lineDiscard atSource atTarget destination =>
    have beamRun : LiftGuard.sourceStep runtime source s = .next [] s.advance := by
      rw [LiftGuard.source_fetch_reference runtime source s atSource]
      simp [FullBeam.exec, FullMachine.jump, State.advance]
    have ssaRun : LiftSsaExt.step runtime program t = .next [] t.advance := by
      rw [LiftSsaExt.step_of_fetch runtime program t atTarget]
      simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
        FullSsa.bindResults, State.advance, State.withRegs, State.atPc]
    obtain ⟨traceEq, stateEq⟩ := TracedStep.next_deterministic step beamRun
    rw [traceEq, stateEq]
    refine ⟨[], t.advance, ObservedSteps.pair_step beamRun ssaRun rfl, .emitted (.single ssaRun),
      ⟨.inl destination, agreement.saved, agreement.process⟩, ?_⟩
    exact .cons ssaRun (.nil _)
  | @heapSafepoint need words atSource atTarget destination =>
    have beamRun : LiftGuard.sourceStep runtime source s = .next [.evGcSafepoint need] s.advance := by
      rw [LiftGuard.source_fetch_reference runtime source s atSource]
      simp [FullBeam.exec, Prim.eval, RegFile.writeMany, State.advance, State.withRegs, State.atPc]
    have ssaRun : LiftSsaExt.step runtime program t = .next [.evGcSafepoint words] t.advance := by
      rw [LiftSsaExt.step_of_fetch runtime program t atTarget]
      simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execPrim, Prim.eval, FullSsa.bindResults,
        State.advance, State.withRegs, State.atPc]
    obtain ⟨traceEq, stateEq⟩ := TracedStep.next_deterministic step beamRun
    rw [traceEq, stateEq]
    refine ⟨[.evGcSafepoint words], t.advance, ObservedSteps.pair_step beamRun ssaRun rfl,
      .emitted (.single ssaRun), ⟨.inl destination, agreement.saved, agreement.process⟩, ?_⟩
    exact .cons ssaRun (.nil _)
  | @nilFill dsts sourceRegs ready events sourceAt written setup destination =>
    have beamRun : LiftGuard.sourceStep runtime source s =
        .next [] { s.advance.withRegs sourceRegs with process := s.process } := by
      rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
      simp [FullBeam.exec, Prim.eval, written]
    obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic step beamRun
    have agrees : StatesAgree core program
        { s.advance.withRegs sourceRegs with process := s.process } ready := by
      refine ⟨.inl destination, ?_, ?_⟩
      · change List.Forall₂ _ s.stack ready.stack
        rw [setup.stack]
        exact agreement.saved
      · rw [setup.process]
        exact agreement.process
    have sourceRan := Steps.next beamRun (.refl _)
    rw [List.append_nil] at sourceRan
    rcases EmissionSpan.of_silent setup.steps setup.silent with ⟨rfl, rfl⟩ | span
    · exact ⟨[], _, .ordinary sourceRan setup.steps setup.silent.symm, .erased ⟨⟨_, sourceAt⟩, rfl⟩,
        agrees, trivial⟩
    · exact ⟨events, ready, .ordinary sourceRan setup.steps setup.silent.symm, .emitted span, agrees, trivial⟩
  | @movePiece src dst value ready events sourceAt sourceRead setup destination =>
    have beamRun : LiftGuard.sourceStep runtime source s =
        .next [] { s.advance.withRegs (s.frame.regs.write dst value) with process := s.process } := by
      rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
      simp [FullBeam.exec, sourceRead, Prim.eval, RegFile.writeMany]
    obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic step beamRun
    have agrees : StatesAgree core program
        { s.advance.withRegs (s.frame.regs.write dst value) with process := s.process } ready := by
      refine ⟨destination.elim .inl (fun pieces => .inr (.inr (.inr pieces))), ?_, ?_⟩
      · change List.Forall₂ _ s.stack ready.stack
        rw [setup.stack]
        exact agreement.saved
      · rw [setup.process]
        exact agreement.process
    have sourceRan := Steps.next beamRun (.refl _)
    rw [List.append_nil] at sourceRan
    rcases EmissionSpan.of_silent setup.steps setup.silent with ⟨rfl, rfl⟩ | span
    · exact ⟨[], _, .ordinary sourceRan setup.steps setup.silent.symm, .erased ⟨⟨_, sourceAt⟩, rfl⟩,
        agrees, trivial⟩
    · exact ⟨events, ready, .ordinary sourceRan setup.steps setup.silent.symm, .emitted span, agrees, trivial⟩
  | guardToLabel setup beamStep testAt testShape branchAt readInputs eval readEdge path destination processes =>
    obtain ⟨_, raw, _, next, ran, observed, span, agrees⟩ :=
      matched_guard_landing_process runtime source program s t setup beamStep testAt testShape branchAt readInputs
        eval readEdge path (destination.elim .inl (fun label => .inr (.inr (.inl label)))) agreement.saved
        (processes agreement.process)
    rw [ran] at step
    cases step
    exact ⟨raw, next, observed, .emitted span, agrees, trivial⟩
  | bifImport sourceAt sourceRead runs setup targetAt targetRead sameModule targetBuiltin invoked written resume notApply =>
    obtain ⟨_, next, ran, observed, span, agrees⟩ := matched_bif_import sourceAt sourceRead runs setup targetAt
      targetRead agreement sameModule targetBuiltin notApply invoked written resume
    rw [ran] at step
    cases step
    exact ⟨_, next, observed, .emitted span, agrees, trivial⟩
  | @applyCall ready events m f args modOp funOp operands values sourceMode targetMode
      sourceAt setup targetAt sourceArgs targetArgs mRead fRead readyAgree continuation callee =>
    obtain ⟨raw, final, observed, span, agrees⟩ := matched_ext_apply sourceAt setup targetAt sourceArgs
      targetArgs mRead fRead readyAgree site.handlers.2.1 continuation callee step
    exact ⟨raw, final, observed, .emitted span, agrees, trivial⟩

/-- A raise can first materialize its reason, then use a current
compiled exception edge or the shared saved-frame unwinder. -/
theorem matched_raise_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t s' : State World}
    {exception : Exception} {trace : Trace}
    (beamSite : LiftBranchTrace.RaiseSource runtime source s exception)
    (ssaSite : RaiseTarget runtime program core s t exception)
    (agreement : StatesAgree core program s t)
    (step : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ raw t', ObservedSteps core runtime source program s t trace raw s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw t' ∧
      StatesAgree core program s' t' := by
  have sourceStep : LiftGuard.sourceStep runtime source s = s.raise exception := beamSite.run
  cases ssaSite with
  | @saved ready setupEvents setup sourceClear targetClear raised =>
    have readyClear := setup.handlers.trans targetClear
    have ran : unwind s.process exception s.frame s.stack = .next trace s' := sourceStep.symm.trans step
    have saved : List.Forall₂ (SavedFramesAgree core program) s.stack ready.stack := by
      rw [setup.stack]
      exact agreement.saved
    obtain ⟨arrival, targetRun, landing, suffix, sourceProcess, targetProcess⟩ :=
      paired_saved_unwind saved s.process ready.process exception s.frame ready.frame sourceClear readyClear ran
    have targetStep : LiftSsaExt.step runtime program ready = .next trace arrival :=
      raised.run.trans targetRun
    refine ⟨setupEvents ++ trace, arrival, .ordinary ?_ (setup.steps.append ?_) ?_, ?_, .inr (.inl landing), suffix, ?_⟩
    · simpa only [List.append_nil] using Steps.next step (.refl _)
    · simpa only [List.append_nil] using Steps.next targetStep (.refl _)
    · simp only [eraseInternalEvents_append, setup.silent, List.nil_append]
    · exact .before setup.steps setup.silent (.single targetStep)
    · rw [sourceProcess, targetProcess, setup.process]
      exact agreement.process
  | @current ready setupEvents handler outer edge setup sourceHandler targetClear raised kind =>
    let beamFrame := LiftSsaExt.handlerLanding s.frame handler outer exception
    let arrived := ready.atPc edge.pc
    let targetFrame := { arrived.frame with caught := some (edge.handler, exception) }
    let beamNext : State World := ⟨beamFrame, s.stack, s.process⟩
    let targetNext : State World := ⟨targetFrame, ready.stack, ready.process⟩
    have beam : LiftGuard.sourceStep runtime source s = .next [] beamNext := by
      rw [sourceStep, State.raise, unwind.eq_def]
      simp only [sourceHandler]
      rfl
    obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic step beam
    have targetStep : LiftSsaExt.step runtime program ready = .next [] targetNext := by
      exact raised.run
    refine ⟨setupEvents, targetNext, .ordinary (.next beam (.refl _)) ?_ setup.silent.symm, ?_, ?_⟩
    · simpa only [List.append_nil] using setup.steps.append (Steps.next targetStep (.refl _))
    · simpa only [List.append_nil] using EmissionSpan.before setup.steps setup.silent (.single targetStep)
    · have landed : targetFrame = LiftSsaExt.handlerLanding ready.frame edge.handler [] exception := by
        simp only [targetFrame, arrived, State.atPc, LiftSsaExt.handlerLanding, LiftSsaExt.ExceptionTarget.handler,
          setup.handlers.trans targetClear]
      refine ⟨.inr (.inl ?_), ?_, ?_⟩
      · change CaughtLanding core program beamFrame targetFrame
        rw [landed]
        exact kind.landing exception
      · change List.Forall₂ _ s.stack ready.stack
        rw [setup.stack]
        exact agreement.saved
      · change { s.process with reds := 0 } = { ready.process with reds := 0 }
        rw [setup.process]
        exact agreement.process

theorem paired_saved_exit {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program}
    {left right : List Continuation} (saved : List.Forall₂ (SavedFramesAgree core program) left right)
    (lp rp : Process World) (exception : Exception) (lf rf : Frame)
    (beamClear : lf.handlers = []) (ssaClear : rf.handlers = [])
    {trace : Trace} {final : Final} (exits : unwind lp exception lf left = .done trace final) :
    unwind rp exception rf right = .done trace final := by
  induction saved generalizing lf rf with
  | nil =>
    rw [unwind.eq_def] at exits
    simp only [beamClear] at exits
    rw [unwind.eq_def]
    simp only [ssaClear]
    exact exits
  | @cons beam ssa beamRest ssaRest head tail ih =>
    obtain ⟨_, _, _, _, _, _, protection⟩ := head
    rw [unwind.eq_def] at exits
    simp only [beamClear] at exits
    rw [unwind.eq_def]
    simp only [ssaClear]
    cases protection with
    | unprotected beamHandlers ssaHandlers beamPlain ssaPlain =>
      simp only [beamPlain] at exits
      simp only [ssaPlain]
      exact ih _ _ beamHandlers ssaHandlers exits
    | guarded handler _ outer beamHandlers _ _ beamPlain _ =>
      have runs := LiftSsaExt.unwind_to_saved_handler lp exception lf [] beamRest beam handler outer
        beamClear (by simp) (by simp) beamPlain beamHandlers
      rw [unwind.eq_def] at runs
      simp only [beamClear, List.nil_append, beamPlain] at runs
      simp only [beamPlain] at exits
      rw [exits] at runs
      cases runs

/-- A terminating raise has the same final exception and exit event, even
when the target first materializes the reason or checks reductions. -/
theorem matched_raise_site_exit {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    {exception : Exception} {trace : Trace} {final : Final}
    (beamSite : LiftBranchTrace.RaiseSource runtime source s exception)
    (ssaSite : RaiseTarget runtime program core s t exception)
    (agreement : StatesAgree core program s t)
    (exits : LiftGuard.sourceStep runtime source s = .done trace final) :
    ∃ raw ready, Steps (LiftSsaExt.step runtime program) t raw ready ∧
      LiftSsaExt.step runtime program ready = .done trace final ∧
      eraseInternalEvents (raw ++ trace) = eraseInternalEvents trace := by
  have beam : s.raise exception = .done trace final := beamSite.run.symm.trans exits
  cases ssaSite with
  | @saved ready setupEvents setup sourceClear targetClear raised =>
    have saved : List.Forall₂ (SavedFramesAgree core program) s.stack ready.stack := by
      rw [setup.stack]
      exact agreement.saved
    have targetExit := paired_saved_exit saved s.process ready.process exception s.frame ready.frame
      sourceClear (setup.handlers.trans targetClear) beam
    refine ⟨_, ready, setup.steps, raised.run.trans targetExit, ?_⟩
    simp only [eraseInternalEvents_append, setup.silent, List.nil_append]
  | current _ handler _ _ _ =>
    rw [State.raise, unwind.eq_def] at beam
    simp only [handler] at beam
    cases beam

/-- An immediate failure of a protected closure or apply uses the edge
attached to that real instruction. No new continuation was saved. -/
theorem matched_indirect_caught_fault {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t s' : State World} {trace : Trace}
    {values : List FullVal} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
    {exc : Exception} {dst : Nat} {edge : LiftSsaExt.ExceptionTarget} {handler : Handler} {outer : List Handler}
    (pair : LiftIndirect.CallPair source s t values (.keep 0) (.keep dst) callee call)
    (fetched : program.fetch t.frame.point = some (.caughtCall call edge))
    (beamFault : LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee (.fault exc))
    (ssaFault : LiftIndirect.Resolution runtime program.tables.exports program.tables.funs values callee (.fault exc))
    (active : s.frame.handlers = handler :: outer) (clear : t.frame.handlers = [])
    (kind : HandlersMeet core program handler outer edge.handler s.frame t.frame)
    (agreement : StatesAgree core program s t)
    (step : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ raw t', ObservedSteps core runtime source program s t trace raw s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw t' ∧
      StatesAgree core program s' t' := by
  let beamNext : State World := ⟨LiftSsaExt.handlerLanding s.frame handler outer exc,
    s.stack, (s.charge runtime 1).2.process⟩
  let ssaNext : State World := ⟨LiftSsaExt.handlerLanding t.frame edge.handler [] exc,
    t.stack, (t.charge runtime 1).2.process⟩
  have beam : LiftGuard.sourceStep runtime source s =
      .next ((s.charge runtime 1).1 ++ callee.events values) beamNext := by
    rw [pair.source_fault beamFault, State.raise, unwind.eq_def]
    simp only [show (s.charge runtime 1).2.frame.handlers = handler :: outer from active,
      TracedStep.prepend, LiftIndirect.Callee.faultTrace, List.append_nil]
    rfl
  have ssa : LiftSsaExt.step runtime program t =
      .next ((t.charge runtime 1).1 ++ callee.events values) ssaNext := by
    rw [pair.caught_fault fetched clear ssaFault]
    simp [LiftSsaExt.exceptionEdge, LiftSsaExt.handlerLanding, LiftSsaExt.ExceptionTarget.handler,
      State.atPc, State.charge, TracedStep.prepend, LiftIndirect.Callee.faultTrace, clear, ssaNext]
  obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic step beam
  exact ⟨_, ssaNext, ObservedSteps.pair_charged_step beam ssa, .single ssa,
    .inr (.inl (kind.landing exc)), agreement.saved, agreement.process⟩

/-- `matched_indirect_caught_fault` for a call both sides unwrap as `erlang:apply/2,3` into a raise
(`APPLY-VIA-CALLFUN`): the raise lands on the call's edge from the state the unwrapped levels charged. -/
theorem matched_unwrapped_caught_fault {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t s' : State World} {trace : Trace}
    {values : List FullVal} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
    {exc : Exception} {dst : Nat} {edge : LiftSsaExt.ExceptionTarget} {handler : Handler} {outer : List Handler}
    {cost : Nat} {evs : Trace}
    (pair : LiftIndirect.CallPair source s t values (.keep 0) (.keep dst) callee call)
    (fetched : program.fetch t.frame.point = some (.caughtCall call edge))
    (beamFault : LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee
      (.unwrapped cost evs (.fault exc)))
    (ssaFault : LiftIndirect.Resolution runtime program.tables.exports program.tables.funs values callee
      (.unwrapped cost evs (.fault exc)))
    (active : s.frame.handlers = handler :: outer) (clear : t.frame.handlers = [])
    (kind : HandlersMeet core program handler outer edge.handler s.frame t.frame)
    (agreement : StatesAgree core program s t)
    (step : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ raw t', ObservedSteps core runtime source program s t trace raw s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw t' ∧
      StatesAgree core program s' t' := by
  let beamNext : State World := ⟨LiftSsaExt.handlerLanding s.frame handler outer exc,
    s.stack, ((s.charge runtime 1).2.charge runtime cost).2.process⟩
  let ssaNext : State World := ⟨LiftSsaExt.handlerLanding t.frame edge.handler [] exc,
    t.stack, ((t.charge runtime 1).2.charge runtime cost).2.process⟩
  have beam : LiftGuard.sourceStep runtime source s =
      .next ((s.charge runtime 1).1 ++ (callee.events values ++
        (((s.charge runtime 1).2.charge runtime cost).1 ++ evs))) beamNext := by
    rw [pair.source_unwrapped_fault beamFault, State.raise, unwind.eq_def]
    simp only [show ((s.charge runtime 1).2.charge runtime cost).2.frame.handlers = handler :: outer from active,
      TracedStep.prepend, List.append_nil]
    rfl
  have ssa : LiftSsaExt.step runtime program t =
      .next ((t.charge runtime 1).1 ++ (callee.events values ++
        (((t.charge runtime 1).2.charge runtime cost).1 ++ evs))) ssaNext := by
    rw [pair.caught_unwrapped_fault fetched clear ssaFault]
    simp [LiftSsaExt.exceptionEdge, LiftSsaExt.handlerLanding, LiftSsaExt.ExceptionTarget.handler,
      State.atPc, State.charge, TracedStep.prepend, clear, ssaNext]
  obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic step beam
  exact ⟨_, ssaNext, ObservedSteps.pair_step beam ssa (by
      simp only [eraseInternalEvents_append, charge_events, charge_events_cost]), .single ssa,
    .inr (.inl (kind.landing exc)), agreement.saved, agreement.process⟩

/-- A tail call that resolves to a returning builtin on both sides: the source step and the target
call site give the same export, events and arguments. Shared by the indirect and imported tail
builtin sites. -/
theorem matched_tail_builtin {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t s' : State World}
    {values : List FullVal} {call : FullSsa.Term} {events : Trace}
    {m f : Nat} {value : FullVal} {world : World} {bifTrace : Trace} {trace : Trace}
    (beam : LiftGuard.sourceStep runtime source s =
      ((invokeExport runtime source.tables.exports source.tables.funs (s.charge runtime 1).2 m f values
        .tail).prepend events).prepend (s.charge runtime 1).1)
    (site : LiftSsaExt.TailExportSite t m f values call events)
    (fetched : program.fetch t.frame.point = some (.reference (.control call)))
    (beamBuiltin : source.tables.exports m f values.length = .builtin)
    (ssaBuiltin : program.tables.exports m f values.length = .builtin)
    (notApply : runtime.isApply m f values.length = false)
    (sameModule : s.currentModule = t.currentModule)
    (invoked : runtime.bifCall s.process s.currentModule m f values = (.returned value, world, bifTrace))
    (agreement : StatesAgree core program s t)
    (step : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ raw t', ObservedSteps core runtime source program s t trace raw s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw t' ∧
      StatesAgree core program s' t' := by
  let beamProcess := { (s.charge runtime 1).2.process with world }
  obtain ⟨sourceCall, _, processes⟩ := paired_sync_bif agreement sameModule invoked
  rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, beamBuiltin, show (s.charge runtime 1).2.currentModule = s.currentModule from rfl,
    sourceCall] at beam
  change LiftGuard.sourceStep runtime source s =
    (((returnValue ({ (s.charge runtime 1).2 with process := beamProcess }) value).prepend bifTrace).prepend
      events).prepend (s.charge runtime 1).1 at beam
  cases stack : s.stack with
  | nil =>
    have exited : returnValue ({ (s.charge runtime 1).2 with process := beamProcess }) value =
        .done [.evReturn value] (.returned value) := by
      change returnValues { s with process := beamProcess } [value] = _
      simp [returnValues, stack]
    rw [beam, exited] at step
    cases step
  | cons caller rest =>
    cases targetStack : t.stack with
    | nil =>
      have impossible := agreement.saved
      rw [stack, targetStack] at impossible
      cases impossible
    | cons targetCaller tail =>
      have saved := agreement.saved
      rw [stack, targetStack] at saved
      obtain ⟨relation, remaining⟩ := List.forall₂_cons.mp saved
      obtain ⟨dst, sourceDst, sourceWorker, targetDst, resume, _⟩ := relation
      let arrived : State World := ⟨{ caller.frame with regs := caller.frame.regs.write 0 value }, rest, beamProcess⟩
      have didReturn : returnValue ({ (s.charge runtime 1).2 with process := beamProcess }) value = .next [] arrived := by
        change returnValues { s with process := beamProcess } [value] = _
        simp [returnValues, stack, sourceDst, sourceWorker, RegFile.writeMany, arrived]
      rw [didReturn] at beam
      simp only [TracedStep.prepend, List.append_nil, ← List.append_assoc] at beam
      obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic step beam
      have returned := LiftSsaExt.tail_builtin_return runtime program site fetched notApply ssaBuiltin
        targetStack (by rwa [← Runtime.bifCall_reds agreement.process, ← sameModule]) (by rw [targetDst]; rfl)
      dsimp only at returned
      rw [LiftSsaExt.Program.returnCaller_write] at returned
      simp only [List.append_assoc] at beam returned ⊢
      exact ⟨_, _, ObservedSteps.pair_charged_step beam returned, .single returned, .inl (resume value), remaining, processes⟩


/-- Tail BIF execution shares the actual exported invocation. On success it
pops and restores the paired caller, removing only the suspended call edge. -/
theorem matched_indirect_tail_builtin {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t s' : State World}
    {values : List FullVal} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
    {m f : Nat} {value : FullVal} {world : World} {bifTrace : Trace} {trace : Trace}
    (pair : LiftIndirect.CallPair source s t values .tail .tail callee call)
    (exported : LiftIndirect.ExportTarget values callee m f)
    (fetched : program.fetch t.frame.point = some (.reference (.control call)))
    (beamBuiltin : source.tables.exports m f values.length = .builtin)
    (ssaBuiltin : program.tables.exports m f values.length = .builtin)
    (notApply : runtime.isApply m f values.length = false)
    (sameModule : s.currentModule = t.currentModule)
    (invoked : runtime.bifCall s.process s.currentModule m f values = (.returned value, world, bifTrace))
    (agreement : StatesAgree core program s t)
    (step : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ raw t', ObservedSteps core runtime source program s t trace raw s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw t' ∧
      StatesAgree core program s' t' :=
  matched_tail_builtin (pair.source_step.trans
    (exported.execute runtime source.tables.exports source.tables.funs s .tail)) (pair.export_site exported)
    fetched beamBuiltin ssaBuiltin notApply sameModule invoked agreement step

/-- **A tail call both sides unwrap as `erlang:apply/2,3` into a returning builtin**
(`APPLY-VIA-CALLFUN`): as `matched_tail_builtin`, the value returns to the paired caller; the target's
`tailBuiltinReturns` follows the unwrap (`LiftSsaExt.builtinReturns`), so its caller is restored. -/
theorem matched_unwrapped_tail_builtin {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t s' : State World}
    {values xs : List FullVal} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
    {m f cost : Nat} {evs : Trace} {value : FullVal} {world : World} {bifTrace : Trace} {trace : Trace}
    (pair : LiftIndirect.CallPair source s t values .tail .tail callee call)
    (fetched : program.fetch t.frame.point = some (.reference (.control call)))
    (beamLookup : LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee
      (.unwrapped cost evs (.builtin m f xs)))
    (ssaLookup : LiftIndirect.Resolution runtime program.tables.exports program.tables.funs values callee
      (.unwrapped cost evs (.builtin m f xs)))
    (sameModule : s.currentModule = t.currentModule)
    (invoked : runtime.bifCall s.process s.currentModule m f xs = (.returned value, world, bifTrace))
    (agreement : StatesAgree core program s t)
    (step : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ raw t', ObservedSteps core runtime source program s t trace raw s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw t' ∧
      StatesAgree core program s' t' := by
  let sc := (s.charge runtime 1).2.charge runtime cost
  let tc := (t.charge runtime 1).2.charge runtime cost
  have sourceCall : runtime.callBif sc.2.process sc.2.currentModule m f xs =
      (.returned value, { sc.2.process with world }, bifTrace) := Runtime.callBif_of_bifStep invoked
  have targetCall : runtime.callBif tc.2.process tc.2.currentModule m f xs =
      (.returned value, { tc.2.process with world }, bifTrace) :=
    Runtime.callBif_of_bifStep (by
      change runtime.bifCall t.process t.currentModule m f xs = _
      rw [← Runtime.bifCall_reds agreement.process, ← sameModule]; exact invoked)
  let left := (s.charge runtime 1).1 ++ (callee.events values ++ (sc.1 ++ (evs ++ bifTrace)))
  let right := (t.charge runtime 1).1 ++ (callee.events values ++ (tc.1 ++ (evs ++ bifTrace)))
  have beam : LiftGuard.sourceStep runtime source s =
      (returnValue ({ s with process := { sc.2.process with world } } : State World) value).prepend left := by
    rw [pair.source_step, beamLookup.execute]
    simp only [LiftIndirect.Outcome.exec]
    rw [sourceCall]
    simp only [LiftIndirect.prepend_twice, left]
    rfl
  have raw : callee.call runtime program.tables.exports program.tables.funs t values .tail =
      (returnValue ({ t with process := { tc.2.process with world } } : State World) value).prepend right := by
    rw [ssaLookup.execute]
    simp only [LiftIndirect.Outcome.exec]
    rw [targetCall]
    simp only [LiftIndirect.prepend_twice, right]
    rfl
  have loud : program.tailBuiltinReturns runtime t call = true := by
    revert pair
    cases ssaLookup with
    | appliedUnwrap isApply unwraps | closureUnwrap isApply unwraps =>
      cases unwraps with
      | builtin unwrapped resolved =>
        intro pair
        cases pair <;>
          simp_all [LiftSsaExt.Program.tailBuiltinReturns, LiftSsaExt.builtinReturns,
            LiftSsaExt.resolvedReturns, tc]
  cases stack : s.stack with
  | nil =>
    have exited : returnValue ({ s with process := { sc.2.process with world } } : State World) value =
        .done [.evReturn value] (.returned value) := by
      simp [returnValue, returnValues, stack]
    rw [beam, exited] at step
    cases step
  | cons caller rest =>
    cases targetStack : t.stack with
    | nil =>
      have impossible := agreement.saved
      rw [stack, targetStack] at impossible
      cases impossible
    | cons targetCaller tail =>
      have saved := agreement.saved
      rw [stack, targetStack] at saved
      obtain ⟨relation, remaining⟩ := List.forall₂_cons.mp saved
      obtain ⟨dst, sourceDst, sourceWorker, targetDst, resume, _⟩ := relation
      let arrived : State World :=
        ⟨{ caller.frame with regs := caller.frame.regs.write 0 value }, rest, { sc.2.process with world }⟩
      have didReturn : returnValue ({ s with process := { sc.2.process with world } } : State World) value =
          .next [] arrived := by
        simp [returnValue, returnValues, stack, sourceDst, sourceWorker, RegFile.writeMany, arrived]
      rw [didReturn] at beam
      simp only [TracedStep.prepend, List.append_nil] at beam
      obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic step beam
      let landed : State World :=
        ⟨{ (program.returnCaller targetCaller).frame with
            regs := (program.returnCaller targetCaller).frame.regs.write dst value }, tail,
          { tc.2.process with world }⟩
      have targetReturn : returnValue ({ t with process := { tc.2.process with world } } : State World) value =
          .next [] ⟨{ targetCaller.frame with regs := targetCaller.frame.regs.write dst value }, tail,
            { tc.2.process with world }⟩ := by
        simp [returnValue, returnValues, targetStack, targetDst, RegFile.writeMany]
      have returned : LiftSsaExt.step runtime program t = .next right landed := by
        rw [pair.target_step fetched]
        change program.finishTailCall t (program.tailBuiltinReturns runtime t call) _ = _
        rw [loud, raw, targetReturn]
        simp only [TracedStep.prepend, List.append_nil, LiftSsaExt.Program.finishTailCall, targetStack,
          ↓reduceIte]
        rw [LiftSsaExt.Program.returnCaller_write]
      refine ⟨_, _, ObservedSteps.pair_step beam returned ?_, .single returned, .inl (resume value), remaining,
        congrArg (fun (p : Process World) => { p with world }) agreement.process⟩
      simp only [left, right, sc, tc, eraseInternalEvents_append, charge_events, charge_events_cost]

/-- The source step of an imported tail call: charge, then the export. -/
theorem import_tail_source {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s : State World}
    {m f : Nat} {args : List FullBeam.Src} {values : List FullVal}
    (fetched : source.fetch s.frame.point = some (.reference (.callExt m f args .tail)))
    (read : args.mapM (FullBeam.Src.read s.frame.regs) = some values) :
    LiftGuard.sourceStep runtime source s =
      ((invokeExport runtime source.tables.exports source.tables.funs (s.charge runtime 1).2 m f values
        .tail).prepend []).prepend (s.charge runtime 1).1 := by
  rw [LiftGuard.source_fetch_reference runtime source s fetched]
  simp [FullBeam.exec, read, callExt, TracedStep.prepend]
  cases invokeExport runtime source.tables.exports source.tables.funs (s.charge runtime 1).2 m f values .tail <;> rfl

/-- Continuing BEAM sites include both ordinary linked rows and the
intermediate frames created by an actual protected call or unwind. -/
inductive ContinuingSite (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (program : LiftSsaExt.Program) (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (s t : State World) : (width : Option Nat := none) → Prop
  | placed {width} (site : FramePlacement core s.frame t.frame) :
      LocalStepSite runtime source program s t site width → ContinuingSite runtime source program core s t width
  | blockLabel :
      PendingBlockLabel core s.frame t.frame →
      source.fetch s.frame.point = some (.reference (.jump (s.frame.point.pc + 1))) →
      ContinuingSite runtime source program core s t (some 0)
  | landingLabel {handler : Handler} {exc : Exception} :
      PendingLanding s.frame t.frame → s.frame.caught = some (handler, exc) →
      s.frame.point.pc = handler.target →
      source.fetch s.frame.point = some (.reference (.jump (s.frame.point.pc + 1))) →
      ContinuingSite runtime source program core s t (some 0)
  | protectedCall {edge : LiftSsaExt.ExceptionTarget} {values : List FullVal}
      {sourceEntry targetEntry : Point} {dst : Nat} {workerDsts : Option (List Nat)} {left right : Trace} :
      ProtectedCallSite runtime source program s t edge values sourceEntry targetEntry dst workerDsts left right →
      t.frame.handlers = [] →
      SavedFramesAgree core program ⟨s.advance.frame, 0, none, none⟩
        (LiftSsaExt.protectedContinuation t edge dst workerDsts) →
      CalleeEntry core program ⟨sourceEntry, fun i => values[i]?, [], none⟩
        ⟨targetEntry, fun i => values[i]?, [], none⟩ →
      ContinuingSite runtime source program core s t
  | protectedBuiltin {m f dst : Nat} {values : List FullVal} {term : FullSsa.Term}
      {left right : Trace} {edge : LiftSsaExt.ExceptionTarget} {handler : Handler} {outer : List Handler}
      {outcome : BifOutcome} {world : World} {bifTrace : Trace} :
      ExportCallPair runtime source s t m f values dst term left right →
      program.fetch t.frame.point = some (.caughtCall term edge) →
      s.currentModule = t.currentModule →
      source.tables.exports m f values.length = .builtin →
      program.tables.exports m f values.length = .builtin →
      s.frame.handlers = handler :: outer → t.frame.handlers = [] →
      HandlersMeet core program handler outer edge.handler s.frame t.frame →
      runtime.bifCall s.process s.currentModule m f values = (outcome, world, bifTrace) →
      (∀ value, outcome = .returned value →
        FrameSite core (s.advance.withRegs (s.frame.regs.write 0 value)).frame
          (t.advance.withRegs (t.frame.regs.write dst value)).frame) →
      ContinuingSite runtime source program core s t
  | indirectTailBuiltin {values : List FullVal} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
      {m f : Nat} {value : FullVal} {world : World} {bifTrace : Trace} :
      LiftIndirect.CallPair source s t values .tail .tail callee call →
      LiftIndirect.ExportTarget values callee m f →
      program.fetch t.frame.point = some (.reference (.control call)) →
      source.tables.exports m f values.length = .builtin → program.tables.exports m f values.length = .builtin →
      s.currentModule = t.currentModule →
      runtime.bifCall s.process s.currentModule m f values = (.returned value, world, bifTrace) →
      runtime.isApply m f values.length = false →
      ContinuingSite runtime source program core s t
  /-- `indirectTailBuiltin` for a tail call both sides unwrap as `erlang:apply/2,3` into a returning
  builtin (`APPLY-VIA-CALLFUN`). -/
  | indirectUnwrapTailBuiltin {values xs : List FullVal} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
      {m f cost : Nat} {evs : Trace} {value : FullVal} {world : World} {bifTrace : Trace} :
      LiftIndirect.CallPair source s t values .tail .tail callee call →
      program.fetch t.frame.point = some (.reference (.control call)) →
      LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee
        (.unwrapped cost evs (.builtin m f xs)) →
      LiftIndirect.Resolution runtime program.tables.exports program.tables.funs values callee
        (.unwrapped cost evs (.builtin m f xs)) →
      s.currentModule = t.currentModule →
      runtime.bifCall s.process s.currentModule m f xs = (.returned value, world, bifTrace) →
      ContinuingSite runtime source program core s t
  | indirectCaughtFault {values : List FullVal} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
      {exc : Exception} {dst : Nat} {edge : LiftSsaExt.ExceptionTarget} {handler : Handler}
      {outer : List Handler} :
      LiftIndirect.CallPair source s t values (.keep 0) (.keep dst) callee call →
      program.fetch t.frame.point = some (.caughtCall call edge) →
      LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee (.fault exc) →
      LiftIndirect.Resolution runtime program.tables.exports program.tables.funs values callee (.fault exc) →
      s.frame.handlers = handler :: outer → t.frame.handlers = [] →
      HandlersMeet core program handler outer edge.handler s.frame t.frame →
      ContinuingSite runtime source program core s t
  /-- `indirectCaughtFault` for a call both sides unwrap as `erlang:apply/2,3` into a raise
  (`APPLY-VIA-CALLFUN`). -/
  | indirectUnwrapCaughtFault {values : List FullVal} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
      {exc : Exception} {dst : Nat} {edge : LiftSsaExt.ExceptionTarget} {handler : Handler}
      {outer : List Handler} {cost : Nat} {evs : Trace} :
      LiftIndirect.CallPair source s t values (.keep 0) (.keep dst) callee call →
      program.fetch t.frame.point = some (.caughtCall call edge) →
      LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee
        (.unwrapped cost evs (.fault exc)) →
      LiftIndirect.Resolution runtime program.tables.exports program.tables.funs values callee
        (.unwrapped cost evs (.fault exc)) →
      s.frame.handlers = handler :: outer → t.frame.handlers = [] →
      HandlersMeet core program handler outer edge.handler s.frame t.frame →
      ContinuingSite runtime source program core s t
  | builtinRaise {m f dst : Nat} {args : List FullVal} {term : FullSsa.Term}
      {left right : Trace} {exception : Exception} {world : World} {bifTrace : Trace} :
      ExportCallPair runtime source s t m f args dst term left right →
      program.fetch t.frame.point = some (.reference (.control term)) →
      s.currentModule = t.currentModule →
      source.tables.exports m f args.length = .builtin →
      program.tables.exports m f args.length = .builtin →
      s.frame.handlers = [] → t.frame.handlers = [] →
      runtime.bifCall s.process s.currentModule m f args = (.raised exception, world, bifTrace) →
      ContinuingSite runtime source program core s t
  | raiseSite {exception : Exception} :
      LiftBranchTrace.RaiseSource runtime source s exception →
      RaiseTarget runtime program core s t exception →
      ContinuingSite runtime source program core s t
  | raising {left right : Trace} {beamProcess ssaProcess : Process World} {exception : Exception} :
      s.frame.handlers = [] → t.frame.handlers = [] →
      LiftGuard.sourceStep runtime source s =
        (({ s with process := beamProcess } : State World).raise exception).prepend left →
      LiftSsaExt.step runtime program t =
        (({ t with process := ssaProcess } : State World).raise exception).prepend right →
      eraseInternalEvents left = eraseInternalEvents right →
      { beamProcess with reds := 0 } = { ssaProcess with reds := 0 } →
      ContinuingSite runtime source program core s t
  | tryLanding {landing : Frame} {handler targetHandler : Handler} {exc : Exception} {slot : Nat}
      {writes : List Nat} {regs : RegFile} :
      LandingPrefix program t.frame landing →
      s.frame.caught = some (handler, exc) → t.frame.caught = some (targetHandler, exc) →
      handler.kind = targetHandler.kind → handler.slot = slot → handler.kind = .tryHandler →
      source.fetch s.frame.point = some (.reference (.tryCase slot)) →
      program.fetch landing.point = some (.landing .tryHandler writes) →
      FullSsa.bindResults landing.regs writes (LiftSsaExt.landingValues runtime .tryHandler exc) = some regs →
      FrameSite core
        { s.advance.frame with caught := none, regs :=
          (((s.frame.regs.write 0 (.atom (Beam.classAtom exc.cls))).write 1 exc.reason).write 2
            (.rawStacktrace exc.cls exc.stacktrace)) }
        { landing with point := { landing.point with pc := landing.point.pc + 1 }, regs, caught := none } →
      ContinuingSite runtime source program core s t
  | catchLanding {landing resumed : Frame} {handler targetHandler : Handler} {exc : Exception} {slot dst : Nat}
      {edge : FullSsa.Edge} {writes : List (Nat × FullVal)} :
      LandingPrefix program t.frame landing →
      s.frame.caught = some (handler, exc) → t.frame.caught = some (targetHandler, exc) →
      handler.kind = targetHandler.kind → handler.slot = slot → handler.kind = .catchHandler →
      source.fetch s.frame.point = some (.reference (.catchEnd slot)) →
      program.fetch landing.point = some (.landing .catchHandler [dst]) →
      program.fetch { landing.point with pc := landing.point.pc + 1 } =
        some (.reference (.control (.condBr (.constant (.bool true)) edge edge))) →
      (∀ value, LiftSsaExt.landingValues runtime .catchHandler exc = [value] →
        edge.arguments.mapM (fun (slot, operand) =>
          (operand.read (landing.regs.write dst value)).map (slot, ·)) = some writes) →
      (∀ value, LiftSsaExt.landingValues runtime .catchHandler exc = [value] →
        LandingPrefix program
          { landing with
            point := { landing.point with pc := edge.target }
            regs := writes.foldl (fun rs (slot, value) => rs.write slot value) (landing.regs.write dst value)
            caught := none } resumed) →
      (∀ value, LiftSsaExt.landingValues runtime .catchHandler exc = [value] →
        FrameSite core { s.advance.frame with regs := s.frame.regs.write 0 value, caught := none } resumed) →
      ContinuingSite runtime source program core s t
  /-- A source frame inside a multi-piece lowering (`PendingPieces`): the family proves the step. -/
  | piece {width} :
      PendingPieces core s.frame t.frame →
      (∀ trace s', LiftGuard.sourceStep runtime source s = .next trace s' →
        ∃ raw t', ObservedSteps core runtime source program s t trace raw s' t' ∧
          LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
          SpanWidth width (LiftSsaExt.step runtime program) t raw t') →
      ContinuingSite runtime source program core s t width
  /-- **A `-nifs` stub's `nif_start` with its NIF loaded** (NIFSTART-PLACED (c)): the source runs the
  loaded NIF's call (`FullMachine.nifCall`), the target its `nifStart` query row on the same values
  after the query's constant moves; the step is matched as `LiftNifCall.nif_loaded_continue` proves. -/
  | nifLoaded {m f : Nat} {args : List FullBeam.Src} :
      source.fetch s.frame.point = some (.reference (.nifStart m f args)) →
      (∀ trace s', LiftGuard.sourceStep runtime source s = .next trace s' →
        ∃ raw t', ObservedSteps core runtime source program s t trace raw s' t' ∧
          EmissionSpan (LiftSsaExt.step runtime program) t raw t' ∧ StatesAgree core program s' t') →
      ContinuingSite runtime source program core s t
  /-- **An instruction that is no primitive, whose every continuing step the target matches.** The
  closure calls and `apply` whose resolution the constructors above do not name (a call under an open
  handler that both sides unwrap) enter here with their own simulation. -/
  | matched {instruction : LiftGuard.SourceInstruction} :
      source.fetch s.frame.point = some instruction →
      (∀ op args dsts fail, instruction ≠ .reference (.exec op args dsts fail)) →
      (∀ trace s', LiftGuard.sourceStep runtime source s = .next trace s' →
        ∃ raw t', ObservedSteps core runtime source program s t trace raw s' t' ∧
          EmissionSpan (LiftSsaExt.step runtime program) t raw t' ∧ StatesAgree core program s' t') →
      ContinuingSite runtime source program core s t
  /-- An imported tail call (`call_ext_only`, `call_ext_last`) to a builtin that returns: both sides
  invoke the same BIF and return its value to the caller. -/
  | importTailBuiltin {args : List FullBeam.Src} {operands : List FullSsa.Operand} {values : List FullVal}
      {m f : Nat} {value : FullVal} {world : World} {bifTrace : Trace} :
      source.fetch s.frame.point = some (.reference (.callExt m f args .tail)) →
      args.mapM (FullBeam.Src.read s.frame.regs) = some values →
      program.fetch t.frame.point = some (.reference (.control (.callImport m f operands .tail))) →
      operands.mapM (FullSsa.Operand.read t.frame.regs) = some values →
      source.tables.exports m f values.length = .builtin → program.tables.exports m f values.length = .builtin →
      s.currentModule = t.currentModule →
      runtime.bifCall s.process s.currentModule m f values = (.returned value, world, bifTrace) →
      runtime.isApply m f values.length = false →
      ContinuingSite runtime source program core s t
  /-- **An edge-free BIF call, raising, with no handler in either frame** (`matched_bif_import_raise`), or a
  primitive `sop` that runs as the call does. -/
  | bifImportRaise {ready : State World} {events : Trace} {sop : Prim} {m f dst slot : Nat} {args : List FullBeam.Src}
      {operands : List FullSsa.Operand} {values : List FullVal} {exception : Exception} {world : World}
      {bifTrace : Trace} :
      source.fetch s.frame.point = some (.reference (.exec sop args [dst] none)) →
      args.mapM (FullBeam.Src.read s.frame.regs) = some values →
      sop.eval runtime s.currentModule s.process values =
        (Prim.callBif m f).eval runtime s.currentModule s.process values →
      LiftBranchTrace.Prefix runtime program t ready events →
      program.fetch ready.frame.point = some (.reference (.control (.callImport m f operands (.keep slot)))) →
      operands.mapM (FullSsa.Operand.read ready.frame.regs) = some values →
      s.currentModule = ready.currentModule →
      program.tables.exports m f values.length = .builtin →
      s.frame.handlers = [] → t.frame.handlers = [] →
      runtime.bifCall s.process s.currentModule m f values = (.raised exception, world, bifTrace) →
      runtime.isApply m f values.length = false →
      ContinuingSite runtime source program core s t
  /-- **A BIF call inside a `try`/`catch`**, either outcome (`matched_bif_import_caught`), or a primitive `sop`
  that runs as the call does. -/
  | bifImportCaught {ready : State World} {events : Trace} {sop : Prim} {m f dst slot : Nat}
      {args : List FullBeam.Src} {operands : List FullSsa.Operand} {values : List FullVal} {outcome : BifOutcome} {world : World}
      {bifTrace : Trace} {edge : LiftSsaExt.ExceptionTarget} {handler : Handler} {outer : List Handler} :
      source.fetch s.frame.point = some (.reference (.exec sop args [dst] none)) →
      args.mapM (FullBeam.Src.read s.frame.regs) = some values →
      sop.eval runtime s.currentModule s.process values =
        (Prim.callBif m f).eval runtime s.currentModule s.process values →
      LiftBranchTrace.Prefix runtime program t ready events →
      program.fetch ready.frame.point = some (.caughtCall (.callImport m f operands (.keep slot)) edge) →
      operands.mapM (FullSsa.Operand.read ready.frame.regs) = some values →
      s.currentModule = ready.currentModule →
      program.tables.exports m f values.length = .builtin →
      s.frame.handlers = handler :: outer → t.frame.handlers = [] →
      HandlersMeet core program handler outer edge.handler s.frame ready.frame →
      runtime.bifCall s.process s.currentModule m f values = (outcome, world, bifTrace) →
      (∀ value, outcome = .returned value → ∃ sourceRegs,
        s.frame.regs.writeMany [dst] [value] = some sourceRegs ∧
        FrameSite core (s.advance.withRegs sourceRegs).frame
          (ready.advance.withRegs (ready.frame.regs.write slot value)).frame) →
      runtime.isApply m f values.length = false →
      ContinuingSite runtime source program core s t
  /-- **A step of a `receive` that waits or looks** (`loop_rec` 23, `wait` 25, `wait_timeout` 26). The target runs
  rows with no common primitive (`recvPeek` and its branch, `recvWait`); the step is matched as
  `Top/LiftReceiveLook.lean` and `Top/LiftReceiveWait.lean` prove. -/
  | received {i : FullBeam.Instr} :
      ((∃ dst pc, i = .exec .loopRec [] [dst] (some pc)) ∨ (∃ pc, i = .wait pc) ∨ ∃ pc arg, i = .waitTimeout pc arg) →
      source.fetch s.frame.point = some (.reference i) →
      (∀ trace s', LiftGuard.sourceStep runtime source s = .next trace s' →
        ∃ raw t', ObservedSteps core runtime source program s t trace raw s' t' ∧
          EmissionSpan (LiftSsaExt.step runtime program) t raw t' ∧ StatesAgree core program s' t') →
      ContinuingSite runtime source program core s t

/-- Plain immediate faults can pass through any matched saved stack.
Source and target modes are immaterial because dispatch has failed. -/
theorem ContinuingSite.indirectFault {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t : State World}
    {values : List FullVal} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
    {sourceMode targetMode : CallMode} {exc : Exception}
    (pair : LiftIndirect.CallPair source s t values sourceMode targetMode callee call)
    (fetched : program.fetch t.frame.point = some (.reference (.control call)))
    (beamFault : LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee (.fault exc))
    (ssaFault : LiftIndirect.Resolution runtime program.tables.exports program.tables.funs values callee (.fault exc))
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (agreement : StatesAgree core program s t) :
    ContinuingSite runtime source program core s t := by
  refine .raising (beamProcess := (s.charge runtime 1).2.process) (ssaProcess := (t.charge runtime 1).2.process)
    sourceClear targetClear (pair.source_fault beamFault) (pair.target_fault fetched ssaFault) ?_ agreement.process
  simp only [LiftIndirect.Callee.faultTrace, eraseInternalEvents_append, charge_events, List.nil_append]

/-- An uncaught indirect dispatch failure exits with the same exception,
even when the source call retained a mode that production folded. -/
theorem matched_indirect_fault_exit {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t : State World}
    {values : List FullVal} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
    {sourceMode targetMode : CallMode} {exc : Exception} {trace : Trace} {final : Final}
    (pair : LiftIndirect.CallPair source s t values sourceMode targetMode callee call)
    (fetched : program.fetch t.frame.point = some (.reference (.control call)))
    (beamFault : LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee (.fault exc))
    (ssaFault : LiftIndirect.Resolution runtime program.tables.exports program.tables.funs values callee (.fault exc))
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (agreement : StatesAgree core program s t)
    (exits : LiftGuard.sourceStep runtime source s = .done trace final) :
    ∃ raw, LiftSsaExt.step runtime program t = .done raw final ∧
      eraseInternalEvents raw = eraseInternalEvents trace := by
  rw [pair.source_fault beamFault] at exits
  cases beam : (s.charge runtime 1).2.raise exc with
  | next _ _ | blocked _ _ | stuck => rw [beam] at exits; cases exits
  | done events result =>
    have ssa := paired_saved_exit agreement.saved (s.charge runtime 1).2.process (t.charge runtime 1).2.process
      exc s.frame t.frame sourceClear targetClear beam
    rw [beam, TracedStep.prepend] at exits
    cases exits
    refine ⟨callee.faultTrace runtime t values ++ events, ?_, ?_⟩
    · rw [pair.target_fault fetched ssaFault]
      change (unwind (t.charge runtime 1).2.process exc t.frame t.stack).prepend _ = _
      rw [ssa, TracedStep.prepend]
    · simp only [LiftIndirect.Callee.faultTrace, eraseInternalEvents_append, charge_events]

/-- `ContinuingSite.indirectFault` for a call both sides unwrap as `erlang:apply/2,3` into a raise
(`APPLY-VIA-CALLFUN`). -/
theorem ContinuingSite.indirectUnwrapFault {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t : State World}
    {values : List FullVal} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
    {sourceMode targetMode : CallMode} {exc : Exception} {cost : Nat} {evs : Trace}
    (pair : LiftIndirect.CallPair source s t values sourceMode targetMode callee call)
    (fetched : program.fetch t.frame.point = some (.reference (.control call)))
    (beamFault : LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee
      (.unwrapped cost evs (.fault exc)))
    (ssaFault : LiftIndirect.Resolution runtime program.tables.exports program.tables.funs values callee
      (.unwrapped cost evs (.fault exc)))
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (agreement : StatesAgree core program s t) :
    ContinuingSite runtime source program core s t := by
  refine .raising (beamProcess := ((s.charge runtime 1).2.charge runtime cost).2.process)
    (ssaProcess := ((t.charge runtime 1).2.charge runtime cost).2.process)
    sourceClear targetClear (pair.source_unwrapped_fault beamFault) (pair.target_unwrapped_fault fetched ssaFault)
    ?_ agreement.process
  simp only [eraseInternalEvents_append, charge_events, charge_events_cost, List.nil_append]

/-- `matched_indirect_fault_exit` for a call both sides unwrap as `erlang:apply/2,3` into a raise
(`APPLY-VIA-CALLFUN`). -/
theorem matched_unwrapped_fault_exit {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t : State World}
    {values : List FullVal} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
    {sourceMode targetMode : CallMode} {exc : Exception} {trace : Trace} {final : Final}
    {cost : Nat} {evs : Trace}
    (pair : LiftIndirect.CallPair source s t values sourceMode targetMode callee call)
    (fetched : program.fetch t.frame.point = some (.reference (.control call)))
    (beamFault : LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee
      (.unwrapped cost evs (.fault exc)))
    (ssaFault : LiftIndirect.Resolution runtime program.tables.exports program.tables.funs values callee
      (.unwrapped cost evs (.fault exc)))
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (agreement : StatesAgree core program s t)
    (exits : LiftGuard.sourceStep runtime source s = .done trace final) :
    ∃ raw, LiftSsaExt.step runtime program t = .done raw final ∧
      eraseInternalEvents raw = eraseInternalEvents trace := by
  rw [pair.source_unwrapped_fault beamFault] at exits
  cases beam : ((s.charge runtime 1).2.charge runtime cost).2.raise exc with
  | next _ _ | blocked _ _ | stuck => rw [beam] at exits; cases exits
  | done events result =>
    have ssa := paired_saved_exit agreement.saved ((s.charge runtime 1).2.charge runtime cost).2.process
      ((t.charge runtime 1).2.charge runtime cost).2.process exc s.frame t.frame sourceClear targetClear beam
    rw [beam, TracedStep.prepend] at exits
    cases exits
    refine ⟨((t.charge runtime 1).1 ++ (callee.events values ++
      (((t.charge runtime 1).2.charge runtime cost).1 ++ evs))) ++ events, ?_, ?_⟩
    · rw [pair.target_unwrapped_fault fetched ssaFault]
      change (unwind ((t.charge runtime 1).2.charge runtime cost).2.process exc t.frame t.stack).prepend _ = _
      rw [ssa, TracedStep.prepend]
    · simp only [eraseInternalEvents_append, charge_events, charge_events_cost]

/-- A raised synchronous tail BIF leaves all saved handlers available to
the unwinder. Its BIF event cannot trigger the normal-return cleanup. -/
theorem ContinuingSite.indirectTailBuiltinRaise {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t : State World}
    {values : List FullVal} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
    {m f : Nat} {exc : Exception} {world : World} {bifTrace : Trace}
    (pair : LiftIndirect.CallPair source s t values .tail .tail callee call)
    (exported : LiftIndirect.ExportTarget values callee m f)
    (fetched : program.fetch t.frame.point = some (.reference (.control call)))
    (beamBuiltin : source.tables.exports m f values.length = .builtin)
    (ssaBuiltin : program.tables.exports m f values.length = .builtin)
    (notApply : runtime.isApply m f values.length = false)
    (sameModule : s.currentModule = t.currentModule)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (invoked : runtime.bifCall s.process s.currentModule m f values = (.raised exc, world, bifTrace))
    (agreement : StatesAgree core program s t) :
    ContinuingSite runtime source program core s t := by
  let beamProcess := { (s.charge runtime 1).2.process with world }
  let ssaProcess := { (t.charge runtime 1).2.process with world }
  let left := (s.charge runtime 1).1 ++ (callee.events values ++ bifTrace)
  let right := (t.charge runtime 1).1 ++ (callee.events values ++ bifTrace)
  obtain ⟨sourceCall, targetCall, processes⟩ := paired_sync_bif agreement sameModule invoked
  have beam := pair.source_step.trans
    (exported.execute runtime source.tables.exports source.tables.funs s .tail)
  have ssa := LiftSsaExt.TailExportSite.step runtime program (pair.export_site exported) fetched
  rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, beamBuiltin, show (s.charge runtime 1).2.currentModule = s.currentModule from rfl,
    sourceCall] at beam
  rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, ssaBuiltin, show (t.charge runtime 1).2.currentModule = t.currentModule from rfl,
    targetCall] at ssa
  simp only [LiftIndirect.prepend_twice] at beam ssa
  change LiftGuard.sourceStep runtime source s = (({ s with process := beamProcess } : State World).raise exc).prepend left at beam
  have quiet : LiftSsaExt.builtinReturns runtime program.tables.exports (t.charge runtime 1).2 m f values =
      false := by
    simp [LiftSsaExt.builtinReturns, LiftSsaExt.resolvedReturns, notApply, ssaBuiltin, show (t.charge runtime 1).2.currentModule = t.currentModule from rfl,
      targetCall]
  rw [quiet, LiftSsaExt.Program.finishTailCall_false] at ssa
  change LiftSsaExt.step runtime program t =
    ((({ t with process := ssaProcess } : State World).raise exc).prepend right) at ssa
  exact .raising (left := left) (right := right) (beamProcess := beamProcess) (ssaProcess := ssaProcess)
    (exception := exc) sourceClear targetClear beam ssa
    (by simp only [left, right, eraseInternalEvents_append, charge_events]) processes

/-- **The steps of a call unwrapped as `erlang:apply/2,3` into a raising builtin**
(`APPLY-VIA-CALLFUN`): both sides raise the builtin's exception from the same world, behind events
that agree once runtime events are erased. -/
theorem unwrapped_builtin_raise_steps {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t : State World}
    {values xs : List FullVal} {m f cost : Nat} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
    {sourceMode targetMode : CallMode} {evs : Trace} {exc : Exception} {world : World} {bifTrace : Trace}
    (pair : LiftIndirect.CallPair source s t values sourceMode targetMode callee call)
    (fetched : program.fetch t.frame.point = some (.reference (.control call)))
    (beamLookup : LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee
      (.unwrapped cost evs (.builtin m f xs)))
    (ssaLookup : LiftIndirect.Resolution runtime program.tables.exports program.tables.funs values callee
      (.unwrapped cost evs (.builtin m f xs)))
    (sameModule : s.currentModule = t.currentModule)
    (invoked : runtime.bifCall s.process s.currentModule m f xs = (.raised exc, world, bifTrace))
    (agreement : StatesAgree core program s t) :
    let sc := (s.charge runtime 1).2.charge runtime cost
    let tc := (t.charge runtime 1).2.charge runtime cost
    let left := (s.charge runtime 1).1 ++ (callee.events values ++ (sc.1 ++ (evs ++ bifTrace)))
    let right := (t.charge runtime 1).1 ++ (callee.events values ++ (tc.1 ++ (evs ++ bifTrace)))
    LiftGuard.sourceStep runtime source s =
      (({ s with process := { sc.2.process with world } } : State World).raise exc).prepend left ∧
    LiftSsaExt.step runtime program t =
      (({ t with process := { tc.2.process with world } } : State World).raise exc).prepend right ∧
    eraseInternalEvents left = eraseInternalEvents right ∧
    { ({ sc.2.process with world } : Process World) with reds := 0 } =
      { ({ tc.2.process with world } : Process World) with reds := 0 } := by
  intro sc tc left right
  have sourceCall : runtime.callBif sc.2.process sc.2.currentModule m f xs =
      (.raised exc, { sc.2.process with world }, bifTrace) := Runtime.callBif_of_bifStep invoked
  have targetCall : runtime.callBif tc.2.process tc.2.currentModule m f xs =
      (.raised exc, { tc.2.process with world }, bifTrace) :=
    Runtime.callBif_of_bifStep (by
      change runtime.bifCall t.process t.currentModule m f xs = _
      rw [← Runtime.bifCall_reds agreement.process, ← sameModule]; exact invoked)
  -- A raising builtin does not return synchronously: the tail call is left as it ran.
  have quiet : program.tailBuiltinReturns runtime t call = false := by
    revert pair
    cases ssaLookup with
    | appliedUnwrap isApply unwraps | closureUnwrap isApply unwraps =>
      cases unwraps with
      | builtin unwrapped resolved =>
        intro pair
        cases pair <;> cases targetMode <;>
          simp_all [LiftSsaExt.Program.tailBuiltinReturns, LiftSsaExt.builtinReturns,
            LiftSsaExt.resolvedReturns, tc]
  have beam : LiftGuard.sourceStep runtime source s =
      (({ s with process := { sc.2.process with world } } : State World).raise exc).prepend left := by
    rw [pair.source_step, beamLookup.execute]
    simp only [LiftIndirect.Outcome.exec]
    rw [sourceCall]
    simp only [LiftIndirect.prepend_twice, left]
    rfl
  have ssa : LiftSsaExt.step runtime program t =
      (({ t with process := { tc.2.process with world } } : State World).raise exc).prepend right := by
    rw [pair.target_step fetched]
    have raw : callee.call runtime program.tables.exports program.tables.funs t values targetMode =
        (({ t with process := { tc.2.process with world } } : State World).raise exc).prepend right := by
      rw [ssaLookup.execute]
      simp only [LiftIndirect.Outcome.exec]
      rw [targetCall]
      simp only [LiftIndirect.prepend_twice, right]
      rfl
    cases targetMode with
    | tail =>
      change program.finishTailCall t (program.tailBuiltinReturns runtime t call) _ = _
      rw [quiet, LiftSsaExt.Program.finishTailCall_false, raw]
    | keep _ | keepMany _ => exact raw
  exact ⟨beam, ssa,
    by simp only [left, right, sc, tc, eraseInternalEvents_append, charge_events, charge_events_cost],
    congrArg (fun (p : Process World) => { p with world }) agreement.process⟩

/-- **`erlang:apply/2,3` unwrapped into a raising builtin, no handler** (`APPLY-VIA-CALLFUN`): both
sides raise the builtin's exception from the same world, through any matched saved stack. -/
theorem ContinuingSite.indirectUnwrapBuiltinRaise {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t : State World}
    {values xs : List FullVal} {m f cost : Nat} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
    {sourceMode targetMode : CallMode} {evs : Trace} {exc : Exception} {world : World} {bifTrace : Trace}
    (pair : LiftIndirect.CallPair source s t values sourceMode targetMode callee call)
    (fetched : program.fetch t.frame.point = some (.reference (.control call)))
    (beamLookup : LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee
      (.unwrapped cost evs (.builtin m f xs)))
    (ssaLookup : LiftIndirect.Resolution runtime program.tables.exports program.tables.funs values callee
      (.unwrapped cost evs (.builtin m f xs)))
    (sameModule : s.currentModule = t.currentModule)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (invoked : runtime.bifCall s.process s.currentModule m f xs = (.raised exc, world, bifTrace))
    (agreement : StatesAgree core program s t) :
    ContinuingSite runtime source program core s t := by
  obtain ⟨beam, ssa, same, process⟩ :=
    unwrapped_builtin_raise_steps pair fetched beamLookup ssaLookup sameModule invoked agreement
  exact .raising sourceClear targetClear beam ssa same process

theorem ContinuingSite.simulate_span {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t s' : State World} {trace : Trace} {width : Option Nat}
    (site : ContinuingSite runtime source program core s t width) (agreement : StatesAgree core program s t)
    (step : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ raw t', ObservedSteps core runtime source program s t trace raw s' t' ∧
      LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
      SpanWidth width (LiftSsaExt.step runtime program) t raw t' := by
  cases site with
  | placed _ supported => exact supported.simulate agreement step
  | blockLabel pending fetched =>
    obtain ⟨body, _⟩ := pending
    have ran : LiftGuard.sourceStep runtime source s = .next [] s.advance := by
      rw [LiftGuard.source_fetch_reference runtime source s fetched]
      simp [FullBeam.exec, jump, State.advance]
    rw [ran] at step
    cases step
    exact ⟨[], t, .ordinary (.next ran (.refl _)) (.refl _) rfl, .erased ⟨⟨_, fetched⟩, rfl⟩,
      ⟨.inl ⟨body⟩, agreement.saved, agreement.process⟩, .nil _⟩
  | landingLabel pending caught atLabel fetched =>
    have ran : LiftGuard.sourceStep runtime source s = .next [] s.advance := by
      rw [LiftGuard.source_fetch_reference runtime source s fetched]
      simp [FullBeam.exec, jump, State.advance]
    rw [ran] at step
    cases step
    obtain ⟨_, lands⟩ := agreement.caught_landing caught
    obtain ⟨beam, ssa, raised, sourceCaught, targetCaught, kind, _, targetPc, targetClear⟩ := pending
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (sourceCaught.symm.trans caught))
    have passed : CaughtLanding core program s.advance.frame t.frame :=
      ⟨⟨beam, ssa, raised, sourceCaught, targetCaught, kind, .inr (by simp [State.advance, State.atPc, atLabel]),
        targetPc, targetClear⟩, fun beam' ssa' exc exc' left right =>
          (lands beam' ssa' exc exc' left right).of_same rfl rfl rfl rfl⟩
    exact ⟨[], t, .ordinary (.next ran (.refl _)) (.refl _) rfl, .erased ⟨⟨_, fetched⟩, rfl⟩,
      ⟨.inr (.inl passed), agreement.saved, agreement.process⟩, .nil _⟩
  | protectedCall site clear saved callee =>
    obtain ⟨ran, raw, final, matched, span, next⟩ := matched_protected_call_from_entry site clear agreement saved callee
    rw [ran] at step
    cases step
    exact ⟨raw, final, matched, .emitted span, next, trivial⟩
  | protectedBuiltin site fetched sameModule sourceBuiltin targetBuiltin sourceHandler clear kind invoked resume =>
    obtain ⟨_, targetFinish, ran, matched, span, next⟩ := matched_protected_builtin site fetched agreement sameModule
      sourceBuiltin targetBuiltin sourceHandler clear kind invoked resume
    rw [ran] at step
    cases step
    exact ⟨_, targetFinish, matched, .emitted span, next, trivial⟩
  | indirectTailBuiltin pair exported fetched sourceBuiltin targetBuiltin sameModule invoked notApply =>
    obtain ⟨raw, finish, observed, span, agrees⟩ :=
      matched_indirect_tail_builtin pair exported fetched sourceBuiltin targetBuiltin notApply sameModule invoked
        agreement step
    exact ⟨raw, finish, observed, .emitted span, agrees, trivial⟩
  | indirectUnwrapTailBuiltin pair fetched beamLookup ssaLookup sameModule invoked =>
    obtain ⟨raw, finish, observed, span, agrees⟩ :=
      matched_unwrapped_tail_builtin pair fetched beamLookup ssaLookup sameModule invoked agreement step
    exact ⟨raw, finish, observed, .emitted span, agrees, trivial⟩
  | indirectCaughtFault pair fetched beam ssa active clear kind =>
    obtain ⟨raw, finish, observed, span, agrees⟩ :=
      matched_indirect_caught_fault pair fetched beam ssa active clear kind agreement step
    exact ⟨raw, finish, observed, .emitted span, agrees, trivial⟩
  | indirectUnwrapCaughtFault pair fetched beam ssa active clear kind =>
    obtain ⟨raw, finish, observed, span, agrees⟩ :=
      matched_unwrapped_caught_fault pair fetched beam ssa active clear kind agreement step
    exact ⟨raw, finish, observed, .emitted span, agrees, trivial⟩
  | builtinRaise site fetched sameModule sourceBuiltin targetBuiltin sourceClear targetClear invoked =>
    obtain ⟨raw, finish, observed, span, agrees⟩ := matched_unprotected_builtin_raise site fetched
      agreement sameModule sourceBuiltin targetBuiltin sourceClear targetClear invoked step
    exact ⟨raw, finish, observed, .emitted span, agrees, trivial⟩
  | raiseSite beam ssa =>
    obtain ⟨raw, finish, observed, span, agrees⟩ := matched_raise_site beam ssa agreement step
    exact ⟨raw, finish, observed, .emitted span, agrees, trivial⟩
  | raising sourceClear targetClear beamFault ssaFault visible process =>
    obtain ⟨raw, finish, observed, span, agrees⟩ :=
      matched_saved_raise agreement sourceClear targetClear beamFault ssaFault visible process step
    exact ⟨raw, finish, observed, .emitted span, agrees, trivial⟩
  | tryLanding head caught targetCaught sameKind slotEq kind sourceAt targetAt written destination =>
    obtain ⟨raw, _, targetFinish, ran, matched, span, next⟩ :=
      matched_try_trampoline agreement head caught targetCaught sameKind slotEq kind sourceAt targetAt written destination
    rw [ran] at step
    cases step
    exact ⟨raw, targetFinish, matched, .emitted span, next, trivial⟩
  | catchLanding head caught targetCaught sameKind slotEq kind sourceAt targetAt jumpAt arguments tail destination =>
    obtain ⟨raw, _, targetFinish, ran, matched, span, next⟩ :=
      matched_catch_trampoline agreement head caught targetCaught sameKind slotEq kind
        sourceAt targetAt jumpAt arguments tail destination
    rw [ran] at step
    cases step
    exact ⟨raw, targetFinish, matched, .emitted span, next, trivial⟩
  | piece _ simulated => exact simulated _ _ step
  | nifLoaded _ simulated =>
    obtain ⟨raw, finish, observed, span, agrees⟩ := simulated _ _ step
    exact ⟨raw, finish, observed, .emitted span, agrees, trivial⟩
  | matched _ _ simulated =>
    obtain ⟨raw, finish, observed, span, agrees⟩ := simulated _ _ step
    exact ⟨raw, finish, observed, .emitted span, agrees, trivial⟩
  | importTailBuiltin sourceAt sourceRead targetAt targetRead sourceBuiltin targetBuiltin sameModule invoked
      notApply =>
    obtain ⟨raw, finish, observed, span, agrees⟩ :=
      matched_tail_builtin (import_tail_source sourceAt sourceRead) (.imported _ targetRead) targetAt
        sourceBuiltin targetBuiltin notApply sameModule invoked agreement step
    exact ⟨raw, finish, observed, .emitted span, agrees, trivial⟩
  | bifImportRaise sourceAt sourceRead runs setup targetAt targetRead sameModule targetBuiltin sourceClear targetClear
      invoked notApply =>
    obtain ⟨raw, finish, observed, span, agrees⟩ := matched_bif_import_raise sourceAt sourceRead runs setup targetAt
      targetRead agreement sameModule targetBuiltin notApply sourceClear targetClear invoked step
    exact ⟨raw, finish, observed, .emitted span, agrees, trivial⟩
  | bifImportCaught sourceAt sourceRead runs setup targetAt targetRead sameModule targetBuiltin sourceHandler
      targetClear kind invoked resume notApply =>
    obtain ⟨_, next, ran, observed, span, agrees⟩ := matched_bif_import_caught sourceAt sourceRead runs
      setup targetAt targetRead agreement sameModule targetBuiltin notApply sourceHandler targetClear kind invoked resume
    rw [ran] at step
    cases step
    exact ⟨_, next, observed, .emitted span, agrees, trivial⟩
  | received _ _ simulated =>
    obtain ⟨raw, finish, observed, span, agrees⟩ := simulated _ _ step
    exact ⟨raw, finish, observed, .emitted span, agrees, trivial⟩

theorem ContinuingSite.simulate {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t s' : State World} {trace : Trace} {width : Option Nat}
    (site : ContinuingSite runtime source program core s t width) (agreement : StatesAgree core program s t)
    (step : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ raw t', ObservedSteps core runtime source program s t trace raw s' t' ∧
      StatesAgree core program s' t' := by
  obtain ⟨raw, t', observed, _, related, _⟩ := site.simulate_span agreement step
  exact ⟨raw, t', observed, related⟩

/-- A single paired induction for all successfully projected target programs.
Each local segment starts and ends at the actual states of the source run. -/
theorem continuing_trace {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {external : Exports} {target : LiftSsaExt.Program}
    {s t finish : State World} {events : Trace}
    (_projected : LiftSsaExt.program core external funIndex = some target)
    (agreement : StatesAgree core target s t)
    (run : Steps (LiftGuard.sourceStep runtime source) s events finish)
    (localSimulation : ∀ s t s' tr, StatesAgree core target s t →
      LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source target s t tr raw s' t' ∧
        StatesAgree core target s' t') :
    ∃ raw targetFinish, Steps (LiftSsaExt.step runtime target) t raw targetFinish ∧
      ObservedSteps core runtime source target s t events raw finish targetFinish ∧
      StatesAgree core target finish targetFinish := by
  induction run generalizing t with
  | refl => exact ⟨[], t, .refl _, .ordinary (.refl _) (.refl _) rfl, agreement⟩
  | next one _ ih =>
    obtain ⟨first, next, matched, nextAgreement⟩ := localSimulation _ _ _ _ agreement one
    obtain ⟨rest, targetFinish, rawSuffix, suffix, endAgreement⟩ := ih nextAgreement
    exact ⟨first ++ rest, targetFinish, matched.runs.2.append rawSuffix,
      matched.append suffix, endAgreement⟩

/-- The same induction carries decoded register and control sites,
protected continuations, unwinds, and linked landing segments. -/
theorem continuing_local_trace {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {external : Exports} {target : LiftSsaExt.Program}
    {s t finish : State World} {events : Trace}
    (projected : LiftSsaExt.program core external funIndex = some target)
    (agreement : StatesAgree core target s t)
    (run : Steps (LiftGuard.sourceStep runtime source) s events finish)
    (coverage : ∀ s t s' tr, StatesAgree core target s t →
      LiftGuard.sourceStep runtime source s = .next tr s' →
      ContinuingSite runtime source target core s t) :
    ∃ raw targetFinish, Steps (LiftSsaExt.step runtime target) t raw targetFinish ∧
      ObservedSteps core runtime source target s t events raw finish targetFinish ∧
      StatesAgree core target finish targetFinish := by
  refine continuing_trace projected agreement run ?_
  intro s t s' tr agreement step
  exact (coverage s t s' tr agreement step).simulate agreement step

end BeamcProofs.Sim.BeamToSsa.LiftMixed
