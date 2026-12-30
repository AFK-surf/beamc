import BeamcProofs.Sim.BeamToSsa.LiftFunction
import BeamcProofs.Sim.BeamToSsa.LiftRegisters
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.Opt.Extracted.ProgramSimulation
import BeamcProofs.Opt.Extracted.LiftControl

namespace BeamcProofs.Sim.BeamToSsa.LiftCfgSim

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput lift_function)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.FullPassSound.Gvn (ReferenceFunctionCode)

private abbrev Cursor := FnLift × Usize

def blockBody (input : LiftInput) (block : Usize) (cursor : Cursor) :=
  FnLift.lift_block_loop2.body input.atoms input.extra input.m input.mc input.lits block
    cursor.1 cursor.2

/-- A continuing emission changes the cursor by the width reported by the
production dispatcher, including any extra encoded operands it consumed. -/
inductive EmissionSteps (input : LiftInput) (block : Usize) (start : Cursor) : Cursor → Prop
  | refl : EmissionSteps input block start start
  | next {before after : Cursor} {skip : Usize} :
      EmissionSteps input block start before →
      blockBody input block before = ok (cont after) →
      FnLift.lift_instr before.1 input before.2 block = ok (.Ok skip, after.1) →
      after.2.val = before.2.val + 1 + skip.val →
      EmissionSteps input block start after

theorem EmissionSteps.first {input : LiftInput} {block : Usize} {start finish : Cursor}
    (steps : EmissionSteps input block start finish) :
    finish = start ∨ ∃ (next : Cursor) (skip : Usize),
      blockBody input block start = ok (cont next) ∧
      FnLift.lift_instr start.1 input start.2 block = ok (.Ok skip, next.1) ∧
      next.2.val = start.2.val + 1 + skip.val ∧ EmissionSteps input block next finish := by
  induction steps with
  | refl => exact .inl rfl
  | @next before after skip path loopStep dispatch width ih =>
    rcases ih with rfl | ⟨next, consumed, first, instruction, advanced, tail⟩
    · exact .inr ⟨after, skip, loopStep, dispatch, width, .refl⟩
    · exact .inr ⟨next, consumed, first, instruction, advanced, .next tail loopStep dispatch width⟩

/-- Once an instruction closes the current SSA block, the real emitter
finishes instead of executing another dispatcher arm. -/
theorem blockBody_closed {input : LiftInput} {block : Usize} {cursor : Cursor}
    (closed : cursor.1.cur = none) :
    blockBody input block cursor = (do
      let _ ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) cursor.1.bend block
      ok (done (.Ok (), cursor.1))) := by
  simp [blockBody, FnLift.lift_block_loop2.body, closed, core.option.Option.is_some]

theorem EmissionSteps.closed {input : LiftInput} {block : Usize} {start finish : Cursor}
    (steps : EmissionSteps input block start finish) (closed : start.1.cur = none) : finish = start := by
  rcases steps.first with done | ⟨_, _, first, _, _, _⟩
  · exact done
  · rw [blockBody_closed closed] at first
    obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp first
    cases Result.ok_injective impossible

private theorem continue_dispatch {input : LiftInput} {block : Usize} {before after : Cursor}
    (run : blockBody input block before = ok (cont after)) :
    ∃ skip, FnLift.lift_instr before.1 input before.2 block = ok (.Ok skip, after.1) ∧
      after.2.val = before.2.val + 1 + skip.val := by
  rcases before with ⟨state, index⟩
  rcases after with ⟨final, nextIndex⟩
  unfold blockBody FnLift.lift_block_loop2.body at run
  obtain ⟨stop, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · cases current : state.cur
    · simp [current, core.option.Option.is_some] at run
    · simp only [current, core.option.Option.is_some] at run
      obtain ⟨⟨outcome, updated⟩, dispatch, run⟩ := (bind_eq_ok _ _ _).mp run
      cases outcome with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok skip =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue skip)) _ = _ at run
        rw [bind_ok] at run
        obtain ⟨width, widthRun, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨next, indexRun, run⟩ := (bind_eq_ok _ _ _).mp run
        have same : (updated, next) = (final, nextIndex) := by simpa using run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
        have widthEq := UScalar.add_equiv 1#usize skip
        have nextEq := UScalar.add_equiv index width
        rw [widthRun] at widthEq
        rw [indexRun] at nextEq
        refine ⟨skip, ?_, ?_⟩
        · simpa using dispatch
        · simp at widthEq nextEq
          change next.val = index.val + 1 + skip.val
          omega
  · cases current : state.cur
    · simp [current, core.option.Option.is_some] at run
    · simp only [current, core.option.Option.is_some] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      split at run
      · simp [bind_eq_ok] at run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        split at run
        · simp [bind_eq_ok] at run
        · obtain ⟨resolution, _, run⟩ := (bind_eq_ok _ _ _).mp run
          cases resolution <;> simp [core.result.Result.Insts.CoreOpsTry.branch, bind_eq_ok] at run

/-- A successful real block loop determines the finite sequence of dispatcher
calls it ran, followed by its real fall-through or closed-block transition. -/
theorem block_loop_emission {input : LiftInput} {block : Usize} {start : Cursor} {emitted : FnLift}
    (run : FnLift.lift_block_loop2 start.1 input.atoms input.extra input.m input.mc input.lits
      block start.2 = ok (.Ok (), emitted)) :
    ∃ finish, EmissionSteps input block start finish ∧
      blockBody input block finish = ok (done (.Ok (), emitted)) := by
  let invariant (cursor : Cursor) := EmissionSteps input block start cursor
  let post (out : core.result.Result Unit CompileError × FnLift) :=
    ∃ finish, invariant finish ∧ blockBody input block finish = ok (done out)
  apply BeamcProofs.Opt.Escape.loop_success (blockBody input block) invariant post
    ?_ ?_ start _ .refl run
  · intro before after emittedSteps step
    obtain ⟨skip, dispatch, advanced⟩ := continue_dispatch step
    exact .next emittedSteps step dispatch advanced
  · intro finish result emittedSteps last
    exact ⟨finish, emittedSteps, last⟩

/-- The extracted block entry point initializes its register bindings and
then executes the actual finite sequence of instruction emissions. -/
theorem block_emission {state emitted : FnLift} {input : LiftInput} {block : Usize}
    (run : FnLift.lift_block state input block = ok (.Ok (), emitted)) :
    ∃ start finish : Cursor, EmissionSteps input block start finish ∧
      blockBody input block finish = ok (done (.Ok (), emitted)) := by
  unfold FnLift.lift_block at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, run⟩ :=
    (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨startIndex, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨finish, emissions, last⟩ :=
    block_loop_emission (input := input) (start := (_, startIndex)) run
  exact ⟨_, finish, emissions, last⟩

def functionBody (input : LiftInput) (bound : Usize) (cursor : Cursor) :=
  FnLift.lift_all_loop2.body input.atoms input.extra input.m.name input.m.atoms
    input.m.exports input.m.imports input.m.funs input.m.literals input.m.records
    input.m.lines input.m.type_chunk input.m.code input.m.max_opcode input.m.label_count
    input.m.function_count input.m.locals input.m.strings input.m.line_files input.m.meta_chunk
    input.m.attr_chunk input.m.cinf_chunk input.m.on_load input.m.nifs input.m.code_format
    input.mc input.lits bound cursor.1 cursor.2

/-- The function emitter visits the scheduled BEAM blocks in order. Each
non-skipped row carries the finite trace of the real block emitter. -/
inductive FunctionEmissionSteps (input : LiftInput) (start : Cursor) : Cursor → Prop
  | refl : FunctionEmissionSteps input start start
  | skip {state : FnLift} {b next : Usize} :
    FunctionEmissionSteps input start (state, b) →
    state.ssa_of.val[b.val]? = some BeamcCore.Lift.ssa.program.NONE →
    next.val = b.val + 1 →
    FunctionEmissionSteps input start (state, next)
  | emit {state emitted : FnLift} {b next : Usize} :
    FunctionEmissionSteps input start (state, b) →
    (∃ id, state.ssa_of.val[b.val]? = some id ∧ id ≠ BeamcCore.Lift.ssa.program.NONE) →
    FnLift.lift_block state input b = ok (.Ok (), emitted) →
    next.val = b.val + 1 →
    FunctionEmissionSteps input start (emitted, next)

theorem function_loop_emission {input : LiftInput} {start : FnLift} {bound : Usize}
    {emitted : FnLift}
    (run : loop (functionBody input bound) (start, 0#usize) = ok (.Ok (), emitted)) :
    FunctionEmissionSteps input (start, 0#usize) (emitted, bound) := by
  let inv (cursor : Cursor) := FunctionEmissionSteps input (start, 0#usize) cursor ∧ cursor.2.val ≤ bound.val
  let post (out : core.result.Result Unit CompileError × FnLift) :=
    match out.1 with
    | .Err _ => True
    | .Ok _ => FunctionEmissionSteps input (start, 0#usize) (out.2, bound)
  apply BeamcProofs.Opt.Escape.loop_success (functionBody input bound) inv post
    ?_ ?_ _ _ ⟨.refl, by simp⟩ run
  · rintro ⟨state, b⟩ next ⟨steps, bounded⟩ one
    simp only [functionBody, FnLift.lift_all_loop2.body] at one
    split at one
    · rename_i within
      have fits : b.val < bound.val := within
      obtain ⟨row, rowAt, one⟩ := (bind_eq_ok _ _ _).mp one
      split at one
      · rename_i available
        obtain ⟨⟨out, current⟩, emitted, one⟩ := (bind_eq_ok _ _ _).mp one
        cases out with
        | Ok value =>
          cases value
          change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at one
          rw [bind_ok] at one
          obtain ⟨index, count, one⟩ := (bind_eq_ok _ _ _).mp one
          have nextEq : (current, index) = next := by simpa using one
          subst next
          have advances := BeamcProofs.Ssa.add1_ok _ _ count
          obtain ⟨inside, selected⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ rowAt
          have present : row ≠ BeamcCore.Lift.ssa.program.NONE := by simpa using available
          exact ⟨.emit steps ⟨row, (List.getElem?_eq_getElem inside).trans (congrArg some selected.symm),
            present⟩ emitted advances, by simp only [advances]; omega⟩
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at one
      · rename_i unavailable
        have rowEq : row = BeamcCore.Lift.ssa.program.NONE :=
          UScalar.eq_of_val_eq (by simpa using unavailable)
        subst row
        obtain ⟨index, count, one⟩ := (bind_eq_ok _ _ _).mp one
        have nextEq : (state, index) = next := by simpa using one
        subst next
        obtain ⟨inside, selected⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ rowAt
        have advances := BeamcProofs.Ssa.add1_ok _ _ count
        exact ⟨.skip steps ((List.getElem?_eq_getElem inside).trans (congrArg some selected.symm))
          advances, by simp only [advances]; omega⟩
    · simp at one
  · rintro ⟨state, b⟩ out ⟨steps, bounded⟩ one
    simp only [functionBody, FnLift.lift_all_loop2.body] at one
    split at one
    · obtain ⟨_, _, one⟩ := (bind_eq_ok _ _ _).mp one
      split at one
      · obtain ⟨⟨result, current⟩, _, one⟩ := (bind_eq_ok _ _ _).mp one
        cases result with
        | Ok _ => simp [core.result.Result.Insts.CoreOpsTry.branch, bind_eq_ok] at one
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at one
          cases one
          exact True.intro
      · simp [bind_eq_ok] at one
    · rename_i ending
      have same : (core.result.Result.Ok (), state) = out := by simpa using one
      subst out
      have sameIndex : b = bound := UScalar.eq_of_val_eq
        (Nat.le_antisymm bounded (Nat.le_of_not_gt ending))
      subst b
      exact steps

/-- A successful production function emission consists of its actual
initialized entry followed by a finite walk of the scheduled block rows. -/
theorem function_emissions {state emitted : FnLift} {input : LiftInput}
    (run : FnLift.lift_all state input = ok (.Ok (), emitted)) :
    ∃ (start : FnLift), FunctionEmissionSteps input (start, 0#usize) (emitted, alloc.vec.Vec.len state.bstart) := by
  unfold FnLift.lift_all at run
  simp only [lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, run⟩ :=
    (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨target, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases target with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok edge =>
    obtain ⟨_, _⟩ := edge
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    change loop (functionBody input (alloc.vec.Vec.len state.bstart)) (_, 0#usize) = _ at run
    exact ⟨_, function_loop_emission run⟩

private theorem collect_arguments_in_order {regs : Slice (Option ssa.ValId)}
    {parameters : Slice U32} {arguments : alloc.vec.Vec ssa.ValId}
    (run : ssa.lift.collect_edge_args regs parameters none = ok (some arguments)) :
    arguments.val.length = parameters.val.length ∧
      ∀ (i : Nat) register value, parameters.val[i]? = some register →
        arguments.val[i]? = some value → regs.val[register.val]? = some (some value) := by
  unfold ssa.lift.collect_edge_args at run
  obtain ⟨⟨written, missing⟩, collected, run⟩ := (bind_eq_ok _ _ _).mp run
  cases missing
  case true => cases Result.ok_injective run
  case false =>
    obtain rfl := Option.some.inj (Result.ok_injective run)
    let body (cursor : alloc.vec.Vec ssa.ValId × Usize × Bool) :=
      ssa.lift.collect_edge_args_loop.body regs parameters none cursor.1 cursor.2.1 cursor.2.2
    let aligned (values : alloc.vec.Vec ssa.ValId) :=
      ∀ (i : Nat) register value, parameters.val[i]? = some register →
        values.val[i]? = some value → regs.val[register.val]? = some (some value)
    let inv (cursor : alloc.vec.Vec ssa.ValId × Usize × Bool) :=
      cursor.2.1.val ≤ parameters.val.length ∧
      (cursor.2.2 = false → cursor.1.val.length = cursor.2.1.val ∧ aligned cursor.1)
    let post (out : alloc.vec.Vec ssa.ValId × Bool) :=
      out.2 = false → out.1.val.length = parameters.val.length ∧ aligned out.1
    change loop body _ = _ at collected
    have complete : post (written, false) :=
      BeamcProofs.Opt.Escape.loop_success body inv post ?_ ?_
        (alloc.vec.Vec.with_capacity ssa.ValId (Slice.len parameters), 0#usize, false) (written, false) (by
        simp [inv, aligned, alloc.vec.Vec.with_capacity]) collected
    exact complete rfl
    · rintro ⟨values, k, missing⟩ next ⟨bounded, prefixAligned⟩ one
      simp only [body, ssa.lift.collect_edge_args_loop.body] at one
      by_cases inside : k < Slice.len parameters
      · rw [ite_eq_left inside] at one
        cases missing
        · simp only [Bool.false_eq_true, ite_false] at one
          obtain ⟨reg, paramRead, one⟩ := (bind_eq_ok _ _ _).mp one
          obtain ⟨value, valueRead, one⟩ := (bind_eq_ok _ _ _).mp one
          have indexRead : Slice.index_usize regs (UScalar.cast .Usize reg) = ok value := by
            split at valueRead <;> simpa only [lift, bind_ok] using valueRead
          obtain ⟨rInside, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ indexRead
          obtain ⟨⟨values', missing'⟩, added, one⟩ := (bind_eq_ok _ _ _).mp one
          obtain ⟨nextIndex, advance, one⟩ := (bind_eq_ok _ _ _).mp one
          obtain rfl := ControlFlow.cont.inj (Result.ok_injective one)
          have step := BeamcProofs.Ssa.add1_ok _ _ advance
          have kInside : k.val < parameters.val.length := by simpa using inside
          refine ⟨by change nextIndex.val ≤ parameters.val.length; omega, ?_⟩
          intro hasValue
          change missing' = false at hasValue
          subst missing'
          cases rVal : regs.val[(UScalar.cast .Usize reg).val] with
          | none =>
            have impossible : ok (values, true) = ok (values', false) := by simpa only [rVal] using added
            cases (Prod.mk.inj (Result.ok_injective impossible)).2
          | some actual =>
            simp only [rVal] at added
            obtain ⟨newValues, pushed, finished⟩ := (bind_eq_ok _ _ _).mp added
            have equal := (Prod.mk.inj (Result.ok_injective finished)).1
            subst newValues
            have shape := BeamcProofs.Ssa.push_ok _ _ _ pushed
            obtain ⟨width, earlier⟩ := prefixAligned rfl
            change values.val.length = k.val at width
            refine ⟨by simp [shape, width, step], ?_⟩
            intro i parameter chosen paramAt argAt
            change values'.val[i]? = some chosen at argAt
            by_cases prior : i < k.val
            · rw [shape, List.getElem?_append_left (by omega)] at argAt
              exact earlier i parameter chosen paramAt argAt
            · have atK : i = k.val := by
                have existsAt := (List.getElem?_eq_some_iff.mp argAt).1
                rw [shape, List.length_append, List.length_singleton, width] at existsAt
                omega
              subst i
              obtain ⟨inParams, atParam⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ paramRead
              have sameParam : reg = parameter := by
                simpa only [List.getElem?_eq_getElem inParams, ← atParam, Option.some.injEq] using paramAt
              subst parameter
              rw [shape, ← width, List.getElem?_append_right (Nat.le_refl _)] at argAt
              have sameValue : actual = chosen := by simpa using argAt
              subst chosen
              rw [← BeamcProofs.Ssa.cast_usize reg, List.getElem?_eq_getElem rInside, rVal]
        · simp at one
      · rw [ite_eq_right inside] at one
        cases Result.ok_injective one
    · rintro ⟨values, k, missing⟩ out ⟨bounded, alignedPrefix⟩ one
      simp only [body, ssa.lift.collect_edge_args_loop.body] at one
      by_cases inside : k < Slice.len parameters
      · rw [ite_eq_left inside] at one
        cases missing
        · simp [bind_eq_ok] at one
        · obtain rfl := ControlFlow.done.inj (Result.ok_injective one)
          intro impossible
          cases impossible
      · rw [ite_eq_right inside] at one
        obtain rfl := ControlFlow.done.inj (Result.ok_injective one)
        intro available
        obtain ⟨currentWidth, property⟩ := alignedPrefix available
        have complete : parameters.val.length ≤ k.val := by simpa using inside
        exact ⟨currentWidth.trans (Nat.le_antisymm bounded complete), property⟩

/-- The production edge collector selects the current SSA binding of every
parameter register in its recorded order. -/
theorem lifted_edge_arguments {state : FnLift} {input : LiftInput} {block index : Usize}
    {arguments : alloc.vec.Vec ssa.ValId}
    (run : FnLift.edge_args state input block none index = ok (.Ok arguments)) :
    ∃ registers : alloc.vec.Vec U32,
      state.param_regs.val[block.val]? = some registers ∧ arguments.val.length = registers.val.length ∧
      ∀ (i : Nat) register value, registers.val[i]? = some register →
        arguments.val[i]? = some value → state.regs.val[register.val]? = some (some value) := by
  unfold FnLift.edge_args at run
  obtain ⟨registers, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨values, collected, run⟩ := (bind_eq_ok _ _ _).mp run
  cases values with
  | none =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  | some values =>
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    obtain ⟨inside, atRow⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ indexed
    exact ⟨registers, (List.getElem?_eq_getElem inside).trans (congrArg some atRow.symm),
      by simpa only [BeamcProofs.Ssa.deref_val] using collect_arguments_in_order collected⟩

/-- A lifted and installed function has a concrete source for each retained
block and its final code. The reference layout comes from the actual program
projection, and the uncompacted rows come from the actual function emission. -/
theorem linked_function_emission {prog : BeamcCore.Lift.beam.BeamProgram}
    {ctx : BeamcCore.Lift.ssa.program.ProgCtx} {lits : Slice ssa.LitNode}
    {id : ssa.FuncId} {f : ssa.SsaFunction} {newLits : alloc.vec.Vec ssa.LitNode}
    {p : ssa.SsaProgram} {external : Exports} {code : FullSsa.Program}
    (lifted : lift_function prog ctx lits id = ok (.Ok (f, newLits)))
    (installed : f ∈ p.functions.val) (projected : CoreToFullSsa.program (funIndex := none) p external = some code) :
    ∃ (ready emitted : FnLift) (input : LiftInput) (base : Nat)
      (linked : ReferenceFunctionCode code f base),
      FnLift.lift_all ready input = ok (.Ok (), emitted) ∧
      ssa.verify.compact_and_mark_loops_core emitted.blocks = ok (.Ok f.blocks) ∧
      linked.link = CoreToFullSsa.programLink (funIndex := none) p := by
  obtain ⟨_, m, mc, _, _, _, _, _, _, _, _, _, _, ready, emitted, _, emittedRun, compacted, _, _⟩ :=
    LiftFunction.lift_function_emission lifted
  obtain ⟨base, linked, _, link⟩ := BeamcProofs.Opt.FullPassSound.Gvn.linked_reference_function
    projected installed
  exact ⟨ready, emitted, ⟨alloc.vec.Vec.deref ctx.atoms.names, ctx.extra, m, mc, lits⟩, base,
    linked, emittedRun, compacted, link⟩

theorem retained_header_instruction {instructions : List ssa.SsaInstr}
    {index : Nat} {instruction : ssa.SsaInstr}
    (header : Bool) (read : instructions[index]? = some instruction) :
    ∃ shift ≤ 1, (LiftCompaction.headerInstructions header instructions)[index + shift]? =
      some instruction ∧
      (LiftCompaction.headerInstructions header instructions).length = instructions.length + shift := by
  cases header
  · exact ⟨0, by omega, by simpa [LiftCompaction.headerInstructions] using read, by simp
      [LiftCompaction.headerInstructions]⟩
  · cases instructions with
    | nil => simp at read
    | cons first rest =>
      cases first
      all_goals first
        | exact ⟨0, by omega, by simpa [LiftCompaction.headerInstructions] using read,
            by simp [LiftCompaction.headerInstructions]⟩
        | exact ⟨1, by omega, by simpa [LiftCompaction.headerInstructions] using read,
            by simp [LiftCompaction.headerInstructions]⟩

/-- Compaction keeps the final boolean-producing instruction adjacent to
its terminator, even when it inserts a reduction check at the block head. -/
theorem compacted_guard_block {blocks output : alloc.vec.Vec ssa.SsaBlock}
    (fits : blocks.val.length < ssa.verify.NONE.val)
    (compacted : ssa.verify.compact_and_mark_loops_core blocks = ok (.Ok output))
    {blockIndex instrIndex : Nat} {original : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {condition : ssa.ValId} {yes no : ssa.BlockId} {yesArgs noArgs : alloc.vec.Vec ssa.ValId}
    (row : blocks.val[blockIndex]? = some original)
    (reached : LiftReachability.Reachable blocks blockIndex)
    (read : original.instrs.val[instrIndex]? = some instruction)
    (last : instrIndex + 1 = original.instrs.val.length)
    (noEdge : ssa.verify.instr_edge instruction = ok none)
    (branch : original.term = .Branch condition yes yesArgs no noArgs) :
    ∃ (dense yesDense noDense : U32) (final : ssa.SsaBlock) (index : Nat),
      output.val[dense.val]? = some final ∧
      final.instrs.val[index]? = some instruction ∧ index + 1 = final.instrs.val.length ∧
      final.term = .Branch condition yesDense yesArgs noDense noArgs := by
  obtain ⟨_, _, _, _, _, _, _, _, retained⟩ := LiftLayout.compacted_retained_block fits compacted
  obtain ⟨dense, moved, final, header, _, _, remapped, atFinal, _, _, term, body⟩ :=
    retained blockIndex original row reached
  have branchRemap := remapped.2.2.2
  rw [branch] at branchRemap
  obtain ⟨yesDense, noDense, _, _, movedTerm⟩ := LiftEdges.remap_branch branchRemap
  obtain ⟨width, rows⟩ := LiftEdges.remap_instructions remapped.2.2.1
  obtain ⟨updated, atMoved, same⟩ := rows instrIndex instruction read
  rcases same.1 with ⟨_, rfl⟩ | ⟨old, _, oldEdge, _, _⟩
  · obtain ⟨shift, _, preserved, shiftedWidth⟩ := retained_header_instruction header atMoved
    rw [← body] at preserved shiftedWidth
    exact ⟨dense, yesDense, noDense, final, instrIndex + shift, atFinal, preserved, by omega,
      term.trans movedTerm⟩
  · rw [noEdge] at oldEdge
    cases Result.ok_injective oldEdge

/-- The retained instruction's real PC accounts for a possibly inserted
reduction check. An instruction with no failure edge survives unchanged. -/
theorem compacted_instruction {blocks output : alloc.vec.Vec ssa.SsaBlock}
    (fits : blocks.val.length < ssa.verify.NONE.val)
    (compacted : ssa.verify.compact_and_mark_loops_core blocks = ok (.Ok output))
    {blockIndex instrIndex : Nat} {original : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (row : blocks.val[blockIndex]? = some original)
    (reached : LiftReachability.Reachable blocks blockIndex)
    (read : original.instrs.val[instrIndex]? = some instruction)
    (noEdge : ssa.verify.instr_edge instruction = ok none) :
    ∃ (dense : U32) (final : ssa.SsaBlock) (shift : Nat),
      output.val[dense.val]? = some final ∧ shift ≤ 1 ∧
      final.instrs.val[instrIndex + shift]? = some instruction := by
  obtain ⟨_, _, _, _, _, _, _, _, retained⟩ := LiftLayout.compacted_retained_block fits compacted
  obtain ⟨dense, moved, final, header, _, _, remapped, atFinal, _, _, _, body⟩ :=
    retained blockIndex original row reached
  obtain ⟨_, rows⟩ := LiftEdges.remap_instructions remapped.2.2.1
  obtain ⟨updated, atMoved, same⟩ := rows instrIndex instruction read
  rcases same.1 with ⟨_, rfl⟩ | ⟨old, _, oldEdge, _, _⟩
  · obtain ⟨shift, bound, preserved, _⟩ := retained_header_instruction header atMoved
    rw [← body] at preserved
    exact ⟨dense, final, shift, atFinal, bound, preserved⟩
  · rw [noEdge] at oldEdge
    cases Result.ok_injective oldEdge

/-- The same unchanged instruction is present at its effective PC in the
reference whole-program projection. -/
theorem compacted_instruction_position {p : ssa.SsaProgram} {code : FullSsa.Program}
    {external : Exports} {f : ssa.SsaFunction} {blocks : alloc.vec.Vec ssa.SsaBlock}
    (installed : f ∈ p.functions.val) (projected : CoreToFullSsa.program (funIndex := none) p external = some code)
    (fits : blocks.val.length < ssa.verify.NONE.val)
    (compacted : ssa.verify.compact_and_mark_loops_core blocks = ok (.Ok f.blocks))
    {blockIndex instrIndex : Nat} {original : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (row : blocks.val[blockIndex]? = some original)
    (reached : LiftReachability.Reachable blocks blockIndex)
    (read : original.instrs.val[instrIndex]? = some instruction)
    (noEdge : ssa.verify.instr_edge instruction = ok none) :
    ∃ (base : Nat) (dense : U32) (final : ssa.SsaBlock) (shift : Nat)
      (entry : List ssa.ValId) (target : FullSsa.Block),
      f.blocks.val[dense.val]? = some final ∧ shift ≤ 1 ∧
      final.instrs.val[instrIndex + shift]? = some instruction ∧
      CoreToFullSsa.instr f base entry instruction (CoreToFullSsa.programLink (funIndex := none) p) = some target ∧
      (code.blocks f.mod_atom.val)[CoreToFullSsa.blockPc f base dense.val + (instrIndex + shift)]? =
        some target := by
  obtain ⟨dense, final, shift, atFinal, bound, preserved⟩ :=
    compacted_instruction fits compacted row reached read noEdge
  obtain ⟨base, linked, _, linkEq⟩ := BeamcProofs.Opt.FullPassSound.Gvn.linked_reference_function
    projected installed
  obtain ⟨target, atCode, translation⟩ := linked.instruction_at atFinal preserved
  exact ⟨base, dense, final, shift, linked.entry.params.val, target,
    atFinal, bound, preserved, linkEq ▸ translation, atCode⟩

/-- The linked arithmetic instruction is fetched from the actual compacted
block, including when the compactor inserts a reduction check before it. -/
theorem compacted_arithmetic_position {p : ssa.SsaProgram} {code : FullSsa.Program}
    {external : Exports} {f : ssa.SsaFunction} {blocks : alloc.vec.Vec ssa.SsaBlock}
    (installed : f ∈ p.functions.val) (projected : CoreToFullSsa.program (funIndex := none) p external = some code)
    (fits : blocks.val.length < ssa.verify.NONE.val)
    (compacted : ssa.verify.compact_and_mark_loops_core blocks = ok (.Ok f.blocks))
    {blockIndex instrIndex : Nat} {original : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {kind : ssa.lift.ArithmeticOp} {dst lhs rhs : ssa.ValId} {m n : U32}
    {args : alloc.vec.Vec ssa.ValId}
    (row : blocks.val[blockIndex]? = some original)
    (reached : LiftReachability.Reachable blocks blockIndex)
    (read : original.instrs.val[instrIndex]? = some instruction)
    (emitted : ssa.lift.bif_instr dst m n args none (some kind) = ok instruction)
    (arguments : args.val = [lhs, rhs]) (typed : f.val_types.val[dst.val]? = some .Term) :
    ∃ (pc : Nat) (entry : List ssa.ValId),
      (code.blocks f.mod_atom.val)[pc]? = some (.prim ⟨LiftControl.arithmeticPrim kind,
        [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs],
        [CoreToFullSsa.slot entry dst], none⟩) := by
  have noEdge : ssa.verify.instr_edge instruction = ok none := by
    rw [LiftControl.arithmetic_emission emitted arguments]
    cases kind <;> rfl
  obtain ⟨base, dense, _, shift, entry, target, _, _, _, translated, fetched⟩ :=
    compacted_instruction_position installed projected fits compacted row reached read noEdge
  rw [LiftControl.arithmetic_projection f base entry (CoreToFullSsa.programLink (funIndex := none) p)
    dst lhs rhs m n args kind instruction emitted arguments typed] at translated
  exact ⟨CoreToFullSsa.blockPc f base dense.val + (instrIndex + shift), entry,
    Option.some.inj translated ▸ fetched⟩

/-- Integer arithmetic emitted by the production BIF path, whose result is an
integer term, takes the same small step from the real linked instruction position. R10: the `small` premise (`intFits` of the result) is not instantiated: this theorem has no callers. -/
theorem linked_arithmetic_step (runtime : Runtime World) (beam : FullBeam.Program)
    {p : ssa.SsaProgram} {code : FullSsa.Program} {external : Exports}
    {f : ssa.SsaFunction} {blocks : alloc.vec.Vec ssa.SsaBlock}
    (installed : f ∈ p.functions.val) (projected : CoreToFullSsa.program (funIndex := none) p external = some code)
    (fits : blocks.val.length < ssa.verify.NONE.val)
    (compacted : ssa.verify.compact_and_mark_loops_core blocks = ok (.Ok f.blocks))
    {blockIndex instrIndex : Nat} {original : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {kind : ssa.lift.ArithmeticOp} {dst lhs rhs : ssa.ValId} {m n : U32}
    {args : alloc.vec.Vec ssa.ValId}
    (row : blocks.val[blockIndex]? = some original)
    (reached : LiftReachability.Reachable blocks blockIndex)
    (read : original.instrs.val[instrIndex]? = some instruction)
    (emitted : ssa.lift.bif_instr dst m n args none (some kind) = ok instruction)
    (arguments : args.val = [lhs, rhs]) (typed : f.val_types.val[dst.val]? = some .Term)
    (source target : State World) {left right : FullBeam.Src} {destination : Nat} {x y : Int}
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.exec (LiftControl.arithmeticPrim kind) [left, right] [destination]))
    (beamRead : [left, right].mapM (FullBeam.Src.read source.frame.regs) = some [.int x, .int y])
    (small : intFits ((LiftControl.arithmeticOp kind).eval x y) = true)
    (moduleEq : target.currentModule = f.mod_atom.val) :
    ∃ (pc : Nat) (entry : List ssa.ValId),
      let placed := target.atPc pc
      let value := LiftControl.arithmeticValue x y kind
      ([CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs].mapM
        (FullSsa.Operand.read placed.frame.regs) = some [.int x, .int y]) →
      FullBeam.step runtime beam source = .next []
        (source.advance.withRegs (source.frame.regs.write destination value)) ∧
      FullSsa.step runtime code placed = .next []
        (placed.advance.withRegs (placed.frame.regs.write (CoreToFullSsa.slot entry dst) value)) := by
  obtain ⟨pc, entry, atCode⟩ :=
    compacted_arithmetic_position installed projected fits compacted row reached read emitted
      arguments typed
  refine ⟨pc, entry, ?_⟩
  dsimp only
  intro reads
  have placed : (code.blocks (target.atPc pc).currentModule)[(target.atPc pc).frame.point.pc]? =
      some (.prim ⟨LiftControl.arithmeticPrim kind, [CoreToFullSsa.operand entry lhs,
        CoreToFullSsa.operand entry rhs], [CoreToFullSsa.slot entry dst], none⟩) := by
    simpa only [State.currentModule, State.atPc] using
      (show (code.blocks target.currentModule)[pc]? = _ from moduleEq ▸ atCode)
  exact LiftPure.pure_steps runtime beam code source (target.atPc pc) (LiftControl.arithmeticPrim kind)
    _ _ _ _ _ _ beamCode placed beamRead reads (LiftControl.arithmeticPrim_eval_int small)
    (LiftControl.arithmeticPrim_eval_int small)

open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open ProgramSimulation (Steps)

private theorem charge_observation (runtime : Runtime World) (state : State World) (cost : Nat) :
    eraseInternalEvents (state.charge runtime cost).1 = [] := by
  simp only [State.charge, Spec.charge]
  split <;> rfl

private theorem jump_observation (runtime : Runtime World) (state : State World) (pc : Nat) :
    ∃ events next, jump runtime state pc = .next events next ∧ eraseInternalEvents events = [] ∧
      next.frame.point.pc = pc ∧ next.currentModule = state.currentModule ∧ next.stack = state.stack ∧
      next.frame.regs = state.frame.regs ∧ next.process.world = state.process.world := by
  unfold jump
  split
  · refine ⟨(state.charge runtime 1).1, ((state.charge runtime 1).2).atPc pc, ?_,
      charge_observation runtime state 1, ?_, ?_, ?_, ?_, ?_⟩
    · cases state.charge runtime 1
      rfl
    all_goals simp [State.atPc, State.currentModule, State.charge]
  · exact ⟨[], state.atPc pc, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem empty_block_prefix (runtime : Runtime World) {code : FullSsa.Program}
    {f : ssa.SsaFunction} {base : Nat} (linked : ReferenceFunctionCode code f base)
    {row : Nat} {b : ssa.SsaBlock} {header : Bool} {target : State World}
    (atRow : f.blocks.val[row]? = some b)
    (body : b.instrs.val = LiftCompaction.headerInstructions header [])
    (atModule : target.currentModule = f.mod_atom.val)
    (atEntry : target.frame.point.pc = CoreToFullSsa.blockPc f base row) :
    ∃ state events, Steps (FullSsa.step runtime code) target events state ∧
      eraseInternalEvents events = [] ∧ state.currentModule = f.mod_atom.val ∧
      state.frame.point.pc = CoreToFullSsa.blockPc f base row + b.instrs.val.length ∧
      state.stack = target.stack ∧ state.frame.regs = target.frame.regs ∧
      state.process.world = target.process.world := by
  cases header
  · refine ⟨target, [], .refl _, rfl, atModule, ?_, rfl, rfl, rfl⟩
    simpa [body, LiftCompaction.headerInstructions] using atEntry
  · have onlyCheck : b.instrs.val = [.RedsCheck 1#u32] := body
    have readCheck : b.instrs.val[0]? = some (.RedsCheck 1#u32) := by simp [onlyCheck]
    obtain ⟨checked, atCheck, compiled⟩ := linked.instruction_at atRow readCheck
    have shape : some (.control (.checkReductions 1)) = some checked := compiled
    have codeAt : (code.blocks target.currentModule)[target.frame.point.pc]? =
        some (.control (.checkReductions 1)) := by
      rw [atModule, atEntry, Option.some.inj shape]
      simpa only [Nat.add_zero] using atCheck
    refine ⟨(target.charge runtime 1).2.advance, (target.charge runtime 1).1, ?_,
      charge_observation runtime target 1, ?_, ?_, rfl, rfl, rfl⟩
    · have took : FullSsa.step runtime code target =
          .next (target.charge runtime 1).1 (target.charge runtime 1).2.advance := by
        simp only [FullSsa.step, codeAt, FullSsa.exec, FullSsa.execTerm]
      simpa only [List.append_nil] using Steps.next took (.refl _)
    · simpa [State.charge, State.advance, State.atPc, State.currentModule] using atModule
    · simp [State.charge, State.advance, State.atPc, onlyCheck, atEntry]

/-- Source points in an unconditional-jump region followed up to a top-level
return. The source rows are named by their uncompacted block IDs. A jump
may live in a cycle, in which case the compactor can insert a reduction check. -/
structure JumpRegion (beam : FullBeam.Program) (moduleAtom : Nat)
    (emitted : alloc.vec.Vec ssa.SsaBlock) where
  atBlock : Nat → Option Nat
  row : ∀ pc i, atBlock pc = some i →
    ∃ origin, emitted.val[i]? = some origin ∧ LiftReachability.Reachable emitted i
  instruction : ∀ pc i origin, atBlock pc = some i → emitted.val[i]? = some origin →
    (∃ value, (beam.code moduleAtom)[pc]? = some (.ret value)) ∨
    ∃ (next : Nat) (dest : ssa.BlockId) (args : alloc.vec.Vec ssa.ValId),
      (beam.code moduleAtom)[pc]? = some (.jump next) ∧
      origin.instrs.val = [] ∧ origin.term = .Jump dest args ∧ args.val = [] ∧
      atBlock next = some dest.val

def JumpSimulation (runtime : Runtime World) (beam : FullBeam.Program)
    (code : FullSsa.Program) (moduleAtom : Nat) (atBlock : Nat → Option Nat) : Prop :=
  ∃ (pcOf : Nat → Option Nat),
    (∀ pc, (pcOf pc).isSome = (atBlock pc).isSome) ∧
    ∀ {s t sEnd : State World} {events : Trace},
      s.currentModule = moduleAtom → t.currentModule = moduleAtom → s.stack = [] →
      pcOf s.frame.point.pc = some t.frame.point.pc →
      Steps (FullBeam.step runtime beam) s events sEnd →
      ∃ observed tEnd, Steps (FullSsa.step runtime code) t observed tEnd ∧
        eraseInternalEvents observed = eraseInternalEvents events ∧
        tEnd.currentModule = moduleAtom ∧
        tEnd.stack = t.stack ∧ sEnd.stack = s.stack ∧
        tEnd.frame.regs = t.frame.regs ∧ sEnd.frame.regs = s.frame.regs ∧
        tEnd.process.world = t.process.world ∧ sEnd.process.world = s.process.world ∧
        pcOf sEnd.frame.point.pc = some tEnd.frame.point.pc

/-- A compiled jump region matches source continuing traces through the
actual linked control edges, including backedges and inserted header
checks. The only hidden events are the runtime observations already
identified by the repository's trace projection. -/
theorem jump_region_steps (runtime : Runtime World) {beam : FullBeam.Program}
    {code : FullSsa.Program} {p : ssa.SsaProgram} {external : Exports} {f : ssa.SsaFunction}
    {emitted : alloc.vec.Vec ssa.SsaBlock}
    (projected : CoreToFullSsa.program (funIndex := none) p external = some code) (installed : f ∈ p.functions.val)
    (fits : emitted.val.length < ssa.verify.NONE.val)
    (compacted : ssa.verify.compact_and_mark_loops_core emitted = ok (.Ok f.blocks))
    (region : JumpRegion beam f.mod_atom.val emitted) :
    JumpSimulation runtime beam code f.mod_atom.val region.atBlock := by
  obtain ⟨visited, ids, _, _, _, _, _, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits compacted
  obtain ⟨base, linked, _, _⟩ := BeamcProofs.Opt.FullPassSound.Gvn.linked_reference_function
    projected installed
  let pcOf (pc : Nat) := (region.atBlock pc).map fun i =>
    CoreToFullSsa.blockPc f base (LiftNumbering.reachableRank visited.val i)
  refine ⟨pcOf, by intro pc; cases h : region.atBlock pc <;> simp [pcOf, h], ?_⟩
  intro s t sEnd events sModule tModule top placed trace
  induction trace generalizing t with
  | refl => exact ⟨[], t, .refl _, rfl, tModule, rfl, rfl, rfl, rfl, rfl, rfl, placed⟩
  | @next s mid sEnd first rest beamStep _ ih =>
    cases mapAt : region.atBlock s.frame.point.pc with
    | none => simp [pcOf, mapAt] at placed
    | some i =>
      obtain ⟨origin, atOrigin, reached⟩ := region.row _ _ mapAt
      rcases region.instruction _ _ origin mapAt atOrigin with
        ⟨value, returned⟩ | ⟨nextPc, dest, args, beamCode, noBody, terminator, noArgs, nextMap⟩
      · rw [← sModule] at returned
        simp only [FullBeam.step, returned, FullBeam.exec] at beamStep
        cases read : value.read s.frame.regs <;>
          simp [read, FullMachine.returnValue, FullMachine.returnValues, top] at beamStep
      obtain ⟨destBlock, atDest, destReached⟩ := region.row _ _ nextMap
      obtain ⟨denseFrom, moved, final, header, _, rankFrom, remapped, finalAt, _, _, termEq, body⟩ :=
        retained i origin atOrigin reached
      obtain ⟨denseDest, _, finalDest, _, idDest, rankDest, _, destAt, _, _, _, _⟩ :=
        retained dest.val destBlock atDest destReached
      have remap := remapped.2.2.2
      rw [terminator] at remap
      obtain ⟨destination, lookup, movedTerm⟩ := LiftEdges.remap_jump remap
      rw [BeamcProofs.Ssa.deref_val, idDest] at lookup
      obtain rfl := Option.some.inj lookup
      have finalJump := termEq.trans movedTerm
      obtain ⟨actual, atCode, lowered⟩ := linked.terminator_at finalAt
      rw [finalJump] at lowered
      change ((do
        let edge ← CoreToFullSsa.edge f base linked.entry.params.val denseDest args.val
        some (.condBr (.constant (.bool true)) edge edge)) : Option FullSsa.Term) =
          some actual at lowered
      rw [noArgs] at lowered
      obtain ⟨edge, edgeRun, actualEq⟩ := Option.bind_eq_some_iff.mp lowered
      have edgeEq : edge = ⟨CoreToFullSsa.blockPc f base denseDest.val, []⟩ := by
        unfold CoreToFullSsa.edge at edgeRun
        rw [destAt] at edgeRun
        change (some finalDest).bind _ = _ at edgeRun
        simp only [Option.bind, List.length_nil, List.zip_nil_right, List.map_nil,
          Option.pure_def] at edgeRun
        split at edgeRun
        · exact (Option.some.inj edgeRun).symm
        · simp at edgeRun
      subst edge
      have tPc : t.frame.point.pc = CoreToFullSsa.blockPc f base denseFrom.val := by
        simpa [pcOf, mapAt, ← rankFrom] using placed.symm
      have movedEmpty : moved.instrs.val = [] := by
        have width := (LiftEdges.remap_instructions remapped.2.2.1).1
        simp [noBody] at width
        exact width
      obtain ⟨tAt, beforeEvents, beforeSteps, beforeObs, atModule, atPc,
        atStack, atRegs, atWorld⟩ :=
        empty_block_prefix runtime linked finalAt (by rw [body, movedEmpty]) tModule tPc
      have targetCode : (code.blocks tAt.currentModule)[tAt.frame.point.pc]? =
          some (.control (.condBr (.constant (.bool true))
            ⟨CoreToFullSsa.blockPc f base denseDest.val, []⟩
            ⟨CoreToFullSsa.blockPc f base denseDest.val, []⟩)) := by
        rw [atModule, atPc, Option.some.inj actualEq]
        exact atCode
      have sourceJump : FullBeam.step runtime beam s = jump runtime s nextPc := by
        rw [← sModule] at beamCode
        simp [FullBeam.step, beamCode, FullBeam.exec]
      have targetJump : FullSsa.step runtime code tAt =
          jump runtime tAt (CoreToFullSsa.blockPc f base denseDest.val) := by
        simp [FullSsa.step, targetCode, FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read,
          FullSsa.execEdge, State.withRegs]
      obtain ⟨sourceEvents, sourceNext, tookSource, sourceObs, sourcePc, sourceModule,
        sourceStack, sourceRegs, sourceWorld⟩ :=
        jump_observation runtime s nextPc
      obtain ⟨targetEvents, targetNext, tookTarget, targetObs, targetPc, targetModule,
        targetStack, targetRegs, targetWorld⟩ :=
        jump_observation runtime tAt (CoreToFullSsa.blockPc f base denseDest.val)
      have same : sourceEvents = first ∧ sourceNext = mid := by
        rw [sourceJump, tookSource] at beamStep
        simpa using beamStep
      obtain ⟨rfl, rfl⟩ := same
      have nextPlaced : pcOf sourceNext.frame.point.pc = some targetNext.frame.point.pc := by
        simp [pcOf, sourcePc, nextMap, targetPc, rankDest]
      obtain ⟨remaining, finish, finishRun, finishObs, finishModule,
        finishStack, endStack, finishRegs, endRegs, finishWorld, endWorld, finishPlaced⟩ :=
        ih (t := targetNext) (sourceModule.trans sModule) (targetModule.trans atModule)
          (sourceStack.trans top) nextPlaced
      have targetStep : FullSsa.step runtime code tAt = .next targetEvents targetNext :=
        targetJump.trans tookTarget
      refine ⟨beforeEvents ++ (targetEvents ++ remaining), finish,
        beforeSteps.append (.next targetStep finishRun), ?_, finishModule,
        finishStack.trans (targetStack.trans atStack), endStack.trans sourceStack,
        finishRegs.trans (targetRegs.trans atRegs), endRegs.trans sourceRegs,
        finishWorld.trans (targetWorld.trans atWorld), endWorld.trans sourceWorld, finishPlaced⟩
      simp only [eraseInternalEvents_append, beforeObs, targetObs, sourceObs, finishObs, List.nil_append]

/-- Lift and link an arbitrary installed production function. Regions of
its actual emitted CFG can use the trace theorem with no supplied target
code-layout relation. -/
theorem lifted_jump_region_steps (runtime : Runtime World) (beam : FullBeam.Program)
    {prog : BeamcCore.Lift.beam.BeamProgram}
    {ctx : BeamcCore.Lift.ssa.program.ProgCtx} {lits : Slice ssa.LitNode}
    {id : ssa.FuncId} {f : ssa.SsaFunction} {newLits : alloc.vec.Vec ssa.LitNode}
    {p : ssa.SsaProgram} {external : Exports} {code : FullSsa.Program}
    (lifted : lift_function prog ctx lits id = ok (.Ok (f, newLits)))
    (installed : f ∈ p.functions.val) (projected : CoreToFullSsa.program (funIndex := none) p external = some code) :
    ∃ (ready emitted : FnLift) (input : LiftInput),
      FnLift.lift_all ready input = ok (.Ok (), emitted) ∧
      ssa.verify.compact_and_mark_loops_core emitted.blocks = ok (.Ok f.blocks) ∧
      ∀ region : JumpRegion beam f.mod_atom.val emitted.blocks,
        emitted.blocks.val.length < ssa.verify.NONE.val →
        JumpSimulation runtime beam code f.mod_atom.val region.atBlock := by
  obtain ⟨ready, emitted, input, _, _, emission, compacted, _⟩ :=
    linked_function_emission lifted installed projected
  exact ⟨ready, emitted, input, emission, compacted,
    fun region fits => jump_region_steps runtime projected installed fits compacted region⟩

/-- A top-level return at a retained real block fetches the matching FullSSA
return and produces the same event. The target PC comes from compaction and
whole-program projection. -/
theorem linked_return_step (runtime : Runtime World) (beamProgram : FullBeam.Program)
    {p : ssa.SsaProgram} {code : FullSsa.Program} {external : Exports} {f : ssa.SsaFunction}
    {blocks : alloc.vec.Vec ssa.SsaBlock} {source target : State World}
    (installed : f ∈ p.functions.val) (projected : CoreToFullSsa.program (funIndex := none) p external = some code)
    (fits : blocks.val.length < ssa.verify.NONE.val)
    (compacted : ssa.verify.compact_and_mark_loops_core blocks = ok (.Ok f.blocks))
    {i : Nat} {original : ssa.SsaBlock} {values : alloc.vec.Vec ssa.ValId} {id : ssa.ValId}
    {value : FullVal}
    (row : blocks.val[i]? = some original) (reached : LiftReachability.Reachable blocks i)
    (returned : original.term = .Return values) (operand : values.val = [id])
    (sourceCode : (beamProgram.code source.currentModule)[source.frame.point.pc]? = some (.ret (.reg 0)))
    (sourceValue : source.frame.regs 0 = some value)
    (sameModule : target.currentModule = f.mod_atom.val) (sourceTop : source.stack = [])
    (targetTop : target.stack = []) :
    ∃ (pc : Nat) (entry : List ssa.ValId),
      (code.blocks f.mod_atom.val)[pc]? = some (.control (.retMany [CoreToFullSsa.operand entry id])) ∧
      ((CoreToFullSsa.operand entry id).read target.frame.regs = some value →
        FullBeam.step runtime beamProgram source = .done [.evReturn value] (.returned value) ∧
        FullSsa.step runtime code (target.atPc pc) = .done [.evReturn value] (.returned value)) := by
  obtain ⟨base, dense, final, entry, _, _, fetched⟩ :=
    LiftRegisters.compacted_return_position installed projected fits compacted row reached returned
  let pc := CoreToFullSsa.blockPc f base dense.val + final.instrs.val.length
  rw [operand] at fetched
  refine ⟨pc, entry, fetched, ?_⟩
  intro targetValue
  have targetCode : (code.blocks (target.atPc pc).currentModule)[(target.atPc pc).frame.point.pc]? =
      some (.control (.retMany [CoreToFullSsa.operand entry id])) := by
    change (code.blocks target.currentModule)[pc]? = _
    rwa [sameModule]
  exact LiftBridge.return_steps runtime beamProgram code source (target.atPc pc) entry id value
    sourceCode targetCode sourceValue targetValue sourceTop targetTop

/-- A top-level return from an otherwise empty source block is matched
from the block entry, including a reduction check inserted by compaction. -/
theorem empty_return_block (runtime : Runtime World) (beamProgram : FullBeam.Program)
    {p : ssa.SsaProgram} {code : FullSsa.Program} {external : Exports} {f : ssa.SsaFunction}
    {blocks : alloc.vec.Vec ssa.SsaBlock} {source target : State World}
    (installed : f ∈ p.functions.val) (projected : CoreToFullSsa.program (funIndex := none) p external = some code)
    (fits : blocks.val.length < ssa.verify.NONE.val)
    (compacted : ssa.verify.compact_and_mark_loops_core blocks = ok (.Ok f.blocks))
    {i : Nat} {original : ssa.SsaBlock} {values : alloc.vec.Vec ssa.ValId} {id : ssa.ValId}
    {value : FullVal}
    (row : blocks.val[i]? = some original) (reached : LiftReachability.Reachable blocks i)
    (noBody : original.instrs.val = []) (returned : original.term = .Return values)
    (operand : values.val = [id])
    (sourceCode : (beamProgram.code source.currentModule)[source.frame.point.pc]? = some (.ret (.reg 0)))
    (sourceValue : source.frame.regs 0 = some value)
    (sameModule : target.currentModule = f.mod_atom.val) (sourceTop : source.stack = [])
    (targetTop : target.stack = []) :
    ∃ (pc : Nat) (entry : List ssa.ValId),
      (CoreToFullSsa.operand entry id).read target.frame.regs = some value →
      ∃ events targetAt,
        Steps (FullSsa.step runtime code) (target.atPc pc) events targetAt ∧
        FullBeam.step runtime beamProgram source = .done [.evReturn value] (.returned value) ∧
        FullSsa.step runtime code targetAt = .done [.evReturn value] (.returned value) ∧
        eraseInternalEvents (events ++ [.evReturn value]) = [.evReturn value] := by
  obtain ⟨_, _, _, _, _, _, _, _, retained⟩ := LiftLayout.compacted_retained_block fits compacted
  obtain ⟨dense, moved, final, _, _, _, remapped, atFinal, _, _, finalTerm, body⟩ :=
    retained i original row reached
  obtain ⟨base, linked, _, _⟩ :=
    BeamcProofs.Opt.FullPassSound.Gvn.linked_reference_function projected installed
  obtain ⟨_, atCode, compiled⟩ := linked.terminator_at atFinal
  have remap := remapped.2.2.2
  rw [returned] at remap
  have movedTerm : moved.term = .Return values := (Result.ok_injective remap).symm
  rw [finalTerm.trans movedTerm] at compiled
  change some (FullSsa.Term.retMany (values.val.map (CoreToFullSsa.operand linked.entry.params.val))) = _ at compiled
  rw [operand] at compiled
  have movedEmpty : moved.instrs.val = [] := by
    have width := (LiftEdges.remap_instructions remapped.2.2.1).1
    simp [noBody] at width
    exact width
  let pc := CoreToFullSsa.blockPc f base dense.val
  refine ⟨pc, linked.entry.params.val, ?_⟩
  intro reads
  obtain ⟨atTerm, events, beforeReturn, silent, atModule, atPc, saved, regs, _⟩ :=
    empty_block_prefix runtime linked atFinal (by rw [body, movedEmpty])
      (target := target.atPc pc) sameModule rfl
  have placed : (code.blocks atTerm.currentModule)[atTerm.frame.point.pc]? =
      some (.control (.retMany [CoreToFullSsa.operand linked.entry.params.val id])) := by
    rw [atModule, atPc]
    simpa only [← Option.some.inj compiled, List.map_cons, List.map_nil] using atCode
  have targetValue : atTerm.frame.regs (CoreToFullSsa.slot linked.entry.params.val id) = some value := by
    rw [regs]
    exact reads
  obtain ⟨sourceStep, targetStep⟩ :=
    LiftBridge.return_steps runtime beamProgram code source atTerm linked.entry.params.val id value
      sourceCode placed sourceValue targetValue sourceTop (saved.trans targetTop)
  exact ⟨events, atTerm, beforeReturn, sourceStep, targetStep,
    by rw [eraseInternalEvents_append, silent]; rfl⟩

end BeamcProofs.Sim.BeamToSsa.LiftCfgSim
