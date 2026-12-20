import BeamcProofs.Sim.BeamToSsa.LiftFunction
import BeamcProofs.Sim.BeamToSsa.LiftRelocDispatch
import BeamcProofs.Sim.BeamToSsa.LiftLiteralArena
import BeamcProofs.Opt.Extracted.ProgramTables
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.Opt.FullPassSound.Fold.Cloning

namespace BeamcProofs.Sim.BeamToSsa.LiftProgram

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok loop_ind push_ok)
open BeamcProofs.Opt.Extracted
open Spec FullMachine

private abbrev Plan := BeamcCore.Lift.ssa.program.LiftPlan
private abbrev Context := BeamcCore.Lift.ssa.program.ProgCtx
private abbrev Functions := alloc.vec.Vec ssa.SsaFunction
private abbrev Literals := alloc.vec.Vec ssa.LitNode
open BeamcCore.Lift.ssa.program
  (append_lifted_function append_nodes append_nodes_loop collect_on_load lift_prepare lift_prepare_with_on_load lift_program
    lift_program_functions lift_program_functions_loop program_tables)
open BeamcCore.Lift.ssa.lift (LiftInput lift_function)

/-- Both modes of the actual preparation retain the input program in the
plan. Import resolution and the preparation of metadata cannot replace it. -/
theorem prepared_program {prog : BeamcCore.Lift.beam.BeamProgram} {deferOnLoad : Bool} {plan : Plan}
    (prepared : lift_prepare_with_on_load prog deferOnLoad = ok (.Ok plan)) : plan.prog = prog := by
  unfold lift_prepare_with_on_load at prepared
  simp only [lift, bind_ok] at prepared
  obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨_, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨collected, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  cases collected with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
  | Ok result =>
    obtain ⟨bases, decoded⟩ := result
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (bases, decoded))) _ = _
      at prepared
    rw [bind_ok] at prepared
    obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨_, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨built, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    cases built with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
    | Ok result =>
      obtain ⟨mods, modKeys⟩ := result
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (mods, modKeys))) _ = _
        at prepared
      rw [bind_ok] at prepared
      obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
      obtain ⟨unique, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
      cases unique with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
      | Ok checked =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue checked)) _ = _
          at prepared
        rw [bind_ok] at prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        cases deferOnLoad with
        | false =>
          simp only [Bool.false_eq_true, ite_false] at prepared
          obtain ⟨⟨resolved, _, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
          cases resolved with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
          | Ok records =>
            change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue records)) _ = _
              at prepared
            rw [bind_ok] at prepared
            simp at prepared
            subst plan
            rfl
        | true =>
          simp only [ite_true] at prepared
          obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
          obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
          obtain ⟨⟨resolved, _, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
          cases resolved with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
          | Ok records =>
            change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue records)) _ = _
              at prepared
            rw [bind_ok] at prepared
            simp at prepared
            subst plan
            rfl

/-- The real assembler installs the lifted function vector, the final
literal pool, and the export rows computed from the prepared metadata. -/
theorem program_tables_fields {prog : BeamcCore.Lift.beam.BeamProgram} {ctx : Context}
    {functions : Functions} {literals : Literals} {exportsInOrder funKeys : Slice (U64 × U32)}
    {records : alloc.vec.Vec ssa.SsaRecordDef} {mode : Std.U64} {p : ssa.SsaProgram}
    (built : program_tables prog ctx functions literals exportsInOrder funKeys records mode =
      ok (.Ok p)) :
    p.functions = functions ∧ p.literals = literals ∧ p.atom_table = ctx.atoms.names ∧
      p.records = records ∧
      (∃ rows, ssa.program.export_rows (alloc.vec.Vec.deref ctx.funcs) (alloc.vec.Vec.deref ctx.mods)
        exportsInOrder = ok rows ∧
        BeamcCore.Lift.ssa.program.visible_exports (alloc.vec.Vec.deref ctx.atoms.names)
          (alloc.vec.Vec.deref rows) mode = ok p.exports) ∧
      collect_on_load prog (alloc.vec.Vec.deref ctx.mods) funKeys = ok (.Ok p.on_load) := by
  unfold program_tables at built
  obtain ⟨rows, rowsRun, built⟩ := (bind_eq_ok _ _ _).mp built
  obtain ⟨exports, exportRun, built⟩ := (bind_eq_ok _ _ _).mp built
  obtain ⟨direct, _, built⟩ := (bind_eq_ok _ _ _).mp built
  cases direct
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at built
    obtain ⟨_, _, built⟩ := (bind_eq_ok _ _ _).mp built
    simp at built
  simp only [↓reduceIte] at built
  obtain ⟨onLoad, onLoadRun, built⟩ := (bind_eq_ok _ _ _).mp built
  cases onLoad with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at built
  | Ok loaded =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at built
    rw [BeamcProofs.Opt.FullPassSound.Fold.clone_vector
      BeamcCore.Lift.alloc.string.String.Insts.CoreCloneClone (fun _ => rfl), bind_ok,
      LiftAssembly.assemble_program_fields, bind_ok] at built
    simp at built
    subst p
    exact ⟨rfl, rfl, rfl, rfl, ⟨rows, rowsRun, exportRun⟩, onLoadRun⟩

/-- The assembler accepts only programs whose direct imports passed `direct_imports_exported`
against the export rows it installs. -/
theorem program_tables_direct {prog : BeamcCore.Lift.beam.BeamProgram} {ctx : Context}
    {functions : Functions} {literals : Literals} {exportsInOrder funKeys : Slice (U64 × U32)}
    {records : alloc.vec.Vec ssa.SsaRecordDef} {mode : Std.U64} {p : ssa.SsaProgram}
    (built : program_tables prog ctx functions literals exportsInOrder funKeys records mode =
      ok (.Ok p)) :
    BeamcCore.Lift.ssa.program.direct_imports_exported prog (alloc.vec.Vec.deref ctx.mods)
      (alloc.vec.Vec.deref p.exports) = ok true := by
  unfold program_tables at built
  obtain ⟨rows, rowsRun, built⟩ := (bind_eq_ok _ _ _).mp built
  obtain ⟨exports, exportRun, built⟩ := (bind_eq_ok _ _ _).mp built
  obtain ⟨direct, directRun, built⟩ := (bind_eq_ok _ _ _).mp built
  cases direct
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at built
    obtain ⟨_, _, built⟩ := (bind_eq_ok _ _ _).mp built
    simp at built
  simp only [↓reduceIte] at built
  obtain ⟨onLoad, onLoadRun, built⟩ := (bind_eq_ok _ _ _).mp built
  cases onLoad with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at built
  | Ok loaded =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at built
    rw [BeamcProofs.Opt.FullPassSound.Fold.clone_vector
      BeamcCore.Lift.alloc.string.String.Insts.CoreCloneClone (fun _ => rfl), bind_ok,
      LiftAssembly.assemble_program_fields, bind_ok] at built
    simp at built
    subst p
    exact directRun

/-- The sequential entry point accepts only programs whose direct imports passed
`direct_imports_exported` against its prepared module contexts and installed export rows. -/
theorem lift_program_direct {prog : BeamcCore.Lift.beam.BeamProgram} {mode : Std.U64} {p : ssa.SsaProgram}
    (compiled : BeamcCore.Lift.ssa.program.lift_program_mode prog mode = ok (.Ok p)) :
    ∃ plan : Plan, lift_prepare prog = ok (.Ok plan) ∧
      BeamcCore.Lift.ssa.program.direct_imports_exported prog (alloc.vec.Vec.deref plan.ctx.mods)
        (alloc.vec.Vec.deref p.exports) = ok true := by
  unfold BeamcCore.Lift.ssa.program.lift_program_mode at compiled
  obtain ⟨prepared, prepareRun, compiled⟩ := (bind_eq_ok _ _ _).mp compiled
  cases prepared with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at compiled
  | Ok plan =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at compiled
    obtain ⟨⟨lifted, literals⟩, liftRun, compiled⟩ := (bind_eq_ok _ _ _).mp compiled
    cases lifted with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at compiled
    | Ok functions =>
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue functions)) _ = _ at compiled
      rw [bind_ok] at compiled
      have source := prepared_program (deferOnLoad := false) prepareRun
      refine ⟨plan, prepareRun, ?_⟩
      have := program_tables_direct compiled
      rwa [source] at this

/-- Success of the extracted sequential entry point yields its real plan,
its verified function loop, and the installed program tables. -/
theorem lift_program_tables {prog : BeamcCore.Lift.beam.BeamProgram} {mode : Std.U64} {p : ssa.SsaProgram}
    (compiled : BeamcCore.Lift.ssa.program.lift_program_mode prog mode = ok (.Ok p)) :
    ∃ plan : Plan,
      lift_prepare prog = ok (.Ok plan) ∧ plan.prog = prog ∧
      lift_program_functions prog plan.ctx plan.literals = ok (.Ok p.functions, p.literals) ∧
      p.atom_table = plan.ctx.atoms.names ∧ p.records = plan.records ∧
      (∃ rows, ssa.program.export_rows (alloc.vec.Vec.deref plan.ctx.funcs)
        (alloc.vec.Vec.deref plan.ctx.mods) (alloc.vec.Vec.deref plan.exports_in_order) =
          ok rows ∧
        BeamcCore.Lift.ssa.program.visible_exports (alloc.vec.Vec.deref plan.ctx.atoms.names)
          (alloc.vec.Vec.deref rows) mode = ok p.exports) ∧
      collect_on_load prog (alloc.vec.Vec.deref plan.ctx.mods) (alloc.vec.Vec.deref plan.fun_keys) =
        ok (.Ok p.on_load) := by
  unfold BeamcCore.Lift.ssa.program.lift_program_mode at compiled
  obtain ⟨prepared, prepareRun, compiled⟩ := (bind_eq_ok _ _ _).mp compiled
  cases prepared with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at compiled
  | Ok plan =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at compiled
    obtain ⟨⟨lifted, literals⟩, liftRun, compiled⟩ := (bind_eq_ok _ _ _).mp compiled
    cases lifted with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at compiled
    | Ok functions =>
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue functions)) _ = _ at compiled
      rw [bind_ok] at compiled
      obtain ⟨functionsEq, literalsEq, atomsEq, recordsEq, exports, onLoad⟩ := program_tables_fields compiled
      have source := prepared_program (deferOnLoad := false) prepareRun
      refine ⟨plan, prepareRun, source, ?_, atomsEq, recordsEq, exports, ?_⟩
      · rwa [functionsEq, literalsEq, ← source]
      · rwa [← source]

/-- `visible_exports` of no rows does not read the mode. -/
theorem visible_exports_nil_mode {names : Slice String}
    {rows : Slice (U32 × U32 × U32 × ssa.FuncId)} (h : rows.val = []) (m m' : Std.U64) :
    BeamcCore.Lift.ssa.program.visible_exports names rows m =
      BeamcCore.Lift.ssa.program.visible_exports names rows m' := by
  unfold BeamcCore.Lift.ssa.program.visible_exports BeamcCore.Lift.ssa.program.visible_exports_loop
  rw [loop.eq_1, loop.eq_1]
  have len : (Slice.len rows).val = 0 := by simp [Slice.len, h]
  simp [BeamcCore.Lift.ssa.program.visible_exports_loop.body, len]

/-- **A program with no export row lifts alike in every mode** (`lift_program_mode`: the mode is
read only by `visible_exports`). -/
theorem lift_program_mode_congr {prog : BeamcCore.Lift.beam.BeamProgram} {m m' : Std.U64}
    {p : ssa.SsaProgram} {plan : Plan} (prep : lift_prepare prog = ok (.Ok plan))
    (rowsNil : ∀ rows, ssa.program.export_rows (alloc.vec.Vec.deref plan.ctx.funcs)
      (alloc.vec.Vec.deref plan.ctx.mods) (alloc.vec.Vec.deref plan.exports_in_order) = ok rows →
      rows.val = [])
    (h : BeamcCore.Lift.ssa.program.lift_program_mode prog m = ok (.Ok p)) :
    BeamcCore.Lift.ssa.program.lift_program_mode prog m' = ok (.Ok p) := by
  unfold BeamcCore.Lift.ssa.program.lift_program_mode at h ⊢
  rw [prep] at h ⊢
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h ⊢
  obtain ⟨⟨lifted, literals⟩, liftRun, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [liftRun, bind_ok]
  cases lifted with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok functions =>
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue functions)) _ = _ at h
    rw [bind_ok] at h
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue functions)) _ = _
    rw [bind_ok]
    unfold program_tables at h ⊢
    obtain ⟨rows, rowsRun, h⟩ := (bind_eq_ok _ _ _).mp h
    dsimp only
    rw [rowsRun, bind_ok]
    rw [visible_exports_nil_mode (rows := alloc.vec.Vec.deref rows)
      (by rw [BeamcProofs.Ssa.deref_val]; exact rowsNil rows rowsRun) m' m]
    exact h

/-- The planned entry point executes the same production function lift and
checks its result before accepting a body for the parallel stitch. -/
theorem planned_function_verified {plan : Plan} {index : Usize}
    {f : ssa.SsaFunction} {newLits : Literals}
    (run : BeamcCore.Lift.ssa.program.lift_planned plan index = ok (.Ok (f, newLits))) :
    lift_function plan.prog plan.ctx (alloc.vec.Vec.deref plan.literals)
        (UScalar.cast .U32 index) = ok (.Ok (f, newLits)) ∧
      BeamcCore.Lift.ssa.verify.verify_function f = ok (.Ok ()) := by
  unfold BeamcCore.Lift.ssa.program.lift_planned at run
  simp only [lift, bind_ok] at run
  obtain ⟨lifted, body, run⟩ := (bind_eq_ok _ _ _).mp run
  cases lifted with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok result =>
    obtain ⟨func, lits⟩ := result
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨verified, checked, run⟩ := (bind_eq_ok _ _ _).mp run
    cases verified with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok value =>
      cases value
      simp at run
      obtain ⟨rfl, rfl⟩ := run
      exact ⟨body, checked⟩

/-- The parallel finish entry point installs the actual stitch output and
preserves the same prepared program tables as the sequential entry point. -/
theorem lift_finish_tables {plan : Plan} {functions : Functions} {locals : alloc.vec.Vec Literals}
    {p : ssa.SsaProgram}
    (run : BeamcCore.Lift.ssa.program.lift_finish plan functions locals = ok (.Ok p)) :
    ssa.program.stitch_lifted_functions (alloc.vec.Vec.len plan.ctx.funcs)
        functions plan.literals (alloc.vec.Vec.deref locals) =
      ok (.Ok (p.functions, p.literals)) ∧
      p.functions.val.length = functions.val.length ∧
      p.atom_table = plan.ctx.atoms.names ∧ p.records = plan.records ∧
      (∃ rows, ssa.program.export_rows (alloc.vec.Vec.deref plan.ctx.funcs)
        (alloc.vec.Vec.deref plan.ctx.mods) (alloc.vec.Vec.deref plan.exports_in_order) = ok rows ∧
        BeamcCore.Lift.ssa.program.visible_exports (alloc.vec.Vec.deref plan.ctx.atoms.names)
          (alloc.vec.Vec.deref rows) 0#u64 = ok p.exports) ∧
      collect_on_load plan.prog (alloc.vec.Vec.deref plan.ctx.mods) (alloc.vec.Vec.deref plan.fun_keys) =
        ok (.Ok p.on_load) := by
  unfold BeamcCore.Lift.ssa.program.lift_finish at run
  obtain ⟨result, stitched, run⟩ := (bind_eq_ok _ _ _).mp run
  cases result with
  | Err error => cases error <;> simp [bind_eq_ok] at run
  | Ok table =>
    obtain ⟨functions', literals'⟩ := table
    obtain ⟨funcs, lits, atoms, records, exports, onLoad⟩ := program_tables_fields run
    refine ⟨by rwa [funcs, lits], ?_, atoms, records, exports, onLoad⟩
    rw [funcs]
    exact (LiftAssembly.stitch_lifted_functions_spec stitched).1

/-- `check_function_count` accepts only counts below the `NONE` sentinel, so the new
function's id `count as u32` neither wraps nor reads as "no function". -/
theorem check_function_count_ok {m : beam.BeamModule} {count : Usize}
    (run : BeamcCore.Lift.ssa.program.check_function_count m count = ok (.Ok ())) :
    count.val < 2 ^ 32 - 1 := by
  have noneVal : (UScalar.cast .Usize BeamcCore.Lift.ssa.program.NONE).val = 2 ^ 32 - 1 := by
    rw [UScalar.cast_val_eq]
    have m : BeamcCore.Lift.ssa.program.NONE.val = 2 ^ 32 - 1 := by
      (simp [BeamcCore.Lift.ssa.program.NONE, core.num.U32.MAX]) <;>
        first | rfl | decide | simp [U32.rMax, U32.numBits]
    rw [m]
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  unfold BeamcCore.Lift.ssa.program.check_function_count at run
  simp only [lift, bind_ok] at run
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  · rename_i below
    have : ¬ count.val ≥ (UScalar.cast .Usize BeamcCore.Lift.ssa.program.NONE).val := by scalar_tac
    omega

/-- When the real module builder registers a function, it appends exactly
the scanned range and the name and arity read from its function header, to a table of fewer than
`2^32 - 1` rows. -/
theorem registered_function_row {m : beam.BeamModule} {moduleIndex start header stop : Usize}
    {modAtom : U32} {atoms labels updatedLabels : Slice U32}
    {tables updated : BeamcCore.Lift.ssa.program.Tables}
    (run : BeamcCore.Lift.ssa.program.register_function moduleIndex m modAtom atoms labels
      tables (start, header, stop) = ok (.Ok (), updatedLabels, updated)) :
    ∃ (info : ssa.program.FuncInfo) (localName : U32),
      updated.funcs.val = tables.funcs.val ++ [info] ∧
      info.module = UScalar.cast .U32 moduleIndex ∧
      info.start = start ∧ info.info_idx = header ∧ info.«end» = stop ∧
      BeamcCore.Lift.ssa.program.func_info_operands m header = ok (.Ok (localName, info.arity)) ∧
      atoms.val[localName.val]? = some info.fun_atom ∧ tables.funcs.val.length < 2 ^ 32 - 1 := by
  unfold BeamcCore.Lift.ssa.program.register_function at run
  simp only [lift, bind_ok] at run
  obtain ⟨operands, readOperands, run⟩ := (bind_eq_ok _ _ _).mp run
  cases operands with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok pair =>
    obtain ⟨headerName, arity⟩ := pair
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨checked, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases checked with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok _ =>
      simp only [bind_ok] at run
      obtain ⟨counted, countRun, run⟩ := (bind_eq_ok _ _ _).mp run
      cases counted
      case Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      simp only [bind_ok] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨funAtom, readAtom, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨packed, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases packed with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok _ =>
        simp only [bind_ok] at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        simp at run
        obtain ⟨_, rfl⟩ := run
        obtain ⟨inside, atName⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ readAtom
        refine ⟨⟨UScalar.cast .U32 moduleIndex, start, header, stop, funAtom, arity⟩,
          headerName, push_ok _ _ _ pushed, rfl, rfl, rfl, rfl, readOperands, ?_, ?_⟩
        · rw [← BeamcProofs.Ssa.cast_usize headerName, List.getElem?_eq_getElem inside, atName]
        · simpa using check_function_count_ok countRun

/-- **`check_function_end`'s projection** (`program.rs`): a passing check reads an instruction at
`end`, a label or `int_code_end`. -/
theorem check_function_end_ok {m : beam.BeamModule} {stop : Usize}
    (run : BeamcCore.Lift.ssa.program.check_function_end m stop = ok (.Ok ())) :
    ∃ ins, m.code.val[stop.val]? = some ins ∧
      (ins.opcode = beam.opcodes.OP_LABEL ∨ ins.opcode = beam.opcodes.OP_INT_CODE_END) := by
  unfold BeamcCore.Lift.ssa.program.check_function_end at run
  obtain ⟨ins, readIns, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, atIns⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ readIns
  refine ⟨ins, by rw [List.getElem?_eq_getElem inside, atIns], ?_⟩
  by_cases label : ins.opcode = beam.opcodes.OP_LABEL
  · exact .inl label
  · by_cases ending : ins.opcode = beam.opcodes.OP_INT_CODE_END
    · exact .inr ending
    · simp only [bne_iff_ne, ne_eq, label, ending, not_false_eq_true, ↓reduceIte] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run

/-- When the real module builder registers a function, its range end passed `check_function_end`. -/
theorem registered_function_end {m : beam.BeamModule} {moduleIndex start header stop : Usize}
    {modAtom : U32} {atoms labels updatedLabels : Slice U32}
    {tables updated : BeamcCore.Lift.ssa.program.Tables}
    (run : BeamcCore.Lift.ssa.program.register_function moduleIndex m modAtom atoms labels
      tables (start, header, stop) = ok (.Ok (), updatedLabels, updated)) :
    BeamcCore.Lift.ssa.program.check_function_end m stop = ok (.Ok ()) := by
  unfold BeamcCore.Lift.ssa.program.register_function at run
  simp only [lift, bind_ok] at run
  obtain ⟨operands, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases operands with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok pair =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨checked, checkRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases checked with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok _ => exact checkRun

/-- A direct import can only come from the prepared export lookup, after
the BIF-first (`resolves_to_bif`), closed-world override, and deferred on-load tests. -/
theorem direct_import_origin {m : beam.BeamModule} {ctx : ssa.program.ModCtx}
    {exports deferred : Slice (U64 × U32)} {index : Usize} {id : ssa.FuncId}
    (run : BeamcCore.Lift.ssa.program.resolve_import m ctx exports deferred index =
      ok (.Ok (.Direct id))) :
    ∃ (imported : beam.ImportEntry) (moduleText functionText : String)
      (moduleName functionName : Str) (moduleAtom functionAtom : U32) (mfa : U64),
      m.imports.val[index.val]? = some imported ∧
      ctx.atom_map.val[imported.mod_atom.val]? = some moduleAtom ∧
      ctx.atom_map.val[imported.fun_atom.val]? = some functionAtom ∧
      m.atoms.val[imported.mod_atom.val]? = some moduleText ∧
      m.atoms.val[imported.fun_atom.val]? = some functionText ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref moduleText = ok moduleName ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref functionText = ok functionName ∧
      BeamcCore.Lift.ssa.bifs.resolves_to_bif moduleName functionName imported.arity = ok false ∧
      BeamcCore.Lift.abi_names.is_closed_world_override moduleName functionName imported.arity =
        ok false ∧
      ssa.atoms.find_pair deferred (UScalar.cast .U64 moduleAtom) = ok none ∧
      BeamcCore.Lift.ssa.program.pack_mfa moduleAtom functionAtom imported.arity = ok (.Ok mfa) ∧
      ssa.atoms.find_pair exports mfa = ok (some id) := by
  unfold BeamcCore.Lift.ssa.program.resolve_import at run
  obtain ⟨imported, importedAt, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨moduleAtom, moduleAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨functionAtom, functionAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨moduleText, moduleTextAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨functionText, functionTextAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨moduleName, moduleView, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨functionName, functionView, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨isBif, bifTest, run⟩ := (bind_eq_ok _ _ _).mp run
  cases isBif
  · simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨hasOverride, overrideTest, run⟩ := (bind_eq_ok _ _ _).mp run
    cases hasOverride
    · simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨deferredResult, deferredTest, run⟩ := (bind_eq_ok _ _ _).mp run
      cases deferredResult with
      | some _ => simp [core.option.Option.is_some] at run
      | none =>
        simp only [core.option.Option.is_some] at run
        obtain ⟨packed, packRun, run⟩ := (bind_eq_ok _ _ _).mp run
        cases packed with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | Ok mfa =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
          obtain ⟨callee, exportRun, run⟩ := (bind_eq_ok _ _ _).mp run
          cases callee with
          | none => simp at run
          | some callee =>
            simp at run
            subst callee
            obtain ⟨importBound, importEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ importedAt
            obtain ⟨moduleBound, moduleEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ moduleAt
            obtain ⟨functionBound, functionEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ functionAt
            obtain ⟨moduleTextBound, moduleTextEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ moduleTextAt
            obtain ⟨functionTextBound, functionTextEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ functionTextAt
            refine ⟨imported, moduleText, functionText, moduleName, functionName, moduleAtom, functionAtom,
              mfa, ?_, ?_, ?_, ?_, ?_, moduleView, functionView, bifTest, overrideTest, deferredTest,
              packRun, exportRun⟩
            · rw [List.getElem?_eq_getElem importBound, ← importEq]
            · rw [← BeamcProofs.Ssa.cast_usize imported.mod_atom,
                List.getElem?_eq_getElem moduleBound, ← moduleEq]
            · rw [← BeamcProofs.Ssa.cast_usize imported.fun_atom,
                List.getElem?_eq_getElem functionBound, ← functionEq]
            · rw [← BeamcProofs.Ssa.cast_usize imported.mod_atom,
                List.getElem?_eq_getElem moduleTextBound, ← moduleTextEq]
            · rw [← BeamcProofs.Ssa.cast_usize imported.fun_atom,
                List.getElem?_eq_getElem functionTextBound, ← functionTextEq]
    · simp at run
  · simp at run

private def LiftedRows (prog : BeamcCore.Lift.beam.BeamProgram) (ctx : Context) (functions : Functions) : Prop :=
  ∀ (i : Usize) (f : ssa.SsaFunction), functions.val[i.val]? = some f →
    ∃ (pool newLits : Literals),
      lift_function prog ctx (alloc.vec.Vec.deref pool) (UScalar.cast .U32 i) =
        ok (.Ok (f, newLits)) ∧
      BeamcCore.Lift.ssa.verify.verify_function f = ok (.Ok ())

private theorem append_lifted_function_rows {prog : BeamcCore.Lift.beam.BeamProgram} {ctx : Context}
    {literals pool : Literals} {functions after : Functions} {id : ssa.FuncId}
    (appended : append_lifted_function prog ctx literals functions id = ok (.Ok (), pool, after)) :
    ∃ (f : ssa.SsaFunction) (newLits : Literals),
      lift_function prog ctx (alloc.vec.Vec.deref literals) id = ok (.Ok (f, newLits)) ∧
      BeamcCore.Lift.ssa.verify.verify_function f = ok (.Ok ()) ∧
      after.val = functions.val ++ [f] ∧
      append_nodes literals (alloc.vec.Vec.deref newLits) = ok pool := by
  unfold append_lifted_function at appended
  obtain ⟨lifted, liftRun, appended⟩ := (bind_eq_ok _ _ _).mp appended
  cases lifted with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at appended
  | Ok result =>
    obtain ⟨f, newLits⟩ := result
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at appended
    obtain ⟨verified, verifyRun, appended⟩ := (bind_eq_ok _ _ _).mp appended
    cases verified with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at appended
    | Ok value =>
      cases value
      simp only [bind_ok] at appended
      obtain ⟨newPool, poolRun, appended⟩ := (bind_eq_ok _ _ _).mp appended
      obtain ⟨next, pushed, appended⟩ := (bind_eq_ok _ _ _).mp appended
      have same : next = after := congrArg (fun x => x.2.2) (Result.ok_injective appended)
      have samePool : newPool = pool := congrArg (fun x => x.2.1) (Result.ok_injective appended)
      subst next
      subst newPool
      exact ⟨f, newLits, liftRun, verifyRun, push_ok _ _ _ pushed, poolRun⟩

private theorem extend_lifted_rows {prog : BeamcCore.Lift.beam.BeamProgram} {ctx : Context}
    {literals pool : Literals} {functions after : Functions} {index : Usize}
    (rows : LiftedRows prog ctx functions) (width : functions.val.length = index.val)
    (appended : append_lifted_function prog ctx literals functions (UScalar.cast .U32 index) =
      ok (.Ok (), pool, after)) :
    after.val.length = index.val + 1 ∧ LiftedRows prog ctx after := by
  obtain ⟨added, newLits, run, checked, contents, _⟩ := append_lifted_function_rows appended
  refine ⟨by simp [contents, width], ?_⟩
  intro i f atIndex
  rw [contents] at atIndex
  by_cases before : i.val < functions.val.length
  · rw [List.getElem?_append_left before] at atIndex
    exact rows i f atIndex
  · have inside := (List.getElem?_eq_some_iff.mp atIndex).1
    have atEnd : i.val = index.val := by simp only [List.length_append, List.length_singleton] at inside; omega
    have sameIndex : i = index := UScalar.eq_of_val_eq atEnd
    subst i
    rw [List.getElem?_append_right (by omega), width, Nat.sub_self] at atIndex
    have same : added = f := Option.some.inj atIndex
    subst f
    exact ⟨literals, newLits, run, checked⟩

/-- Every row of a successful production function loop came from a real
lift and passed the production SSA verifier at its table index. -/
theorem lift_program_functions_rows {prog : BeamcCore.Lift.beam.BeamProgram} {ctx : Context}
    {literals pool : Literals} {functions : Functions}
    (run : lift_program_functions prog ctx literals = ok (.Ok functions, pool)) :
    functions.val.length = ctx.funcs.val.length ∧ LiftedRows prog ctx functions := by
  let n := alloc.vec.Vec.len ctx.funcs
  let stateType := Literals × Functions × Usize
  let inv (s : stateType) := s.2.2.val ≤ n.val ∧
    s.2.1.val.length = s.2.2.val ∧ LiftedRows prog ctx s.2.1
  let post (out : core.result.Result Functions CompileError × Literals) :=
    match out.1 with
    | .Err _ => True
    | .Ok fs => fs.val.length = n.val ∧ LiftedRows prog ctx fs
  unfold lift_program_functions lift_program_functions_loop at run
  refine loop_ind _ (fun s : stateType => n.val - s.2.2.val) inv post ?_ _ _ ?_ run
  · rintro ⟨pool, fs, index⟩ ⟨within, width, rows⟩
    change index.val ≤ n.val at within
    constructor
    · intro output step
      simp only [lift_program_functions_loop.body, lift, bind_ok] at step
      split at step
      · rename_i atEnd
        simp at step
        subst output
        exact ⟨width.trans (congrArg UScalar.val atEnd), rows⟩
      · obtain ⟨⟨result, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases result with
        | Ok _ => simp [bind_eq_ok] at step
        | Err _ =>
          simp at step
          subst output
          exact True.intro
    · intro next step
      simp only [lift_program_functions_loop.body, lift, bind_ok] at step
      split at step
      · simp at step
      · rename_i notEnd
        obtain ⟨⟨result, nextPool, after⟩, appended, step⟩ := (bind_eq_ok _ _ _).mp step
        cases result with
        | Err _ => simp at step
        | Ok checked =>
          cases checked
          obtain ⟨successor, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
          simp at step
          subst next
          have advance := add1_ok _ _ advanced
          have notLast : index.val ≠ n.val := fun e => notEnd (UScalar.eq_of_val_eq e)
          obtain ⟨size, extend⟩ := extend_lifted_rows rows width appended
          refine ⟨⟨?_, size.trans advance.symm, extend⟩, ?_⟩
          · change successor.val ≤ n.val
            omega
          · change n.val - successor.val < n.val - index.val
            omega
  · simp [inv, LiftedRows, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]

/-- Sequential append and parallel stitch use the same literal copy loop. -/
private theorem append_nodes_contents {pool nodes out : Literals}
    (run : append_nodes pool (alloc.vec.Vec.deref nodes) = ok out) :
    out.val = pool.val ++ nodes.val := by
  have same : append_nodes pool (alloc.vec.Vec.deref nodes) =
      ssa.program.stitch_lifted_functions_loop0_loop0 pool nodes 0#usize := by
    unfold append_nodes append_nodes_loop ssa.program.stitch_lifted_functions_loop0_loop0
    congr 1
    funext state
    rcases state with ⟨current, i⟩
    simp [append_nodes_loop.body, ssa.program.stitch_lifted_functions_loop0_loop0.body,
      Slice.index_usize, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
    rfl
  rw [same] at run
  exact LiftAssembly.append_literals run

/-- Each row was lifted against the pool before it, and its pushed literals follow that pool
inside `pool` (`lift_program_functions_pooled`). -/
def PooledRows (prog : BeamcCore.Lift.beam.BeamProgram) (ctx : Context) (start pool : Literals)
    (functions : Functions) : Prop :=
  ∀ (i : Usize) (f : ssa.SsaFunction), functions.val[i.val]? = some f →
    ∃ (pre newLits : Literals),
      lift_function prog ctx (alloc.vec.Vec.deref pre) (UScalar.cast .U32 i) = ok (.Ok (f, newLits)) ∧
      start.val <+: pre.val ∧ pre.val ++ newLits.val <+: pool.val

private theorem extend_pooled_rows {prog : BeamcCore.Lift.beam.BeamProgram} {ctx : Context}
    {start literals pool : Literals} {functions after : Functions} {index : Usize}
    (rows : PooledRows prog ctx start literals functions) (begun : start.val <+: literals.val)
    (width : functions.val.length = index.val)
    (appended : append_lifted_function prog ctx literals functions (UScalar.cast .U32 index) =
      ok (.Ok (), pool, after)) :
    literals.val <+: pool.val ∧ after.val.length = index.val + 1 ∧ PooledRows prog ctx start pool after := by
  obtain ⟨added, newLits, run, _, contents, nodes⟩ := append_lifted_function_rows appended
  have grown : pool.val = literals.val ++ newLits.val := append_nodes_contents nodes
  refine ⟨grown ▸ List.prefix_append _ _, by simp [contents, width], ?_⟩
  intro i f atIndex
  rw [contents] at atIndex
  by_cases before : i.val < functions.val.length
  · rw [List.getElem?_append_left before] at atIndex
    obtain ⟨pre, lits, lifted, first, inside⟩ := rows i f atIndex
    exact ⟨pre, lits, lifted, first, inside.trans (grown ▸ List.prefix_append _ _)⟩
  · have inside := (List.getElem?_eq_some_iff.mp atIndex).1
    have atEnd : i.val = index.val := by simp only [List.length_append, List.length_singleton] at inside; omega
    have sameIndex : i = index := UScalar.eq_of_val_eq atEnd
    subst i
    rw [List.getElem?_append_right (by omega), width, Nat.sub_self] at atIndex
    have same : added = f := Option.some.inj atIndex
    subst f
    exact ⟨literals, newLits, run, begun, grown ▸ List.prefix_rfl⟩

/-- **The sequential pool.** Every row of a successful production function loop was lifted
against a pool extending the starting one, the pool before it (`append_nodes` pushes the row's
literals unchanged), so its own literals sit right after that pool in the final one. `lift_program` keeps the final pool
(`lift_program_literals`). -/
theorem lift_program_functions_pooled {prog : BeamcCore.Lift.beam.BeamProgram} {ctx : Context}
    {literals pool : Literals} {functions : Functions}
    (run : lift_program_functions prog ctx literals = ok (.Ok functions, pool)) :
    literals.val <+: pool.val ∧ PooledRows prog ctx literals pool functions := by
  let n := alloc.vec.Vec.len ctx.funcs
  let stateType := Literals × Functions × Usize
  let inv (s : stateType) := s.2.2.val ≤ n.val ∧
    s.2.1.val.length = s.2.2.val ∧ literals.val <+: s.1.val ∧ PooledRows prog ctx literals s.1 s.2.1
  let post (out : core.result.Result Functions CompileError × Literals) :=
    match out.1 with
    | .Err _ => True
    | .Ok fs => literals.val <+: out.2.val ∧ PooledRows prog ctx literals out.2 fs
  unfold lift_program_functions lift_program_functions_loop at run
  refine loop_ind _ (fun s : stateType => n.val - s.2.2.val) inv post ?_ _ _ ?_ run
  · rintro ⟨current, fs, index⟩ ⟨within, width, grown, rows⟩
    change index.val ≤ n.val at within
    constructor
    · intro output step
      simp only [lift_program_functions_loop.body, lift, bind_ok] at step
      split at step
      · simp at step
        subst output
        exact ⟨grown, rows⟩
      · obtain ⟨⟨result, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases result with
        | Ok _ => simp [bind_eq_ok] at step
        | Err _ =>
          simp at step
          subst output
          exact True.intro
    · intro next step
      simp only [lift_program_functions_loop.body, lift, bind_ok] at step
      split at step
      · simp at step
      · rename_i notEnd
        obtain ⟨⟨result, nextPool, after⟩, appended, step⟩ := (bind_eq_ok _ _ _).mp step
        cases result with
        | Err _ => simp at step
        | Ok checked =>
          cases checked
          obtain ⟨successor, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
          simp at step
          subst next
          have advance := add1_ok _ _ advanced
          have notLast : index.val ≠ n.val := fun e => notEnd (UScalar.eq_of_val_eq e)
          obtain ⟨more, size, extend⟩ := extend_pooled_rows rows grown width appended
          refine ⟨⟨?_, size.trans advance.symm, grown.trans more, extend⟩, ?_⟩
          · change successor.val ≤ n.val
            omega
          · change n.val - successor.val < n.val - index.val
            omega
  · simp [inv, PooledRows, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]

/-- The production function loop only appends to the literal pool. Every function it lifts ran
against a pool extending the starting one and checked that pool fits `u32`, so once there is a
function the starting pool fits `u32` (from `lift_program_functions_pooled`). -/
theorem lift_program_functions_pool {prog : BeamcCore.Lift.beam.BeamProgram} {ctx : Context}
    {literals pool : Literals} {functions : Functions}
    (run : lift_program_functions prog ctx literals = ok (.Ok functions, pool)) :
    literals.val <+: pool.val ∧ (ctx.funcs.val ≠ [] → literals.val.length < 2 ^ 32) := by
  obtain ⟨grown, rows⟩ := lift_program_functions_pooled run
  refine ⟨grown, fun nonempty => ?_⟩
  have width := (lift_program_functions_rows run).1
  obtain ⟨f, first⟩ : ∃ f, functions.val[(0#usize).val]? = some f := by
    cases h : functions.val with
    | nil => exact absurd (List.length_eq_zero_iff.mp (width.symm.trans (by rw [h]; rfl))) nonempty
    | cons f _ => exact ⟨f, by simp [h]⟩
  obtain ⟨pre, _, lifted, begun, _⟩ := rows _ f first
  have fits := BeamcProofs.Sim.BeamToSsa.LiftFunction.pool_fits_of_lift_function lifted
  simp only [BeamcProofs.Ssa.deref_val] at fits
  exact lt_of_le_of_lt begun.length_le fits

/-- Both production entry points use the same atom, export, record, and
on-load tables when they use the same preparation. -/
theorem sequential_parallel_tables {prog : BeamcCore.Lift.beam.BeamProgram} {plan : Plan}
    {planned : Functions} {locals : alloc.vec.Vec Literals} {seq parallel : ssa.SsaProgram}
    (prepared : lift_prepare prog = ok (.Ok plan))
    (sequential : lift_program prog = ok (.Ok seq))
    (finished : BeamcCore.Lift.ssa.program.lift_finish plan planned locals = ok (.Ok parallel)) :
    seq.atom_table = parallel.atom_table ∧ seq.exports = parallel.exports ∧
      seq.on_load = parallel.on_load ∧ seq.records = parallel.records := by
  obtain ⟨actual, actualPlan, source, _, atomsSeq, recordsSeq, exportsSeq, onLoadSeq⟩ :=
    lift_program_tables sequential
  have planEq := core.result.Result.Ok.inj (Result.ok_injective (actualPlan.symm.trans prepared))
  subst actual
  obtain ⟨_, _, atomsPar, recordsPar, exportsPar, onLoadPar⟩ := lift_finish_tables finished
  rw [source] at onLoadPar
  obtain ⟨rowsSeq, rowsSeqRun, visSeq⟩ := exportsSeq
  obtain ⟨rowsPar, rowsParRun, visPar⟩ := exportsPar
  cases Result.ok_injective (rowsSeqRun.symm.trans rowsParRun)
  exact ⟨atomsSeq.trans atomsPar.symm,
    Result.ok_injective (visSeq.symm.trans visPar),
    core.result.Result.Ok.inj (Result.ok_injective (onLoadSeq.symm.trans onLoadPar)),
    recordsSeq.trans recordsPar.symm⟩

/-- The remaining local relocation obligation compares two real lifts of
one function with a common prepared literal prefix. The instruction rows
are related at the offset computed by the actual stitcher. -/
def LiteralRelocation (plan : Plan) (index : Usize) (largerPool : Literals) : Prop :=
  ∀ (initialFn shiftedFn : ssa.SsaFunction)
    (initialLocals shiftedLocals : Literals) (delta : U32),
    BeamcCore.Lift.ssa.program.lift_planned plan index = ok (.Ok (initialFn, initialLocals)) →
    lift_function plan.prog plan.ctx (alloc.vec.Vec.deref largerPool) (UScalar.cast .U32 index) =
      ok (.Ok (shiftedFn, shiftedLocals)) →
    UScalar.cast .U32 (alloc.vec.Vec.len largerPool) -
        UScalar.cast .U32 (alloc.vec.Vec.len plan.literals) = ok delta →
    shiftedLocals = initialLocals ∧
    shiftedFn = { initialFn with blocks := shiftedFn.blocks } ∧
    shiftedFn.blocks.val.length = initialFn.blocks.val.length ∧
    ∀ (row : Nat) original, initialFn.blocks.val[row]? = some original →
      ∃ updated, shiftedFn.blocks.val[row]? = some updated ∧
        RebaseLiterals.RebasedBlock (UScalar.cast .U32 (alloc.vec.Vec.len plan.literals))
          delta original updated

private theorem literal_relocation_same_pool (plan : Plan) (index : Usize) :
    LiteralRelocation plan index plan.literals := by
  intro first second firstLits secondLits delta planned sequential shift
  have run := (planned_function_verified planned).1
  rw [sequential] at run
  obtain ⟨sameBody, sameLits⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective run))
  subst second secondLits
  have arithmetic := UScalar.sub_equiv (UScalar.cast .U32 (alloc.vec.Vec.len plan.literals))
    (UScalar.cast .U32 (alloc.vec.Vec.len plan.literals))
  rw [shift] at arithmetic
  have zero : delta = 0#u32 := UScalar.eq_of_val_eq (by simpa using arithmetic.2.1)
  subst delta
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact (RebaseLiterals.rebase_literals_spec (source := first)
    (base := UScalar.cast .U32 (alloc.vec.Vec.len plan.literals)) (delta := 0#u32)
    (out := first) (by simp [ssa.program.rebase_literals])).2.2

private theorem sequential_stitch_rows {plan : Plan} {planned stitched functions : Functions}
    {locals : alloc.vec.Vec Literals} {pool stitchPool : Literals}
    (relocation : ∀ (index : Usize) (pool : Literals), index.val < plan.ctx.funcs.val.length →
      pool.val = LiftAssembly.poolPrefix plan.literals (alloc.vec.Vec.deref locals) index.val →
      LiteralRelocation plan index pool)
    (width : planned.val.length = plan.ctx.funcs.val.length)
    (localCount : locals.val.length = planned.val.length)
    (plannedLift : ∀ (i : Usize) f localLits,
      planned.val[i.val]? = some f → locals.val[i.val]? = some localLits →
        BeamcCore.Lift.ssa.program.lift_planned plan i = ok (.Ok (f, localLits)))
    (seq : lift_program_functions plan.prog plan.ctx plan.literals = ok (.Ok functions, pool))
    (par : ssa.program.stitch_lifted_functions (alloc.vec.Vec.len plan.ctx.funcs)
      planned plan.literals (alloc.vec.Vec.deref locals) = ok (.Ok (stitched, stitchPool))) :
    functions = stitched ∧ pool = stitchPool := by
  obtain ⟨stitchedCount, stitchContents, stitchRows⟩ := LiftAssembly.stitch_lifted_functions_spec par
  let n := alloc.vec.Vec.len plan.ctx.funcs
  let prefixAt := LiftAssembly.poolPrefix plan.literals (alloc.vec.Vec.deref locals)
  let inv (s : Literals × Functions × Usize) :=
    s.1.val = prefixAt s.2.2.val ∧ s.2.2.val ≤ n.val ∧ s.2.1.val = stitched.val.take s.2.2.val
  let post (out : core.result.Result Functions CompileError × Literals) :=
    match out.1 with
    | .Err _ => True
    | .Ok fs => fs = stitched ∧ out.2 = stitchPool
  have count : n.val = planned.val.length := by simpa [n] using width.symm
  unfold lift_program_functions lift_program_functions_loop at seq
  apply BeamcProofs.Opt.Escape.loop_success _ inv post ?_ ?_ _ _ ?_ seq
  · rintro ⟨current, fs, index⟩ next ⟨poolAt, within, contents⟩ step
    change index.val ≤ n.val at within
    change current.val = prefixAt index.val at poolAt
    change fs.val = stitched.val.take index.val at contents
    simp only [lift_program_functions_loop.body, lift, bind_ok] at step
    split at step
    · simp at step
    · rename_i notEnd
      have beforeEnd : index.val < n.val := by
        have different : index.val ≠ n.val := fun e => notEnd (UScalar.eq_of_val_eq e)
        omega
      have atRow : index.val < planned.val.length := count ▸ beforeEnd
      have atLocal : index.val < locals.val.length := localCount.symm ▸ atRow
      let original := planned.val[index.val]
      let localLits := locals.val[index.val]
      have originalAt : planned.val[index.val]? = some original := List.getElem?_eq_getElem atRow
      have localAt : locals.val[index.val]? = some localLits := List.getElem?_eq_getElem atLocal
      obtain ⟨⟨outcome, nextPool, after⟩, app, step⟩ := (bind_eq_ok _ _ _).mp step
      cases outcome with
      | Err _ => simp at step
      | Ok tag =>
        cases tag
        obtain ⟨successor, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
        subst next
        obtain ⟨added, newLits, lifted, _, assembled, appendRun⟩ := append_lifted_function_rows app
        obtain ⟨moved, movedAt, _, stitchedPrefix, stitchDelta, prefixEq, stitchShift, stitchRun⟩ :=
          stitchRows index.val original originalAt
        have samePrefix : stitchedPrefix = current := (alloc.vec.Vec.eq_iff _ _).mpr
          (prefixEq.trans poolAt.symm)
        subst stitchedPrefix
        obtain ⟨sameLits, sameShape, sameCount, shiftedRows⟩ :=
          relocation index current beforeEnd poolAt original added localLits newLits stitchDelta
            (plannedLift index original localLits originalAt localAt) lifted stitchShift
        have sameBody := LiftLiteral.rebase_identifies_function stitchRun sameShape sameCount shiftedRows
        subst moved
        have position : stitched.val[index.val] = added := by
          have inResult : index.val < stitched.val.length := stitchedCount ▸ atRow
          exact Option.some.inj ((List.getElem?_eq_getElem inResult).symm.trans movedAt)
        have advance := add1_ok _ _ advanced
        refine ⟨?_, ?_, ?_⟩
        · change nextPool.val = prefixAt successor.val
          rw [append_nodes_contents appendRun, sameLits, poolAt, advance]
          simp only [prefixAt, LiftAssembly.poolPrefix, BeamcProofs.Ssa.deref_val,
            List.take_succ_eq_append_getElem atLocal, List.flatMap_append, List.flatMap_singleton,
            List.append_assoc]
          rfl
        · change successor.val ≤ n.val
          omega
        · change after.val = stitched.val.take successor.val
          have inResult : index.val < stitched.val.length := stitchedCount ▸ atRow
          rw [assembled, advance, contents, List.take_succ_eq_append_getElem inResult, position]
  · rintro ⟨current, fs, index⟩ out ⟨poolAt, _, contents⟩ step
    simp only [lift_program_functions_loop.body, lift, bind_ok] at step
    split at step
    · rename_i atEnd
      simp at step
      subst out
      have ending : index.val = planned.val.length := (congrArg UScalar.val atEnd).trans count
      change fs.val = stitched.val.take index.val at contents
      rw [ending, ← stitchedCount, List.take_length] at contents
      have contentsEq : current.val = stitchPool.val := by
        change current.val = prefixAt index.val at poolAt
        rw [poolAt, ending, stitchContents, BeamcProofs.Ssa.deref_val, localCount]
      exact ⟨(alloc.vec.Vec.eq_iff _ _).mpr contents, (alloc.vec.Vec.eq_iff _ _).mpr contentsEq⟩
    · obtain ⟨⟨outcome, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases outcome with
      | Ok _ => simp [bind_eq_ok] at step
      | Err _ =>
        simp at step
        subst out
        exact True.intro
  · simp [inv, prefixAt, LiftAssembly.poolPrefix, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]

/-- The program-level equivalence reduces to the relocation invariant for
one actual function lift. The sequential loop and parallel stitch choose
the same prefixes and match every row, including all program tables. -/
theorem sequential_parallel_of_literal_relocation
    {prog : BeamcCore.Lift.beam.BeamProgram} {plan : Plan} {planned : Functions}
    {locals : alloc.vec.Vec Literals} {seq parallel : ssa.SsaProgram}
    (prepared : lift_prepare prog = ok (.Ok plan))
    (sequential : lift_program prog = ok (.Ok seq))
    (finished : BeamcCore.Lift.ssa.program.lift_finish plan planned locals = ok (.Ok parallel))
    (relocation : ∀ (index : Usize) (pool : Literals), index.val < plan.ctx.funcs.val.length →
      pool.val = LiftAssembly.poolPrefix plan.literals (alloc.vec.Vec.deref locals) index.val →
      LiteralRelocation plan index pool)
    (plannedLift : ∀ (i : Usize) f localLits,
      planned.val[i.val]? = some f → locals.val[i.val]? = some localLits →
        BeamcCore.Lift.ssa.program.lift_planned plan i = ok (.Ok (f, localLits))) :
    seq = parallel := by
  obtain ⟨actual, actualPlan, source, seqRows, _, _, _, _⟩ := lift_program_tables sequential
  have planEq := core.result.Result.Ok.inj (Result.ok_injective (actualPlan.symm.trans prepared))
  subst actual
  rw [← source] at seqRows
  obtain ⟨stitchRun, _, _, _, _, _⟩ := lift_finish_tables finished
  have widths : planned.val.length = plan.ctx.funcs.val.length ∧
      locals.val.length = planned.val.length := by
    by_contra unequal
    have mismatch : planned.val.length ≠ (alloc.vec.Vec.len plan.ctx.funcs).val ∨
        (alloc.vec.Vec.deref locals).val.length ≠ planned.val.length := by
      by_cases count : planned.val.length = plan.ctx.funcs.val.length
      · right
        intro equal
        exact unequal ⟨count, by simpa using equal⟩
      · exact Or.inl (by simpa using count)
    rw [LiftAssembly.stitch_wrong_count _ _ _ _ mismatch] at stitchRun
    cases Result.ok_injective stitchRun
  obtain ⟨functionsEq, literalsEq⟩ :=
    sequential_stitch_rows relocation widths.1 widths.2 plannedLift seqRows stitchRun
  obtain ⟨atoms, exports, onLoad, records⟩ := sequential_parallel_tables prepared sequential finished
  cases seq
  cases parallel
  simp_all

/-- Row `i` of a successful function loop is lifted as `FuncId(i as u32)`, so below `2^32` its
id is its index. -/
theorem lift_program_function_ids {prog : BeamcCore.Lift.beam.BeamProgram} {ctx : Context}
    {literals pool : Literals} {functions : Functions}
    (run : lift_program_functions prog ctx literals = ok (.Ok functions, pool)) :
    ∀ (i : Nat) (f : ssa.SsaFunction), functions.val[i]? = some f → i < 2 ^ 32 → f.id.val = i := by
  intro i f row small
  let index : Usize := ⟨BitVec.ofNat _ i⟩
  have indexVal : index.val = i := by
    show (BitVec.ofNat _ i).toNat = i
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *] <;> omega
  obtain ⟨_, _, lifted, _⟩ := (lift_program_functions_rows run).2 index f (by rwa [indexVal])
  obtain ⟨_, _, _, _, _, _, sameId, _⟩ := LiftFunction.lift_function_metadata lifted
  rw [sameId, UScalar.cast_val_eq, indexVal]
  simp [UScalarTy.numBits]
  omega

/-- A selected FullSSA callee comes from a verified execution of the
production lifter. Its function row is installed by the sequential entry
point and its module comes from the same BEAM program used to prepare it. -/
theorem lifted_program_callee {prog : BeamcCore.Lift.beam.BeamProgram}
    {p : ssa.SsaProgram} {external : Exports} {code : FullSsa.Program}
    (compiled : lift_program prog = ok (.Ok p))
    (projected : CoreToFullSsa.program (funIndex := none) p external = some code)
    {id : ssa.FuncId} {f : ssa.SsaFunction}
    (row : p.functions.val[id.val]? = some f) :
    ∃ (plan : Plan) (info : ssa.program.FuncInfo) (m : beam.BeamModule) (pc : Nat),
      lift_prepare prog = ok (.Ok plan) ∧
      plan.ctx.funcs.val[id.val]? = some info ∧ prog.modules.val[info.module.val]? = some m ∧
      f.fun_atom = info.fun_atom ∧ f.arity = UScalar.cast .U16 info.arity ∧
      (CoreToFullSsa.programLink (funIndex := none) p).callee id = some (f, pc) ∧
      code.atomTable = plan.ctx.atoms.names.val ∧
      f.param_types.val = List.replicate info.arity.val .Term ∧
      BeamcCore.Lift.ssa.verify.verify_function f = ok (.Ok ()) ∧
      ∃ emitted, ssa.verify.compact_and_mark_loops_core emitted = ok (.Ok f.blocks) := by
  obtain ⟨plan, prepared, _, lifted, atoms, _, _, _⟩ := lift_program_tables compiled
  let index := UScalar.cast .Usize id
  have number : index.val = id.val := BeamcProofs.Ssa.cast_usize id
  have roundtrip : UScalar.cast .U32 index = id := by
    apply UScalar.eq_of_val_eq
    simp [index]
  obtain ⟨_, _, run, verified⟩ := (lift_program_functions_rows lifted).2 index f (by rwa [number])
  rw [roundtrip] at run
  obtain ⟨info, m, _, infoRow, moduleRow, _, sameId, _, funName, arity, _, params, compacted⟩ :=
    LiftFunction.lift_function_metadata run
  obtain ⟨pc, callee⟩ := CoreToFullSsa.programLink_callee_of_function row sameId
  have atomTable := (CoreToFullSsa.program_tables projected).1
  exact ⟨plan, info, m, pc, prepared, infoRow, moduleRow, funName, arity, callee,
    atomTable.trans (congrArg alloc.vec.Vec.val atoms), params, verified, compacted⟩

/-- It suffices to relate production emissions at each real sequential
literal-pool prefix. The compactor and program stitcher need no additional
relocation hypotheses. -/
theorem sequential_parallel_of_related_emissions
    {prog : BeamcCore.Lift.beam.BeamProgram} {plan : Plan} {planned : Functions}
    {locals : alloc.vec.Vec Literals} {seq parallel : ssa.SsaProgram}
    (prepared : lift_prepare prog = ok (.Ok plan))
    (sequential : lift_program prog = ok (.Ok seq))
    (finished : BeamcCore.Lift.ssa.program.lift_finish plan planned locals = ok (.Ok parallel))
    (emission : ∀ (i : Usize) (pool : Literals) (delta : U32), i.val < plan.ctx.funcs.val.length →
      pool.val = LiftAssembly.poolPrefix plan.literals (alloc.vec.Vec.deref locals) i.val →
      UScalar.cast .U32 (alloc.vec.Vec.len pool) - UScalar.cast .U32 (alloc.vec.Vec.len plan.literals) = ok delta →
      LiftLiteral.EmissionsRelocated plan.prog plan.ctx (UScalar.cast .U32 i)
        (alloc.vec.Vec.deref plan.literals) (alloc.vec.Vec.deref pool)
        (UScalar.cast .U32 (alloc.vec.Vec.len plan.literals)) delta)
    (plannedLift : ∀ (i : Usize) f localLits,
      planned.val[i.val]? = some f → locals.val[i.val]? = some localLits →
        BeamcCore.Lift.ssa.program.lift_planned plan i = ok (.Ok (f, localLits))) : seq = parallel := by
  apply sequential_parallel_of_literal_relocation prepared sequential finished _ plannedLift
  intro i pool inside prefixEq first moved localLits movedLocals delta lifted shifted offset
  exact LiftLiteral.lift_function_relocated_of_emission (planned_function_verified lifted).1 shifted
    (emission i pool delta inside prefixEq offset)

/-- A literal root read through an installed production module context
is within the original pool. The bound uses the pool's natural length. -/
theorem prepared_lit_root {prog : BeamcCore.Lift.beam.BeamProgram} {plan : Plan}
    {input : LiftInput} {state : BeamcCore.Lift.ssa.lift.FnLift} {k root : U32}
    {d : Bool} (prepared : lift_prepare_with_on_load prog d = ok (.Ok plan))
    (selected : input.mc ∈ plan.ctx.mods.val)
    (read : BeamcCore.Lift.ssa.lift.FnLift.lit_root state input k = ok root) :
    root.val < plan.literals.val.length := by
  unfold BeamcCore.Lift.ssa.lift.FnLift.lit_root at read
  simp only [lift, bind_ok] at read
  obtain ⟨inside, item⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
  exact LiftLiteralArena.prepared_module_roots prepared selected root
    (item ▸ List.getElem_mem inside)

private theorem prepared_lit_root_at_base {prog : BeamcCore.Lift.beam.BeamProgram} {plan : Plan}
    {input : LiftInput} {state : BeamcCore.Lift.ssa.lift.FnLift} {k root : U32}
    {d : Bool} (prepared : lift_prepare_with_on_load prog d = ok (.Ok plan))
    (selected : input.mc ∈ plan.ctx.mods.val) (fits : plan.literals.val.length < 2 ^ 32)
    (read : BeamcCore.Lift.ssa.lift.FnLift.lit_root state input k = ok root) :
    root.val < (UScalar.cast .U32 (alloc.vec.Vec.len plan.literals)).val := by
  rw [UScalar.cast_val_eq]
  change root.val < plan.literals.val.length % 2 ^ 32
  rw [Nat.mod_eq_of_lt fits]
  exact prepared_lit_root prepared selected read

/-- For a representable prepared pool, the root bound applies to the actual
`U32` literal base used by MOVE emission. -/
theorem prepared_move_dispatch_relocated {prog : BeamcCore.Lift.beam.BeamProgram} {plan : Plan}
    {source shifted after movedAfter : BeamcCore.Lift.ssa.lift.FnLift} {input : LiftInput}
    {delta : U32} {index block skip movedSkip : Usize} {ins : beam.BeamInstr}
    {pool : Slice ssa.LitNode}
    {d : Bool} (prepared : lift_prepare_with_on_load prog d = ok (.Ok plan))
    (selected : input.mc ∈ plan.ctx.mods.val)
    (fits : plan.literals.val.length < 2 ^ 32)
    (related : LiftLiteral.RelatedStates (UScalar.cast .U32 (alloc.vec.Vec.len plan.literals)) delta source shifted)
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 64#u16)
    (run : BeamcCore.Lift.ssa.lift.FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : BeamcCore.Lift.ssa.lift.FnLift.lift_instr shifted { input with lits := pool } index block =
      ok (.Ok movedSkip, movedAfter)) :
    movedSkip = skip ∧ LiftLiteral.RelatedStates
      (UScalar.cast .U32 (alloc.vec.Vec.len plan.literals)) delta after movedAfter := by
  refine LiftLiteral.move_dispatch_relocated (input := input) (shiftedInput := { input with lits := pool })
    related rfl rfl ?_ found opcode run movedRun
  exact fun _ _ => prepared_lit_root_at_base prepared selected fits

/-- The sequential and parallel programs agree once relocation is proved
for the selected function's module and context rows. The growing pool
is the prepared pool followed by the preceding functions' local literals. -/
theorem sequential_parallel_of_related_dispatch
    {prog : BeamcCore.Lift.beam.BeamProgram} {plan : Plan} {planned : Functions}
    {locals : alloc.vec.Vec Literals} {seq parallel : ssa.SsaProgram}
    (prepared : lift_prepare prog = ok (.Ok plan))
    (poolFits : plan.literals.val.length < 2 ^ 32)
    (sequential : lift_program prog = ok (.Ok seq))
    (finished : BeamcCore.Lift.ssa.program.lift_finish plan planned locals = ok (.Ok parallel))
    (dispatch : ∀ (i : Usize) (pool : Literals) (delta : U32),
      i.val < plan.ctx.funcs.val.length →
      pool.val = LiftAssembly.poolPrefix plan.literals (alloc.vec.Vec.deref locals) i.val →
      UScalar.cast .U32 (alloc.vec.Vec.len pool) - UScalar.cast .U32 (alloc.vec.Vec.len plan.literals) = ok delta →
      ∀ info m mc,
        plan.ctx.funcs.val[(UScalar.cast .U32 i).val]? = some info →
        prog.modules.val[info.module.val]? = some m →
        plan.ctx.mods.val[info.module.val]? = some mc →
        ∀ extension : List ssa.LitNode,
          (alloc.vec.Vec.deref pool).val = (alloc.vec.Vec.deref plan.literals).val ++ extension →
          let input : LiftInput :=
            ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, m, mc, alloc.vec.Vec.deref plan.literals⟩
          LiftLiteral.RemainingDispatchRelocated input { input with lits := alloc.vec.Vec.deref pool }
            (UScalar.cast .U32 (alloc.vec.Vec.len plan.literals)) delta)
    (plannedLift : ∀ (i : Usize) f localLits,
      planned.val[i.val]? = some f → locals.val[i.val]? = some localLits →
        BeamcCore.Lift.ssa.program.lift_planned plan i = ok (.Ok (f, localLits))) :
    seq = parallel := by
  apply sequential_parallel_of_related_emissions prepared sequential finished _ plannedLift
  intro i pool delta inside prefixEq offset
  have width (values : Literals) : Slice.len (alloc.vec.Vec.deref values) = alloc.vec.Vec.len values := by
    apply UScalar.eq_of_val_eq
    exact congrArg List.length (BeamcProofs.Ssa.deref_val values)
  have source := prepared_program prepared
  let extension := ((alloc.vec.Vec.deref locals).val.take i.val).flatMap (·.val)
  have extended : (alloc.vec.Vec.deref pool).val =
      (alloc.vec.Vec.deref plan.literals).val ++ extension := by
    simpa only [LiftAssembly.poolPrefix, BeamcProofs.Ssa.deref_val, extension] using prefixEq
  have result := LiftLiteral.emissions_relocated_of_dispatch
    (prog := plan.prog) (ctx := plan.ctx) (id := UScalar.cast .U32 i)
    (lits := alloc.vec.Vec.deref plan.literals) (movedLits := alloc.vec.Vec.deref pool)
    (by rw [width, width]; exact offset)
    (fun info m mc foundInfo foundModule foundCtx => by
      dsimp only
      rw [width]
      let input : LiftInput :=
        ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, m, mc, alloc.vec.Vec.deref plan.literals⟩
      have arena : LiftLiteral.DataPoolRelocation input { input with lits := alloc.vec.Vec.deref pool }
          (UScalar.cast .U32 (alloc.vec.Vec.len plan.literals)) := by
        refine ⟨⟨extension, extended⟩, ?_, ?_⟩
        · rw [UScalar.cast_val_eq]
          change plan.literals.val.length % 2 ^ 32 = (alloc.vec.Vec.deref plan.literals).val.length
          rw [Nat.mod_eq_of_lt poolFits, BeamcProofs.Ssa.deref_val]
        · change LiftLiteralArena.ChildrenWithin (alloc.vec.Vec.deref plan.literals).val
          rw [BeamcProofs.Ssa.deref_val]
          exact LiftLiteralArena.prepared_literal_children prepared
      exact LiftLiteral.dispatch_relocated_of_remaining (input := input)
        (shiftedInput := { input with lits := alloc.vec.Vec.deref pool }) rfl rfl rfl rfl arena
        (fun _ _ _ read => prepared_lit_root_at_base prepared (List.mem_of_getElem? foundCtx) poolFits read)
        (dispatch i pool delta inside prefixEq offset info m mc foundInfo (source ▸ foundModule)
          foundCtx extension extended))
  rwa [width] at result

/-- With successful production lifting at the prepared pool, sequential and
parallel assembly yield the same program. The production dispatcher supplies
relocation for every opcode without a caller-provided dispatcher proof. -/
theorem sequential_parallel_of_related
    {prog : BeamcCore.Lift.beam.BeamProgram} {plan : Plan} {planned : Functions}
    {locals : alloc.vec.Vec Literals} {seq parallel : ssa.SsaProgram}
    (prepared : lift_prepare prog = ok (.Ok plan))
    (poolFits : plan.literals.val.length < 2 ^ 32)
    (sequential : lift_program prog = ok (.Ok seq))
    (finished : BeamcCore.Lift.ssa.program.lift_finish plan planned locals = ok (.Ok parallel))
    (plannedLift : ∀ (i : Usize) f localLits,
      planned.val[i.val]? = some f → locals.val[i.val]? = some localLits →
        BeamcCore.Lift.ssa.program.lift_planned plan i = ok (.Ok (f, localLits))) :
    seq = parallel := by
  refine sequential_parallel_of_related_dispatch prepared poolFits sequential finished ?_ plannedLift
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact LiftLiteral.remaining_dispatch_relocated

/-- When every function starts at the prepared literal base, the production
entry points yield exactly the same program. The last function may add any
number of fresh literals: there is no later function to rebase. -/
theorem sequential_parallel_at_prepared_base
    {prog : BeamcCore.Lift.beam.BeamProgram} {plan : Plan} {planned : Functions}
    {locals : alloc.vec.Vec Literals} {seq parallel : ssa.SsaProgram}
    (prepared : lift_prepare prog = ok (.Ok plan))
    (sequential : lift_program prog = ok (.Ok seq))
    (finished : BeamcCore.Lift.ssa.program.lift_finish plan planned locals = ok (.Ok parallel))
    (sameBase : ∀ i < plan.ctx.funcs.val.length,
      LiftAssembly.poolPrefix plan.literals (alloc.vec.Vec.deref locals) i = plan.literals.val)
    (plannedLift : ∀ (i : Usize) f localLits,
      planned.val[i.val]? = some f → locals.val[i.val]? = some localLits →
        BeamcCore.Lift.ssa.program.lift_planned plan i = ok (.Ok (f, localLits))) :
    seq = parallel := by
  apply sequential_parallel_of_literal_relocation prepared sequential finished _ plannedLift
  intro index pool inside prefixEq
  obtain rfl := (alloc.vec.Vec.eq_iff _ _).mpr (prefixEq.trans (sameBase index.val inside))
  exact literal_relocation_same_pool plan index

end BeamcProofs.Sim.BeamToSsa.LiftProgram
