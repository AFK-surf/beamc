import BeamcProofs.Sim.BeamToSsa.LiftProgram
import BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth

/-! The prepared function table has fewer than `2^32` rows (`register_function` checks the count
before each row, `check_function_count`), so the lifted functions are numbered by their table
index without wrapping, and their ids are distinct. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftFunctionCount

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open LiftEmissionGrowth (Post post_loop flow)

/-- The function table has at most `2^32 - 1` rows. -/
def Fits (tab : ssa.program.Tables) : Prop := tab.funcs.val.length ≤ 2 ^ 32 - 1

private def BuiltFits (out : core.result.Result (alloc.vec.Vec U32) CompileError × ssa.program.Tables) : Prop :=
  match out.1 with
  | .Ok _ => Fits out.2
  | .Err _ => True

private theorem module_functions_fits {mi : Usize} {m : beam.BeamModule} {modAtom : U32}
    {atoms : Slice U32} {tab : ssa.program.Tables} (held : Fits tab) :
    Post (ssa.program.module_functions mi m modAtom atoms tab) BuiltFits := by
  intro out run
  unfold ssa.program.module_functions at run
  simp only [lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨scanned, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases scanned with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨failed, residual, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    cases failed with
    | Ok _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at residual
    | Err _ => trivial
  | Ok ranges =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    refine post_loop (invariant := fun (state : ssa.program.Tables × alloc.vec.Vec U32 × Usize) => Fits state.1)
      held ?_ out run
    rintro ⟨current, labels, f⟩ fits step stepped
    dsimp only at stepped
    unfold ssa.program.module_functions_loop.body at stepped
    dsimp only at stepped
    split at stepped
    · obtain rfl := Result.ok_injective stepped
      exact fits
    · obtain ⟨⟨start, header⟩, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨stop, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      simp only [lift, bind_ok] at stepped
      obtain ⟨⟨result, written, updated⟩, registered, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      cases result with
      | Ok _ =>
        obtain rfl := Result.ok_injective stepped
        obtain ⟨_, _, appended, _, _, _, _, _, _, below⟩ := LiftProgram.registered_function_row registered
        change updated.funcs.val.length ≤ 2 ^ 32 - 1
        rw [appended, List.length_append]
        simp only [List.length_singleton]
        omega
      | Err _ =>
        obtain rfl := Result.ok_injective stepped
        trivial

private theorem branch_ok {α E : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok value : core.result.Result α E) =
      ok (.Continue value) := rfl

private theorem build_module_fits {mi : Usize} {m : beam.BeamModule} {atoms : ssa.atoms.AtomTable}
    {base : Usize} {decoded : Slice beam.etf.EtfTerm} {tab after : ssa.program.Tables} {mc : ssa.program.ModCtx}
    (held : Fits tab) (run : ssa.program.build_module mi m atoms base decoded tab = ok (.Ok mc, after)) :
    Fits after := by
  unfold ssa.program.build_module at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨literals, pool⟩, pooled, run⟩ := (bind_eq_ok _ _ _).mp run
  cases literals with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
    simp only [uncurry_apply_pair] at run
    rw [branch_ok, bind_ok] at run
    obtain ⟨⟨functions, tables⟩, built, run⟩ := (bind_eq_ok _ _ _).mp run
    have fitted := module_functions_fits
      (tab := { literals := pool, funcs := tab.funcs, fun_keys := tab.fun_keys, exp_keys := tab.exp_keys }) held _ built
    cases functions with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok labels =>
      simp only [uncurry_apply_pair] at run
      rw [branch_ok, bind_ok] at run
      obtain ⟨⟨exported, keys⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases exported with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok _ =>
        simp only [uncurry_apply_pair] at run
        rw [branch_ok, bind_ok] at run
        obtain ⟨made, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact fitted

private theorem module_tables_fits {prog : beam.BeamProgram} {atoms : ssa.atoms.AtomTable}
    {base : Slice U32} {decoded : Slice (alloc.vec.Vec beam.etf.EtfTerm)} {tab : ssa.program.Tables}
    (held : Fits tab) :
    Post (ssa.program.build_module_tables prog atoms base decoded tab) (fun out =>
      match out.1 with
      | .Ok _ => Fits out.2
      | .Err _ => True) := by
  intro out run
  unfold ssa.program.build_module_tables at run
  refine post_loop (invariant := fun (state : ssa.program.Tables × alloc.vec.Vec ssa.program.ModCtx ×
        alloc.vec.Vec (U64 × U32) × Usize) => Fits state.1)
    (property := fun out =>
      match out.1 with
      | .Ok _ => Fits out.2
      | .Err _ => True)
    held ?_ out run
  rintro ⟨current, mods, keys, mi⟩ fits step stepped
  change Fits current at fits
  dsimp only at stepped
  unfold ssa.program.build_module_tables_loop.body at stepped
  dsimp only at stepped
  split at stepped
  · obtain rfl := Result.ok_injective stepped
    exact fits
  · obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    simp only [lift, bind_ok] at stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨result, updated⟩, built, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    cases result with
    | Err _ =>
      obtain rfl := Result.ok_injective stepped
      trivial
    | Ok mc =>
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨added, pushed, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨next, advanced, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      exact build_module_fits fits built

/-- **The prepared function table has fewer than `2^32` rows.** -/
theorem prepared_functions_fit {prog : beam.BeamProgram} {plan : ssa.program.LiftPlan} {d : Bool}
    (prepared : ssa.program.lift_prepare_with_on_load prog d = ok (.Ok plan)) :
    plan.ctx.funcs.val.length ≤ 2 ^ 32 - 1 := by
  unfold ssa.program.lift_prepare_with_on_load at prepared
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
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (bases, decoded))) _ = _ at prepared
    rw [bind_ok] at prepared
    obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨_, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨built, tab⟩, tables, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    have fitted := module_tables_fits (by simp [Fits]) _ tables
    cases built with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
    | Ok result =>
      obtain ⟨mods, modKeys⟩ := result
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (mods, modKeys))) _ = _ at prepared
      rw [bind_ok] at prepared
      obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
      obtain ⟨unique, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
      cases unique with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
      | Ok checked =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue checked)) _ = _ at prepared
        rw [bind_ok] at prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        -- both modes: the deferred modules only feed `resolve_module_tables` (Apply targets)
        split at prepared
        all_goals
          repeat (first
            | (obtain ⟨⟨resolved, changed, _⟩, resolving, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
               cases resolved with
               | Err _ =>
                 simp [core.result.Result.Insts.CoreOpsTry.branch,
                   core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
               | Ok records =>
                 change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue records)) _ = _ at prepared
                 rw [bind_ok] at prepared
                 simp at prepared
                 subst plan
                 exact fitted)
            | obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared)

/-- **The functions of a successful sequential lift have distinct ids**: row `i` is lifted as
`FuncId(i as u32)`, and the table has fewer than `2^32` rows. -/
theorem lift_program_ids_nodup {prog : beam.BeamProgram} {p : ssa.SsaProgram}
    {mode : Std.U64} (compiled : ssa.program.lift_program_mode prog mode = ok (.Ok p)) :
    (p.functions.val.map (·.id.val)).Nodup := by
  obtain ⟨plan, prepared, _, functionsRun, _⟩ := LiftProgram.lift_program_tables compiled
  have fits := prepared_functions_fit prepared
  have ids := LiftProgram.lift_program_function_ids functionsRun
  have width := (LiftProgram.lift_program_functions_rows functionsRun).1
  have same : p.functions.val.map (·.id.val) = List.range p.functions.val.length := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    have inside : i < p.functions.val.length := by simpa using h₁
    simp only [List.getElem_map, List.getElem_range]
    exact ids i _ (List.getElem?_eq_getElem inside) (by omega)
  rw [same]
  exact List.nodup_range

end BeamcProofs.Sim.BeamToSsa.LiftFunctionCount
