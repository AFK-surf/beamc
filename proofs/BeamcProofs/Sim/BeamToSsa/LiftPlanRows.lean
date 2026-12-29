import BeamcProofs.Sim.BeamToSsa.LiftFuncRows

/-! # Every scanned function is in the prepared plan

The converse of `LiftFuncRows.prepared_rows`: `build_module` registers one function row for every row of
`scan_functions` of every module (`planned_rows`). -/

namespace BeamcProofs.Sim.BeamToSsa.LiftPlanRows

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open LiftEmissionGrowth (Post post_loop flow)
open LiftFuncRows (rowEnd)

/-- A function row of `funcs` cut from scanned row `f` of module `mi`. -/
def Planned (funcs : List ssa.program.FuncInfo) (mi : Nat) (m : beam.BeamModule) (rows : List (Usize × Usize))
    (f : Nat) (hf : f < rows.length) : Prop :=
  ∃ info ∈ funcs, info.module.val = mi % 2 ^ 32 ∧ info.start = rows[f].1 ∧ info.info_idx = rows[f].2 ∧
    info.«end».val = rowEnd m rows f

theorem Planned.mono {funcs more : List ssa.program.FuncInfo} {mi : Nat} {m : beam.BeamModule}
    {rows : List (Usize × Usize)} {f : Nat} {hf : f < rows.length} (planned : Planned funcs mi m rows f hf)
    (grown : funcs ⊆ more) : Planned more mi m rows f hf := by
  obtain ⟨info, member, rest⟩ := planned
  exact ⟨info, grown member, rest⟩

/-- Every scanned row of module `mi` is planned. -/
def ModulePlanned (funcs : List ssa.program.FuncInfo) (mi : Nat) (m : beam.BeamModule) : Prop :=
  ∃ rows : alloc.vec.Vec (Usize × Usize), ssa.program.scan_functions m = ok (.Ok rows) ∧
    ∀ f (hf : f < rows.val.length), Planned funcs mi m rows.val f hf

/-- What a module builder returned: on success the old rows, and every row of module `mi`. -/
private def Built (tab : ssa.program.Tables) (mi : Nat) (m : beam.BeamModule) {α : Type}
    (out : core.result.Result α beamc_core.CompileError × ssa.program.Tables) : Prop :=
  match out.1 with
  | .Ok _ => tab.funcs.val ⊆ out.2.funcs.val ∧ ModulePlanned out.2.funcs.val mi m
  | .Err _ => True

private theorem vlen {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.len v).val = v.val.length := by
  rw [alloc.vec.Vec.len_val]; try rfl

private theorem module_functions_planned {mi : Usize} {m : beam.BeamModule} {modAtom : U32} {atoms : Slice U32}
    {tab : ssa.program.Tables} :
    Post (ssa.program.module_functions mi m modAtom atoms tab) (Built tab mi.val m) := by
  intro out run
  unfold ssa.program.module_functions at run
  simp only [lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨scanned, scanRun, run⟩ := (bind_eq_ok _ _ _).mp run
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
    refine post_loop (invariant := fun (state : ssa.program.Tables × alloc.vec.Vec U32 × Usize) =>
        tab.funcs.val ⊆ state.1.funcs.val ∧ ∀ g (hg : g < ranges.val.length), g < state.2.2.val →
          Planned state.1.funcs.val mi.val m ranges.val g hg)
      ?_ ?_ out run
    · refine ⟨List.Subset.refl _, fun g _ less => ?_⟩
      first | exact absurd less (Nat.not_lt_zero _) | (simp at less; done) | scalar_tac
    rintro ⟨current, labels, f⟩ ⟨kept, inv⟩ step stepped
    dsimp only at stepped
    unfold ssa.program.module_functions_loop.body at stepped
    dsimp only at stepped
    split at stepped
    · rename_i last
      obtain rfl := Result.ok_injective stepped
      have whole : f.val = ranges.val.length := by
        rw [← vlen ranges, last]
      exact ⟨kept, ranges, scanRun, fun g hg => inv g hg (by dsimp only; omega)⟩
    · rename_i notLast
      obtain ⟨⟨start, header⟩, atRow, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨f1, hf1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨stop, hstop, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      simp only [lift, bind_ok] at stepped
      obtain ⟨⟨result, written, updated⟩, registered, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      cases result with
      | Err _ =>
        obtain rfl := Result.ok_injective stepped
        trivial
      | Ok _ =>
        obtain rfl := Result.ok_injective stepped
        obtain ⟨info, localName, appended, module, rs, rh, re, _, _⟩ :=
          LiftProgram.registered_function_row registered
        obtain ⟨fIn, rowAt⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ atRow
        have f1v := BeamcProofs.Ssa.add1_ok _ _ hf1
        have grown : current.funcs.val ⊆ updated.funcs.val := by
          rw [appended]
          exact List.subset_append_left _ _
        refine ⟨List.Subset.trans kept grown, fun g hg less => ?_⟩
        change g < f1.val at less
        by_cases old : g < f.val
        · exact (inv g hg old).mono grown
        · obtain rfl : g = f.val := by omega
          refine ⟨info, by rw [appended]; exact List.mem_append_right _ (List.mem_singleton_self _), ?_, ?_, ?_, ?_⟩
          · rw [module, UScalar.cast_val_eq]; rfl
          · rw [rs, ← rowAt]
          · rw [rh, ← rowAt]
          · rw [re]
            unfold rowEnd
            split at hstop
            · rename_i lt
              have lt' : f.val + 1 < ranges.val.length := by
                have h : f1.val < (alloc.vec.Vec.len ranges).val := lt
                rw [vlen] at h; omega
              obtain ⟨⟨stop', _⟩, atNext, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
              obtain rfl := Result.ok_injective hstop
              obtain ⟨_, nextAt⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ atNext
              rw [dif_pos lt']
              have e : ranges.val[f1.val] = ranges.val[f.val + 1] := by simp only [f1v]
              rw [← e, ← nextAt]
            · rename_i ge
              have ge' : ¬ f.val + 1 < ranges.val.length := by
                have h : ¬ f1.val < (alloc.vec.Vec.len ranges).val := ge
                rw [vlen] at h; omega
              rw [dif_neg ge']
              have offset := UScalar.sub_equiv (alloc.vec.Vec.len m.code) 1#usize
              rw [hstop] at offset
              have total := offset.2.1
              rw [vlen] at total
              change stop.val = m.code.val.length - 1
              have : (1#usize : Usize).val = 1 := rfl
              omega

private theorem branch_ok {α E : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok value : core.result.Result α E) =
      ok (.Continue value) := rfl

private theorem build_module_planned {mi : Usize} {m : beam.BeamModule}
    {atoms : ssa.atoms.AtomTable} {base : Usize} {decoded : Slice beam.etf.EtfTerm}
    {tab after : ssa.program.Tables} {mc : ssa.program.ModCtx}
    (run : ssa.program.build_module mi m atoms base decoded tab = ok (.Ok mc, after)) :
    tab.funcs.val ⊆ after.funcs.val ∧ ModulePlanned after.funcs.val mi.val m := by
  unfold ssa.program.build_module at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨literals, pool⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases literals with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
    simp only [uncurry_apply_pair] at run
    rw [branch_ok, bind_ok] at run
    obtain ⟨⟨functions, tables⟩, built, run⟩ := (bind_eq_ok _ _ _).mp run
    have rows := module_functions_planned (functions, tables) built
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
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact rows

/-- What the whole table build returned: on success every row of every module. -/
private def AllPlanned (modules : List beam.BeamModule) {α : Type}
    (out : core.result.Result α beamc_core.CompileError × ssa.program.Tables) : Prop :=
  match out.1 with
  | .Ok _ => ∀ k m, modules[k]? = some m → ModulePlanned out.2.funcs.val k m
  | .Err _ => True

private theorem module_tables_planned {prog : beam.BeamProgram} {atoms : ssa.atoms.AtomTable}
    {base : Slice U32} {decoded : Slice (alloc.vec.Vec beam.etf.EtfTerm)} {tab : ssa.program.Tables} :
    Post (ssa.program.build_module_tables prog atoms base decoded tab) (AllPlanned prog.modules.val) := by
  intro out run
  unfold ssa.program.build_module_tables at run
  refine post_loop (invariant := fun (state : ssa.program.Tables × alloc.vec.Vec ssa.program.ModCtx ×
        alloc.vec.Vec (U64 × U32) × Usize) => ∀ k m, prog.modules.val[k]? = some m → k < state.2.2.2.val →
          ModulePlanned state.1.funcs.val k m)
    (property := AllPlanned prog.modules.val) ?_ ?_ out run
  · intro k m _ less
    first | exact absurd less (Nat.not_lt_zero _) | (simp at less; done) | scalar_tac
  rintro ⟨current, mods, keys, mi⟩ inv step stepped
  dsimp only at stepped
  unfold ssa.program.build_module_tables_loop.body at stepped
  dsimp only at stepped
  split at stepped
  · rename_i last
    obtain rfl := Result.ok_injective stepped
    have whole : mi.val = prog.modules.val.length := by
      rw [← vlen prog.modules, last]
    intro k m atK
    have inside := (List.getElem?_eq_some_iff.mp atK).1
    exact inv k m atK (by dsimp only; omega)
  · obtain ⟨bm, atBm, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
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
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨mi1, next, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      obtain ⟨inside, atM⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ atBm
      have nextIs := BeamcProofs.Ssa.add1_ok _ _ next
      obtain ⟨grown, planned⟩ := build_module_planned built
      intro k m atK less
      change k < mi1.val at less
      by_cases old : k < mi.val
      · obtain ⟨rows, scanned, all⟩ := inv k m atK old
        exact ⟨rows, scanned, fun f hf => (all f hf).mono grown⟩
      · obtain rfl : k = mi.val := by omega
        rw [List.getElem?_eq_getElem inside, ← atM] at atK
        obtain rfl := Option.some.inj atK
        exact planned

/-- **Every scanned row of every module is a function of the prepared plan.** -/
theorem planned_rows {prog : beam.BeamProgram} {plan : ssa.program.LiftPlan} {d : Bool}
    (prepared : ssa.program.lift_prepare_with_on_load prog d = ok (.Ok plan)) :
    ∀ k m, prog.modules.val[k]? = some m → ModulePlanned plan.ctx.funcs.val k m := by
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
    have rows := module_tables_planned _ tables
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
        -- both modes: the deferred modules only reach `resolve_module_tables` (their imports resolve
        -- to `Apply`); every other step is the same
        split at prepared
        all_goals
          repeat (first
            | (obtain ⟨⟨resolved, _, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
               cases resolved with
               | Err _ =>
                 simp [core.result.Result.Insts.CoreOpsTry.branch,
                   core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
               | Ok records =>
                 change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue records)) _ = _ at prepared
                 rw [bind_ok] at prepared
                 simp at prepared
                 subst plan
                 exact rows)
            | obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared)

end BeamcProofs.Sim.BeamToSsa.LiftPlanRows
