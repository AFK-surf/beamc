import BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites

namespace BeamcProofs.Sim.BeamToSsa.LiftReachableFrames

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open LiftEmissionGrowth (Post post_loop flow)

/-- Every label of module `k` that names a function names one registered for
module `k`. A row number is kept up to the `u32` cast of the registrar. -/
def LabelsOf (k : Nat) (labels : List U32) (funcs : List ssa.program.FuncInfo) : Prop :=
  ∀ (l : Nat) (id : U32), labels[l]? = some id → id ≠ ssa.program.NONE →
    ∃ j info, funcs[j]? = some info ∧ j % 2 ^ 32 = id.val ∧ info.module.val = k % 2 ^ 32

private theorem LabelsOf.extend {k : Nat} {labels : List U32} {funcs rest : List ssa.program.FuncInfo}
    (held : LabelsOf k labels funcs) : LabelsOf k labels (funcs ++ rest) := by
  intro l id found named
  obtain ⟨j, info, row, wrap, module⟩ := held l id found named
  exact ⟨j, info, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp row).1).trans row, wrap, module⟩

private theorem labels_none (k n : Nat) (funcs : List ssa.program.FuncInfo) :
    LabelsOf k (List.replicate n ssa.program.NONE) funcs := by
  intro l id found named
  rw [List.getElem?_replicate] at found
  split at found
  · exact (named (Option.some.inj found).symm).elim
  · cases found

/-- Registering a function writes its new row number at its entry label and
appends a row for this module. -/
private theorem register_labels {m : beam.BeamModule} {mi start header stop : Usize}
    {modAtom : U32} {atoms labels updatedLabels : Slice U32}
    {tables updated : ssa.program.Tables}
    (run : ssa.program.register_function mi m modAtom atoms labels
      tables (start, header, stop) = ok (.Ok (), updatedLabels, updated))
    (held : LabelsOf mi.val labels.val tables.funcs.val) :
    LabelsOf mi.val updatedLabels.val updated.funcs.val ∧ ∃ rest, updated.funcs.val = tables.funcs.val ++ rest := by
  unfold ssa.program.register_function at run
  simp only [lift, bind_ok] at run
  obtain ⟨operands, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases operands with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok pair =>
    obtain ⟨_, _⟩ := pair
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
      obtain ⟨entry, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, back⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨packed, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases packed with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok _ =>
        simp only [bind_ok] at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        simp at run
        obtain ⟨rfl, rfl⟩ := run
        unfold Slice.index_mut_usize at opened
        obtain ⟨_, _, opened⟩ := (bind_eq_ok _ _ _).mp opened
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective opened)
        have grown := push_ok _ _ _ pushed
        refine ⟨?_, _, grown⟩
        intro l id found named
        rw [Slice.set_val_eq] at found
        simp only []
        rw [grown]
        by_cases here : (UScalar.cast .Usize entry : Usize).val = l
        · rw [← here, List.getElem?_set_self' ] at found
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found
          refine ⟨tables.funcs.val.length, _, List.getElem?_concat_length .., ?_, ?_⟩
          · simp [UScalar.cast_val_eq]
          · simp [UScalar.cast_val_eq]
        · rw [List.getElem?_set_ne here] at found
          exact (held l id found named).imp fun _ ⟨info, row, rest⟩ => ⟨info, List.getElem?_append_left (List.getElem?_eq_some_iff.mp row).1 ▸ row, rest⟩
/-- The labels a module builder returns, with the function rows it appended. -/
private def BuiltLabels (k : Nat) (funcs : List ssa.program.FuncInfo)
    (out : core.result.Result (alloc.vec.Vec U32) CompileError × ssa.program.Tables) : Prop :=
  match out.1 with
  | .Ok labels => LabelsOf k labels.val out.2.funcs.val ∧ ∃ rest, out.2.funcs.val = funcs ++ rest
  | .Err _ => True

private theorem module_functions_labels {mi : Usize} {m : beam.BeamModule} {modAtom : U32}
    {atoms : Slice U32} {tab : ssa.program.Tables} :
    Post (ssa.program.module_functions mi m modAtom atoms tab) (BuiltLabels mi.val tab.funcs.val) := by
  intro out run
  unfold ssa.program.module_functions at run
  simp only [lift, bind_ok] at run
  obtain ⟨initial, resized, run⟩ := (bind_eq_ok _ _ _).mp run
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
    have empty : ∃ n, initial.val = List.replicate n ssa.program.NONE := by
      have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
        (UScalar.cast .Usize m.label_count) ssa.program.NONE rfl
      obtain ⟨made, madeAt, value⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp spec
      obtain rfl := Result.ok_injective (madeAt.symm.trans resized)
      exact ⟨_, by simpa [List.resize] using value⟩
    obtain ⟨_, empty⟩ := empty
    refine post_loop (invariant := fun (state : ssa.program.Tables × alloc.vec.Vec U32 × Usize) =>
        LabelsOf mi.val state.2.1.val state.1.funcs.val ∧ ∃ rest, state.1.funcs.val = tab.funcs.val ++ rest)
      ⟨by rw [empty]; exact labels_none _ _ _, [], by simp⟩ ?_ out run
    rintro ⟨current, labels, f⟩ ⟨held, rest, grown⟩ step stepped
    dsimp only at stepped
    unfold ssa.program.module_functions_loop.body at stepped
    dsimp only at stepped
    split at stepped
    · obtain rfl := Result.ok_injective stepped
      exact ⟨held, rest, grown⟩
    · obtain ⟨⟨start, header⟩, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨stop, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      simp only [lift, bind_ok] at stepped
      obtain ⟨⟨result, written, updated⟩, registered, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      cases result with
      | Ok _ =>
        obtain rfl := Result.ok_injective stepped
        obtain ⟨kept, extra, appended⟩ := register_labels registered held
        exact ⟨kept, rest ++ extra, by rw [appended, grown, List.append_assoc]⟩
      | Err _ =>
        obtain rfl := Result.ok_injective stepped
        trivial

private theorem branch_ok {α E : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok value : core.result.Result α E) =
      ok (.Continue value) := rfl

private theorem build_module_labels {mi : Usize} {m : beam.BeamModule} {atoms : ssa.atoms.AtomTable}
    {base : Usize} {decoded : Slice beam.etf.EtfTerm} {tab after : ssa.program.Tables} {mc : ssa.program.ModCtx}
    (run : ssa.program.build_module mi m atoms base decoded tab = ok (.Ok mc, after)) :
    LabelsOf mi.val mc.label_func.val after.funcs.val ∧ ∃ rest, after.funcs.val = tab.funcs.val ++ rest := by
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
    have labelled := module_functions_labels _ built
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
        obtain rfl := core.result.Result.Ok.inj made
        exact labelled

/-- Each module's labels name only rows registered for that module. -/
def ModuleLabels (mods : List ssa.program.ModCtx) (funcs : List ssa.program.FuncInfo) : Prop :=
  ∀ (k : Nat) mc, mods[k]? = some mc → LabelsOf k mc.label_func.val funcs

private theorem module_tables_labels {prog : beam.BeamProgram} {atoms : ssa.atoms.AtomTable}
    {base : Slice U32} {decoded : Slice (alloc.vec.Vec beam.etf.EtfTerm)} {tab : ssa.program.Tables} :
    Post (ssa.program.build_module_tables prog atoms base decoded tab) (fun out =>
      match out.1 with
      | .Ok (mods, _) => ModuleLabels mods.val out.2.funcs.val
      | .Err _ => True) := by
  intro out run
  unfold ssa.program.build_module_tables at run
  refine post_loop (invariant := fun (state : ssa.program.Tables × alloc.vec.Vec ssa.program.ModCtx ×
        alloc.vec.Vec (U64 × U32) × Usize) =>
      state.2.1.val.length = state.2.2.2.val ∧ ModuleLabels state.2.1.val state.1.funcs.val)
    (property := fun out =>
      match out.1 with
      | .Ok (mods, _) => ModuleLabels mods.val out.2.funcs.val
      | .Err _ => True)
    ⟨rfl, fun _ _ found => by cases found⟩ ?_ out run
  rintro ⟨current, mods, keys, mi⟩ ⟨size, held⟩ step stepped
  change mods.val.length = mi.val at size
  change ModuleLabels mods.val current.funcs.val at held
  dsimp only at stepped
  unfold ssa.program.build_module_tables_loop.body at stepped
  dsimp only at stepped
  split at stepped
  · obtain rfl := Result.ok_injective stepped
    exact held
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
      obtain ⟨fresh, rest, grown⟩ := build_module_labels built
      have appended := push_ok _ _ _ pushed
      have counted := BeamcProofs.Ssa.add1_ok _ _ advanced
      refine ⟨by simp [appended, size, counted], ?_⟩
      intro k module found
      change added.val[k]? = some module at found
      rw [appended] at found
      by_cases old : k < mods.val.length
      · rw [List.getElem?_append_left old] at found
        rw [grown]
        exact (held k module found).extend
      · rw [List.getElem?_append_right (by omega)] at found
        obtain ⟨zero, rfl⟩ : k - mods.val.length = 0 ∧ module = mc := by
          rcases h : k - mods.val.length with _ | n
          · rw [h] at found
            exact ⟨rfl, (Option.some.inj found).symm⟩
          · rw [h] at found
            cases found
        have : k = mi.val := by omega
        subst this
        exact fresh

private def SameLabels (before after : List ssa.program.ModCtx) : Prop :=
  ∀ (k : Nat) changed, after[k]? = some changed → ∃ mc, before[k]? = some mc ∧ changed.label_func = mc.label_func

private theorem SameLabels.labels {before after : List ssa.program.ModCtx} {funcs : List ssa.program.FuncInfo}
    (same : SameLabels before after) (held : ModuleLabels before funcs) : ModuleLabels after funcs := by
  intro k changed found
  obtain ⟨mc, old, labels⟩ := same k changed found
  rw [labels]
  exact held k mc old

private theorem resolve_row_labels {module : beam.BeamModule} {keys deferred : Slice (U64 × U32)}
    {ctx after : ssa.program.ModCtx} {literals literals' : alloc.vec.Vec ssa.LitNode}
    {records records' : alloc.vec.Vec ssa.SsaRecordDef} {r : core.result.Result Unit CompileError}
    (run : ssa.program.resolve_module_tables_row module keys deferred ctx literals records =
      ok (r, after, literals', records')) : after.label_func = ctx.label_func := by
  unfold ssa.program.resolve_module_tables_row at run
  obtain ⟨resolved, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases resolved with
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [← (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1]
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [← (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1]

private theorem resolve_tables_labels {prog : beam.BeamProgram} {keys deferred : Slice (U64 × U32)}
    {mods : Slice ssa.program.ModCtx} {literals : alloc.vec.Vec ssa.LitNode} :
    Post (ssa.program.resolve_module_tables prog keys deferred mods literals)
      (fun out => SameLabels mods.val out.2.1.val) := by
  intro out run
  unfold ssa.program.resolve_module_tables ssa.program.resolve_module_tables_loop at run
  refine post_loop (invariant := fun (state : Slice ssa.program.ModCtx × alloc.vec.Vec ssa.LitNode ×
        alloc.vec.Vec ssa.SsaRecordDef × Usize) => SameLabels mods.val state.1.val)
    (property := fun out => SameLabels mods.val out.2.1.val)
    (fun k changed found => ⟨changed, found, rfl⟩) ?_ out run
  rintro ⟨current, pool, records, mi⟩ held step stepped
  change SameLabels mods.val current.val at held
  dsimp only at stepped
  unfold ssa.program.resolve_module_tables_loop.body at stepped
  dsimp only at stepped
  split at stepped
  · obtain rfl := Result.ok_injective stepped
    exact held
  · obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨mc, back⟩, opened, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨result, changed, pool', records'⟩, row, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    have kept := resolve_row_labels row
    unfold Slice.index_mut_usize at opened
    obtain ⟨_, read, opened⟩ := (bind_eq_ok _ _ _).mp opened
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective opened)
    obtain ⟨_, value⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
    have updated : SameLabels mods.val (current.set mi changed).val := by
      intro k entry found
      rw [Slice.set_val_eq] at found
      by_cases here : mi.val = k
      · subst here
        rw [List.getElem?_set_self'] at found
        obtain ⟨_, inside, rfl⟩ := Option.map_eq_some_iff.mp found
        obtain ⟨original, atOriginal, same⟩ := held mi.val _ inside
        refine ⟨original, atOriginal, ?_⟩
        change changed.label_func = _
        obtain ⟨_, entry⟩ := List.getElem?_eq_some_iff.mp inside
        rw [kept, ← same, value]
        simp [entry]
      · rw [List.getElem?_set_ne here] at found
        exact held k entry found
    cases result with
    | Ok _ =>
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      exact updated
    | Err _ =>
      obtain rfl := Result.ok_injective stepped
      exact updated

/-- The production preparation gives every module labels that name only
functions registered for that module. -/
theorem prepared_module_labels {prog : beam.BeamProgram} {plan : ssa.program.LiftPlan}
    {d : Bool} (prepared : ssa.program.lift_prepare_with_on_load prog d = ok (.Ok plan)) :
    ModuleLabels plan.ctx.mods.val plan.ctx.funcs.val := by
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
    have labelled := module_tables_labels _ tables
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
            | (obtain ⟨⟨resolved, changed, _⟩, resolving, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
               have same := resolve_tables_labels _ resolving
               cases resolved with
               | Err _ =>
                 simp [core.result.Result.Insts.CoreOpsTry.branch,
                   core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
               | Ok records =>
                 change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue records)) _ = _ at prepared
                 rw [bind_ok] at prepared
                 simp at prepared
                 subst plan
                 exact same.labels labelled)
            | obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared)

/-! ### A function ID names one label of its module

`module_functions` starts every label at `NONE` and writes each new function's row number at its
entry label only, the row numbers growing and staying below `NONE` (`check_function_count`). So a
label holding an ID other than `NONE` is the only label of its module holding it. -/

/-- Off `NONE`, a module's labels name each function ID from one label only. -/
def LabelsInjective (labels : List U32) : Prop :=
  ∀ (l l' : Nat) (id : U32), id ≠ ssa.program.NONE → labels[l]? = some id → labels[l']? = some id → l = l'

private theorem LabelsInjective.set {labels : List U32} {e : Nat} {v : U32}
    (inj : LabelsInjective labels) (fresh : ∀ (l : Nat) (id : U32), labels[l]? = some id → id ≠ ssa.program.NONE → id ≠ v) :
    LabelsInjective (labels.set e v) := by
  intro l l' id named at1 at2
  by_cases h1 : e = l <;> by_cases h2 : e = l'
  · exact h1.symm.trans h2
  · subst h1
    rw [List.getElem?_set_self'] at at1
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp at1
    rw [List.getElem?_set_ne h2] at at2
    exact absurd rfl (fresh l' _ at2 named)
  · subst h2
    rw [List.getElem?_set_self'] at at2
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp at2
    rw [List.getElem?_set_ne h1] at at1
    exact absurd rfl (fresh l _ at1 named)
  · rw [List.getElem?_set_ne h1] at at1
    rw [List.getElem?_set_ne h2] at at2
    exact inj l l' id named at1 at2

private theorem labels_none_injective (n : Nat) : LabelsInjective (List.replicate n ssa.program.NONE) := by
  intro l _ id named found _
  rw [List.getElem?_replicate] at found
  split at found
  · exact (named (Option.some.inj found).symm).elim
  · cases found

/-- Registering a function keeps the labels injective off `NONE`: its row number is new. -/
private theorem register_injective {m : beam.BeamModule} {mi start header stop : Usize}
    {modAtom : U32} {atoms labels updatedLabels : Slice U32}
    {tables updated : ssa.program.Tables}
    (run : ssa.program.register_function mi m modAtom atoms labels
      tables (start, header, stop) = ok (.Ok (), updatedLabels, updated))
    (held : LabelsOf mi.val labels.val tables.funcs.val) (inj : LabelsInjective labels.val) :
    LabelsInjective updatedLabels.val := by
  unfold ssa.program.register_function at run
  simp only [lift, bind_ok] at run
  obtain ⟨operands, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases operands with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok pair =>
    obtain ⟨_, _⟩ := pair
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
      have small := LiftProgram.check_function_count_ok countRun
      simp only [bind_ok] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨entry, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, back⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨packed, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases packed with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok _ =>
        simp only [bind_ok] at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        simp at run
        obtain ⟨rfl, rfl⟩ := run
        unfold Slice.index_mut_usize at opened
        obtain ⟨_, _, opened⟩ := (bind_eq_ok _ _ _).mp opened
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective opened)
        rw [Slice.set_val_eq]
        refine LabelsInjective.set inj fun l id found named same => ?_
        obtain ⟨j, _, row, wrap, _⟩ := held l id found named
        have below := (List.getElem?_eq_some_iff.mp row).1
        have value := congrArg UScalar.val same
        have small' : tables.funcs.val.length < 2 ^ 32 - 1 := by simpa using small
        simp [UScalar.cast_val_eq] at value
        have : id.val ≤ j := wrap ▸ Nat.mod_le _ _
        omega

private theorem module_functions_injective {mi : Usize} {m : beam.BeamModule} {modAtom : U32}
    {atoms : Slice U32} {tab : ssa.program.Tables} :
    Post (ssa.program.module_functions mi m modAtom atoms tab) (fun out =>
      match out.1 with
      | .Ok labels => LabelsInjective labels.val
      | .Err _ => True) := by
  intro out run
  unfold ssa.program.module_functions at run
  simp only [lift, bind_ok] at run
  obtain ⟨initial, resized, run⟩ := (bind_eq_ok _ _ _).mp run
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
    have empty : ∃ n, initial.val = List.replicate n ssa.program.NONE := by
      have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
        (UScalar.cast .Usize m.label_count) ssa.program.NONE rfl
      obtain ⟨made, madeAt, value⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp spec
      obtain rfl := Result.ok_injective (madeAt.symm.trans resized)
      exact ⟨_, by simpa [List.resize] using value⟩
    obtain ⟨_, empty⟩ := empty
    refine post_loop (invariant := fun (state : ssa.program.Tables × alloc.vec.Vec U32 × Usize) =>
        LabelsOf mi.val state.2.1.val state.1.funcs.val ∧ LabelsInjective state.2.1.val)
      (property := fun out =>
        match out.1 with
        | .Ok labels => LabelsInjective labels.val
        | .Err _ => True)
      ⟨by rw [empty]; exact labels_none _ _ _, by rw [empty]; exact labels_none_injective _⟩ ?_ out run
    rintro ⟨current, labels, f⟩ ⟨held, inj⟩ step stepped
    dsimp only at stepped
    unfold ssa.program.module_functions_loop.body at stepped
    dsimp only at stepped
    split at stepped
    · obtain rfl := Result.ok_injective stepped
      exact inj
    · obtain ⟨⟨start, header⟩, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨stop, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      simp only [lift, bind_ok] at stepped
      obtain ⟨⟨result, written, updated⟩, registered, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      cases result with
      | Ok _ =>
        obtain rfl := Result.ok_injective stepped
        exact ⟨(register_labels registered held).1, register_injective registered held inj⟩
      | Err _ =>
        obtain rfl := Result.ok_injective stepped
        trivial

private theorem build_module_injective {mi : Usize} {m : beam.BeamModule} {atoms : ssa.atoms.AtomTable}
    {base : Usize} {decoded : Slice beam.etf.EtfTerm} {tab after : ssa.program.Tables} {mc : ssa.program.ModCtx}
    (run : ssa.program.build_module mi m atoms base decoded tab = ok (.Ok mc, after)) :
    LabelsInjective mc.label_func.val := by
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
    have inj := module_functions_injective _ built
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
        obtain rfl := core.result.Result.Ok.inj made
        exact inj

/-- Every module's labels are injective off `NONE`. -/
def ModulesInjective (mods : List ssa.program.ModCtx) : Prop :=
  ∀ (k : Nat) mc, mods[k]? = some mc → LabelsInjective mc.label_func.val

private theorem module_tables_injective {prog : beam.BeamProgram} {atoms : ssa.atoms.AtomTable}
    {base : Slice U32} {decoded : Slice (alloc.vec.Vec beam.etf.EtfTerm)} {tab : ssa.program.Tables} :
    Post (ssa.program.build_module_tables prog atoms base decoded tab) (fun out =>
      match out.1 with
      | .Ok (mods, _) => ModulesInjective mods.val
      | .Err _ => True) := by
  intro out run
  unfold ssa.program.build_module_tables at run
  refine post_loop (invariant := fun (state : ssa.program.Tables × alloc.vec.Vec ssa.program.ModCtx ×
        alloc.vec.Vec (U64 × U32) × Usize) => ModulesInjective state.2.1.val)
    (property := fun out =>
      match out.1 with
      | .Ok (mods, _) => ModulesInjective mods.val
      | .Err _ => True)
    (fun _ _ found => by cases found) ?_ out run
  rintro ⟨current, mods, keys, mi⟩ held step stepped
  change ModulesInjective mods.val at held
  dsimp only at stepped
  unfold ssa.program.build_module_tables_loop.body at stepped
  dsimp only at stepped
  split at stepped
  · obtain rfl := Result.ok_injective stepped
    exact held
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
      have fresh := build_module_injective built
      have appended := push_ok _ _ _ pushed
      intro k module found
      change added.val[k]? = some module at found
      rw [appended] at found
      by_cases old : k < mods.val.length
      · rw [List.getElem?_append_left old] at found
        exact held k module found
      · rw [List.getElem?_append_right (by omega)] at found
        obtain rfl : module = mc := by
          rcases h : k - mods.val.length with _ | n
          · rw [h] at found
            exact (Option.some.inj found).symm
          · rw [h] at found
            cases found
        exact fresh

/-- **The production preparation names each function from one label of its module**: off `NONE`,
every module's `label_func` is injective. -/
theorem prepared_labels_injective {prog : beam.BeamProgram} {plan : ssa.program.LiftPlan}
    {d : Bool} (prepared : ssa.program.lift_prepare_with_on_load prog d = ok (.Ok plan)) :
    ModulesInjective plan.ctx.mods.val := by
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
    have inj := module_tables_injective _ tables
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
        split at prepared
        all_goals
          repeat (first
            | (obtain ⟨⟨resolved, changed, _⟩, resolving, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
               have same := resolve_tables_labels _ resolving
               cases resolved with
               | Err _ =>
                 simp [core.result.Result.Insts.CoreOpsTry.branch,
                   core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
               | Ok records =>
                 change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue records)) _ = _ at prepared
                 rw [bind_ok] at prepared
                 simp at prepared
                 subst plan
                 intro k changed' found
                 obtain ⟨mc, old, labels⟩ := same k changed' found
                 rw [labels]
                 exact inj k mc old)
            | obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared)

/-- Distinct `u32` function IDs bound the number of installed functions. -/
private theorem functions_fit {program : ssa.SsaProgram}
    (unique : (program.functions.val.map (fun f => f.id.val)).Nodup) : program.functions.val.length ≤ 2 ^ 32 := by
  have within : program.functions.val.map (fun f => f.id.val) ⊆ List.range (2 ^ 32) := by
    intro n member
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (by scalar_tac)
  simpa using (unique.subperm within).length_le

/-- In a program the production lifter compiles, the labels of module `k`
select functions compiled for module `k`. -/
theorem LocalLabels.of_program {prog : beam.BeamProgram} {program : ssa.SsaProgram} {plan : ssa.program.LiftPlan}
    {k : Nat} {mc : ssa.program.ModCtx}
    {mode : Std.U64} (compiled : ssa.program.lift_program_mode prog mode = ok (.Ok program))
    (prepared : ssa.program.lift_prepare prog = ok (.Ok plan))
    (unique : (program.functions.val.map (fun f => f.id.val)).Nodup)
    (moduleAt : plan.ctx.mods.val[k]? = some mc) (small : k < 2 ^ 32) :
    LocalLabels program mc.label_func.val mc.mod_atom.val := by
  intro label id f labelAt named row
  obtain ⟨j, info, funcAt, wrap, module⟩ := prepared_module_labels prepared k mc moduleAt label id labelAt named
  obtain ⟨plan', prepared', _, lifted, _⟩ := LiftProgram.lift_program_tables compiled
  obtain rfl : plan' = plan := core.result.Result.Ok.inj (Result.ok_injective (prepared'.symm.trans prepared))
  have rows := LiftProgram.lift_program_functions_rows lifted
  let index := UScalar.cast .Usize id
  have number : index.val = id.val := BeamcProofs.Ssa.cast_usize id
  obtain ⟨_, _, run, _⟩ := rows.2 index f (by rwa [number])
  obtain ⟨info', _, mc', funcAt', _, modAt', _, atom, _⟩ := LiftFunction.lift_function_emission run
  have inside := (List.getElem?_eq_some_iff.mp funcAt).1
  have fits := functions_fit unique
  have same : j = id.val := by
    rw [← wrap, Nat.mod_eq_of_lt (by omega)]
  have castBack : (UScalar.cast .U32 index : U32).val = id.val := by
    rw [UScalar.cast_val_eq, number]
    exact Nat.mod_eq_of_lt id.hBounds
  rw [castBack, ← same, funcAt] at funcAt'
  obtain rfl := Option.some.inj funcAt'
  rw [module, Nat.mod_eq_of_lt small, moduleAt] at modAt'
  obtain rfl := Option.some.inj modAt'
  rw [atom]

end BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
