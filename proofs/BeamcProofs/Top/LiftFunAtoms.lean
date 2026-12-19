import BeamcProofs.Sim.BeamToSsa.LiftFuncRows
import BeamcProofs.Top.LiftAtomMap
import BeamcProofs.Top.LiftHopF0PrepareExports

/-! # The name atom of every prepared function row

`register_function` reads a function's name from the second operand of its `func_info` through the
module's atom map (`registered_function_row`). Every row of the prepared plan therefore names the
atom its module's final atom map gives that operand (`prepared_fun_atoms`); import resolution keeps
the atom maps (`LiftAtomMap.resolve_tables_maps`). -/

namespace BeamcProofs.Sim.BeamToSsa.LiftFunAtoms

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open LiftEmissionGrowth (Post post_loop flow)

/-- A row of module `mi` registered from the `func_info` at its `info_idx`, named through `atoms`. -/
def NewRow (mi : Nat) (m : beam.BeamModule) (atoms : List U32) (info : ssa.program.FuncInfo) : Prop :=
  info.module.val = mi % 2 ^ 32 ∧ ∃ (ins : beam.BeamInstr) (x : U32),
    m.code.val[info.info_idx.val]? = some ins ∧ ins.args.val[1]? = some (.Atom x) ∧
    atoms[x.val]? = some info.fun_atom

theorem register_atoms {m : beam.BeamModule} {mi start header stop : Usize}
    {modAtom : U32} {atoms labels updatedLabels : Slice U32}
    {tables updated : ssa.program.Tables}
    (run : ssa.program.register_function mi m modAtom atoms labels
      tables (start, header, stop) = ok (.Ok (), updatedLabels, updated)) :
    ∀ info ∈ updated.funcs.val, info ∈ tables.funcs.val ∨ NewRow mi.val m atoms.val info := by
  obtain ⟨info, localName, appended, module, _, rh, _, operands, atomAt, _⟩ :=
    LiftProgram.registered_function_row run
  obtain ⟨ins, _, insAt, arg1, _, _⟩ := BeamcProofs.Top.PrepareExports.func_info_operands_ok operands
  intro x mem
  rw [appended] at mem
  rcases List.mem_append.mp mem with old | new
  · exact .inl old
  · rw [List.mem_singleton] at new
    subst new
    refine .inr ⟨?_, ins, localName, by rw [rh]; exact insAt, arg1, atomAt⟩
    rw [module, UScalar.cast_val_eq]; rfl

/-- What `module_functions` appends: rows of module `mi` named through its atom map. -/
def BuiltAtoms (mi : Nat) (m : beam.BeamModule) (atoms : List U32) (tab : ssa.program.Tables)
    (out : core.result.Result (alloc.vec.Vec U32) beamc_core.CompileError × ssa.program.Tables) : Prop :=
  match out.1 with
  | .Ok _ => ∀ info ∈ out.2.funcs.val, info ∈ tab.funcs.val ∨ NewRow mi m atoms info
  | .Err _ => True

theorem module_functions_atoms {mi : Usize} {m : beam.BeamModule} {modAtom : U32}
    {atoms : Slice U32} {tab : ssa.program.Tables} :
    Post (ssa.program.module_functions mi m modAtom atoms tab) (BuiltAtoms mi.val m atoms.val tab) := by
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
    refine post_loop (invariant := fun (state : ssa.program.Tables × alloc.vec.Vec U32 × Usize) =>
        ∀ info ∈ state.1.funcs.val, info ∈ tab.funcs.val ∨ NewRow mi.val m atoms.val info)
      (fun info mem => .inl mem) ?_ out run
    rintro ⟨current, labels, f⟩ inv step stepped
    dsimp only at stepped
    unfold ssa.program.module_functions_loop.body at stepped
    dsimp only at stepped
    split at stepped
    · obtain rfl := Result.ok_injective stepped
      exact inv
    · obtain ⟨⟨start, header⟩, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨stop, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      simp only [lift, bind_ok] at stepped
      obtain ⟨⟨result, written, updated⟩, registered, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      cases result with
      | Err _ =>
        obtain rfl := Result.ok_injective stepped
        trivial
      | Ok _ =>
        obtain rfl := Result.ok_injective stepped
        intro x mem
        rcases register_atoms registered x mem with old | fresh
        · exact inv x old
        · first
          | exact .inr fresh
          | exact .inr (by simpa [alloc.vec.Vec.deref] using fresh)
          | exact .inr (by simpa using fresh)

private theorem branch_ok {α E : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok value : core.result.Result α E) =
      ok (.Continue value) := rfl

theorem build_module_atoms {mi : Usize} {m : beam.BeamModule}
    {atoms : ssa.atoms.AtomTable} {base : Usize} {decoded : Slice beam.etf.EtfTerm}
    {tab after : ssa.program.Tables} {mc : ssa.program.ModCtx}
    (run : ssa.program.build_module mi m atoms base decoded tab = ok (.Ok mc, after)) :
    ∀ info ∈ after.funcs.val, info ∈ tab.funcs.val ∨ NewRow mi.val m mc.atom_map.val info := by
  unfold ssa.program.build_module at run
  obtain ⟨⟨atoms1, map1⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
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
    have rows := module_functions_atoms _ built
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
        simp only [BuiltAtoms] at rows
        dsimp only
        intro info mem
        rcases rows info mem with old | fresh
        · exact .inl old
        · exact .inr fresh

/-- Every row names its module's atom-map entry of its `func_info`'s name operand. -/
def FuncAtoms (modules : List beam.BeamModule) (mods : List ssa.program.ModCtx)
    (funcs : List ssa.program.FuncInfo) : Prop :=
  ∀ info ∈ funcs, ∃ (k : Nat) (m : beam.BeamModule) (mc : ssa.program.ModCtx),
    modules[k]? = some m ∧ mods[k]? = some mc ∧ NewRow k m mc.atom_map.val info

theorem module_tables_atoms {prog : beam.BeamProgram} {atoms : ssa.atoms.AtomTable}
    {base : Slice U32} {decoded : Slice (alloc.vec.Vec beam.etf.EtfTerm)} {tab : ssa.program.Tables}
    (empty : tab.funcs.val = []) :
    Post (ssa.program.build_module_tables prog atoms base decoded tab) (fun out =>
      match out.1 with
      | .Ok (mods, _) => FuncAtoms prog.modules.val mods.val out.2.funcs.val
      | .Err _ => True) := by
  intro out run
  unfold ssa.program.build_module_tables at run
  refine post_loop (invariant := fun (state : ssa.program.Tables × alloc.vec.Vec ssa.program.ModCtx ×
        alloc.vec.Vec (U64 × U32) × Usize) =>
      state.2.1.val.length = state.2.2.2.val ∧ FuncAtoms prog.modules.val state.2.1.val state.1.funcs.val)
    (property := fun out =>
      match out.1 with
      | .Ok (mods, _) => FuncAtoms prog.modules.val mods.val out.2.funcs.val
      | .Err _ => True)
    ⟨rfl, fun info mem => by rw [empty] at mem; cases mem⟩ ?_ out run
  rintro ⟨current, mods, keys, mi⟩ ⟨size, held⟩ step stepped
  change mods.val.length = mi.val at size
  change FuncAtoms prog.modules.val mods.val current.funcs.val at held
  dsimp only at stepped
  unfold ssa.program.build_module_tables_loop.body at stepped
  dsimp only at stepped
  split at stepped
  · obtain rfl := Result.ok_injective stepped
    exact held
  · obtain ⟨bm, hbm, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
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
      have fresh := build_module_atoms built
      obtain ⟨hmi, bmEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbm
      have atModule : prog.modules.val[mi.val]? = some bm := by
        rw [List.getElem?_eq_getElem hmi, bmEq]
      have appended := BeamcProofs.Ssa.push_ok _ _ _ pushed
      have counted := BeamcProofs.Ssa.add1_ok _ _ advanced
      refine ⟨by simp [appended, size, counted], ?_⟩
      intro info mem
      change info ∈ updated.funcs.val at mem
      change ∃ (k : Nat) (m : beam.BeamModule) (mc' : ssa.program.ModCtx),
        prog.modules.val[k]? = some m ∧ added.val[k]? = some mc' ∧ NewRow k m mc'.atom_map.val info
      rcases fresh info mem with old | new
      · obtain ⟨k, m, mc', atK, modK, row⟩ := held info old
        refine ⟨k, m, mc', atK, ?_, row⟩
        rw [appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp modK).1]
        exact modK
      · refine ⟨mi.val, bm, mc, atModule, ?_, new⟩
        rw [appended, List.getElem?_append_right (by omega), size, Nat.sub_self]
        rfl

/-- `FuncAtoms` read through atom maps that import resolution kept. -/
theorem funcs_of_maps {modules : List beam.BeamModule} {mods changed : List ssa.program.ModCtx}
    {funcs : List ssa.program.FuncInfo} (named : FuncAtoms modules mods funcs)
    (same : BeamcProofs.Top.LiftAtomMap.SameMaps mods changed) :
    ∀ info ∈ funcs, ∃ (k : Nat) (m : beam.BeamModule),
      modules[k]? = some m ∧ info.module.val = k % 2 ^ 32 ∧
      ∃ (ins : beam.BeamInstr) (x : U32), m.code.val[info.info_idx.val]? = some ins ∧
        ins.args.val[1]? = some (.Atom x) ∧
        ∀ mc, changed[k]? = some mc → mc.atom_map.val[x.val]? = some info.fun_atom := by
  intro info mem
  obtain ⟨k, m, mc, atK, modK, row⟩ := named info mem
  obtain ⟨module, ins, x, insAt, arg1, mapped⟩ := row
  refine ⟨k, m, atK, module, ins, x, insAt, arg1, fun mc' found => ?_⟩
  obtain ⟨mc'', old, eq⟩ := same k mc' found
  rw [modK] at old
  obtain rfl := Option.some.inj old
  rw [eq]
  exact mapped

set_option maxHeartbeats 1600000 in
/-- **The name atom of every prepared row.** Row `info` of module `k` was registered from the
`func_info` at `info.info_idx`, whose name operand `x` the module's final atom map sends to
`info.fun_atom`. -/
theorem prepared_fun_atoms {prog : beam.BeamProgram} {plan : ssa.program.LiftPlan}
    {d : Bool} (prepared : ssa.program.lift_prepare_with_on_load prog d = ok (.Ok plan)) :
    ∀ info ∈ plan.ctx.funcs.val, ∃ (k : Nat) (m : beam.BeamModule),
      prog.modules.val[k]? = some m ∧ info.module.val = k % 2 ^ 32 ∧
      ∃ (ins : beam.BeamInstr) (x : U32), m.code.val[info.info_idx.val]? = some ins ∧
        ins.args.val[1]? = some (.Atom x) ∧
        ∀ mc, plan.ctx.mods.val[k]? = some mc → mc.atom_map.val[x.val]? = some info.fun_atom := by
  unfold ssa.program.lift_prepare_with_on_load at prepared
  simp only [lift, bind_ok] at prepared
  obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨_, col1⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨collected, col2⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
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
    have named := module_tables_atoms (by rfl) _ tables
    cases built with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
    | Ok result =>
      obtain ⟨mods, modKeys⟩ := result
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (mods, modKeys))) _ = _ at prepared
      have named' : FuncAtoms prog.modules.val mods.val tab.funcs.val := named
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
               have same := BeamcProofs.Top.LiftAtomMap.resolve_tables_maps _ resolving
               cases resolved with
               | Err _ =>
                 simp [core.result.Result.Insts.CoreOpsTry.branch,
                   core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
               | Ok records =>
                 change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue records)) _ = _ at prepared
                 rw [bind_ok] at prepared
                 simp at prepared
                 subst plan
                 exact funcs_of_maps named' same)
            | obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared)

end BeamcProofs.Sim.BeamToSsa.LiftFunAtoms
