import BeamcProofs.Sim.BeamToSsa.LiftPreparedLabels
import BeamcProofs.Sim.BeamToSsa.LiftProgram
import BeamcProofs.Sim.BeamToSsa.LiftF0Rows

/-! # Function rows of the prepared plan

Every row of `plan.ctx.funcs` that `lift_prepare` builds is cut from a row of
`scan_functions` of its module, the way `build_module` cuts it: start and
`func_info` index from scanned row `f`, end at the start of row `f + 1`, or at
the last instruction for the last row (`RowOf`). The narrow certified build
checks its range conditions on exactly these cuts (`check_narrow`,
`function_ranges_ok`), so they hold of every prepared row. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftFuncRows

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open LiftEmissionGrowth (Post post_loop flow)

/-- The end `build_module` gives scanned row `f`: the start of row `f + 1`, or the last
instruction of the module after the last row. -/
def rowEnd (m : beam.BeamModule) (rows : List (Usize × Usize)) (f : Nat) : Nat :=
  if h : f + 1 < rows.length then rows[f + 1].1.val else m.code.val.length - 1

/-- A function row cut from scanned row `f` of module `mi`. -/
def RowOf (modules : List beam.BeamModule) (info : ssa.program.FuncInfo) : Prop :=
  ∃ (mi : Nat) (m : beam.BeamModule) (rows : alloc.vec.Vec (Usize × Usize)) (f : Nat)
    (hf : f < rows.val.length),
    modules[mi]? = some m ∧ info.module.val = mi % 2 ^ 32 ∧
    ssa.program.scan_functions m = ok (.Ok rows) ∧
    info.start = rows.val[f].1 ∧ info.info_idx = rows.val[f].2 ∧
    info.«end».val = rowEnd m rows.val f ∧
    ssa.program.check_function_end m info.«end» = ok (.Ok ()) ∧
    ∃ localName, ssa.program.func_info_operands m info.info_idx = ok (.Ok (localName, info.arity))

private theorem vlen {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.len v).val = v.val.length := by
  rw [alloc.vec.Vec.len_val]; try rfl

/-- What a module builder returned: on success every row is cut from a scan. -/
private def BuiltRows (modules : List beam.BeamModule) {α : Type}
    (out : core.result.Result α CompileError × ssa.program.Tables) : Prop :=
  match out.1 with
  | .Ok _ => ∀ info ∈ out.2.funcs.val, RowOf modules info
  | .Err _ => True

private theorem module_functions_rows {modules : List beam.BeamModule} {mi : Usize}
    {m : beam.BeamModule} {modAtom : U32} {atoms : Slice U32} {tab : ssa.program.Tables}
    (atModule : modules[mi.val]? = some m) (held : ∀ info ∈ tab.funcs.val, RowOf modules info) :
    Post (ssa.program.module_functions mi m modAtom atoms tab) (BuiltRows modules) := by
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
        ∀ info ∈ state.1.funcs.val, RowOf modules info) held ?_ out run
    rintro ⟨current, labels, f⟩ inv step stepped
    dsimp only at stepped
    unfold ssa.program.module_functions_loop.body at stepped
    dsimp only at stepped
    split at stepped
    · obtain rfl := Result.ok_injective stepped
      exact inv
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
        obtain ⟨info, localName, appended, module, rs, rh, re, operands, _⟩ :=
          LiftProgram.registered_function_row registered
        have ended := LiftProgram.registered_function_end registered
        intro x mem
        change x ∈ updated.funcs.val at mem
        rw [appended] at mem
        rcases List.mem_append.mp mem with old | new
        · exact inv x old
        · rw [List.mem_singleton] at new
          subst new
          obtain ⟨fIn, rowAt⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ atRow
          have f1v := BeamcProofs.Ssa.add1_ok _ _ hf1
          refine ⟨mi.val, m, ranges, f.val, fIn, atModule, ?_, scanRun, ?_, ?_, ?_, by rw [re]; exact ended, localName, ?_⟩
          rotate_right
          · rw [rh]; exact operands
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

private theorem build_module_rows {modules : List beam.BeamModule} {mi : Usize} {m : beam.BeamModule}
    {atoms : ssa.atoms.AtomTable} {base : Usize} {decoded : Slice beam.etf.EtfTerm}
    {tab after : ssa.program.Tables} {mc : ssa.program.ModCtx}
    (atModule : modules[mi.val]? = some m) (held : ∀ info ∈ tab.funcs.val, RowOf modules info)
    (run : ssa.program.build_module mi m atoms base decoded tab = ok (.Ok mc, after)) :
    ∀ info ∈ after.funcs.val, RowOf modules info := by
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
    have rows : BuiltRows modules (functions, tables) := by
      refine module_functions_rows atModule ?_ _ built
      exact held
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

private theorem module_tables_rows {prog : beam.BeamProgram} {atoms : ssa.atoms.AtomTable}
    {base : Slice U32} {decoded : Slice (alloc.vec.Vec beam.etf.EtfTerm)} {tab : ssa.program.Tables}
    (held : ∀ info ∈ tab.funcs.val, RowOf prog.modules.val info) :
    Post (ssa.program.build_module_tables prog atoms base decoded tab) (BuiltRows prog.modules.val) := by
  intro out run
  unfold ssa.program.build_module_tables at run
  refine post_loop (invariant := fun (state : ssa.program.Tables × alloc.vec.Vec ssa.program.ModCtx ×
        alloc.vec.Vec (U64 × U32) × Usize) => ∀ info ∈ state.1.funcs.val, RowOf prog.modules.val info)
    (property := BuiltRows prog.modules.val) held ?_ out run
  rintro ⟨current, mods, keys, mi⟩ inv step stepped
  dsimp only at stepped
  unfold ssa.program.build_module_tables_loop.body at stepped
  dsimp only at stepped
  split at stepped
  · obtain rfl := Result.ok_injective stepped
    exact inv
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
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      obtain ⟨inside, atM⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ atBm
      have atModule : prog.modules.val[mi.val]? = some bm := by
        rw [List.getElem?_eq_getElem inside, atM]
      exact build_module_rows atModule inv built

/-- **Every prepared function row is cut from a scan** of its module, the way `build_module`
cuts it. -/
theorem prepared_rows {prog : beam.BeamProgram} {plan : ssa.program.LiftPlan}
    {d : Bool} (prepared : ssa.program.lift_prepare_with_on_load prog d = ok (.Ok plan)) :
    ∀ info ∈ plan.ctx.funcs.val, RowOf prog.modules.val info := by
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
    have rows := module_tables_rows (prog := prog)
      (by intro info mem; simp at mem) _ tables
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

/-! ## The range conditions -/

/-- The conditions `range_ok` checks of one function range: the leading label strictly before
`func_info` with only line annotations between them (`LineOp`) and no other label up to it, the
entry label right after `func_info` and strictly inside the range, no other `func_info` in the
range, and `stop + 2` inside `u32`. -/
def RangeOk (m : beam.BeamModule) (start info stop : Nat) : Prop :=
  start < info ∧ info + 1 < stop ∧ stop < 2 ^ 32 - 2 ∧
  LiftF0Split.opAt m.code (info + 1) = some beam.opcodes.OP_LABEL ∧
  ∀ k (hk : k < m.code.val.length), start ≤ k → k < stop →
    (m.code.val[k].opcode = 2#u16 → k = info) ∧
    (start < k → k ≤ info → m.code.val[k].opcode ≠ beam.opcodes.OP_LABEL) ∧
    (start < k → k < info → LiftF0Rows.LineOp m.code.val[k].opcode)

/-- What `function_ranges_ok` accepts of a module: every range cut from its scan, the way
`build_module` cuts it, meets `RangeOk`. -/
def FunctionRanges (m : beam.BeamModule) : Prop :=
  ∃ rows : alloc.vec.Vec (Usize × Usize), ssa.program.scan_functions m = ok (.Ok rows) ∧
    ∀ f (hf : f < rows.val.length), RangeOk m rows.val[f].1.val rows.val[f].2.val (rowEnd m rows.val f)

/-- **`F0Function` of every prepared row** of a program whose instructions are all F0, whose
module ranges pass `function_ranges_ok`, and whose module count fits `u32` (a row names its
module by the `u32` cast of its index). -/
theorem f0Function_of_ranges {prog : beam.BeamProgram} {plan : ssa.program.LiftPlan}
    (prepared : ssa.program.lift_prepare prog = ok (.Ok plan))
    (allowed : ∀ m ∈ prog.modules.val, ∀ ins ∈ m.code.val, LiftAdmit.Admitted ins)
    (ranges : ∀ m ∈ prog.modules.val, FunctionRanges m)
    (few : prog.modules.val.length ≤ 2 ^ 32 - 1) :
    ∀ (fid : Nat) info m, plan.ctx.funcs.val[fid]? = some info →
      prog.modules.val[info.module.val]? = some m → LiftF0Rows.F0Function m info := by
  intro fid info m atInfo atModule
  obtain ⟨mi, m', rows, f, hf, atM', moduleIs, scanned, startIs, infoIs, endIs, -⟩ :=
    prepared_rows prepared info (List.mem_of_getElem? atInfo)
  have miSmall : mi < prog.modules.val.length := (List.getElem?_eq_some_iff.mp atM').1
  have sameIndex : info.module.val = mi := by rw [moduleIs]; exact Nat.mod_eq_of_lt (by omega)
  rw [sameIndex, atM'] at atModule
  obtain rfl := Option.some.inj atModule
  have mem : m' ∈ prog.modules.val := List.mem_of_getElem? atM'
  obtain ⟨rows', scanned', ok'⟩ := ranges m' mem
  rw [scanned] at scanned'
  have same : rows = rows' := by
    have := Result.ok_injective scanned'
    cases this; rfl
  subst same
  obtain ⟨lt1, lt2, small, entry, inside⟩ := ok' f hf
  try simp only [← startIs, ← infoIs, ← endIs] at lt1
  try simp only [← startIs, ← infoIs, ← endIs] at lt2
  try simp only [← startIs, ← infoIs, ← endIs] at small
  try simp only [← startIs, ← infoIs, ← endIs] at entry
  try simp only [← startIs, ← infoIs, ← endIs] at inside
  exact {
    code := allowed m' mem
    noLabel := by
      intro p after upto
      unfold LiftF0Split.opAt
      rcases e : m'.code.val[p]? with _ | ins
      · simp
      · obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.mp e
        have := (inside p hp (by omega) (by omega)).2.1 after upto
        simpa using this
    entryLabel := entry
    order := ⟨lt1, lt2⟩
    fits := by omega
    infoOnly := by
      intro i ins from' before atIns isInfo
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp atIns
      exact (inside i hi from' before).1 isInfo
    headLines := by
      intro i ins after before atIns
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp atIns
      exact (inside i hi (by omega) (by have := lt2; omega)).2.2 after before }

/-- **Every prepared function ends at a label or `int_code_end`** of the module its row names
(`register_function`'s `check_function_end`), when the module count fits `u32` (a row names its
module by the `u32` cast of its index). -/
theorem prepared_function_end {prog : beam.BeamProgram} {plan : ssa.program.LiftPlan}
    (prepared : ssa.program.lift_prepare prog = ok (.Ok plan))
    (few : prog.modules.val.length ≤ 2 ^ 32) {info : ssa.program.FuncInfo} {m : beam.BeamModule}
    (mem : info ∈ plan.ctx.funcs.val) (atModule : prog.modules.val[info.module.val]? = some m) :
    ∃ ins, m.code.val[info.«end».val]? = some ins ∧
      (ins.opcode = beam.opcodes.OP_LABEL ∨ ins.opcode = beam.opcodes.OP_INT_CODE_END) := by
  obtain ⟨mi, m', _, _, _, atM', moduleIs, _, _, _, _, ended, _⟩ := prepared_rows prepared info mem
  have miSmall : mi < prog.modules.val.length := (List.getElem?_eq_some_iff.mp atM').1
  have sameIndex : info.module.val = mi := by rw [moduleIs]; exact Nat.mod_eq_of_lt (by omega)
  rw [sameIndex, atM'] at atModule
  obtain rfl := Option.some.inj atModule
  exact LiftProgram.check_function_end_ok ended

end BeamcProofs.Sim.BeamToSsa.LiftFuncRows

namespace BeamcProofs.Sim.BeamToSsa.LiftFuncRows

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcProofs.Ssa (bind_eq_ok)
open LiftEmissionGrowth (Post post_loop flow)

/-! ## `range_ok`, `function_ranges_ok`, `first_unranged_module` -/

/-- What `range_ok`'s scan accepts at one index of the range. -/
def InRange (m : beam.BeamModule) (start info k : Nat) (hk : k < m.code.val.length) : Prop :=
  (m.code.val[k].opcode = 2#u16 → k = info) ∧
    (start < k → k ≤ info → m.code.val[k].opcode ≠ beam.opcodes.OP_LABEL) ∧
    (start < k → k < info → LiftF0Rows.LineOp m.code.val[k].opcode)

private theorem range_step_lines {start info k : Usize} {op : U16} {ok3 ok4 : Bool}
    (h4 : (if start < k then
        (if k < info then (do let b ← ssa.program.line_op op; if b then ok ok3 else ok false) else ok ok3)
      else ok ok3 : Result Bool) = ok ok4)
    (t : ok4 = true) :
    ok3 = true ∧ (start.val < k.val → k.val < info.val → LiftF0Rows.LineOp op) := by
  subst t
  split at h4
  · rename_i lt1
    split at h4
    · rename_i lt2
      obtain ⟨b, hb, h4⟩ := (bind_eq_ok _ _ _).mp h4
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h4; cases Result.ok_injective h4
      · simp only [↓reduceIte] at h4
        exact ⟨Result.ok_injective h4, fun _ _ => LiftF0Rows.line_op_true hb⟩
    · rename_i ge
      exact ⟨Result.ok_injective h4, fun _ lt => absurd lt (by have : ¬ k.val < info.val := ge; omega)⟩
  · rename_i ge
    exact ⟨Result.ok_injective h4, fun lt => absurd lt (by have : ¬ start.val < k.val := ge; omega)⟩

private theorem range_step {start info k : Usize} {op : U16} {ok2 ok3 : Bool}
    (h2 : (if op = beam.opcodes.OP_FUNC_INFO then (if k != info then ok false else ok true)
      else ok true : Result Bool) = ok ok2)
    (h3 : (if op = beam.opcodes.OP_LABEL then
        (if start < k then (if k <= info then ok false else ok ok2) else ok ok2)
      else ok ok2 : Result Bool) = ok ok3)
    (t : ok3 = true) :
    (op = 2#u16 → k.val = info.val) ∧ (start.val < k.val → k.val ≤ info.val → op ≠ beam.opcodes.OP_LABEL) := by
  subst t
  have o2 : ok2 = true := by
    split at h3
    · split at h3
      · split at h3
        · cases Result.ok_injective h3
        · exact Result.ok_injective h3
      · exact Result.ok_injective h3
    · exact Result.ok_injective h3
  subst o2
  refine ⟨fun isInfo => ?_, fun lt le isLabel => ?_⟩
  · have c : op = beam.opcodes.OP_FUNC_INFO := by rw [isInfo]; unfold beam.opcodes.OP_FUNC_INFO; rfl
    rw [if_pos c] at h2
    split at h2
    · cases Result.ok_injective h2
    · rename_i same
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at same
      rw [same]
  · rw [if_pos isLabel, if_pos (show start < k from lt), if_pos (show k ≤ info from le)] at h3
    cases Result.ok_injective h3

private theorem range_loop {m : beam.BeamModule} {start info stop : Usize} {r : Bool}
    (run : ssa.program.range_ok_loop m.code start info stop true start = ok r) (hr : r = true) :
    ∀ k (hk : k < m.code.val.length), start.val ≤ k → k < stop.val → InRange m start.val info.val k hk := by
  unfold ssa.program.range_ok_loop at run
  refine post_loop (invariant := fun (s : Bool × Usize) => s.1 = true → start.val ≤ s.2.val ∧
      ∀ k (hk : k < m.code.val.length), start.val ≤ k → k < s.2.val → InRange m start.val info.val k hk)
    (property := fun r : Bool => r = true →
      ∀ k (hk : k < m.code.val.length), start.val ≤ k → k < stop.val → InRange m start.val info.val k hk)
    (by intro _; dsimp only; exact ⟨le_refl _, fun k _ a b => absurd b (by omega)⟩) ?_ r run hr
  rintro ⟨ok1, k⟩ inv out stepped
  dsimp only at inv ⊢
  unfold ssa.program.range_ok_loop.body at stepped
  cases ok1
  · simp only [Bool.false_eq_true, ↓reduceIte] at stepped
    obtain rfl := Result.ok_injective stepped
    intro h; cases h
  · simp only [↓reduceIte] at stepped
    obtain ⟨le, held⟩ := inv rfl
    split at stepped
    · rename_i lt
      have lt' : k.val < stop.val := lt
      obtain ⟨bi, hbi, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨kIn, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbi
      obtain ⟨ok2, h2, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨ok3, h3, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨ok4, h4, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨k1, hk1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      have kv := BeamcProofs.Ssa.add1_ok _ _ hk1
      dsimp only [flow]
      intro t
      obtain ⟨t3, lines⟩ := range_step_lines h4 t
      have here := range_step h2 h3 t3
      have here : InRange m start.val info.val k.val kIn := ⟨here.1, here.2, lines⟩
      refine ⟨by omega, fun k' hk' a b => ?_⟩
      rcases Nat.lt_or_ge k' k.val with l | g
      · exact held k' hk' a l
      · have e : k' = k.val := by omega
        subst e
        exact here
    · rename_i ge
      have ge' : ¬ k.val < stop.val := ge
      obtain rfl := Result.ok_injective stepped
      dsimp only [flow]
      intro _ k' hk' a b
      exact held k' hk' a (by omega)

private theorem vlen' {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.len v).val = v.val.length := by
  rw [alloc.vec.Vec.len_val]; try rfl

private theorem u32_max_minus_one {i : U32} (h : Aeneas.Std.core.num.U32.MAX - 1#u32 = ok i) :
    (UScalar.cast .Usize i).val = 2 ^ 32 - 2 := by
  have offset := UScalar.sub_equiv Aeneas.Std.core.num.U32.MAX 1#u32
  rw [h] at offset
  have total := offset.2.1
  have m : Aeneas.Std.core.num.U32.MAX.val = 2 ^ 32 - 1 := by
    (simp [Aeneas.Std.core.num.U32.MAX]) <;> first | rfl | decide | simp [U32.rMax, U32.numBits]
  have one : (1#u32 : U32).val = 1 := rfl
  have iv : i.val = 2 ^ 32 - 2 := by omega
  rw [UScalar.cast_val_eq, iv]
  cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]

/-- `range_ok` accepts exactly a range meeting `RangeOk`. -/
theorem range_ok_true {m : beam.BeamModule} {start info stop : Usize}
    (h : ssa.program.range_ok m start info stop = ok true) :
    RangeOk m start.val info.val stop.val := by
  unfold ssa.program.range_ok at h
  split at h
  · cases Result.ok_injective h
  rename_i l1
  have lt1 : start.val < info.val := by
    have : ¬ info.val ≤ start.val := l1
    omega
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have iv := BeamcProofs.Ssa.add1_ok _ _ hi
  split at h
  · cases Result.ok_injective h
  rename_i l2
  have lt2 : info.val + 1 < stop.val := by
    have : ¬ stop.val ≤ i.val := l2
    omega
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [lift, bind_ok] at h
  split at h
  · cases Result.ok_injective h
  rename_i l3
  have lt3 : stop.val < 2 ^ 32 - 2 := by
    have : ¬ (UScalar.cast .Usize i1).val ≤ stop.val := l3
    rw [u32_max_minus_one hi1] at this
    omega
  obtain ⟨bi, hbi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨iIn, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbi
  split at h
  · cases Result.ok_injective h
  rename_i isLabel
  have lab : m.code.val[i.val].opcode = beam.opcodes.OP_LABEL :=
    UScalar.eq_of_val_eq (by simpa using isLabel)
  have scan := range_loop h rfl
  refine ⟨lt1, lt2, lt3, ?_, fun k hk a b => scan k hk a b⟩
  unfold LiftF0Split.opAt
  have e : info.val + 1 = i.val := by omega
  rw [e, List.getElem?_eq_getElem iIn]
  simp [lab]

/-- `function_ranges_ok` accepts only a module meeting `FunctionRanges`. -/
theorem function_ranges_ok_true {m : beam.BeamModule}
    (h : ssa.program.function_ranges_ok m = ok true) : FunctionRanges m := by
  unfold ssa.program.function_ranges_ok at h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err _ => cases Result.ok_injective h
  | Ok fns =>
    refine ⟨fns, hr, ?_⟩
    unfold ssa.program.function_ranges_ok_loop at h
    refine post_loop (invariant := fun (s : beam.BeamModule × Bool × Usize) => s.1 = m ∧
        (s.2.1 = true → ∀ f (hf : f < fns.val.length), f < s.2.2.val →
          RangeOk m fns.val[f].1.val fns.val[f].2.val (rowEnd m fns.val f)))
      (property := fun r : Bool => r = true → ∀ f (hf : f < fns.val.length),
          RangeOk m fns.val[f].1.val fns.val[f].2.val (rowEnd m fns.val f))
      (by dsimp only; exact ⟨rfl, fun _ f _ lt => absurd lt (by simp)⟩) ?_ true h rfl
    rintro ⟨m1, ok1, f⟩ ⟨same, held⟩ out stepped
    dsimp only at same held ⊢
    change m1 = m at same
    subst same
    unfold ssa.program.function_ranges_ok_loop.body at stepped
    cases ok1
    · simp only [Bool.false_eq_true, ↓reduceIte] at stepped
      obtain rfl := Result.ok_injective stepped
      intro h; cases h
    · simp only [↓reduceIte] at stepped
      have held := held rfl
      split at stepped
      · rename_i lt
        have lt' : f.val < fns.val.length := by
          have h' : f.val < (alloc.vec.Vec.len fns).val := lt
          rw [vlen'] at h'; exact h'
        obtain ⟨⟨start, header⟩, atRow, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨fIn, rowAt⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ atRow
        obtain ⟨f1, hf1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        have f1v := BeamcProofs.Ssa.add1_ok _ _ hf1
        obtain ⟨⟨m2, stop⟩, hstop, rest⟩ := (bind_eq_ok _ _ _).mp stepped
        change (do
            let ok2 ← ssa.program.range_ok m2 start header stop
            ok (cont (m2, ok2, f1))) = ok out at rest
        obtain ⟨ok2, hok2, rest⟩ := (bind_eq_ok _ _ _).mp rest
        obtain rfl := Result.ok_injective rest
        have stopIs : m2 = m1 ∧ stop.val = rowEnd m1 fns.val f.val := by
          unfold rowEnd
          split at hstop
          · rename_i lt2
            have lt2' : f.val + 1 < fns.val.length := by
              have h' : f1.val < (alloc.vec.Vec.len fns).val := lt2
              rw [vlen'] at h'; omega
            obtain ⟨⟨stop', _⟩, atNext, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
            obtain ⟨_, nextAt⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ atNext
            have e := Result.ok_injective hstop
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            refine ⟨rfl, ?_⟩
            rw [dif_pos lt2']
            have e2 : fns.val[f1.val] = fns.val[f.val + 1] := by simp only [f1v]
            rw [← e2, ← nextAt]
          · rename_i ge2
            have ge2' : ¬ f.val + 1 < fns.val.length := by
              have h' : ¬ f1.val < (alloc.vec.Vec.len fns).val := ge2
              rw [vlen'] at h'; omega
            obtain ⟨stop', hsub, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
            have offset := UScalar.sub_equiv (alloc.vec.Vec.len m1.code) 1#usize
            rw [hsub] at offset
            have e := Result.ok_injective hstop
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            refine ⟨rfl, ?_⟩
            rw [dif_neg ge2']
            have total := offset.2.1
            rw [vlen'] at total
            have : (1#usize : Usize).val = 1 := rfl
            omega
        obtain ⟨rfl, stopV⟩ := stopIs
        dsimp only [flow]
        refine ⟨rfl, fun t f' hf' lt3 => ?_⟩
        subst t
        rcases Nat.lt_or_ge f' f.val with l | g
        · exact held f' hf' l
        · have e : f' = f.val := by omega
          subst e
          have rg := range_ok_true hok2
          rw [← stopV]
          have s1 : fns.val[f.val].1 = start := by rw [← rowAt]
          have s2 : fns.val[f.val].2 = header := by rw [← rowAt]
          rw [s1, s2]
          exact rg
      · rename_i ge
        have ge' : fns.val.length ≤ f.val := by
          have h' : ¬ f.val < (alloc.vec.Vec.len fns).val := ge
          rw [vlen'] at h'; omega
        obtain rfl := Result.ok_injective stepped
        intro _ f' hf'
        exact held f' hf' (by omega)

/-- `erlang_module` answers `false` only off a module whose module atom is `erlang`. -/
theorem erlang_module_false {m : beam.BeamModule} (h : ssa.program.erlang_module m = ok false) :
    m.atoms.val[0]? ≠ some "erlang" := by
  intro named
  obtain ⟨inside, atZero⟩ := List.getElem?_eq_some_iff.mp named
  unfold ssa.program.erlang_module at h
  have pos : (alloc.vec.Vec.len m.atoms) > 0#usize := by
    show (0#usize : Usize).val < (alloc.vec.Vec.len m.atoms).val
    rw [vlen']; exact inside
  rw [if_pos pos] at h
  obtain ⟨s, hs, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hs
  unfold alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq at h
  have e : beamc_core.utf8Bytes "erlang" = (toStr "erlang").val := by first | rfl | decide +kernel
  have z : m.atoms.val[(0#usize : Usize).val] = "erlang" := atZero
  rw [z, e] at h
  simp at h

/-- No export of the module is a closed-world override name (`is_closed_world_override` on its
module atom, the export's function atom and its arity). -/
def NoOverrideExport (m : beam.BeamModule) : Prop :=
  ∀ e ∈ m.exports.val, ∀ (mn fn : String) (s1 s3 : Str),
    m.atoms.val[0]? = some mn → m.atoms.val[e.fun_atom.val]? = some fn →
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref mn = ok s1 →
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref fn = ok s3 →
    abi_names.is_closed_world_override s1 s3 e.arity = ok false

private theorem cast_u32_usize' (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  have := x.hBounds
  rw [UScalar.cast_val_eq]
  rcases System.Platform.numBits_eq with bits | bits <;>
    simp only [UScalarTy.Usize_numBits_eq, UScalarTy.U32_numBits_eq, bits] at * <;> omega

/-- `exports_override` answers `false` only on a module meeting `NoOverrideExport`. -/
theorem exports_override_false {m : beam.BeamModule} (h : ssa.program.exports_override m = ok false) :
    NoOverrideExport m := by
  unfold ssa.program.exports_override ssa.program.exports_override_loop at h
  have done := post_loop (invariant := fun (st : Bool × Usize) => st.1 = false →
      ∀ j (hj : j < m.exports.val.length), j < st.2.val → ∀ (mn fn : String) (s1 s3 : Str),
        m.atoms.val[0]? = some mn → m.atoms.val[m.exports.val[j].fun_atom.val]? = some fn →
        alloc.string.String.Insts.CoreOpsDerefDerefStr.deref mn = ok s1 →
        alloc.string.String.Insts.CoreOpsDerefDerefStr.deref fn = ok s3 →
        abi_names.is_closed_world_override s1 s3 m.exports.val[j].arity = ok false)
    (property := fun r : Bool => r = false →
      ∀ j (hj : j < m.exports.val.length), ∀ (mn fn : String) (s1 s3 : Str),
        m.atoms.val[0]? = some mn → m.atoms.val[m.exports.val[j].fun_atom.val]? = some fn →
        alloc.string.String.Insts.CoreOpsDerefDerefStr.deref mn = ok s1 →
        alloc.string.String.Insts.CoreOpsDerefDerefStr.deref fn = ok s3 →
        abi_names.is_closed_world_override s1 s3 m.exports.val[j].arity = ok false)
    (by intro _ j _ lt; simp at lt) ?_ false h rfl
  · intro e mem mn fn s1 s3 h0 hf d1 d3
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    exact done j hj mn fn s1 s3 h0 hf d1 d3
  · rintro ⟨found, e⟩ inv out stepped
    dsimp only at inv ⊢
    unfold ssa.program.exports_override_loop.body at stepped
    cases found
    · simp only [Bool.false_eq_true, ↓reduceIte] at stepped
      split at stepped
      · rename_i lt
        have lt' : e.val < m.exports.val.length := by
          have h' : e.val < (alloc.vec.Vec.len m.exports).val := lt
          rw [vlen'] at h'; exact h'
        obtain ⟨ee, hee, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨eIn, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hee
        simp only [lift, bind_ok] at stepped
        obtain ⟨found1, hfound1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨e1, he1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain rfl := Result.ok_injective stepped
        have ev := BeamcProofs.Ssa.add1_ok _ _ he1
        dsimp only [flow]
        intro f0 j hj lt2 mn fn s1 s3 h0 hf d1 d3
        subst f0
        rcases Nat.lt_or_ge j e.val with l | g
        · exact inv rfl j hj l mn fn s1 s3 h0 hf d1 d3
        · have je : j = e.val := by omega
          subst je
          obtain ⟨zIn, _⟩ := List.getElem?_eq_some_iff.mp h0
          obtain ⟨fIn, _⟩ := List.getElem?_eq_some_iff.mp hf
          have nz : ¬ (alloc.vec.Vec.len m.atoms = 0#usize) := by
            intro z
            have hz := congrArg UScalar.val z
            rw [vlen'] at hz
            have z0 : (0#usize : Usize).val = 0 := rfl
            omega
          rw [if_neg nz] at hfound1
          have nf : ¬ (UScalar.cast .Usize m.exports.val[e.val].fun_atom ≥ alloc.vec.Vec.len m.atoms) := by
            show ¬ ((alloc.vec.Vec.len m.atoms).val ≤ (UScalar.cast .Usize m.exports.val[e.val].fun_atom).val)
            rw [vlen', cast_u32_usize']; omega
          rw [if_neg nf] at hfound1
          obtain ⟨sa, hsa, hfound1⟩ := (bind_eq_ok _ _ _).mp hfound1
          obtain ⟨_, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsa
          obtain ⟨t1, ht1, hfound1⟩ := (bind_eq_ok _ _ _).mp hfound1
          obtain ⟨sb, hsb, hfound1⟩ := (bind_eq_ok _ _ _).mp hfound1
          obtain ⟨_, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
          obtain ⟨t3, ht3, hfound1⟩ := (bind_eq_ok _ _ _).mp hfound1
          obtain ⟨b, hb, hfound1⟩ := (bind_eq_ok _ _ _).mp hfound1
          have a0 : m.atoms.val[(0#usize : Usize).val] = mn := by
            have := h0; rw [List.getElem?_eq_getElem zIn] at this; exact Option.some.inj this
          have af : m.atoms.val[(UScalar.cast .Usize m.exports.val[e.val].fun_atom).val] = fn := by
            have := hf
            rw [List.getElem?_eq_getElem fIn] at this
            have e2 := Option.some.inj this
            simp only [cast_u32_usize']; exact e2
          rw [a0] at ht1
          rw [af] at ht3
          rw [d1] at ht1; obtain rfl := Result.ok_injective ht1
          rw [d3] at ht3; obtain rfl := Result.ok_injective ht3
          cases b
          · exact hb
          · simp only [↓reduceIte] at hfound1
            cases Result.ok_injective hfound1
      · rename_i ge
        obtain rfl := Result.ok_injective stepped
        dsimp only [flow]
        have ge' : m.exports.val.length ≤ e.val := by
          have h' : ¬ e.val < (alloc.vec.Vec.len m.exports).val := ge
          rw [vlen'] at h'; omega
        intro _ j hj
        exact inv rfl j hj (by omega)
    · simp only [↓reduceIte] at stepped
      obtain rfl := Result.ok_injective stepped
      dsimp only [flow]
      intro h; cases h

/-- What `first_unranged_module` accepts of a module: its function ranges, a module atom other
than `erlang`, and no closed-world override export. -/
def ModuleShape (m : beam.BeamModule) : Prop :=
  FunctionRanges m ∧ m.atoms.val[0]? ≠ some "erlang" ∧ NoOverrideExport m

/-- **Every module passes `function_ranges_ok` and is not named `erlang`** when
`first_unranged_module` finds none. -/
theorem first_unranged_module_ok {prog : beam.BeamProgram} {r : Usize}
    (h : ssa.program.first_unranged_module prog = ok r) (ge : prog.modules.val.length ≤ r.val) :
    ∀ m ∈ prog.modules.val, ModuleShape m := by
  unfold ssa.program.first_unranged_module ssa.program.first_unranged_module_loop at h
  dsimp only at h
  have done := post_loop (invariant := fun (s : Usize × Usize) => s.1.val ≤ prog.modules.val.length ∧
      (s.1.val = prog.modules.val.length → ∀ i (hi : i < prog.modules.val.length), i < s.2.val →
        ModuleShape prog.modules.val[i]))
    (property := fun r : Usize => r.val ≤ prog.modules.val.length ∧ (r.val = prog.modules.val.length →
      ∀ i (hi : i < prog.modules.val.length), ModuleShape prog.modules.val[i]))
    (by dsimp only; exact ⟨by rw [vlen'], fun _ i _ lt => absurd lt (by simp)⟩) ?_ r h
  · intro m mem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    exact done.2 (by have := done.1; omega) i hi
  · rintro ⟨bad, i⟩ ⟨le, held⟩ out stepped
    dsimp only at le held ⊢
    unfold ssa.program.first_unranged_module_loop.body at stepped
    dsimp only at stepped
    split at stepped
    · rename_i same
      have bv : bad.val = prog.modules.val.length := by rw [same, vlen']
      split at stepped
      · rename_i lt
        have lt' : i.val < prog.modules.val.length := by
          have h' : i.val < (alloc.vec.Vec.len prog.modules).val := lt
          rw [vlen'] at h'; exact h'
        obtain ⟨bm, hbm, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨iIn, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbm
        obtain ⟨b, hb, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨bad1, hbad1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨i3, hi3, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain rfl := Result.ok_injective stepped
        have iv := BeamcProofs.Ssa.add1_ok _ _ hi3
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hbad1
          obtain rfl := Result.ok_injective hbad1
          dsimp only [flow]
          exact ⟨by omega, fun e => absurd e (by omega)⟩
        · simp only [↓reduceIte] at hbad1
          obtain ⟨b1, hb1, hbad1⟩ := (bind_eq_ok _ _ _).mp hbad1
          cases b1
          · simp only [Bool.false_eq_true, ↓reduceIte] at hbad1
            obtain ⟨b2, hb2, hbad1⟩ := (bind_eq_ok _ _ _).mp hbad1
            cases b2
            · simp only [Bool.false_eq_true, ↓reduceIte] at hbad1
              obtain rfl := Result.ok_injective hbad1
              dsimp only [flow]
              refine ⟨le, fun e i' hi' lt2 => ?_⟩
              rcases Nat.lt_or_ge i' i.val with l | g
              · exact held e i' hi' l
              · have e2 : i' = i.val := by omega
                subst e2
                exact ⟨function_ranges_ok_true hb, erlang_module_false hb1, exports_override_false hb2⟩
            · simp only [↓reduceIte] at hbad1
              obtain rfl := Result.ok_injective hbad1
              dsimp only [flow]
              exact ⟨by omega, fun e => absurd e (by omega)⟩
          · simp only [↓reduceIte] at hbad1
            obtain rfl := Result.ok_injective hbad1
            dsimp only [flow]
            exact ⟨by omega, fun e => absurd e (by omega)⟩
      · rename_i ge'
        have ge'' : prog.modules.val.length ≤ i.val := by
          have h' : ¬ i.val < (alloc.vec.Vec.len prog.modules).val := ge'
          rw [vlen'] at h'; omega
        obtain rfl := Result.ok_injective stepped
        exact ⟨le, fun e i' hi' => held e i' hi' (by omega)⟩
    · rename_i ne
      obtain rfl := Result.ok_injective stepped
      refine ⟨le, fun e => absurd (UScalar.eq_of_val_eq (by rw [vlen']; exact e)) ne⟩

/-! ### Distinct atom names (`U1`) -/

/-- `atom_repeats_before atoms i` answers `false` only when no entry before `i` equals entry `i`. -/
theorem atom_repeats_before_false {atoms : Slice String} {i : Usize}
    (h : ssa.program.atom_repeats_before atoms i = ok false) (hi : i.val < atoms.val.length) :
    ∀ k (hk : k < i.val), atoms.val[k]'(by omega) ≠ atoms.val[i.val] := by
  unfold ssa.program.atom_repeats_before ssa.program.atom_repeats_before_loop at h
  have done := post_loop (invariant := fun (st : Bool × Usize) => st.1 = false →
      ∀ k (hk : k < i.val), k < st.2.val → atoms.val[k]'(by omega) ≠ atoms.val[i.val])
    (property := fun r : Bool => r = false →
      ∀ k (hk : k < i.val), atoms.val[k]'(by omega) ≠ atoms.val[i.val])
    (by intro _ k _ lt; simp at lt) ?_ false h rfl
  · exact done
  · rintro ⟨found, j⟩ inv out stepped
    dsimp only at inv ⊢
    unfold ssa.program.atom_repeats_before_loop.body at stepped
    cases found
    · simp only [Bool.false_eq_true, ↓reduceIte] at stepped
      split at stepped
      · rename_i lt
        have lt' : j.val < i.val := lt
        obtain ⟨s, hs, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨jIn, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hs
        obtain ⟨s1, hs1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨s2, hs2, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨iIn, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hs2
        obtain ⟨s3, hs3, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨b, hb, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨found1, hfound1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨j1, hj1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain rfl := Result.ok_injective stepped
        have jv := BeamcProofs.Ssa.add1_ok _ _ hj1
        unfold Str.Insts.CoreCmpPartialEqStr.eq at hb
        obtain rfl := Result.ok_injective hb
        dsimp only [flow]
        intro f0 k hk lt2
        subst f0
        rcases Nat.lt_or_ge k j.val with l | g
        · exact inv rfl k hk l
        · have kj : k = j.val := by omega
          subst kj
          intro same
          have e : s1 = s3 := by
            rw [same] at hs1
            exact Result.ok_injective (hs1.symm.trans hs3)
          subst e
          exact absurd hfound1 (by simp)
      · rename_i ge
        have ge' : i.val ≤ j.val := by
          have : ¬ j.val < i.val := ge
          omega
        obtain rfl := Result.ok_injective stepped
        dsimp only [flow]
        intro _ k hk
        exact inv rfl k hk (by omega)
    · simp only [↓reduceIte] at stepped
      obtain rfl := Result.ok_injective stepped
      dsimp only [flow]
      intro h; cases h

/-- `atoms_repeat` answers `false` only on a module whose atom names are pairwise distinct. -/
theorem atoms_repeat_false {m : beam.BeamModule} (h : ssa.program.atoms_repeat m = ok false) :
    m.atoms.val.Nodup := by
  unfold ssa.program.atoms_repeat ssa.program.atoms_repeat_loop at h
  have done := post_loop (invariant := fun (st : Bool × Usize) => st.1 = false →
      ∀ i (hi : i < m.atoms.val.length), i < st.2.val → ∀ k (hk : k < i),
        m.atoms.val[k] ≠ m.atoms.val[i])
    (property := fun r : Bool => r = false →
      ∀ i (hi : i < m.atoms.val.length), ∀ k (hk : k < i), m.atoms.val[k] ≠ m.atoms.val[i])
    (by intro _ i _ lt; simp at lt) ?_ false h rfl
  · refine List.pairwise_iff_getElem.mpr ?_
    intro k i hk hi lt
    exact done i hi k lt
  · rintro ⟨found, i⟩ inv out stepped
    dsimp only at inv ⊢
    unfold ssa.program.atoms_repeat_loop.body at stepped
    cases found
    · simp only [Bool.false_eq_true, ↓reduceIte] at stepped
      split at stepped
      · rename_i lt
        have lt' : i.val < m.atoms.val.length := by
          have h' : i.val < (alloc.vec.Vec.len m.atoms).val := lt
          rw [vlen'] at h'; exact h'
        obtain ⟨b, hb, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨found1, hfound1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨i2, hi2, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain rfl := Result.ok_injective stepped
        have iv := BeamcProofs.Ssa.add1_ok _ _ hi2
        dsimp only [flow]
        intro f0 i' hi' lt2 k hk
        subst f0
        rcases Nat.lt_or_ge i' i.val with l | g
        · exact inv rfl i' hi' l k hk
        · have e : i' = i.val := by omega
          subst e
          cases b
          · have lenEq : (alloc.vec.Vec.deref m.atoms).val.length = m.atoms.val.length := by
              rw [BeamcProofs.Ssa.deref_val]
            have := atom_repeats_before_false hb (by rw [lenEq]; exact lt') k hk
            simpa [BeamcProofs.Ssa.deref_val] using this
          · exact absurd hfound1 (by simp)
      · rename_i ge
        have ge' : m.atoms.val.length ≤ i.val := by
          have h' : ¬ i.val < (alloc.vec.Vec.len m.atoms).val := ge
          rw [vlen'] at h'; omega
        obtain rfl := Result.ok_injective stepped
        dsimp only [flow]
        intro _ i' hi'
        exact inv rfl i' hi' (by omega)
    · simp only [↓reduceIte] at stepped
      obtain rfl := Result.ok_injective stepped
      dsimp only [flow]
      intro h; cases h

/-- **Every module's atom names are distinct** when `first_repeated_atoms_module` finds none. -/
theorem first_repeated_atoms_module_ok {prog : beam.BeamProgram} {r : Usize}
    (h : ssa.program.first_repeated_atoms_module prog = ok r) (ge : prog.modules.val.length ≤ r.val) :
    ∀ m ∈ prog.modules.val, m.atoms.val.Nodup := by
  unfold ssa.program.first_repeated_atoms_module ssa.program.first_repeated_atoms_module_loop at h
  dsimp only at h
  have done := post_loop (invariant := fun (s : Usize × Usize) => s.1.val ≤ prog.modules.val.length ∧
      (s.1.val = prog.modules.val.length → ∀ i (hi : i < prog.modules.val.length), i < s.2.val →
        prog.modules.val[i].atoms.val.Nodup))
    (property := fun r : Usize => r.val ≤ prog.modules.val.length ∧ (r.val = prog.modules.val.length →
      ∀ i (hi : i < prog.modules.val.length), prog.modules.val[i].atoms.val.Nodup))
    (by dsimp only; exact ⟨by rw [vlen'], fun _ i _ lt => absurd lt (by simp)⟩) ?_ r h
  · intro m mem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    exact done.2 (by have := done.1; omega) i hi
  · rintro ⟨bad, i⟩ ⟨le, held⟩ out stepped
    dsimp only at le held ⊢
    unfold ssa.program.first_repeated_atoms_module_loop.body at stepped
    dsimp only at stepped
    split at stepped
    · rename_i same
      have bv : bad.val = prog.modules.val.length := by rw [same, vlen']
      split at stepped
      · rename_i lt
        have lt' : i.val < prog.modules.val.length := by
          have h' : i.val < (alloc.vec.Vec.len prog.modules).val := lt
          rw [vlen'] at h'; exact h'
        obtain ⟨bm, hbm, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨iIn, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbm
        obtain ⟨b, hb, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨bad1, hbad1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨i3, hi3, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain rfl := Result.ok_injective stepped
        have iv := BeamcProofs.Ssa.add1_ok _ _ hi3
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hbad1
          obtain rfl := Result.ok_injective hbad1
          dsimp only [flow]
          refine ⟨le, fun e i' hi' lt2 => ?_⟩
          rcases Nat.lt_or_ge i' i.val with l | g
          · exact held e i' hi' l
          · have e2 : i' = i.val := by omega
            subst e2
            exact atoms_repeat_false hb
        · simp only [↓reduceIte] at hbad1
          obtain rfl := Result.ok_injective hbad1
          dsimp only [flow]
          exact ⟨by omega, fun e => absurd e (by omega)⟩
      · rename_i ge'
        have ge'' : prog.modules.val.length ≤ i.val := by
          have h' : ¬ i.val < (alloc.vec.Vec.len prog.modules).val := ge'
          rw [vlen'] at h'; omega
        obtain rfl := Result.ok_injective stepped
        exact ⟨le, fun e i' hi' => held e i' hi' (by omega)⟩
    · rename_i ne
      obtain rfl := Result.ok_injective stepped
      refine ⟨le, fun e => absurd (UScalar.eq_of_val_eq (by rw [vlen']; exact e)) ne⟩

end BeamcProofs.Sim.BeamToSsa.LiftFuncRows
