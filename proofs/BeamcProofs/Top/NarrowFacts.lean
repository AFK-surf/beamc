import BeamcProofs.Top.Narrow
import BeamcProofs.Top.LiftAtomMap
import BeamcProofs.Top.LiftHopF0
import BeamcProofs.Opt.Extracted.CoreToFullSsaF0Ext

/-! # The narrow build's facts from `check_narrow` (E1, C3 12-13)

The certified build's one narrow premise is `check_narrow real.beam core true = ok (.Ok ())`. This file
reads off it, stated against `real.beam` / `core`:

* `F0Functions real` — every prepared function row is `F0Function` (`f0Functions_of_narrow`);
* `ConstTyped core` — every `ConstSmall` writes a `Term` value (`constTyped_of_narrow`);
* `PrimRows core` — every kept primitive row is the `-nifs` query, a comparison or a test (`primRows_of_narrow`);
* `CmpTyped core` — every comparison row writes one `Bool` value (`cmpTyped_of_narrow`);
* `noApplyBif` — no builtin tail call of `erlang:apply/2,3` (`noApplyBif_of_narrow`);
* no closed-world override export (`noOverrideExport_of_narrow`).

The bodies are stated literally, so they are the definitions the closing theorem names. -/

namespace BeamcProofs.Top.NarrowFacts

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcProofs.Top.Narrow
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post post_loop flow)

/-! ## A prepared module's atom is the first of its atom map -/

/-- `build_module` reads the module atom off the atom map's first entry. -/
def ModAtomFirst (mc : ssa.program.ModCtx) : Prop := mc.atom_map.val[0]? = some mc.mod_atom

private theorem branch_ok {α E : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok value : core.result.Result α E) =
      ok (.Continue value) := rfl

private theorem build_module_first {mi : Usize} {m : beam.BeamModule} {atoms : ssa.atoms.AtomTable}
    {base : Usize} {decoded : Slice beam.etf.EtfTerm} {tab after : ssa.program.Tables}
    {mc : ssa.program.ModCtx}
    (run : ssa.program.build_module mi m atoms base decoded tab = ok (.Ok mc, after)) :
    ModAtomFirst mc := by
  unfold ssa.program.build_module at run
  obtain ⟨⟨atoms1, map1⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨modAtom, hmod, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmod
  obtain ⟨⟨literals, pool⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases literals with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
    simp only [uncurry_apply_pair] at run
    rw [branch_ok, bind_ok] at run
    obtain ⟨⟨functions, tables⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    cases functions with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok labels =>
      simp only [uncurry_apply_pair] at run
      rw [branch_ok, bind_ok] at run
      obtain ⟨⟨exported, keys⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
      cases exported with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok _ =>
        simp only [uncurry_apply_pair] at run
        rw [branch_ok, bind_ok] at run
        obtain ⟨made, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        obtain rfl := core.result.Result.Ok.inj made
        show map1.val[0]? = some map1.val[(0#usize : Usize).val]
        exact List.getElem?_eq_getElem inside

private def AllFirst (mods : List ssa.program.ModCtx) : Prop := ∀ mc ∈ mods, ModAtomFirst mc

private theorem module_tables_first {prog : beam.BeamProgram} {atoms : ssa.atoms.AtomTable}
    {base : Slice U32} {decoded : Slice (alloc.vec.Vec beam.etf.EtfTerm)} {tab : ssa.program.Tables} :
    Post (ssa.program.build_module_tables prog atoms base decoded tab) (fun out =>
      match out.1 with
      | .Ok (mods, _) => AllFirst mods.val
      | .Err _ => True) := by
  intro out run
  unfold ssa.program.build_module_tables at run
  refine post_loop (invariant := fun (state : ssa.program.Tables × alloc.vec.Vec ssa.program.ModCtx ×
        alloc.vec.Vec (U64 × U32) × Usize) => AllFirst state.2.1.val)
    (property := fun out =>
      match out.1 with
      | .Ok (mods, _) => AllFirst mods.val
      | .Err _ => True)
    (fun _ found => by cases found) ?_ out run
  rintro ⟨current, mods, keys, mi⟩ held step stepped
  change AllFirst mods.val at held
  dsimp only at stepped
  unfold ssa.program.build_module_tables_loop.body at stepped
  dsimp only at stepped
  split at stepped
  · obtain rfl := Result.ok_injective stepped
    exact held
  · obtain ⟨_, _, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
    simp only [lift, bind_ok] at stepped
    obtain ⟨_, _, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨result, updated⟩, built, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
    cases result with
    | Err _ =>
      obtain rfl := Result.ok_injective stepped
      trivial
    | Ok mc =>
      obtain ⟨_, _, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
      obtain ⟨added, pushed, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
      obtain ⟨_, _, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      have fresh := build_module_first built
      have appended := BeamcProofs.Ssa.push_ok _ _ _ pushed
      intro x mem
      change x ∈ added.val at mem
      rw [appended] at mem
      rcases List.mem_append.mp mem with old | new
      · exact held x old
      · rw [List.mem_singleton] at new
        subst new
        exact fresh

private theorem resolve_row_first {module : beam.BeamModule} {keys deferred : Slice (U64 × U32)}
    {ctx after : ssa.program.ModCtx} {literals literals' : alloc.vec.Vec ssa.LitNode}
    {records records' : alloc.vec.Vec ssa.SsaRecordDef} {r}
    (run : ssa.program.resolve_module_tables_row module keys deferred ctx literals records =
      ok (r, after, literals', records')) : after.atom_map = ctx.atom_map ∧ after.mod_atom = ctx.mod_atom := by
  unfold ssa.program.resolve_module_tables_row at run
  obtain ⟨resolved, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases resolved with
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    rw [← (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1]
    exact ⟨rfl, rfl⟩
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    rw [← (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1]
    exact ⟨rfl, rfl⟩

private theorem resolve_tables_first {prog : beam.BeamProgram} {keys deferred : Slice (U64 × U32)}
    {mods : Slice ssa.program.ModCtx} {literals : alloc.vec.Vec ssa.LitNode} (start : AllFirst mods.val) :
    Post (ssa.program.resolve_module_tables prog keys deferred mods literals)
      (fun out => AllFirst out.2.1.val) := by
  intro out run
  unfold ssa.program.resolve_module_tables ssa.program.resolve_module_tables_loop at run
  refine post_loop (invariant := fun (state : Slice ssa.program.ModCtx × alloc.vec.Vec ssa.LitNode ×
        alloc.vec.Vec ssa.SsaRecordDef × Usize) => AllFirst state.1.val)
    (property := fun out => AllFirst out.2.1.val) start ?_ out run
  rintro ⟨current, pool, records, mi⟩ held step stepped
  change AllFirst current.val at held
  dsimp only at stepped
  unfold ssa.program.resolve_module_tables_loop.body at stepped
  dsimp only at stepped
  split at stepped
  · obtain rfl := Result.ok_injective stepped
    exact held
  · obtain ⟨_, _, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨mc, back⟩, opened, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨result, changed, pool', records'⟩, row, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
    obtain ⟨sameMap, sameAtom⟩ := resolve_row_first row
    unfold Slice.index_mut_usize at opened
    obtain ⟨_, read, opened⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp opened
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective opened)
    obtain ⟨inside, value⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
    have changedFirst : ModAtomFirst changed := by
      unfold ModAtomFirst
      rw [sameMap, sameAtom, value]
      exact held _ (List.getElem_mem inside)
    have updated : AllFirst (current.set mi changed).val := by
      intro x mem
      rw [Slice.set_val_eq] at mem
      rcases List.mem_or_eq_of_mem_set mem with old | new
      · exact held x old
      · subst new; exact changedFirst
    cases result with
    | Ok _ =>
      obtain ⟨_, _, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      exact updated
    | Err _ =>
      obtain rfl := Result.ok_injective stepped
      exact updated

/-- **Every prepared module's atom is its atom map's first entry.** -/
theorem prepared_mod_atoms {prog : beam.BeamProgram} {plan : ssa.program.LiftPlan}
    {d : Bool} (prepared : ssa.program.lift_prepare_with_on_load prog d = ok (.Ok plan)) :
    ∀ mc ∈ plan.ctx.mods.val, ModAtomFirst mc := by
  unfold ssa.program.lift_prepare_with_on_load at prepared
  simp only [lift, bind_ok] at prepared
  obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨_, _⟩, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨collected, _⟩, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
  cases collected with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
  | Ok result =>
    obtain ⟨bases, decoded⟩ := result
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (bases, decoded))) _ = _ at prepared
    rw [bind_ok] at prepared
    obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨_, _⟩, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨built, tab⟩, tables, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
    have firsts := module_tables_first _ tables
    cases built with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
    | Ok result =>
      obtain ⟨mods, modKeys⟩ := result
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (mods, modKeys))) _ = _ at prepared
      rw [bind_ok] at prepared
      obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
      obtain ⟨unique, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
      cases unique with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
      | Ok checked =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue checked)) _ = _ at prepared
        rw [bind_ok] at prepared
        obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
        obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
        obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
        -- both modes: the deferred modules only reach `resolve_module_tables` (their imports resolve
        -- to `Apply`); every other step is the same
        split at prepared
        all_goals
          repeat (first
            | (obtain ⟨⟨resolved, changed, _⟩, resolving, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
               have kept := resolve_tables_first firsts _ resolving
               cases resolved with
               | Err _ =>
                 simp [core.result.Result.Insts.CoreOpsTry.branch,
                   core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
               | Ok records =>
                 change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue records)) _ = _ at prepared
                 rw [bind_ok] at prepared
                 simp at prepared
                 subst plan
                 exact kept)
            | obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared)

/-! ## The facts -/

variable {core : BeamcCore.Opt.ssa.SsaProgram}

/-- **`F0Functions real`** from the narrow check on `NoTry` modules. -/
theorem f0Functions_of_narrow (real : RealLift core)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow real.beam core true = ok (.Ok ()))
    (noTry : ∀ m ∈ real.beam.modules.val, ∀ ins ∈ m.code.val, BeamcProofs.Sim.BeamToSsa.LiftF0Rows.NoTry ins) :
    ∀ (fid : Nat) info m, real.plan.ctx.funcs.val[fid]? = some info →
      real.beam.modules.val[info.module.val]? = some m → BeamcProofs.Sim.BeamToSsa.LiftF0Rows.F0Function m info := by
  obtain ⟨modules, _, few, ranges⟩ := check_narrow_ok narrow
  exact BeamcProofs.Sim.BeamToSsa.LiftFuncRows.f0Function_of_ranges real.prepares
    (fun m mem ins insMem => narrow_instr_true ((modules m mem).1 ins insMem))
    noTry
    (fun m mem => (ranges m mem).1) few

/-- **`ConstTyped core`** from the narrow check. -/
theorem constTyped_of_narrow {prog : beam.BeamProgram}
    (narrow : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ d n,
      BeamcCore.Opt.ssa.SsaInstr.ConstSmall d n ∈ b.instrs.val →
      f.val_types.val[d.val]? = some .Term := by
  intro f fMem b bMem d n mem
  have r := kept_const_term (((check_narrow_ok narrow).2.1 f fMem b bMem).1 _ mem)
  rwa [Narrow.deref_val'] at r

/-- **`PrimRowsNarrow core`** from the narrow check: every primitive row a lifted function keeps is
the `-nifs` stub's query (`nif_query_row`), a comparison or test with no exception edge (`cmp_row_ok`),
a map row (`MapOp`), `GetException` (3 `Term` destinations, 0 args, no exception edge), or `ReRaise`
(0 destinations, 2 args). -/
theorem primRowsNarrow_of_narrow {prog : beam.BeamProgram}
    (narrow : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ d op args exc,
      BeamcCore.Opt.ssa.SsaInstr.Prim d op args exc ∈ b.instrs.val →
        BeamcProofs.Opt.Extracted.CoreToFullSsa.NifStartQuery f (.Prim d op args exc) ∨
          ((∃ k, op = .Cmp k) ∧ exc = none) ∨
          BeamcProofs.Opt.Extracted.CoreToFullSsa.TestRow f (.Prim d op args exc) ∨
          BeamcProofs.Opt.Extracted.CoreToFullSsa.MapOp op exc ∨
          (exc = none ∧ op = .GetException ∧ args.val = [] ∧ d.val.length = 3) ∨
          (op = .ReRaise ∧ d.val = [] ∧ args.val.length = 2) ∨
          (exc = none ∧ ∃ u segs, op = .BsCreateBin u segs ∧ BsCreateBinRowOk segs.val args.val.length) ∨
          RecvPrimOk (alloc.vec.Vec.deref f.val_types) op d args exc ∨
          FloatPrimOk (alloc.vec.Vec.deref f.val_types) op d args exc ∨
          BsMatchPrimOk (alloc.vec.Vec.deref f.val_types) op d args exc ∨
          TailPrimOk (alloc.vec.Vec.deref f.val_types) op d args exc := by
  intro f fMem b bMem d op args exc mem
  rcases kept_prim (((check_narrow_ok narrow).2.1 f fMem b bMem).1 _ mem) with
    cmp | ⟨test, rfl, dst, dstsEq, typed⟩ | ⟨rfl, rfl, three, dst, dstsEq, typed⟩ |
    ⟨rfl | rfl | ⟨_, _, _, rfl⟩, rfl⟩ | ⟨rfl, _, rfl⟩ |
    ⟨rfl, rfl, hargs, hd, _⟩ | hr | ⟨rfl, u, segs, rfl, hok⟩ | hrecv | hflt | hbsm
  · exact .inr (.inl cmp)
  · rw [Narrow.deref_val'] at typed
    exact .inr (.inr (.inl ⟨by rcases test with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | rfl <;> trivial,
      by simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.boolRep, dstsEq, typed]⟩))
  · left
    rw [Narrow.deref_val'] at typed
    refine ⟨?_, ?_⟩
    · match h : args.val, three with
      | [x, y, z], _ => exact ⟨x, y, z, rfl⟩
    · simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.boolRep, dstsEq, typed]
  · exact .inr (.inr (.inr (.inl trivial)))
  · exact .inr (.inr (.inr (.inl trivial)))
  · exact .inr (.inr (.inr (.inl trivial)))
  · exact .inr (.inr (.inr (.inl trivial)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, List.eq_nil_of_length_eq_zero hargs, hd⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl hr)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, u, segs, rfl, hok⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hrecv)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hflt))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hbsm))))))))

/-- **`PrimRows core`** (NIFSTART-EMIT and comparison rows) from the narrow check when no
`GetException` / `ReRaise` / `BsCreateBin` / receive / float row is present. -/
theorem primRows_of_narrow {prog : beam.BeamProgram}
    (narrow : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ()))
    (noExc : ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ d op args exc,
      BeamcCore.Opt.ssa.SsaInstr.Prim d op args exc ∈ b.instrs.val →
        op ≠ .GetException ∧ op ≠ .ReRaise ∧ (∀ u segs, op ≠ .BsCreateBin u segs) ∧
          ¬ RecvPrimOk (alloc.vec.Vec.deref f.val_types) op d args exc ∧
          ¬ FloatPrimOk (alloc.vec.Vec.deref f.val_types) op d args exc ∧
          ¬ BsMatchPrimOk (alloc.vec.Vec.deref f.val_types) op d args exc ∧
          ¬ TailPrimOk (alloc.vec.Vec.deref f.val_types) op d args exc) :
    ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ d op args exc,
      BeamcCore.Opt.ssa.SsaInstr.Prim d op args exc ∈ b.instrs.val →
        BeamcProofs.Opt.Extracted.CoreToFullSsa.NifStartQuery f (.Prim d op args exc) ∨
          ((∃ k, op = .Cmp k) ∧ exc = none) ∨
          BeamcProofs.Opt.Extracted.CoreToFullSsa.TestRow f (.Prim d op args exc) ∨
          BeamcProofs.Opt.Extracted.CoreToFullSsa.MapOp op exc := by
  intro f fMem b bMem d op args exc mem
  rcases primRowsNarrow_of_narrow narrow f fMem b bMem d op args exc mem with
    q | cmp | test | mp | ⟨_, hge, _, _⟩ | ⟨hrr, _, _⟩ | ⟨_, u, segs, hbs, _⟩ | hrecv | hflt | hbsm | htl
  · exact .inl q
  · exact .inr (.inl cmp)
  · exact .inr (.inr (.inl test))
  · exact .inr (.inr (.inr mp))
  · exact absurd hge (noExc f fMem b bMem d op args exc mem).1
  · exact absurd hrr (noExc f fMem b bMem d op args exc mem).2.1
  · exact absurd hbs ((noExc f fMem b bMem d op args exc mem).2.2.1 u segs)
  · exact absurd hrecv (noExc f fMem b bMem d op args exc mem).2.2.2.1
  · exact absurd hflt (noExc f fMem b bMem d op args exc mem).2.2.2.2.1
  · exact absurd hbsm (noExc f fMem b bMem d op args exc mem).2.2.2.2.2.1
  · exact absurd htl (noExc f fMem b bMem d op args exc mem).2.2.2.2.2.2

/-- **`CmpTyped core`** from the narrow check (`cmp_row_ok`): every comparison row with no
exception edge writes one `Bool` value. -/
theorem cmpTyped_of_narrow {prog : beam.BeamProgram}
    (narrow : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ dsts k args,
      BeamcCore.Opt.ssa.SsaInstr.Prim dsts (.Cmp k) args none ∈ b.instrs.val →
      ∃ d, dsts.val = [d] ∧ f.val_types.val[d.val]? = some .Bool := by
  intro f fMem b bMem dsts k args mem
  obtain ⟨d, hd, r⟩ := kept_cmp_bool (((check_narrow_ok narrow).2.1 f fMem b bMem).1 _ mem)
  rw [Narrow.deref_val'] at r
  exact ⟨d, hd, r⟩

/-- **Every switch has at least two cases** from the narrow check (`SELECT-ONE-PAIR`). -/
theorem switchTwo_of_narrow {prog : beam.BeamProgram}
    (narrow : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ v k cases d args,
      b.term = .Switch v k cases d args → 2 ≤ cases.val.length :=
  fun f fMem b bMem => ((check_narrow_ok narrow).2.1 f fMem b bMem).2.2

/-- **`noApplyBif`** from the narrow check. -/
theorem noApplyBif_of_narrow {prog : beam.BeamProgram}
    (narrow : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ m fn args, b.term = .TailCallBif m fn args →
      ¬ ((alloc.vec.Vec.deref core.atom_table).val[m.val]? = some "erlang" ∧
         (alloc.vec.Vec.deref core.atom_table).val[fn.val]? = some "apply" ∧
         (args.val.length = 2 ∨ args.val.length = 3)) :=
  fun f fMem b bMem => ((check_narrow_ok narrow).2.1 f fMem b bMem).2.1

/-- **No builtin call of `erlang:apply/2,3`** (`CALL-NO-APPLY-BIF`) from the narrow check. -/
theorem noApplyCall_of_narrow {prog : beam.BeamProgram}
    (narrow : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ d m fn args exc,
      BeamcCore.Opt.ssa.SsaInstr.CallBif d m fn args exc ∈ b.instrs.val →
      ¬ ((alloc.vec.Vec.deref core.atom_table).val[m.val]? = some "erlang" ∧
         (alloc.vec.Vec.deref core.atom_table).val[fn.val]? = some "apply" ∧
         (args.val.length = 2 ∨ args.val.length = 3)) :=
  fun f fMem b bMem _ _ _ _ _ mem => kept_callBif_not_apply (((check_narrow_ok narrow).2.1 f fMem b bMem).1 _ mem)

/-- **`noOverrideExport`** from the narrow check of any program (no `RealLift` needed): no export of
a module of `prog` is a closed-world override name other than the three the lifter shadows
(`override_unshadowed`). -/
theorem noOverrideExport_of_check {prog : beam.BeamProgram}
    (narrow : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    ∀ m ∈ prog.modules.val, ∀ e ∈ m.exports.val, ∀ (mn fn : String) (s1 s3 : Str),
      m.atoms.val[0]? = some mn → m.atoms.val[e.fun_atom.val]? = some fn →
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref mn = ok s1 →
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref fn = ok s3 →
      BeamcCore.Lift.ssa.program.override_unshadowed s1 s3 e.arity = ok false :=
  fun m mem => ((check_narrow_ok narrow).2.2.2 m mem).2

/-- **`noOverrideExport`** from the narrow check (E1, C3 12-13; shape agreed with G4-try): no export
of a module of `real.beam` is a closed-world override name other than the three the lifter shadows. -/
theorem noOverrideExport_of_narrow (real : RealLift core)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow real.beam core true = ok (.Ok ())) :
    ∀ m ∈ real.beam.modules.val, ∀ e ∈ m.exports.val, ∀ (mn fn : String) (s1 s3 : Str),
      m.atoms.val[0]? = some mn → m.atoms.val[e.fun_atom.val]? = some fn →
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref mn = ok s1 →
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref fn = ok s3 →
      BeamcCore.Lift.ssa.program.override_unshadowed s1 s3 e.arity = ok false :=
  noOverrideExport_of_check narrow

end BeamcProofs.Top.NarrowFacts
