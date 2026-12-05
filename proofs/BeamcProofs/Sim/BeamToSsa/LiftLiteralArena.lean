import BeamcCore.Beam.Funs
import BeamcCore.Lift.Funs
import BeamcProofs.Opt.EscapeLoop

namespace BeamcProofs.Sim.BeamToSsa.LiftLiteralArena

open Aeneas Aeneas.Std Result Lean.Order Aeneas.Data.Coinductive beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open BeamcProofs.Ssa (bind_eq_ok push_ok vidx_ok)
open BeamcProofs.Opt.Escape (loop_success)
open beam.etf (EtfTerm)
open BeamcCore.Opt.ssa.program (ModCtx)

unseal Result

/-- Root validity at the boundary of a successful production ETF decode. -/
def DecoderRootsInBounds : Prop :=
  ∀ {bytes : Slice U8} {term : EtfTerm},
    beam.etf.decode_etf bytes = ok (.Ok term) → term.root.val < term.nodes.val.length

variable (decodeRoot : DecoderRootsInBounds)

private abbrev Pool := alloc.vec.Vec BeamcCore.Opt.ssa.LitNode
private abbrev Ids := alloc.vec.Vec U32

private def RootsWithin (roots : Ids) (size : Nat) : Prop :=
  ∀ root ∈ roots.val, root.val < size

private def DecodedRoots (terms : List EtfTerm) : Prop :=
  ∀ term ∈ terms, term.root.val < term.nodes.val.length

/-- The real append loop installs one converted node per decoded node. An
in-range decoded root remains in range after rebasing. -/
theorem append_literal_root {term : EtfTerm} {atoms : BeamcCore.Lift.ssa.atoms.AtomTable}
    {before after : Pool} {root : U32}
    (rootBound : term.root.val < term.nodes.val.length)
    (run : append_literal term atoms before = ok (.Ok root, after)) :
    after.val.length = before.val.length + term.nodes.val.length ∧ root.val < after.val.length := by
  let base := UScalar.cast .U32 (alloc.vec.Vec.len before)
  have baseBound : base.val ≤ before.val.length := by
    dsimp only [base]
    rw [UScalar.cast_val_eq]
    exact Nat.mod_le ..
  unfold append_literal at run
  simp only [lift, bind_ok] at run
  let body (cursor : Pool × Usize) :=
    append_literal_loop.body term atoms base cursor.1 cursor.2
  let Inv (cursor : Pool × Usize) :=
    cursor.1.val.length = before.val.length + cursor.2.val ∧ cursor.2.val ≤ term.nodes.val.length
  let Post (out : core.result.Result U32 CompileError × Pool) :=
    ∀ root, out.1 = .Ok root →
      out.2.val.length = before.val.length + term.nodes.val.length ∧ root.val < out.2.val.length
  have result := loop_success body Inv Post ?_ ?_ _ _ ⟨by simp, by simp⟩ run
  · exact result root rfl
  · rintro ⟨pool, i⟩ out ⟨size, within⟩ step
    change pool.val.length = before.val.length + i.val at size
    change i.val ≤ term.nodes.val.length at within
    simp only [body, append_literal_loop.body] at step
    split at step
    · rename_i inside
      obtain ⟨converted, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases converted with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
      | Ok node =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
        have equal := ControlFlow.cont.inj (Result.ok_injective step)
        subst out
        have index := BeamcProofs.Ssa.add1_ok _ _ advanced
        change i.val < term.nodes.val.length at inside
        dsimp only [Inv]
        refine ⟨?_, by rw [index]; omega⟩
        rw [push_ok _ _ _ pushed, List.length_append, size, index]
        rfl
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
  · rintro ⟨pool, i⟩ out ⟨size, within⟩ step root success
    change pool.val.length = before.val.length + i.val at size
    change i.val ≤ term.nodes.val.length at within
    simp only [body, append_literal_loop.body] at step
    split at step
    · obtain ⟨converted, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases converted with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        subst out
        cases success
      | Ok node =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · rename_i stop
      obtain ⟨computed, addition, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      obtain rfl := core.result.Result.Ok.inj success
      change ¬ i.val < term.nodes.val.length at stop
      have endAt : i.val = term.nodes.val.length := by omega
      have sum := UScalar.add_equiv base term.root
      rw [addition] at sum
      have sumVal : computed.val = base.val + term.root.val := sum.2.1
      change pool.val.length = before.val.length + term.nodes.val.length ∧
        computed.val < pool.val.length
      exact ⟨by omega, by omega⟩

private theorem module_literal_roots {decoded : Slice EtfTerm} {atoms : BeamcCore.Lift.ssa.atoms.AtomTable}
    {before after : Pool} {roots : Ids} (bounded : DecodedRoots decoded.val)
    (run : module_literals decoded atoms before = ok (.Ok roots, after)) :
    before.val.length ≤ after.val.length ∧ RootsWithin roots after.val.length := by
  unfold module_literals module_literals_loop at run
  let body (cursor : Pool × Ids × Usize) :=
    module_literals_loop.body decoded atoms cursor.1 cursor.2.1 cursor.2.2
  let Inv (cursor : Pool × Ids × Usize) :=
    before.val.length ≤ cursor.1.val.length ∧ RootsWithin cursor.2.1 cursor.1.val.length
  let Post (out : core.result.Result Ids CompileError × Pool) :=
    ∀ roots, out.1 = .Ok roots → before.val.length ≤ out.2.val.length ∧ RootsWithin roots out.2.val.length
  refine (loop_success body Inv Post ?_ ?_ _ _ ?_ run) roots rfl
  · rintro ⟨pool, map, i⟩ next ⟨size, closed⟩ step
    change before.val.length ≤ pool.val.length at size
    change RootsWithin map pool.val.length at closed
    simp only [body, module_literals_loop.body] at step
    split at step
    · cases Result.ok_injective step
    · obtain ⟨term, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, updated⟩, appended, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err => cases Result.ok_injective step
      | Ok root =>
        obtain ⟨map', pushed, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        obtain ⟨inside, read⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ indexed
        have member : term ∈ decoded.val := read ▸ List.getElem_mem inside
        obtain ⟨width, valid⟩ := append_literal_root (bounded term member) appended
        refine ⟨by change _ ≤ updated.val.length; omega, ?_⟩
        intro id present
        change id ∈ map'.val at present
        rw [push_ok _ _ _ pushed, List.mem_append, List.mem_singleton] at present
        rcases present with prev | rfl
        · have old := closed id prev
          change id.val < updated.val.length
          omega
        · exact valid
  · rintro ⟨pool, map, i⟩ out inv step roots ok
    simp only [body, module_literals_loop.body] at step
    split at step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      obtain rfl := core.result.Result.Ok.inj ok
      exact inv
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err =>
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        cases ok
      | Ok root =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
  · exact ⟨Nat.le_refl _, by simp [RootsWithin, alloc.vec.Vec.with_capacity]⟩

include decodeRoot in
private theorem collected_module_roots {m : beam.BeamModule} {collector after : BeamcCore.Lift.ssa.atoms.AtomCollector}
    {terms : alloc.vec.Vec EtfTerm} (run : collect_module m collector = ok (.Ok terms, after)) :
    DecodedRoots terms.val := by
  unfold collect_module at run
  obtain ⟨⟨literals, atoms⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold collect_module_loop1 at run
  let body (cursor : BeamcCore.Lift.ssa.atoms.AtomCollector × alloc.vec.Vec EtfTerm × Usize) :=
    collect_module_loop1.body literals cursor.1 cursor.2.1 cursor.2.2
  let Inv (cursor : BeamcCore.Lift.ssa.atoms.AtomCollector × alloc.vec.Vec EtfTerm × Usize) := DecodedRoots cursor.2.1.val
  let Post (out : core.result.Result (alloc.vec.Vec EtfTerm) CompileError × BeamcCore.Lift.ssa.atoms.AtomCollector) :=
    ∀ ts, out.1 = .Ok ts → DecodedRoots ts.val
  refine (loop_success body Inv Post ?_ ?_ _ _ ?_ run) terms rfl
  · rintro ⟨col, before, i⟩ out inv step
    simp only [body, collect_module_loop1.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r, parsed, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
      | Ok term =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨updated, appended, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        intro node member
        change node ∈ updated.val at member
        rw [push_ok _ _ _ appended, List.mem_append, List.mem_singleton] at member
        rcases member with before | rfl
        · exact inv node before
        · exact decodeRoot parsed
    · cases Result.ok_injective step
  · rintro ⟨col, before, i⟩ out inv step ts success
    simp only [body, collect_module_loop1.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        subst out
        cases success
      | Ok term =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      obtain rfl := core.result.Result.Ok.inj success
      exact inv
  · simp [Inv, DecodedRoots, alloc.vec.Vec.with_capacity]

private abbrev Decoded := alloc.vec.Vec (alloc.vec.Vec EtfTerm)

private def CollectedRoots (decoded : List (alloc.vec.Vec EtfTerm)) : Prop :=
  ∀ terms ∈ decoded, DecodedRoots terms.val

include decodeRoot in
private theorem collected_input_roots {prog : BeamcCore.Lift.beam.BeamProgram} {collector after : BeamcCore.Lift.ssa.atoms.AtomCollector}
    {bases : Ids} {decoded : Decoded}
    (run : collect_input_modules prog collector = ok (.Ok (bases, decoded), after)) :
    CollectedRoots decoded.val := by
  unfold collect_input_modules collect_input_modules_loop at run
  refine (loop_success _ (fun (c : BeamcCore.Lift.ssa.atoms.AtomCollector × Ids × Decoded × Usize) =>
    CollectedRoots c.2.2.1.val)
    (fun (out : core.result.Result (Ids × Decoded) CompileError × BeamcCore.Lift.ssa.atoms.AtomCollector) =>
      ∀ r, out.1 = .Ok r → CollectedRoots r.2.val) ?_ ?_ _ _ ?_ run) (bases, decoded) rfl
  · rintro ⟨col, idx, terms, i⟩ out inv step
    simp only [collect_input_modules_loop.body] at step
    split at step
    · cases Result.ok_injective step
    · simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, _⟩, collected, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err => cases Result.ok_injective step
      | Ok ts =>
        obtain ⟨updated, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        intro group member
        change group ∈ updated.val at member
        rw [push_ok _ _ _ pushed, List.mem_append, List.mem_singleton] at member
        rcases member with prior | rfl
        · exact inv group prior
        · exact collected_module_roots decodeRoot collected
  · rintro ⟨col, idx, terms, i⟩ out inv step rows success
    simp only [collect_input_modules_loop.body] at step
    split at step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      obtain rfl := (core.result.Result.Ok.inj success).symm
      exact inv
    · simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err =>
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        cases success
      | Ok ts =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
  · simp [CollectedRoots, alloc.vec.Vec.with_capacity]

private theorem register_function_pool {mi : Usize} {m : beam.BeamModule} {modAtom : U32}
    {atomMap labelFunc labels : Slice U32} {before after : Tables} {row : Usize × Usize × Usize}
    {r : core.result.Result Unit CompileError}
    (run : register_function mi m modAtom atomMap labelFunc before row = ok (r, labels, after)) :
    after.literals = before.literals := by
  rcases row with ⟨start, info, finish⟩
  unfold register_function at run
  repeat' first
    | (solve | obtain ⟨_, _, rfl⟩ := (Result.ok_injective run).symm; rfl)
    | simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, lift, bind_ok] at run
    | obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run

private theorem module_functions_pool {mi : Usize} {m : beam.BeamModule} {modAtom : U32}
    {atomMap : Slice U32} {before after : Tables} {labels : Ids}
    (run : module_functions mi m modAtom atomMap before = ok (.Ok labels, after)) :
    after.literals = before.literals := by
  unfold module_functions at run
  simp only [lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨scan, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases scan with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok functions =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    unfold module_functions_loop at run
    refine loop_success _ (fun (c : Tables × Ids × Usize) => c.1.literals = before.literals)
      (fun (out : core.result.Result Ids CompileError × Tables) => out.2.literals = before.literals)
      ?_ ?_ _ _ rfl run
    · rintro ⟨table, label, f⟩ next inv step
      simp only [module_functions_loop.body] at step
      split at step
      · cases Result.ok_injective step
      · obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        simp only [lift, bind_ok] at step
        obtain ⟨⟨r, _, updated⟩, registered, step⟩ := (bind_eq_ok _ _ _).mp step
        cases r with
        | Err err => cases Result.ok_injective step
        | Ok value =>
          obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
          exact (register_function_pool registered).trans inv
    · rintro ⟨table, label, f⟩ out inv step
      simp only [module_functions_loop.body] at step
      split at step
      · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact inv
      · obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        simp only [lift, bind_ok] at step
        obtain ⟨⟨r, _, updated⟩, registered, step⟩ := (bind_eq_ok _ _ _).mp step
        cases r with
        | Err err =>
          obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
          exact (register_function_pool registered).trans inv
        | Ok value => cases Result.ok_injective step

private theorem build_module_roots {mi : Usize} {base : Usize} {m : beam.BeamModule}
    {atoms : BeamcCore.Lift.ssa.atoms.AtomTable} {decoded : Slice EtfTerm} {before after : Tables} {ctx : ModCtx}
    (valid : DecodedRoots decoded.val)
    (run : build_module mi m atoms base decoded before = ok (.Ok ctx, after)) :
    before.literals.val.length ≤ after.literals.val.length ∧ RootsWithin ctx.lit_map after.literals.val.length := by
  unfold build_module at run
  obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r, lits⟩, compiled, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok roots =>
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue roots)) _ = _ at run
    rw [bind_ok] at run
    obtain ⟨⟨r, tab⟩, functions, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok labels =>
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue labels)) _ = _ at run
      rw [bind_ok] at run
      obtain ⟨⟨r, exports⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok value =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue value)) _ = _ at run
        rw [bind_ok] at run
        obtain ⟨ctxEq, afterEq⟩ := Prod.mk.inj (Result.ok_injective run)
        obtain rfl := (core.result.Result.Ok.inj ctxEq).symm
        subst after
        have pool := module_functions_pool functions
        change tab.literals = lits at pool
        change before.literals.val.length ≤ tab.literals.val.length ∧ RootsWithin roots tab.literals.val.length
        rw [pool]
        exact module_literal_roots valid compiled

private def ModuleRoots (mods : List ModCtx) (size : Nat) : Prop :=
  ∀ mc ∈ mods, RootsWithin mc.lit_map size

private theorem built_table_roots {prog : BeamcCore.Lift.beam.BeamProgram} {atoms : BeamcCore.Lift.ssa.atoms.AtomTable}
    {bases : Slice U32} {decoded : Slice (alloc.vec.Vec EtfTerm)} {before after : Tables}
    {mods : alloc.vec.Vec ModCtx} {keys : alloc.vec.Vec (U64 × U32)}
    (valid : CollectedRoots decoded.val)
    (run : build_module_tables prog atoms bases decoded before = ok (.Ok (mods, keys), after)) :
    ModuleRoots mods.val after.literals.val.length := by
  unfold build_module_tables build_module_tables_loop at run
  refine (loop_success _ (fun (c : Tables × alloc.vec.Vec ModCtx × alloc.vec.Vec (U64 × U32) × Usize) =>
    ModuleRoots c.2.1.val c.1.literals.val.length)
    (fun (res : core.result.Result (alloc.vec.Vec ModCtx × alloc.vec.Vec (U64 × U32)) CompileError × Tables) =>
      ∀ rows, res.1 = .Ok rows → ModuleRoots rows.1.val res.2.literals.val.length) ?_ ?_ _ _ ?_ run) (mods, keys) rfl
  · rintro ⟨tab, prior, keys, index⟩ next inv step
    simp only [build_module_tables_loop.body] at step
    split at step
    · cases Result.ok_injective step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨decodedRow, fetched, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨status, updated⟩, built, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err => cases Result.ok_injective step
      | Ok ctx =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨mods', pushed, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        obtain ⟨i, read⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ fetched
        have inputs : DecodedRoots (alloc.vec.Vec.deref decodedRow).val := by
          rw [BeamcProofs.Ssa.deref_val]
          exact valid _ (read ▸ List.getElem_mem i)
        obtain ⟨growth, new⟩ := build_module_roots inputs built
        intro mc member
        change mc ∈ mods'.val at member
        rw [push_ok _ _ _ pushed, List.mem_append, List.mem_singleton] at member
        rcases member with existing | rfl
        · exact fun root h => (inv mc existing root h).trans_le growth
        · exact new
  · rintro ⟨tab, prior, keys, index⟩ result inv step rows success
    simp only [build_module_tables_loop.body] at step
    split at step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      obtain rfl := (core.result.Result.Ok.inj success).symm
      exact inv
    · simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨status, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        cases success
      | Ok ctx =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
  · simp [ModuleRoots, alloc.vec.Vec.with_capacity]

private theorem default_node_grows {default : Option beam.BeamArg} {mc : ModCtx} {old new : Pool}
    {r : core.result.Result (Option U32) CompileError}
    (run : default_node default mc old = ok (r, new)) : old.val.length ≤ new.val.length := by
  have unchanged (result : core.result.Result (Option U32) CompileError)
      (same : ok (result, old) = ok (r, new)) : old.val.length ≤ new.val.length := by
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective same)
    exact Nat.le_refl _
  have appended (result : core.result.Result (Option U32) CompileError) {node : ssa.LitNode}
      {pool : Pool} (pushed : alloc.vec.Vec.push old node = ok pool)
      (same : ok (result, pool) = ok (r, new)) : old.val.length ≤ new.val.length := by
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective same)
    rw [push_ok _ _ _ pushed, List.length_append]
    exact Nat.le_add_right ..
  cases default with
  | none => exact unchanged _ run
  | some arg =>
    cases arg <;> simp only [default_node, lift, bind_ok] at run
    case LiteralInt | BigInt | Atom =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      exact appended _ pushed run
    case FloatBits | Nil =>
      obtain ⟨_, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      exact appended _ pushed run
    all_goals
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      exact unchanged _ run

private theorem lowered_record_grows {r : beam.NativeRecordDef} {mc : ModCtx} {old new : Pool}
    {result : core.result.Result BeamcCore.Opt.ssa.SsaRecordDef CompileError}
    (run : lower_record r mc old = ok (result, new)) : old.val.length ≤ new.val.length := by
  unfold lower_record lower_record_loop at run
  refine loop_success _ (fun (c : Pool × Ids × alloc.vec.Vec (Option U32) × Usize) =>
    old.val.length ≤ c.1.val.length) (fun res => old.val.length ≤ res.2.val.length) ?_ ?_ _ _ (Nat.le_refl _) run
  · rintro ⟨pool, atoms, defaults, i⟩ next inv step
    simp only [lower_record_loop.body] at step
    split at step
    · split at step
      · simp only [lift, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨status, _⟩, lowered, step⟩ := (bind_eq_ok _ _ _).mp step
        cases status with
        | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        | Ok value =>
          change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue value)) _ = _ at step
          rw [bind_ok] at step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
          exact inv.trans (default_node_grows lowered)
      · simp only [lift, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
  · rintro ⟨pool, atoms, defaults, i⟩ out inv step
    simp only [lower_record_loop.body] at step
    split at step
    · split at step
      · simp only [lift, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨status, _⟩, lowered, step⟩ := (bind_eq_ok _ _ _).mp step
        cases status with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
          subst out
          exact inv.trans (default_node_grows lowered)
        | Ok value =>
          change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue value)) _ = _ at step
          rw [bind_ok] at step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
      · simp only [lift, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact inv
    · simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact inv

private abbrev RecordRows := alloc.vec.Vec BeamcCore.Opt.ssa.SsaRecordDef
private abbrev ModuleRows := Slice ModCtx

private theorem lowered_module_records_grows {m : beam.BeamModule} {ctx : ModCtx} {old new : Pool}
    {records output : RecordRows} {result : core.result.Result Unit CompileError}
    (run : lower_module_records m ctx old records = ok (result, new, output)) :
    old.val.length ≤ new.val.length := by
  unfold lower_module_records lower_module_records_loop at run
  refine loop_success _ (fun (c : Pool × RecordRows × Usize) => old.val.length ≤ c.1.val.length)
    (fun res => old.val.length ≤ res.2.1.val.length) ?_ ?_ _ _ (Nat.le_refl _) run
  · rintro ⟨pool, rows, i⟩ next inv step
    simp only [lower_module_records_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, _⟩, lowered, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
      | Ok value =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue value)) _ = _ at step
        rw [bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        exact inv.trans (lowered_record_grows lowered)
    · cases Result.ok_injective step
  · rintro ⟨pool, rows, i⟩ out inv step
    simp only [lower_module_records_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, _⟩, lowered, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        subst out
        exact inv.trans (lowered_record_grows lowered)
      | Ok value =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue value)) _ = _ at step
        rw [bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact inv

private theorem resolved_row_roots {m : beam.BeamModule} {exports deferred : Slice (U64 × U32)}
    {ctx updated : ModCtx} {old new : Pool} {records output : RecordRows}
    {result : core.result.Result Unit CompileError}
    (run : resolve_module_tables_row m exports deferred ctx old records = ok (result, updated, new, output)) :
    updated.lit_map = ctx.lit_map ∧ old.val.length ≤ new.val.length := by
  unfold resolve_module_tables_row at run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
    obtain ⟨_, rfl, rfl, rfl⟩ := run
    exact ⟨rfl, Nat.le_refl _⟩
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨_, _, _⟩, lowered, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, tail⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain ⟨ctxEq, tail⟩ := Prod.mk.inj tail
    obtain ⟨poolEq, _⟩ := Prod.mk.inj tail
    subst updated new
    exact ⟨rfl, lowered_module_records_grows lowered⟩

private theorem resolved_table_roots {prog : BeamcCore.Lift.beam.BeamProgram} {exports deferred : Slice (U64 × U32)}
    {mods updated : ModuleRows} {old new : Pool} {records : RecordRows}
    (bounded : ModuleRoots mods.val old.val.length)
    (run : resolve_module_tables prog exports deferred mods old = ok (.Ok records, updated, new)) :
    ModuleRoots updated.val new.val.length := by
  unfold resolve_module_tables resolve_module_tables_loop at run
  refine (loop_success _ (fun (c : ModuleRows × Pool × RecordRows × Usize) =>
    ModuleRoots c.1.val c.2.1.val.length)
    (fun (res : core.result.Result RecordRows CompileError × ModuleRows × Pool) =>
      ∀ r, res.1 = .Ok r → ModuleRoots res.2.1.val res.2.2.val.length) ?_ ?_ _ _ bounded run) records rfl
  · rintro ⟨mods, pool, rows, i⟩ next inv step
    simp only [resolve_module_tables_loop.body] at step
    split at step
    · cases Result.ok_injective step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨ctx, back⟩, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨result, mc, lits, _⟩, lowered, step⟩ := (bind_eq_ok _ _ _).mp step
      cases result with
      | Err err => cases Result.ok_injective step
      | Ok value =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        unfold Slice.index_mut_usize at indexed
        obtain ⟨before, fetched, indexed⟩ := (bind_eq_ok _ _ _).mp indexed
        obtain ⟨inside, read⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ fetched
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective indexed)
        obtain ⟨same, growth⟩ := resolved_row_roots lowered
        intro context member root rooted
        change context ∈ (mods.set i mc).val at member
        rw [Slice.set_val_eq] at member
        obtain ⟨j, atIndex⟩ := List.mem_iff_getElem?.mp member
        by_cases equal : i.val = j
        · subst j
          rw [List.getElem?_set_self inside] at atIndex
          obtain rfl := Option.some.inj atIndex
          have present : before ∈ mods.val := read ▸ List.getElem_mem inside
          exact (inv before present root (same ▸ rooted)).trans_le growth
        · rw [List.getElem?_set_ne equal] at atIndex
          exact (inv context (List.mem_of_getElem? atIndex) root rooted).trans_le growth
  · rintro ⟨mods, pool, rows, i⟩ out inv step records success
    simp only [resolve_module_tables_loop.body] at step
    split at step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact inv
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨result, _, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases result with
      | Err err =>
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        cases success
      | Ok value =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step

include decodeRoot in
/-- Every literal map of a successfully prepared production program
refers inside the prepared arena, including after import resolution and
native-record default lowering. -/
theorem prepared_module_roots_of_decoder {prog : BeamcCore.Lift.beam.BeamProgram} {plan : LiftPlan} {ctx : ModCtx}
    (prepared : lift_prepare prog = ok (.Ok plan)) (member : ctx ∈ plan.ctx.mods.val) :
    ∀ root ∈ ctx.lit_map.val, root.val < plan.literals.val.length := by
  unfold lift_prepare lift_prepare_with_on_load at prepared
  simp only [lift, bind_ok] at prepared
  obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨_, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨collected, _⟩, collect, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  cases collected with
  | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
  | Ok result =>
    obtain ⟨bases, decoded⟩ := result
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (bases, decoded))) _ = _ at prepared
    rw [bind_ok] at prepared
    obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨_, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨built, _⟩, build, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    cases built with
    | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
    | Ok result =>
      obtain ⟨mods, keys⟩ := result
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (mods, keys))) _ = _ at prepared
      rw [bind_ok] at prepared
      obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
      obtain ⟨unique, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
      cases unique with
      | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
      | Ok checked =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue checked)) _ = _ at prepared
        rw [bind_ok] at prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        simp only [Bool.false_eq_true, ite_false] at prepared
        obtain ⟨⟨resolved, _, _⟩, resolve, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        cases resolved with
        | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
        | Ok records =>
          change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue records)) _ = _ at prepared
          rw [bind_ok] at prepared
          obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective prepared)).symm
          have decodedBound := collected_input_roots decodeRoot collect
          have original := built_table_roots
            (by simpa only [BeamcProofs.Ssa.deref_val] using decodedBound) build
          have final := resolved_table_roots original resolve
          exact final _ member

end BeamcProofs.Sim.BeamToSsa.LiftLiteralArena
