import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftF0Sites
import BeamcProofs.Top.LiftAtomMap
import BeamcProofs.Top.ImportResolvesExportReal
import BeamcProofs.Top.LiftHopSharedFacts

/-!
# `IMPORT-RESOLVES-F0`: a placed `call_ext_only` resolves to the same builtin on both sides

At a placement whose source instruction is `call_ext_only n i` of a real lifter output, the
lifter closes the placement's row with the tail call its import resolves to
(`call_ext_only_closes`, `call_ext_only_closes_apply`). That row is a block of an installed
function of the program, so the narrow build's `tailBif` (no `TailCallDirect`, no
`TailCallApply`, `CompileSpec.tailBifOnly`) leaves only `Callee::Bif`.

This file has the lifter-side part: the closed row is a row of the program.
-/

namespace BeamcProofs.Top.LiftF0Import

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Top.LiftF0Sites

open private tailTerm from BeamcProofs.Sim.BeamToSsa.LiftCall
open private extendedProgram from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open private extendedModule from BeamcProofs.Sim.BeamToSsa.LiftGuard
open private combine from BeamcProofs.Sim.BeamToSsa.LiftSourceNames

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-! ## Emitting a constant keeps the cursor and the row count -/

theorem emit_keeps (s : FnLift) (ins : ssa.SsaInstr) {out : FnLift} (run : FnLift.emit s ins = ok out) :
    out.cur = s.cur ∧ out.blocks.val.length = s.blocks.val.length := by
  unfold FnLift.emit at run
  split at run
  · obtain rfl := Result.ok_injective run
    exact ⟨rfl, rfl⟩
  · simp only [lift, bind_ok] at run
    obtain ⟨⟨sb, back⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ idxRun
    obtain ⟨v, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    refine ⟨rfl, ?_⟩
    change (s.blocks.set _ _).val.length = _
    simp [alloc.vec.Vec.set_val_eq]

theorem const_atom_g_keeps (s : FnLift) (g : U32) {v : ssa.ValId} {out : FnLift}
    (run : FnLift.const_atom_g s g = ok (v, out)) :
    out.cur = s.cur ∧ out.blocks.val.length = s.blocks.val.length := by
  unfold FnLift.const_atom_g FnLift.emit_constant at run
  obtain ⟨⟨d, s1⟩, newRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨si, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨s2, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have shape := LiftF0Rows.new_val_shape s _ _ newRun
  dsimp only at shape
  obtain ⟨c, l⟩ := emit_keeps s1 si emitRun
  rw [c, l, shape]
  exact ⟨rfl, rfl⟩

/-- `call_target` on a fallback `apply` emits the two atom constants into the open row and names
them; the cursor and the row count stay. -/
theorem call_target_apply (s : FnLift) (m f : U32) {target : ssa.lift.CallTarget} {out : FnLift}
    (run : FnLift.call_target s (.Apply m f) = ok (target, out)) :
    out.cur = s.cur ∧ out.blocks.val.length = s.blocks.val.length ∧
      ∃ mv fv, target = .Apply mv fv := by
  simp only [FnLift.call_target] at run
  obtain ⟨⟨mv, s1⟩, first, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨fv, s2⟩, second, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨c1, l1⟩ := const_atom_g_keeps s m first
  obtain ⟨c2, l2⟩ := const_atom_g_keeps s1 f second
  exact ⟨c2.trans c1, l2.trans l1, mv, fv, rfl⟩

/-- A `call_ext_only` dispatch that succeeds resolved its import and selected its call target. -/
theorem call_ext_only_resolves {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} {n i : U64}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 78#u16)
    (operands : ins.args.val = [.Unsigned n, .Unsigned i])
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ callee out, FnLift.import state input (.Unsigned i) = ok callee ∧
      FnLift.call_target state callee = ok out := by
  have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok ins := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, found]
  have readArity : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok (.Unsigned n) := by
    simp [Slice.index_usize, operands]
  have readImport : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok (.Unsigned i) := by
    simp [Slice.index_usize, operands]
  have flag := LiftTailDispatch.no_handler (LiftTailDispatch.tail_dispatch_empty found (.inr (.inr (.inr (.inl opcode)))) run)
  unfold FnLift.lift_instr at run
  rw [indexed, bind_ok, opcode] at run
  change (do
    let (r, next) ← FnLift.lift_named_call state input (alloc.vec.Vec.deref ins.args) 78#u16 index
    let flow ← core.result.Result.Insts.CoreOpsTry.branch r
    match flow with
    | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
    | .Break residual =>
      let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Usize (core.convert.FromSame _) residual
      ok (err, next)) = _ at run
  obtain ⟨⟨r, next⟩, named, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold FnLift.lift_named_call at named
  simp only [flag, ↓reduceIte, readArity, BeamcCore.Lift.ssa.lift.uval, bind_ok, lift] at named
  obtain ⟨result, _, named⟩ := (bind_eq_ok _ _ _).mp named
  cases result with
  | Ok ids =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, readImport] at named
    obtain ⟨callee, imported, named⟩ := (bind_eq_ok _ _ _).mp named
    obtain ⟨out, selected, _⟩ := (bind_eq_ok _ _ _).mp named
    exact ⟨callee, out, imported, selected⟩
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at named
    obtain ⟨rfl, rfl⟩ := named
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

/-- **A `call_ext_only` resolved to a fallback `apply` closes the active row with
`TailCallApply`.** -/
theorem call_ext_only_closes_apply {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} {n i : U64} {m f : U32} {current : U32} {row : ssa.SsaBlock}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 78#u16)
    (operands : ins.args.val = [.Unsigned n, .Unsigned i])
    (imported : FnLift.import state input (.Unsigned i) = ok (.Apply m f))
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after))
    (active : state.cur = some current) (rowAt : state.blocks.val[current.val]? = some row) :
    ∃ ids, ∃ row' : ssa.SsaBlock, ∃ mv fv, after.cur = none ∧
      after.blocks.val[current.val]? = some { row' with term := .TailCallApply mv fv ids } := by
  obtain ⟨ids, readArgs⟩ := call_ext_only_args found opcode operands run
  obtain ⟨callee, ⟨target, resolved⟩, imported', selected⟩ := call_ext_only_resolves found opcode operands run
  rw [imported] at imported'
  obtain rfl := Result.ok_injective imported'
  obtain ⟨c, l, mv, fv, rfl⟩ := call_target_apply state m f selected
  have inside : current.val < resolved.blocks.val.length := by
    rw [l]; exact (List.getElem?_eq_some_iff.mp rowAt).1
  obtain ⟨after', ran, closed, outputAt, -⟩ :=
    LiftCall.external_tail_dispatch state resolved input index block found (.inr opcode)
      (LiftTailDispatch.tail_dispatch_empty found (.inr (.inr (.inr (.inl opcode)))) run)
      (by simp [operands]) (by simp [operands]) readArgs imported selected (c.trans active)
      (List.getElem?_eq_getElem inside)
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans ran))
  exact ⟨ids, _, mv, fv, closed, by simpa only [tailTerm] using outputAt⟩

/-! ## The closed row of a placement is a row of the program -/

/-- **The placement's row ends with the term the dispatch closed it with.** The term-only part of
`closed_target`: any closing row, any term the verifier's remap fixes. -/
theorem row_term_of_closed {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {skip stop : Usize} {after : FnLift} {r : ssa.SsaBlock} {term : ssa.SsaTerm}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (finished : after.cur = none)
    (closedAt : after.blocks.val[site.current.val]? = some { r with term := term })
    (fixed : ∀ map : Slice U32, ssa.verify.remap_term term map = ok term) :
    site.row.term = term := by
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.numBits] at this
    omega
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active stopAt within dispatch
    (by rw [finished]; nofun) (List.getElem?_eq_some_iff.mp closedAt).1 bounded
  rw [← final, site.originalAt] at closedAt
  have rawEq := Option.some.inj closedAt
  have rawTerm : site.original.term = term := by rw [rawEq]
  obtain ⟨visited, _, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, mapped, final, header, _, rank, remap, finalAt, _, _, termAt, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have inside := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  rw [denseEq, site.rowAt] at finalAt
  obtain rfl := Option.some.inj finalAt
  have keepTerm := remap.2.2.2
  rw [rawTerm, fixed] at keepTerm
  exact termAt.trans (Result.ok_injective keepTerm).symm

/-- The placement's row is a block of an installed function of the program. -/
theorem row_mem {core : ssa.SsaProgram} [ProgOf core] {s t : Frame} (site : FramePlacement core s t) :
    ∃ fn ∈ core.functions.val, site.row ∈ fn.blocks.val :=
  ⟨site.fn, site.lifted.installed, List.mem_of_getElem? site.rowAt⟩

/-- **A placed `call_ext_only` resolves to a builtin, a function of the program or `apply`.** The
import is `Callee::Bif`, and the placement's row ends with that `TailCallBif` (its arguments read at
the call), `Callee::Direct`, or `Callee::Apply` (a name outside the program, an override or a
deferred module). -/
theorem placed_import {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {n i : U64} {stop : Usize}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 78#u16)
    (operands : ins.args.val = [.Unsigned n, .Unsigned i])
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop) :
    (∃ ma fa ids, FnLift.import site.state site.lifted.input (.Unsigned i) = ok (.Bif ma fa) ∧
      FnLift.x_args site.state site.lifted.input (UScalar.cast .U32 n) site.bytecode = ok (.Ok ids) ∧
      site.row.term = .TailCallBif ma fa ids) ∨
    (∃ fid, FnLift.import site.state site.lifted.input (.Unsigned i) = ok (.Direct fid)) ∨
    ∃ ma fa, FnLift.import site.state site.lifted.input (.Unsigned i) = ok (.Apply ma fa) := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨callee, _, imported, _⟩ := call_ext_only_resolves found opcode operands dispatch
  cases callee with
  | Direct fid => exact .inr (.inl ⟨fid, imported⟩)
  | Apply m f => exact .inr (.inr ⟨m, f, imported⟩)
  | Bif ma fa =>
    obtain ⟨ids, readArgs, finished, closedAt⟩ := call_ext_only_closes found opcode operands imported
      (fun _ _ => nofun) dispatch site.active site.prefixAt
    exact .inl ⟨ma, fa, ids, imported, readArgs,
      row_term_of_closed site fits stopAt within dispatch finished closedAt (fun _ => rfl)⟩

/-! ## Import resolution: every entry of a module's `imports` is `resolve_import`'s verdict -/

open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post post_loop flow)
open BeamcCore.Lift

/-- Each entry of `imports` is what `resolve_import` gives at its index. -/
def ImportsResolved (m : beam.BeamModule) (mc : ssa.program.ModCtx) (keys deferred : Slice (U64 × U32))
    (imports : List ssa.program.Callee) : Prop :=
  ∀ (t : Nat) c, imports[t]? = some c → ∃ tu : Usize, tu.val = t ∧
    ssa.program.resolve_import m mc keys deferred tu = ok (.Ok c)

theorem resolve_imports_resolved {m : beam.BeamModule} {mc : ssa.program.ModCtx}
    {keys deferred : Slice (U64 × U32)} :
    Post (ssa.program.resolve_imports m mc keys deferred)
      (fun out => ∀ imports, out = .Ok imports → ImportsResolved m mc keys deferred imports.val) := by
  intro out run
  unfold ssa.program.resolve_imports ssa.program.resolve_imports_loop at run
  refine post_loop (invariant := fun (st : alloc.vec.Vec ssa.program.Callee × Usize) =>
      st.1.val.length = st.2.val ∧ ImportsResolved m mc keys deferred st.1.val)
    (property := fun out => ∀ imports, out = .Ok imports → ImportsResolved m mc keys deferred imports.val)
    ⟨by simp [alloc.vec.Vec.with_capacity], fun t c found => by simp [alloc.vec.Vec.with_capacity] at found⟩
    ?_ out run
  rintro ⟨imports, t⟩ ⟨len, held⟩ step stepped
  dsimp only at len held
  unfold ssa.program.resolve_imports_loop.body at stepped
  dsimp only at stepped
  split at stepped
  · obtain ⟨r, resolved, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    cases r with
    | Ok c =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at stepped
      obtain ⟨imports1, pushed, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨t1, inc, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      have pv := BeamcProofs.Ssa.push_ok _ _ _ pushed
      have tv := BeamcProofs.Ssa.add1_ok _ _ inc
      refine ⟨by simp [pv, len, tv], fun k c' found => ?_⟩
      rw [pv] at found
      by_cases old : k < imports.val.length
      · rw [List.getElem?_append_left old] at found
        exact held k c' found
      · rw [List.getElem?_append_right (by omega)] at found
        have k0 : k - imports.val.length = 0 := by
          rcases h : k - imports.val.length with _ | j
          · rfl
          · rw [h] at found; simp at found
        rw [k0] at found
        obtain rfl := Option.some.inj found
        exact ⟨t, by omega, resolved⟩
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at stepped
      obtain rfl := stepped
      intro imports h
      cases h
  · obtain rfl := Result.ok_injective stepped
    intro out h
    cases h
    exact held

theorem resolve_row_imports {module : beam.BeamModule} {keys deferred : Slice (U64 × U32)}
    {ctx after : ssa.program.ModCtx} {literals literals' : alloc.vec.Vec ssa.LitNode}
    {records records' : alloc.vec.Vec ssa.SsaRecordDef} {u : Unit}
    (run : ssa.program.resolve_module_tables_row module keys deferred ctx literals records =
      ok (.Ok u, after, literals', records')) :
    ImportsResolved module ctx keys deferred after.imports.val ∧ after.atom_map = ctx.atom_map := by
  unfold ssa.program.resolve_module_tables_row at run
  obtain ⟨resolved, imports, run⟩ := (bind_eq_ok _ _ _).mp run
  cases resolved with
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    have e := Result.ok_injective run
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, -, -⟩ := e
    exact ⟨resolve_imports_resolved _ imports val rfl, rfl⟩
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

/-- Module `k`'s resolved context: its imports are `resolve_import`'s verdicts against the
context before resolution, whose atom map it keeps. -/
def ResolvedAt (prog : beam.BeamProgram) (keys deferred : Slice (U64 × U32))
    (before after : List ssa.program.ModCtx) (k : Nat) : Prop :=
  ∃ m mc changed, prog.modules.val[k]? = some m ∧ before[k]? = some mc ∧ after[k]? = some changed ∧
    ImportsResolved m mc keys deferred changed.imports.val ∧ changed.atom_map = mc.atom_map

theorem resolve_tables_imports {prog : beam.BeamProgram} {keys deferred : Slice (U64 × U32)}
    {mods : Slice ssa.program.ModCtx} {literals : alloc.vec.Vec ssa.LitNode} :
    Post (ssa.program.resolve_module_tables prog keys deferred mods literals)
      (fun out => ∀ records, out.1 = .Ok records →
        ∀ k < prog.modules.val.length, ResolvedAt prog keys deferred mods.val out.2.1.val k) := by
  intro out run
  unfold ssa.program.resolve_module_tables ssa.program.resolve_module_tables_loop at run
  refine post_loop (invariant := fun (state : Slice ssa.program.ModCtx × alloc.vec.Vec ssa.LitNode ×
        alloc.vec.Vec ssa.SsaRecordDef × Usize) =>
        (∀ k < state.2.2.2.val, ResolvedAt prog keys deferred mods.val state.1.val k) ∧
        ∀ k, state.2.2.2.val ≤ k → state.1.val[k]? = mods.val[k]?)
    (property := fun out => ∀ records, out.1 = .Ok records →
        ∀ k < prog.modules.val.length, ResolvedAt prog keys deferred mods.val out.2.1.val k)
    ⟨fun k hk => by simp at hk, fun k _ => rfl⟩ ?_ out run
  rintro ⟨current, pool, records, mi⟩ ⟨done, rest⟩ step stepped
  dsimp only at done rest stepped
  unfold ssa.program.resolve_module_tables_loop.body at stepped
  dsimp only at stepped
  split at stepped
  · rename_i atEnd
    obtain rfl := Result.ok_injective stepped
    intro records' _ k hk
    apply done k
    have : mi.val = prog.modules.val.length := by
      rw [atEnd]; simp
    omega
  · rename_i notEnd
    obtain ⟨bm, readModule, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨mc, back⟩, opened, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨result, changed, pool', records'⟩, row, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    unfold Slice.index_mut_usize at opened
    obtain ⟨mc0, read, opened⟩ := (bind_eq_ok _ _ _).mp opened
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective opened)
    obtain ⟨inside, value⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
    obtain ⟨mInside, mValue⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ readModule
    cases result with
    | Ok u =>
      obtain ⟨resolvedRow, sameMap⟩ := resolve_row_imports row
      obtain ⟨mi1, inc, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      have mv := BeamcProofs.Ssa.add1_ok _ _ inc
      have before : current.val[mi.val]? = mods.val[mi.val]? := rest mi.val (le_refl _)
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · change ResolvedAt prog keys deferred mods.val (current.set mi changed).val k
        rw [mv] at hk
        by_cases here : k = mi.val
        · subst here
          obtain ⟨original, atOriginal⟩ : ∃ original, mods.val[mi.val]? = some original := by
            rw [← before]; exact ⟨_, List.getElem?_eq_getElem inside⟩
          have mcEq : mc0 = original := by
            rw [value, ← Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans (before.trans atOriginal))]
          subst mcEq
          refine ⟨bm, mc0, changed, ?_, atOriginal, ?_, resolvedRow, sameMap⟩
          · rw [mValue]; exact List.getElem?_eq_getElem mInside
          · rw [Slice.set_val_eq, List.getElem?_set_self inside]
        · obtain ⟨m, mc', ch, a, b, c, d, e⟩ := done k (by omega)
          refine ⟨m, mc', ch, a, b, ?_, d, e⟩
          rw [Slice.set_val_eq, List.getElem?_set_ne (Ne.symm here)]
          exact c
      · change (current.set mi changed).val[k]? = _
        rw [mv] at hk
        rw [Slice.set_val_eq, List.getElem?_set_ne (by omega)]
        exact rest k (by omega)
    | Err e =>
      obtain rfl := Result.ok_injective stepped
      intro records h
      cases h

/-- **`lift_prepare` resolves every module's imports.** -/
theorem prepared_imports {prog : beam.BeamProgram} {plan : ssa.program.LiftPlan}
    {d : Bool} (prepared : ssa.program.lift_prepare_with_on_load prog d = ok (.Ok plan)) :
    ∃ (keys deferred : Slice (U64 × U32)) (before : List ssa.program.ModCtx),
      ∀ k < prog.modules.val.length, ResolvedAt prog keys deferred before plan.ctx.mods.val k := by
  unfold ssa.program.lift_prepare_with_on_load at prepared
  simp only [lift, bind_ok] at prepared
  obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨_, col1⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨collected, col2⟩, hcoll, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  cases collected with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
  | Ok result =>
    obtain ⟨bases, decoded⟩ := result
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (bases, decoded))) _ = _ at prepared
    rw [bind_ok] at prepared
    obtain ⟨atoms, hfin, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨atoms1, extra1⟩, hloop, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨built, tab⟩, tables, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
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
               have all := resolve_tables_imports _ resolving
               cases resolved with
               | Err _ =>
                 simp [core.result.Result.Insts.CoreOpsTry.branch,
                   core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
               | Ok records =>
                 change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue records)) _ = _ at prepared
                 rw [bind_ok] at prepared
                 simp at prepared
                 subst plan
                 exact ⟨_, _, _, all records rfl⟩)
            | obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared)

/-! ## A builtin import: its origin, and both export tables -/

/-- A builtin import comes from the module's import entry whose names `resolves_to_bif` accepts. -/
theorem bif_import_origin {m : beam.BeamModule} {mc : ssa.program.ModCtx}
    {exports deferred : Slice (U64 × U32)} {index : Usize} {mg fg : U32}
    (run : ssa.program.resolve_import m mc exports deferred index = ok (.Ok (.Bif mg fg))) :
    ∃ (imported : beam.ImportEntry) (moduleText functionText : String) (moduleName functionName : Str),
      m.imports.val[index.val]? = some imported ∧
      mc.atom_map.val[imported.mod_atom.val]? = some mg ∧
      mc.atom_map.val[imported.fun_atom.val]? = some fg ∧
      m.atoms.val[imported.mod_atom.val]? = some moduleText ∧
      m.atoms.val[imported.fun_atom.val]? = some functionText ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref moduleText = ok moduleName ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref functionText = ok functionName ∧
      ssa.bifs.resolves_to_bif moduleName functionName imported.arity = ok true := by
  unfold ssa.program.resolve_import at run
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
  · exfalso
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨b1, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases b1
    · simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases o with
      | some _ => simp [core.option.Option.is_some] at run
      | none =>
        simp only [core.option.Option.is_some, Bool.false_eq_true, ite_false] at run
        obtain ⟨packed, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases packed with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | Ok val =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
          obtain ⟨o1, _, run⟩ := (bind_eq_ok _ _ _).mp run
          cases o1 <;> simp at run
    · simp at run
  · simp only [ite_true] at run
    have e := Result.ok_injective run
    simp only [core.result.Result.Ok.injEq, ssa.program.Callee.Bif.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨importBound, importEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ importedAt
    obtain ⟨moduleBound, moduleEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ moduleAt
    obtain ⟨functionBound, functionEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ functionAt
    obtain ⟨moduleTextBound, moduleTextEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ moduleTextAt
    obtain ⟨functionTextBound, functionTextEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ functionTextAt
    refine ⟨imported, moduleText, functionText, moduleName, functionName, ?_, ?_, ?_, ?_, ?_,
      moduleView, functionView, bifTest⟩
    · rw [List.getElem?_eq_getElem importBound, ← importEq]
    · rw [← BeamcProofs.Ssa.cast_usize imported.mod_atom, List.getElem?_eq_getElem moduleBound, ← moduleEq]
    · rw [← BeamcProofs.Ssa.cast_usize imported.fun_atom, List.getElem?_eq_getElem functionBound, ← functionEq]
    · rw [← BeamcProofs.Ssa.cast_usize imported.mod_atom, List.getElem?_eq_getElem moduleTextBound,
        ← moduleTextEq]
    · rw [← BeamcProofs.Ssa.cast_usize imported.fun_atom, List.getElem?_eq_getElem functionTextBound,
        ← functionTextEq]

/-- **An `apply` import names the module's mapped atoms.** Whichever branch of `resolve_import`
gives `Callee::Apply` (an override, a deferred module, a name outside the program), its atoms are the
module's `atom_map` images of the import entry's names. -/
theorem apply_import_origin {m : beam.BeamModule} {mc : ssa.program.ModCtx}
    {exports deferred : Slice (U64 × U32)} {index : Usize} {mg fg : U32}
    (run : ssa.program.resolve_import m mc exports deferred index = ok (.Ok (.Apply mg fg))) :
    ∃ imported : beam.ImportEntry, m.imports.val[index.val]? = some imported ∧
      mc.atom_map.val[imported.mod_atom.val]? = some mg ∧
      mc.atom_map.val[imported.fun_atom.val]? = some fg := by
  unfold ssa.program.resolve_import at run
  obtain ⟨imported, importedAt, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨moduleAtom, moduleAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨functionAtom, functionAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨importBound, importEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ importedAt
  obtain ⟨moduleBound, moduleEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ moduleAt
  obtain ⟨functionBound, functionEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ functionAt
  have fin : ∃ imported' : beam.ImportEntry, m.imports.val[index.val]? = some imported' ∧
      mc.atom_map.val[imported'.mod_atom.val]? = some moduleAtom ∧
      mc.atom_map.val[imported'.fun_atom.val]? = some functionAtom := by
    refine ⟨imported, ?_, ?_, ?_⟩
    · rw [List.getElem?_eq_getElem importBound, ← importEq]
    · rw [← BeamcProofs.Ssa.cast_usize imported.mod_atom, List.getElem?_eq_getElem moduleBound, ← moduleEq]
    · rw [← BeamcProofs.Ssa.cast_usize imported.fun_atom, List.getElem?_eq_getElem functionBound,
        ← functionEq]
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨isBif, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases isBif
  · simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨b1, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases b1
    · simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases o with
      | some _ =>
        simp [core.option.Option.is_some] at run
        obtain ⟨rfl, rfl⟩ := run
        exact fin
      | none =>
        simp only [core.option.Option.is_some, Bool.false_eq_true, ite_false] at run
        obtain ⟨packed, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases packed with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | Ok val =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
          obtain ⟨o1, _, run⟩ := (bind_eq_ok _ _ _).mp run
          cases o1 with
          | some _ => simp at run
          | none =>
            simp at run
            obtain ⟨rfl, rfl⟩ := run
            exact fin
    · simp at run
      obtain ⟨rfl, rfl⟩ := run
      exact fin
  · simp at run

/-- **A deferred module is never called directly.** In the deferring mode of
`lift_prepare_with_on_load` (`defer_on_load = true`, the `init:boot/1` entry), `deferred` lists the
modules with an `on_load`; an import whose module is listed resolves to a BIF (BIF-first) or to
`Apply`, never to `Direct`: the call goes through the runtime, after the module has been loaded. -/
theorem resolve_import_deferred {m : beam.BeamModule} {mc : ssa.program.ModCtx}
    {exports deferred : Slice (U64 × U32)} {index : Usize} {c : ssa.program.Callee}
    (run : ssa.program.resolve_import m mc exports deferred index = ok (.Ok c))
    (listed : ∀ (imported : beam.ImportEntry) (mg : U32), m.imports.val[index.val]? = some imported →
      mc.atom_map.val[imported.mod_atom.val]? = some mg →
      ∃ p, ssa.atoms.find_pair deferred (UScalar.cast .U64 mg) = ok (some p)) :
    (∃ mg fg, c = .Bif mg fg) ∨ (∃ mg fg, c = .Apply mg fg) := by
  unfold ssa.program.resolve_import at run
  obtain ⟨imported, importedAt, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨moduleAtom, moduleAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨functionAtom, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨isBif, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases isBif
  · simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨override, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases override
    · simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨importBound, importEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ importedAt
      obtain ⟨moduleBound, moduleEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ moduleAt
      obtain ⟨p, found⟩ := listed imported moduleAtom
        (by rw [List.getElem?_eq_getElem importBound, ← importEq])
        (by rw [← BeamcProofs.Ssa.cast_usize imported.mod_atom, List.getElem?_eq_getElem moduleBound,
          ← moduleEq])
      rw [found] at run
      simp only [bind_ok, core.option.Option.is_some, ite_true] at run
      exact .inr ⟨moduleAtom, functionAtom,
        (core.result.Result.Ok.inj (Result.ok_injective run)).symm⟩
    · simp only [ite_true] at run
      exact .inr ⟨moduleAtom, functionAtom,
        (core.result.Result.Ok.inj (Result.ok_injective run)).symm⟩
  · simp only [ite_true] at run
    exact .inl ⟨moduleAtom, functionAtom, (core.result.Result.Ok.inj (Result.ok_injective run)).symm⟩

/-- The lifter reads a `call_ext_only`'s import from the module context's resolved imports. -/
theorem import_read {state : FnLift} {input : LiftInput} {i : U64} {c : ssa.program.Callee}
    (imported : FnLift.import state input (.Unsigned i) = ok c) :
    input.mc.imports.val[(UScalar.cast .Usize i).val]? = some c := by
  unfold FnLift.import at imported
  simp only [ssa.lift.uval, bind_ok, lift] at imported
  obtain ⟨inside, eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ imported
  rw [List.getElem?_eq_getElem inside, eq]

/-- A `Vec` index fits `usize`: casting it is the identity. -/
theorem cast_index {α : Type} {v : alloc.vec.Vec α} {i : U64} (inside : i.val < v.val.length) :
    (UScalar.cast .Usize i).val = i.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := v.property
  have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
    simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
    exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  omega

open BeamcProofs.Sim.BeamToSsa.LiftVisibleExports (Shadowed ApplyName OtpBifTable) in
/-- The linked target takes a name the program does not export from the imports' table. -/
theorem lifted_exports_of_none {core : ssa.SsaProgram} {external : Exports} {lifted : LiftSsaExt.Program}
    (projected : LiftSsaExt.program core external funIndex = some lifted) {m n a : Nat}
    (none : (CoreToFullSsa.programLink (funIndex := none) core).exportId m n a = none) :
    lifted.tables.exports m n a = external m n a := by
  unfold LiftSsaExt.program at projected
  split at projected
  · rename_i old existing
    cases projected
    unfold CoreToFullSsa.program at existing
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at existing
    obtain ⟨_, _, existing⟩ := existing
    cases existing
    simp [LiftSsaExt.Program.tables, BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink_exportId_table, none]
  · unfold extendedProgram at projected
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
    obtain ⟨_, _, projected⟩ := projected
    cases projected
    simp [LiftSsaExt.Program.tables, BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink_exportId_table, none]

theorem mem_of_lookup {β : Type} : ∀ {l : List (Nat × β)} {a : Nat} {b : β},
    l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (k, v) :: t, a, b, h => by
    simp only [List.lookup] at h
    cases e : a == k
    · rw [e] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)
    · rw [e] at h
      obtain rfl := Option.some.inj h
      obtain rfl := beq_iff_eq.mp e
      exact List.mem_cons_self ..

open BeamcProofs.Top.LiftHopGeneric in
set_option maxHeartbeats 800000 in
/-- **The source program names a registered builtin `.builtin`**, whichever module defines it. -/
theorem folded_exports_builtin {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) {m n a : Nat}
    (builtin : real.link.builtin m n a = true) : real.folded.tables.exports m n a = .builtin := by
  change real.raw.tables.exports m n a = _
  have projects := real.projects
  unfold LiftSourceNames.projectModules at projects
  obtain ⟨entries, assembled, projects⟩ := Option.bind_eq_some_iff.mp projects
  split at projects
  · rename_i nodup
    rw [← (Prod.mk.inj (Option.some.inj projects)).1]
    simp only [LiftGuard.SourceProgram.tables]
    rcases found : entries.lookup m with _ | ⟨p, names⟩
    · simp [builtin]
    · simp only
      have member : (m, (p, names)) ∈ entries := mem_of_lookup found
      have collected := List.mapM_eq_some_iff_forall₂.mp assembled
      obtain ⟨index, -, prepared⟩ : ∃ index ∈ List.range real.plan.prog.modules.val.length,
          LiftSourceNames.preparedModule real.link real.plan
            (moduleLiterals real.link real.beam.modules.val) index = some (m, (p, names)) := by
        clear assembled projects found nodup
        generalize List.range real.plan.prog.modules.val.length = indexes at collected ⊢
        induction collected with
        | nil => simp at member
        | cons head tail ih =>
          rcases List.mem_cons.mp member with rfl | later
          · exact ⟨_, List.mem_cons_self .., head⟩
          · obtain ⟨index, mem, h⟩ := ih later
            exact ⟨index, List.mem_cons_of_mem _ mem, h⟩
      unfold LiftSourceNames.preparedModule at prepared
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at prepared
      obtain ⟨mod, _, mc, _, atom, _, prepared⟩ := prepared
      split at prepared
      · cases prepared
      obtain ⟨source, sourceRun, prepared⟩ := Option.bind_eq_some_iff.mp prepared
      split at prepared
      · have e := Option.some.inj prepared
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, -⟩ := e
        split
        · simp [builtin]
        · exact LiftGuard.projectSource_exports_builtin sourceRun builtin
      · cases prepared
  · cases projects

open BeamcProofs.Sim.BeamToSsa.LiftVisibleExports (Shadowed ApplyName OtpBifTable visible_exports_filter
  exportId_none_of_shadowed) in
open BeamcProofs.Top.LiftHopGeneric in
set_option maxHeartbeats 800000 in
/-- **`IMPORT-RESOLVES-F0`.** A placed `call_ext_only` of the narrow build resolves to `Callee::Bif`
for the names its import entry has, and both export tables take them as a builtin. -/
theorem importResolvesF0 : ImportResolvesF0 := by
  intro World runtime core _inst real lifted folded s t site ins n i m f stop setting _allowed narrow found
    opcode operands stopAt within imports byte
  have opcode16 : ins.opcode = 78#u16 := UScalar.eq_of_val_eq (by simpa using opcode)
  -- the lifter: a builtin import, the row closed with its `TailCallBif`, or a direct import
  have placedImport := placed_import site site.lifted.rows found opcode16 operands stopAt within
  -- the placement's module and context in the prepared plan
  obtain ⟨plan, info, prepared, _, atModule, atCtx, -⟩ := site.lifted.origin real.source setting.prog
  change ssa.program.lift_prepare real.beam = _ at prepared
  change real.beam.modules.val[info.module.val]? = _ at atModule
  have samePlan : plan = real.plan := by
    rw [real.prepares] at prepared
    have e := Result.ok_injective prepared
    injection e with e
    exact e.symm
  subst samePlan
  have kInside : info.module.val < real.beam.modules.val.length :=
    (List.getElem?_eq_some_iff.mp atModule).1
  obtain ⟨keys, deferred, before, resolvedAll⟩ := prepared_imports real.prepares
  obtain ⟨mod, mc0, changed, modAt, _, changedAt, resolved, sameMap⟩ :=
    resolvedAll info.module.val kInside
  rw [atModule] at modAt
  obtain rfl := Option.some.inj modAt
  rw [atCtx] at changedAt
  obtain rfl := Option.some.inj changedAt
  -- the source context's import entry `i`
  obtain ⟨index, _, context⟩ := site.contextOrigin real.source setting.prog
  have ctxModule : site.context.module = site.lifted.input.m := moduleContext_module context
  have ctxLink : site.context.link = real.link := by
    unfold Frontend.moduleContext at context
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at context
    obtain ⟨_, _, h⟩ := context
    rw [← h]
    rfl
  change (site.context.module.imports.val[i.val]?).bind (fun e =>
    (Frontend.atomId site.context.link site.context.module e.mod_atom.val).bind fun modAtom =>
      (Frontend.atomId site.context.link site.context.module e.fun_atom.val).bind fun funAtom =>
        some (modAtom, funAtom, e.arity.val)) = some (m, f, n.val) at imports
  rw [ctxModule, ctxLink] at imports
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at imports
  obtain ⟨entry, entryAt, modAtom, modNamed, funAtom, funNamed, rfl, rfl, arityEq⟩ := imports
  -- the lifter's resolution of entry `i`
  have iInside : i.val < site.lifted.input.m.imports.val.length := (List.getElem?_eq_some_iff.mp entryAt).1
  have castEq := cast_index iInside
  rcases placedImport with ⟨ma, fa, ids, imported, readArgs, rowTerm⟩ | ⟨fid, imported⟩ | ⟨ma, fa, imported⟩
  rotate_left
  · -- a function of the program: the narrow check's first-match export of the same names
    have read := import_read imported
    rw [castEq] at read
    obtain ⟨e, mg, fg, eAt, mgAt, fgAt, selected⟩ :=
      narrow.directExported info.module.val site.lifted.input.m site.lifted.input.mc atModule atCtx i.val fid read
    rw [entryAt] at eAt
    obtain rfl := Option.some.inj eAt
    have mLinked := real.atomMap_linked real.linkNames atModule atCtx mgAt
    have fLinked := real.atomMap_linked real.linkNames atModule atCtx fgAt
    rw [modNamed] at mLinked
    rw [funNamed] at fLinked
    obtain rfl := Option.some.inj mLinked
    obtain rfl := Option.some.inj fLinked
    rw [arityEq] at selected
    obtain ⟨spc, tpc, resolves⟩ := importResolvesExport_real uniqueIds setting narrow.exportsNotBuiltin selected
    refine .inr (.inl ⟨fid, spc, tpc, imported, resolves, ?_⟩)
    -- not `erlang:apply/2,3`: a function export of the source, whose tables resolve that name
    -- BIF first (`BootEntryNarrow.source_export_not_apply`)
    obtain ⟨_, _, sourceExport, _⟩ := resolves
    rw [setting.fold] at sourceExport
    change real.raw.tables.exports _ _ _ = .function spc at sourceExport
    apply Runtime.isApply_false_of_names (setting.atoms.names.trans real.linkNames)
    rw [← real.linkNames]
    exact BootEntryNarrow.source_export_not_apply real.projects sourceExport
  · -- `apply`: the lifter's atoms are the linked names of the entry
    have read := import_read imported
    rw [castEq] at read
    obtain ⟨tu, tuVal, resolution⟩ := resolved i.val _ read
    obtain ⟨imp, impAt, modMapped, funMapped⟩ := apply_import_origin resolution
    rw [tuVal, entryAt] at impAt
    obtain rfl := Option.some.inj impAt
    rw [← sameMap] at modMapped funMapped
    have modLinked := real.atomMap_linked real.linkNames atModule atCtx modMapped
    have funLinked := real.atomMap_linked real.linkNames atModule atCtx funMapped
    rw [modNamed] at modLinked
    rw [funNamed] at funLinked
    obtain rfl := Option.some.inj modLinked
    obtain rfl := Option.some.inj funLinked
    exact .inr (.inr ⟨ma, fa, imported, rfl, rfl⟩)
  have read := import_read imported
  rw [castEq] at read
  obtain ⟨tu, tuVal, resolution⟩ := resolved i.val _ read
  obtain ⟨imp, moduleText, functionText, moduleName, functionName, impAt, modMapped, funMapped,
    modText, funText, modView, funView, isBif⟩ := bif_import_origin resolution
  rw [tuVal, entryAt] at impAt
  obtain rfl := Option.some.inj impAt
  -- the lifter's atom ids are the linked names' ids
  rw [← sameMap] at modMapped funMapped
  have modLinked := real.atomMap_linked real.linkNames atModule atCtx modMapped
  have funLinked := real.atomMap_linked real.linkNames atModule atCtx funMapped
  rw [modNamed] at modLinked
  rw [funNamed] at funLinked
  obtain rfl := Option.some.inj modLinked
  obtain rfl := Option.some.inj funLinked
  refine .inl ⟨ma, fa, imported, rfl, rfl, ?_⟩
  suffices exports : folded.tables.exports ma.val fa.val n.val = .builtin ∧
      lifted.tables.exports ma.val fa.val n.val = .builtin by
    refine ⟨exports.1, exports.2, ?_⟩
    -- not `erlang:apply/2,3`: the narrow build refuses that `TailCallBif`
    have idsWidth : ids.val.length = n.val := by
      rw [(LiftReachableFrames.collected_bindings (LiftReachableFrames.collected_args readArgs)).1,
        LiftReachableFrames.arity_cast byte]
    obtain ⟨fn, fnMem, rowMem⟩ := row_mem site
    apply Runtime.isApply_false_of_names (setting.atoms.names.trans real.linkNames)
    rintro ⟨erl, app, two⟩
    apply narrow.noApplyBif fn fnMem site.row rowMem ma fa ids rowTerm
    rw [BeamcProofs.Ssa.deref_val, idsWidth]
    exact ⟨erl, app, two⟩
  -- the names: `resolves_to_bif` accepts them, so every row with this key is shadowed
  have names : (alloc.vec.Vec.deref core.atom_table).val = real.link.names := by
    rw [BeamcProofs.Ssa.deref_val, real.linkNames]
  have modName : real.link.names[ma.val]? = some moduleText := by
    obtain ⟨text, textAt, named⟩ := Frontend.atomId_resolves modNamed
    rw [modText] at textAt
    obtain rfl := Option.some.inj textAt
    exact named
  have funName : real.link.names[fa.val]? = some functionText := by
    obtain ⟨text, textAt, named⟩ := Frontend.atomId_resolves funNamed
    rw [funText] at textAt
    obtain rfl := Option.some.inj textAt
    exact named
  have shadowed : ∀ r : LiftVisibleExports.Row, r.1.val = ma.val → r.2.1.val = fa.val →
      r.2.2.1.val = n.val → Shadowed (alloc.vec.Vec.deref core.atom_table) r := by
    intro r e1 e2 e3
    have arity : r.2.2.1 = entry.arity := UScalar.eq_of_val_eq (by rw [e3, ← arityEq])
    refine ⟨moduleText, functionText, moduleName, functionName, ?_, ?_, modView, funView, ?_⟩
    · rw [names, e1]; exact modName
    · rw [names, e2]; exact funName
    · rw [arity]; exact LiftExportShadowed.export_shadowed_mode_of_shadowed
        (LiftExportShadowed.export_shadowed_of_resolves isBif)
  -- not `erlang:apply/2,3`: the narrow build refuses that `TailCallBif`
  have idsWidth : ids.val.length = n.val := by
    rw [(LiftReachableFrames.collected_bindings (LiftReachableFrames.collected_args readArgs)).1,
      LiftReachableFrames.arity_cast byte]
  obtain ⟨fn, fnMem, rowMem⟩ := row_mem site
  have notApply : ∀ r : LiftVisibleExports.Row, r.1.val = ma.val → r.2.1.val = fa.val →
      r.2.2.1.val = n.val → ¬ ApplyName (alloc.vec.Vec.deref core.atom_table) r := by
    intro r e1 e2 e3 ⟨erl, app, two⟩
    apply narrow.noApplyBif fn fnMem site.row rowMem ma fa ids rowTerm
    refine ⟨by rw [← e1]; exact erl, by rw [← e2]; exact app, ?_⟩
    rw [idsWidth, ← e3]
    exact two
  let key : LiftVisibleExports.Row := (ma, fa, entry.arity, ma)
  have builtin : real.link.builtin ma.val fa.val n.val = true := by
    have := narrow.table key (shadowed key rfl rfl arityEq) (notApply key rfl rfl arityEq)
    simpa [key, arityEq] using this
  refine ⟨?_, ?_⟩
  · rw [setting.fold]
    exact folded_exports_builtin real builtin
  · -- the program exports no shadowed row (`visible_exports`)
    obtain ⟨plan', prepared', _, _, atoms, _, ⟨rows, _, visible⟩, _⟩ :=
      BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_tables real.lifts
    have noShadow : ∀ r ∈ core.exports.val, ¬ Shadowed (alloc.vec.Vec.deref core.atom_table) r := by
      intro r member
      have filtered := visible_exports_filter visible
      rw [filtered] at member
      have := (List.mem_filter.mp member).2
      rw [← atoms] at this
      simpa using this
    rw [lifted_exports_of_none setting.links (exportId_none_of_shadowed noShadow shadowed)]
    exact Top.linkExternal_builtin builtin

end BeamcProofs.Top.LiftF0Import
