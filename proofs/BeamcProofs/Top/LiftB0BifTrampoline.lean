import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftB0Bif
import BeamcProofs.Top.LiftB0MapSite
import BeamcProofs.Top.LiftDstNames
import BeamcProofs.Sim.BeamToSsa.LiftBifFailure

/-! # BIF calls with a fail label `{f,L}`, lift side (the trampoline route)

A `bif`/`gc_bif` with a nonzero fail label whose call the type analysis does not prove total lifts
its failure exit to the label's trampoline (`fail_edge` → `FnLift.trampoline`) and emits
`CallBif dst m f args (some trampoline)`. The extended projection lowers that row to the BIF call
with an ordinary failure exit (`LiftBifFailure.instr_callBif_failure`), the same primitive the
source runs (`Prim.callBif`). The site is one local step:

* the BIF returns: `LocalStepSite.fallibleValues` (the value is written, the next bytecode sits on
  the next row position, `prim_write_successor`);
* the BIF raises: `LocalStepSite.fallibleJump`. The row fails to its trampoline, which lands on the
  label's block (`trampoline_landing`, C2 #1543).
-/

namespace BeamcProofs.Top.LiftB0BifTrampoline

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open scoped BeamcProofs.Sim.BeamToSsa.LiftSelectEdges
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftB0Bif

open private named_bif_operands select_bif_arithmetic emit_bif_result from BeamcProofs.Sim.BeamToSsa.LiftLiteral
open private caughtPayload from BeamcProofs.Sim.BeamToSsa.LiftMixed

variable {World : Type}

/-! ### The edge `effect_of` lists for a BIF -/

/-- A loop that steps only by `use_arg` keeps the effect's edges. -/
theorem use_loop_edges {body : BeamcCore.Lift.ssa.lift.Eff × Usize →
      Result (ControlFlow (BeamcCore.Lift.ssa.lift.Eff × Usize) BeamcCore.Lift.ssa.lift.Eff)}
    {e e' : BeamcCore.Lift.ssa.lift.Eff} {k : Usize}
    (hcont : ∀ x x', body x = ok (.cont x') → x'.1.edges = x.1.edges)
    (hdone : ∀ x y, body x = ok (.done y) → y.edges = x.1.edges)
    (run : loop body (e, k) = ok e') : e'.edges = e.edges :=
  BeamcProofs.Opt.Escape.loop_success body (fun x => x.1.edges = e.edges) (fun y => y.edges = e.edges)
    (fun x x' held step => (hcont x x' step).trans held) (fun x y held step => (hdone x y step).trans held)
    _ _ rfl run

/-- The body shared by the six BIF operand loops of `effect_of`: one `use_arg` per operand. -/
def useBody (self : FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : BeamcCore.Lift.ssa.lift.Eff) (k : Usize) :
    Result (ControlFlow (BeamcCore.Lift.ssa.lift.Eff × Usize) BeamcCore.Lift.ssa.lift.Eff) := do
  let i ← k + 1#usize
  if i < alloc.vec.Vec.len a then
    let ba ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) a k
    let e1 ← FnLift.use_arg self e ba
    ok (.cont (e1, i))
  else ok (.done e)

theorem useBody_cont {self : FnLift} {a : alloc.vec.Vec beam.BeamArg} {cur next : BeamcCore.Lift.ssa.lift.Eff}
    {kc kn : Usize} (step : useBody self a cur kc = ok (.cont (next, kn))) : next.edges = cur.edges := by
  unfold useBody at step
  obtain ⟨i, _, step⟩ := (bind_eq_ok _ _ _).mp step
  split at step
  · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨e1, used, step⟩ := (bind_eq_ok _ _ _).mp step
    have h := Result.ok_injective step
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact LiftB0MapSite.use_arg_edges used
  · cases Result.ok_injective step

theorem useBody_done {self : FnLift} {a : alloc.vec.Vec beam.BeamArg} {cur y : BeamcCore.Lift.ssa.lift.Eff}
    {kc : Usize} (step : useBody self a cur kc = ok (.done y)) : y.edges = cur.edges := by
  unfold useBody at step
  obtain ⟨i, _, step⟩ := (bind_eq_ok _ _ _).mp step
  split at step
  · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    cases Result.ok_injective step
  · have h := Result.ok_injective step
    simp only [ControlFlow.done.injEq] at h
    rw [h]

/-- The step of the six BIF operand loops of `effect_of`. -/
scoped macro "bif_use_loop" : tactic => `(tactic| (
  refine use_loop_edges ?_ ?_ (by assumption)
  · rintro ⟨cur, kc⟩ ⟨next, kn⟩ step
    exact useBody_cont step
  · rintro ⟨cur, kc⟩ y step
    exact useBody_done step))

theorem bif_loops_edges {self : FnLift} {a : alloc.vec.Vec beam.BeamArg} {e e' : BeamcCore.Lift.ssa.lift.Eff}
    {k : Usize}
    (run : FnLift.effect_of_loop0 self a e k = ok e' ∨ FnLift.effect_of_loop1 self a e k = ok e' ∨
      FnLift.effect_of_loop2 self a e k = ok e' ∨ FnLift.effect_of_loop3 self a e k = ok e' ∨
      FnLift.effect_of_loop4 self a e k = ok e' ∨ FnLift.effect_of_loop5 self a e k = ok e') :
    e'.edges = e.edges := by
  rcases run with run | run | run | run | run | run
  · unfold FnLift.effect_of_loop0 at run; bif_use_loop
  · unfold FnLift.effect_of_loop1 at run; bif_use_loop
  · unfold FnLift.effect_of_loop2 at run; bif_use_loop
  · unfold FnLift.effect_of_loop3 at run; bif_use_loop
  · unfold FnLift.effect_of_loop4 at run; bif_use_loop
  · unfold FnLift.effect_of_loop5 at run; bif_use_loop

/-- `fail_arg` on a nonzero label lists it. -/
theorem fail_arg_label {self : FnLift} {e e' : BeamcCore.Lift.ssa.lift.Eff} {label : U32}
    (nonzero : label ≠ 0#u32) (run : FnLift.fail_arg self e (.Label label) = ok e') : label ∈ e'.edges.val := by
  unfold FnLift.fail_arg at run
  dsimp only at run
  split at run
  · exact absurd rfl nonzero
  · obtain ⟨v, push, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    change label ∈ v.val
    rw [BeamcProofs.Ssa.push_ok _ _ _ push]
    exact List.mem_append_right _ (List.mem_singleton_self _)

/-- The `effect_of` of a named BIF call lists its nonzero fail label. -/
theorem bif_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (isBif : LiftLiteral.NamedBifOpcode ins.opcode)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of s input j = ok (.Ok e0))
    {label : U32} (failArg : ins.args.val[0]? = some (.Label label)) (nonzero : label ≠ 0#u32) :
    label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases isBif with h | h | h | h | h | h <;> rw [h] at run <;> reduce_at run <;>
  · obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e1, failed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e2, looped, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e3, defined, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    have same : a0 = .Label label := by
      obtain ⟨inside, a0Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a0At
      have hh : ins.args.val[(0#usize).val]? = some a0 := by rw [List.getElem?_eq_getElem inside, a0Val]
      change ins.args.val[0]? = some a0 at hh
      rw [hh] at failArg
      exact Option.some.inj failArg
    subst same
    have loopEdges := bif_loops_edges (by
      first
      | exact Or.inl looped
      | exact Or.inr (Or.inl looped)
      | exact Or.inr (Or.inr (Or.inl looped))
      | exact Or.inr (Or.inr (Or.inr (Or.inl looped)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl looped))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr looped)))))
    rw [LiftB0MapSite.def_arg_edges defined, loopEdges]
    have listed := fail_arg_label nonzero failed
    exact listed

/-! ### The failure edge -/

/-- `fail_edge` on a nonzero label is the label's trampoline. -/
theorem fail_edge_label {st post : FnLift} {input : LiftInput} {index : Usize} {label : U32}
    {edge : Option ssa.BlockId} (nonzero : label ≠ 0#u32)
    (run : FnLift.fail_edge st input (.Label label) index = ok (.Ok edge, post)) :
    ∃ fb, edge = some fb ∧ FnLift.trampoline st input label index = ok (.Ok fb, post) := by
  unfold FnLift.fail_edge at run
  dsimp only at run
  split at run
  · exact absurd rfl nonzero
  · obtain ⟨⟨r, self1⟩, tramp, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok fb =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at run
      obtain ⟨rfl, rfl⟩ := run
      exact ⟨fb, rfl, tramp⟩

/-! ### The target row -/

/-- Compaction renumbers the `CallBif` failure edge and nothing else. -/
theorem set_instr_edge_callBif {d : ssa.ValId} {m n : U32} {args : alloc.vec.Vec ssa.ValId} {old : ssa.BlockId}
    {ids : Slice U32} {updated : ssa.SsaInstr} {new : U32}
    (step : ssa.verify.set_instr_edge (.CallBif d m n args (some old)) ids = ok updated)
    (newAt : ids.val[old.val]? = some new) :
    updated = .CallBif d m n args (some new) := by
  simp only [ssa.verify.set_instr_edge, lift, bind_ok] at step
  obtain ⟨found, indexed, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
  obtain ⟨hi, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ indexed
  obtain rfl := (Result.ok_injective step).symm
  have at' : ids.val[(UScalar.cast .Usize old).val]? = some new := by
    rw [BeamcProofs.Ssa.cast_usize]; exact newAt
  rw [List.getElem?_eq_getElem hi] at at'
  rw [Option.some.inj at']

/-- **A `CallBif` with an ordinary fail target lowers to the reference BIF primitive** whose failure
continuation is the target block's PC (the reference projection has no lowering for it). -/
theorem lower_call_bif_failure {target : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {d : ssa.ValId} {m n : U32} {args : alloc.vec.Vec ssa.ValId} {new : U32} {block : ssa.SsaBlock}
    {body : LiftSsaExt.Block}
    (found : f.blocks.val[new.val]? = some block) (empty : block.params.val = [])
    (plain : LiftSsaExt.exceptionTarget f base new = none)
    (lowered : target.lowerInstr names f base entry (.CallBif d m n args (some new)) link = some body) :
    body = .reference (.prim ⟨.callBif m.val n.val, args.val.map (CoreToFullSsa.operand entry),
      [CoreToFullSsa.slot entry d], some (CoreToFullSsa.blockPc f base new.val)⟩) := by
  cases target with
  | reference old => simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr] at lowered
  | extended tables code =>
    simp only [LiftSsaExt.Program.lowerInstr,
      LiftBifFailure.instr_callBif_failure plain found empty] at lowered
    exact (Option.some.inj lowered).symm

/-- The fail argument `named_bif_operands` splits off is the first operand. -/
theorem named_bif_failure {gc : Bool} {args : Slice beam.BeamArg} {failure bifArg dst : beam.BeamArg}
    {values : Slice beam.BeamArg} (run : named_bif_operands gc args = ok (failure, bifArg, values, dst)) :
    args.val[0]? = some failure := by
  unfold named_bif_operands at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl : a0 = failure := congrArg (fun x => x.1) (Result.ok_injective run)
  obtain ⟨inside, a0Val⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ a0At
  have h : args.val[(0#usize).val]? = some a0 := by rw [List.getElem?_eq_getElem inside, a0Val]
  exact h

/-! ### The site -/

/-- **A `bif`/`gc_bif` with a nonzero fail label `{f,L}` whose call is not proved total, at a frame
placement.** The source reads the operands and calls the BIF, writing the result or jumping to `L`;
the target runs the operand prefix and the BIF primitive with its trampoline as the failure exit:
`fallibleValues` when the BIF returns, `fallibleJump` (then the trampoline's landing on `L`'s block)
when it raises. The source instruction may be any primitive `sop` that runs as that call does (`runs`): the
decoder reads `erlang:'+'/2` as `.add`. -/
theorem bif_trampoline_site (argsRead : EdgeArgsRead)
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : LiftLiteral.NamedBifOpcode ins.opcode)
    {destLabel : U32} {bifArg : beam.BeamArg} {operandArgs : Slice beam.BeamArg} {dst : LiftFrame.Register}
    {dstArg : beam.BeamArg} (dstNames : LiftDstNames.Names dstArg dst)
    (split : named_bif_operands (ins.opcode = 124#u16 || ins.opcode = 125#u16 || ins.opcode = 152#u16)
      (alloc.vec.Vec.deref ins.args) = ok (.Label destLabel, bifArg, operandArgs, dstArg))
    (nonzero : destLabel ≠ 0#u32)
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (inRange : ∀ a ∈ operandArgs.val, LiftReadPrefix.ArgInRange site.state a)
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    {sop : Prim} {m f pc : Nat} {srcs : List FullBeam.Src} {values : List FullVal}
    (fetched : source.fetch s.frame.point = some (.reference (.exec sop srcs [dst.beamSlot] (some pc))))
    (failPc : site.context.pc destLabel.val = some pc)
    (sources : ∀ (i : Nat) (arg : beam.BeamArg), operandArgs.val[i]? = some arg →
      ∃ src x, site.context.src arg = some src ∧ src.read s.frame.regs = some x ∧ values[i]? = some x)
    (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (runs : sop.eval runtime s.currentModule s.process values =
      (Prim.callBif m f).eval runtime s.currentModule s.process values)
    (width : values.length = operandArgs.val.length)
    (mfa : ∀ mg fg, FnLift.bif_mfa site.state site.lifted.input bifArg site.bytecode = ok (.Ok (mg, fg)) →
      mg.val = m ∧ fg.val = f)
    (partialCall : ∀ e, FnLift.eff site.state site.bytecode = ok e → e.bif_total = false)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (notTry : LabelNotTry site destLabel) -- `LABEL-NOT-TRY`: `site_label_not_try`
    (process : { s.process with reds := 0 } = { t.process with reds := 0 }) :
    LocalStepSite runtime source program s t site := by
  have projected := setting.links
  have fits := site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  -- the dispatch
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  obtain ⟨skipZero, failure', bifArg', operandArgs', dst', split', lifted⟩ := bif_dispatch found opcode dispatch
  rw [split] at split'
  obtain ⟨rfl, rfl, rfl, rfl⟩ : .Label destLabel = failure' ∧ bifArg = bifArg' ∧ operandArgs = operandArgs' ∧
      dstArg = dst' := by
    have := Result.ok_injective split'
    simp only [Prod.mk.injEq] at this
    exact this
  obtain ⟨mg, fg, vals, ready, edged, edge, mfaRun, readRun, choice, emitRun⟩ := lift_bif_parts lifted
  obtain ⟨mEq, fEq⟩ := mfa mg fg mfaRun
  subst mEq fEq
  have readRun0 := readRun
  -- the reads keep the analysis tables
  have tablesRead := LiftEmissionEffects.Worker.read_list _ _ _ _ _ readRun0
  have effSame : FnLift.eff ready site.bytecode = FnLift.eff site.state site.bytecode := by
    have start : ready.fi.start = site.state.fi.start := congrArg (fun x => x.1) tablesRead
    have effs : ready.effs = site.state.effs := congrArg (fun x => x.2.1) tablesRead
    unfold FnLift.eff
    rw [start, effs]
  -- the failure edge is the label's trampoline
  obtain ⟨fb, rfl, trampRun⟩ : ∃ fb, edge = some fb ∧
      FnLift.trampoline ready site.lifted.input destLabel site.bytecode = ok (.Ok fb, edged) := by
    rcases choice with ⟨e, effRun, total, _, _⟩ | ⟨e, effRun, _, failRun⟩
    · rw [effSame] at effRun
      rw [partialCall e effRun] at total
      cases total
    · exact fail_edge_label nonzero failRun
  obtain ⟨d, allocated, emitted, allocate, emitRun', writeRun⟩ :=
    emit_bif_parts emitRun (fun _ _ _ run => select_with_edge run)
  -- the operand reads
  unfold FnLift.read_list at readRun
  have readMono := LiftReadPrefix.read_list_loop_mono site.state _ _ _ _ _ operandArgs site.bytecode _ _
    site.active readRun
  obtain ⟨rowF, rowAtF, grownF⟩ := readMono.row _ site.prefixAt
  have readyActive : ready.cur = some site.current := readMono.fields.2.2.1.trans site.active
  obtain ⟨regsR, layR, curR, bendR, hstackR, litBaseR⟩ := readMono.fields
  -- the trampoline appends one row
  -- the row and value counts grow through the dispatch, which ends within `u32`
  have wide : LiftEmissionGrowth.Names (2 ^ 32) (LiftEmissionGrowth.count site.state) site.state.regs.val := by
    intro _ v _
    have : v.val < 2 ^ 32 := by scalar_tac
    omega
  have held : LiftEmissionGrowth.Keeps (2 ^ 32) site.state site.state :=
    ⟨rfl, le_refl _, .refl _, ⟨wide, rfl⟩, rfl, rfl, LiftEmissionGrowth.frozen_refl _, List.prefix_rfl,
      List.prefix_rfl⟩
  have readPost := LiftEmissionGrowth.Worker.read_list _ _ _ _ held _ readRun0
  have trampPost := LiftEmissionGrowth.Worker.trampoline _ _ _ _ readPost.1 _ trampRun
  have allocPost := LiftEmissionGrowth.Worker.new_val _ _ trampPost.1 _ allocate
  have emitPost := LiftEmissionGrowth.Worker.emit _ _ allocPost.2.1 _ emitRun'
  have writePost := LiftEmissionGrowth.Worker.write _ _ _ _ _ emitPost.1
    (show d.val < max (2 ^ 32) _ by have : d.val < 2 ^ 32 := by scalar_tac
                                    omega) _ writeRun
  have readyRows : ready.blocks.val.length < 2 ^ 32 := by
    have grow := LiftMixed.trampoline_rows_grow trampRun
    have r1 := allocPost.2.2.2
    have r2 := emitPost.2.2
    have r3 := writePost.2.2
    simp only [LiftEmissionGrowth.rows] at r1 r2 r3
    omega
  obtain ⟨dest, id, edgeArgs, namedPre, numberedPre, present, edgePre, failVal, edgedShape, trow, edgedRows,
    trowParams, trowInstrs, trowTerm⟩ := LiftMixed.trampoline_shape trampRun readyRows
  -- the value, the row and the write
  have allocFields : allocated = { edged with val_types := allocated.val_types } :=
    LiftRegisters.value_allocation_shape allocate
  have edgedFields : edged = { ready with blocks := edged.blocks } := edgedShape
  obtain ⟨emitShape, emitRow⟩ := LiftLiteral.emit_fields emitRun'
  have allocCur : allocated.cur = some site.current := by
    rw [allocFields]; change edged.cur = _; rw [edgedFields]; exact readyActive
  rw [allocCur] at emitRow
  obtain ⟨rowA, instrsN, rowAAt, emittedBlocks, instrsEq⟩ := emitRow
  have currentInside : site.current.val < ready.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAtF).1
  have rowAEq : rowA = rowF := by
    have blocksEq : allocated.blocks.val = ready.blocks.val ++ [trow] := by
      rw [allocFields]; exact edgedRows
    rw [blocksEq, List.getElem?_append_left currentInside, rowAtF] at rowAAt
    exact (Option.some.inj rowAAt).symm
  subst rowA
  have emittedLay : emitted.lay = site.state.lay := by
    rw [emitShape, allocFields]; change edged.lay = _; rw [edgedFields]; exact layR
  have emittedRegs : emitted.regs = site.state.regs := by
    rw [emitShape, allocFields]; change edged.regs = _; rw [edgedFields]; exact regsR
  have dstRangeE : dst.inRange emitted := by
    cases dst <;> simpa only [LiftFrame.Register.inRange, emittedLay] using dstRange
  have sizedE : LiftFrame.RegistersSized emitted := by
    have w := site.registerWidth
    unfold LiftFrame.RegistersSized at w ⊢
    rw [emittedRegs, emittedLay]; exact w
  rw [dstNames.write] at writeRun
  obtain ⟨writeShape, writeRegs⟩ := LiftF0Sites.write_register dstRangeE sizedE writeRun
  have afterTypes : after.val_types = allocated.val_types := by rw [writeShape, emitShape]
  have edgedTypes : edged.val_types = ready.val_types := by rw [edgedFields]
  have readyBelow : edged.val_types.val.length < 2 ^ 32 := by
    have c2 := emitPost.2.1
    have c3 := writePost.2.1
    have c1 := allocPost.2.2.1
    simp only [LiftEmissionGrowth.count] at c1 c2 c3
    omega
  obtain ⟨_, allocTypes, dVal⟩ := LiftReadPrefix.new_val_shape allocate readyBelow
  rw [edgedTypes] at allocTypes dVal
  -- the row the dispatch leaves
  let nextRow : ssa.SsaBlock := { rowF with instrs := instrsN }
  have nextAt : after.blocks.val[site.current.val]? = some nextRow := by
    have inside : site.current.val < allocated.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAAt).1
    rw [writeShape]
    change emitted.blocks.val[site.current.val]? = _
    rw [emittedBlocks, List.getElem?_set_self inside]
  have afterActive : after.cur = some site.current := by
    rw [writeShape]; change emitted.cur = _; rw [emitShape]; exact allocCur
  have instrsVal : instrsN.val = rowF.instrs.val ++ [.CallBif d mg fg vals (some fb)] := instrsEq
  -- the row in the retained function
  obtain ⟨next, nextIdx, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨final, atFinal, _, finalBody⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have laterF : rowF.instrs.val <+: site.original.instrs.val :=
    (show rowF.instrs.val <+: nextRow.instrs.val by
      change rowF.instrs.val <+: instrsN.val
      rw [instrsVal]; exact List.prefix_append _ _).trans finalBody
  have typesF : ready.val_types.val <+: site.fn.val_types.val := by
    have : ready.val_types.val <+: after.val_types.val := by
      rw [afterTypes, allocTypes]; exact List.prefix_append _ _
    exact this.trans typesKept
  have litsF : ready.new_lits.val <+: site.lifted.emitted.new_lits.val := by
    have : after.new_lits = ready.new_lits := by
      rw [writeShape, emitShape, allocFields]; change edged.new_lits = _; rw [edgedFields]
    rw [← this]; exact litsKept
  -- the operand prefix
  dsimp only at readRun
  obtain ⟨readyT, setup, doneT, targetRead, readKeptT⟩ :=
    LiftReadPrefix.read_list_loop_prefix site projected unique fits operandArgs sources width inRange linked
      rowAtF laterF typesF litsF _ site.state site.prefixRow t
      (alloc.vec.Vec.with_capacity ssa.ValId (Slice.len operandArgs)) 0#usize rfl (by simp)
      (LiftReadPrefix.ReadDone.start site) (by simp [alloc.vec.Vec.with_capacity])
      (by simp [alloc.vec.Vec.with_capacity]) readRun
  -- the frame fields the reads keep, for the trampoline
  have labelsRead := LiftBoundsFields.Worker.read_list _ _ _ _ _ readRun0
  have preLabels : ready.label_block = site.state.label_block := congrArg (fun x => x.2.2.1) labelsRead
  have preParams : ready.param_regs = site.state.param_regs := congrArg (fun x => x.2.2.2.2.1) tablesRead
  have preNumbers : ready.ssa_of = site.state.ssa_of := congrArg (fun x => x.2.2.2.2.2.1) tablesRead
  have preRows : site.state.blocks.val.length ≤ ready.blocks.val.length :=
    readPost.2.2
  -- the trampoline and the label it lands on
  have siteOther : LiftEffectFields.handlerOpcode ins.opcode = false := by
    rcases opcode with h | h | h | h | h | h <;> rw [h] <;> decide
  have member := placement_module_mem setting site
  have widthB := site.bstart_width (codeFits _ member)
  obtain ⟨st0, entered⟩ := placementEntered core site
  have listedFinal : ∀ e' : BeamcCore.Lift.ssa.lift.Eff,
      FnLift.eff site.state site.bytecode = ok e' → destLabel ∈ e'.edges.val := by
    obtain ⟨fin, layout, _, _, same, rows, _⟩ :=
      LiftEdgeProduction.site_analysis site widthB entered stopAt (show site.bytecode.val ≤ stop.val by
        have : site.bytecode.val < stop.val := within
        omega)
    have effFin : FnLift.eff fin site.bytecode = FnLift.eff site.state site.bytecode := by
      have start : site.state.fi.start = fin.fi.start := congrArg (fun x => x.1) same
      have effs : site.state.effs = fin.effs := congrArg (fun x => x.2.1) same
      unfold FnLift.eff
      rw [start, effs]
    intro e' read'
    obtain ⟨e0, run0, _, _, _, _, kept, _, _⟩ := rows site.bytecode e' (effFin.trans read')
    rw [kept (partialCall e' read')]
    have failAt := named_bif_failure split
    simp only [BeamcProofs.Ssa.deref_val] at failAt
    exact bif_edges found opcode run0 failAt nonzero
  have failNe : site.current.val ≠ fb.val := by omega
  have postAfter : edged.blocks.val.length ≤ after.blocks.val.length := by
    rw [writeShape]; change edged.blocks.val.length ≤ emitted.blocks.val.length
    rw [emittedBlocks, List.length_set, allocFields]
  have closedRow : after.blocks.val[fb.val]? = edged.blocks.val[fb.val]? := by
    rw [writeShape]; change emitted.blocks.val[fb.val]? = _
    rw [emittedBlocks, List.getElem?_set_ne failNe, allocFields]
  have away : after.cur ≠ some fb := by
    rw [afterActive]
    intro same
    exact failNe (congrArg UScalar.val (Option.some.inj same))
  have callAt : site.original.instrs.val[rowF.instrs.val.length]? = some (.CallBif d mg fg vals (some fb)) := by
    obtain ⟨suffix, complete⟩ := finalBody
    rw [← complete]
    change (instrsN.val ++ suffix)[rowF.instrs.val.length]? = _
    rw [instrsVal]
    simp
  have edgeOf : ssa.verify.instr_edge (.CallBif d mg fg vals (some fb)) = ok (some fb) := rfl
  have failEdge := site.instr_edge_successor callAt edgeOf
  have readKept : ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
      readyT.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
        t.frame.regs (CoreToFullSsa.slot site.entry.params.val a) := readKeptT
  obtain ⟨pc', dense, landing, count, pcAt, rankDense, ⟨trowE, trowAt, _⟩, reachedT, ⟨rowD, rowDAt, rowDParams⟩,
    plainOf, landingPath, pending⟩ := trampoline_landing argsRead setting codeFits site stopAt within
      found siteOther listedFinal regsR preParams preNumbers preLabels preRows trampRun dispatch postAfter
      closedRow away failEdge readyT.frame.regs readKept
  obtain rfl := Option.some.inj (pcAt.symm.trans failPc)
  -- the BIF row at the read point
  have grown := doneT.grows.length_le
  obtain ⟨ids, updated, new, body, step, newAt, newRank, lowered, atCode⟩ :=
    site.fetch_edge_instruction projected (LiftSsaExt.module_function_at_of_callee unique site.linked) fits
      (i := rowF.instrs.val.length - site.prefixRow.instrs.val.length)
      (by rw [Nat.add_sub_cancel' grown]; exact callAt) trowAt reachedT
  have updatedEq := set_instr_edge_callBif step (new := new) (by simpa using newAt)
  subst updatedEq
  have newDense : new = dense := UScalar.eq_of_val_eq (by rw [newRank, rankDense])
  subst newDense
  rw [lower_call_bif_failure rowDAt rowDParams (plainOf notTry) lowered] at atCode
  have readyAt : program.fetch readyT.frame.point = some (.reference (.prim ⟨.callBif mg.val fg.val,
      vals.val.map (CoreToFullSsa.operand site.entry.params.val), [CoreToFullSsa.slot site.entry.params.val d],
      some (CoreToFullSsa.blockPc site.fn site.base new.val)⟩)) := by
    rw [doneT.point]; exact atCode
  have sameModule : s.currentModule = readyT.currentModule := by
    show s.frame.point.modAtom = readyT.frame.point.modAtom
    rw [doneT.point, site.sourceMod, site.functionMod, site.targetPc]
  have processReady : { s.process with reds := 0 } = { readyT.process with reds := 0 } := by
    rw [process, setup.process]
  have sameWorld : readyT.process.world = s.process.world := (congrArg Process.world processReady).symm
  -- the BIF's outcome
  rcases invoked : runtime.bifStep s.process.world s.currentModule mg.val fg.val values with
    ⟨outcome, world, bifTrace⟩
  have sourceCall := Runtime.callBif_of_bifStep (process := s.process) invoked
  have targetCall : runtime.callBif readyT.process readyT.currentModule mg.val fg.val values =
      (outcome, { readyT.process with world }, bifTrace) := by
    apply Runtime.callBif_of_bifStep
    rw [sameWorld, ← sameModule]; exact invoked
  have processesAgree : { { s.process with world } with reds := 0 } = { { readyT.process with world } with reds := 0 } := by
    have h := congrArg (fun p : Process World => { p with world := world }) processReady
    simpa using h
  cases outcome with
  | returned value =>
    have sourceEval : sop.eval runtime s.currentModule s.process values =
        .values [value] { s.process with world } bifTrace := by
      rw [runs]; simp only [Prim.eval, sourceCall]
    have targetEval : (LiftSsaExt.Primitive.reference (.callBif mg.val fg.val)).eval runtime readyT.currentModule
        readyT.process values = .values [value] { readyT.process with world } bifTrace := by
      simp only [LiftSsaExt.Primitive.eval, Prim.eval, targetCall]
    have handlersReady : FrameHandlersAgree site.context site.state s.frame readyT.frame :=
      LiftB0MapSite.handlers_of_same site.handlers doneT.handlersTarget.1 doneT.handlersTarget.2
    have layoutA : after.lay = site.state.lay := by rw [writeShape]; exact emittedLay
    have liftSame : dst.liftSlot emitted = dst.liftSlot site.state := by
      cases dst <;> simp only [LiftFrame.Register.liftSlot, emittedLay]
    have writtenRegs : after.regs.val = ready.regs.val.set (dst.liftSlot site.state) (some d) := by
      rw [writeRegs, emittedRegs, liftSame, regsR]
    have stackA : after.hstack = site.state.hstack := by
      rw [writeShape]; change emitted.hstack = _
      rw [emitShape, allocFields]; change edged.hstack = _; rw [edgedFields]; exact hstackR
    have targetPcA : readyT.advance.frame.point =
        { t.frame.point with pc := t.frame.point.pc + (nextRow.instrs.val.length - site.prefixRow.instrs.val.length) } := by
      have lenN : nextRow.instrs.val.length = rowF.instrs.val.length + 1 := by
        change instrsN.val.length = _; rw [instrsVal]; simp
      show { readyT.frame.point with pc := readyT.frame.point.pc + 1 } = _
      rw [doneT.point, lenN]
      simp only
      congr 1
      omega
    have resume := LiftPrimDispatchSites.FramePlacement.prim_write_successor (value := value) site doneT stopAt
      within dispatch nextIdx afterActive nextAt (by rw [nextIdx, skipZero]; exact nextPc) targetPcA dstRange
      aliasFree layoutA writtenRegs stackA (by rw [dVal]) handlersReady
    have bound : FullSsa.bindResults readyT.frame.regs [CoreToFullSsa.slot site.entry.params.val d] [value] =
        some (readyT.frame.regs.write (CoreToFullSsa.slot site.entry.params.val d) value) := by
      simp [FullSsa.bindResults]
    exact .fallibleValues fetched srcsRead sourceEval rfl setup readyAt (.inl ⟨_, .reference _ _ _ _⟩) targetRead
      targetEval rfl processesAgree bound resume
  | raised exc =>
    have sourceEval : sop.eval runtime s.currentModule s.process values =
        .failed exc { s.process with world } bifTrace := by
      rw [runs]; simp only [Prim.eval, sourceCall]
    have targetEval : (LiftSsaExt.Primitive.reference (.callBif mg.val fg.val)).eval runtime readyT.currentModule
        readyT.process values = .failed exc { readyT.process with world } bifTrace := by
      simp only [LiftSsaExt.Primitive.eval, Prim.eval, targetCall]
    let failPoint : Point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base new.val⟩
    have frameEq : (readyT.atPc (CoreToFullSsa.blockPc site.fn site.base new.val)).frame =
        { t.frame with point := failPoint, regs := readyT.frame.regs } := by
      have modEq : readyT.frame.point.modAtom = site.fn.mod_atom.val := by rw [doneT.point, site.targetPc]
      obtain ⟨hh, hc⟩ := doneT.handlersTarget
      simp only [State.atPc]
      revert hh hc modEq
      generalize readyT.frame = rf
      intro hh hc modEq
      obtain ⟨⟨mm, q⟩, r, h, c⟩ := rf
      simp only at hh hc modEq
      subst hh hc modEq
      rfl
    exact .fallibleJump fetched srcsRead sourceEval setup readyAt (.reference _ _ _ _) targetRead targetEval rfl
      processesAgree (frameEq ▸ landingPath) (.inr pending)

end BeamcProofs.Top.LiftB0BifTrampoline
