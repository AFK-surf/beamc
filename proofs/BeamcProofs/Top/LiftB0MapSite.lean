import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftB0Map
import BeamcProofs.Top.LiftTrampolineLanding
import BeamcProofs.Sim.BeamToSsa.LiftJumpEdges

/-! # The `get_map_elements` (158) site (batch 0, L8)

A placed `get_map_elements Fail Map [K1 D1 … Kn Dn]` is one local step of the lift hop, chosen by the
outcome of the lookup (`Prim.getMapElements`, the same primitive on both sides):

* all keys found: `LocalStepSite.fallibleValues`. The target runs the silent operand prefix (the map
  and the keys), then the primitive, which binds fresh ids in order; the source writes the
  destination registers in order (`writeMany`, a repeated destination keeps its last value, as the
  lifter's register map does: `write_dsts`, `registers_bind_many`), and the next bytecode sits on
  the next row position (`prim_writes_successor`);
* a key missing (or not a map): `LocalStepSite.fallibleJump`. The primitive fails to its fail
  block, the lifter's trampoline, which lands on the label block (`trampoline_landing`).
-/

namespace BeamcProofs.Top.LiftB0MapSite

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa.LiftBranchTrace (Prefix)
open BeamcProofs.Sim.BeamToSsa.LiftFrame (RegistersAgree RegistersSized Register)
open BeamcProofs.Top.LiftReadPrefix
open BeamcProofs.Top.LiftB0Map
open scoped BeamcProofs.Sim.BeamToSsa.LiftSelectEdges

variable {World : Type}

/-! ### The edge `effect_of` lists -/

theorem use_arg_edges {self : FnLift} {e e' : BeamcCore.Lift.ssa.lift.Eff} {a : beam.BeamArg}
    (run : FnLift.use_arg self e a = ok e') : e'.edges = e.edges := by
  unfold FnLift.use_arg at run
  obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | none => cases Result.ok_injective run; rfl
  | some r =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run; rfl

theorem def_arg_edges {self : FnLift} {e e' : BeamcCore.Lift.ssa.lift.Eff} {a : beam.BeamArg}
    (run : FnLift.def_arg self e a = ok e') : e'.edges = e.edges := by
  unfold FnLift.def_arg at run
  obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | none => cases Result.ok_injective run; rfl
  | some r =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run; rfl

theorem loop55_edges {self : FnLift} {e e' : BeamcCore.Lift.ssa.lift.Eff} {l : Slice beam.BeamArg}
    {k : Usize} (run : FnLift.effect_of_loop55 self e l k = ok e') : e'.edges = e.edges := by
  unfold FnLift.effect_of_loop55 at run
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => x.1.edges = e.edges) (fun y => y.edges = e.edges)
    ?_ ?_ _ _ rfl run
  · rintro ⟨cur, kc⟩ ⟨next, kn⟩ held step
    simp only [FnLift.effect_of_loop55.body] at step
    obtain ⟨i, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨e1, used, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨e2, defined, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      exact (def_arg_edges defined).trans ((use_arg_edges used).trans held)
    · cases Result.ok_injective step
  · rintro ⟨cur, kc⟩ y held step
    simp only [FnLift.effect_of_loop55.body] at step
    obtain ⟨i, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      exact held

/-- The `effect_of` of a `get_map_elements` lists its fail label. -/
theorem get_map_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (isMap : ins.opcode = 158#u16)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of s input j = ok (.Ok e0))
    {a : beam.BeamArg} {label : U32} (failArg : ins.args.val[0]? = some a)
    (labelOf : BeamcCore.Lift.ssa.lift.label_of a = ok label) : label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [isMap] at run
  reduce_at run
  obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨target, targetRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e1, used, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e2, looped, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
  have same : a = a0 := by
    obtain ⟨inside, a0Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a0At
    have h : ins.args.val[(0#usize).val]? = some a0 := by rw [List.getElem?_eq_getElem inside, a0Val]
    change ins.args.val[0]? = some a0 at h
    rw [h] at failArg
    exact (Option.some.inj failArg).symm
  subst same
  obtain rfl := Result.ok_injective (labelOf.symm.trans targetRun)
  rw [loop55_edges looped, use_arg_edges used]
  change label ∈ v.val
  rw [BeamcProofs.Ssa.push_ok _ _ _ push]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-! ### The primitive -/

theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → r.length = l.length := by
  intro l
  induction l with
  | nil => intro r h; simp at h; subst h; rfl
  | cons a rest ih =>
    intro r h
    simp only [List.mapM_cons] at h
    cases hf : f a with
    | none => simp [hf] at h
    | some b =>
      cases hr : rest.mapM f with
      | none => simp [hf, hr] at h
      | some bs =>
        simp [hf, hr] at h
        subst h
        simp [ih hr]

theorem mapM_getElem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β} {j : Nat} {a : α}, l.mapM f = some r → l[j]? = some a →
      ∃ b, r[j]? = some b ∧ f a = some b := by
  intro l
  induction l with
  | nil => intro r j a _ h; simp at h
  | cons x rest ih =>
    intro r j a h at_
    simp only [List.mapM_cons] at h
    cases hf : f x with
    | none => simp [hf] at h
    | some b =>
      cases hr : rest.mapM f with
      | none => simp [hf, hr] at h
      | some bs =>
        simp [hf, hr] at h
        subst h
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
          subst at_
          exact ⟨b, rfl, hf⟩
        | succ j =>
          simp only [List.getElem?_cons_succ] at at_ ⊢
          exact ih hr at_

private theorem valId_lt (id : ssa.ValId) : id.val < 2 ^ 32 := by scalar_tac

open private mapGetMany mapGet evalIndependent from BeamcProofs.Spec.FullPrim in
/-- **`get_map_elements` evaluates the same everywhere**: either every key is found, with one value
per key, or the lookup fails with one exception; in both cases the process is returned unchanged
and the caller is not read. -/
theorem getMap_eval (runtime : Runtime World) (x : FullVal) (keys : List FullVal) :
    (∃ vals : List FullVal, vals.length = keys.length ∧ ∀ (c : Nat) (p : Process World),
      Prim.eval runtime c p .getMapElements (x :: keys) = .values vals p) ∨
    (∃ exc : Exception, ∀ (c : Nat) (p : Process World),
      Prim.eval runtime c p .getMapElements (x :: keys) = .failed exc p) := by
  cases x
  case map entries =>
    cases h : keys.mapM (mapGet entries) with
    | some vals =>
      exact .inl ⟨vals, mapM_length h, fun c p => by simp [Prim.eval, evalIndependent, mapGetMany, h]⟩
    | none =>
      exact .inr ⟨_, fun c p => by simp [Prim.eval, evalIndependent, mapGetMany, h]; rfl⟩
  all_goals exact .inr ⟨_, fun c p => by simp [Prim.eval, evalIndependent, mapGetMany]; rfl⟩


/-! ### The destination writes change only the register map -/

theorem write_frame {self self1 : FnLift} {input : LiftInput} {a : beam.BeamArg} {v : ssa.ValId}
    {index : Usize} {r : core.result.Result Unit beamc_core.CompileError}
    (run : FnLift.write self input a v index = ok (r, self1)) : self1 = { self with regs := self1.regs } := by
  unfold FnLift.write at run
  obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | none =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    rfl
  | some reg =>
    simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    rfl

theorem write_element_dsts_frame {emitted after : FnLift} {input : LiftInput} {entries : Slice beam.BeamArg}
    {dsts : Slice ssa.ValId} {index : Usize} {r : core.result.Result Unit beamc_core.CompileError}
    (run : FnLift.write_element_dsts emitted input entries dsts index = ok (r, after)) :
    after = { emitted with regs := after.regs } := by
  simp only [FnLift.write_element_dsts, FnLift.write_element_dsts_loop] at run
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => x.1 = { emitted with regs := x.1.regs })
    (fun y => y.2 = { emitted with regs := y.2.regs }) ?_ ?_ _ _ rfl run
  · rintro ⟨self, k⟩ ⟨self', k'⟩ held step
    dsimp only at held ⊢
    simp only [FnLift.write_element_dsts_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r1, self1⟩, written, step⟩ := (bind_eq_ok _ _ _).mp step
      have shape := write_frame written
      cases r1 with
      | Err e =>
        simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        change Std.bind (Std.bind (ok (core.convert.FromSame.from e))
          (fun e => ok (core.result.Result.Err e))) (fun e => ok (.done (e, self1))) =
            ok (ControlFlow.cont (self', k')) at step
        rw [bind_ok, bind_ok] at step
        cases Result.ok_injective step
      | Ok u =>
        simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
        rw [shape, held]
    · cases Result.ok_injective step
  · rintro ⟨self, k⟩ ⟨r', final⟩ held step
    dsimp only at held ⊢
    simp only [FnLift.write_element_dsts_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r1, self1⟩, written, step⟩ := (bind_eq_ok _ _ _).mp step
      have shape := write_frame written
      cases r1 with
      | Err e =>
        simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        change Std.bind (Std.bind (ok (core.convert.FromSame.from e))
          (fun e => ok (core.result.Result.Err e))) (fun e => ok (.done (e, self1))) =
            ok (ControlFlow.done (r', final)) at step
        rw [bind_ok, bind_ok] at step
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective step))
        rw [shape, held]
      | Ok u =>
        simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective step))
      exact held

open private caughtPayload from BeamcProofs.Sim.BeamToSsa.LiftMixed in
/-- The handler relation reads only the target frame's handlers and pending exception. -/
theorem handlers_of_same {ctx : Frontend.Context} {state : FnLift} {source target target' : Frame}
    (agree : FrameHandlersAgree ctx state source target) (handlers : target'.handlers = target.handlers)
    (caught : target'.caught = target.caught) : FrameHandlersAgree ctx state source target' := by
  obtain ⟨rows, empty, payload⟩ := agree
  refine ⟨rows, handlers.trans empty, payload.trans ?_⟩
  simp only [caughtPayload, caught]

open BeamcProofs.Top.LiftHopGeneric in
/-- **The `get_map_elements` (158) local step.** A placed `get_map_elements Fail Map Pairs` whose
source is the decoded `exec getMapElements (map :: keys) dsts (some pc)` (the map, key and
destination operands decoded from the bytecode's operands, the fail label resolved to `pc`) is a
`fallibleValues` step when every key is found and a `fallibleJump` step to the fail label
otherwise. -/
theorem getMap_local_step (argsRead : EdgeArgsRead)
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {s t : State World} (site : FramePlacement core s.frame t.frame)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 158#u16)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    {failArg mapArg fieldsArg : beam.BeamArg} (operands : ins.args.val = [failArg, mapArg, fieldsArg])
    {fields : Slice beam.BeamArg} (listed : BeamcCore.Lift.ssa.lift.list_of fieldsArg = ok fields)
    {destLabel : U32} (labelled : BeamcCore.Lift.ssa.lift.label_of failArg = ok destLabel)
    {srcMap : FullBeam.Src} {keySrcs : List FullBeam.Src} {pc : Nat} (destRegs : List Register)
    (sourceAt : folded.fetch s.frame.point = some (.reference (.exec .getMapElements (srcMap :: keySrcs)
      (destRegs.map (·.beamSlot)) (some pc))))
    (failPc : site.context.pc destLabel.val = some pc)
    (mapDecoded : site.context.src mapArg = some srcMap)
    {mapX : FullVal} (mapValue : srcMap.read s.frame.regs = some mapX)
    {keyXs : List FullVal} (keyValues : keySrcs.mapM (FullBeam.Src.read s.frame.regs) = some keyXs)
    (keysDecoded : ∀ (j : Nat) (arg : beam.BeamArg), fields.val[2 * j]? = some arg →
      2 * j + 1 < fields.val.length → ∃ src, site.context.src arg = some src ∧ keySrcs[j]? = some src)
    (keyWidth : keySrcs.length = fields.val.length / 2)
    (destsAt : ∀ (j : Nat) (r : Register), destRegs[j]? = some r →
      ∃ b, fields.val[2 * j + 1]? = some b ∧ LiftDstNames.Names b r)
    (destWidth : destRegs.length = fields.val.length / 2)
    (destRanges : ∀ r ∈ destRegs, r.inRange site.state ∧ r.unaliased site.state)
    (mapRange : ArgInRange site.state mapArg) (fieldsRange : ∀ a ∈ fields.val, ArgInRange site.state a)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (notTry : LabelNotTry site destLabel) -- `LABEL-NOT-TRY`: `site_label_not_try`
    (process : { s.process with reds := 0 } = { t.process with reds := 0 }) :
    LocalStepSite runtime folded lifted s t site := by
  have fits := site.lifted.rows
  have none32 : ssa.verify.NONE.val < 2 ^ 32 := by with_unfolding_all decide
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  -- the dispatch
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨rfl, getRun⟩ := get_map_dispatch bytecode opcode dispatch
  obtain ⟨fieldsArg', mapArg', failArg', fields', mapId, mapState, keysState, post, emittedSt, keys, dsts,
    label, failBlock, fieldsAt, listed', mapAt, mapRead, keysRun, failAt, labelled', trampRun, emitRun,
    writeRun⟩ := get_map_stages getRun
  have argAt : ∀ (i : Usize) (a b : beam.BeamArg), ins.args.val[i.val]? = some a →
      Slice.index_usize (alloc.vec.Vec.deref ins.args) i = ok b → b = a := by
    intro i a b found run
    obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ run
    simp only [BeamcProofs.Ssa.deref_val] at inside ⊢
    exact Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans found)
  obtain rfl := argAt _ fieldsArg _ (by rw [operands]; rfl) fieldsAt
  obtain rfl := argAt _ mapArg _ (by rw [operands]; rfl) mapAt
  obtain rfl := argAt _ failArg _ (by rw [operands]; rfl) failAt
  obtain rfl := Result.ok_injective (listed.symm.trans listed')
  obtain rfl := Result.ok_injective (labelled.symm.trans labelled')
  -- the lifter states along the dispatch
  have readMono := read_mono mapRead site.active
  have keysRun0 := keysRun
  unfold FnLift.read_map_keys at keysRun
  have mapActive : mapState.cur = some site.current := readMono.fields.2.2.1.trans site.active
  have keysMono := read_map_keys_loop_mono mapState _ _ _ _ _ fields _ _ site.bytecode 0#usize mapActive keysRun
  have keysActive : keysState.cur = some site.current := keysMono.fields.2.2.1.trans mapActive
  obtain ⟨mapRow, mapRowAt, mapGrows⟩ := readMono.row _ site.prefixAt
  obtain ⟨keysRow, keysRowAt, keysGrows⟩ := keysMono.row _ mapRowAt
  have afterFrame := write_element_dsts_frame writeRun
  obtain ⟨emitShape, emitBlocks⟩ := LiftLiteral.emit_fields emitRun
  obtain ⟨next, nextWidth, afterEmission⟩ :=
    site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have retainedRows := site.lifted.emitsIn_retained afterEmission
  have trampGrow := LiftMixed.trampoline_rows_grow trampRun
  have emitLen : emittedSt.blocks.val.length = post.blocks.val.length := by
    revert emitBlocks
    cases post.cur with
    | none => intro h; rw [h]
    | some c => rintro ⟨_, _, _, h, _⟩; rw [h, List.length_set]
  have afterLen : after.blocks.val.length = emittedSt.blocks.val.length := by rw [afterFrame]
  have finalLen := retainedRows.length_le
  obtain ⟨dest, id, args, namedPre, numberedPre, present, edgePre, failVal, postShape, trow, postRows, trowParams,
    trowInstrs, trowTerm⟩ := LiftMixed.trampoline_shape trampRun (by omega)
  have postActive : post.cur = some site.current := by rw [postShape]; exact keysActive
  rw [postActive] at emitBlocks
  obtain ⟨keysRow', instrs, postRowAt, emittedBlocks, instrsVal⟩ := emitBlocks
  have keysInside := (List.getElem?_eq_some_iff.mp keysRowAt).1
  have postRowAt' : post.blocks.val[site.current.val]? = some keysRow := by
    rw [postRows, List.getElem?_append_left keysInside]; exact keysRowAt
  have rowSame : keysRow' = keysRow := Option.some.inj (postRowAt.symm.trans postRowAt')
  rw [rowSame] at emittedBlocks instrsVal
  have afterBlocks : after.blocks = emittedSt.blocks := by rw [afterFrame]
  have nextAt : after.blocks.val[site.current.val]? = some { keysRow with instrs } := by
    rw [afterBlocks, emittedBlocks, List.getElem?_set_self (by rw [postRows]; simp; omega)]
  have afterCur : after.cur = emittedSt.cur := by rw [afterFrame]
  have emittedCur : emittedSt.cur = post.cur := by rw [emitShape]
  have afterActive : after.cur = some site.current := afterCur.trans (emittedCur.trans postActive)
  -- the row the dispatch leaves is a prefix of the placed row
  obtain ⟨finalRow, finalAt, _, finalGrows⟩ := retainedRows.1 _ _ nextAt
  obtain rfl := Option.some.inj (finalAt.symm.trans site.originalAt)
  have rowShape : instrs.val = keysRow.instrs.val ++ [.Prim dsts .MapGetElements keys (some failBlock)] := instrsVal
  have laterF : keysRow.instrs.val <+: site.original.instrs.val := by
    have := finalGrows
    change instrs.val <+: _ at this
    rw [rowShape] at this
    exact (List.prefix_append _ _).trans this
  have primAt : site.original.instrs.val[keysRow.instrs.val.length]? =
      some (.Prim dsts .MapGetElements keys (some failBlock)) := by
    obtain ⟨tail, whole⟩ := finalGrows
    change instrs.val ++ tail = _ at whole
    rw [← whole, rowShape, List.append_assoc]
    simp
  -- value types and literals: the dispatch after the reads only writes rows and registers
  obtain ⟨afterTypes, afterLits⟩ := site.lifted.emitsIn_kept afterEmission
  have keysTypes : after.val_types = keysState.val_types := by rw [afterFrame, emitShape, postShape]
  have keysLits : after.new_lits = keysState.new_lits := by rw [afterFrame, emitShape, postShape]
  have typesPrefixF : keysState.val_types.val <+: site.fn.val_types.val := by
    rw [site.lifted.types, ← keysTypes]; exact afterTypes
  have litsKeptF : keysState.new_lits.val <+: site.lifted.emitted.new_lits.val := by
    rw [← keysLits]; exact afterLits
  -- the frame fields the reads keep
  have tablesMap := LiftEmissionEffects.Worker.read _ _ _ _ _ mapRead
  have tablesKeys := LiftEmissionEffects.Worker.read_map_keys _ _ _ _ _ _ _ keysRun0
  have tablesEq : LiftEmissionEffects.effectTable keysState = LiftEmissionEffects.effectTable site.state :=
    tablesKeys.trans tablesMap
  have labelsMap := LiftBoundsFields.Worker.read _ _ _ _ _ mapRead
  have labelsKeys := LiftBoundsFields.Worker.read_map_keys_loop _ _ _ _ _ _ _ _ _ _ _ _ keysRun
  have preLabels : keysState.label_block = site.state.label_block :=
    congrArg (fun x => x.2.2.1) (labelsKeys.trans labelsMap)
  have preParams : keysState.param_regs = site.state.param_regs := congrArg (fun x => x.2.2.2.2.1) tablesEq
  have preNumbers : keysState.ssa_of = site.state.ssa_of := congrArg (fun x => x.2.2.2.2.2.1) tablesEq
  have preRegs : keysState.regs = site.state.regs := keysMono.fields.1.trans readMono.fields.1
  have preLay : keysState.lay = site.state.lay := keysMono.fields.2.1.trans readMono.fields.2.1
  have preStack : keysState.hstack = site.state.hstack :=
    keysMono.fields.2.2.2.2.1.trans readMono.fields.2.2.2.2.1
  -- the operand reads: the map, then the keys
  have valuesFit : site.state.val_types.val.length < 2 ^ 32 := by
    have := (readMono.types.trans (keysMono.types.trans typesPrefixF)).length_le
    rw [site.lifted.types] at this
    have := site.lifted.fits.1
    omega
  obtain ⟨ready0, run0, done0, mapRead0, grows0⟩ := read_step (runtime := runtime) site setting.links unique fits
    (ReadDone.start site) mapRead mapDecoded mapValue mapRange linked (keysMono.lits.trans litsKeptF) mapRowAt
    (keysGrows.trans laterF) (types_kept_of_prefix (keysMono.types.trans typesPrefixF)) site.lifted.fits.2
    valuesFit
  have keyXsLen : keyXs.length = keySrcs.length := mapM_length keyValues
  have sources : ∀ (j : Nat) (arg : beam.BeamArg), fields.val[2 * j]? = some arg → 2 * j + 1 < fields.val.length →
      ∃ src x, site.context.src arg = some src ∧ src.read s.frame.regs = some x ∧ keyXs[j]? = some x := by
    intro j arg at_ room
    obtain ⟨src, decoded, srcAt⟩ := keysDecoded j arg at_ room
    obtain ⟨x, xAt, xRead⟩ := mapM_getElem keyValues srcAt
    exact ⟨src, x, decoded, xRead, xAt⟩
  have keysVec : (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [mapId]))).val = [mapId] := by
    simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val]
  obtain ⟨ready, events, runKeys, doneF, keysReadF, keptF, fresh, dstsVal, freshIds, freshLen⟩ :=
    read_map_keys_prefix (runtime := runtime) site setting.links unique fits fields sources (by rw [keyXsLen, keyWidth]) fieldsRange
      linked keysRowAt laterF typesPrefixF litsKeptF _ mapState mapRow ready0 [mapX] _ (alloc.vec.Vec.new ssa.ValId)
      0#usize 0 rfl rfl (Nat.zero_le _) done0
      (by rw [keysVec]; simp [mapRead0])
      (by intro id member; rw [keysVec] at member; simp only [List.mem_singleton] at member; subst member;
          exact grows0.named)
      keysRun
  have runAll := run0.append runKeys
  have dstsEq : dsts.val = fresh := by simpa using dstsVal
  have freshWidth : fresh.length = destRegs.length := by
    rw [freshLen, keyXsLen, keyWidth, destWidth]; simp
  -- the reads add no rows (`Keeps`)
  have wide : LiftEmissionGrowth.Names (2 ^ 32) (LiftEmissionGrowth.count site.state) site.state.regs.val := by
    intro _ id _
    have := valId_lt id
    omega
  have held : LiftEmissionGrowth.Keeps (2 ^ 32) site.state site.state :=
    ⟨rfl, le_refl _, .refl _, ⟨wide, rfl⟩, rfl, rfl, LiftEmissionGrowth.frozen_refl _, List.prefix_rfl,
      List.prefix_rfl⟩
  have grownMap := LiftEmissionGrowth.Worker.read _ _ _ _ held _ mapRead
  have grownKeys := LiftEmissionGrowth.Worker.read_map_keys _ _ _ _ _ _ grownMap.2.1
    (fun _ member => by simp [alloc.vec.Vec.new] at member) _ keysRun0
  have preRows : site.state.blocks.val.length ≤ keysState.blocks.val.length :=
    grownMap.2.2.2.trans grownKeys.2.2.1
  -- the trampoline and the label it lands on
  have siteOther : LiftEffectFields.handlerOpcode ins.opcode = false := by rw [opcode]; decide
  have siteBif : LiftBifFields.bifOpcode ins.opcode = false := by rw [opcode]; decide
  have member := placement_module_mem setting site
  have width := site.bstart_width (codeFits _ member)
  obtain ⟨st0, entered⟩ := placementEntered core site
  have listedFinal := listed_final_of_listed site width entered stopAt within bytecode siteBif
    (fun _ _ run => get_map_edges bytecode opcode run (by rw [operands]; rfl) labelled)
  have readKept : ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
      ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
        t.frame.regs (CoreToFullSsa.slot site.entry.params.val a) := by
    intro a small
    have := readMono.types.length_le
    rw [keptF a (by omega), grows0.kept a small]
  have failNe : site.current.val ≠ failBlock.val := by omega
  have postAfter : post.blocks.val.length ≤ after.blocks.val.length := by omega
  have closedRow : after.blocks.val[failBlock.val]? = post.blocks.val[failBlock.val]? := by
    rw [afterBlocks, emittedBlocks, List.getElem?_set_ne failNe]
  have away : after.cur ≠ some failBlock := by
    rw [afterActive]
    intro same
    exact failNe (congrArg UScalar.val (Option.some.inj same))
  have edgeOf : ssa.verify.instr_edge (.Prim dsts .MapGetElements keys (some failBlock)) = ok (some failBlock) := rfl
  have failEdge := site.instr_edge_successor primAt edgeOf
  obtain ⟨pc', dense, landing, count, pcAt, rankDense, ⟨trowE, trowAt, _⟩, reachedT, ⟨rowD, rowDAt, rowDParams⟩,
    plainOf, landingPath, pending⟩ := trampoline_landing argsRead setting codeFits site stopAt within
      bytecode siteOther listedFinal preRegs preParams preNumbers preLabels preRows trampRun dispatch postAfter
      closedRow away failEdge ready.frame.regs readKept
  obtain rfl := Option.some.inj (pcAt.symm.trans failPc)
  -- the primitive at the read point
  have grown := doneF.grows.length_le
  obtain ⟨ids, updated, new, body, step, newAt, newRank, lowered, fetched⟩ :=
    site.fetch_edge_instruction setting.links (LiftSsaExt.module_function_at_of_callee unique site.linked) fits
      (i := keysRow.instrs.val.length - site.prefixRow.instrs.val.length)
      (by rw [Nat.add_sub_cancel' grown]; exact primAt) trowAt reachedT
  have updatedEq := LiftMixed.set_instr_edge_prim step (new := new) (by simpa using newAt)
  subst updatedEq
  have newDense : new = dense := UScalar.eq_of_val_eq (by rw [newRank, rankDense])
  subst newDense
  rw [LiftMixed.lower_map_get_elements rowDAt rowDParams (plainOf notTry)] at lowered
  obtain rfl := Option.some.inj lowered
  have readyAt : lifted.fetch ready.frame.point = some (.reference (.prim ⟨.getMapElements,
      keys.val.map (CoreToFullSsa.operand site.entry.params.val), dsts.val.map (CoreToFullSsa.slot site.entry.params.val),
      some (CoreToFullSsa.blockPc site.fn site.base new.val)⟩)) := by
    rw [doneF.point]; exact fetched
  have operandsRead : (keys.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
      (FullSsa.Operand.read ready.frame.regs) = some (mapX :: keyXs) := by simpa using keysReadF
  have sourceRead : (srcMap :: keySrcs).mapM (FullBeam.Src.read s.frame.regs) = some (mapX :: keyXs) := by
    simp [List.mapM_cons, mapValue, keyValues]
  have processReady : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
    rw [process, runAll.process]
  rcases getMap_eval runtime mapX keyXs with ⟨vals, valsLen, evaluated⟩ | ⟨exc, evaluated⟩
  · -- every key found: the values are written in order
    let pairs := destRegs.zip dsts.val
    have pairsFst : pairs.map Prod.fst = destRegs := by
      simp only [pairs]; rw [List.map_fst_zip (by rw [dstsEq, freshWidth])]
    have pairsSnd : pairs.map Prod.snd = dsts.val := by
      simp only [pairs]; rw [List.map_snd_zip (by rw [dstsEq, freshWidth])]
    have pairsLen : pairs.length = vals.length := by
      simp only [pairs, List.length_zip, dstsEq, freshWidth, valsLen, keyXsLen, keyWidth, destWidth]; simp
    have older : ∀ (i : Nat) (b : ssa.ValId), keysState.regs.val[i]? = some (some b) →
        b.val < mapState.val_types.val.length := by
      intro i b found
      rw [preRegs] at found
      have := site.lifted.emitsIn_bindings site.emission i b found
      have := readMono.types.length_le
      omega
    have ranges : ∀ p ∈ pairs, p.1.inRange site.state ∧ p.1.unaliased site.state := fun p member =>
      destRanges p.1 (pairsFst ▸ List.mem_map_of_mem member)
    have emitRegs : emittedSt.regs = site.state.regs :=
      (show emittedSt.regs = keysState.regs by rw [emitShape, postShape]).trans preRegs
    have emitLay : emittedSt.lay = site.state.lay :=
      (show emittedSt.lay = keysState.lay by rw [emitShape, postShape]).trans preLay
    have sizedE : RegistersSized emittedSt := by
      obtain ⟨exact, small⟩ := site.registerWidth
      exact ⟨by rw [emitRegs, emitLay]; exact exact, by rw [emitRegs]; exact small⟩
    obtain ⟨_, afterRegs⟩ := write_dsts pairs (by simpa using pairsSnd)
      (fun k r v found => ⟨_, destsAt k r (List.getElem?_zip_eq_some.mp found).1, .operand r⟩)
      (fun p member => Register.inRange_of_lay emitLay (ranges p member).1) sizedE writeRun
    have written : after.regs.val = bindSlots site.state keysState.regs.val pairs := by
      rw [afterRegs, emitRegs, ← preRegs, bindSlots_of_lay emitLay]
    have afterLay : after.lay = site.state.lay := by rw [afterFrame]; exact emitLay
    have afterStack : after.hstack = site.state.hstack := by rw [afterFrame, emitShape, postShape]; exact preStack
    have handlersReady : FrameHandlersAgree site.context site.state s.frame ready.frame :=
      handlers_of_same site.handlers doneF.handlersTarget.1 doneF.handlersTarget.2
    have targetPc : ready.advance.frame.point = { t.frame.point with pc := t.frame.point.pc +
        (({ keysRow with instrs } : ssa.SsaBlock).instrs.val.length - site.prefixRow.instrs.val.length) } := by
      have rowLen : ({ keysRow with instrs } : ssa.SsaBlock).instrs.val.length = keysRow.instrs.val.length + 1 := by
        show instrs.val.length = _
        rw [rowShape]; simp
      have pcEq : t.frame.point.pc + (keysRow.instrs.val.length - site.prefixRow.instrs.val.length) + 1 =
          t.frame.point.pc + (keysRow.instrs.val.length + 1 - site.prefixRow.instrs.val.length) := by omega
      rw [rowLen]
      show { ready.frame.point with pc := ready.frame.point.pc + 1 } = _
      rw [doneF.point]
      simp only [pcEq]
    obtain ⟨sourceRegs, sourceWritten, successor⟩ := FramePlacement.prim_writes_successor site doneF stopAt within dispatch
      nextWidth afterActive nextAt (by rw [nextWidth]; simpa using offset) targetPc pairs vals pairsLen ranges
      afterLay written afterStack older (by rw [pairsSnd, dstsEq]; exact freshIds) handlersReady
    have sourceWritten' : s.frame.regs.writeMany (destRegs.map (·.beamSlot)) vals = some sourceRegs := by
      rw [← pairsFst, List.map_map]; exact sourceWritten
    have bound : FullSsa.bindResults ready.frame.regs (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) vals =
        some (((pairs.map (CoreToFullSsa.slot site.entry.params.val ·.2)).zip vals).foldl
          (fun rs (slot, value) => rs.write slot value) ready.frame.regs) := by
      have slots : pairs.map (CoreToFullSsa.slot site.entry.params.val ·.2) =
          dsts.val.map (CoreToFullSsa.slot site.entry.params.val) := by
        rw [← pairsSnd, List.map_map]; rfl
      rw [slots]
      unfold FullSsa.bindResults
      rw [if_pos (by simp [dstsEq, freshWidth, valsLen, keyXsLen, keyWidth, destWidth])]
    exact .fallibleValues sourceAt sourceRead (evaluated _ _) sourceWritten' runAll readyAt
      (.inl ⟨_, .reference _ _ _ _⟩) operandsRead (evaluated _ _) rfl processReady bound successor
  · -- a key missing: the fail label
    let failPoint : Point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base new.val⟩
    have frameEq : (ready.atPc (CoreToFullSsa.blockPc site.fn site.base new.val)).frame =
        { t.frame with point := failPoint, regs := ready.frame.regs } := by
      have modEq : ready.frame.point.modAtom = site.fn.mod_atom.val := by rw [doneF.point, site.targetPc]
      obtain ⟨hh, hc⟩ := doneF.handlersTarget
      simp only [State.atPc]
      revert hh hc modEq
      generalize ready.frame = rf
      intro hh hc modEq
      obtain ⟨⟨m, q⟩, r, h, c⟩ := rf
      simp only at hh hc modEq
      subst hh hc modEq
      rfl
    exact .fallibleJump sourceAt sourceRead (evaluated _ _) runAll readyAt
      (.reference _ _ _ _) operandsRead (evaluated _ _) rfl processReady (frameEq ▸ landingPath) (.inr pending)




/-! ### Repeated destinations: the last write wins on both sides -/

/-- The source writes `get_map_elements`' destinations in order: `{K1 X0, K2 X0}` leaves `X0` holding
the second value. -/
example (a b : FullVal) (regs : RegFile) :
    (regs.writeMany [0, 0] [a, b]).map (· 0) = some (some b) := by
  simp [RegFile.writeMany, RegFile.write]

/-- The lifter binds the destination registers in order: the slot of a repeated register names the
last id, so `registers_bind_many` relates it to the last value. -/
example (state : FnLift) (regs : List (Option ssa.ValId)) (first second : ssa.ValId) (inside : 0 < regs.length) :
    (bindSlots state regs [(.x 0#u32, first), (.x 0#u32, second)])[0]? = some (some second) := by
  simp [bindSlots, Register.liftSlot, inside]

end BeamcProofs.Top.LiftB0MapSite
